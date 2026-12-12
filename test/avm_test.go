// Run from the pinned go-algorand module as described in README.md.
// The AVM evaluates LogicSigs here. Ledger checks and padding signatures
// are outside these position-by-position conformance tests.
package conformance

import (
	"crypto/ed25519"
	"crypto/sha512"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"strconv"
	"strings"
	"testing"

	"filippo.io/edwards25519"
	"github.com/algorand/go-algorand/config"
	"github.com/algorand/go-algorand/crypto"
	"github.com/algorand/go-algorand/data/transactions"
	"github.com/algorand/go-algorand/data/transactions/logic"
	"github.com/algorand/go-algorand/protocol"
)

const tag = "EXAMPLE_GROUP_AUTH_V1"

type group struct {
	Senders, Rekeys, Closes []int
	Outcomes                []string
	Masks                   []*string
}

func read(t *testing.T, name string) []byte {
	t.Helper()
	b, err := os.ReadFile(name)
	if err != nil {
		t.Fatal(err)
	}
	return b
}

// Compile the actual fragments in the spec, including the verifier.
func assemble(t *testing.T, version int, public ed25519.PublicKey) []byte {
	t.Helper()
	spec := string(read(t, "../SPEC.md"))
	block := func(heading, indent string) string {
		_, section, found := strings.Cut(spec, "\n"+heading+"\n")
		fence := "\n" + indent + "```"
		_, body, open := strings.Cut(section, fence+"\n")
		code, _, close := strings.Cut(body, fence+"\n")
		if !found || !open || !close {
			t.Fatalf("missing reference code under %q", heading)
		}
		return code
	}
	verify := strings.ReplaceAll(block("## 2. Parameters", "  "), "<public key>", hex.EncodeToString(public))
	src := strings.NewReplacer("<TAG>", hex.EncodeToString([]byte(tag)), "<VERIFY>", verify).
		Replace(block("### 4.3 Reference program", ""))
	ops, err := logic.AssembleString(fmt.Sprintf("#pragma version %d\n%s\n", version, src))
	if err != nil {
		t.Fatal(err)
	}
	return ops.Program
}

func message(id transactions.Txid, mask uint64) [32]byte {
	return sha512.Sum512_256(binary.BigEndian.AppendUint64(append([]byte(tag), id[:]...), mask))
}

func (g group) transactions(code []byte, grouped bool) []transactions.SignedTxn {
	txns := make([]transactions.SignedTxn, len(g.Senders))
	var tg transactions.TxGroup
	for i, sender := range g.Senders {
		tx := &txns[i].Txn
		tx.Type = protocol.PaymentTx
		tx.Sender[0] = byte(sender)
		tx.Receiver[0] = 234
		tx.Note = []byte{byte(i)}
		if g.Rekeys[i] != 0 {
			tx.RekeyTo[0] = 201
		}
		if g.Closes[i] != 0 {
			tx.CloseRemainderTo[0] = 202
		}
		tg.TxGroupHashes = append(tg.TxGroupHashes, crypto.Digest(tx.ID()))
		txns[i].Lsig.Logic = code
	}
	if grouped {
		id := crypto.HashObj(tg)
		for i := range txns {
			txns[i].Txn.Group = id
		}
	}
	return txns
}

func (g group) cost(i int) int {
	before, after := 0, 0
	for j, sender := range g.Senders {
		if sender == g.Senders[i] {
			if j < i {
				before++
			} else if j > i {
				after++
			}
		}
	}
	if g.Outcomes[i] == "follower" {
		return 9 + 12*i + 14*before
	}
	// Include arg, pushbytes and ed25519verify_bare on the leader path.
	return 78 + 12*i + 15*(len(g.Senders)-1-i) + 5*after + 1902
}

func TestReferenceProgram(t *testing.T) {
	var vectors struct {
		Format       string
		MaxGroupSize int
		Groups       []group
	}
	if err := json.Unmarshal(read(t, "../vectors/perSenderGroup.json"), &vectors); err != nil {
		t.Fatal(err)
	}
	params := config.Consensus[protocol.ConsensusV42]
	if vectors.Format != "group-auth-perSenderGroup-vectors/1" || vectors.MaxGroupSize != params.MaxTxGroupSize {
		t.Fatal("unexpected vector format or group size")
	}
	// Deterministic public test fixture, never used for a real account.
	key := ed25519.NewKeyFromSeed(make([]byte, ed25519.SeedSize))
	code := assemble(t, 7, key.Public().(ed25519.PublicKey))
	wrong := ed25519.Sign(key, []byte("different message"))
	groups, runs, maskChecks := 0, 0, 0
	for k, g := range vectors.Groups {
		n := len(g.Senders)
		if n > params.MaxTxGroupSize {
			continue // Synthetic 17- and 65-position cases cannot run on the stock AVM.
		}
		if n == 0 || len(g.Rekeys) != n || len(g.Closes) != n || len(g.Outcomes) != n || len(g.Masks) != n {
			t.Fatalf("malformed group %d", k)
		}
		groups++
		txns := g.transactions(code, true)
		for i, outcome := range g.Outcomes {
			if g.Masks[i] == nil || (outcome != "leader" && outcome != "follower" && outcome != "fault") {
				t.Fatalf("invalid mask or outcome at group %d position %d", k, i)
			}
			mask, err := strconv.ParseUint(*g.Masks[i], 0, 64)
			if err != nil {
				t.Fatal(err)
			}
			sign := func(m uint64) []byte {
				msg := message(txns[i].Txn.ID(), m)
				return ed25519.Sign(key, msg[:])
			}
			check := func(mode string, sig []byte, want bool) {
				t.Helper()
				txns[i].Lsig.Args = nil
				if sig != nil {
					txns[i].Lsig.Args = [][]byte{sig}
				}
				ep := logic.NewSigEvalParams(txns, &params, &logic.NoHeaderLedger{})
				ok, cx, err := logic.EvalSignatureFull(i, ep)
				if ok != want || (ok && err != nil) {
					t.Fatalf("group %d position %d (%s, %s) accepted=%v want=%v err=%v", k, i, outcome, mode, ok, want, err)
				}
				if ok && cx.Cost() != g.cost(i) {
					t.Fatalf("group %d position %d cost %d want %d", k, i, cx.Cost(), g.cost(i))
				}
			}
			check("bare", nil, outcome == "follower")
			check("wrong message", wrong, outcome == "follower")
			check("vector", sign(mask), outcome != "fault")
			runs += 3
			if outcome == "leader" {
				// Keep the TxID and key fixed. Omit one follower, or
				// set the signed position's own bit for an empty mask.
				bad := mask & (mask - 1)
				if mask == 0 {
					bad = 1 << i
				}
				check("wrong mask", sign(bad), false)
				maskChecks++
			}
		}
	}
	t.Logf("%d groups, %d vector runs, %d wrong-mask checks", groups, runs, maskChecks)
	if groups < 5531 || runs < 79707 || maskChecks < 15112 {
		t.Fatal("conformance coverage fell below the v1 vector set")
	}
}

func TestSingletonBinding(t *testing.T) {
	// v13 auto-salts stateless programs. Check the final address independently.
	key := ed25519.NewKeyFromSeed(make([]byte, ed25519.SeedSize))
	code := assemble(t, 13, key.Public().(ed25519.PublicKey))
	addr := sha512.Sum512_256(append([]byte("Program"), code...))
	if addr != logic.HashProgram(code) {
		t.Fatal("program address mismatch")
	}
	if _, err := new(edwards25519.Point).SetBytes(addr[:]); err == nil {
		t.Fatal("program address on curve")
	}
	g := group{Senders: []int{1}, Rekeys: []int{0}, Closes: []int{0}}
	cases := [][]transactions.SignedTxn{g.transactions(code, false), g.transactions(code, true)}
	params := config.Consensus[protocol.ConsensusV42]
	for i, txns := range cases {
		for j, signed := range cases {
			msg := message(signed[0].Txn.ID(), 0)
			txns[0].Lsig.Args = [][]byte{ed25519.Sign(key, msg[:])}
			ep := logic.NewSigEvalParams(txns, &params, &logic.NoHeaderLedger{})
			ok, err := logic.EvalSignature(0, ep)
			if err != nil || ok != (i == j) {
				t.Fatalf("singleton %d signature %d accepted=%v err=%v", i, j, ok, err)
			}
		}
	}
}

func TestSenderPlacements(t *testing.T) {
	// With no rekeys or close-outs, a position's decision reads of the other
	// senders only whether each is its own, so two senders cover every
	// placement. Each nonempty set of positions in a full group is the first
	// sender's: its least position leads, and the rest are its mask.
	key := ed25519.NewKeyFromSeed(make([]byte, ed25519.SeedSize))
	code := assemble(t, 13, key.Public().(ed25519.PublicKey))
	params := config.Consensus[protocol.ConsensusV42]
	n := params.MaxTxGroupSize
	leaders, followers, maxLeader, maxFollower := 0, 0, 0, 0
	for set := 1; set < 1<<n; set++ {
		g := group{Senders: make([]int, n), Rekeys: make([]int, n), Closes: make([]int, n), Outcomes: make([]string, n)}
		leader := -1
		for i := range n {
			g.Senders[i] = 2
			if set&(1<<i) != 0 {
				g.Senders[i] = 1
				g.Outcomes[i] = "follower"
				if leader < 0 {
					leader = i
					g.Outcomes[i] = "leader"
				}
			}
		}
		txns := g.transactions(code, true)
		msg := message(txns[leader].Txn.ID(), uint64(set&^(1<<leader)))
		txns[leader].Lsig.Args = [][]byte{ed25519.Sign(key, msg[:])}
		ep := logic.NewSigEvalParams(txns, &params, &logic.NoHeaderLedger{})
		for i, outcome := range g.Outcomes {
			if outcome == "" {
				continue
			}
			ok, cx, err := logic.EvalSignatureFull(i, ep)
			if !ok || err != nil {
				t.Fatalf("set %#x position %d (%s) accepted=%v err=%v", set, i, outcome, ok, err)
			}
			if cx.Cost() != g.cost(i) {
				t.Fatalf("set %#x position %d cost %d want %d", set, i, cx.Cost(), g.cost(i))
			}
			if outcome == "leader" {
				leaders++
				maxLeader = max(maxLeader, cx.Cost())
			} else {
				followers++
				maxFollower = max(maxFollower, cx.Cost())
			}
		}
	}
	t.Logf("%d leaders, %d followers, highest costs %d and %d", leaders, followers, maxLeader, maxFollower)
	// 2^16 - 1 sets with 16 * 2^15 positions among them. The highest leader
	// cost is section 4.4's 378 plus the verifier's 1,902.
	if leaders != 65535 || followers != 458753 || maxLeader != 2280 || maxFollower != 399 {
		t.Fatal("unexpected placement counts or costs")
	}
}
