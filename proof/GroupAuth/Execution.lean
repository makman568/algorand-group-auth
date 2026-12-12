import GroupAuth.Soundness

/-!
# One signing, in one execution

`protected_at_entry` concludes that the signer approved each position from the
account, not that one signing did: a signer that approved a group's positions
across two signings meets its premises. Its cryptographic premises also hold of
every message, which no real hash or signature scheme promises (`SPEC.md`
section 7.3).

`one_signing_at_entry` takes the group-auth messages signed with `K`, each with
the positions the signer approved for it, and premises about one execution:
the digests the group's leaders verify (`Execution`) and the positions before
the account's first (`AtEntry`). It concludes that one signing, for the group
at the account's first position, approved every position from the account. Two
identical signings may both be listed; it picks one.
-/

namespace GroupAuth

/-- A group-auth message signed with the key: over position `pos` of `group`,
with mask `mask`, and the positions the signer approved for it. -/
structure Signing where
  group : Group
  pos : Nat
  mask : UInt64
  approved : List Nat

/-- The message signed. -/
def Signing.message (q : Signing) (E : Env) : E.Msg := E.groupMsg (E.txid q.group q.pos) q.mask

/-- Consequences of S1 and S2 for one signing: a group ID on a group of more
than one, and the signing approved its own position, left its bit clear, and
approved every position whose bit is set. -/
structure Signing.Valid (q : Signing) : Prop where
  grouped : 1 < q.group.size → q.group.grouped = true
  pos_lt : q.pos < q.group.size
  own : q.pos ∈ q.approved
  clear : q.mask.toNat.testBit q.pos = false
  covered : ∀ j, q.mask.toNat.testBit j = true → j ∈ q.approved

/-- Position `i` of `G` runs `K`'s group program under host `h` and takes the
leader path, its arguments verifying over mask `m`. -/
def LeaderCheck (E : Env) (G : Group) (L : Nat → Auth) (K : Key) (h i : Nat) (m : UInt64) :
    Prop :=
  i < G.size ∧ scan G i = some false ∧ G.size ≤ maxGroup ∧ chainMaskU64 G i = some m ∧
    ∃ arg, L i = .lsig (.perSenderGroup K h) arg ∧
      E.verify K (E.groupMsg (E.txid G i) m) arg = true

/-- One execution with key `K`: `signings` are the group-auth messages signed
with `K`, and `other` every other message signed with `K`. Each field but
`valid` concerns only the digests `G`'s leaders under the program verify. -/
structure Execution (E : Env) (G : Group) (L : Nat → Auth) (K : Key) (h : Nat)
    (signings : List Signing) (other : List E.Msg) : Prop where
  /-- Each signing meets these consequences of S1 and S2. -/
  valid : ∀ q ∈ signings, q.Valid
  /-- No forgery: the digest was signed with `K`. -/
  unforged : ∀ i m, LeaderCheck E G L K h i m →
    E.groupMsg (E.txid G i) m ∈ signings.map (·.message E) ++ other
  /-- S3: it is no other message signed with `K`. -/
  apart : ∀ i m, LeaderCheck E G L K h i m → E.groupMsg (E.txid G i) m ∉ other
  /-- No collision of group-auth messages: a signing whose message it is was
  over the same TxID and mask. -/
  msg_binding : ∀ i m, LeaderCheck E G L K h i m → ∀ q ∈ signings,
    q.message E = E.groupMsg (E.txid G i) m → E.txid q.group q.pos = E.txid G i ∧ q.mask = m
  /-- No collision of TxIDs: that TxID is the same transaction in the same
  group. -/
  txid_binding : ∀ i m, LeaderCheck E G L K h i m → ∀ q ∈ signings,
    (1 < G.size → G.grouped = true) → (1 < q.group.size → q.group.grouped = true) →
    E.txid q.group q.pos = E.txid G i → q.group = G ∧ q.group.txn q.pos = G.txn i

/-- Account `a` is under program `p` when `G` starts, and other senders'
transactions leave it there until its first. At its first, an authorization
whose authorizer is `p`'s address is `p`. -/
structure AtEntry (E : Env) (s0 : E.State) (G : Group) (L : Nat → Auth) (p : Prog) (a : Addr) :
    Prop where
  entry : E.auth s0 a = E.progAddr p
  stable : ∀ j, j < G.size → (∀ k, k ≤ j → G.sender k ≠ a) →
    E.auth (E.stateAt s0 G j) a = E.progAddr p → E.auth (E.stateAt s0 G (j + 1)) a = E.progAddr p
  exclusive : ∀ j, j < G.size → G.sender j = a → (∀ k, k < j → G.sender k ≠ a) →
    E.authorizer (L j) = E.progAddr p → ∃ arg, L j = .lsig p arg

/-- For an account `K`'s group program authorizes when the group starts, one
signing made with `K`, for the group at the account's first position, approved
every position from the account. -/
theorem one_signing_at_entry (E : Env) (s0 : E.State) (G : Group) (L : Nat → Auth) (K : Key)
    (h : Nat) (signings : List Signing) (other : List E.Msg) (a : Addr)
    (hacc : E.authorized s0 G L) (hx : Execution E G L K h signings other)
    (he : AtEntry E s0 G L (.perSenderGroup K h) a)
    (present : ∃ i, i < G.size ∧ G.sender i = a) :
    ∃ q ∈ signings, q.group = G ∧ G.sender q.pos = a ∧ (∀ j, j < q.pos → G.sender j ≠ a) ∧
      ∀ j, j < G.size → G.sender j = a → j ∈ q.approved := by
  obtain ⟨i, hi, ha⟩ := present
  obtain ⟨l, hli, hla, first⟩ :=
    exists_first (fun j => G.sender j = a) i ⟨i, Nat.le_refl i, ha⟩
  have hl : l < G.size := by omega
  -- Other senders leave the account under the program up to its first position.
  have before : ∀ j, j ≤ l →
      E.auth (E.stateAt s0 G j) a = E.progAddr (.perSenderGroup K h) := by
    intro j
    induction j with
    | zero => exact fun _ => he.entry
    | succ j ih =>
      intro hj
      exact he.stable j (by omega) (fun k hk => first k (by omega)) (ih (by omega))
  obtain ⟨ok, who⟩ := hacc.positions l hl
  obtain ⟨arg, ran⟩ :=
    he.exclusive l hl hla first (by rw [who, hla, before l (Nat.le_refl _)])
  rw [ran] at ok
  -- With no earlier transaction from the account, it took the leader path.
  rcases ok.1 with follower | ⟨scanL, size, m, computed, verified⟩
  · obtain ⟨j, hj, same⟩ := ((scan_eq_some G l true).mp follower).2.mp rfl
    exact absurd (same.trans hla) (first j hj)
  have seen : LeaderCheck E G L K h l m := ⟨hl, scanL, size, computed, arg, ran, verified⟩
  obtain ⟨q, member, eq⟩ := List.mem_map.mp
    ((List.mem_append.mp (hx.unforged l m seen)).resolve_right (hx.apart l m seen))
  have valid := hx.valid q member
  obtain ⟨txeq, meq⟩ := hx.msg_binding l m seen q member eq
  obtain ⟨geq, teq⟩ := hx.txid_binding l m seen q member hacc.grouped valid.grouped txeq
  rw [geq] at teq
  have pos_lt := valid.pos_lt
  rw [geq] at pos_lt
  have same : G.sender q.pos = G.sender l := congrArg Txn.sender teq
  have mask := chainMaskU64_toNat G l m (Nat.le_trans size (by decide)) hl computed
  -- The signing is at l: one before it would be the account's, and one after
  -- it has its bit in l's mask, which the signing keeps clear.
  have pos : q.pos = l := by
    rcases Nat.lt_trichotomy q.pos l with lt | equal | gt
    · exact absurd (same.trans hla) (first _ lt)
    · exact equal
    · have bit := (testBit_chainMask G l q.pos hl).mpr ⟨gt, pos_lt, same⟩
      have clear := valid.clear
      rw [meq, mask, bit] at clear
      contradiction
  refine ⟨q, member, geq, same.trans hla, by rw [pos]; exact first, ?_⟩
  intro j hj hs
  rcases Nat.lt_trichotomy j l with lt | equal | gt
  · exact absurd hs (first _ lt)
  · rw [equal, ← pos]
    exact valid.own
  · apply valid.covered
    rw [meq, mask]
    exact (testBit_chainMask G l j hl).mpr ⟨gt, hj, hs.trans hla.symm⟩

end GroupAuth
