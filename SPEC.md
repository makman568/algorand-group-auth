# One Signature per Sender per Group: Group Authorization for Algorand LogicSig Accounts

**Version:** 1.0.0. The version names the protocol: the programs, the
messages, the parameters and the signer requirements. A change to any of them
is a new version. Explanation, the proof's presentation and wording are not
part of the design and do not change it.

This document specifies a LogicSig program that signs once per sender per
group: one signature authorizes every transaction one account sends in an
Algorand atomic group, where the usual program needs a signature on each.
Each account in the group that uses the program carries its own signature.
The document states what a signer must do for the scheme to be sound, what it
assumes of the chain and the cryptography, and the theorem a Lean proof in
this repository establishes: a transaction the chain accepts under the program
is one the signer approved, exactly as with one signature per transaction.

## Contents

1. [Introduction](#1-introduction)
2. [Parameters](#2-parameters)
3. [Messages](#3-messages)
4. [Programs](#4-programs)
5. [Signer requirements](#5-signer-requirements)
6. [Assumptions](#6-assumptions)
7. [Security](#7-security)
8. [Conformance](#8-conformance)
9. [Alternatives considered](#9-alternatives-considered)
- [Appendix A. A malicious client, step by step](#appendix-a-a-malicious-client-step-by-step)
- [References](#references)

## 1. Introduction

### 1.1 Problem

Algorand authorizes each transaction on its own. A LogicSig account whose
program checks a signature over the transaction's own ID (its TxID) carries a
signature on every transaction it sends. With a small signature that costs
little. With a large one, such as a hash-based post-quantum signature of
several kilobytes (7,856 bytes for SLH-DSA-SHA2-128s), it does not fit:
LogicSig bytes and opcode cost are budgeted per transaction and pooled across
the group, and a group holds at most 16 transactions. Each such signature
takes about eight transactions' worth of the pool, so two transactions from
the account fill a whole group, and an application interaction that needs
three or more cannot be made at all.

### 1.2 Idea

One signature covers every transaction one account sends in the group:

- **The leader,** the account's first transaction in the group, verifies a
  signature over a message that binds its own TxID and the positions of the
  account's later transactions in the group (its *follower mask*). When the
  transaction is grouped, its TxID covers the group ID, which commits to every
  transaction in the group.
- **A follower,** any later transaction from the account, checks no signature.
  It passes when an earlier transaction in the group is from the account and
  none of the account's earlier transactions rekeys it or closes it out.

The group is accepted only if every transaction passes. The account's first
transaction has no earlier one, so it takes the leader path; and with no rekey
or close-out before a follower, the account's authorizer is the same program
at the follower as at the leader. So every follower rests on a leader that
verified the signature, and that signature names the follower's position.

**The unit is one sender in one group.** Leader and follower are roles of one
account's transactions, decided by their `Sender` alone:

- Two accounts authorized by the same program, or by programs of the same key,
  each have their own leader, mask and signature in a group: each leader's
  TxID commits to its own `Sender`. Section 9 says why a signature over the
  bare group ID would not do.
- A follower relies only on its own account's leader. The scan and the mask
  read only positions whose sender is its own.
- The signature binds the whole group, since the leader's TxID covers the
  group ID, but it authorizes only its own account's transactions. Other
  accounts' transactions authorize by their own keys or programs.

### 1.3 What it costs against one signature per transaction

- **Per-transaction isolation leaves consensus.** With one signature per
  transaction, a signature over one TxID can never authorize another
  transaction, whatever the signer gets wrong. Here the leader's signature
  reaches every transaction from the account in the group, and a follower's
  program is public and takes no signature. The follower mask puts the
  signer's approval of each follower back on chain (section 5), but the
  signer's own bookkeeping now carries more of the guarantee.
- **The program reasons across the group.** A follower rests on an induction
  over the group's earlier transactions, not on a check of its own transaction
  alone. That induction needs an assumption about Algorand that per-transaction
  signing never needs: an account's authorizer changes within a group only in
  the ways section 6 lists.
- **No partial signing.** The signer signs once for all of the account's
  transactions in the group, so it must approve them together.
- **A rekey or close-out only as the account's last transaction under the
  program in the group.** A follower after one is refused. A later transaction
  the account authorizes another way, such as by the new authorizer after a
  rekey, doesn't run the program.
- **No rekey to the program and spend under it in one group.** A rekey in the
  group is an earlier transaction from the sender with `RekeyTo` set, so the
  spending transaction's scan fails, even where it would be the leader. The
  account spends under the program from a later group. An application that
  holds the account can rekey it by an inner transaction instead; the
  account's first transaction then sees no earlier one from it, and must
  verify as the leader.
- **Checking a follower offline needs the whole group:** its leader, the
  earlier transactions' `RekeyTo` and `CloseRemainderTo`, and the leader's
  message.

### 1.4 Conventions

The key words MUST, MUST NOT, SHOULD and MAY are to be read as in BCP 14
(RFC 2119, RFC 8174) when they appear in capitals. Positions in a group count
from 0, as the mask's bits do. `||` is byte concatenation and
`uint64_be(x)` the eight-byte big-endian encoding of `x`.

*The account* is the `Sender` the transactions in question share; *the sender*
means the same. *The group program* is the one this document specifies, which
signs once per sender per group, and *the per-transaction program* the usual
one, which signs every transaction. **perTxn** represents the original
per-transaction signing scheme; **perSenderGroup** represents the new
per-sender-per-group signing scheme.

A group's transactions are its top-level transactions, its positions. Inner
transactions are part of the ledger effects of the application call that
issues them; the theorems make no claim that the signer approved them, such as
those an application sends from an account rekeyed to it earlier in the group.

## 2. Parameters

A deployment fixes:

- **`TAG`, the domain tag:** a byte string that starts every group-auth
  message's hash input (section 3). It is part of the program's bytes, so it
  fixes every account address the program authorizes; changing it is a new
  program. It MUST be the same for every message a key signs under the scheme,
  and it MUST keep group-auth messages apart from every other message the key
  signs (requirement S3 in section 5). It MUST NOT start with `"TX"`, `"TG"` or
  any other prefix Algorand uses for hashed or signed data. A tag of the form
  `<NAME>_GROUP_AUTH_V1`, in ASCII, meets that when `<NAME>` doesn't itself
  start with such a prefix. The vectors in this repository
  don't depend on it.
- **The signature scheme and its verifier, `VERIFY`:** TEAL that pushes the
  message by `callsub group_auth_msg`, reads the signature from the first `s`
  arguments, and leaves 1 when it verifies under the key's public key, embedded
  in the program, and 0 or a failure otherwise. `s` is the scheme's number of
  signature slots: a TEAL byte string holds at most 4,096 bytes, so a larger
  signature is split over several arguments. For Ed25519, `s = 1` and

  ```
  callsub group_auth_msg
  arg 0
  pushbytes 0x<public key>
  ed25519verify_bare
  ```

  `ed25519verify_bare` verifies the raw message, where `ed25519verify` would
  verify `"ProgData" || program address || message`. A hash-based scheme's
  verifier is a longer TEAL program with the same contract.

Fixed by this version:

- **`MAX_GROUP = 16`:** the largest group a leader accepts.
- **AVM version 4 or later** for the group check, which uses `callsub`, `shl`
  and backward branches. The verifier may need a later one: `ed25519verify_bare`
  is version 7.

## 3. Messages

- **TxID:** `SHA512/256("TX" || msgpack(txn))`. It covers every field of the
  transaction, its `Sender` and its `Group` field included, but not its
  LogicSig, program or arguments.
- **Group ID:** the hash of the TxIDs of a group's transactions, taken with
  their `Group` fields empty, in order. Each transaction of a group of more
  than one carries it in its `Group` field, and the chain recomputes it. A lone
  transaction can be sent ungrouped (`Group` zero) or as a group of one, and
  the two have different TxIDs.
- **Follower mask** of the leader at position `l` of group `G`: the 64-bit
  value with bit `j` set exactly for each position `j > l` whose sender is
  position `l`'s. Bits `0` to `l` are clear. A group of at most 16
  transactions fits.
- **Group-auth message:**

  ```
  GM(txid, mask) = SHA512/256(TAG || txid || uint64_be(mask))
  ```

  The leader's signature is over `GM(TxID_l, mask_l)`. With a fixed tag the
  input has a fixed length, `len(TAG) + 40` bytes, so distinct pairs give
  distinct inputs.

Examples, with `TAG = "EXAMPLE_GROUP_AUTH_V1"` (21 bytes):

| `txid` (hex) | `mask` | `GM(txid, mask)` (hex) |
|---|---|---|
| `000102…1e1f` (bytes 0 to 31) | `0x0000000000000000` | `486398b981b4719518187a14478261a1bd60445f16eda36a8724c205568e29bf` |
| `000102…1e1f` (bytes 0 to 31) | `0x000000000000001e` | `5de0b89fc98a458a72e53fceebdc142a5af9adec84f2bc90efb0ba3c05db3633` |
| `ffff…ffff` (32 bytes) | `0x8000000000000000` | `5465d80c632f29f13ca74eaf3036ab70e38f9ac8c9cc150a5c50cfc16b0b06b0` |

## 4. Programs

A key `K` has a per-transaction program and a group program. Each is either
*plain*, its check alone (section 4.1 or 4.2), or *composed*: that check, then
rules of the composition's own, such as spending limits or a second signature.
A composed program MUST accept only where its check accepts, on every path:
for the group program, the leader check at a leader and the follower check at
a follower.
A program's address is `SHA512/256("Program" || bytecode)`. It authorizes its
own account and any account rekeyed to it.

The group program MUST be used only in that way, as a contract account: it
MUST NOT be signed as a delegated LogicSig. A delegated LogicSig runs the
program for an account that still authorizes by its own key, so the account's
first transaction in a group can be signed with that key, and the delegated
program then passes every later one from the account as a follower, with no
signature from `K`. The per-transaction program has no such hazard: every
transaction it accepts carries `K`'s signature over its own TxID. The proof
treats a delegated LogicSig as authorization by the signing account, outside
the theorem.

### 4.1 The per-transaction program (perTxn)

The baseline: arguments `0` to `s - 1` verify as `K`'s signature over the
transaction's own TxID. It is what the group program is compared with.

In pseudocode, where `verify(K, m, sig)` returns true when `sig` verifies as
`K`'s signature over `m` (and false or a failure otherwise), and
`args[0 .. s - 1]` is arguments `0` to `s - 1` inclusive:

```
perTxn(G, i, args):
    return verify(K, G[i].TxID, args[0 .. s - 1])
```

### 4.2 The group program (perSenderGroup)

At position `i` of group `G`, the group check decides, before it reads any
argument:

1. **Scan.** For each position `k < i` in order whose sender is position `i`'s,
   fail if `RekeyTo` is set, then fail if `CloseRemainderTo` is set. Note
   whether there was any such position.
2. **Follower.** If there was one, accept.
3. **Leader.** Otherwise fail if the group holds more than `MAX_GROUP`
   transactions. Then compute the follower mask (section 3) and accept exactly
   when arguments `0` to `s - 1` verify as `K`'s signature over
   `GM(TxID_i, mask)`.

In pseudocode, where `assert` fails the program immediately:

```
perSenderGroup(G, i, args):
    found = false
    for k = 0 to i - 1:
        if G[k].Sender == G[i].Sender:
            assert G[k].RekeyTo == ZeroAddress
            assert G[k].CloseRemainderTo == ZeroAddress
            found = true

    if found:
        return true                        // follower

    assert len(G) <= MAX_GROUP             // leader
    mask = 0                               // uint64
    for j = i + 1 to len(G) - 1:
        if G[j].Sender == G[i].Sender:
            mask |= 1 << j
    return verify(K, GM(G[i].TxID, mask), args[0 .. s - 1])
```

Leaders and followers are per sender (section 1.2): the check groups
transactions by `Sender` alone, never by authorizer or key. Two accounts
authorized by the same program in one group each have their own leader, mask
and signature, since each leader's TxID commits to its own `Sender`.

The scan refuses any `RekeyTo` or `CloseRemainderTo` on an earlier transaction
from the sender, even one that rekeys the account back to itself or to the
same program, which keeps the rule to a field compared with the zero address.
It doesn't read `AssetCloseTo`: closing out an asset holding leaves the
account and its authorizer in place.

The decision is one of three outcomes: *fault* (the program fails whatever
the arguments), *follower* (it accepts whatever the arguments), or *leader
with mask `m`* (it accepts exactly when the arguments verify over
`GM(TxID_i, m)`). A composed program applies its own rules after the check, at
followers as at leaders.

Why the leader bounds the group: the mask has one bit a position in a uint64.
The reference program builds it by shifting left once per later position,
which wraps, so a follower at position 64 or later would drop out of the mask
without failing. The leader's own check keeps every group it signs for within
the mask, whatever consensus allows. Consensus allows 16 today, so the check
refuses no group the chain would otherwise accept. The proof of the mask holds
up to 64, but the reference program's last shift, by the leader's position
plus one, fails for a leader at position 63. A later version could raise the
bound to 63 with the program unchanged.

### 4.3 Reference program

The group check as TEAL. It leaves one boolean. `<TAG>` is the domain tag in
hex, `<VERIFY>` the scheme's verifier (section 2).

```
// Group authorization. A follower, a later transaction from this sender,
// needs no signature: no earlier one from the sender may rekey or close the
// account, so its first transaction ran this program as the leader.
// Stack: found, index.
pushint 0
pushint 0
group_auth_loop:
dup
txn GroupIndex
<
bz group_auth_scanned
dup
gtxns Sender
txn Sender
==
bz group_auth_next
dup
gtxns RekeyTo
global ZeroAddress
==
assert
dup
gtxns CloseRemainderTo
global ZeroAddress
==
assert
swap
pop
pushint 1
swap
group_auth_next:
pushint 1
+
b group_auth_loop
group_auth_scanned:
pop
bnz group_auth_follower
// The leader verifies its signature over GM(TxID, mask).
<VERIFY>
b group_auth_done
// GM on chain. A group of more than 16 is refused, so the mask fits a
// uint64. The mask loop walks down from the last position to the one after
// the leader, shifting the mask left and adding a bit for each transaction
// from the sender, then shifts it to the positions.
// Stack: prefix, mask, index.
group_auth_msg:
pushbytes 0x<TAG>
txn TxID
concat
pushint 0
global GroupSize
dup
pushint 16
<=
assert
group_auth_mask_loop:
pushint 1
-
dup
txn GroupIndex
>
bz group_auth_mask_done
swap
pushint 1
shl
swap
dup
gtxns Sender
txn Sender
==
bz group_auth_mask_loop
swap
pushint 1
+
swap
b group_auth_mask_loop
group_auth_mask_done:
pop
txn GroupIndex
pushint 1
+
shl
itob
concat
sha512_256
retsub
group_auth_follower:
pushint 1
group_auth_done:
```

A plain group program is `#pragma version 4` or later, as the verifier needs,
then this fragment: the boolean it leaves is the program's result. A composed
one asserts the boolean and then runs its rules. The fragment's labels take
the `group_auth_` prefix, which the rest of the program MUST NOT use. It uses
no scratch slots.

**Arguments.** The leader's signature fills arguments `0` to `s - 1`. A plain
follower needs no arguments; in a composed program, a follower passes those
`s` slots empty, so the composition's own arguments start at `s` at every
position.

Other programs MAY implement the check differently. One conforms when it makes
the same decision at every position (section 8).

### 4.4 Costs (informative)

Opcode costs of the reference fragment, the verifier's own opcodes excluded. The scan costs
12 a position before this one, 26 when that position is the account's. The
mask loop runs only on the leader and costs 15 a position after it, 20 when
that position is the account's.

- **Leader** with `k` positions before it, `m` after it, `f` of them the
  account's: `78 + 12k + 15(m - f) + 20f`, at most 378, as the first of
  sixteen of the account's transactions. 45 of it is the message's hash and 4
  the size check.
- **Follower** at position `i` with `e` of the earlier positions the
  account's: `9 + 12i + 14e`, at most 399.
- **Arguments:** the leader carries the signature; a plain follower carries
  none, and a composed follower carries the signature slots empty plus what
  its composition's rules read.

So `N` of the account's transactions need one signature, where the
per-transaction program needs `N`.

## 5. Signer requirements

The *signer* holds `K` and decides, by whatever procedure it runs, which
transactions may be signed for with it. It *approves* position `j` of group
`G` under `K` when it so decides. The theorem in section 7 holds for any
signer that meets S1 to S3.

- **S1, the mask from what was approved.** The signer MUST sign a group-auth
  message with `K` only as `GM(TxID_l, M)` for a position `l` of a group `G`
  that it approved under `K`, with every position whose bit is set in `M` one
  it approved under `K` in `G`. It MUST build `M` from the positions it
  approved, never from the group's transactions: a bit for each position after
  `l`, from `l`'s sender, that it approved under `K`, and no other. Bits `0` to
  `l`, `l`'s own included, stay clear, and positions from other senders stay
  out of `M` even when approved under `K`, since the leader's mask holds only
  its own sender's. A mask built from the group always equals the one the
  leader computes, so the chain could no longer refuse a signature over a
  group in which the signer missed a follower.
- **S2, a group ID on every larger group.** The signer MUST sign only for a
  group whose transactions carry its group ID, or for a lone transaction that
  carries no group ID or its own as a group of one. It computes the ID, or
  recomputes and checks the one it is given, whenever a transaction carries
  one, a lone transaction included. A transaction that carries a larger
  group's ID is a position in that group, and the signer approves it there or
  not at all.
- **S3, domain separation.** Every other message the signer signs with `K`
  MUST differ from every group-auth message. A key used for the group program
  SHOULD sign nothing else. If it signs other hashes, each one's input MUST
  start with a prefix no group-auth message's input starts with; by
  collision resistance across domains (section 6) their hashes then differ
  from every group-auth message. A TxID's input, which starts with `"TX"`,
  meets that, given the tag rules in section 2.

Layered checks, which the theorem doesn't need, but which keep the signer
from signing for a group the chain would refuse and surface a fault in its own
bookkeeping before any signature:

- **S4, the same-sender rule.** Before signing, the signer SHOULD refuse
  unless every transaction in the group from the leader's sender is one it
  approved under `K`, and SHOULD check that `M` equals the mask computed from
  the group.
- **S5, rekeys and close-outs last.** The signer SHOULD refuse a group in which
  a transaction from the sender other than its last rekeys or closes it out.
  Any later transaction from that sender that uses the group program fails its
  scan. One authorized another way, such as by a new authorizer after a rekey,
  is outside the program, but not outside `M`: the leader's mask still holds
  its bit, so the group passes only if the signer approved it.

A LogicSig sits outside every TxID and the group ID. Once the signer returns
the leader's signature, anyone can attach `K`'s public program to any
transaction from the sender in that group, with no argument, and it passes as
a follower. S1 is what makes such a transaction fail: unless the signer
approved its position, its bit is missing from `M`, the leader's message on
chain differs from the one signed, and the whole group is refused. Appendix A
walks through it.

## 6. Assumptions

The theorems assume the following. The cryptographic and signer assumptions
are stated for the one key `K` the theorem is about; the chain's hold over the
whole ledger. None is specific to this scheme's code: they describe the
signature scheme, the hash functions and Algorand, idealized as section 7.3
says. File names are go-algorand's. Section 7.1 also gives a theorem for an
account already under the program when the group starts, which needs the
address assumptions only of that program's address.

**Both programs:**

- **Unforgeability:** a signature that verifies under `K`, through the TEAL
  verifier, is over a message the signer signed with `K`. The verifier is the
  same in both programs, so its soundness cancels out of the comparison.
- **TxID collision resistance,** over lone transactions and over groups of
  more than one transaction that carry their group ID: one TxID is one
  transaction in one group. An ungrouped transaction's TxID covers it alone,
  which is why the chain's group-ID rule matters (below).
- **Collision resistance across domains:** SHA512/256 inputs that start with
  different prefixes, such as a TxID's and a group-auth message's, hash to
  different values. A signer that signs other hashes with `K` rests on it to
  keep them apart from the messages the program checks: TxIDs for the
  per-transaction program (section 7.1), group-auth messages for the group
  program (S3).

**The group program, beyond those:**

- **Group-auth message collision resistance:** `GM(t, M) = GM(t', M')` only
  when `t = t'` and `M = M'`.
- **Program-address collision resistance:** two programs never share an
  address.
- **No native authorization for a program's address:** no signature, of any
  native scheme, post-quantum ones included, multisig or delegated LogicSig
  can be made for it.
- **Programs and applications apart:** no program's address is an
  application's account, and no native authorization can be made for an
  application's account. An application's account is the address of any
  application ID, created or not.
- **A stable authorizer:** an account's authorizer changes within a group only
  through a transaction from it with `RekeyTo` set (`ledger/apply/apply.go`)
  or `CloseRemainderTo` set (`ledger/apply/payment.go`: a close-out deletes
  the account record, its `AuthAddr` included), or, when its authorizer is an
  application's address, through that application's inner transactions
  (`data/transactions/logic/eval.go`). An application's own account is such an
  account.

The stable authorizer is the assumption per-transaction signing never needs.
A consensus change that gave another way to change an account's authorizer
within a group would break the group program and not the per-transaction one,
so each consensus upgrade needs checking against it.

**Algorand's acceptance of a group,** which the proof models directly:

- a group of more than one transaction carries its group ID, which the chain
  recomputes from its transactions (`ledger/eval/eval.go`,
  `TransactionGroup`);
- no transaction appears twice: a TxID already in the block is refused
  (`ledger/eval/eval.go`);
- each position's program, or native signature, accepts it;
- each position's authorizer is its sender's authorizer in the state the
  group's earlier transactions leave, inner transactions included
  (`ledger/eval/eval.go`).

The per-transaction theorem uses all of these (`Env.accepts`); the group
program's need no rule against a transaction twice (`Env.authorized`).

## 7. Security

### 7.1 The theorem

For either program, plain or composed: **a transaction the chain accepts under
key `K`'s program is one the signer approved under `K`, in that group.**

- `perTxn_sound`, the per-transaction program, from unforgeability, TxID
  collision resistance, the chain's group-ID and no-duplicate rules, and a
  signer that signs a TxID with `K` only for a position it approved, in a
  group that carries its group ID, and signs nothing else with `K` that is a
  TxID. Another hash meets that when its input starts with a prefix other than
  `"TX"`, by collision resistance across domains.
- `perSenderGroup_sound`, the group program, from unforgeability, TxID
  collision resistance, the group program's assumptions and Algorand's
  group-ID and position rules in section 6, and a signer meeting S1 to S3,
  which takes the per-transaction signer's place. It needs no rule against a
  transaction twice.
- `protected_at_entry`, the group program for an account it already
  authorizes when the group starts, from fewer assumptions (below).
- `one_signing_at_entry`, the same account, with one signing approving every
  transaction from it and premises about one execution only (below).

The conclusion is the same, so the group program is as sound as the
per-transaction one under those assumptions. A composition's rules only add
conditions, so neither proof needs them, and the theorem holds for every
composition. It says the signer approved the position under `K`, not that it
approved a particular composition or LogicSig arguments, which no TxID
covers. The proof is in [`proof/`](proof/README.md); section 8.2 says what it
checks.

**Proof sketch for `perSenderGroup_sound`.** Suppose the chain accepts group
`G` with position `i` under key `K`'s group program. Its scan passed, so no
earlier transaction from its sender sets `RekeyTo` or `CloseRemainderTo`. Let
`l` be the sender's first transaction in `G` (at or before `i`): `l` was
accepted, so by programs and applications apart its authorizer is not an
application's account, and by the stable-authorizer assumption the sender's
authorizer stays constant from `l` to `i`. By the chain's rule that each
position's authorizer is its sender's in the state before it, at `l` and at
`i`, and by program-address collision resistance and no native authorization
for a program's address, `l` runs that same program; having no earlier
transaction from the sender, it takes the leader path, checks that `G` holds at
most `MAX_GROUP` transactions, and verifies `K`'s signature over
`GM(TxID_l, mask)`. By unforgeability, S1 to S3, collision resistance of `GM`
and TxIDs, and the chain's group-ID rule, the signer signed that message for a
position `l'` of `G` holding `l`'s transaction. `l'` is not before `l`, the
sender's first, nor after it, since `mask` would then hold `l'`'s bit, which
S1 keeps clear; so the signer approved `l` and every position whose bit is set
in `mask`. Since the uint64 mask matches the sender's later positions in any
group of at most 64, and `MAX_GROUP` is 16, the signer approved `i` under `K`
whether `i = l` or `l < i`. The proof's `leader_covers_sender` is the part
from `l` on.

**An account under the program when the group starts.** `protected_at_entry`
starts from the account's authorizer before the group, not from position `i`.
If `K`'s group program authorizes the account then, every transaction from the
account in an accepted group is one the signer approved under `K`, those
authorized another way after a rekey or close-out included. Every transaction
before the account's first in the group is from another sender, so the
program still authorizes the account at `l`, and the sketch above goes on from
there. Beyond unforgeability, S1 to S3, collision resistance of `GM` and
TxIDs, and the chain's group-ID and position rules, that needs only:

- of the program's own address: no other program has it, no native
  authorization can be made for it, and it is no application's account;
- of the account: a transaction from another sender leaves its authorizer as
  it is while that authorizer is no application's account, inner transactions
  included.

It assumes nothing of any other program's or application's address. An
account moved onto the program during the group is outside it; the general
theorem covers that case.

**One signing, in one execution.** `protected_at_entry` concludes that the
signer approved each transaction, not that one signing did: a signer that
approved a group's transactions across two signings meets its premises. Its
cryptographic premises are also idealized, holding of every message (section
7.3). `one_signing_at_entry` takes instead the group-auth messages signed with
`K`, each with the positions the signer approved for it, every other message
signed with `K`, and premises about one execution:

- each signing meets these consequences of S1 and S2: it approved its own
  position, left its bit clear, approved every position whose bit is set, and
  is for a group that carries its group ID if it holds more than one
  transaction;
- each digest a leader under the program verifies is one of those messages
  and no other message signed with `K`; it binds the TxID and mask of any
  signing whose message it equals, and that TxID binds the transaction and
  group;
- the account is under the program when the group starts, other senders'
  transactions leave it there until its first, and at its first, the
  authorization used for the program's address is that program.

It concludes, for an account with a transaction in the group, that one
signing, for that group at the account's first transaction, approved every
transaction from the account. Only the signed digest and the bindings are
cryptographic premises, and a real scheme meets them unless a forgery or a
collision occurs among the digests this execution compares. That no other
message signed with `K` is a leader's digest follows from S3, which rests on
collision resistance across domains for other hashes signed with `K`; an
interface that signs such a digest's bytes breaks it without either event. The
rest are the signer's and the ledger's: the signings listed must be those made
with `K` before the group was accepted, each with the positions approved for
it, and the ledger must meet the conditions above. The lists describe what
happened; nothing needs to be logged.

#### Post-quantum deployment

A post-quantum verifier protects the account only while nothing else can
authorize for the program's address. The general theorem assumes that of
every program's and application's address, and an application's address can
be a valid Ed25519 public key, which a quantum-capable adversary could sign
for. An account kept under the program can rest on `protected_at_entry`
instead, which needs it of the program's address alone. Such an account is
created at the program's address, or rekeyed to it in an earlier group, and
not moved off it since.

Check that address from the final program bytes, the verifier, the
composition and any assembler salt included, before funding the account or
rekeying to it: it must not be a valid Ed25519 public key. If it is, salt the
program, which changes the address, and check again. From TEAL v13
go-algorand's assembler salts programs this way, and the node has a safeguard
of its own at submission, but neither is a consensus rule
([Algorand's post-quantum account guide](https://dev.algorand.co/concepts/accounts/post-quantum/)).
The check covers Ed25519 only: multisig, other native schemes and
program-address collisions rest on their own assumptions.

### 7.2 Why each guard is needed

The proof also shows, by counterexample, that `perSenderGroup_sound` fails
without each of these. Each control is a concrete model that meets every other
assumption and in which the chain accepts a position the signer never
approved; some use groups consensus refuses:

| Removed | What goes wrong |
|---|---|
| The signer's mask clause (S1) | A signer that approves only the leader leaves its followers unapproved, and they pass. |
| The stable authorizer | An account signs its first transaction natively, its authorizer then moves to the program with no rekey, and its second transaction passes as a follower with no signature from `K` at all. |
| The chain's group-ID rule | A lone transaction's signature, over a TxID that covers it alone, is accepted inside a larger group. |
| The signer's group-ID clause (S2) | A signer that approves a position of a larger group without its group ID signs a TxID that covers that transaction alone, and the transaction is accepted sent alone. |
| S1's clear own bit, where a transaction may appear twice | With the same transaction at positions 0 and 1, a signer that approves only position 1 and signs its message with its own bit set (`0x02`) has signed what position 0, the leader, verifies. Algorand refuses a transaction twice, so on chain either rule is enough. |
| The leader's size check | In a group of 65 from one account the uint64 mask leaves out position 64, so a signer that approved the leader and every position in its mask leaves 64 unapproved, and the group is accepted. |

The size control shows the leader needs a bound, not that 16 is the only
safe one: section 4.2 says why 63 would also serve.

### 7.3 What the proof does not cover

- **The link from the TEAL to the model.** The proof transcribes the scan and
  mask loops from the reference program and proves what they compute, and
  `outcome` states the program's decision at a position. That a TEAL program
  makes that decision is tested, not proved: section 8's vectors check it over
  a fixed set of groups. The message's byte layout and the verifier are part of
  an implementation's own tests.
- **The assumptions in section 6.** They are stated, not proved, and the
  cryptographic ones are idealized: no signature verifies but over a message
  the signer signed, and the hashes never collide. Real schemes promise these
  only against bounded adversaries, up to a small chance of failure, so for a
  deployment the theorem holds of each execution with no forgery, no
  collision and no other authorization for the program's address.
  `one_signing_at_entry` states that form for an account under the program
  when the group starts. The proof gives no security level, bound or
  reduction for those events. The ledger enters the model only through
  `Env.step`, inner transactions included; that go-algorand meets section 6
  rests on reading its code.
- **The signer's implementation.** S1 to S3, and the per-transaction signer
  in section 7.1, are hypotheses of the theorems. An implementation shows it
  meets them by its own means, except that keeping its other hashes apart from
  the messages the program checks rests on collision resistance across
  domains (section 6).
- **Liveness.** The theorem says what the chain accepts, not that it accepts
  an honest group. A consistency witness shows the assumptions can all hold
  with a follower accepted, so the theorem isn't vacuous. A second applies
  `protected_at_entry` where an unrelated application's address can be signed
  for natively, so the general assumptions fail. A third meets
  `one_signing_at_entry`'s premises for an account that other senders'
  transactions precede.
- **The AVM's shifts past 64.** The model of the mask in groups past 64
  follows go-algorand's `opShiftLeft`: `shl 1` drops the top bit, and a shift
  of 64 or more fails. Within `MAX_GROUP` neither arises.

## 8. Conformance

### 8.1 Test vectors

[`vectors/perSenderGroup.json`](vectors/perSenderGroup.json) holds the group
check's decision at every position of 5,583 groups. The proof's `outcome` and
`chainMaskU64` produce it (`proof/Vectors.lean`), and
`perSenderGroupAccepts_outcome` proves `outcome` is the check the theorem
reasons about.

```json
{
"format":"group-auth-perSenderGroup-vectors/1",
"maxGroupSize":16,
"groups":[
{"senders":[1,1],"rekeys":[0,0],"closes":[0,0],"outcomes":["leader","follower"],"masks":["0x0000000000000002","0x0000000000000000"]},
...
]
}
```

Each group gives, per position, its sender as a small number, whether
`RekeyTo` and `CloseRemainderTo` are set, the outcome (`"fault"`,
`"follower"` or `"leader"`), and the uint64 mask a leader there computes, or
`null` where the final shift would fail. The groups are:

- every pattern of senders over one to four positions, up to renaming, with
  every combination of `RekeyTo` and `CloseRemainderTo` at every position;
- every pattern over five to seven positions, with neither;
- 32 groups of 16 and 32 of 17 over three senders, from a fixed generator,
  with about one position in eight rekeying and one in eight closing;
- 65 positions from one sender;
- 16 groups of each size from 8 to 15 over four senders, and 16 of 16 and 16
  of 17 over eight, from the same generator;
- at each size from 8 to 17, every position its own sender; one sender, then a
  second at the last two positions; and four senders in turn.

To check a program against them, build each group with a distinct address for
each sender number, a nonzero address in each `RekeyTo` and `CloseRemainderTo`
that is set, and distinct transactions, for example by note. Give groups of up
to 16 their group ID; past 16 SDKs compute none, and a stand-in serves, since
the check reads only the group's size and transactions. Consensus refuses
groups of more than 16, so those vectors need an AVM evaluator run directly,
not a node or a dry run that applies the limit. At each position, run the
program three ways: with no arguments, with a signature over some other
message, and, where `masks[i]` is not null, with a valid signature over
`GM(TxID_i, masks[i])`. A *fault* refuses every run; a *follower* accepts every
run; a *leader* accepts the valid signature and refuses the other two.
`masks[i]` is null only at followers. A follower is attached on chain with no
arguments, so the first run catches a program that reads an argument before it
takes the follower path.

[`test/avm_test.go`](test/avm_test.go) runs that check on go-algorand's AVM,
at a pinned commit, in CI. It assembles the reference program and the Ed25519
verifier from this document and runs every position of the 5,531 groups of at
most 16 the three ways above, with real signatures. It also checks each
accepted run's opcode cost against section 4.4 and the verifier's, signs each
leader's message over a wrong mask, which must be refused, checks that a TEAL
v13 build's address is not a valid Ed25519 public key, and checks that a lone
transaction's signature doesn't serve it sent the other way, ungrouped or as
a group of one. The 52 larger groups need an evaluator without the consensus
limit. The vectors sample groups of 16; the test also runs every placement of
one sender in a group of 16, each of the 65,535 nonempty sets of positions
with the rest from a second sender and neither flag set, and checks that each
leader and follower accepts, at the cost section 4.4 and the verifier give.

### 8.2 The proof

[`proof/`](proof/README.md) is a Lean 4 project, core Lean only. `lake build`
checks every proof, and `GroupAuth/Axioms.lean` pins the axioms each theorem
rests on, so the build fails if any comes to rest on `sorry` or on an axiom
beyond Lean's standard three. CI builds it and regenerates the vectors, and
fails if they differ from the ones committed.

## 9. Alternatives considered

- **Signing the bare group ID.** Two accounts authorized by one program, such
  as the program's own account and one rekeyed to it, would share one
  signature.
- **Signing the group ID and the sender,**
  `SHA512/256(TAG || GroupID || Sender)`, with a zero group ID refused. A lone
  transaction would have no binding of its own, so every spend would have to
  be grouped, and the message names no leader. The leader's TxID binds a lone
  transaction to itself and a grouped one to its group and sender, for any
  signature size, with no extra check.
- **A follower argument naming its leader's position.** Only the named
  transaction would be checked, so a rekey or close-out between it and the
  follower would go unseen. If the account's first transaction is signed by
  its old key, its second rekeys it to the program, and its third runs the
  program naming position 0, the third spends under the program with no
  signature from its key.
- **No follower mask.** The same-sender rule (S4) alone keeps the leader's
  signature from reaching an unapproved follower, but only while every path
  through the signer applies it. A follower checks no signature, so a fault in
  the signer's bookkeeping after the leader would fail open. The mask, built
  from what the signer approved, makes the chain refuse it.
- **A follower count in place of the mask.** The mask holds only positions
  from the sender after the leader, so equal counts mean equal sets, and a
  count saves 4 opcodes a position and the final shift. The mask records the
  positions and is clearer, and its cost is small.
- **A check off chain only.** Comparing the mask with the group before signing
  (S4) catches the same faults at no on-chain cost, unless the check itself is
  lost. The on-chain mask is what survives its loss.
- **Rekeying to a stand-in key within one atomic group:** rekey to a native
  key, run the operation, rekey back. The large signature covers the whole
  group, so the stand-in can sign nothing outside it. It needs the client to
  follow rekeys within a group when it picks each transaction's signer, and
  the stand-in key is a second secret on the signing path.

## Appendix A. A malicious client, step by step

Why S1 matters, and S4 beside it. The attacker controls the client that asks
the signer for a signature: a compromised wallet, a malicious plugin or an
application's front end. Containing such a client is what the signer's
approval is for.

**Setup.** Account `S` is authorized by key `K`'s group program, and the
signer holds `K`. The signer approves an application interaction of four
transactions from `S`. It would refuse a large payment to an unknown address.

**The attack, with S1 and S4 removed.** Here the signer signs over a mask
built from the group, or over none.

1. **The client builds the group:**

   | Position | Transaction |
   |---|---|
   | 0–3 | the application interaction, from `S` |
   | 4 | **`S` pays the attacker** |
   | 5–7 | padding from another account, for the signature's argument bytes |

   It computes the group ID over all eight.
2. **The client asks the signer** to sign positions 0–3 under `K`, and says
   position 4 is another party's transaction, to be signed elsewhere. The
   signer recomputes the group ID, which matches.
3. **The signer approves** positions 0–3 and signs the leader, position 0.
   Position 4 comes back unsigned.
4. **The client attaches `K`'s program** to position 4, with no argument.
   LogicSigs sit outside every TxID, so the group ID and `TxID_0` don't change.
5. **The chain accepts.** Position 0 finds no earlier transaction from `S`, so
   it is the leader, and its signature verifies. Positions 1–4 each find an
   earlier transaction from `S` that neither rekeys nor closes, so each passes
   as a follower. The payment leaves `S` on a signature the signer gave to the
   application interaction.

With one signature per transaction the attack fails at step 5: position 4
needs its own signature over `TxID_4`, which only the signer can make.

**What stops it.**

1. **S4, at step 3:** position 4 is from `S` but not approved under `K`, so the
   signer refuses before signing.
2. **S1, if S4 is missing or wrong:** the signer builds the mask from what it
   approved, positions 1–3: `0x0E`. It signs `GM(TxID_0, 0x0E)`.
3. **The chain, at step 5:** the leader computes the mask from the group,
   positions 1–4: `0x1E`. The message differs from the one signed, the
   signature fails, and the whole group is refused.

## References

- Algorand developer documentation: LogicSig accounts, atomic transaction
  groups, rekeying, and the AVM opcode reference.
- go-algorand: `data/transactions/logic/eval.go`, `ledger/apply/apply.go`,
  `ledger/apply/payment.go`, `ledger/eval/eval.go`.
- NIST FIPS 205, Stateless Hash-Based Digital Signature Standard (SLH-DSA).
- BCP 14: RFC 2119 and RFC 8174.
- The Lean 4 theorem prover, [lean-lang.org](https://lean-lang.org).
