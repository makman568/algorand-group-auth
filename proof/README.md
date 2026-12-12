# The Lean proof

A Lean 4 proof that the group program in [`SPEC.md`](../SPEC.md), which signs
once per sender per group, gives the same authorization guarantee as one
signature per transaction. It needs only core Lean, no Mathlib.

## What is proved

Both soundness theorems prove the same property: **a transaction the chain
accepts under key `K`'s program, plain or composed, is one the signer approved
under `K`, in that group.**

| Theorem | File | Axioms |
|---|---|---|
| `perTxn_sound` | `GroupAuth/Soundness.lean` | `propext` |
| `perSenderGroup_sound` | `GroupAuth/Soundness.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `leader_covers_sender` | `GroupAuth/Soundness.lean` | `propext`, `Quot.sound` |
| `protected_at_entry` | `GroupAuth/Soundness.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `one_signing_at_entry` | `GroupAuth/Execution.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `testBit_chainMask` | `GroupAuth/Mask.lean` | `propext`, `Quot.sound` |
| `chainMask_lt` | `GroupAuth/Mask.lean` | `propext`, `Quot.sound` |
| `chainMaskU64_toNat` | `GroupAuth/Mask.lean` | `propext`, `Quot.sound` |
| `scan_eq_some` | `GroupAuth/Scan.lean` | `propext`, `Quot.sound` |
| `scan_branch` | `GroupAuth/Scan.lean` | `propext`, `Quot.sound` |
| `perSenderGroupAccepts_outcome` | `GroupAuth/Outcome.lean` | `propext` |
| `perSenderGroup_assumptions_consistent` | `GroupAuth/Witness.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `dyn_moves` | `GroupAuth/Witness.lean` | `propext` |
| `local_protection_witness` | `GroupAuth/Witness.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `one_signing_witness` | `GroupAuth/Witness.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `mask_clause_needed` | `GroupAuth/Controls.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `auth_stable_needed` | `GroupAuth/Controls.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `grouped_needed` | `GroupAuth/Controls.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `group_id_clause_needed` | `GroupAuth/Controls.lean` | `propext`, `Quot.sound` |
| `clear_bit_needed_without_distinct` | `GroupAuth/Controls.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `size_guard_needed` | `GroupAuth/Controls.lean` | `propext`, `Quot.sound` |
| `perSenderGroupAcceptsUpTo_max` | `GroupAuth/Controls.lean` | `propext` |

- **`perTxn_sound`, `perSenderGroup_sound`:** the two theorems. The comparison
  is in their hypotheses: `Common` is what both need, `PerSenderGroupChain`
  what the group program needs beyond it, and `PerSenderGroupSigner` its
  counterpart of `PerTxnSigner`. Of Algorand's group rules, `perTxn_sound`
  takes `Env.accepts` and `perSenderGroup_sound` only `Env.authorized`,
  without the rule against a transaction twice. The TEAL signature verifier
  is the same function, `Env.verify`, in both, so its soundness, part of
  `Common.unforgeable`, cancels out.
- **`leader_covers_sender`:** the step both group theorems end in. Once the
  sender's first position runs the program, its signature covers every
  position from the sender. A later copy of the leader's transaction can't
  pass for the signed position: the leader's mask holds its bit, and S1 keeps
  the signed position's own bit clear.
- **`protected_at_entry`:** for an account the program authorizes when the
  group starts, every position from it is approved, those authorized another
  way after a rekey included. In place of `PerSenderGroupChain` it takes
  `GroupMsgBinding`, `ProgramProtection` of that program's address alone, and
  a stable authorizer for the account while other senders transact.
- **`one_signing_at_entry`:** for the same account, one signing approved
  every position from it. It takes the group-auth messages signed with `K`,
  each with the positions approved for it (`Signing`), and premises about one
  execution. Each signing meets the required consequences of S1 and S2,
  and the digests the group's leaders verify were signed, are apart from
  the other messages and bind their TxIDs and groups (`Execution`). The
  ledger premises concern only the positions up to the account's first
  (`AtEntry`). `protected_at_entry`
  names no signing, and its cryptographic premises hold of every message.
- **`testBit_chainMask`, `chainMask_lt`:** the mask loop, over the natural
  numbers, sets bit `j` exactly for each position after the leader from its
  sender, and stays below `2 ^ size`.
- **`chainMaskU64_toNat`:** the program's uint64 mask, transcribed from the
  reference program, equals that mask in a group of at most 64.
- **`scan_eq_some`:** the program's scan loop, transcribed from the reference
  program, finishes exactly when no earlier transaction from the sender rekeys
  or closes, and leaves its flag set exactly when there is an earlier one.
- **`scan_branch`:** the program's branch on that flag, with the loop replaced
  by what it computes. `perSenderGroupAccepts_iff` applies it to
  `perSenderGroupAccepts`, the form `perSenderGroup_sound` reads.
- **`perSenderGroupAccepts_outcome`:** `perSenderGroupAccepts` is exactly
  `outcome`, the decision the conformance vectors record.
- **`perSenderGroup_assumptions_consistent`:** a concrete model meets every
  assumption `perSenderGroup_sound` uses, with an accepted group in which a
  follower runs, so the theorem isn't vacuous. Its TxIDs cover the group only
  when it carries its group ID, as the chain's do.
- **`dyn_moves`:** in that group the authorizers move. An account is rekeyed
  out, one closes, an application moves an account it holds onto the key, two
  accounts run the key's programs, and a transaction is authorized natively.
- **`local_protection_witness`:** `protected_at_entry` applied to a composed
  program in a model where an unrelated application's address can be signed
  for natively, so `PerSenderGroupChain` fails.
- **`one_signing_witness`:** `one_signing_at_entry`'s hypotheses hold in the
  witness's execution for an account under a composed program that another
  sender's transactions precede, and one signing approved both of its
  positions.
- **The negative controls:** each is a model that meets every other
  assumption, in which the chain accepts a position the signer never approved;
  some use groups consensus refuses.
  - **`mask_clause_needed`:** the signer approves each leader and not the
    positions in its mask.
  - **`auth_stable_needed`:** an account's authorizer moves onto the program
    with no rekey, so a native transaction stands in for the leader.
  - **`grouped_needed`:** the chain accepts a larger group without its group
    ID. A lone transaction's TxID covers it alone, so its signature is
    accepted inside the group.
  - **`group_id_clause_needed`:** the signer signs for a position of a larger
    group without its group ID. That TxID covers the transaction alone, so the
    chain accepts the transaction sent alone, which the signer never approved.
  - **`clear_bit_needed_without_distinct`:** the same transaction twice, and
    a signer that sets the signed position's own bit. The message it signs for
    position 1 is the one position 0 verifies. Algorand's rule against a
    transaction twice would stop it too.
  - **`size_guard_needed`:** a leader that accepts a group of 65 from one
    account. Its uint64 mask leaves out position 64, so a signer that approved
    the leader and every position in the mask leaves 64 unapproved, and the
    chain accepts it. The control's check differs from the program's only in
    its bound (`perSenderGroupAcceptsUpTo_max`).

No proof uses `sorry` or adds an axiom. `GroupAuth/Axioms.lean` pins each
theorem's `#print axioms` output with `#guard_msgs`, so `lake build` fails if
one, or anything it rests on, comes to rest on `sorryAx` or on any axiom
beyond Lean's standard `propext`, `Classical.choice` and `Quot.sound`.

## The assumptions

Each is a field of a structure the theorems take as a hypothesis; none is a
global axiom. `Common`, `PerTxnSigner` and `PerSenderGroupSigner` are stated
for the one key `K` the theorem is about; `PerSenderGroupChain` holds over the
whole environment, and `ProgramProtection` of one program's address. They
idealize the hashes and signatures, as `SPEC.md` section 7.3 says; section 6
explains them. `Execution` and `AtEntry`, which `one_signing_at_entry` takes
instead, are stated only of one group's execution, so a real scheme can meet
them.

| `SPEC.md` | Lean |
|---|---|
| Unforgeability | `Common.unforgeable` |
| TxID collision resistance | `Common.txid_cr` |
| Collision resistance across domains | no field of its own: it lets a signer that signs other hashes with `K` meet the last branch of `PerTxnSigner.signs_approved` and of `PerSenderGroupSigner.signs_approved` |
| Group-auth message collision resistance | `PerSenderGroupChain.groupMsg_inj`, a `GroupMsgBinding` |
| The program's own address, for an account under it when the group starts | `ProgramProtection` |
| Program-address collision resistance | `PerSenderGroupChain.progAddr_inj` |
| No native authorization for a program's address | `PerSenderGroupChain.native_not_prog` |
| Programs and applications apart | `PerSenderGroupChain.prog_not_app`, `PerSenderGroupChain.native_not_app` |
| A stable authorizer | `PerSenderGroupChain.auth_stable` |
| S1, S2 and S3 | `PerSenderGroupSigner.signs_approved` |
| The per-transaction signer | `PerTxnSigner.signs_approved` |
| Algorand's acceptance of a group | `Env.accepts`; the group theorems take `Env.authorized` |
| The premises about one execution (section 7.1) | `Execution`, `AtEntry` |

`Env.accepts` holds the chain's group rules: a group ID on every group of more
than one (`grouped`), no transaction twice (`distinct`), and each position's
program accepting it with its authorizer its sender's in the state the earlier
positions leave (`positions`). `Env.authorized` is the first and last, and
`hacc.toauthorized` gets it from `hacc : Env.accepts …`. `Group.grouped` also
tells a lone transaction sent ungrouped from one sent as a group of one: their
TxIDs differ.

`PerSenderGroupSigner` takes three consequences of S1: the signer approved the
signed position, left its bit clear, and approved every position whose bit is
set. That it builds the mask from what it approved, as S1 requires, is the
signer's to show.

## The program in the model

`Prog.perTxn K host` and `Prog.perSenderGroup K host` are a key's programs: the
program's check, then a composition's rules, `Env.hostOk`, which no proof
needs. The group check, `Env.perSenderGroupAccepts`, is built from two
transcriptions of the reference program:

- **The scan loop,** `scanLoop` and `scan` in `GroupAuth/Scan.lean`, step by
  step: `none` is a failed `assert`.
- **The mask loop,** `maskLoopU64` and `chainMaskU64` in `GroupAuth/Mask.lean`,
  in the program's uint64 arithmetic, which wraps. `none` is the final `shl`
  failing on a shift of 64 or more, for a leader at position 63 or later.

The rest, the branch on the scan's flag, the size check and the message, is
written into `perSenderGroupAccepts` from the program.
`perSenderGroupAccepts_outcome` restates the whole check as `outcome`, which
the vectors record, so a program that agrees with the vectors agrees with
`perSenderGroupAccepts` on those groups.

**The mask's width.** `chainMaskU64_toNat` proves the uint64 mask equals the
specification's in a group of at most 64. Past 64 it does not: the doubling
shifts a follower at position 64 or later out of the mask. The leader refuses
a group of more than 16 (`maxGroup` in `GroupAuth/Chain.lean`), so the mask
always fits; the lemma needs only 64, so the bound leaves room.

## Files

- **`GroupAuth/Basic.lean`:** transactions (sender, `RekeyTo` set,
  `CloseRemainderTo` set, and an opaque body) and groups as finite lists, with
  whether they carry a group ID.
- **`GroupAuth/Mask.lean`:** the mask loop over the natural numbers and in
  uint64, and its theorems.
- **`GroupAuth/Scan.lean`:** the scan loop and what it computes.
- **`GroupAuth/Chain.lean`:** Algorand's acceptance of a group, and the
  programs.
- **`GroupAuth/Outcome.lean`:** the check's decision at a position.
- **`GroupAuth/Soundness.lean`:** the assumptions and the theorems.
- **`GroupAuth/Execution.lean`:** one signing, from premises about one
  execution.
- **`GroupAuth/Witness.lean`:** the consistency witnesses.
- **`GroupAuth/Controls.lean`:** the negative controls.
- **`GroupAuth/Axioms.lean`:** the pinned axioms.
- **`Vectors.lean`:** prints `vectors/perSenderGroup.json`.

## Building

The toolchain is pinned in `lean-toolchain`. In this directory:

```
lake build
```

A clean build means every proof checks and every axiom pin holds. To list the
axioms a theorem rests on:

```
printf 'import GroupAuth\n#print axioms GroupAuth.perSenderGroup_sound\n' | lake env lean --stdin
```

To regenerate the vectors:

```
lake env lean --run Vectors.lean > ../vectors/perSenderGroup.json
```

CI does both and fails if the vectors differ from the ones committed.
