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
| `testBit_chainMask` | `GroupAuth/Mask.lean` | `propext`, `Quot.sound` |
| `chainMask_lt` | `GroupAuth/Mask.lean` | `propext`, `Quot.sound` |
| `chainMaskU64_toNat` | `GroupAuth/Mask.lean` | `propext`, `Quot.sound` |
| `scan_eq_some` | `GroupAuth/Scan.lean` | `propext`, `Quot.sound` |
| `scan_branch` | `GroupAuth/Scan.lean` | `propext`, `Quot.sound` |
| `perSenderGroupAccepts_outcome` | `GroupAuth/Outcome.lean` | `propext` |
| `perSenderGroup_assumptions_consistent` | `GroupAuth/Witness.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `dyn_moves` | `GroupAuth/Witness.lean` | `propext` |
| `mask_clause_needed` | `GroupAuth/Controls.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `auth_stable_needed` | `GroupAuth/Controls.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `grouped_needed` | `GroupAuth/Controls.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `group_id_clause_needed` | `GroupAuth/Controls.lean` | `propext`, `Quot.sound` |
| `distinct_needed` | `GroupAuth/Controls.lean` | `propext`, `Classical.choice`, `Quot.sound` |
| `size_guard_needed` | `GroupAuth/Controls.lean` | `propext`, `Quot.sound` |
| `perSenderGroupAcceptsUpTo_max` | `GroupAuth/Controls.lean` | `propext` |

- **`perTxn_sound`, `perSenderGroup_sound`:** the two theorems. The comparison
  is in their hypotheses: `Common` is what both need, `PerSenderGroupChain`
  what the group program needs beyond it, and `PerSenderGroupSigner` its
  counterpart of `PerTxnSigner`. The TEAL signature verifier is the same
  function, `Env.verify`, in both, so its soundness, part of
  `Common.unforgeable`, cancels out.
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
- **The negative controls:** each is a model that meets every other
  assumption, in which the chain accepts a position the signer never approved.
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
  - **`distinct_needed`:** the same transaction twice. One TxID names both
    positions.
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
whole environment. `SPEC.md` section 6 explains them.

| `SPEC.md` | Lean |
|---|---|
| Unforgeability | `Common.unforgeable` |
| TxID collision resistance | `Common.txid_cr` |
| Collision resistance across domains | no field of its own: it lets a signer that signs other hashes with `K` meet the last branch of `PerTxnSigner.signs_approved` and of `PerSenderGroupSigner.signs_approved` |
| Group-auth message collision resistance | `PerSenderGroupChain.groupMsg_inj` |
| Program-address collision resistance | `PerSenderGroupChain.progAddr_inj` |
| No native authorization for a program's address | `PerSenderGroupChain.native_not_prog` |
| Programs and applications apart | `PerSenderGroupChain.prog_not_app`, `PerSenderGroupChain.native_not_app` |
| A stable authorizer | `PerSenderGroupChain.auth_stable` |
| S1, S2 and S3 | `PerSenderGroupSigner.signs_approved` |
| The per-transaction signer | `PerTxnSigner.signs_approved` |
| Algorand's acceptance of a group | `Env.accepts` |

`Env.accepts` holds the chain's group rules: a group ID on every group of more
than one (`grouped`), no transaction twice (`distinct`), and each position's
program accepting it with its authorizer its sender's in the state the earlier
positions leave (`positions`). `Group.grouped` also tells a lone transaction
sent ungrouped from one sent as a group of one: their TxIDs differ.

## The program in the model

`Prog.perTxn K host` and `Prog.perSenderGroup K host` are a key's programs: the
signature check, then a composition's rules, `Env.hostOk`, which no proof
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
- **`GroupAuth/Soundness.lean`:** the assumptions and the two theorems.
- **`GroupAuth/Witness.lean`:** the consistency witness.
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
