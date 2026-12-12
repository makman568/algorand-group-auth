# One Signature per Sender per Group

A LogicSig program that lets one signature authorize every transaction an
Algorand account sends in an atomic group, with a specification, a Lean proof
that it is as sound as one signature per transaction, and conformance vectors.

It is for accounts whose signatures are large, such as hash-based
post-quantum signatures of several kilobytes. With one signature per
transaction, two transactions from such an account fill a 16-transaction
group. To get around this limit, this scheme instead needs only one signature from the account per group, however
many transactions it sends there. It rests on two things Algorand provides:
a LogicSig program can read every transaction in its group, and a group is
accepted or refused as a whole. The account's first transaction in the group,
the leader, verifies a signature over its own transaction ID and the positions
of the account's later transactions; each later one, a follower, checks only
that no earlier transaction from the account rekeys or closes it.

## Contents

- **[`SPEC.md`](SPEC.md):** the specification: the messages, the program and a
  reference implementation in TEAL, what a signer must do, the assumptions, the
  theorem, why each guard is needed, and the alternatives considered.
- **[`proof/`](proof/README.md):** the Lean 4 proof, core Lean only.
- **[`vectors/perSenderGroup.json`](vectors/perSenderGroup.json):** the group
  program's decision at every position of 5,583 groups, generated from the
  proof's own definitions. `SPEC.md` section 8 says how to check a program
  against them.

## The result

**A transaction the chain accepts under a key's group program is one the
signer approved under that key, in that group.** The same holds for the
per-transaction program, from fewer assumptions. The group program needs, in
addition, collision resistance of its message and of program addresses, a
signer that builds the follower mask from what it approved, and one fact about
Algorand that per-transaction signing doesn't: an account's authorizer changes
within a group only through a rekey or close-out from it, or through the
application that holds it. `SPEC.md` section 7 states what is and isn't
covered.

## Building

```
cd proof
lake build
```

CI builds the proof with a pinned toolchain, checks every axiom pin, and
regenerates the vectors.
