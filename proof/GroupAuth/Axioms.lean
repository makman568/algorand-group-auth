import GroupAuth.Controls
import GroupAuth.Outcome

/-!
# The axioms each theorem rests on

Each pin fails the build if its theorem, or anything it rests on, comes to
rest on `sorryAx` or any other axiom, such as the one `native_decide` adds.
Only Lean's standard `propext`, `Classical.choice` and `Quot.sound` appear.
The pinned theorems are the README's table.
-/

namespace GroupAuth

/-- info: 'GroupAuth.perTxn_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms perTxn_sound

/-- info: 'GroupAuth.perSenderGroup_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms perSenderGroup_sound

/-- info: 'GroupAuth.leader_covers_sender' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms leader_covers_sender

/-- info: 'GroupAuth.protected_at_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms protected_at_entry

/-- info: 'GroupAuth.one_signing_at_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_signing_at_entry

/-- info: 'GroupAuth.testBit_chainMask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms testBit_chainMask

/-- info: 'GroupAuth.chainMask_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms chainMask_lt

/-- info: 'GroupAuth.chainMaskU64_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms chainMaskU64_toNat

/-- info: 'GroupAuth.scan_eq_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scan_eq_some

/-- info: 'GroupAuth.scan_branch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scan_branch

/-- info: 'GroupAuth.perSenderGroupAccepts_outcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms perSenderGroupAccepts_outcome

/-- info: 'GroupAuth.Witness.perSenderGroup_assumptions_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Witness.perSenderGroup_assumptions_consistent

/-- info: 'GroupAuth.Witness.dyn_moves' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Witness.dyn_moves

/-- info: 'GroupAuth.Witness.local_protection_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Witness.local_protection_witness

/-- info: 'GroupAuth.Witness.one_signing_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Witness.one_signing_witness

/-- info: 'GroupAuth.Controls.mask_clause_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Controls.mask_clause_needed

/-- info: 'GroupAuth.Controls.auth_stable_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Controls.auth_stable_needed

/-- info: 'GroupAuth.Controls.grouped_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Controls.grouped_needed

/-- info: 'GroupAuth.Controls.group_id_clause_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Controls.group_id_clause_needed

/-- info: 'GroupAuth.Controls.clear_bit_needed_without_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Controls.clear_bit_needed_without_distinct

/-- info: 'GroupAuth.Controls.size_guard_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Controls.size_guard_needed

/-- info: 'GroupAuth.Controls.perSenderGroupAcceptsUpTo_max' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Controls.perSenderGroupAcceptsUpTo_max

end GroupAuth
