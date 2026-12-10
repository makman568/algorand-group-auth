import GroupAuth.Chain

/-!
# The program's decision at a position

`outcome` is what the perSenderGroup check does at position `i` of `G` before it reads a
signature: it faults, accepts as a follower, or, as the leader, checks its
arguments over its TxID and a mask. `perSenderGroupAccepts_outcome` proves that
`perSenderGroupAccepts` is exactly that decision, so the program's branch on the scan's
flag and the leader's size check are part of what `outcome` computes.

The conformance vectors, `vectors/perSenderGroup.json`, are `outcome` and `chainMaskU64`
evaluated over a set of groups (`Vectors.lean`). An implementation whose
program agrees with them agrees there with the program the proof reasons
about.
-/

namespace GroupAuth

/-- What the perSenderGroup check does at a position, before it reads a signature. -/
inductive Outcome where
  /-- The program fails, whatever the arguments. -/
  | fault
  /-- The program accepts, whatever the arguments. -/
  | follower
  /-- The program accepts exactly when the arguments verify over the
  group-auth message for the position's TxID and this mask. -/
  | leader (mask : UInt64)
  deriving DecidableEq, Repr

/-- The perSenderGroup check's decision at position `i` of `G`. -/
def outcome (G : Group) (i : Nat) : Outcome :=
  match scan G i with
  | none => .fault
  | some true => .follower
  | some false =>
    if G.size ≤ maxGroup then
      match chainMaskU64 G i with
      | some m => .leader m
      | none => .fault
    else .fault

/-- Whether arguments `arg` pass a decision at position `i` of `G` under `K`. -/
def Outcome.accepts (E : Env) (K : Key) (G : Group) (i arg : Nat) : Outcome → Prop
  | .fault => False
  | .follower => True
  | .leader m => E.verify K (E.groupMsg (E.txid G i) m) arg = true

/-- The perSenderGroup check accepts exactly when its decision at the position does. -/
theorem perSenderGroupAccepts_outcome (E : Env) (K : Key) (G : Group) (i arg : Nat) :
    E.perSenderGroupAccepts K G i arg ↔ (outcome G i).accepts E K G i arg := by
  unfold Env.perSenderGroupAccepts outcome
  cases hs : scan G i with
  | none =>
    refine ⟨fun h => ?_, False.elim⟩
    rcases h with h | ⟨h, _⟩ <;> cases h
  | some b =>
    cases b with
    | true => exact ⟨fun _ => trivial, fun _ => Or.inl rfl⟩
    | false =>
      by_cases hsize : G.size ≤ maxGroup
      · rw [ite_eq_left hsize]
        cases hm : chainMaskU64 G i with
        | none =>
          refine ⟨fun h => ?_, False.elim⟩
          rcases h with h | ⟨_, _, m, hm', _⟩
          · exact Bool.noConfusion (Option.some.inj h)
          · cases hm'
        | some m =>
          refine ⟨fun h => ?_, fun h => Or.inr ⟨rfl, hsize, m, rfl, h⟩⟩
          rcases h with h | ⟨_, _, m', hm', hv⟩
          · exact Bool.noConfusion (Option.some.inj h)
          · cases Option.some.inj hm'
            exact hv
      · rw [ite_eq_right hsize]
        refine ⟨fun h => ?_, False.elim⟩
        rcases h with h | ⟨_, hle, _⟩
        · exact Bool.noConfusion (Option.some.inj h)
        · exact hsize hle

end GroupAuth
