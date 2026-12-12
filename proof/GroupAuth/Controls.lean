import GroupAuth.Witness

/-!
# perSenderGroup's assumptions are needed

Each control drops one of the assumptions `perSenderGroup_sound` uses, keeps every other in
full, and shows a perSenderGroup position the chain accepts and the signer never approved;
some use groups consensus refuses:

* `mask_clause_needed`: the mask clause of `PerSenderGroupSigner`;
* `auth_stable_needed`: `PerSenderGroupChain.auth_stable`;
* `grouped_needed`: the chain's `accepts.grouped`, a group ID on every group of
  more than one transaction;
* `group_id_clause_needed`: the group-ID clause of `PerSenderGroupSigner` (S2),
  with the chain's `accepts.grouped` kept;
* `clear_bit_needed_without_distinct`: the clear own bit of
  `PerSenderGroupSigner`, where a transaction may appear twice;
* `size_guard_needed`: the leader's size check, `G.size ≤ maxGroup`.

Each reuses `GroupAuth.Witness`'s model, with its own ledger, group or signer.
-/

namespace GroupAuth.Controls

open Witness

/-! ## The mask clause -/

/-- The witness's signer, approving only the leaders. -/
def Sleaders : Signer E where
  approved K G j := K = 0 ∧ G = G0 ∧ (j = 0 ∨ j = 2 ∨ j = 4)
  signed := signed0

/-- A signer that approves each leader but not the positions in its mask leaves
followers unapproved. -/
theorem mask_clause_needed :
    Common E Sleaders 0 ∧ PerSenderGroupChain E ∧
      (∀ m, Sleaders.signed 0 m →
        (∃ G l M, (1 < G.size → G.grouped = true) ∧ l < G.size ∧
          m = E.groupMsg (E.txid G l) M ∧ Sleaders.approved 0 G l ∧
          M.toNat.testBit l = false) ∨
        ∀ t M, m ≠ E.groupMsg t M) ∧
      E.accepts s0 G0 L0 ∧ 1 < G0.size ∧ L0 1 = .lsig (.perSenderGroup 0 0) 0 ∧
      ¬ Sleaders.approved 0 G0 1 := by
  refine ⟨⟨common.unforgeable, common.txid_cr⟩, perSenderGroupChain signed0, ?_, accepted, by decide, rfl,
    fun ⟨_, _, h⟩ => by omega⟩
  intro m ⟨_, hm⟩
  refine Or.inl ?_
  rcases hm with rfl | rfl | rfl
  · exact ⟨G0, 0, 34, fun _ => rfl, by decide, rfl, ⟨rfl, rfl, Or.inl rfl⟩, by decide⟩
  · exact ⟨G0, 2, 64, fun _ => rfl, by decide, rfl, ⟨rfl, rfl, Or.inr (Or.inl rfl)⟩, by decide⟩
  · exact ⟨G0, 4, 0, fun _ => rfl, by decide, rfl, ⟨rfl, rfl, Or.inr (Or.inr rfl)⟩, by decide⟩

/-! ## A stable authorizer -/

/-- A ledger that moves account 40 onto key 0's plain perSenderGroup program with no rekey. -/
def driftStep (s : Addr → Addr) (_ : Group) (_ : Nat) : Addr → Addr := fun a =>
  if a = 40 then progAddr (.perSenderGroup 0 0) else s a

/-- The model on that ledger, in which `K` verifies nothing. -/
abbrev Edrift : Env := env driftStep fun _ _ => False

/-- A signer that approved and signed nothing. -/
def Snone : Signer Edrift where
  approved _ _ _ := False
  signed _ _ := False

/-- Account 40 signs natively, then follows under the program. -/
def G1 : Group := ⟨[⟨40, false, false, 0⟩, ⟨40, false, false, 1⟩], true⟩

theorem G1_distinct : ∀ i, i < 2 → ∀ j, j < 2 → G1.txn i = G1.txn j → i = j := by
  decide

/-- Every account authorizes itself. -/
def s1 (a : Addr) : Addr := a

def L1 : Nat → Auth
  | 0 => .native 40
  | _ => .lsig (.perSenderGroup 0 0) 0

/-- If an account's authorizer can move with no rekey, a native transaction
can stand in for the leader. -/
theorem auth_stable_needed :
    Common Edrift Snone 0 ∧ PerSenderGroupSigner Edrift Snone 0 ∧
      (∀ t M t' M', Edrift.groupMsg t M = Edrift.groupMsg t' M' → t = t' ∧ M = M') ∧
      (∀ p q, Edrift.progAddr p = Edrift.progAddr q → p = q) ∧
      (∀ p, ¬ Edrift.nativeOk (Edrift.progAddr p)) ∧
      (∀ p, ¬ Edrift.isApp (Edrift.progAddr p)) ∧
      (∀ a, Edrift.nativeOk a → ¬ Edrift.isApp a) ∧
      Edrift.accepts s1 G1 L1 ∧ 1 < G1.size ∧ L1 1 = .lsig (.perSenderGroup 0 0) 0 ∧
      ¬ Snone.approved 0 G1 1 := by
  have hch := perSenderGroupChain fun _ _ => False
  refine ⟨⟨fun _ _ h => (of_decide_eq_true (p := False) h).elim, env_txid_cr _ _⟩,
    ⟨fun _ h => Or.inr fun _ _ => h.elim⟩, hch.groupMsg_inj, hch.progAddr_inj,
    hch.native_not_prog, hch.prog_not_app, hch.native_not_app, ?_, by decide, rfl, id⟩
  refine ⟨⟨fun _ => rfl, ?_⟩, fun i j hi hj h => G1_distinct i hi j hj h⟩
  intro i hi
  have hi : i < 2 := hi
  rcases i with _ | _ | i
  · exact ⟨(rfl : 40 % 4 = 0), rfl⟩
  · exact ⟨⟨follows Edrift G1 1 0 (by decide) rfl (by decide) 0 0, Or.inl rfl⟩, rfl⟩
  · omega

/-! ## A group ID on every larger group -/

/-- Account 12's transaction. -/
def tLone : Txn := ⟨12, false, false, 0⟩

/-- The transaction sent alone, ungrouped. -/
def Glone : Group := ⟨[tLone], false⟩

/-- The same transaction with a native one after it, ungrouped. -/
def Gbad : Group := ⟨[tLone, ⟨28, false, false, 1⟩], false⟩

/-- Key 0 signed the lone transaction's leader message, mask 0. -/
def signedLone (K : Key) (m : Msg) : Prop :=
  K = 0 ∧ m = .grp (.tx Glone tLone) 0

instance (K : Key) (m : Msg) : Decidable (signedLone K m) :=
  inferInstanceAs (Decidable (K = 0 ∧ _))

abbrev Elone : Env := env step signedLone

/-- The signer approved the lone transaction. -/
def Slone : Signer Elone where
  approved K G j := K = 0 ∧ G = Glone ∧ j = 0
  signed := signedLone

def Lbad : Nat → Auth
  | 0 => .lsig (.perSenderGroup 0 0) 0
  | _ => .native 28

theorem Gbad_distinct : ∀ i, i < 2 → ∀ j, j < 2 → Gbad.txn i = Gbad.txn j → i = j := by
  decide

/-- Without a group ID, a TxID covers its transaction alone: a message signed
for the transaction sent alone is accepted inside a larger group the signer
never approved. -/
theorem grouped_needed :
    Common Elone Slone 0 ∧ PerSenderGroupChain Elone ∧ PerSenderGroupSigner Elone Slone 0 ∧
      (∀ i j, i < Gbad.size → j < Gbad.size → Gbad.txn i = Gbad.txn j → i = j) ∧
      (∀ i, i < Gbad.size → Elone.authAccepts Gbad i (Lbad i) ∧
        Elone.authorizer (Lbad i) = Elone.auth (Elone.stateAt s0 Gbad i) (Gbad.sender i)) ∧
      1 < Gbad.size ∧ Gbad.grouped = false ∧ Lbad 0 = .lsig (.perSenderGroup 0 0) 0 ∧
      ¬ Slone.approved 0 Gbad 0 := by
  refine ⟨⟨fun m _ h => of_decide_eq_true (p := signedLone 0 m) h, env_txid_cr _ _⟩,
    perSenderGroupChain signedLone, ?_, fun i j hi hj h => Gbad_distinct i hi j hj h, ?_, by decide, rfl, rfl,
    fun ⟨_, h, _⟩ => absurd h (by decide)⟩
  · constructor
    intro m ⟨_, hm⟩
    refine Or.inl ⟨Glone, 0, 0, fun h => absurd h (by decide), by decide, hm, ⟨rfl, rfl, rfl⟩, by decide, ?_⟩
    intro j hj
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_testBit] at hj
    cases hj
  · intro i hi
    have hi : i < 2 := hi
    rcases i with _ | _ | i
    · exact ⟨⟨leads Elone Gbad 0 (by decide) (by decide) 0 (by decide) 0 0
        (env_verify _ _ _ _ _ ⟨rfl, rfl⟩), Or.inl rfl⟩, by decide⟩
    · exact ⟨(rfl : 28 % 4 = 0), by decide⟩
    · omega

/-- The signer approved position 0 of the ungrouped pair `Gbad` and signed its
leader message, which is `signedLone`'s: an ungrouped TxID covers the
transaction alone. It never approved the lone transaction `Glone`. -/
def Spair : Signer Elone where
  approved K G j := K = 0 ∧ G = Gbad ∧ j = 0
  signed := signedLone

def Llone : Nat → Auth := fun _ => .lsig (.perSenderGroup 0 0) 0

/-- Without the signer's group-ID clause, and with the chain's kept in full: a
signer that approves a position of an ungrouped pair signs a TxID that covers
the transaction alone, and the chain accepts that transaction sent alone, which
the signer never approved. The signer's clause is spelled out with the group-ID
condition left out. -/
theorem group_id_clause_needed :
    Common Elone Spair 0 ∧ PerSenderGroupChain Elone ∧
      (∀ m, Spair.signed 0 m →
        (∃ G l M, l < G.size ∧ m = Elone.groupMsg (Elone.txid G l) M ∧
          Spair.approved 0 G l ∧ M.toNat.testBit l = false ∧
          ∀ j, M.toNat.testBit j = true → Spair.approved 0 G j) ∨
        ∀ t M, m ≠ Elone.groupMsg t M) ∧
      Elone.accepts s0 Glone Llone ∧ 0 < Glone.size ∧
      Llone 0 = .lsig (.perSenderGroup 0 0) 0 ∧ ¬ Spair.approved 0 Glone 0 := by
  refine ⟨⟨fun m _ h => of_decide_eq_true (p := signedLone 0 m) h, env_txid_cr _ _⟩,
    perSenderGroupChain signedLone, ?_, ?_, by decide, rfl,
    fun ⟨_, h, _⟩ => absurd h (by decide)⟩
  · intro m ⟨_, hm⟩
    refine Or.inl ⟨Gbad, 0, 0, by decide, hm, ⟨rfl, rfl, rfl⟩, by decide, ?_⟩
    intro j hj
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_testBit] at hj
    cases hj
  · refine ⟨⟨fun h => absurd h (by decide), ?_⟩, ?_⟩
    · intro i hi
      have hi : i < 1 := hi
      obtain rfl : i = 0 := by omega
      exact ⟨⟨leads Elone Glone 0 (by decide) (by decide) 0 (by decide) 0 0
        (env_verify _ _ _ _ _ ⟨rfl, rfl⟩), Or.inl rfl⟩, by decide⟩
    · intro i j hi hj _
      have hi : i < 1 := hi
      have hj : j < 1 := hj
      omega

/-! ## Distinct transactions -/

/-- Account 12 sends the same transaction twice. -/
def Gdup : Group := ⟨[⟨12, false, false, 0⟩, ⟨12, false, false, 0⟩], true⟩

/-- Key 0 signed the leader's message, whose mask holds position 1. -/
def signedDup (K : Key) (m : Msg) : Prop :=
  K = 0 ∧ m = .grp (.tx Gdup (Gdup.txn 0)) 2

instance (K : Key) (m : Msg) : Decidable (signedDup K m) :=
  inferInstanceAs (Decidable (K = 0 ∧ _))

abbrev Edup : Env := env step signedDup

/-- The signer approved position 1 and signed its message, which is also
position 0's. -/
def Sdup : Signer Edup where
  approved K G j := K = 0 ∧ G = Gdup ∧ j = 1
  signed := signedDup

/-- Without the clear own bit, and with the same transaction twice, which
Algorand refuses: the signer approves position 1 alone and signs its message
with bit 1 set, which position 0 also verifies. -/
theorem clear_bit_needed_without_distinct :
    Common Edup Sdup 0 ∧ PerSenderGroupChain Edup ∧
      (∀ m, Sdup.signed 0 m →
        (∃ G l M, (1 < G.size → G.grouped = true) ∧ l < G.size ∧
          m = Edup.groupMsg (Edup.txid G l) M ∧ Sdup.approved 0 G l ∧
          ∀ j, M.toNat.testBit j = true → Sdup.approved 0 G j) ∨
        ∀ t M, m ≠ Edup.groupMsg t M) ∧
      Edup.authorized s0 Gdup (fun _ => .lsig (.perSenderGroup 0 0) 0) ∧
      Gdup.txn 0 = Gdup.txn 1 ∧
      ¬ Sdup.approved 0 Gdup 0 := by
  refine ⟨⟨fun m _ h => of_decide_eq_true (p := signedDup 0 m) h, env_txid_cr _ _⟩,
    perSenderGroupChain signedDup, ?_, ⟨fun _ => rfl, ?_⟩, rfl, fun ⟨_, _, h⟩ => by omega⟩
  · intro m ⟨_, hm⟩
    refine Or.inl ⟨Gdup, 1, 2, fun _ => rfl, by decide, hm, ⟨rfl, rfl, rfl⟩, ?_⟩
    intro j hj
    have := testBit_below 2 2 (by decide) (fun j => j = 1) (by decide) j hj
    exact ⟨rfl, rfl, this⟩
  · intro i hi
    have hi : i < 2 := hi
    rcases i with _ | _ | i
    · exact ⟨⟨leads Edup Gdup 0 (by decide) (by decide) 2 (by decide) 0 0
        (env_verify _ _ _ _ _ ⟨rfl, rfl⟩), Or.inl rfl⟩, by decide⟩
    · exact ⟨⟨follows Edup Gdup 1 0 (by decide) rfl (by decide) 0 0, Or.inl rfl⟩, by decide⟩
    · omega

/-! ## The size check -/

/-- `perSenderGroupAccepts` with the leader's size bound a parameter. -/
def perSenderGroupAcceptsUpTo (X : Env) (B : Nat) (K : Key) (G : Group) (i : Nat) (arg : Nat) : Prop :=
  scan G i = some true ∨
    (scan G i = some false ∧ G.size ≤ B ∧
      ∃ m, chainMaskU64 G i = some m ∧ X.verify K (X.groupMsg (X.txid G i) m) arg = true)

/-- At `maxGroup` it is the program's check. -/
theorem perSenderGroupAcceptsUpTo_max (X : Env) (K : Key) (G : Group) (i arg : Nat) :
    perSenderGroupAcceptsUpTo X maxGroup K G i arg ↔ X.perSenderGroupAccepts K G i arg := Iff.rfl

/-- 65 transactions, all from account 12. -/
def G65 : Group := ⟨(List.range 65).map fun k => ⟨12, false, false, k⟩, true⟩

/-- Bits 1 to 63: the follower at 64 shifts out of the uint64. -/
def M65 : UInt64 := 0xFFFFFFFFFFFFFFFE

theorem mask65 : chainMaskU64 G65 0 = some M65 := by decide +kernel

/-- Key 0 signed the leader's message over that mask. -/
def signed65 (K : Key) (m : Msg) : Prop := K = 0 ∧ m = .grp (.tx G65 (G65.txn 0)) M65

instance (K : Key) (m : Msg) : Decidable (signed65 K m) :=
  inferInstanceAs (Decidable (K = 0 ∧ _))

/-- A ledger in which nothing moves. -/
abbrev E65 : Env := env (fun s _ _ => s) signed65

/-- The signer approved the leader and the 63 positions in its mask. -/
def S65 : Signer E65 where
  approved K G j := K = 0 ∧ G = G65 ∧ j < 64
  signed := signed65

/-- Account 12 is on key 0's plain perSenderGroup program. -/
def s65 (a : Addr) : Addr := if a = 12 then progAddr (.perSenderGroup 0 0) else a

theorem state65 : ∀ i, E65.stateAt s65 G65 i = s65 := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem senders65 : ∀ i, i < 65 → G65.sender i = 12 ∧ (G65.txn i).rekeys = false ∧
    (G65.txn i).closes = false := by
  decide +kernel

theorem distinct65 : ∀ i, i < 65 → ∀ j, j < 65 → G65.txn i = G65.txn j → i = j := by
  decide +kernel

/-- A leader that accepted a group of 65 would sign a mask that leaves out its
follower at 64, which the chain then accepts unapproved. -/
theorem size_guard_needed :
    Common E65 S65 0 ∧ PerSenderGroupChain E65 ∧ PerSenderGroupSigner E65 S65 0 ∧
      (1 < G65.size → G65.grouped = true) ∧
      (∀ i j, i < G65.size → j < G65.size → G65.txn i = G65.txn j → i = j) ∧
      (∀ i, i < G65.size → (perSenderGroupAcceptsUpTo E65 65 0 G65 i 0 ∧ E65.hostOk 0 G65 i 0) ∧
        E65.progAddr (.perSenderGroup 0 0) = E65.auth (E65.stateAt s65 G65 i) (G65.sender i)) ∧
      64 < G65.size ∧ ¬ S65.approved 0 G65 64 := by
  have hch := perSenderGroupChain signed65
  refine ⟨⟨fun m _ h => of_decide_eq_true (p := signed65 0 m) h, env_txid_cr _ _⟩,
    ⟨hch.groupMsg_inj, hch.progAddr_inj, hch.native_not_prog, hch.prog_not_app,
      hch.native_not_app, fun _ _ _ _ _ _ => rfl⟩, ?_, fun _ => rfl,
    fun i j hi hj h => distinct65 i hi j hj h, ?_, by decide, fun ⟨_, _, h⟩ => by omega⟩
  · constructor
    intro m ⟨_, hm⟩
    refine Or.inl ⟨G65, 0, M65, fun _ => rfl, by decide, hm, ⟨rfl, rfl, by decide⟩, by decide, ?_⟩
    intro j hj
    have := testBit_below M65.toNat 64 (by decide) (fun j => j < 64) (fun _ h _ => h) j hj
    exact ⟨rfl, rfl, this⟩
  · intro i hi
    have hi : i < 65 := hi
    have hs := senders65 i hi
    refine ⟨⟨(scan_branch G65 i _).2 ⟨fun j hj _ => (senders65 j (by omega)).2, ?_⟩, Or.inl rfl⟩, ?_⟩
    · rcases i with _ | i
      · exact Or.inr ⟨by decide, M65, mask65, env_verify _ _ _ _ _ ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨0, by omega, by rw [hs.1]; rfl⟩
    · rw [state65, hs.1]
      rfl

end GroupAuth.Controls
