import Collatz.Community.Ledger.PureDyadicMissingGrade35

namespace CollatzConjecture.PureDyadicMod16384Frontier
open Function TriplingNineStackedThree PureFixedOffsetRelay
open PureDyadicMissingGrade35 (gapSix gapSixValid)
open private OffsetCheck from Collatz.Community.Ledger.PureDyadicBetweenGrades24

set_option maxRecDepth 160000
set_option maxHeartbeats 22000000

structure Seed where
  residue : ℕ
  base : ℕ
  lower : ℕ
  upper : ℕ

def seeds : Fin 3 → Seed := ![
  ⟨116,527221022523508,52,52⟩,
  ⟨6733,144302410488397,49,52⟩,
  ⟨7749,92607042707013,52,52⟩]

private def Checked (c : Seed) : Prop :=
  c.base%16384=c.residue ∧ c.residue<16384 ∧ c.base<2^49 ∧
  c.lower≤52 ∧ c.upper≤52 ∧ 41≤2^c.upper ∧
  OffsetCheck c.lower (802+66*c.base) 6 1 1 ∧
  OffsetCheck c.upper (514+42*c.base) 3 41 17

private instance (c : Seed) : Decidable (Checked c) := by
  unfold Checked OffsetCheck
  infer_instance

private theorem checked : ∀ i : Fin 3, Checked (seeds i) := by decide +kernel

/-- Three explicit rank-preserving gap-six progressions in the last classes
of the arithmetic mod-16384 cover. -/
theorem comparisons (i : Fin 3) (v : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let s := seeds i
    let t := s.base+2^49*v
    let C := gapSix.donor t
    let B := parent t
    t%16384=s.residue ∧ 0<C ∧ 64*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let s := seeds i
  let t := s.base+2^49*v
  obtain ⟨r,small,_,lower,upper,big,a,b⟩ := checked i
  have onPhase : t%16384=s.residue := by
    change (s.base+2^49*v)%16384=s.residue
    have d : 16384 ∣ (2:ℕ)^49 := by decide
    rw [Nat.add_mod, r, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left d v),
      Nat.add_zero, Nat.mod_eq_of_lt small]
  have pos : 0 < gapSix.donor t := by
    change 0 < (2:ℕ)^(806+66*t)-12
    exact Nat.sub_pos_of_lt ((show (12:ℕ)<2^4 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))
  exact ⟨onPhase,pos,purchases gapSixValid s.base s.lower s.upper 49
    lower upper (by decide) big ((show 17≤41 by decide).trans big) a b v inv⟩

#print axioms comparisons
end CollatzConjecture.PureDyadicMod16384Frontier
