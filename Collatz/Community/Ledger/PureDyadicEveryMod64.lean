import Collatz.Community.Ledger.PureDyadicMissingGrade35

namespace CollatzConjecture.PureDyadicEveryMod64
open Function TriplingNineStackedThree PureFixedOffsetRelay
open PureDyadicMissingGrade35 (gapSix gapSixValid)
open private OffsetCheck from Collatz.Community.Ledger.PureDyadicBetweenGrades24

set_option exponentiation.threshold 10000
set_option maxRecDepth 160000
set_option maxHeartbeats 24000000

structure Row where
  base : ℕ
  lower : ℕ
  upper : ℕ
  depth : ℕ

def rows : Fin 64 → Row := ![
  ⟨4341376, 26, 24, 23⟩,
  ⟨1324801, 24, 18, 21⟩,
  ⟨2980354, 25, 16, 22⟩,
  ⟨3050051, 31, 25, 28⟩,
  ⟨652315140, 29, 34, 31⟩,
  ⟨242918277, 31, 31, 28⟩,
  ⟨3794886, 26, 24, 23⟩,
  ⟨7887623, 29, 26, 26⟩,
  ⟨13290184, 27, 26, 24⟩,
  ⟨29114825, 30, 28, 27⟩,
  ⟨48996426, 31, 29, 28⟩,
  ⟨47290827, 30, 31, 28⟩,
  ⟨136036236, 30, 31, 28⟩,
  ⟨546283469, 35, 29, 32⟩,
  ⟨274382, 24, 24, 21⟩,
  ⟨266527247, 33, 21, 30⟩,
  ⟨26246096, 27, 28, 25⟩,
  ⟨1226961, 26, 19, 23⟩,
  ⟨7198290, 28, 26, 25⟩,
  ⟨310314835, 33, 29, 30⟩,
  ⟨7880852, 32, 32, 29⟩,
  ⟨30657749, 28, 21, 25⟩,
  ⟨1477206, 27, 23, 24⟩,
  ⟨229671191, 31, 24, 28⟩,
  ⟨255450456, 29, 31, 28⟩,
  ⟨13685465, 29, 28, 26⟩,
  ⟨14498010, 30, 26, 27⟩,
  ⟨2488731, 26, 19, 23⟩,
  ⟨5379804, 28, 27, 25⟩,
  ⟨37204509, 30, 25, 27⟩,
  ⟨49587038, 29, 26, 26⟩,
  ⟨264303391, 31, 31, 28⟩,
  ⟨45045728, 30, 27, 27⟩,
  ⟨60275809, 30, 26, 27⟩,
  ⟨3218082, 28, 26, 25⟩,
  ⟨876044707, 34, 31, 31⟩,
  ⟨130113508, 28, 30, 27⟩,
  ⟨75067941, 30, 20, 27⟩,
  ⟨14148966, 25, 30, 27⟩,
  ⟨19874791, 28, 20, 25⟩,
  ⟨3711656, 29, 25, 26⟩,
  ⟨550825, 28, 26, 25⟩,
  ⟨612122474, 35, 33, 32⟩,
  ⟨104690667, 31, 27, 28⟩,
  ⟨96028460, 30, 30, 27⟩,
  ⟨252466477, 30, 32, 29⟩,
  ⟨8790574, 24, 27, 24⟩,
  ⟨969405423, 33, 27, 30⟩,
  ⟨1003504, 25, 12, 22⟩,
  ⟨8074353, 28, 19, 25⟩,
  ⟨35897458, 29, 22, 26⟩,
  ⟨46404915, 31, 21, 28⟩,
  ⟨110579124, 33, 33, 30⟩,
  ⟨4569653, 27, 24, 24⟩,
  ⟨8937270, 28, 24, 25⟩,
  ⟨10214903, 28, 27, 25⟩,
  ⟨2335032, 29, 26, 26⟩,
  ⟨7603129, 26, 24, 23⟩,
  ⟨97071866, 31, 25, 28⟩,
  ⟨45903227, 30, 28, 27⟩,
  ⟨3729212, 25, 23, 22⟩,
  ⟨10529661, 31, 31, 28⟩,
  ⟨7242110, 26, 23, 23⟩,
  ⟨21788543, 29, 21, 26⟩
]

private def Verified (w : Row) (residue : ℕ) : Prop :=
  w.base % 64 = residue ∧ w.base < 2^w.depth ∧ 6 ≤ w.depth ∧ w.depth ≤ 32 ∧
    w.lower ≤ w.depth+3 ∧ w.upper ≤ w.depth+3 ∧ 41 ≤ 2^w.upper ∧
    OffsetCheck w.lower (802+66*w.base) 6 1 1 ∧
    OffsetCheck w.upper (514+42*w.base) 3 41 17

private instance (w : Row) (residue : ℕ) : Decidable (Verified w residue) := by
  unfold Verified OffsetCheck
  infer_instance

theorem checked : ∀ j : Fin 64, Verified (rows j) j.val := by
  decide +kernel

/-- In every grade class modulo 64, a single offset template has simultaneous
lower contact, simultaneous upper contact and a strict factor-64 size bound
on an infinite progression. Both comparisons use the matching Below rank. -/
theorem everyResidue (j : Fin 64) :
    ∃ base depth lower upper : ℕ,
      base < 2^depth ∧ 6 ≤ depth ∧ depth ≤ 32 ∧ lower ≤ 35 ∧ upper ≤ 35 ∧
      ∀ v : ℕ,
      let t := base+2^depth*v
      let C := gapSix.donor t
      let B := parent t
      t % 64 = j.val ∧ 0 < C ∧ 64*C < B ∧
      shortcutStep^[lower+gapSix.exponent t] C =
        shortcutStep^[lower+PureDyadicShiftedDonor.clock t] B ∧
      shortcutStep^[upper+gapSix.exponent t] (9*C-1) =
        shortcutStep^[upper+PureDyadicShiftedDonor.clock t] (9*B-1) ∧
      ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
        (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
        (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let w := rows j
  have valid : Verified w j.val := checked j
  obtain ⟨residue, first, dmin, dmax, low, high, off, lower, upper⟩ := valid
  have big : 17 ≤ (2:ℕ)^w.upper := by omega
  have period : 64 ∣ (2:ℕ)^w.depth := Nat.pow_dvd_pow 2 dmin
  refine ⟨w.base,w.depth,w.lower,w.upper,first,dmin,dmax,by omega,by omega,?_⟩
  intro v
  have phase : (w.base+2^w.depth*v)%64 = j.val := by
    rw [Nat.add_mod, residue, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left period v),
      Nat.add_zero, Nat.mod_eq_of_lt j.isLt]
  have pos : 0 < gapSix.donor (w.base+2^w.depth*v) := by
    change 0 < (2:ℕ)^(806+66*(w.base+2^w.depth*v))-12
    exact Nat.sub_pos_of_lt ((show (12:ℕ)<2^4 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨l,u⟩ := contacts gapSixValid w.base w.lower w.upper w.depth
    low high (by decide) off big lower upper v
  have size := (purchases gapSixValid w.base w.lower w.upper w.depth
    low high (by decide) off big lower upper v
    (P := fun _ => True) (fun _ => Iff.rfl)).1
  refine ⟨phase,pos,size,l,u,?_⟩
  intro P inv
  exact (purchases gapSixValid w.base w.lower w.upper w.depth
    low high (by decide) off big lower upper v inv).2

#print axioms checked
#print axioms everyResidue
end CollatzConjecture.PureDyadicEveryMod64
