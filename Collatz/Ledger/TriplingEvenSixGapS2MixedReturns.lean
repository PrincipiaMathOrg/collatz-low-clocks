import Collatz.Ledger.TriplingEvenSixGapS2Short
import Collatz.Ledger.TriplingEvenSixGapS2QuarterReset

namespace CollatzConjecture

open Function

private theorem evenSixGapMixed_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n a b : ℕ} (he : shortcutStep^[n] a = b) : P a ↔ P b := by
  subst b
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Every return is checked on its actual input, so different kinds of
ordinary contractions may be interleaved before the terminal comparison. -/
inductive TriplingGapTwoUpperReturn : ℕ → ℕ → Prop where
  | stop (z : ℕ) : TriplingGapTwoUpperReturn z z
  | four {z y : ℕ} : z % 4 = 0 →
      TriplingGapTwoUpperReturn (3 * z / 4) y → TriplingGapTwoUpperReturn z y
  | six {z y : ℕ} : z % 16 = 6 →
      TriplingGapTwoUpperReturn (triplingGapTwoUpperSixStep z) y → TriplingGapTwoUpperReturn z y
  | quarter {z y : ℕ} : z % 128 = 2 →
      TriplingGapTwoUpperReturn (triplingGapTwoQuarterResetStep z) y → TriplingGapTwoUpperReturn z y

private theorem evenSixGapMixed_four {z : ℕ} (hz : z % 4 = 0) :
    shortcutStep^[2] (9 * z + 2) = 9 * (3 * z / 4) + 2 := by
  let k := z / 4
  have he : z = 4 * k := by dsimp only [k]; omega
  have hin : 9 * z + 2 = 2 + 2 ^ 2 * (9 * k) := by norm_num; omega
  rw [hin, shortcutIterate_add_pow, show shortcutStep^[2] 2 = 2 by decide,
    show shortcutSlope 2 2 = 3 by decide]
  omega

theorem triplingGapTwoUpperReturn_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {z y : ℕ} (h : TriplingGapTwoUpperReturn z y) : P (9 * z + 2) ↔ P (9 * y + 2) := by
  induction h with
  | stop => rfl
  | four hg _ ih => exact (evenSixGapMixed_label hp (evenSixGapMixed_four hg)).trans ih
  | six hg _ ih => exact (evenSixGapMixed_label hp (triplingGapTwoUpperSixStep_coordinates hg).1).trans ih
  | quarter hg _ ih => exact (evenSixGapMixed_label hp (triplingGapTwoQuarterResetStep_coordinates hg).1).trans ih

def TriplingEvenSixGapS2MixedCovered (t b : ℕ) : Prop :=
  ∃ r j w l a y : ℕ, t = 4 * r + 2 ∧ 729 * r + 364 = 2 ^ (6 + 3 * j + 2) * w ∧
    Odd w ∧ 3 ^ (4 + 2 * j) * w = 1 + 2 ^ l * a ∧ 1 ≤ l ∧ Odd a ∧
    TriplingGapTwoUpperReturn (triplingEvenSixGapS2ResetBase (3 ^ l * a)) y ∧ 38 * (9 * y + 2) < b

/-- The mixed chain needs only a strict price at its terminal. No
intermediate gap coordinate is charged to the induction hypothesis. -/
theorem triplingAgreement_of_evenSixGapS2MixedCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (h : TriplingEvenSixGapS2MixedCovered t b) (hraw : 32 * t - 1 ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (243 * t - 7) ↔ P (243 * t - 1) := by
  obtain ⟨r, j, w, l, a, y, rfl, hv, hodd, hx, hl, ha, hchain, hyprice⟩ := h
  obtain ⟨hlow, hupp, _, _, hbase⟩ := triplingEvenSixGapS2_outer hp hv hodd hx hl ha
  have hWb := (extendedTriplingWeight_ge b).trans (hw.1 b)
  have hsize : 38 * w < 44 * (8 ^ j * w) :=
    (Nat.mul_lt_mul_of_pos_right (by decide : 38 < 44) hodd.pos).trans_le
      (Nat.mul_le_mul_left 44 (Nat.le_mul_of_pos_left _ (by positivity)))
  have hleft := hlow.trans (TriplingInitialInterval38.initial_interval hp hw hbelow hodd.pos
    (hsize.trans_le (hbase.trans (hraw.trans hWb))))
  have hsame := triplingGapTwoUpperReturn_label hp hchain
  have hright := hupp.trans (hsame.trans
    (TriplingInitialInterval38.initial_interval hp hw hbelow (by positivity) (hyprice.trans_le hWb)))
  exact (triplingEvenSixGapNegative_coordinates hp r).mpr (hleft.trans hright.symm)

#print axioms triplingGapTwoUpperReturn_label
#print axioms triplingAgreement_of_evenSixGapS2MixedCovered

end CollatzConjecture
