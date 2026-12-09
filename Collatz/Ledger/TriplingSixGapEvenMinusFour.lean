import Collatz.Ledger.TriplingClockTwoThreeMixedContract

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1200000

private theorem sixGapMinusFour_label {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {a y ℓ : ℕ} (h : shortcutStep^[ℓ] a = y) : P a ↔ P y := by
  subst y
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- At the odd coordinate `r=8j+3`, the two original even six-gap arms
have a mixed minus-four exit after five ordinary shortcuts each. -/
theorem triplingSixGapEvenMinusFour_coordinates {P : ℕ → Prop}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) (j : ℕ) :
    let r := 8 * j + 3
    let z := 820 + 2187 * j
    (P (243 * (4 * r) - 7) ↔ P (243 * (4 * r) - 1)) ↔ (P z ↔ P (3 * z - 4)) := by
  let r := 8 * j + 3
  let z := 820 + 2187 * j
  have hl : shortcutStep^[5] (243 * (4 * r) - 7) = 3 * z - 4 := by
    rw [show 243 * (4 * r) - 7 = 2909 + 2 ^ 5 * (243 * j) by dsimp only [r]; omega,
      shortcutIterate_add_pow, show shortcutStep^[5] 2909 = 2456 by decide,
      show shortcutSlope 5 2909 = 27 by decide]
    dsimp only [z]
    omega
  have hr : shortcutStep^[5] (243 * (4 * r) - 1) = z := by
    rw [show 243 * (4 * r) - 1 = 2915 + 2 ^ 5 * (243 * j) by dsimp only [r]; omega,
      shortcutIterate_add_pow, show shortcutStep^[5] 2915 = 820 by decide,
      show shortcutSlope 5 2915 = 9 by decide]
    dsimp only [z]
    omega
  exact (iff_congr (sixGapMinusFour_label hp hl) (sixGapMinusFour_label hp hr)).trans iff_comm

/-- A whole high-precision family of the shared even six-gap contracts at
its original raw budget, for either parity of the final contraction. -/
theorem triplingSixGapEvenMinusFour_of_long {P : ℕ → Prop}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {b r : ℕ} (hr : 0 < r) (hraw : 128 * r - 1 ≤ b) (hbits : 2 ^ 61 ∣ 2187 * r - 17)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (243 * (4 * r) - 7) ↔ P (243 * (4 * r) - 1) := by
  have h8 := (Nat.pow_dvd_pow 2 (by decide : 3 ≤ 61)).trans hbits
  have hmod := Nat.mod_eq_zero_of_dvd h8
  change (2187 * r - 17) % 8 = 0 at hmod
  let j := r / 8
  have hshape : r = 8 * j + 3 := by clear * - hr hmod; dsimp only [j]; omega
  have hz8 : 2187 * r - 17 = 8 * (818 + 2187 * j) := by clear * - hshape; omega
  have hlong := hbits
  rw [hz8, show (2 : ℕ) ^ 61 = 8 * 2 ^ 58 by
    rw [show 61 = 3 + 58 by decide, pow_add]; rfl] at hlong
  obtain ⟨k, hk⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (8 : ℕ)) hlong
  have hkpos : 0 < k := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hk
  obtain ⟨h, u, hku, hu⟩ := adaptive_exists_odd_part k hkpos
  let q := 29 + h / 2
  let e := h % 2
  have hq : 29 ≤ q := by dsimp only [q]; omega
  have he : e ≤ 1 := by dsimp only [e]; omega
  have hfold : 818 + 2187 * j = 4 ^ q * (2 ^ e * u) := by
    rw [hk, hku, ← mul_assoc, ← pow_add,
      show 58 + h = 2 * q + e by dsimp only [q, e]; omega,
      pow_add, pow_mul]
    rw [← mul_assoc]
    rfl
  have hproxy : triplingPositiveMixedProxy q u < b :=
    triplingMixedMinusFour_proxyBudget hq hu.pos (by rw [← hfold]; clear * - hshape hraw; omega)
  have hpay := triplingAgreement_of_mixedMinusFourFolds hp hw (by omega : 15 ≤ q) he hu hproxy hbelow
  dsimp only at hpay
  rw [← hfold, show 2 + (818 + 2187 * j) = 820 + 2187 * j by omega] at hpay
  rw [hshape]
  exact (triplingSixGapEvenMinusFour_coordinates hp j).mpr hpay

#print axioms triplingSixGapEvenMinusFour_coordinates
#print axioms triplingSixGapEvenMinusFour_of_long

end CollatzConjecture
