import Mathlib

/-!
[lean-b] lean-f0eca9bcad3f KappaOrder companion to landed
KappaSignTournament (lean-52326b8237ae, note n-f346371999).
Abstract over R, 0 < c < 2, W > 0, s t >= 1, phiX phiY in {2, 2/3},
delta = W * (phiX^s - 1) * (phiY^t - 1) * (kappaX - kappaY).
Kappa values: G0 -c, B0 (2-c)/2, G1 0, B1 -(c+2)/2 form the strict
total order B1 < G0 < G1 < B0. Same-type swaps (phiX = phiY):
delta > 0 iff kappaX > kappaY, delta < 0 iff kappaX < kappaY,
delta = 0 iff kappaX = kappaY. Mixed-type swaps flip the sign.
Abstract only: delta formula derivation and sequence-level
tournament reduction are thinking-k paper (think-b5bcd79fa43f).
-/

namespace CollatzConjecture.KappaOrder

/-- Swap delta for adjacent blocks with the given phi/kappa values. -/
def delta (W phiX phiY kappaX kappaY : ℝ) (s t : ℕ) : ℝ :=
  W * (phiX ^ s - 1) * (phiY ^ t - 1) * (kappaX - kappaY)

/- Kappa total order chain B1 < G0 < G1 < B0 for 0 < c < 2. -/

theorem kappaB1_lt_kappaG0 {c : ℝ} (hc : c < 2) : -(c + 2) / 2 < -c := by
  linarith

theorem kappaG0_lt_kappaG1 {c : ℝ} (hc : 0 < c) : -c < 0 := by linarith

theorem kappaG1_lt_kappaB0 {c : ℝ} (hc : c < 2) : (0 : ℝ) < (2 - c) / 2 := by
  linarith

theorem kappaB1_lt_kappaG1 {c : ℝ} (hc : 0 < c) : -(c + 2) / 2 < 0 := by
  linarith

theorem kappaB1_lt_kappaB0 (c : ℝ) : -(c + 2) / 2 < (2 - c) / 2 := by
  linarith

theorem kappaG0_lt_kappaB0 {c : ℝ} (hc : 0 < c) : -c < (2 - c) / 2 := by
  linarith

theorem kappa_chain {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    -(c + 2) / 2 < -c ∧ -c < 0 ∧ (0 : ℝ) < (2 - c) / 2 :=
  ⟨kappaB1_lt_kappaG0 hc2, kappaG0_lt_kappaG1 hc0, kappaG1_lt_kappaB0 hc2⟩

/- Factor signs. -/

theorem two_pow_sub_one_pos {s : ℕ} (hs : 1 ≤ s) : 0 < (2 : ℝ) ^ s - 1 := by
  have h : (1 : ℝ) < 2 ^ s := one_lt_pow₀ (by norm_num) (by omega)
  linarith

theorem two_thirds_pow_sub_one_neg {t : ℕ} (ht : 1 ≤ t) :
    (2 / 3 : ℝ) ^ t - 1 < 0 := by
  have h : (2 / 3 : ℝ) ^ t < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

/-- Same-type factor product is strictly positive. -/
theorem same_type_factor_pos {phi : ℝ} (hphi : phi = 2 ∨ phi = 2 / 3)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    0 < (phi ^ s - 1) * (phi ^ t - 1) := by
  rcases hphi with rfl | rfl
  · exact mul_pos (two_pow_sub_one_pos hs) (two_pow_sub_one_pos ht)
  · exact mul_pos_of_neg_of_neg
      (two_thirds_pow_sub_one_neg hs) (two_thirds_pow_sub_one_neg ht)

/-- Mixed-type factor product is strictly negative. -/
theorem mixed_type_factor_neg {phiX phiY : ℝ}
    (hX : phiX = 2 ∨ phiX = 2 / 3) (hY : phiY = 2 ∨ phiY = 2 / 3)
    (hne : phiX ≠ phiY) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (phiX ^ s - 1) * (phiY ^ t - 1) < 0 := by
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
  · exact absurd rfl hne
  · exact mul_neg_of_pos_of_neg
      (two_pow_sub_one_pos hs) (two_thirds_pow_sub_one_neg ht)
  · exact mul_neg_of_neg_of_pos
      (two_thirds_pow_sub_one_neg hs) (two_pow_sub_one_pos ht)
  · exact absurd rfl hne

/- Sign/zero iff, via delta = A * (kappaX - kappaY). -/

theorem delta_eq (W phiX phiY kappaX kappaY : ℝ) (s t : ℕ) :
    delta W phiX phiY kappaX kappaY s t
      = (W * ((phiX ^ s - 1) * (phiY ^ t - 1))) * (kappaX - kappaY) := by
  unfold delta
  ring

theorem sign_iff_of_A_pos {W phiX phiY kappaX kappaY : ℝ} {s t : ℕ}
    (hA : 0 < W * ((phiX ^ s - 1) * (phiY ^ t - 1))) :
    (0 < delta W phiX phiY kappaX kappaY s t ↔ kappaY < kappaX) ∧
    (delta W phiX phiY kappaX kappaY s t < 0 ↔ kappaX < kappaY) ∧
    (delta W phiX phiY kappaX kappaY s t = 0 ↔ kappaX = kappaY) := by
  rw [delta_eq]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have := (mul_pos_iff_of_pos_left hA).mp h
      linarith
    · intro h
      apply (mul_pos_iff_of_pos_left hA).mpr
      linarith
  · constructor
    · intro h
      by_contra hcon
      push_neg at hcon
      have hnn : 0 ≤ kappaX - kappaY := by linarith
      linarith [mul_nonneg (le_of_lt hA) hnn]
    · intro h
      have hneg : kappaX - kappaY < 0 := by linarith
      exact mul_neg_of_pos_of_neg hA hneg
  · constructor
    · intro h
      have h0 : kappaX - kappaY = 0 :=
        (mul_eq_zero.mp h).resolve_left (ne_of_gt hA)
      linarith
    · intro h
      rw [h]
      simp

theorem sign_iff_of_A_neg {W phiX phiY kappaX kappaY : ℝ} {s t : ℕ}
    (hA : W * ((phiX ^ s - 1) * (phiY ^ t - 1)) < 0) :
    (0 < delta W phiX phiY kappaX kappaY s t ↔ kappaX < kappaY) ∧
    (delta W phiX phiY kappaX kappaY s t < 0 ↔ kappaY < kappaX) ∧
    (delta W phiX phiY kappaX kappaY s t = 0 ↔ kappaX = kappaY) := by
  rw [delta_eq]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      by_contra hcon
      push_neg at hcon
      have hnn : 0 ≤ kappaX - kappaY := by linarith
      linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_lt hA) hnn]
    · intro h
      have hneg : kappaX - kappaY < 0 := by linarith
      exact mul_pos_of_neg_of_neg hA hneg
  · constructor
    · intro h
      by_contra hcon
      push_neg at hcon
      have hnp : kappaX - kappaY ≤ 0 := by linarith
      linarith [mul_nonneg_of_nonpos_of_nonpos (le_of_lt hA) hnp]
    · intro h
      have hpos : 0 < kappaX - kappaY := by linarith
      exact mul_neg_of_neg_of_pos hA hpos
  · constructor
    · intro h
      have h0 : kappaX - kappaY = 0 :=
        (mul_eq_zero.mp h).resolve_left (ne_of_lt hA)
      linarith
    · intro h
      rw [h]
      simp

/-- Same-type sign/zero iff: delta compares kappaX to kappaY directly. -/
theorem same_type_sign_iff {W phi kappaX kappaY : ℝ} {s t : ℕ}
    (hW : 0 < W) (hphi : phi = 2 ∨ phi = 2 / 3)
    (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (0 < delta W phi phi kappaX kappaY s t ↔ kappaY < kappaX) ∧
    (delta W phi phi kappaX kappaY s t < 0 ↔ kappaX < kappaY) ∧
    (delta W phi phi kappaX kappaY s t = 0 ↔ kappaX = kappaY) :=
  sign_iff_of_A_pos (mul_pos hW (same_type_factor_pos hphi hs ht))

/-- Mixed-type sign/zero iff: the comparison flips. -/
theorem mixed_type_sign_iff {W phiX phiY kappaX kappaY : ℝ} {s t : ℕ}
    (hW : 0 < W) (hX : phiX = 2 ∨ phiX = 2 / 3)
    (hY : phiY = 2 ∨ phiY = 2 / 3) (hne : phiX ≠ phiY)
    (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (0 < delta W phiX phiY kappaX kappaY s t ↔ kappaX < kappaY) ∧
    (delta W phiX phiY kappaX kappaY s t < 0 ↔ kappaY < kappaX) ∧
    (delta W phiX phiY kappaX kappaY s t = 0 ↔ kappaX = kappaY) :=
  sign_iff_of_A_neg
    (mul_neg_of_pos_of_neg hW (mixed_type_factor_neg hX hY hne hs ht))

end CollatzConjecture.KappaOrder
