import Mathlib

/-!
[lean-b] lean-52326b8237ae adjacent block-swap kappa sign tournament.
Abstract exact arithmetic over R, 0 < c < 2, s t >= 1, W > 0.
Token types (alpha, phi, kappa = alpha / (phi - 1)):
G0 (-c, 2, -c), B0 ((2-c)/2, 2, (2-c)/2), G1 (0, 2/3, 0),
B1 ((c+2)/6, 2/3, -(c+2)/2). Swap delta for adjacent blocks
X^s Y^t is W * (phi_X^s - 1) * (phi_Y^t - 1) * (kappa_X - kappa_Y).
Preferred orders B0<G0, G0<G1, G1<B1, B1<B0, B1<G0, G1<B0 have
delta > 0 (swapping strictly worsens); every reverse order has
delta < 0, by swap antisymmetry. Abstract only: the delta formula
itself and sequence-level tournament reduction are thinking-k paper.
-/

namespace CollatzConjecture.KappaSignTournament

/-- Swap delta for adjacent blocks with the given phi/kappa values. -/
def delta (W phiX phiY kappaX kappaY : ℝ) (s t : ℕ) : ℝ :=
  W * (phiX ^ s - 1) * (phiY ^ t - 1) * (kappaX - kappaY)

theorem kappaG0 (c : ℝ) : (-c) / (2 - 1) = -c := by ring

theorem kappaB0 (c : ℝ) : ((2 - c) / 2) / (2 - 1) = (2 - c) / 2 := by ring

theorem kappaG1 : (0 : ℝ) / (2 / 3 - 1) = 0 := by norm_num

theorem kappaB1 (c : ℝ) : ((c + 2) / 6) / (2 / 3 - 1) = -(c + 2) / 2 := by
  field_simp
  ring

theorem two_pow_sub_one_pos {s : ℕ} (hs : 1 ≤ s) : 0 < (2 : ℝ) ^ s - 1 := by
  have h : (1 : ℝ) < 2 ^ s := one_lt_pow₀ (by norm_num) (by omega)
  linarith

theorem two_thirds_pow_sub_one_neg {t : ℕ} (ht : 1 ≤ t) :
    (2 / 3 : ℝ) ^ t - 1 < 0 := by
  have h : (2 / 3 : ℝ) ^ t < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

/-- Swapping the two blocks negates the delta. -/
theorem delta_swap (W phiX phiY kappaX kappaY : ℝ) (s t : ℕ) :
    delta W phiY phiX kappaY kappaX t s
      = -delta W phiX phiY kappaX kappaY s t := by
  unfold delta
  ring

theorem delta_B0_G0_pos {c W : ℝ} (hc0 : 0 < c) (hW : 0 < W)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    0 < delta W 2 2 ((2 - c) / 2) (-c) s t := by
  unfold delta
  apply mul_pos
  · apply mul_pos
    · exact mul_pos hW (two_pow_sub_one_pos hs)
    · exact two_pow_sub_one_pos ht
  · linarith

theorem delta_G0_G1_pos {c W : ℝ} (hc0 : 0 < c) (hW : 0 < W)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    0 < delta W 2 (2 / 3) (-c) 0 s t := by
  unfold delta
  have h1 : 0 < W * ((2 : ℝ) ^ s - 1) := mul_pos hW (two_pow_sub_one_pos hs)
  have h2 : (2 / 3 : ℝ) ^ t - 1 < 0 := two_thirds_pow_sub_one_neg ht
  have h3 : -c - (0 : ℝ) < 0 := by linarith
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h1 h2) h3

theorem delta_G1_B1_pos {c W : ℝ} (hc0 : 0 < c) (hW : 0 < W)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    0 < delta W (2 / 3) (2 / 3) 0 (-(c + 2) / 2) s t := by
  unfold delta
  have h1 : W * ((2 / 3 : ℝ) ^ s - 1) < 0 :=
    mul_neg_of_pos_of_neg hW (two_thirds_pow_sub_one_neg hs)
  have h2 : (2 / 3 : ℝ) ^ t - 1 < 0 := two_thirds_pow_sub_one_neg ht
  have h3 : (0 : ℝ) - -(c + 2) / 2 > 0 := by linarith
  exact mul_pos (mul_pos_of_neg_of_neg h1 h2) h3

theorem delta_B1_B0_pos {c W : ℝ} (hW : 0 < W)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    0 < delta W (2 / 3) 2 (-(c + 2) / 2) ((2 - c) / 2) s t := by
  unfold delta
  have h1 : W * ((2 / 3 : ℝ) ^ s - 1) < 0 :=
    mul_neg_of_pos_of_neg hW (two_thirds_pow_sub_one_neg hs)
  have h2 : 0 < (2 : ℝ) ^ t - 1 := two_pow_sub_one_pos ht
  have h3 : -(c + 2) / 2 - (2 - c) / 2 < 0 := by linarith
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h1 h2) h3

theorem delta_B1_G0_pos {c W : ℝ} (hc2 : c < 2) (hW : 0 < W)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    0 < delta W (2 / 3) 2 (-(c + 2) / 2) (-c) s t := by
  unfold delta
  have h1 : W * ((2 / 3 : ℝ) ^ s - 1) < 0 :=
    mul_neg_of_pos_of_neg hW (two_thirds_pow_sub_one_neg hs)
  have h2 : 0 < (2 : ℝ) ^ t - 1 := two_pow_sub_one_pos ht
  have h3 : -(c + 2) / 2 - -c < 0 := by linarith
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h1 h2) h3

theorem delta_G1_B0_pos {c W : ℝ} (hc2 : c < 2) (hW : 0 < W)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    0 < delta W (2 / 3) 2 0 ((2 - c) / 2) s t := by
  unfold delta
  have h1 : W * ((2 / 3 : ℝ) ^ s - 1) < 0 :=
    mul_neg_of_pos_of_neg hW (two_thirds_pow_sub_one_neg hs)
  have h2 : 0 < (2 : ℝ) ^ t - 1 := two_pow_sub_one_pos ht
  have h3 : (0 : ℝ) - (2 - c) / 2 < 0 := by linarith
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h1 h2) h3

/-- Reverse orders: delta < 0, so swapping strictly worsens exactly
for the six preferred orders above. -/
theorem delta_G0_B0_neg {c W : ℝ} (hc0 : 0 < c) (hW : 0 < W)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    delta W 2 2 (-c) ((2 - c) / 2) s t < 0 := by
  have h := delta_B0_G0_pos hc0 hW ht hs
  rw [delta_swap] at h
  linarith

theorem delta_G1_G0_neg {c W : ℝ} (hc0 : 0 < c) (hW : 0 < W)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    delta W (2 / 3) 2 0 (-c) s t < 0 := by
  have h := delta_G0_G1_pos hc0 hW ht hs
  rw [delta_swap] at h
  linarith

theorem delta_B1_G1_neg {c W : ℝ} (hc0 : 0 < c) (hW : 0 < W)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    delta W (2 / 3) (2 / 3) (-(c + 2) / 2) 0 s t < 0 := by
  have h := delta_G1_B1_pos hc0 hW ht hs
  rw [delta_swap] at h
  linarith

theorem delta_B0_B1_neg {c W : ℝ} (hW : 0 < W)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    delta W 2 (2 / 3) ((2 - c) / 2) (-(c + 2) / 2) s t < 0 := by
  have h : 0 < delta W (2 / 3) 2 (-(c + 2) / 2) ((2 - c) / 2) t s :=
    delta_B1_B0_pos hW ht hs
  rw [delta_swap] at h
  linarith

theorem delta_G0_B1_neg {c W : ℝ} (hc2 : c < 2) (hW : 0 < W)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    delta W 2 (2 / 3) (-c) (-(c + 2) / 2) s t < 0 := by
  have h := delta_B1_G0_pos hc2 hW ht hs
  rw [delta_swap] at h
  linarith

theorem delta_B0_G1_neg {c W : ℝ} (hc2 : c < 2) (hW : 0 < W)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    delta W 2 (2 / 3) ((2 - c) / 2) 0 s t < 0 := by
  have h := delta_G1_B0_pos hc2 hW ht hs
  rw [delta_swap] at h
  linarith

end CollatzConjecture.KappaSignTournament
