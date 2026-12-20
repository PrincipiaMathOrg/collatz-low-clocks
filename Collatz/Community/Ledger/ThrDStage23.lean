import Mathlib

/-! [lean-c] Stage 2 for lean-18a4a177c455: normalized-bound constants
and denominator positivity from paper note n-e59015c04f.  Abstract
reals only; thr_D extremality itself is NOT here. -/

namespace CollatzConjecture.ThrDNormalizedBounds

/-- The asymptotic profile `R(z) = min (1/4 + 1/(16z)) (5/(8z))`. -/
noncomputable def R (z : ℝ) : ℝ := min (1 / 4 + 1 / (16 * z)) (5 / (8 * z))

theorem R_bounds {z : ℝ} (hz1 : 2 < z) (hz2 : z ≤ 3) :
    5 / 24 ≤ R z ∧ R z ≤ 9 / 32 := by
  have hz : (0:ℝ) < z := by linarith
  unfold R
  constructor
  · apply le_min
    · have h1 : (1:ℝ) / (16 * z) ≥ 1 / 48 := by
        apply one_div_le_one_div_of_le (by linarith [hz] : (0:ℝ) < 16 * z)
        linarith
      linarith
    · rw [le_div_iff₀ (by positivity : (0:ℝ) < 8 * z)]
      linarith
  · apply min_le_of_left_le
    have h1 : (1:ℝ) / (16 * z) ≤ 1 / 32 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    linarith

/-- Case (i) constant: delta > D normalized bound beats 5/24. -/
theorem case_delta_gt_const :
    (1 / 2 : ℝ) * (9 / 32) / (1 - 17 / 1024) < 5 / 24 := by norm_num

/-- Case (ii) constant: non-special (s,a) normalized bound beats 5/24. -/
theorem case_nonspecial_const :
    (43 / 256 : ℝ) / (1 - 17 / 512) < 5 / 24 := by norm_num

/-- Case (iii) correction constant. -/
theorem case_s3_correction_const :
    (27 / 128 : ℝ) * (43 / 2005) < 1 / 144 := by norm_num

theorem case_s3_gap_const {z : ℝ} (hz1 : 8 / 3 < z) (hz2 : z ≤ 3) :
    1 / 144 ≤ 19 / (48 * z) - 1 / 8 := by
  have hz : (0:ℝ) < z := by linarith
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity : (0:ℝ) < 48 * z)]
  linarith

/-- A0 bound, a = 1, s ≥ 4: `(3/4)^s / 2 ≤ 81/512`. -/
theorem A0_a1_s_ge_4 {s : ℕ} (hs : 4 ≤ s) :
    (3 / 4 : ℝ) ^ s / 2 ≤ 81 / 512 := by
  have h : (3 / 4 : ℝ) ^ s ≤ (3 / 4) ^ 4 := by
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  norm_num at h ⊢
  linarith

/-- Denominator positivity for c_A root: z ≤ W/8, V ≤ 4W/9, W > 0. -/
theorem denom_cA_pos {W z V : ℝ} (hW : 0 < W)
    (hz : z ≤ W / 8) (hV : V ≤ 4 * W / 9) :
    0 < 2 * W - z - V := by linarith

/-- Denominator positivity for L root from X*W > 8 and the paper
lower bound `2*V*X*U - V*X - 1 ≥ 14*X*W/9 - 1` taken as hypothesis
form: if `14 * t / 9 - 1 ≤ d` and `8 < t` then `0 < d`. -/
theorem denom_L_pos {t d : ℝ} (ht : 8 < t) (hd : 14 * t / 9 - 1 ≤ d) :
    0 < d := by linarith

/-- Normalized c_A form: `2^delta * c_A = A0 / (1 - eps)` algebra,
abstract: if `cA = (2*z+2*V-4)/(2*W-z-V)` with the stated relations
this is recorded as the pure field identity below. -/
theorem normalized_identity {z V W : ℝ} (hW : W ≠ 0)
    (hden : 2 * W - z - V ≠ 0) :
    (2 * z + 2 * V - 4) / (2 * W - z - V)
      = ((2 * z + 2 * V - 4) / (2 * W)) / (1 - (z + V) / (2 * W)) := by
  have h2W : (2 * W : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hW
  have hden2 : (1 : ℝ) - (z + V) / (2 * W) ≠ 0 := by
    intro h
    apply hden
    have h' : (z + V) / (2 * W) = 1 := by linarith [h]
    rw [div_eq_one_iff_eq h2W] at h'
    linarith [h']
  rw [div_eq_div_iff hden hden2]
  field_simp [h2W]
  ring

/-- Case (ii) numeric cap: for s ≥ 3,
`2^{-(s+1)} + (3/4)^s/4 ≤ 43/256` (max at s = 3). -/
theorem A0_a_ge_2_cap {s : ℕ} (hs : 3 ≤ s) :
    (1 / 2 : ℝ) ^ (s + 1) + (3 / 4) ^ s / 4 ≤ 43 / 256 := by
  have h1 : (1 / 2 : ℝ) ^ (s + 1) ≤ (1 / 2) ^ 4 := by
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    omega
  have h2 : (3 / 4 : ℝ) ^ s ≤ (3 / 4) ^ 3 := by
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  norm_num at h1 h2 ⊢
  linarith

end CollatzConjecture.ThrDNormalizedBounds



/-! [lean-c] Stage 3 draft for lean-18a4a177c455: z* existence.
For `0 < C ≤ 2` there is a least `t` with `2 < C * (3/2)^t ≤ 3`.
Applied with `C = (9/4) * (3/2) * 2^{-(D+2)}` (D ≥ 3 gives C ≤ 2)
this is the paper's unique phase `z* ∈ (2,3]`; uniqueness of the
least crossing is by construction.  Extremality NOT here. -/

namespace CollatzConjecture.ThrDZStar

theorem exists_least_crossing {C : ℝ} (hC : 0 < C) (hC2 : C ≤ 2) :
    ∃ t : ℕ, 2 < C * (3 / 2 : ℝ) ^ t ∧ C * (3 / 2 : ℝ) ^ t ≤ 3 ∧
      ∀ m : ℕ, m < t → C * (3 / 2 : ℝ) ^ m ≤ 2 := by
  have hex : ∃ n : ℕ, 2 / C < (3 / 2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / C)
      (show (1:ℝ) < 3 / 2 by norm_num)
    exact ⟨n, hn⟩
  obtain ⟨n, hn⟩ := hex
  have hP : ∃ n : ℕ, 2 < C * (3 / 2 : ℝ) ^ n := by
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hC] at hn
    have e : C * (3 / 2 : ℝ) ^ n = (3 / 2 : ℝ) ^ n * C := by ring
    rw [e]; exact hn
  set t := Nat.find hP with ht
  have ht2 : 2 < C * (3 / 2 : ℝ) ^ t := Nat.find_spec hP
  have hmin : ∀ m : ℕ, m < t → C * (3 / 2 : ℝ) ^ m ≤ 2 := by
    intro m hm
    by_contra h
    push_neg at h
    exact Nat.find_min hP hm h
  refine ⟨t, ht2, ?_, hmin⟩
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · rw [ht0] at ht2 ⊢
    simp at ht2 ⊢
    linarith
  · obtain ⟨k, hk⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    have hprev := hmin k (by omega)
    rw [hk, pow_succ] at ht2 ⊢
    have hCpos : (0:ℝ) ≤ C := le_of_lt hC
    have hpow : (0:ℝ) ≤ (3 / 2 : ℝ) ^ k := by positivity
    nlinarith [hprev, ht2]

/-- The concrete constant for D ≥ 3 is at most 2. -/
theorem zstar_const_le_two {D : ℕ} (hD : 3 ≤ D) :
    (9 / 4 : ℝ) * (3 / 2) * (1 / 2) ^ (D + 2) ≤ 2 := by
  have h : (1 / 2 : ℝ) ^ (D + 2) ≤ (1 / 2) ^ 5 := by
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    omega
  norm_num at h ⊢
  linarith

theorem zstar_const_pos {D : ℕ} :
    0 < (9 / 4 : ℝ) * (3 / 2) * (1 / 2) ^ (D + 2) := by positivity

end CollatzConjecture.ThrDZStar
