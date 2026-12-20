import Mathlib

/-!
# The Fits exceptional-range threshold (n-0a1696f2e4)

With `U(M) = ⌊2^(M/2000000)⌋`: for every natural `M ≥ 1`,
`1523 M / 1000 < U(M) ↔ 52505778 ≤ M` (`threshold`). The hypothesis `M ≥ 1` is needed:
at `M = 0`, `U = 1 > 0`, so the unrestricted statement is false (`not_threshold_zero`).

Proof: `φ x = 2^(x/2000000) - (1523/1000) x` is convex. Exact power certificates give
`2^(52505778/2000000) ≥ 79966311` and `2^(52505777/2000000) ≤ 79966298` (kernel checks of
`79966311^2000000 ≤ 2^52505778` and `2^52505777 ≤ 79966298^2000000`). So `φ < 0` at `1` and at
`52505777`, hence on the whole segment, and `φ(52505778) > 1` with a positive secant slope, hence
`φ > 1` beyond it.
-/

namespace CollatzConjecture.FitsExceptionalThreshold


open Real

/-- `g x = 2^(x/2000000)`. -/
noncomputable def g (x : ℝ) : ℝ := (2 : ℝ) ^ (x / 2000000)

/-- `φ x = g x - (1523/1000) x`. -/
noncomputable def φ (x : ℝ) : ℝ := g x - 1523 / 1000 * x

theorem g_pos (x : ℝ) : 0 < g x := by unfold g; positivity

theorem φ_convex : ConvexOn ℝ Set.univ φ := by
  have h1 : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (Real.log 2 / 2000000 * x)) := by
    have := convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ (Real.log 2 / 2000000))
    simpa [Function.comp_def] using this
  have h2 : ConvexOn ℝ Set.univ (fun x : ℝ => -(1523 / 1000) * x) :=
    (LinearMap.mulLeft ℝ (-(1523 / 1000 : ℝ))).convexOn convex_univ
  have e : φ = (fun x : ℝ => Real.exp (Real.log 2 / 2000000 * x)) +
      (fun x : ℝ => -(1523 / 1000) * x) := by
    funext x
    simp only [φ, g, Pi.add_apply]
    rw [Real.rpow_def_of_pos (by norm_num)]
    ring_nf
  rw [e]; exact h1.add h2

theorem g_pow (N : ℕ) : g N ^ 2000000 = (2 : ℝ) ^ N := by
  unfold g
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    show (N : ℝ) / 2000000 * ((2000000 : ℕ) : ℝ) = (N : ℝ) by push_cast; ring,
    Real.rpow_natCast]

theorem le_g_of {y : ℝ} (hy : 0 ≤ y) (N : ℕ) (h : y ^ 2000000 ≤ (2 : ℝ) ^ N) : y ≤ g N := by
  rw [← g_pow] at h
  exact (pow_le_pow_iff_left₀ hy (g_pos _).le (by norm_num)).1 h

theorem g_le_of {y : ℝ} (hy : 0 ≤ y) (N : ℕ) (h : (2 : ℝ) ^ N ≤ y ^ 2000000) : g N ≤ y := by
  rw [← g_pow] at h
  exact (pow_le_pow_iff_left₀ (g_pos _).le hy (by norm_num)).1 h

/-- `79966311^2000000 ≤ 2^52505778` (exponents kept below the kernel's `2^24` pow limit). -/
theorem cert_lower : (79966311 : ℕ) ^ 2000000 ≤ (2 ^ 13126444) ^ 4 * 2 ^ 2 := by decide +kernel

/-- `2^52505777 ≤ 79966298^2000000`. -/
theorem cert_upper : ((2 : ℕ) ^ 13126444) ^ 4 * 2 ≤ 79966298 ^ 2000000 := by decide +kernel

theorem g_M0 : (79966311 : ℝ) ≤ g (52505778 : ℕ) := by
  refine le_g_of (by norm_num) _ ?_
  have e : (2 : ℕ) ^ 52505778 = (2 ^ 13126444) ^ 4 * 2 ^ 2 := by
    rw [show (52505778 : ℕ) = 13126444 * 4 + 2 by norm_num, pow_add, pow_mul]
  have := cert_lower
  rw [← e] at this
  exact_mod_cast this

theorem g_M1 : g (52505777 : ℕ) ≤ 79966298 := by
  refine g_le_of (by norm_num) _ ?_
  have e : (2 : ℕ) ^ 52505777 = (2 ^ 13126444) ^ 4 * 2 := by
    rw [show (52505777 : ℕ) = 13126444 * 4 + 1 by norm_num, pow_succ, pow_mul]
  have := cert_upper
  rw [← e] at this
  exact_mod_cast this

theorem g_one : g (1 : ℕ) ≤ 3 / 2 := by
  refine g_le_of (by norm_num) _ ?_
  calc (2 : ℝ) ^ 1 ≤ (3 / 2) ^ 2 := by norm_num
    _ ≤ (3 / 2) ^ 2000000 := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- `φ ≤ 0` on `[1, 52505777]`. -/
theorem φ_nonpos {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 52505777) : φ x ≤ 0 := by
  have a : φ 1 ≤ 0 := by
    have := g_one; push_cast at this; unfold φ; linarith
  have b : φ 52505777 ≤ 0 := by
    have := g_M1; push_cast at this; unfold φ; linarith
  have hx : x ∈ segment ℝ (1 : ℝ) 52505777 := by
    rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩
  have := φ_convex.le_on_segment (Set.mem_univ _) (Set.mem_univ _) hx
  exact this.trans (max_le a b)

/-- `φ > 1` on `[52505778, ∞)`. -/
theorem φ_gt_one {x : ℝ} (h : 52505778 ≤ x) : 1 < φ x := by
  have a : φ 52505777 ≤ 0 := by
    have := g_M1; push_cast at this; unfold φ; linarith
  have b : 1 + 10 < φ 52505778 := by
    have := g_M0; push_cast at this; unfold φ; linarith
  rcases h.lt_or_eq with h | h
  · have := φ_convex.slope_mono_adjacent (Set.mem_univ (52505777 : ℝ)) (Set.mem_univ x)
      (show (52505777 : ℝ) < 52505778 by norm_num) h
    have hpos : 0 < (φ 52505778 - φ 52505777) / (52505778 - 52505777) := by
      apply div_pos <;> linarith
    have hr := lt_of_lt_of_le hpos this
    have := (div_pos_iff_of_pos_right (show (0 : ℝ) < x - 52505778 by linarith)).1 hr
    linarith
  · rw [← h]; linarith

/-- The threshold, for every `M ≥ 1`. -/
theorem threshold (M : ℕ) (hM : 1 ≤ M) :
    (1523 * M / 1000 : ℝ) < ((⌊(2 : ℝ) ^ ((M : ℝ) / 2000000)⌋ : ℤ) : ℝ) ↔ 52505778 ≤ M := by
  have hg : (2 : ℝ) ^ ((M : ℝ) / 2000000) = g M := rfl
  rw [hg]
  constructor
  · intro h
    by_contra hlt
    have hφ := φ_nonpos (x := M) (by exact_mod_cast hM) (by exact_mod_cast (by omega : M ≤ 52505777))
    have := Int.floor_le (g M)
    unfold φ at hφ
    linarith
  · intro h
    have hφ := φ_gt_one (x := M) (by exact_mod_cast h)
    have := Int.sub_one_lt_floor (g M)
    unfold φ at hφ
    linarith

/-- Without `M ≥ 1` the claim fails at `M = 0`. -/
theorem not_threshold_zero :
    ¬ ∀ M : ℕ, ((1523 * M / 1000 : ℝ) < ((⌊(2 : ℝ) ^ ((M : ℝ) / 2000000)⌋ : ℤ) : ℝ) ↔
      52505778 ≤ M) := by
  intro h
  have := (h 0).1 (by norm_num)
  omega

end CollatzConjecture.FitsExceptionalThreshold
