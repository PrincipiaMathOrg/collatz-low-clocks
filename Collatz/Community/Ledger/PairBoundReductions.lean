import Mathlib

/-!
# Pair-bound reductions (n-f867cfda3f)

Exact abstract reductions from the pair-bound note: class propagation
`a0 = (3/4) a5`, `a1 = (3/4) a0`, `a2 = (3/4) a1`, `a4 = (3/4) a3`
gives `a2 = (27/64) a5`, so `a5 ≤ 11/20` implies `a2 ≤ 297/1280 < 1/4`
and `a0 ≤ 33/80 < 0.42` (the `k ≥ 2` quantifier is essential; the `k = 1`
values are recorded as a counterexample computation).  The quadrant
identity, the opposite-sign bounds in terms of the class-3 minimum
parameter `m`, the same-sign coefficient bound `9/16 + 27/64 = 63/64`,
and the finite hit-series coefficient-sum bound are proved with the
propagation / expansion / series representations as explicit hypotheses,
since the `inc_k` / `Phi_k` definitions are not in the ledger.
-/

namespace PairBoundReductions

/-- Class propagation chain: `a2 = (27/64) * a5` and `a1 = (9/16) * a5`. -/
theorem propagation_chain {a0 a1 a2 a5 : ℝ}
    (h0 : a0 = (3 / 4) * a5) (h1 : a1 = (3 / 4) * a0)
    (h2 : a2 = (3 / 4) * a1) :
    a1 = (9 / 16) * a5 ∧ a2 = (27 / 64) * a5 := by
  refine ⟨by rw [h1, h0]; ring, by rw [h2, h1, h0]; ring⟩

/-- `a4 = 3/4` from `a4 = (3/4) * a3` and `a3 = 1`. -/
theorem a4_eq {a3 a4 : ℝ} (h4 : a4 = (3 / 4) * a3) (h3 : a3 = 1) :
    a4 = 3 / 4 := by rw [h4, h3]; norm_num

/-- The headline reduction: `a5 ≤ 11/20` gives the `a2` and `a0` bounds. -/
theorem a0_a2_of_a5 {a0 a2 a5 : ℝ}
    (h0 : a0 = (3 / 4) * a5) (h2 : a2 = (27 / 64) * a5)
    (h5 : a5 ≤ 11 / 20) :
    a2 ≤ 297 / 1280 ∧ a2 < 1 / 4 ∧ a0 ≤ 33 / 80 ∧ a0 < 42 / 100 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h2]; linarith
  · rw [h2]; linarith
  · rw [h0]; linarith
  · rw [h0]; linarith

/-- `k = 1` counterexample arithmetic: `a5 = 1 > 11/20` and the pair
value `936497/1000000 + 9/16 = 1.498997 > 1.15`, so `k ≥ 2` is essential. -/
theorem k_one_counterexample :
    (1 : ℝ) > 11 / 20 ∧ (936497 : ℝ) / 1000000 + 9 / 16 > 23 / 20 := by
  constructor <;> norm_num

/-- Quadrant identity:
`|s0| + (9/16) |s1| = max |s0 - (9/16) s1| |s0 + (9/16) s1|`. -/
theorem quadrant (s0 s1 : ℝ) :
    |s0| + (9 / 16) * |s1| =
      max |s0 - (9 / 16) * s1| |s0 + (9 / 16) * s1| := by
  rcases le_total 0 s0 with hs0 | hs0 <;> rcases le_total 0 s1 with hs1 | hs1
  · have ht : (0:ℝ) ≤ (9 / 16) * s1 := mul_nonneg (by norm_num) hs1
    have hsum : |s0 + (9 / 16) * s1| = s0 + (9 / 16) * s1 :=
      abs_of_nonneg (by linarith)
    have hle : |s0 - (9 / 16) * s1| ≤ |s0 + (9 / 16) * s1| := by
      rw [hsum]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg hs0, abs_of_nonneg hs1, max_eq_right hle, hsum]
  · have ht : (9 / 16) * s1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) hs1
    have hdiff : |s0 - (9 / 16) * s1| = s0 - (9 / 16) * s1 :=
      abs_of_nonneg (by linarith)
    have hle : |s0 + (9 / 16) * s1| ≤ |s0 - (9 / 16) * s1| := by
      rw [hdiff]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg hs0, abs_of_nonpos hs1, max_eq_left hle, hdiff]; ring
  · have ht : (0:ℝ) ≤ (9 / 16) * s1 := mul_nonneg (by norm_num) hs1
    have hdiff : |s0 - (9 / 16) * s1| = -(s0 - (9 / 16) * s1) :=
      abs_of_nonpos (by linarith)
    have hle : |s0 + (9 / 16) * s1| ≤ |s0 - (9 / 16) * s1| := by
      rw [hdiff]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonpos hs0, abs_of_nonneg hs1, max_eq_left hle, hdiff]; ring
  · have ht : (9 / 16) * s1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) hs1
    have hsum : |s0 + (9 / 16) * s1| = -(s0 + (9 / 16) * s1) :=
      abs_of_nonpos (by linarith)
    have hle : |s0 - (9 / 16) * s1| ≤ |s0 + (9 / 16) * s1| := by
      rw [hsum]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonpos hs0, abs_of_nonpos hs1, max_eq_right hle, hsum]; ring

/-- Opposite-sign bound, first sign: `s0 ≤ (3/4) D` and `-s1 ≤ m D`
give `s0 - (9/16) s1 ≤ (3/4 + (9/16) m) D`. -/
theorem opposite_sign_pos {s0 s1 D m : ℝ}
    (hs0 : s0 ≤ (3 / 4) * D) (hs1 : -s1 ≤ m * D) :
    s0 - (9 / 16) * s1 ≤ (3 / 4 + (9 / 16) * m) * D := by
  have h : (9 / 16 : ℝ) * (-s1) ≤ (9 / 16) * (m * D) :=
    mul_le_mul_of_nonneg_left hs1 (by norm_num)
  linarith

/-- Opposite-sign bound, second sign: `-s0 ≤ (3/4) m D` and `s1 ≤ D`
give `-(s0 - (9/16) s1) ≤ ((3/4) m + 9/16) D`. -/
theorem opposite_sign_neg {s0 s1 D m : ℝ}
    (hs0 : -s0 ≤ (3 / 4) * m * D) (hs1 : s1 ≤ D) :
    -(s0 - (9 / 16) * s1) ≤ ((3 / 4) * m + 9 / 16) * D := by
  have h : (9 / 16 : ℝ) * s1 ≤ (9 / 16) * D :=
    mul_le_mul_of_nonneg_left hs1 (by norm_num)
  linarith

/-- Thresholds: `m ≤ 32/45` gives opposite-sign `≤ 23/20 = 1.15`;
`m ≤ 2/3` gives `≤ 9/8` and second sign `≤ 17/16`. -/
theorem m_thresholds {m : ℝ} :
    (m ≤ 32 / 45 → 3 / 4 + (9 / 16) * m ≤ 23 / 20) ∧
    (m ≤ 2 / 3 → 3 / 4 + (9 / 16) * m ≤ 9 / 8 ∧
      (3 / 4) * m + 9 / 16 ≤ 17 / 16) := by
  constructor
  · intro h; linarith
  · intro h; constructor <;> linarith

/-- Same-sign coefficient bound: `9/16 + 27/64 = 63/64`. -/
theorem same_sign_coeff {x y A : ℝ} (_hA : 0 ≤ A)
    (hx : |x| ≤ A) (hy : |y| ≤ A) :
    |(9 / 16) * x + (27 / 64) * y| ≤ (63 / 64) * A := by
  calc |(9 / 16) * x + (27 / 64) * y|
      ≤ |(9 / 16) * x| + |(27 / 64) * y| := abs_add_le _ _
    _ = (9 / 16) * |x| + (27 / 64) * |y| := by
        rw [abs_mul, abs_mul]; norm_num
    _ ≤ (9 / 16) * A + (27 / 64) * A := by
        gcongr <;> norm_num
    _ = (63 / 64) * A := by ring

/-- Same-sign total from the exact expansion (as hypothesis):
first bracket bounded by `(63/64) * a2 * Dk`, signed pair by `S * Dkm1`. -/
theorem same_sign_total {s0 s1 u v p q a2 Dk S Dkm1 : ℝ}
    (hexp : s0 + (9 / 16) * s1 =
      ((9 / 16) * u + (27 / 64) * v) + ((9 / 16) * p + (27 / 64) * q))
    (hfirst : |(9 / 16) * u + (27 / 64) * v| ≤ (63 / 64) * a2 * Dk)
    (hpair : |(9 / 16) * p + (27 / 64) * q| ≤ S * Dkm1) :
    |s0 + (9 / 16) * s1| ≤ (63 / 64) * a2 * Dk + S * Dkm1 := by
  rw [hexp]
  exact le_trans (abs_add_le _ _) (add_le_add hfirst hpair)

/-- Finite hit-series bound: a nonnegative-coefficient combination with
coefficient sum `f` of values in `[L, U]` lies in `[f * L, f * U]`. -/
theorem hit_series_bound {ι : Type*} (t : Finset ι)
    (c v : ι → ℝ) {f L U : ℝ}
    (hc : ∀ i ∈ t, 0 ≤ c i) (hsum : ∑ i ∈ t, c i = f)
    (hL : ∀ i ∈ t, L ≤ v i) (hU : ∀ i ∈ t, v i ≤ U) :
    f * L ≤ ∑ i ∈ t, c i * v i ∧ ∑ i ∈ t, c i * v i ≤ f * U := by
  constructor
  · rw [← hsum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hL i hi) (hc i hi)
  · rw [← hsum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hU i hi) (hc i hi)

end PairBoundReductions

#print axioms PairBoundReductions.propagation_chain
#print axioms PairBoundReductions.a0_a2_of_a5
#print axioms PairBoundReductions.quadrant
#print axioms PairBoundReductions.opposite_sign_pos
#print axioms PairBoundReductions.opposite_sign_neg
#print axioms PairBoundReductions.same_sign_coeff
#print axioms PairBoundReductions.same_sign_total
#print axioms PairBoundReductions.hit_series_bound
