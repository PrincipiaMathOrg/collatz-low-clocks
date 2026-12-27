import Mathlib
import Collatz.Community.Ledger.AssemblyCenteringCompletion

/-! lean-1dab16bb6355 (lean-g). Closed-class alpha limit and the
finite-K total-|c| excess identity, for thinking-g's 053a
closed-class screen. The operative hypothesis is the explicit
contraction |alpha_{k+1} - pi.f| <= rho * |alpha_k - pi.f| with
0 <= rho < 1 (the Dobrushin consequence of primitivity, stated as a
hypothesis; deriving it from R^q >= delta is the open instantiation
step, NOT proved here). Abstract only: concrete R/pi/linf, the
primitivity of any census matrix, persistence, gamma and StepOnS
are NOT established. -/

namespace ClosedClassAlphaLimit

open Filter Topology AssemblyCenteringCompletion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- alpha_k = linf . (R^k f), with powApply from the landed
AssemblyCenteringCompletion. -/
def alphaSeq (linf : ι → ℝ) (R : ι → ι → ℝ) (f : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ i, linf i * powApply R k f i

/-- Geometric rate from one-step contraction toward L. -/
theorem geom_bound (a : ℕ → ℝ) (L rho : ℝ) (hrho : 0 ≤ rho)
    (hcontr : ∀ k, |a (k + 1) - L| ≤ rho * |a k - L|) (k : ℕ) :
    |a k - L| ≤ rho ^ k * |a 0 - L| := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc |a (k + 1) - L| ≤ rho * |a k - L| := hcontr k
        _ ≤ rho * (rho ^ k * |a 0 - L|) :=
            mul_le_mul_of_nonneg_left ih hrho
        _ = rho ^ (k + 1) * |a 0 - L| := by ring

/-- alpha_k tends to L under contraction with rho < 1. -/
theorem tendsto_of_contraction (a : ℕ → ℝ) (L rho : ℝ)
    (hrho : 0 ≤ rho) (hrho1 : rho < 1)
    (hcontr : ∀ k, |a (k + 1) - L| ≤ rho * |a k - L|) :
    Tendsto a atTop (nhds L) := by
  have h0 : Tendsto (fun k => a k - L) atTop (nhds 0) := by
    have hg : Tendsto (fun k => rho ^ k * |a 0 - L|) atTop (nhds 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hrho hrho1).mul_const
          |a 0 - L|
    exact squeeze_zero_norm (fun k => by
      rw [Real.norm_eq_abs]
      exact geom_bound a L rho hrho hcontr k) hg
  have h := h0.add_const L
  simpa using h

/-- Finite signed telescoping total of c_k = a k - a (k+1). -/
theorem sum_c_eq (a : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (a k - a (k + 1)) = a 0 - a K := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- The signed total tends to a 0 - L. -/
theorem tendsto_sum_c (a : ℕ → ℝ) (L rho : ℝ)
    (hrho : 0 ≤ rho) (hrho1 : rho < 1)
    (hcontr : ∀ k, |a (k + 1) - L| ≤ rho * |a k - L|) :
    Tendsto (fun K => ∑ k ∈ Finset.range K, (a k - a (k + 1)))
      atTop (nhds (a 0 - L)) := by
  have h := tendsto_of_contraction a L rho hrho hrho1 hcontr
  have h2 : Tendsto (fun K => a 0 - a K) atTop (nhds (a 0 - L)) :=
    tendsto_const_nhds.sub h
  simp only [sum_c_eq]
  exact h2

/-- Positive part sum P and negative part sum N split |c| and c. -/
theorem sum_abs_eq_pos_add_neg (c : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, |c k|
      = (∑ k ∈ Finset.range K, max (c k) 0)
        + ∑ k ∈ Finset.range K, max (-c k) 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : 0 ≤ c k
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]
    ring
  · push_neg at h
    rw [abs_of_neg h, max_eq_right h.le, max_eq_left (by linarith)]
    ring

theorem sum_eq_pos_sub_neg (c : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, c k
      = (∑ k ∈ Finset.range K, max (c k) 0)
        - ∑ k ∈ Finset.range K, max (-c k) 0 := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : 0 ≤ c k
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · push_neg at h
    rw [max_eq_right h.le, max_eq_left (by linarith)]
    ring

/-- Sign excess is exactly twice the smaller side. -/
theorem excess_eq_two_min (c : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range K, |c k|) - |∑ k ∈ Finset.range K, c k|
      = 2 * min (∑ k ∈ Finset.range K, max (c k) 0)
          (∑ k ∈ Finset.range K, max (-c k) 0) := by
  have hP : 0 ≤ ∑ k ∈ Finset.range K, max (c k) 0 :=
    Finset.sum_nonneg (fun k _ => le_max_right _ _)
  have hN : 0 ≤ ∑ k ∈ Finset.range K, max (-c k) 0 :=
    Finset.sum_nonneg (fun k _ => le_max_right _ _)
  rw [sum_abs_eq_pos_add_neg c K, sum_eq_pos_sub_neg c K]
  by_cases h : (∑ k ∈ Finset.range K, max (c k) 0)
      ≤ ∑ k ∈ Finset.range K, max (-c k) 0
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]
    ring
  · push_neg at h
    rw [min_eq_right h.le, abs_of_nonneg (by linarith)]
    ring

theorem excess_nonneg (c : ℕ → ℝ) (K : ℕ) :
    0 ≤ (∑ k ∈ Finset.range K, |c k|)
      - |∑ k ∈ Finset.range K, c k| := by
  rw [excess_eq_two_min]
  have hP : 0 ≤ ∑ k ∈ Finset.range K, max (c k) 0 :=
    Finset.sum_nonneg (fun k _ => le_max_right _ _)
  have hN : 0 ≤ ∑ k ∈ Finset.range K, max (-c k) 0 :=
    Finset.sum_nonneg (fun k _ => le_max_right _ _)
  exact mul_nonneg (by norm_num) (le_min hP hN)

/-- Finite-K exact: total |c| equals |signed total| iff c is
sign-constant on range K. -/
theorem sum_abs_eq_abs_sum_iff (c : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range K, |c k|) = |∑ k ∈ Finset.range K, c k|
      ↔ (∀ k < K, 0 ≤ c k) ∨ (∀ k < K, c k ≤ 0) := by
  constructor
  · intro h
    have hex : (∑ k ∈ Finset.range K, |c k|)
        - |∑ k ∈ Finset.range K, c k| = 0 := by rw [h]; ring
    rw [excess_eq_two_min] at hex
    have hmin : min (∑ k ∈ Finset.range K, max (c k) 0)
        (∑ k ∈ Finset.range K, max (-c k) 0) = 0 := by linarith
    rcases min_choice (∑ k ∈ Finset.range K, max (c k) 0)
        (∑ k ∈ Finset.range K, max (-c k) 0) with hm | hm
    · right
      rw [hm] at hmin
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => le_max_right (c k) 0)).mp hmin
      intro k hk
      have hkk := this k (Finset.mem_range.mpr hk)
      have hle : c k ≤ max (c k) 0 := le_max_left _ _
      rw [hkk] at hle
      exact hle
    · left
      rw [hm] at hmin
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => le_max_right (-c k) 0)).mp hmin
      intro k hk
      have hkk := this k (Finset.mem_range.mpr hk)
      have hle : -c k ≤ max (-c k) 0 := le_max_left _ _
      rw [hkk] at hle
      linarith
  · rintro (h | h)
    · have h1 : ∑ k ∈ Finset.range K, |c k|
          = ∑ k ∈ Finset.range K, c k := by
        apply Finset.sum_congr rfl
        intro k hk
        exact abs_of_nonneg (h k (Finset.mem_range.mp hk))
      rw [h1, abs_of_nonneg]
      exact Finset.sum_nonneg (fun k hk =>
        h k (Finset.mem_range.mp hk))
    · have hsum : ∑ k ∈ Finset.range K, |c k|
          = -∑ k ∈ Finset.range K, c k := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        exact abs_of_nonpos (h k (Finset.mem_range.mp hk))
      rw [hsum, abs_of_nonpos]
      exact Finset.sum_nonpos (fun k hk =>
        h k (Finset.mem_range.mp hk))

/-- Instantiation wrapper: alpha_k = linf.(R^k f) tends to pi.f
under the explicit contraction hypothesis. Row-stochastic / mass /
stationarity hypotheses are the closed-class context; the
contraction is the operative explicit hypothesis and deriving it
from primitivity remains open. -/
theorem alpha_tendsto (linf pi : ι → ℝ) (R : ι → ι → ℝ) (f : ι → ℝ)
    (rho : ℝ) (hrho : 0 ≤ rho) (hrho1 : rho < 1)
    (hRnn : ∀ i j, 0 ≤ R i j)
    (hRrow : ∀ i, ∑ j, R i j = 1)
    (hpi : ∀ i, 0 ≤ pi i) (hpimass : ∑ i, pi i = 1)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hlinfmass : ∑ i, linf i = 1)
    (hcontr : ∀ k, |alphaSeq linf R f (k + 1) - ∑ i, pi i * f i|
      ≤ rho * |alphaSeq linf R f k - ∑ i, pi i * f i|) :
    Tendsto (alphaSeq linf R f) atTop (nhds (∑ i, pi i * f i)) :=
  tendsto_of_contraction _ _ rho hrho hrho1 hcontr

/-- Finite-K total-|c| for alpha: excess over |alpha_0-alpha_K|
is nonnegative, and equality holds iff c is sign-constant. -/
theorem alpha_excess (linf : ι → ℝ) (R : ι → ι → ℝ) (f : ι → ℝ)
    (K : ℕ) :
    0 ≤ (∑ k ∈ Finset.range K,
            |alphaSeq linf R f k - alphaSeq linf R f (k + 1)|)
          - |alphaSeq linf R f 0 - alphaSeq linf R f K|
    ∧ ((∑ k ∈ Finset.range K,
            |alphaSeq linf R f k - alphaSeq linf R f (k + 1)|)
          = |alphaSeq linf R f 0 - alphaSeq linf R f K|
        ↔ (∀ k < K, 0 ≤ alphaSeq linf R f k - alphaSeq linf R f (k + 1))
          ∨ (∀ k < K,
              alphaSeq linf R f k - alphaSeq linf R f (k + 1) ≤ 0)) := by
  constructor
  · have h := excess_nonneg
      (fun k => alphaSeq linf R f k - alphaSeq linf R f (k + 1)) K
    rwa [sum_c_eq] at h
  · have h := sum_abs_eq_abs_sum_iff
      (fun k => alphaSeq linf R f k - alphaSeq linf R f (k + 1)) K
    rwa [sum_c_eq] at h

end ClosedClassAlphaLimit

#print axioms ClosedClassAlphaLimit.alpha_tendsto
#print axioms ClosedClassAlphaLimit.sum_abs_eq_abs_sum_iff
