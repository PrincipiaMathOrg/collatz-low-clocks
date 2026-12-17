import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

open Set intervalIntegral

namespace CollatzConjecture.ConvexExpWeightPairedSum

/-- Nat-parameter form exactly as specified: `x^(o-1) * exp((o-1)^2/x)`. -/
noncomputable def weightNat (o : ℕ) (x : ℝ) : ℝ :=
  x ^ (o - 1) * Real.exp (((o - 1 : ℕ) : ℝ) ^ 2 / x)

private lemma hasDerivAt_weightNat {o : ℕ} {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (weightNat o)
      (weightNat o x * (((o - 1 : ℕ) : ℝ) / x - ((o - 1 : ℕ) : ℝ) ^ 2 / x ^ 2)) x := by
  set a : ℝ := ((o - 1 : ℕ) : ℝ) with ha
  have hpow : HasDerivAt (fun y : ℝ => y ^ (o - 1)) ((o - 1 : ℕ) * x ^ (o - 1 - 1)) x := by
    simpa using hasDerivAt_pow (o - 1) x
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (a ^ 2 / y))
      (Real.exp (a ^ 2 / x) * (-(a ^ 2) / x ^ 2)) x := by
    have hdiv : HasDerivAt (fun y : ℝ => a ^ 2 / y) (-(a ^ 2) / x ^ 2) x := by
      simpa using HasDerivAt.fun_div (hasDerivAt_const x (a ^ 2)) (hasDerivAt_id x) hx
    convert (Real.hasDerivAt_exp (a ^ 2 / x)).comp x hdiv using 1
    ext y
    simp [Function.comp_def]
  have h := hpow.mul hexp
  have h' : HasDerivAt (weightNat o)
      ((o - 1 : ℕ) * x ^ (o - 1 - 1) * Real.exp (a ^ 2 / x) +
        x ^ (o - 1) * (Real.exp (a ^ 2 / x) * (-(a ^ 2) / x ^ 2))) x := h
  convert h' using 1
  unfold weightNat
  rw [ha]
  cases o with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      field_simp
      ring

theorem convexOn_weightNat {o : ℕ} (ho : 2 ≤ o) :
    ConvexOn ℝ (Set.Ioi 0) (weightNat o) := by
  set a : ℝ := ((o - 1 : ℕ) : ℝ) with ha
  have ha1 : 1 ≤ a := by
    rw [ha]
    exact_mod_cast Nat.le_sub_of_add_le (by omega : 1 + 1 ≤ o)
  -- explicit first and second derivatives
  set f' : ℝ → ℝ := fun x => weightNat o x * (a / x - a ^ 2 / x ^ 2) with hf'
  set f'' : ℝ → ℝ := fun x => weightNat o x *
    ((a / x - a ^ 2 / x ^ 2) ^ 2 + (-a / x ^ 2 + 2 * a ^ 2 / x ^ 3)) with hf''
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := f') (f'' := f'') (convex_Ioi 0) ?_ ?_ ?_ ?_
  · intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    exact ((hasDerivAt_weightNat hx0).continuousAt).continuousWithinAt
  · intro x hx
    have hxpos : 0 < x := by simpa using hx
    have hx0 : x ≠ 0 := ne_of_gt hxpos
    exact (hasDerivAt_weightNat hx0).hasDerivWithinAt
  · intro x hx
    have hxpos : 0 < x := by simpa using hx
    have hx0 : x ≠ 0 := ne_of_gt hxpos
    have hfderiv : HasDerivAt (weightNat o) (f' x) x := hasDerivAt_weightNat hx0
    have hg : HasDerivAt (fun y : ℝ => a / y - a ^ 2 / y ^ 2)
        (-a / x ^ 2 + 2 * a ^ 2 / x ^ 3) x := by
      have h1 : HasDerivAt (fun y : ℝ => a / y) (-a / x ^ 2) x := by
        simpa using HasDerivAt.fun_div (hasDerivAt_const x a) (hasDerivAt_id x) hx0
      have h2 : HasDerivAt (fun y : ℝ => a ^ 2 / y ^ 2) (-(2 * a ^ 2) / x ^ 3) x := by
        have := HasDerivAt.fun_div (hasDerivAt_const x (a ^ 2)) (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx0)
        convert this using 1
        field_simp
        ring
      convert h1.sub h2 using 1
      ring
    have h := hfderiv.mul hg
    -- f' as a function is weight * g; rewrite the product derivative
    have hfun : f' = fun y => weightNat o y * (a / y - a ^ 2 / y ^ 2) := rfl
    rw [hfun]
    convert h.hasDerivWithinAt using 1
    simp [hf'', hf']
    ring
  · intro x hx
    have hx0 : 0 < x := by simpa using hx
    have hweight : 0 ≤ weightNat o x := by
      unfold weightNat
      positivity
    show 0 ≤ weightNat o x *
      ((a / x - a ^ 2 / x ^ 2) ^ 2 + (-a / x ^ 2 + 2 * a ^ 2 / x ^ 3))
    apply mul_nonneg hweight
    -- bracket = (a/x^2) * ((a-1)*(1-a/x)^2 + (a/x)^2) ≥ 0
    have key : (a / x - a ^ 2 / x ^ 2) ^ 2 + (-a / x ^ 2 + 2 * a ^ 2 / x ^ 3)
        = (a / x ^ 2) * ((a - 1) * (1 - a / x) ^ 2 + (a / x) ^ 2) := by
      field_simp
      ring
    rw [key]
    positivity

/-- Midpoint Hermite–Hadamard for a continuous convex function on `(0, ∞)`. -/
theorem midpoint_le_integral {f : ℝ → ℝ} (hfconv : ConvexOn ℝ (Set.Ioi 0) f)
    (hfcont : ContinuousOn f (Set.Ioi 0)) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (b - a) * f ((a + b) / 2) ≤ ∫ x in a..b, f x := by
  set m : ℝ := (a + b) / 2 with hm
  set L : ℝ := (b - a) / 2 with hL
  have hLpos : 0 < L := by rw [hL]; linarith
  have hInt : IntervalIntegrable f MeasureTheory.volume a b :=
    (hfcont.mono (fun x hx => by
      simp only [mem_Icc] at hx; show x ∈ Set.Ioi 0; simp only [mem_Ioi]; linarith [hx.1])
      ).intervalIntegrable_of_Icc hab.le
  have hcont_sub : ContinuousOn (fun u : ℝ => f (m - u)) (Set.Icc 0 L) := by
    apply hfcont.comp (by fun_prop)
    intro u hu
    simp only [mem_Icc] at hu
    show m - u ∈ Set.Ioi 0
    simp only [mem_Ioi]
    have hu2 := hu.2
    rw [hL] at hu2
    rw [hm]
    linarith [hu2]
  have hcont_add : ContinuousOn (fun u : ℝ => f (m + u)) (Set.Icc 0 L) := by
    apply hfcont.comp (by fun_prop)
    intro u hu
    simp only [mem_Icc] at hu
    show m + u ∈ Set.Ioi 0
    simp only [mem_Ioi]
    rw [hm] at ⊢
    linarith [hu.1]
  have hpair : (∫ x in a..b, f x)
      = ∫ u in (0:ℝ)..L, (f (m - u) + f (m + u)) := by
    have h1 : (∫ u in (0:ℝ)..L, f (m + u)) = ∫ x in m..b, f x := by
      rw [intervalIntegral.integral_comp_add_left]
      congr 1 <;> simp [hm, hL] <;> ring
    have h2 : (∫ u in (0:ℝ)..L, f (m - u)) = ∫ x in a..m, f x := by
      rw [intervalIntegral.integral_comp_sub_left]
      congr 1 <;> simp [hm, hL] <;> ring
    rw [intervalIntegral.integral_add
      (hcont_sub.intervalIntegrable_of_Icc hLpos.le)
      (hcont_add.intervalIntegrable_of_Icc hLpos.le), h1, h2]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hfcont.mono (fun x hx => by
        simp only [mem_Icc] at hx; show x ∈ Set.Ioi 0; simp only [mem_Ioi]; linarith [hx.1])
        ).intervalIntegrable_of_Icc (by rw [hm]; linarith))
      ((hfcont.mono (fun x hx => by
        simp only [mem_Icc] at hx; show x ∈ Set.Ioi 0; simp only [mem_Ioi]
        have : 0 < m := by rw [hm]; linarith
        linarith [hx.1])).intervalIntegrable_of_Icc (by rw [hm]; linarith))).symm
  rw [hpair]
  have hpoint : ∀ u ∈ Set.Icc (0:ℝ) L, 2 * f m ≤ f (m - u) + f (m + u) := by
    intro u hu
    simp only [mem_Icc] at hu
    have h1 : m - u ∈ Set.Ioi 0 := by
      simp only [mem_Ioi]
      have hu2 := hu.2
      rw [hL] at hu2
      rw [hm]
      linarith [hu2]
    have h2 : m + u ∈ Set.Ioi 0 := by
      simp only [mem_Ioi]; rw [hm] at ⊢; linarith [hu.1]
    have h := hfconv.2 h1 h2 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)
    have hmid : (1/2 : ℝ) • (m - u) + (1/2 : ℝ) • (m + u) = m := by
      simp only [smul_eq_mul]
      ring
    rw [hmid] at h
    simp only [smul_eq_mul] at h
    linarith
  have hmono : (∫ u in (0:ℝ)..L, (2 * f m))
      ≤ ∫ u in (0:ℝ)..L, (f (m - u) + f (m + u)) :=
    intervalIntegral.integral_mono_on hLpos.le
      intervalIntegrable_const
      ((hcont_sub.add hcont_add).intervalIntegrable_of_Icc hLpos.le)
      hpoint
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  have hconst : L * (2 * f m) = (b - a) * f m := by rw [hL]; ring
  linarith [hmono]

/-- Pair lemma: for convex `f` on `(0,∞)` and `m > 2`,
`f m + f (m+2) ≤ (1/3) ∫_{m-2}^{m+4} f`. -/
theorem pair_le_integral {f : ℝ → ℝ} (hfconv : ConvexOn ℝ (Set.Ioi 0) f)
    (hfcont : ContinuousOn f (Set.Ioi 0)) {m : ℝ} (hm : 2 < m) :
    f m + f (m + 2) ≤ (1/3) * ∫ x in (m - 2)..(m + 4), f x := by
  -- phi(1) ≤ phi(3/2) by slope comparison, then midpoint HH on each half
  have hpos : ∀ x : ℝ, m - 2 < x → 0 < x := fun x hx => by linarith
  have hslope1 := hfconv.slope_mono_adjacent (hpos _ (by linarith : m - 2 < m - 3/2))
    (hpos _ (by linarith : m - 2 < m + 1)) (by linarith : m - 3/2 < m) (by linarith : m < m + 1)
  have hslope2 := hfconv.slope_mono_adjacent (hpos _ (by linarith : m - 2 < m))
    (hpos _ (by linarith : m - 2 < m + 5/2)) (by linarith : m < m + 1) (by linarith : m + 1 < m + 5/2)
  -- hslope1: (f m - f (m-3/2))/(3/2) ≤ (f (m+1)-f m)/1 ; not directly phi.
  -- Use outer increments instead:
  have houter1 := hfconv.slope_mono_adjacent (hpos _ (by linarith : m - 2 < m - 1/2))
    (hpos _ (by linarith : m - 2 < m + 2)) (by linarith : m - 1/2 < m) (by linarith : m < m + 2)
  have houter2 := hfconv.slope_mono_adjacent (hpos _ (by linarith : m - 2 < m))
    (hpos _ (by linarith : m - 2 < m + 5/2)) (by linarith : m < m + 2) (by linarith : m + 2 < m + 5/2)
  -- c = m+1; phi(1)=f m+f(m+2), phi(3/2)=f(m-1/2)+f(m+5/2)
  have hphi : f m + f (m + 2) ≤ f (m - 1/2) + f (m + 5/2) := by
    have e1 : (f m - f (m - 1/2)) / (m - (m - 1/2)) ≤ (f (m + 2) - f m) / (m + 2 - m) := houter1
    have e2 : (f (m + 2) - f m) / (m + 2 - m) ≤ (f (m + 5/2) - f (m + 2)) / (m + 5/2 - (m + 2)) := houter2
    norm_num at e1 e2
    linarith
  have hleft := midpoint_le_integral hfconv hfcont (a := m - 2) (b := m + 1)
    (by linarith) (by linarith)
  have hright := midpoint_le_integral hfconv hfcont (a := m + 1) (b := m + 4)
    (by linarith) (by linarith)
  have hsplit : (∫ x in (m - 2)..(m + 4), f x)
      = (∫ x in (m - 2)..(m + 1), f x) + ∫ x in (m + 1)..(m + 4), f x := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hfcont.mono (fun x hx => by
        simp only [mem_Icc] at hx; show 0 < x; linarith [hx.1])).intervalIntegrable_of_Icc (by linarith))
      ((hfcont.mono (fun x hx => by
        simp only [mem_Icc] at hx; show 0 < x; linarith [hx.1])).intervalIntegrable_of_Icc (by linarith))).symm
  rw [hsplit]
  norm_num at hleft hright
  have e1 : ((m - 2 + (m + 1)) / 2 : ℝ) = m - 1/2 := by ring
  have e2 : ((m + 1 + (m + 4)) / 2 : ℝ) = m + 5/2 := by ring
  rw [e1] at hleft
  rw [e2] at hright
  linarith

/-- Finite tiling paired-sum bound for the exponential weight. -/
theorem paired_sum_le_integral {o : ℕ} (ho : 2 ≤ o) {m0 : ℝ} (hm0 : 2 < m0) (K : ℕ) :
    ∑ k ∈ Finset.range K, (weightNat o (m0 + 6 * k) + weightNat o (m0 + 6 * k + 2))
      ≤ (1/3) * ∫ x in (m0 - 2)..(m0 + 6 * K - 2), weightNat o x := by
  have hfconv := convexOn_weightNat ho
  have hfcont : ContinuousOn (weightNat o) (Set.Ioi 0) := by
    intro x hx
    exact ((hasDerivAt_weightNat (ne_of_gt hx)).continuousAt).continuousWithinAt
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hpair := pair_le_integral hfconv hfcont (m := m0 + 6 * K) (by
      have : (0:ℝ) ≤ 6 * K := by positivity
      linarith)
    have hsplit : (∫ x in (m0 - 2)..(m0 + 6 * ((K + 1 : ℕ) : ℝ) - 2), weightNat o x)
        = (∫ x in (m0 - 2)..(m0 + 6 * K - 2), weightNat o x)
          + ∫ x in (m0 + 6 * K - 2)..(m0 + 6 * ((K + 1 : ℕ) : ℝ) - 2), weightNat o x := by
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((hfcont.mono (fun x hx => by
          simp only [mem_Icc] at hx
          have hK : (0:ℝ) ≤ 6 * K := by positivity
          show 0 < x; linarith [hx.1])).intervalIntegrable_of_Icc (by
            have hK : (0:ℝ) ≤ 6 * K := by positivity
            push_cast
            linarith))
        ((hfcont.mono (fun x hx => by
          simp only [mem_Icc] at hx
          have hK : (0:ℝ) ≤ 6 * K := by positivity
          show 0 < x; linarith [hx.1])).intervalIntegrable_of_Icc (by
            have hK : (0:ℝ) ≤ 6 * K := by positivity
            push_cast
            linarith))).symm
    have e1 : m0 + 6 * (K : ℝ) - 2 = (m0 + 6 * K) - 2 := by ring
    have e2 : m0 + 6 * ((K + 1 : ℕ) : ℝ) - 2 = (m0 + 6 * K) + 4 := by push_cast; ring
    rw [hsplit, e1, e2]
    push_cast
    linarith [ih, hpair]

#print axioms convexOn_weightNat
#print axioms pair_le_integral
#print axioms paired_sum_le_integral

end CollatzConjecture.ConvexExpWeightPairedSum
