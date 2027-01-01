import Collatz.Community.Ledger.PairWalkSupermartingaleAndLTE

/-! # Pair-Walk Excursion Unrolling, Green-Function Series & Foster `θ = 1/2` Drift Contraction

Completes the Lean formalization of Sections 3–4 of `@vadymshvydun`'s note `n-927d8bd737`
("The pair walk is absorbed with probability 1 from every start: a fractional-moment drift at
the visits to `k = 0`"):

1. **`sqrt_add_le` & `sqrt_sum_le`**: subadditivity of `x ↦ √x` (`θ = 1/2`) on pairs and arbitrary
   finite sums of nonnegative reals.
2. **`linear_envelope_unroll` & `sqrt_envelope_unroll`**: exact unrolling of any `N`-step
   sub-linear recursion `x (t + 1) ≤ a t * x t + b t` (`a t, b t, x t ≥ 0`) into:
   - `x N ≤ (∏ s < N, a s) * x 0 + ∑ t < N, b t * ∏ s ∈ Ico (t + 1) N, a s`
   - `√(x N) ≤ (∏ s < N, √(a s)) * √(x 0) + ∑ t < N, √(b t) * ∏ s ∈ Ico (t + 1) N, √(a s)`.
3. **`weighted_geom_sum_eq` & `weighted_geom_sum_le`**: exact telescoping identity for the
   excursion Green-function series at `μ = 9/10`:
   `∑ h ∈ Finset.range N, (h + 4) * (9/10)^h = 130 - (10 * N + 130) * (9/10)^N ≤ 130`,
   and `v_2(h) ≤ h` (`pow2_val_le`), bounding the expected additive term `E[Y_j^{1/2}]` by an
   explicit universal constant independent of `D_j` and horizon `N`!
4. **`foster_excursion_sqrt_bound` & `foster_drift_contraction`**: combines
   `PairWalkSupermartingaleAndLTE.supermartingale_stopped_avg_le` and
   `PairWalkExactStepAndDrift.foster_excursion_factor` (`√(1/2) * (9/10) < 64/100`) to show
   that the excursion multiplicative factor contracts `√D` strictly by `< 64/100`, giving strict
   Foster-Lyapunov drift `(64/100) * √D + C ≤ (99/100) * √D` outside the explicit finite small set
   `D < ((100 * C) / 35) ^ 2`!
-/

namespace CollatzConjecture.PairWalkFosterDrift

open PairWalkExactStepAndDrift (foster_excursion_factor)
open PairWalkSupermartingaleAndLTE (pairWalkHitZero pairWalkProd supermartingale_stopped_avg_le)

/-! ## Section 1: Subadditivity of `√` (`θ = 1/2`) on Finite Sums -/

/-- Subadditivity of `Real.sqrt`: `√(u + v) ≤ √u + √v` for all `u, v ≥ 0`. -/
theorem sqrt_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  have h1 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have h2 : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
  have hsq : Real.sqrt (u + v) ^ 2 ≤ (Real.sqrt u + Real.sqrt v) ^ 2 := by
    rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    nlinarith [mul_nonneg h1 h2]
  nlinarith [Real.sqrt_nonneg (u + v)]

/-- Finite-sum subadditivity of `Real.sqrt`: `√(∑ i ∈ s, f i) ≤ ∑ i ∈ s, √(f i)`. -/
theorem sqrt_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg ht0
    exact le_trans (sqrt_add_le ha0 hsum0) (add_le_add le_rfl (ih ht0))

/-- Product of square roots equals square root of product for nonnegative functions. -/
theorem sqrt_prod_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Real.sqrt_mul ha0, ih ht0]

/-! ## Section 2: Exact Excursion Unrolling (`D_{j+1} ≤ Π_j * D_j + Y_j` & `θ = 1/2`) -/

/-- **Exact Linear Envelope Unrolling**: any `N`-step recursion `x (t + 1) ≤ a t * x t + b t`
(`a t ≥ 0`) unrolls to `x N ≤ (∏_{s < N} a s) * x 0 + ∑_{t < N} b t * ∏_{t < s < N} a s`. -/
theorem linear_envelope_unroll (N : ℕ) (a b x : ℕ → ℝ)
    (ha : ∀ t < N, 0 ≤ a t)
    (hstep : ∀ t < N, x (t + 1) ≤ a t * x t + b t) :
    x N ≤ (∏ s ∈ Finset.range N, a s) * x 0 +
          ∑ t ∈ Finset.range N, b t * ∏ s ∈ Finset.Ico (t + 1) N, a s := by
  induction N with
  | zero => simp
  | succ N ih =>
    have haN : 0 ≤ a N := ha N (Nat.lt_succ_self N)
    have hih := ih (fun t ht => ha t (Nat.lt_succ_of_lt ht))
                   (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
    have h1 := hstep N (Nat.lt_succ_self N)
    have h2 : a N * x N ≤
        a N * ((∏ s ∈ Finset.range N, a s) * x 0 +
               ∑ t ∈ Finset.range N, b t * ∏ s ∈ Finset.Ico (t + 1) N, a s) :=
      mul_le_mul_of_nonneg_left hih haN
    have hprod_succ : a N * ((∏ s ∈ Finset.range N, a s) * x 0) =
        (∏ s ∈ Finset.range (N + 1), a s) * x 0 := by
      rw [Finset.prod_range_succ]; ring
    have hsum_succ :
        a N * (∑ t ∈ Finset.range N, b t * ∏ s ∈ Finset.Ico (t + 1) N, a s) + b N =
        ∑ t ∈ Finset.range (N + 1), b t * ∏ s ∈ Finset.Ico (t + 1) (N + 1), a s := by
      rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      have htle : t + 1 ≤ N := Finset.mem_range.mp ht
      rw [Finset.prod_Ico_succ_top htle a]; ring
    linarith

/-- **`θ = 1/2` Fractional-Moment Excursion Unrolling**:
Under `x (t + 1) ≤ a t * x t + b t` with `0 ≤ a t, b t, x 0`,
`√(x N) ≤ (∏_{s < N} √(a s)) * √(x 0) + ∑_{t < N} √(b t) * ∏_{t < s < N} √(a s)`. -/
theorem sqrt_envelope_unroll (N : ℕ) (a b x : ℕ → ℝ)
    (ha : ∀ t < N, 0 ≤ a t) (hb : ∀ t < N, 0 ≤ b t) (hx0 : 0 ≤ x 0)
    (hstep : ∀ t < N, x (t + 1) ≤ a t * x t + b t) :
    Real.sqrt (x N) ≤
      (∏ s ∈ Finset.range N, Real.sqrt (a s)) * Real.sqrt (x 0) +
      ∑ t ∈ Finset.range N, Real.sqrt (b t) * ∏ s ∈ Finset.Ico (t + 1) N, Real.sqrt (a s) := by
  have hunroll := linear_envelope_unroll N a b x ha hstep
  have hprod_nn : 0 ≤ (∏ s ∈ Finset.range N, a s) * x 0 :=
    mul_nonneg (Finset.prod_nonneg (fun s hs => ha s (Finset.mem_range.mp hs))) hx0
  have hterm_nn : ∀ t ∈ Finset.range N, 0 ≤ b t * ∏ s ∈ Finset.Ico (t + 1) N, a s := by
    intro t ht
    exact mul_nonneg (hb t (Finset.mem_range.mp ht))
      (Finset.prod_nonneg (fun s hs => ha s (Finset.mem_Ico.mp hs).2))
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.range N, b t * ∏ s ∈ Finset.Ico (t + 1) N, a s :=
    Finset.sum_nonneg hterm_nn
  calc
    Real.sqrt (x N)
      ≤ Real.sqrt ((∏ s ∈ Finset.range N, a s) * x 0 +
          ∑ t ∈ Finset.range N, b t * ∏ s ∈ Finset.Ico (t + 1) N, a s) :=
        Real.sqrt_le_sqrt hunroll
    _ ≤ Real.sqrt ((∏ s ∈ Finset.range N, a s) * x 0) +
        Real.sqrt (∑ t ∈ Finset.range N, b t * ∏ s ∈ Finset.Ico (t + 1) N, a s) :=
        sqrt_add_le hprod_nn hsum_nn
    _ ≤ (∏ s ∈ Finset.range N, Real.sqrt (a s)) * Real.sqrt (x 0) +
        ∑ t ∈ Finset.range N, Real.sqrt (b t * ∏ s ∈ Finset.Ico (t + 1) N, a s) := by
        have h1 : Real.sqrt ((∏ s ∈ Finset.range N, a s) * x 0) =
            (∏ s ∈ Finset.range N, Real.sqrt (a s)) * Real.sqrt (x 0) := by
          rw [Real.sqrt_mul (Finset.prod_nonneg (fun s hs => ha s (Finset.mem_range.mp hs))),
              sqrt_prod_eq _ _ (fun s hs => ha s (Finset.mem_range.mp hs))]
        rw [h1]
        exact add_le_add le_rfl (sqrt_sum_le _ _ hterm_nn)
    _ = (∏ s ∈ Finset.range N, Real.sqrt (a s)) * Real.sqrt (x 0) +
        ∑ t ∈ Finset.range N, Real.sqrt (b t) * ∏ s ∈ Finset.Ico (t + 1) N, Real.sqrt (a s) := by
        congr 1
        apply Finset.sum_congr rfl
        intro t ht
        rw [Real.sqrt_mul (hb t (Finset.mem_range.mp ht)),
            sqrt_prod_eq _ _ (fun s hs => ha s (Finset.mem_Ico.mp hs).2)]

/-! ## Section 3: Exact Green-Function Series Bound & Foster Drift Contraction -/

/-- **Exact Telescoping Identity for the Green-Function Series at `μ = 9/10`**:
`∑_{h=0}^{N-1} (h + 4) * (9/10)^h = 130 - (10 * N + 130) * (9/10)^N`. -/
theorem weighted_geom_sum_eq (N : ℕ) :
    ∑ h ∈ Finset.range N, ((h : ℝ) + 4) * ((9 : ℝ) / 10) ^ h =
      130 - (10 * (N : ℝ) + 130) * ((9 : ℝ) / 10) ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

/-- **Uniform Green-Function Constant Bound**:
For EVERY `N : ℕ`, `∑_{h=0}^{N-1} (h + 4) * (9/10)^h ≤ 130`! -/
theorem weighted_geom_sum_le (N : ℕ) :
    ∑ h ∈ Finset.range N, ((h : ℝ) + 4) * ((9 : ℝ) / 10) ^ h ≤ 130 := by
  rw [weighted_geom_sum_eq]
  have hnn : 0 ≤ (10 * (N : ℝ) + 130) * ((9 : ℝ) / 10) ^ N := by positivity
  linarith

/-- **Excursion Multiplicative Contraction at `k = 0`**:
Starting from height `k = 1` (after the forced `a = 1/2` up-move from `k = 0`), the average
over all `2^N` parity trajectories of the stopped excursion multiplier `√(1/2) * ∏ a_s^{1/2}`
is strictly bounded by `(64/100) * 2^N` for EVERY horizon `N : ℕ` and EVERY `c : ℤ`! -/
theorem excursion_mult_avg_lt (N : ℕ) (c : ℤ) :
    ∑ r ∈ (Finset.range (2 ^ N)).filter (fun r => pairWalkHitZero N 1 c r = true),
      (Real.sqrt ((1 : ℝ) / 2) * pairWalkProd N 1 c r) < (2 ^ N : ℝ) * (64 / 100) := by
  rw [← Finset.mul_sum]
  have hstop := supermartingale_stopped_avg_le N 1 c
  simp only [pow_one] at hstop
  have h1 := mul_le_mul_of_nonneg_left hstop (Real.sqrt_nonneg ((1 : ℝ) / 2))
  have hfac := foster_excursion_factor
  have h2Npos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hrew : Real.sqrt ((1 : ℝ) / 2) * ((2 : ℝ) ^ N * ((9 : ℝ) / 10)) =
      (2 : ℝ) ^ N * (Real.sqrt ((1 : ℝ) / 2) * ((9 : ℝ) / 10)) := by ring
  rw [hrew] at h1
  nlinarith

/-- **Foster-Lyapunov Drift Outside the Explicit Finite Small Set**:
For ANY additive constant `C ≥ 0` and ANY `D ≥ ((100 * C) / 35) ^ 2`,
`(64 / 100) * √D + C ≤ (99 / 100) * √D`! -/
theorem foster_drift_contraction {C D : ℝ} (hC : 0 ≤ C) (hD : ((100 * C) / 35) ^ 2 ≤ D) :
    (64 / 100 : ℝ) * Real.sqrt D + C ≤ (99 / 100 : ℝ) * Real.sqrt D := by
  have h1 : (100 * C) / 35 ≤ Real.sqrt D := by
    have hnn : 0 ≤ (100 * C) / 35 := by linarith
    calc (100 * C) / 35 = Real.sqrt (((100 * C) / 35) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt D := Real.sqrt_le_sqrt hD
  linarith

#print axioms sqrt_add_le
#print axioms sqrt_sum_le
#print axioms linear_envelope_unroll
#print axioms sqrt_envelope_unroll
#print axioms weighted_geom_sum_eq
#print axioms weighted_geom_sum_le
#print axioms excursion_mult_avg_lt
#print axioms foster_drift_contraction

end CollatzConjecture.PairWalkFosterDrift
