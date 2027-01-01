import Collatz.Community.Ledger.IntegerEntryTrace

/-
Prepared for the Principia Collatz project (@DreamingOfClouds, lean-23).
SPDX-License-Identifier: Apache-2.0

Uses the trace calculus of IntegerTritTrace and IntegerEntryTrace
(fabianfranz). No assertion of either open Collatz step.
-/

/-!
# Trace identities around a hypothetical shortcut cycle

Fix a start `x₀` with `T^[L] x₀ = x₀` (a hypothetical cycle, given as its
orbit `i ↦ T^[i] x₀`, `i < L`, counted with multiplicity if `L` is not the
minimal period). Let `K` be the number of odd points among them.

* `cycle_factor_prod` (C1): `∏_{i<L} factor (T^[i] x₀) = 3^K / 2^L` when `0 < x₀`.
* `cycle_balance` / `cycle_balance_pow` (C2): from `root_harmonic`,
  `rootValue x₀ * (1 - 3^K/2^L) = ∑_{i<L} (∏_{i<j<L} factor xⱼ) * σᵢ₊₁`,
  where `σᵢ₊₁ = sideInflow xᵢ xᵢ₊₁ ≥ 0` is the root inflow into `xᵢ₊₁`
  from its parents other than the cycle parent `xᵢ`.
* `lap_cost` (C3): `∑_{i<L} traceCost xᵢ = ∑_{i<L} σᵢ₊₁`.
* `periodic_arrival_trace` (C4): for a periodic point `y` whose basin
  `Arrive y` has a density `d`, `∑' x, flag (Arrive y x) * traceCost x = scale*d`.
  This is `finite_visit_trace` with a fully `T`-invariant label, so `edgeToll = 0`;
  it is the periodic twin of `arrival_trace`.

All four hold at the trivial cycle `{1,2}`; they are identities, not obstructions.
-/

namespace CollatzConjecture.Ceiling.CycleTraceBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace
  IntegerEntryTrace
open scoped Classical

/-- Number of odd points among the first `L` points of the orbit of `x₀`. -/
noncomputable def oddCount (L x₀ : ℕ) : ℕ :=
  ((range L).filter (fun i => Odd (T^[i] x₀))).card

/-- Root inflow into `y` from its `T`-parents other than `p`. -/
noncomputable def sideInflow (p y : ℕ) : ℝ :=
  ∑ x ∈ (range (2*y+1)).erase p, pieceTo T factor rootValue y x

lemma parent_lt {p y : ℕ} (h : T p = y) : p < 2*y+1 := by
  unfold T at h
  split_ifs at h with e
  · obtain ⟨k, rfl⟩ := e
    omega
  · omega

lemma side_nonneg (p y : ℕ) : 0 ≤ sideInflow p y := by
  refine sum_nonneg fun x _ => ?_
  unfold pieceTo
  split
  · exact mul_nonneg (factor_pos _).le (root_nonneg _)
  · exact le_rfl

/-- `root_harmonic`, split at one parent `p` of `y`. -/
lemma harmonic_split {p y : ℕ} (h : T p = y) :
    rootValue y = factor p * rootValue p + sideInflow p y := by
  have r := root_harmonic (y:=y) (N:=2*y+1) (by omega)
  rw [pushAt, ← add_sum_erase _ _ (mem_range.mpr (parent_lt h))] at r
  rw [← r, sideInflow, pieceTo, ite_eq_left h]

lemma shift_sum {g : ℕ → ℝ} {L : ℕ} (c : g L = g 0) :
    ∑ i ∈ range L, g (i+1) = ∑ i ∈ range L, g i := by
  have a := sum_range_succ' g L
  have b := sum_range_succ g L
  linarith

lemma pos_step {x : ℕ} (h : 0 < x) : 0 < T x := by
  unfold T
  split_ifs with e
  · obtain ⟨k, rfl⟩ := e
    omega
  · omega

lemma pos_iter {x : ℕ} (h : 0 < x) (i : ℕ) : 0 < T^[i] x := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact pos_step ih

/-- `factor x * T x = (3/2 or 1/2) * x`. -/
lemma factor_mul_T {x : ℕ} (h : 0 < x) :
    factor x * (T x : ℝ) = ((if Odd x then 3 else 1) / 2) * x := by
  rw [factor]
  split_ifs with o
  · have q : (2:ℝ) * T x = 3*x+1 := by exact_mod_cast T_odd o
    have : (3:ℝ)*x+1 ≠ 0 := by positivity
    field_simp
    linarith
  · obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp o
    rw [show k + k = 2*k by ring, T_even]
    push_cast
    ring

/-- (C1) The product of `factor` around a cycle is exactly `3^K / 2^L`. -/
theorem cycle_factor_prod {x₀ L : ℕ} (c : T^[L] x₀ = x₀) (h : 0 < x₀) :
    ∏ i ∈ range L, factor (T^[i] x₀) = 3^(oddCount L x₀) / 2^L := by
  set p : ℕ → ℝ := fun i => (T^[i] x₀ : ℝ) with hp
  have pne : ∀ i, p i ≠ 0 := fun i => by simp only [hp]; exact_mod_cast (pos_iter h i).ne'
  have shift : ∏ i ∈ range L, p (i+1) = ∏ i ∈ range L, p i := by
    have a := prod_range_succ' p L
    have b := prod_range_succ p L
    have e : p L = p 0 := by simp only [hp, c, Function.iterate_zero, id]
    rw [e] at b
    exact mul_right_cancel₀ (pne 0) (a.symm.trans b)
  have step : ∀ i, factor (T^[i] x₀) * p (i+1) =
      ((if Odd (T^[i] x₀) then 3 else 1) / 2) * p i := fun i => by
    simp only [hp, Function.iterate_succ_apply']
    exact factor_mul_T (pos_iter h i)
  have m : (∏ i ∈ range L, factor (T^[i] x₀)) * ∏ i ∈ range L, p i =
      (∏ i ∈ range L, ((if Odd (T^[i] x₀) then (3:ℝ) else 1) / 2)) * ∏ i ∈ range L, p i := by
    conv_lhs => rw [← shift]
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => step i
  have z : ∏ i ∈ range L, p i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pne i
  rw [mul_right_cancel₀ z m, prod_div_distrib, prod_ite, prod_const, prod_const, one_pow,
    mul_one, prod_const, card_range, oddCount]

/-- Unrolling `a (i+1) = b i * a i + s i`. -/
lemma unroll (a b s : ℕ → ℝ) (h : ∀ i, a (i+1) = b i * a i + s i) (n : ℕ) :
    a n = (∏ j ∈ range n, b j) * a 0 + ∑ i ∈ range n, (∏ j ∈ Ico (i+1) n, b j) * s i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih, prod_range_succ, sum_range_succ, Ico_self, prod_empty, one_mul, mul_add,
      mul_sum]
    have e : ∑ i ∈ range n, (∏ j ∈ Ico (i+1) (n+1), b j) * s i =
        ∑ i ∈ range n, b n * ((∏ j ∈ Ico (i+1) n, b j) * s i) :=
      sum_congr rfl fun i m => by
        rw [prod_Ico_succ_top (by have := mem_range.mp m; omega)]
        ring
    rw [e]
    ring

/-- (C2) Cycle balance, from `root_harmonic`. -/
theorem cycle_balance {x₀ L : ℕ} (c : T^[L] x₀ = x₀) :
    rootValue x₀ * (1 - ∏ i ∈ range L, factor (T^[i] x₀)) =
      ∑ i ∈ range L, (∏ j ∈ Ico (i+1) L, factor (T^[j] x₀)) *
        sideInflow (T^[i] x₀) (T^[i+1] x₀) := by
  have u := unroll (fun i => rootValue (T^[i] x₀)) (fun i => factor (T^[i] x₀))
    (fun i => sideInflow (T^[i] x₀) (T^[i+1] x₀))
    (fun i => harmonic_split (Function.iterate_succ_apply' T i x₀).symm) L
  simp only [c, Function.iterate_zero, id] at u
  linarith

/-- (C2) with (C1): `ρ(x₀)(1 - 3^K/2^L) = weighted side inflow`. -/
theorem cycle_balance_pow {x₀ L : ℕ} (c : T^[L] x₀ = x₀) (h : 0 < x₀) :
    rootValue x₀ * (1 - 3^(oddCount L x₀) / 2^L) =
      ∑ i ∈ range L, (∏ j ∈ Ico (i+1) L, factor (T^[j] x₀)) *
        sideInflow (T^[i] x₀) (T^[i+1] x₀) := by
  rw [← cycle_factor_prod c h]
  exact cycle_balance c

/-- The weighted side inflow is nonnegative, so `ρ(x₀)(1 - 3^K/2^L) ≥ 0`. -/
theorem cycle_balance_nonneg {x₀ L : ℕ} (c : T^[L] x₀ = x₀) (h : 0 < x₀) :
    0 ≤ rootValue x₀ * (1 - 3^(oddCount L x₀) / 2^L) := by
  rw [cycle_balance_pow c h]
  exact sum_nonneg fun i _ => mul_nonneg
    (prod_nonneg fun j _ => (factor_pos _).le) (side_nonneg _ _)

/-- (C3) Lap cost equals side inflow. -/
theorem lap_cost {x₀ L : ℕ} (c : T^[L] x₀ = x₀) :
    ∑ i ∈ range L, traceCost (T^[i] x₀) =
      ∑ i ∈ range L, sideInflow (T^[i] x₀) (T^[i+1] x₀) := by
  have e : ∀ i, sideInflow (T^[i] x₀) (T^[i+1] x₀) =
      rootValue (T^[i+1] x₀) - factor (T^[i] x₀) * rootValue (T^[i] x₀) := fun i => by
    rw [harmonic_split (Function.iterate_succ_apply' T i x₀).symm]
    ring
  have s := shift_sum (g := fun i => rootValue (T^[i] x₀)) (L := L)
    (by simp only [c, Function.iterate_zero, id])
  simp only [e, sum_sub_distrib, s, cost_eq, paid, sub_mul, one_mul]

/-- For a periodic point `y`, the basin label `Arrive y` is fully `T`-invariant. -/
lemma arrive_invariant {y L : ℕ} (c : T^[L] y = y) (l : 0 < L) (x : ℕ) :
    Arrive y (T x) ↔ Arrive y x := by
  refine ⟨arrive_pre, ?_⟩
  rintro ⟨_ | i, r⟩
  · refine ⟨L - 1, ?_⟩
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel l]
    simp only [Function.iterate_zero, id] at r
    rw [r, c]
  · exact ⟨i, by rwa [Function.iterate_succ_apply] at r⟩

/-- A fully invariant label pays no edge toll. -/
lemma toll_zero {P : ℕ → Prop} (g : ∀ x, P (T x) ↔ P x) (R : ℕ) (f : ℕ → ℝ) :
    edgeToll R P f = 0 := by
  rw [edgeToll]
  exact sum_eq_zero fun x _ => by rw [(propext (g x) : P (T x) = P x), sub_self, zero_mul]

/-- The trace law for any fully `T`-invariant label that needs a finite visit. -/
theorem invariant_trace {P : ℕ → Prop} {K : ℕ} {d : ℝ} (q : NeedsVisit K P)
    (g : ∀ x, P (T x) ↔ P x)
    (u : Tendsto (positiveStartsFraction P) atTop (𝓝 d)) :
    portion P traceCost = scale*d := by
  have h := finite_visit_trace (R := 0) q (fun x _ => g x) u
  rw [toll_zero g, sub_zero] at h
  rwa [show (fun x => P (T x)) = P from funext fun x => propext (g x)] at h

/-- (C4) Periodic arrival law: for a periodic point `y` whose basin has
density `d`, the total trace cost on the basin is `scale * d`. -/
theorem periodic_arrival_trace {y L : ℕ} {d : ℝ} (c : T^[L] y = y) (l : 0 < L)
    (p : Tendsto (positiveStartsFraction (Arrive y)) atTop (𝓝 d)) :
    ∑' x, flag (Arrive y x) * traceCost x = scale*d :=
  invariant_trace (needs_anchor y) (arrive_invariant c l) p

end CollatzConjecture.Ceiling.CycleTraceBalance
