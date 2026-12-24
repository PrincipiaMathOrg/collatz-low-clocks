import Mathlib

/- Sharp exponent -2 measures, staged abstract core
(part lean-f80aa8d3b880).

Abstract forms of the steps named in the part, with the physical
inputs as explicit hypotheses:

* integer-seed budget sum: `2 * sum_{i<n} i = n (n-1)`, and a
  per-seed budget bound sums over a finset;
* first crossing: a decidable predicate that holds somewhere has a
  least crossing index, with failure at every earlier index;
* ternary-cylinder nesting: nested intervals have no larger length,
  and ternary cylinder lengths `(1/3)^k` decrease in `k`;
* length/offset collision bound: an injective labelling by
  `(length, offset)` pairs with `length <= L`, `offset <= O` bounds
  the population by `(L+1)(O+1)`;
* finite binomial Chebyshev: the count of points at distance at
  least `t` from the centre, times `t^2`, is at most the total
  squared deviation;
* exponent -2 envelope: upper `C / G^2` and lower
  `c / (G^2 (1+log G)^2)` bounds package together, and `C / G^2`
  decreases as `G` grows (for `C >= 0`, `G >= 1`).

NOT established here: WalletPoleGainTree.quadratic, WalletGlobal1792,
the actual one-arm old-purchase identification, the integer-seed
budget of the physical tree, and any transfer to noDivergentOrbit or
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.SharpExponentCore

/-- Integer-seed budget sum, doubled form. -/
theorem seed_budget_sum (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, i) = n * (n - 1) := by
  have h := Finset.sum_range_id_mul_two n
  omega

/-- A per-seed budget bound sums over a finset of seeds. -/
theorem seed_budget_bound {ι : Type*} (s : Finset ι) (seed budget : ι → ℝ)
    (h : ∀ i ∈ s, seed i ≤ budget i) :
    ∑ i ∈ s, seed i ≤ ∑ i ∈ s, budget i :=
  Finset.sum_le_sum h

/-- First crossing: a decidable predicate holding somewhere has a
least index where it holds, failing at every earlier index. -/
theorem first_crossing {P : ℕ → Prop} [DecidablePred P]
    (h : ∃ n, P n) :
    P (Nat.find h) ∧ ∀ k < Nat.find h, ¬ P k :=
  ⟨Nat.find_spec h, fun _k hk => Nat.find_min h hk⟩

/-- Nested intervals have no larger length. -/
theorem cylinder_nesting {a₁ b₁ a₂ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    b₂ - a₂ ≤ b₁ - a₁ := by linarith

/-- Ternary cylinder lengths decrease with depth. -/
theorem ternary_length_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (1 / 3 : ℝ) ^ k₂ ≤ (1 / 3 : ℝ) ^ k₁ :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- Length/offset collision bound: injective `(length, offset)`
labelling bounds the population. -/
theorem collision_bound {ι : Type*} (s : Finset ι)
    (len off : ι → ℕ) (L O : ℕ)
    (hlen : ∀ i ∈ s, len i ≤ L) (hoff : ∀ i ∈ s, off i ≤ O)
    (hinj : Set.InjOn (fun i => (len i, off i)) s) :
    s.card ≤ (L + 1) * (O + 1) := by
  have h := Finset.card_le_card_of_injOn (fun i => (len i, off i))
    (s := s) (t := Finset.range (L + 1) ×ˢ Finset.range (O + 1))
    (by
      intro i hi
      exact Finset.mk_mem_product
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen i hi)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hoff i hi))))
    hinj
  simpa using h

/-- Finite Chebyshev: points at distance at least `t` from the
centre contribute at least `t^2` each to the squared deviation. -/
theorem chebyshev_finite {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (μ t : ℝ) (ht : 0 ≤ t) :
    (s.filter (fun i => t ≤ |x i - μ|)).card * t ^ 2
      ≤ ∑ i ∈ s, (x i - μ) ^ 2 := by
  classical
  calc (s.filter (fun i => t ≤ |x i - μ|)).card * t ^ 2
      = ∑ _i ∈ s.filter (fun i => t ≤ |x i - μ|), t ^ 2 := by
        simp
    _ ≤ ∑ i ∈ s.filter (fun i => t ≤ |x i - μ|), (x i - μ) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [Finset.mem_filter] at hi
        have h := sq_le_sq' (a := t) (b := |x i - μ|) (by
          have : 0 ≤ |x i - μ| := abs_nonneg _
          linarith [hi.2]) hi.2
        rwa [sq_abs] at h
    _ ≤ ∑ i ∈ s, (x i - μ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => sq_nonneg _)

/-- Exponent -2 envelope packaging: the stated upper and lower
measure bounds together. -/
theorem exponent_envelope {measure c C G : ℝ}
    (hupper : measure ≤ C / G ^ 2)
    (hlower : c / (G ^ 2 * (1 + Real.log G) ^ 2) ≤ measure) :
    c / (G ^ 2 * (1 + Real.log G) ^ 2) ≤ measure
      ∧ measure ≤ C / G ^ 2 :=
  ⟨hlower, hupper⟩

/-- The upper envelope `C / G^2` decreases as `G` grows. -/
theorem upper_envelope_mono {C G₁ G₂ : ℝ}
    (hC : 0 ≤ C) (h1 : 1 ≤ G₁) (h : G₁ ≤ G₂) :
    C / G₂ ^ 2 ≤ C / G₁ ^ 2 := by
  apply div_le_div_of_nonneg_left hC (by positivity)
  apply sq_le_sq' _ h
  linarith

/-- Sanity check: seed budget at `n = 5`. -/
theorem example_seed_budget :
    2 * (∑ i ∈ Finset.range 5, i) = 5 * (5 - 1) :=
  seed_budget_sum 5

end CollatzConjecture.SharpExponentCore
