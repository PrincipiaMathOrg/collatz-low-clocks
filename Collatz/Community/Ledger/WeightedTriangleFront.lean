import Mathlib

/-!
# Weighted triangle front equivalence

Abstract summability equivalence for the tradeoff-front / uniform-psi line
(source n-3af2a9273a, paper-only): for a nonnegative front sequence `c t`,
the weighted triangle `∑_{s ≤ t} c t / (t+1)^2` is summable iff the front
series `∑ c t / (t+1)` is summable, because the `t`-th triangle row has
exactly `t+1` equal terms aggregating to `c t / (t+1)`. Finite-channel
version: a finite sum of nonnegative channels is summable (after the same
`1/(t+1)` weighting) iff every channel is. No census values; the front
sequence and its nonnegativity are explicit hypotheses.
-/

namespace WeightedTriangleFront

open Finset

variable {c : ℕ → ℝ}

/-- The `t`-th triangle row: `t+1` copies of `c t / (t+1)^2`. -/
noncomputable def triangleTerm (c : ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  if p.2 ≤ p.1 then c p.1 / (p.1 + 1 : ℝ) ^ 2 else 0

/-- Row aggregation: summing the triangle row over `s ≤ t` gives `c t/(t+1)`. -/
theorem row_sum (t : ℕ) :
    ∑ s ∈ Finset.range (t + 1), triangleTerm c (t, s) = c t / (t + 1 : ℝ) := by
  have h : ∀ s ∈ Finset.range (t + 1),
      triangleTerm c (t, s) = c t / (t + 1 : ℝ) ^ 2 := by
    intro s hs
    rw [Finset.mem_range] at hs
    unfold triangleTerm
    rw [if_pos (by omega)]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have ht : (t + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

/-- Triangle terms are nonnegative when the front is. -/
theorem triangleTerm_nonneg (hc : ∀ t, 0 ≤ c t) (p : ℕ × ℕ) :
    0 ≤ triangleTerm c p := by
  unfold triangleTerm
  split_ifs
  · exact div_nonneg (hc p.1) (by positivity)
  · exact le_rfl

/-- Row tsum: summing the triangle row over all `s` gives `c t/(t+1)`. -/
theorem row_tsum (t : ℕ) :
    ∑' s, triangleTerm c (t, s) = c t / (t + 1 : ℝ) := by
  rw [tsum_eq_sum (s := Finset.range (t + 1))]
  · exact row_sum t
  · intro s hs
    rw [Finset.mem_range, not_lt] at hs
    unfold triangleTerm
    rw [if_neg (by omega)]

/-- Main equivalence: weighted triangle summable iff front `c t/(t+1)` summable. -/
theorem summable_triangle_iff (hc : ∀ t, 0 ≤ c t) :
    Summable (triangleTerm c) ↔ Summable (fun t => c t / (t + 1 : ℝ)) := by
  rw [summable_prod_of_nonneg (fun p => triangleTerm_nonneg hc p)]
  constructor
  · intro h
    have := h.2
    simp only [row_tsum] at this
    exact this
  · intro h
    refine ⟨fun t => ?_, ?_⟩
    · exact summable_of_ne_finset_zero (s := Finset.range (t + 1)) (fun s hs => by
        rw [Finset.mem_range, not_lt] at hs
        unfold triangleTerm
        rw [if_neg (by omega)])
    · simp only [row_tsum]
      exact h

/-- Finite channels: weighted sum of finitely many nonnegative channels is
summable iff every channel is. -/
theorem summable_finite_channels {K : ℕ} {d : ℕ → ℕ → ℝ}
    (hd : ∀ k t, 0 ≤ d k t) :
    Summable (fun t => (∑ k ∈ Finset.range K, d k t) / (t + 1 : ℝ)) ↔
      ∀ k ∈ Finset.range K, Summable (fun t => d k t / (t + 1 : ℝ)) := by
  constructor
  · intro h k hk
    apply Summable.of_nonneg_of_le _ _ h
    · intro t
      exact div_nonneg (hd k t) (by positivity)
    · intro t
      apply div_le_div_of_nonneg_right _ (by positivity : (0:ℝ) ≤ t + 1)
      exact Finset.single_le_sum (fun i _ => hd i t) hk
  · intro h
    have aux : ∀ s : Finset ℕ, (∀ k ∈ s, Summable (fun t => d k t / (t + 1 : ℝ))) →
        Summable (fun t => ∑ k ∈ s, d k t / (t + 1 : ℝ)) := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simpa using summable_zero
      | insert a s has ih =>
        intro hs
        have ha := hs a (Finset.mem_insert_self a s)
        have hs' := ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))
        simpa [Finset.sum_insert has] using ha.add hs'
    have hsum : Summable (fun t => ∑ k ∈ Finset.range K, d k t / (t + 1 : ℝ)) :=
      aux (Finset.range K) h
    convert hsum using 1
    ext t
    rw [Finset.sum_div]

end WeightedTriangleFront
