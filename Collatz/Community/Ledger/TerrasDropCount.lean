import Mathlib
import Collatz.Community.Ledger.AffineOddCount

/-!
# Quantitative Terras drop: binomial count of non-dropping starts in every window

`T = shortcutStep`, `J = oddCount ℓ z` (odd inputs among the first `ℓ` steps).

* `excess`: `2^ℓ T^ℓ z + 2^ℓ ≤ 3^J z + 3^ℓ` for every `z`, `ℓ`.
* `drop`: if `3^ℓ < z` and `3^J < 2^ℓ` then `T^ℓ z < z`.
* `nondrop_card`: in every window `u ≤ t < u + 2^ℓ`, the starts `t > 3^ℓ` with `T^ℓ t ≥ t`
  number at most `∑_{a ≤ ℓ, 2^ℓ ≤ 3^a} C(ℓ,a)`, the binomial tail above `ℓ log_3 2 ≈ 0.631 ℓ`.

This is the elementary density step of the restart argument (page 3 of the 64-step sketch,
n-a9bd8a5d1a §2: "parity bijection on each dyadic interval, a binomial tail"), with explicit
constants and no probabilistic language.
-/

namespace CollatzConjecture.TerrasDropCount


open Finset CollatzConjecture.SignedPrefixGate

theorem excess : ∀ ℓ z : ℕ,
    2 ^ ℓ * shortcutStep^[ℓ] z + 2 ^ ℓ ≤ 3 ^ oddCount ℓ z * z + 3 ^ ℓ
  | 0, z => by simp [oddCount]
  | ℓ + 1, z => by
    have ih := excess ℓ (shortcutStep z)
    have hJ : 3 ^ oddCount ℓ (shortcutStep z) ≤ 3 ^ ℓ :=
      Nat.pow_le_pow_right (by norm_num) (oddCount_le ℓ _)
    rw [Function.iterate_succ_apply, oddCount, pow_succ 2 ℓ, pow_succ 3 ℓ]
    generalize hA : shortcutStep^[ℓ] (shortcutStep z) = A at ih
    generalize hP : 3 ^ oddCount ℓ (shortcutStep z) = P at ih hJ
    generalize hB : 2 ^ ℓ = B at ih
    generalize hQ : 3 ^ ℓ = Q at ih hJ
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · have he : Even z := Nat.even_iff.mpr hz
      rw [if_pos he, zero_add, hP]
      have hs : 2 * shortcutStep z = z := by
        rw [TenHalvingMerger.step_of_even hz]; omega
      generalize shortcutStep z = z' at ih hs
      subst hs
      nlinarith
    · have he : ¬ Even z := by rw [Nat.even_iff]; omega
      rw [if_neg he, add_comm 1, pow_succ, hP]
      have hs : 2 * shortcutStep z = 3 * z + 1 := by
        rw [TenHalvingMerger.step_of_odd hz]; omega
      generalize shortcutStep z = z' at ih hs
      nlinarith

theorem drop {ℓ z : ℕ} (hz : 3 ^ ℓ < z) (hJ : 3 ^ oddCount ℓ z < 2 ^ ℓ) :
    shortcutStep^[ℓ] z < z := by
  have h := excess ℓ z
  generalize shortcutStep^[ℓ] z = A at h ⊢
  generalize 3 ^ oddCount ℓ z = P at h hJ
  generalize 2 ^ ℓ = B at h hJ
  generalize 3 ^ ℓ = Q at h hz
  by_contra hc
  push_neg at hc
  nlinarith

/-- The binomial tail `∑_{a ≤ ℓ, 2^ℓ ≤ 3^a} C(ℓ,a)`. -/
def tail (ℓ : ℕ) : ℕ := ∑ a ∈ (range (ℓ + 1)).filter (fun a => 2 ^ ℓ ≤ 3 ^ a), ℓ.choose a

theorem heavy_card (ℓ u : ℕ) :
    ((Ico u (u + 2 ^ ℓ)).filter (fun t => 2 ^ ℓ ≤ 3 ^ oddCount ℓ t)).card = tail ℓ := by
  rw [card_eq_sum_card_fiberwise (f := fun t => oddCount ℓ t)
    (t := (range (ℓ + 1)).filter (fun a => 2 ^ ℓ ≤ 3 ^ a))]
  · unfold tail
    refine sum_congr rfl fun a ha => ?_
    rw [mem_filter] at ha
    rw [filter_filter]
    have := AffineOddCount.exact_count_window ℓ 0 1 u a (by norm_num)
    simp only [zero_add, one_mul] at this
    rw [← this]
    congr 1
    refine filter_congr fun t _ => ?_
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨h ▸ ha.2, h⟩
  · intro t ht
    simp only [Finset.mem_coe, mem_filter] at ht ⊢
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le (oddCount_le ℓ t)), ht.2⟩

/-- **Window count.** Among `2^ℓ` consecutive starts, those above `3^ℓ` that have not dropped
after `ℓ` steps number at most the binomial tail. -/
theorem nondrop_card (ℓ u : ℕ) :
    ((Ico u (u + 2 ^ ℓ)).filter (fun t => 3 ^ ℓ < t ∧ t ≤ shortcutStep^[ℓ] t)).card ≤ tail ℓ := by
  rw [← heavy_card ℓ u]
  apply card_le_card
  intro t ht
  rw [mem_filter] at ht ⊢
  refine ⟨ht.1, ?_⟩
  by_contra h
  push_neg at h
  exact absurd (drop ht.2.1 h) (not_lt.mpr ht.2.2)

end CollatzConjecture.TerrasDropCount
