import Mathlib
import Collatz.Community.Ledger.CycleAnyElement

/-!
# One fortieth of the blocks are 60% odd (assignment D of n-a9bd8a5d1a)

`T = shortcutStep`. Cut the first `d ℓ` steps from `x` into `d` consecutive blocks of length `ℓ`.
If at least `61%` of the `d ℓ` departures are odd, then at least `d / 40` blocks have at least
`60%` odd departures (`heavy_blocks`). The averaging core is `avg` (any numbers `o i ≤ ℓ`);
`oc_blocks` splits the odd count over consecutive blocks.
-/

namespace CollatzConjecture.HeavyBlockShare

open Function Finset CollatzConjecture.SignedPrefixGate

theorem avg {o : ℕ → ℕ} {d ℓ : ℕ} (hℓ : 0 < ℓ) (hle : ∀ i < d, o i ≤ ℓ)
    (h : 61 * d * ℓ ≤ 100 * ∑ i ∈ range d, o i) :
    d ≤ 40 * ((range d).filter (fun i => 60 * ℓ ≤ 100 * o i)).card := by
  set p : ℕ → Prop := fun i => 60 * ℓ ≤ 100 * o i
  have hsplit := Finset.sum_filter_add_sum_filter_not (range d) p o
  have hcard := Finset.card_filter_add_card_filter_not (s := range d) p
  rw [card_range] at hcard
  have hg : ∑ i ∈ (range d).filter p, o i ≤ ((range d).filter p).card * ℓ := by
    have := Finset.sum_le_card_nsmul ((range d).filter p) o ℓ (fun i hi => by
      rw [mem_filter, mem_range] at hi; exact hle i hi.1)
    simpa using this
  have hb : ∑ i ∈ (range d).filter (fun i => ¬ p i), 100 * o i ≤
      ((range d).filter (fun i => ¬ p i)).card * (60 * ℓ) := by
    have := Finset.sum_le_card_nsmul ((range d).filter (fun i => ¬ p i)) (fun i => 100 * o i)
      (60 * ℓ) (fun i hi => by
        rw [mem_filter] at hi
        have := hi.2
        simp only [p, not_le] at this
        omega)
    simpa using this
  rw [← Finset.mul_sum] at hb
  generalize ((range d).filter p).card = c at hg hcard ⊢
  generalize ((range d).filter (fun i => ¬ p i)).card = b at hb hcard
  generalize ∑ i ∈ (range d).filter p, o i = G at hg hsplit
  generalize ∑ i ∈ (range d).filter (fun i => ¬ p i), o i = B at hb hsplit
  rw [← hsplit] at h
  subst hcard
  have key : ℓ * (c + b) ≤ ℓ * (40 * c) := by nlinarith
  exact Nat.le_of_mul_le_mul_left key hℓ

theorem oc_le : ∀ (t y : ℕ), oddCount t y ≤ t
  | 0, y => by simp [oddCount]
  | t + 1, y => by
    rw [CylinderBlockMoments.oc_succ]
    have := oc_le t (shortcutStep y)
    have : y % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega

theorem oc_blocks (ℓ x : ℕ) : ∀ d, oddCount (d * ℓ) x =
    ∑ i ∈ range d, oddCount ℓ (shortcutStep^[i * ℓ] x)
  | 0 => by simp [oddCount]
  | d + 1 => by
    rw [sum_range_succ, ← oc_blocks ℓ x d, show (d + 1) * ℓ = d * ℓ + ℓ by ring]
    exact CycleAnyElement.oc_add _ _ _

/-- **Heavy blocks.** If `61%` of the first `d ℓ` departures from `x` are odd, at least `d/40` of
the `d` consecutive `ℓ`-blocks have at least `60%` odd departures. -/
theorem heavy_blocks {x d ℓ : ℕ} (hℓ : 0 < ℓ) (h : 61 * d * ℓ ≤ 100 * oddCount (d * ℓ) x) :
    d ≤ 40 * ((range d).filter
      (fun i => 60 * ℓ ≤ 100 * oddCount ℓ (shortcutStep^[i * ℓ] x))).card := by
  rw [oc_blocks] at h
  exact avg hℓ (fun i _ => oc_le _ _) h

end CollatzConjecture.HeavyBlockShare
