import Mathlib
import Collatz.Community.Ledger.OddDensityTwoPow24

/-! # Odd-step density of an unbounded orbit, at every level

An unbounded orbit never repeats a value (`iterate_injective`), so it eventually stays above any
bound (`eventually_gt`). From a tail minimum past that point every window of `k` shortcut steps
with `e` odd steps has `2^k · m^e ≤ (3m+1)^e`, for any `m` (`window_ratio`). Hence every `a/b`
with `(3m+1)^a ≤ 2^b m^a` for some `m > 0`, i.e. every rational below `log 2/log 3`, bounds the
odd fraction of all such windows from below (`odd_density`). The fixed-level files
`OddDensityTwoPow24 … OddDensityTwoPow27` give this at one `m` for every non-convergent orbit;
here `m` is arbitrary but the orbit must be unbounded. -/

namespace CollatzConjecture.DivergentOddDensity

open CollatzConjecture Finset

/-- An unbounded orbit never repeats a value. -/
theorem iterate_injective (f : ℕ → ℕ) (x : ℕ) (hdiv : ∀ B, ∃ i, B < f^[i] x) :
    Function.Injective fun i => f^[i] x := by
  intro i j hij
  by_contra hne
  wlog h : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (by omega)
  simp only at hij
  have hp : 0 < j - i := by omega
  have hper : Function.IsPeriodicPt f (j - i) (f^[i] x) := by
    show f^[j - i] (f^[i] x) = f^[i] x
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
    exact hij.symm
  obtain ⟨t, ht⟩ := hdiv ((range j).sup fun s => f^[s] x)
  apply not_le.2 ht
  rcases Nat.lt_or_ge t j with htj | htj
  · exact le_sup (f := fun s => f^[s] x) (mem_range.2 htj)
  · have e : f^[t] x = f^[(t - i) % (j - i) + i] x := by
      rw [Function.iterate_add_apply, hper.iterate_mod_apply, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (by omega : i ≤ t)]
    rw [e]
    have := Nat.mod_lt (t - i) hp
    exact le_sup (f := fun s => f^[s] x) (mem_range.2 (by omega))

/-- An unbounded orbit eventually stays above every bound. -/
theorem eventually_gt (f : ℕ → ℕ) (x : ℕ) (hdiv : ∀ B, ∃ i, B < f^[i] x) (M : ℕ) :
    ∃ N, ∀ i, N ≤ i → M < f^[i] x := by
  have hfin : ((fun i => f^[i] x) ⁻¹' Set.Iic M).Finite :=
    (Set.finite_Iic M).preimage (iterate_injective f x hdiv).injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun i hi => ?_⟩
  by_contra h
  have := hN (show f^[i] x ≤ M from not_lt.1 h)
  omega

theorem window_ratio {n : ℕ} (hn : 0 < n) (hdiv : ∀ B, ∃ i, B < shortcutStep^[i] n) (m N : ℕ) :
    ∃ i, N ≤ i ∧ ∀ k, 2 ^ k * m ^ (∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2)
      ≤ (3 * m + 1) ^ (∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2) := by
  obtain ⟨N0, hN0⟩ := eventually_gt shortcutStep n hdiv m
  obtain ⟨i, hi, hmin⟩ := NonConvergentTailMinima.tail_min shortcutStep n (max N N0)
  refine ⟨i, by omega, fun k => ?_⟩
  have hx : 0 < shortcutStep^[i] n := CycleOddFraction.iterate_pos hn i
  have hm : ∀ j, m ≤ shortcutStep^[j] (shortcutStep^[i] n) := fun j => by
    rw [← Function.iterate_add_apply]
    exact (hN0 _ (by omega)).le
  have h := NonConvergentRecordRatio.seg_le hx hm k
  generalize ∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2 = e at h ⊢
  have hle := hmin k
  have hy : 0 < shortcutStep^[k] (shortcutStep^[i] n) := lt_of_lt_of_le hx hle
  refine Nat.le_of_mul_le_mul_right ?_ hy
  calc 2 ^ k * m ^ e * shortcutStep^[k] (shortcutStep^[i] n)
      = 2 ^ k * shortcutStep^[k] (shortcutStep^[i] n) * m ^ e := by ring
    _ ≤ (3 * m + 1) ^ e * shortcutStep^[i] n := h
    _ ≤ (3 * m + 1) ^ e * shortcutStep^[k] (shortcutStep^[i] n) :=
      Nat.mul_le_mul_left _ hle

/-- Past any time, an unbounded orbit has a point from which every window of `k` shortcut
steps contains at least `a k / b` odd steps, for every `a/b` certified by some `m > 0`. -/
theorem odd_density {n a b m : ℕ} (hn : 0 < n) (hdiv : ∀ B, ∃ i, B < shortcutStep^[i] n)
    (hm : 0 < m) (hab : (3 * m + 1) ^ a ≤ 2 ^ b * m ^ a) (N : ℕ) :
    ∃ i, N ≤ i ∧ ∀ k, a * k ≤ b * ∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2 := by
  obtain ⟨i, hi, h⟩ := window_ratio hn hdiv m N
  exact ⟨i, hi, fun k => OddDensityTwoPow24.mul_le_of_numeric hm hab (h k)⟩

end CollatzConjecture.DivergentOddDensity
