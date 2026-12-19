import Mathlib
import Collatz.Community.Ledger.ParityVectorResidue

/-! # Terras's bijection

The length-`k` parity vector of the shortcut map is a bijection from residues modulo `2^k`
onto `Fin k → Fin 2` (injective by `ParityVectorResidue.parity_iff_mod_eq`, then counting).
So every parity word of length `k` is realized by exactly one class modulo `2^k`. -/

namespace CollatzConjecture.ParityVectorBijection


open CollatzConjecture ParityVectorResidue

/-- The first `k` shortcut parities of `n`. -/
def pv (k n : ℕ) : Fin k → Fin 2 := fun i => ⟨shortcutStep^[i] n % 2, Nat.mod_lt _ two_pos⟩

theorem pv_eq_iff (k n m : ℕ) : pv k n = pv k m ↔ n % 2 ^ k = m % 2 ^ k := by
  rw [← parity_iff_mod_eq]
  constructor
  · intro h i hi
    have := congrFun h ⟨i, hi⟩
    simpa [pv] using congrArg Fin.val this
  · intro h
    funext i
    exact Fin.ext (h i i.isLt)

/-- **Terras's bijection.** -/
theorem pv_bijective (k : ℕ) : Function.Bijective (fun n : Fin (2 ^ k) => pv k n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => ?_, by simp⟩
  have := (pv_eq_iff k a b).mp h
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this
  exact Fin.ext this

/-- Every parity word of length `k` is realized by a start below `2^k`, uniquely. -/
theorem exists_unique_of_word (k : ℕ) (p : Fin k → Fin 2) :
    ∃! n : ℕ, n < 2 ^ k ∧ ∀ i : Fin k, shortcutStep^[i] n % 2 = p i := by
  obtain ⟨⟨n, hn⟩, hp⟩ := (pv_bijective k).2 p
  replace hp : pv k n = p := hp
  refine ⟨n, ⟨hn, fun i => by rw [← hp]; rfl⟩, fun m ⟨hm, hmp⟩ => ?_⟩
  have h : pv k m = pv k n := by
    rw [hp]; funext i; exact Fin.ext (hmp i)
  have := (pv_eq_iff k m n).mp h
  rwa [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at this

/-- The slope of `T^k` on the class of `n` is `3` to the number of odd steps among the first `k`. -/
theorem slope_eq_three_pow_sum : ∀ k n : ℕ,
    shortcutSlope k n = 3 ^ ∑ i ∈ Finset.range k, shortcutStep^[i] n % 2
  | 0, _ => rfl
  | k + 1, n => by
    rw [shortcutSlope, slope_eq_three_pow_sum k (shortcutStep n), Finset.sum_range_succ',
      pow_add]
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
    rcases Nat.even_or_odd n with h | h
    · rw [if_pos h, Nat.even_iff.mp h]; ring
    · rw [if_neg (Nat.not_even_iff_odd.mpr h), Nat.odd_iff.mp h]; ring

/-- The slope of `T^k` depends only on `n mod 2^k`. -/
theorem slope_congr {k n m : ℕ} (h : n % 2 ^ k = m % 2 ^ k) :
    shortcutSlope k n = shortcutSlope k m := by
  rw [slope_eq_three_pow_sum, slope_eq_three_pow_sum]
  congr 1
  exact Finset.sum_congr rfl fun i hi => parity_of_mod_eq h i (Finset.mem_range.mp hi)

end CollatzConjecture.ParityVectorBijection
