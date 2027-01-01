import Mathlib
import Collatz.Community.Ledger.CarryLower

/-!
# Binomial bound for the fibres of `T^ℓ`

`small_card`: `#{s < 2^ℓ : 3^(oddCount ℓ s) s ≤ 2^ℓ y} ≤ ∑_{a ≤ ℓ} min (C(ℓ,a)) (⌊2^ℓ y / 3^a⌋ + 1)`.

With `CarryLower.fiber_card_le`, the starts `z < 2^ℓ N` with `T^ℓ z = y` number at most this
sum, for every `N` (`fiber_binom`): a bound on how many starts, of any size, visit a fixed
value `y` at time `ℓ`. This is a multiplicity input for the record-charging step of
n-a9bd8a5d1a §2 (see n-ed65624402).
-/

namespace CollatzConjecture.FiberBinom


open Finset CollatzConjecture.SignedPrefixGate

theorem small_card (ℓ y : ℕ) :
    ((range (2 ^ ℓ)).filter (fun s => 3 ^ oddCount ℓ s * s ≤ 2 ^ ℓ * y)).card ≤
      ∑ a ∈ range (ℓ + 1), min (ℓ.choose a) (2 ^ ℓ * y / 3 ^ a + 1) := by
  rw [card_eq_sum_card_fiberwise (f := fun s => oddCount ℓ s) (t := range (ℓ + 1))]
  · refine sum_le_sum fun a _ => le_min ?_ ?_
    · have := AffineOddCount.exact_count_window ℓ 0 1 0 a (by norm_num)
      simp only [zero_add, one_mul] at this
      rw [← this, range_eq_Ico, filter_filter]
      exact card_le_card fun t ht => by
        simp only [mem_filter] at ht ⊢
        exact ⟨ht.1, ht.2.2⟩
    · calc _ ≤ (range (2 ^ ℓ * y / 3 ^ a + 1)).card := card_le_card fun t ht => by
            simp only [mem_filter, mem_range] at ht ⊢
            have h1 := ht.1.2
            rw [ht.2] at h1
            have : t ≤ 2 ^ ℓ * y / 3 ^ a :=
              (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [Nat.mul_comm t]; exact h1)
            omega
        _ = _ := card_range _
  · intro t _
    simp only [Finset.mem_coe, mem_range]
    exact Nat.lt_succ_of_le (oddCount_le ℓ t)

theorem fiber_binom (ℓ N y : ℕ) :
    ((range (2 ^ ℓ * N)).filter (fun z => shortcutStep^[ℓ] z = y)).card ≤
      ∑ a ∈ range (ℓ + 1), min (ℓ.choose a) (2 ^ ℓ * y / 3 ^ a + 1) :=
  le_trans (CarryLower.fiber_card_le ℓ N y) (small_card ℓ y)

end CollatzConjecture.FiberBinom
