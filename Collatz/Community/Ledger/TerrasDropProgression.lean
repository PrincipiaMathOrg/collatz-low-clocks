import Mathlib
import Collatz.Community.Ledger.TerrasDropDensity

/-!
# Terras drop count along odd-slope progressions (both arms)

For `y` odd and any `x`, `u`: among `x + y t`, `u ≤ t < u + 2^ℓ`, the terms `> 3^ℓ` that have
not dropped after `ℓ` shortcut steps number at most `TerrasDropCount.tail ℓ`
(`nondrop_card_ap`), and for `ℓ = 5q` at most `3125^q / 108^q` (`nondrop_exp_ap`).
With `x = 2, y = 3` this is the count for the arm `B = 3n + 2` of n-a9bd8a5d1a over every
window of `n`, so both arms of the 64-step sample carry the same explicit bound.
-/

namespace CollatzConjecture.TerrasDropProgression


open Finset CollatzConjecture.SignedPrefixGate

theorem heavy_card_ap (ℓ x y u : ℕ) (hy : y % 2 = 1) :
    ((Ico u (u + 2 ^ ℓ)).filter (fun t => 2 ^ ℓ ≤ 3 ^ oddCount ℓ (x + y * t))).card =
      TerrasDropCount.tail ℓ := by
  rw [card_eq_sum_card_fiberwise (f := fun t => oddCount ℓ (x + y * t))
    (t := (range (ℓ + 1)).filter (fun a => 2 ^ ℓ ≤ 3 ^ a))]
  · unfold TerrasDropCount.tail
    refine sum_congr rfl fun a ha => ?_
    rw [mem_filter] at ha
    rw [filter_filter, ← AffineOddCount.exact_count_window ℓ x y u a hy]
    congr 1
    refine filter_congr fun t _ => ?_
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨h ▸ ha.2, h⟩
  · intro t ht
    simp only [Finset.mem_coe, mem_filter] at ht ⊢
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le (oddCount_le ℓ _)), ht.2⟩

theorem nondrop_card_ap (ℓ x y u : ℕ) (hy : y % 2 = 1) :
    ((Ico u (u + 2 ^ ℓ)).filter (fun t => 3 ^ ℓ < x + y * t ∧
      x + y * t ≤ shortcutStep^[ℓ] (x + y * t))).card ≤ TerrasDropCount.tail ℓ := by
  rw [← heavy_card_ap ℓ x y u hy]
  apply card_le_card
  intro t ht
  rw [mem_filter] at ht ⊢
  refine ⟨ht.1, ?_⟩
  by_contra h
  exact absurd (TerrasDropCount.drop ht.2.1 (not_le.mp h)) (not_lt.mpr ht.2.2)

theorem nondrop_exp_ap (q x y u : ℕ) (hy : y % 2 = 1) :
    108 ^ q * ((Ico u (u + 32 ^ q)).filter (fun t => 3 ^ (5 * q) < x + y * t ∧
      x + y * t ≤ shortcutStep^[5 * q] (x + y * t))).card ≤ 3125 ^ q := by
  have e : (32 : ℕ) ^ q = 2 ^ (5 * q) := by rw [pow_mul]; norm_num
  rw [e]
  calc 108 ^ q * _ ≤ 108 ^ q * ∑ a ∈ Ico (3 * q) (5 * q + 1), (5 * q).choose a :=
        Nat.mul_le_mul_left _ ((nondrop_card_ap (5 * q) x y u hy).trans
          (TerrasDropDensity.tail_le q))
    _ ≤ 3125 ^ q := OddHeavyTail.binom_tail q

/-- The arm `3n + 2`. -/
theorem nondrop_exp_arm (q u : ℕ) :
    108 ^ q * ((Ico u (u + 32 ^ q)).filter (fun n => 3 ^ (5 * q) < 2 + 3 * n ∧
      2 + 3 * n ≤ shortcutStep^[5 * q] (2 + 3 * n))).card ≤ 3125 ^ q :=
  nondrop_exp_ap q 2 3 u (by norm_num)

end CollatzConjecture.TerrasDropProgression
