import Mathlib

/-!
# Two-level cycles: the digit-list count `N = 7^k 3^{n-2k}` in (*) (part 29, §3)

The digits are `c_j = F_{j+1} - F_j ∈ {-1, 0, 1}`. On each of the `k` disjoint constrained pairs
opposite nonzero digits are excluded (n-87a4d9ef0f, §3), which leaves seven of the nine pairs
(`allowed_card`). The lists are then `k` allowed pairs and `n - 2k` free digits, so there are
exactly `7^k 3^{n-2k}` of them (`lists_card`).
-/

namespace CollatzConjecture.TwoLevelDigitCount

open Finset

/-- Digit pairs in `{-1,0,1}²` other than `(1,-1)` and `(-1,1)`. -/
def allowed : Finset (ℤ × ℤ) :=
  ((Icc (-1 : ℤ) 1) ×ˢ (Icc (-1 : ℤ) 1)).filter (fun p => p.1 * p.2 ≠ -1)

theorem allowed_card : allowed.card = 7 := by decide

theorem not_opposite {p : ℤ × ℤ} (hp : p ∈ allowed) :
    ¬ (p.1 = 1 ∧ p.2 = -1) ∧ ¬ (p.1 = -1 ∧ p.2 = 1) := by
  simp only [allowed, mem_filter] at hp
  constructor <;> rintro ⟨h1, h2⟩ <;> simp [h1, h2] at hp

theorem lists_card (k j : ℕ) :
    (Fintype.piFinset (fun _ : Fin k => allowed) ×ˢ
      Fintype.piFinset (fun _ : Fin j => Icc (-1 : ℤ) 1)).card = 7 ^ k * 3 ^ j := by
  rw [card_product, Fintype.card_piFinset, Fintype.card_piFinset]
  simp [allowed_card]

end CollatzConjecture.TwoLevelDigitCount
