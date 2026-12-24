import Mathlib

/-!
Extension 305 mod 512 residue-class core (exact, abstract assembly).

Source part `lean-78a712f59231`. This file proves only the exact
residue-class arithmetic and leaf-count assembly stated in the part:
* `n % 512 = 305` iff `n % 1024 = 305` or `n % 1024 = 817`
  (the two lifts, `817 = 305 + 512`);
* `n % 1024 = 305` iff `n % 2048 = 305` or `n % 2048 = 1329`
  (`1329 = 305 + 1024`), so the two stated classes
  `305 + 2048z` and `1329 + 2048z` exactly union to `305 + 1024z`;
* the stated leaf counts sum exactly: `563440 + 395833 = 959273`,
  and two disjoint leaf sets of those cardinalities union to
  `959273` leaves;
* the stated depth range `4..47` is contained in `4..50`.

NOT established here: the leaf counts themselves (563440 leaves at
depths 4-50 and 395833 at depths 4-47), helper eligibility
(1413/1413), original-price extension, or the transfer
`pay_if_original` / `step_iff` to `Row314Ray40ThreeGates.Remaining`.
Those remain explicit open links. Neither open Collatz step
(`noDivergentOrbit`, `noNontrivialCycle`) is discharged.
-/

namespace CollatzConjecture.Extension305Mod512

/-- The class `305 mod 512` lifts to exactly `305` and `817` mod 1024. -/
theorem mod512_iff (n : ℕ) :
    n % 512 = 305 ↔ n % 1024 = 305 ∨ n % 1024 = 817 := by
  omega

/-- The class `305 mod 1024` lifts to exactly `305` and `1329` mod 2048,
so `305 + 2048z` and `1329 + 2048z` union to `305 + 1024z`. -/
theorem mod1024_iff (n : ℕ) :
    n % 1024 = 305 ↔ n % 2048 = 305 ∨ n % 2048 = 1329 := by
  omega

/-- Combined: `305 mod 512` is exactly the four lifts mod 2048. -/
theorem mod512_lifts (n : ℕ) :
    n % 512 = 305 ↔
      n % 2048 = 305 ∨ n % 2048 = 817 ∨ n % 2048 = 1329 ∨ n % 2048 = 1841 := by
  omega

/-- Exact stated leaf total. -/
theorem leaf_total : 563440 + 395833 = 959273 := by norm_num

/-- Disjoint leaf sets of the stated cardinalities union to the total.
The cardinalities and disjointness are explicit hypotheses. -/
theorem leaf_union_card {α : Type*} [DecidableEq α] (A B : Finset α)
    (hA : A.card = 563440) (hB : B.card = 395833) (hdis : Disjoint A B) :
    (A ∪ B).card = 959273 := by
  rw [Finset.card_union_of_disjoint hdis, hA, hB]

/-- The stated second depth range is contained in the first. -/
theorem depth_range_subset : Finset.Icc 4 47 ⊆ Finset.Icc 4 50 := by
  intro d hd
  simp only [Finset.mem_Icc] at hd ⊢
  omega

end CollatzConjecture.Extension305Mod512
