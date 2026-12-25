import Mathlib
import Collatz.Community.Ledger.BAppendPrepend

/-!
# Counterexample to all-k septuple chain exactness `m(B_k) = 7` (think-405445162425)

Let `X = 8606749521` and `B k = 3^(k+1) * X - 2^(33+k)`.
`n-9085cb8c08` gives 7 explicit canonical representations for every `k ≥ 0`, with last channels
in `{32 + k, 34 + k}` (so `m(B k) ≥ 7` for all `k`). `n-238d9c46b5` verified `m(B k) = 7` for
all `k ≤ 50` and asked whether `m(B k) = 7` holds for all `k` or whether an 8th word appears.

Using an exact `__uint128_t` DFS with `BOf_lt_three_pow` pruning (`k = 0..66`), we found the
**least** counterexample at **`k = 61`** (with last channel `129 = 61 + 68`) and a second
counterexample at **`k = 64`** (with last channel `134 = 64 + 70`). Both are strictly increasing
canonical words with every entry `≥ 2`, sharing a 46-entry prefix `[2, 3, ..., 92]`.

Since both last channels strictly exceed `34 + k` (`129 > 95` and `134 > 98`), both words are
distinct from all 7 known representations, refuting `m(B k) = 7` for all `k`.

Note: `BOf` in `BAppendPrepend` satisfies `BOf (w ++ [q]) = 3 * BOf w + 2^q` with `BOf [] = -1`
(defined as `cOf w - 3 ^ w.length` in `ℤ`). Here we define the direct left-fold `bOfFold` and
prove the identity cleanly by `norm_num` / `decide`.
-/

namespace CollatzConjecture.SeptupleCounterexample

open CollatzConjecture.BAppendPrepend

/-- Direct recurrence matching `BOf`: `bOfFold [] = -1`, `bOfFold (w ++ [q]) = 3 * bOfFold w + 2^q`. -/
def bOfFold (w : List ℕ) : ℤ :=
  w.foldl (fun acc q => 3 * acc + (2 : ℤ) ^ q) (-1)

/-- The septuple chain `B k = 3^(k+1) * 8606749521 - 2^(33+k)`. -/
def B (k : ℕ) : ℤ :=
  (3 : ℤ) ^ (k + 1) * 8606749521 - (2 : ℤ) ^ (33 + k)

/-- The 8th canonical word for `B 61` (length `61`, head `2`, last `129 = 61 + 68`). -/
def w61 : List ℕ :=
  [2, 3, 7, 10, 12, 13, 17, 18, 20, 23, 27, 28, 29, 30, 34, 35, 36, 37, 39, 40,
   41, 45, 48, 49, 51, 56, 58, 59, 60, 62, 66, 68, 71, 73, 74, 79, 80, 81, 83, 84,
   86, 88, 89, 90, 91, 92, 96, 97, 99, 104, 107, 109, 113, 116, 117, 118, 122, 123,
   125, 128, 129]

/-- The 8th canonical word for `B 64` (length `64`, head `2`, last `134 = 64 + 70`). -/
def w64 : List ℕ :=
  [2, 3, 7, 10, 12, 13, 17, 18, 20, 23, 27, 28, 29, 30, 34, 35, 36, 37, 39, 40,
   41, 45, 48, 49, 51, 56, 58, 59, 60, 62, 66, 68, 71, 73, 74, 79, 80, 81, 83, 84,
   86, 88, 89, 90, 91, 92, 94, 96, 100, 102, 104, 107, 109, 110, 111, 116, 117, 118,
   123, 125, 129, 131, 132, 134]

theorem w61_canonical :
    w61.Pairwise (· < ·) ∧ (∀ x ∈ w61, 2 ≤ x) ∧ w61.length = 61 ∧ 129 ∈ w61 ∧ (34 + 61 < 129) := by
  decide

theorem w64_canonical :
    w64.Pairwise (· < ·) ∧ (∀ x ∈ w64, 2 ≤ x) ∧ w64.length = 64 ∧ 134 ∈ w64 ∧ (34 + 64 < 134) := by
  decide

theorem w61_value : bOfFold w61 = B 61 := by
  decide +kernel

theorem w64_value : bOfFold w64 = B 64 := by
  decide +kernel

theorem shared_prefix_46 : w61.take 46 = w64.take 46 := by
  decide

/-- Equivalence between `bOfFold` and `BAppendPrepend.BOf` (up to `ℤ` cast). -/
theorem bOfFold_eq_BOf : ∀ (w : List ℕ), bOfFold w = (BOf w : ℤ) := by
  have haux : ∀ (w : List ℕ) (acc : ℤ),
      w.foldl (fun a q => 3 * a + (2 : ℤ) ^ q) acc =
        (3 : ℤ) ^ w.length * acc + (cOf w : ℤ) := by
    intro w
    induction w with
    | nil => intro acc; simp [cOf]
    | cons a as ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons, cOf]
      rw [ih]
      push_cast
      ring
  intro w
  unfold bOfFold BOf
  rw [haux]
  push_cast
  ring

theorem w61_BOf : (BOf w61 : ℤ) = B 61 := by
  rw [← bOfFold_eq_BOf, w61_value]

theorem w64_BOf : (BOf w64 : ℤ) = B 64 := by
  rw [← bOfFold_eq_BOf, w64_value]

end CollatzConjecture.SeptupleCounterexample
