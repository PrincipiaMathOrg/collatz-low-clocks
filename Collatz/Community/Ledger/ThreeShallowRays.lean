import Collatz.Community.Ledger.TriplingThreeVariableDepth303
import Collatz.Community.Ledger.ThreeOriginalPrices

/-!
# Shallow rays of row 224: the depth 2 and depth 3 purchases

`TriplingThreeVariableDepth303.paired_correspondence` proves the paired label identity
`Q B <-> Q C` for every depth `e >= 2`, where `B = 1 + 3^e n` is the row 224 parent
(`B % 288 = 244`) and `C = (1 + 4^e n)/3` is the row 303 parent (`C % 144 = 91`), under
`3^e n = 19 (mod 32)` and `4^e n = 2 (mod 27)`. Its price clause is gated at `e >= 4`,
where `B < C`, so there it funds the row 303 callback from a `Below` hypothesis at `C`.

At the two shallow depths the order of the pair is the other way round:
`3 C - 3 B = 4^e n - 3 * 3^e n - 2`, which is negative exactly when `4^e < 3^(e+1)`,
that is exactly for `e <= 3`. So at `e = 2` and `e = 3` the row 224 parent `B` is the
LARGER one and it buys the row 303 parent `C`. Both parents are `Bottom` for
`TriplingNineStackedThree.rank` (`B % 288 = 244`, `C % 144 = 91`), so by
`ThreeOriginalPrices.rank_bottom` the rank of each is its own value and the price is
literally `C < B`. That inequality is what this file adds; the label identity is already
landed, and the transfer `Q C -> Q B` is the `mpr` of the landed iff.

The two families are the explicit rays
* `e = 2`: `B = 7444 + 7776 k`, `C = 4411 + 4608 k`, `n = 827 + 864 k`
  (row parameter `B = 244 + 288 (25 + 27 k)`),
* `e = 3`: `B = 19252 + 23328 k`, `C = 15211 + 18432 k`, `n = 713 + 864 k`
  (row parameter `B = 244 + 288 (66 + 81 k)`).

Writing `B = 20 + 32 s`, the row 224 height is `j = 3 + v2(s)`, and the rays are
`s = 232 (mod 243)` and `s = 601 (mod 729)`. Both odd moduli, so each ray meets EVERY
height `j >= 3`, with density `1/27` and `1/81` of the row at each fixed height; the two
rays are disjoint (`601 = 115 (mod 243)`), so together they cover `4/81` of row 224 at
every height. Unlike the earlier row 224 funding (`ThreeOriginalPrices.q224_original`,
`j >= 61`, and `ThreeCentre1387.q224_centre1387`, `j >= 49`) these purchases have no
height threshold at all.

Task data: note n-820920b59f (@kolpakovalexander), the shallow-ray reading of
n-a063796822. The depth 2 and depth 3 label identities are ryanhe's specializations
inside the landed `paired_correspondence`.
-/

namespace CollatzConjecture.ThreeShallowRays

open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeOriginalPrices

-- BEGIN SUBMISSION BODY
/-- At the two shallow depths the row 303 companion is strictly smaller than the row 224
parent. `3 C - 3 B = 4^e n - 3 * 3^e n - 2` is negative exactly when `4^e < 3^(e+1)`,
hence exactly for `e <= 3`. -/
theorem shallow_lt (e n B C : ℕ) (he : 2 ≤ e) (he3 : e ≤ 3) (hn : 0 < n)
    (hB : B = 1 + 3 ^ e * n) (hC : 3 * C = 1 + 4 ^ e * n) : C < B := by
  interval_cases e <;> norm_num at hB hC <;> omega

/-- The same inequality read at the original Three wallet `TriplingNineStackedThree.rank`.
Both parents are `Bottom` there, so each has rank equal to its own value and the price is
the plain inequality `C < B`. -/
theorem shallow_rank_lt (e n B C : ℕ) (he : 2 ≤ e) (he3 : e ≤ 3) (hn : 0 < n)
    (hB288 : B % 288 = 244) (hC144 : C % 144 = 91)
    (hB : B = 1 + 3 ^ e * n) (hC : 3 * C = 1 + 4 ^ e * n) : rank C < rank B := by
  rw [rank_bottom C (Or.inr (Or.inl hC144)), rank_bottom B (Or.inl hB288)]
  exact shallow_lt e n B C he he3 hn hB hC

/-- **The shallow purchase.** For a shortcut-invariant `P`, every depth `e` with
`2 ≤ e ≤ 3` and every `n > 0` with `3^e n = 19 (mod 32)` and `4^e n = 2 (mod 27)`, the
row 303 parent `C = (1 + 4^e n)/3` is strictly cheaper than the row 224 parent
`B = 1 + 3^e n` at `TriplingNineStackedThree.rank`, so a `Below` hypothesis at `B` pays
for `Q C`, and the landed paired identity carries it to `Q B`. No height threshold and no
extra premise. -/
theorem shallow_transfer {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (e n B C : ℕ) (he : 2 ≤ e) (he3 : e ≤ 3) (hn : 0 < n)
    (h32 : 3 ^ e * n % 32 = 19) (h27 : 4 ^ e * n % 27 = 2)
    (hB : B = 1 + 3 ^ e * n) (hC : 3 * C = 1 + 4 ^ e * n)
    (below : TriplingAgreementBelowWith rank P B) :
    C < B ∧ rank C < rank B ∧ (P C ↔ P (9 * C - 1)) ∧ (P B ↔ P (9 * B - 1)) := by
  obtain ⟨hB288, hC144, -, hCpos, -, -, -, -, -, -, hiff, -⟩ :=
    TriplingThreeVariableDepth303.paired_correspondence hp e n B C he hn h32 h27 hB hC
  have hlt : C < B := shallow_lt e n B C he he3 hn hB hC
  have hrk : rank C < rank B := shallow_rank_lt e n B C he he3 hn hB288 hC144 hB hC
  have hQC : P C ↔ P (9 * C - 1) := below C hCpos (by omega) hrk
  exact ⟨hlt, hrk, hQC, hiff.mpr hQC⟩

/-- The depth 2 ray: `B = 7444 + 7776 k` in row 224 buys `C = 4411 + 4608 k` in row 303. -/
theorem ray_depth_two {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (k : ℕ)
    (below : TriplingAgreementBelowWith rank P (7444 + 7776 * k)) :
    (P (4411 + 4608 * k) ↔ P (9 * (4411 + 4608 * k) - 1)) ∧
      (P (7444 + 7776 * k) ↔ P (9 * (7444 + 7776 * k) - 1)) := by
  have h9 : (3 : ℕ) ^ 2 = 9 := by norm_num
  have h16 : (4 : ℕ) ^ 2 = 16 := by norm_num
  obtain ⟨-, -, hQC, hQB⟩ :=
    shallow_transfer hp 2 (827 + 864 * k) (7444 + 7776 * k) (4411 + 4608 * k)
      (by norm_num) (by norm_num) (by omega) (by rw [h9]; omega) (by rw [h16]; omega)
      (by rw [h9]; ring) (by rw [h16]; ring) below
  exact ⟨hQC, hQB⟩

/-- The depth 3 ray: `B = 19252 + 23328 k` in row 224 buys `C = 15211 + 18432 k` in row 303. -/
theorem ray_depth_three {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (k : ℕ)
    (below : TriplingAgreementBelowWith rank P (19252 + 23328 * k)) :
    (P (15211 + 18432 * k) ↔ P (9 * (15211 + 18432 * k) - 1)) ∧
      (P (19252 + 23328 * k) ↔ P (9 * (19252 + 23328 * k) - 1)) := by
  have h27 : (3 : ℕ) ^ 3 = 27 := by norm_num
  have h64 : (4 : ℕ) ^ 3 = 64 := by norm_num
  obtain ⟨-, -, hQC, hQB⟩ :=
    shallow_transfer hp 3 (713 + 864 * k) (19252 + 23328 * k) (15211 + 18432 * k)
      (by norm_num) (by norm_num) (by omega) (by rw [h27]; omega) (by rw [h64]; omega)
      (by rw [h27]; ring) (by rw [h64]; ring) below
  exact ⟨hQC, hQB⟩

/-- Row 224 callback on the depth 2 ray, in the row's own parameter: the parents
`244 + 288 m` with `m = 25 (mod 27)`, at every height `j >= 3`. -/
theorem q224_shallow_depth_two {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (k : ℕ)
    (below : TriplingAgreementBelowWith rank P (244 + 288 * (25 + 27 * k))) :
    P (244 + 288 * (25 + 27 * k)) ↔ P (9 * (244 + 288 * (25 + 27 * k)) - 1) := by
  have hrow : 244 + 288 * (25 + 27 * k) = 7444 + 7776 * k := by ring
  rw [hrow] at below ⊢
  exact (ray_depth_two hp k below).2

/-- Row 224 callback on the depth 3 ray, in the row's own parameter: the parents
`244 + 288 m` with `m = 66 (mod 81)`, at every height `j >= 3`. -/
theorem q224_shallow_depth_three {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (k : ℕ)
    (below : TriplingAgreementBelowWith rank P (244 + 288 * (66 + 81 * k))) :
    P (244 + 288 * (66 + 81 * k)) ↔ P (9 * (244 + 288 * (66 + 81 * k)) - 1) := by
  have hrow : 244 + 288 * (66 + 81 * k) = 19252 + 23328 * k := by ring
  rw [hrow] at below ⊢
  exact (ray_depth_three hp k below).2

#print axioms shallow_lt
#print axioms shallow_rank_lt
#print axioms shallow_transfer
#print axioms ray_depth_two
#print axioms ray_depth_three
#print axioms q224_shallow_depth_two
#print axioms q224_shallow_depth_three
-- END

end CollatzConjecture.ThreeShallowRays
