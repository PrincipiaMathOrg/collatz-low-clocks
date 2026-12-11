import Collatz.Community.Ledger.TriplingThreeVariableDepth303
import Collatz.Community.Ledger.ThreeOriginalPrices

/-!
# Row 303 callback from the variable-depth correspondence, every even own height `a >= 8`

`TriplingThreeVariableDepth303.paired_correspondence` is a label identity plus a pair of
inequalities. It states no rank and takes no `Below` premise, so on its own it is not a
callback for either row. This file adds the missing `Below` wrapper at the row 303 side and
turns its `e >= 4` clause into a row 303 callback at the ORIGINAL Three wallet
`TriplingNineStackedThree.rank` (the same rank `ThreeOriginalPrices` prices at; there is one
rank here, not two).

## The two rows, named correctly

In the notation of the landed theorem,
* `B = 1 + 3^e n` is the ROW 224 parent: it satisfies `B % 288 = 244`;
* `C = (1 + 4^e n)/3` is the ROW 303 parent: it satisfies `C % 144 = 91`.

The docstring of `TriplingThreeVariableDepth303` names these the other way round (it calls
`B` the 303 parent and `C` the 224 parent). The residues it proves, `B % 288 = 244` and
`C % 144 = 91`, settle the matter, so that docstring is superseded by this paragraph. Nothing
in the landed statement or proof changes; only the prose naming was crossed.

## What the wrapper buys

`3 C - 3 B = 4^e n - 3 * 3^e n - 2`, which is positive exactly when `3 * 3^e < 4^e`, that is
exactly for `e >= 4` (at `e = 4` the margin is 13 per unit cofactor; at `e = 3` it is
negative). So from depth 4 on the row 224 parent `B` is the CHEAPER one. Both parents are
`Bottom` for `TriplingNineStackedThree.rank` (`B % 288 = 244`, `C % 144 = 91`), so by
`ThreeOriginalPrices.rank_bottom` each has rank equal to its own value and the price is
literally `B < C` (`rank_price` below). A `Below` hypothesis at `C` therefore pays for
`Q B = (P B <-> P (9B-1))`, and the landed implication `Q B -> Q C` of the `e >= 4` clause
carries it to the row 303 parent. No tier, weight, charge or `residueRank` enters, and no new
rank or tariff is introduced.

## The family, exactly

Stated in the row's own parameter: `C = 91 + 144 i` with `3 C - 1 = 272 + 432 i = 2^a m`,
`m` odd, so `a` is the parent's own height. The wrapper funds exactly

* every EVEN own height `a = 2 e` with `e >= 4`, so `a = 8, 10, 12, ...`;
* inside each such level, the single cofactor class `3^e m = 19 (mod 32)`.

Since `3^e` is invertible mod 32, that is ONE residue class of `m` mod 32, namely
`m = 19 * (3^e)^{-1} (mod 32)`, which is `19, 17, 27, 9, 3, 1, 11, 25` for
`e = 0, 1, ..., 7 (mod 8)` (`class_mod32`). The class is odd, so it forces the cofactor to be
odd and the own height to be exactly `2 e` (`cofactor_odd`). The forced class of `m` mod 27 is
not a second condition: `272 + 432 i = 2 (mod 27)` for EVERY `i`, so the `4^e n = 2 (mod 27)`
clause of the landed theorem holds automatically on row 303 and never appears as a hypothesis
here. Hence the funded share of each even level `a >= 8` is exactly `1/16`, since 27 and 32 are
coprime and one of the 16 odd classes mod 32 is selected.

At the two shallow depths `e = 2, 3` (own heights 4 and 6) the order of the pair is reversed,
`C < B`, so a `Below` at `C` buys nothing there; that direction is
`ThreeShallowRays.shallow_transfer`, which buys `C` from a `Below` at `B` instead.

Against what row 303 already had at this rank (`ThreeChain303`: own height `a = 50` and every
`a >= 52`; `ThreeCentre303`: `a >= 56`; `ThreeOriginalPrices.q303_original`: `a >= 74`), the
new content is the 21 even own heights `a = 8, 10, ..., 48`, at `1/16` of each level.

Task data: note n-820920b59f (@kolpakovalexander), the funded/unfunded accounting of
n-f9d10a482a. The label identity and both inequalities are already landed in
`TriplingThreeVariableDepth303` (check 848e8f1e); this file adds only the rank reading and the
`Below` premise.
-/

namespace CollatzConjecture.ThreeVariableDepth303Callback

open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeOriginalPrices

-- BEGIN SUBMISSION BODY
/-- The cofactor class mod 32 required at depth `e`, as a function of `e % 8`. -/
private def cls (j : ℕ) : ℕ :=
  if j = 0 then 19 else if j = 1 then 17 else if j = 2 then 27 else if j = 3 then 9
  else if j = 4 then 3 else if j = 5 then 1 else if j = 6 then 11 else 25

/-- **The cofactor condition is one class mod 32.** `3^e` is invertible mod 32 with
`3^8 = 1 (mod 32)`, so `3^e m = 19 (mod 32)` pins `m` mod 32 to a single residue depending
only on `e % 8`: `19, 17, 27, 9, 3, 1, 11, 25` for `e = 0, ..., 7 (mod 8)`. -/
theorem class_mod32 (t j m : ℕ) (hj : j < 8) :
    3 ^ (8 * t + j) * m % 32 = 19 ↔ m % 32 = cls j := by
  have hpow : 3 ^ (8 * t + j) % 32 = 3 ^ j % 32 := by
    rw [pow_add, Nat.mul_mod, pow_mul, Nat.pow_mod]
    norm_num
  have hred : 3 ^ (8 * t + j) * m % 32 = 3 ^ j % 32 * (m % 32) % 32 := by
    rw [Nat.mul_mod, hpow]
  rw [hred]
  interval_cases j <;> norm_num [cls] <;> omega

/-- The required class is odd, so the cofactor is odd and the own height of the row 303
parent is exactly `2 e`. -/
theorem cofactor_odd (e m : ℕ) (h32 : 3 ^ e * m % 32 = 19) : m % 2 = 1 := by
  rcases Nat.even_or_odd m with h | h
  · obtain ⟨k, hk⟩ := h
    obtain ⟨X, hX⟩ : ∃ X, 3 ^ e * k = X := ⟨_, rfl⟩
    rw [hk, show 3 ^ e * (k + k) = 2 * (3 ^ e * k) by ring, hX] at h32
    omega
  · exact Nat.odd_iff.mp h

/-- **The price at the original Three wallet.** From depth 4 on, the row 224 parent
`B = 1 + 3^e m` is strictly cheaper than the row 303 parent `C = (1 + 4^e m)/3`. Both are
`Bottom` for `TriplingNineStackedThree.rank`, so each rank is the parent's own value and the
price is the plain inequality `B < C`. The inequality itself is the landed
`TriplingThreeVariableDepth303.paired_correspondence`, read at the trivial predicate, so no
shortcut-invariance hypothesis is needed. -/
theorem rank_price (e m B C : ℕ) (he : 4 ≤ e) (hm : 0 < m)
    (h32 : 3 ^ e * m % 32 = 19) (h27 : 4 ^ e * m % 27 = 2)
    (hB : B = 1 + 3 ^ e * m) (hC : 3 * C = 1 + 4 ^ e * m) :
    B % 288 = 244 ∧ C % 144 = 91 ∧ B < C ∧ rank B < rank C := by
  obtain ⟨hB288, hC144, -, -, -, -, -, -, -, -, -, hdeep⟩ :=
    TriplingThreeVariableDepth303.paired_correspondence (P := fun _ => True)
      (fun _ => Iff.rfl) e m B C (by omega) hm h32 h27 hB hC
  obtain ⟨hBC, -, -, -⟩ := hdeep he
  refine ⟨hB288, hC144, hBC, ?_⟩
  rw [rank_bottom B (Or.inl hB288), rank_bottom C (Or.inr (Or.inl hC144))]
  exact hBC

/-- **The deep purchase.** For a shortcut-invariant `P`, every depth `e >= 4` and every
`m > 0` with `3^e m = 19 (mod 32)` and `4^e m = 2 (mod 27)`, the row 224 parent
`B = 1 + 3^e m` is strictly cheaper at `TriplingNineStackedThree.rank` than the row 303
parent `C = (1 + 4^e m)/3`, so a `Below` hypothesis at `C` pays for `Q B`, and the landed
paired implication carries it to `Q C`. -/
theorem deep_transfer {P : ℕ → Prop} (hp : ∀ k, P k ↔ P (shortcutStep k))
    (e m B C : ℕ) (he : 4 ≤ e) (hm : 0 < m)
    (h32 : 3 ^ e * m % 32 = 19) (h27 : 4 ^ e * m % 27 = 2)
    (hB : B = 1 + 3 ^ e * m) (hC : 3 * C = 1 + 4 ^ e * m)
    (below : TriplingAgreementBelowWith rank P C) :
    B < C ∧ rank B < rank C ∧ (P B ↔ P (9 * B - 1)) ∧ (P C ↔ P (9 * C - 1)) := by
  obtain ⟨hB288, -, hBpos, -, -, -, -, -, -, -, -, hdeep⟩ :=
    TriplingThreeVariableDepth303.paired_correspondence hp e m B C (by omega) hm h32 h27 hB hC
  obtain ⟨-, -, -, himp⟩ := hdeep he
  obtain ⟨-, -, hBC, hrk⟩ := rank_price e m B C he hm h32 h27 hB hC
  have hQB : P B ↔ P (9 * B - 1) := below B hBpos (by omega) hrk
  exact ⟨hBC, hrk, hQB, himp hQB⟩

/-- **Row 303 callback, in the row's own parameter.** For every `i` whose row 303 parent
`91 + 144 i` has own height exactly `2 e` with `e >= 4`, and whose odd cofactor `m` lies in
the single class `3^e m = 19 (mod 32)`, a `Below` hypothesis at that parent gives its label
identity. The mod 27 clause of the landed theorem is automatic here: `272 + 432 i = 2 (mod 27)`
for every `i`. -/
theorem q303_variable_depth {P : ℕ → Prop} (hp : ∀ k, P k ↔ P (shortcutStep k))
    (i e m : ℕ) (he : 4 ≤ e) (h32 : 3 ^ e * m % 32 = 19)
    (hgt : 272 + 432 * i = 2 ^ (2 * e) * m)
    (below : TriplingAgreementBelowWith rank P (91 + 144 * i)) :
    P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1) := by
  have h4 : (4 : ℕ) ^ e = 2 ^ (2 * e) := by rw [pow_mul]; norm_num
  have hprod : 4 ^ e * m = 272 + 432 * i := by rw [h4, ← hgt]
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.mul_zero] at h32; omega
    · exact h0
  have h27 : 4 ^ e * m % 27 = 2 := by rw [hprod]; omega
  have hC : 3 * (91 + 144 * i) = 1 + 4 ^ e * m := by rw [hprod]; omega
  exact (deep_transfer hp e m (1 + 3 ^ e * m) (91 + 144 * i) he hm h32 h27 rfl hC below).2.2.2

/-- The same callback with the own height spelled out: every EVEN own height `a >= 8` of row
303, at the single cofactor class `3^(a/2) m = 19 (mod 32)`. The cofactor is odd by
`cofactor_odd`, so `a` is the exact own height and not merely a lower bound on it. -/
theorem q303_even_height {P : ℕ → Prop} (hp : ∀ k, P k ↔ P (shortcutStep k))
    (i a m : ℕ) (ha : 8 ≤ a) (hpar : a % 2 = 0) (h32 : 3 ^ (a / 2) * m % 32 = 19)
    (hgt : 272 + 432 * i = 2 ^ a * m)
    (below : TriplingAgreementBelowWith rank P (91 + 144 * i)) :
    P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1) := by
  obtain ⟨e, he⟩ : ∃ e, a = 2 * e := ⟨a / 2, by omega⟩
  have he2 : a / 2 = e := by omega
  rw [he2] at h32
  rw [he] at hgt
  exact q303_variable_depth hp i e m (by omega) h32 hgt below

#print axioms class_mod32
#print axioms cofactor_odd
#print axioms rank_price
#print axioms deep_transfer
#print axioms q303_variable_depth
#print axioms q303_even_height
-- END

end CollatzConjecture.ThreeVariableDepth303Callback
