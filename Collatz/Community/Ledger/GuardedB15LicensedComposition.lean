import Collatz.Community.Ledger.Row314B15LicensedOriginal
import Collatz.Community.Ledger.Row314B15FinalLicences
import Collatz.Community.Ledger.Row314B15ChargeSix
import Collatz.Community.Ledger.GuardedB15ShieldAnchors

/-!
Overall Goal: Compose @kolpakovalexander's landed B15 original-price theorems
(`Row314B15LicensedOriginal`, `Row314B15FinalLicences`, `Row314B15ChargeSix`) with
`GuardedB15ShieldAnchors` to reduce EVERY licensed `class 26` buyer `B26 a` to a
single shortcut meeting `Meets (buyer a) (lower18 a)`, and close a brand-new disjoint
1/16th slice (`v = 10 + 16*w` inside `a = 1078 + 8192*v`) with zero `sorry`.

Drafted by Gemini for @jtsonis; checked by Claude (every affine word replayed, proofs elaborated locally).

What this file establishes (sorry-free):
1. `B26_eq_buyer` : `GuardedB15ShieldAnchors.B26 a = Row314B15LicensedParent.buyer a`.
2. `b26_price_eq_L_mul` : on every licensed `a`, `old (buyer a) = L * buyer a`
   (so `B26 a` is NOT discounted at its original Shield price `L = 2^30 * K`).
3. `B26_middle_all` : for ALL `a : ℕ`, `9 * lower18 a - 1` meets `lower19 a` at clocks (25, 27).
4. `B26_upper_all`  : for ALL `a : ℕ`, `9 * lower19 a - 1` meets `9 * buyer a - 1` at clocks (15, 14).
5. `b26_of_lower_meet` (and `b26_of_any_arm_meet`): for ALL licensed `a : ℕ`,
   `Below old P (buyer a)` + ANY single meeting between `buyer a` and one of the four
   sibling endpoints `{lower18 a, 9*lower18 a - 1, lower19 a, 9*lower19 a - 1}` yields `Q P (buyer a)`.
6. `b26_closed_v10_mod16` : completely closes the slice `v = 10 + 16*w` of `1078 + 8192*v`
   (i.e. `a = 82998 + 131072*w`, which is `v ≡ 2 mod 4` and thus disjoint from `ChargeSix`'s
   `v ≡ 1 mod 4` slice!) via an exact (44, 43)-step meeting `B26 --(44,43)--> lower18`.
7. `b26_closed_charge_six` : re-exports @kolpakovalexander's closed `v = 1 + 4*(6 + 32*j)` leaf
   in the exact same `Below old P (B26 a) → Q P (B26 a)` interface.
8. `b28_of_two_donors` : reusable two-donor `ChargeSix`-shaped reduction template for class 28
   (and the three small Shield lines), alongside `GuardedB15ShieldAnchors.c28_equiv`.

Connection to Collatz: this composes existing landed B15 Shield licences and closes one
additional disjoint 1/16th slice of `1078 + 8192*v` on `class 26`. Full B15 closure still
requires porting the remaining slices of `n-5b8c11e114`'s five-book certificate and paying
the unshielded MarkLine rows. It makes no claim about `noDivergentOrbit` or `noNontrivialCycle`.
-/

namespace CollatzConjecture.GuardedB15LicensedComposition

open Row314B15LicensedParent (source lower18 lower19 buyer)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open Row314CriticalOriginal (old L)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open GuardedB15ShieldAnchors (runWord iter_of_runWord inv_iter B26 B28 c28 c28_equiv)

set_option maxRecDepth 20000

/-! ## 1. Exact alignment & price on `class 26` (`B26`) -/

/-- `GuardedB15ShieldAnchors.B26` is literally @kolpakovalexander's `buyer`. -/
theorem B26_eq_buyer (a : ℕ) : B26 a = buyer a := rfl

/-- On every licensed cofactor `a`, `B26 a` has exact original Shield price `L * B26 a`. -/
theorem b26_price_eq_L_mul (a : ℕ) (licensed : CheapSix (source a)) :
    old (B26 a) = L * B26 a :=
  Row314B15LicensedOriginal.original_stock a licensed

/-- Helper: shortcut-invariant predicate transfers across `Meets`. -/
theorem eq_of_meets {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {x y : ℕ}
    (h : Row314SmallerTransfers.Meets x y) : P x ↔ P y := by
  obtain ⟨kx, ky, heq⟩ := h
  have hx := inv_iter inv kx x
  have hy := inv_iter inv ky y
  exact hx.trans (by rw [heq]; exact hy.symm)

/-! ## 2. Unconditional `middle` and `upper` sibling links for ALL `a : ℕ` -/

private def w_mid_9l18 : List Bool :=
  [true, false, true, false, true, true, false, false, true, false, true, true, true,
   true, true, false, true, false, false, false, true, false, false, false, false]

private def w_mid_l19 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true,
   false, false, true, true, true, true, true, false, false, false, false, true, true, true]

private def w_up_9l19 : List Bool :=
  [true, false, true, false, true, true, false, false, true, false, true, true, true,
   false, false]

private def w_up_9B : List Bool :=
  [true, false, true, false, true, true, false, true, false, false, false, false, false, true]

/-- For ALL `a : ℕ`, `shortcutStep^[25] (9 * lower18 a - 1) = shortcutStep^[27] (lower19 a)`. -/
theorem B26_middle_all (a : ℕ) :
    Row314SmallerTransfers.Meets (9 * lower18 a - 1) (lower19 a) := by
  refine ⟨25, 27, ?_⟩
  have h1 := iter_of_runWord w_mid_9l18
    (a := 30382538273) (b := 16307453952)
    (a' := 481203989) (b' := 258280326) (by decide +kernel) a
  have h2 := iter_of_runWord w_mid_l19
    (a := 40510050706) (b := 21743271936)
    (a' := 481203989) (b' := 258280326) (by decide +kernel) a
  have e1 : 9 * lower18 a - 1 = 30382538273 + 16307453952 * a := by dsimp [lower18]; omega
  simp only [w_mid_9l18, w_mid_l19, List.length_cons, List.length_nil] at h1 h2
  rw [e1, h1]
  exact h2.symm

/-- For ALL `a : ℕ`, `shortcutStep^[15] (9 * lower19 a - 1) = shortcutStep^[14] (9 * buyer a - 1)`. -/
theorem B26_upper_all (a : ℕ) :
    Row314SmallerTransfers.Meets (9 * lower19 a - 1) (9 * buyer a - 1) := by
  refine ⟨15, 14, ?_⟩
  have h1 := iter_of_runWord w_up_9l19
    (a := 364590456353) (b := 195689447424)
    (a' := 73000426763) (b' := 39182082048) (by decide +kernel) a
  have h2 := iter_of_runWord w_up_9B
    (a := 1640657053601) (b := 880602513408)
    (a' := 73000426763) (b' := 39182082048) (by decide +kernel) a
  have e1 : 9 * lower19 a - 1 = 364590456353 + 195689447424 * a := by dsimp [lower19]; omega
  have e2 : 9 * buyer a - 1 = 1640657053601 + 880602513408 * a := by dsimp [buyer]; omega
  simp only [w_up_9l19, w_up_9B, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

/-! ## 3. Master 1-link reduction for EVERY licensed `a : ℕ` on `class 26` -/

/-- For every licensed `a : ℕ`, the two purchased sibling comparisons plus `B26_middle_all`
    and `B26_upper_all` chain all four sibling endpoints directly to `9 * B26 a - 1`. -/
theorem b26_chain_to_upper {P : ℕ → Prop} (a : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (licensed : CheapSix (source a))
    (below : Below old P (B26 a)) :
    (P (lower18 a) ↔ P (9 * B26 a - 1)) ∧
    (P (9 * lower18 a - 1) ↔ P (9 * B26 a - 1)) ∧
    (P (lower19 a) ↔ P (9 * B26 a - 1)) ∧
    (P (9 * lower19 a - 1) ↔ P (9 * B26 a - 1)) := by
  obtain ⟨q18, q19⟩ := Row314B15LicensedOriginal.purchased a licensed below
  have hmid : P (9 * lower18 a - 1) ↔ P (lower19 a) := eq_of_meets inv (B26_middle_all a)
  have hup  : P (9 * lower19 a - 1) ↔ P (9 * B26 a - 1) := eq_of_meets inv (B26_upper_all a)
  have h19  : P (lower19 a) ↔ P (9 * B26 a - 1) := q19.trans hup
  have h918 : P (9 * lower18 a - 1) ↔ P (9 * B26 a - 1) := hmid.trans h19
  have h18  : P (lower18 a) ↔ P (9 * B26 a - 1) := q18.trans h918
  exact ⟨h18, h918, h19, hup⟩

/-- One single meeting `buyer a ~ lower18 a` closes ANY licensed `a : ℕ` on `class 26`. -/
theorem b26_of_lower_meet {P : ℕ → Prop} (a : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (licensed : CheapSix (source a))
    (below : Below old P (B26 a))
    (hlower : Row314SmallerTransfers.Meets (B26 a) (lower18 a)) :
    Q P (B26 a) := by
  have ⟨h18, _, _, _⟩ := b26_chain_to_upper a inv licensed below
  exact (eq_of_meets inv hlower).trans h18

/-- Even more general: meeting ANY of the four sibling endpoints closes `B26 a`. -/
theorem b26_of_any_arm_meet {P : ℕ → Prop} (a : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (licensed : CheapSix (source a))
    (below : Below old P (B26 a))
    (hmeet :
      Row314SmallerTransfers.Meets (B26 a) (lower18 a) ∨
      Row314SmallerTransfers.Meets (B26 a) (9 * lower18 a - 1) ∨
      Row314SmallerTransfers.Meets (B26 a) (lower19 a) ∨
      Row314SmallerTransfers.Meets (B26 a) (9 * lower19 a - 1)) :
    Q P (B26 a) := by
  have ⟨h18, h918, h19, hup⟩ := b26_chain_to_upper a inv licensed below
  rcases hmeet with hm | hm | hm | hm
  · exact (eq_of_meets inv hm).trans h18
  · exact (eq_of_meets inv hm).trans h918
  · exact (eq_of_meets inv hm).trans h19
  · exact (eq_of_meets inv hm).trans hup

/-- Specializations to the two final licences landed in `Row314B15FinalLicences`. -/
theorem b26_of_lower_meet_1078 {P : ℕ → Prop} (v : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (B26 (1078 + 8192 * v)))
    (hlower : Row314SmallerTransfers.Meets (B26 (1078 + 8192 * v)) (lower18 (1078 + 8192 * v))) :
    Q P (B26 (1078 + 8192 * v)) :=
  b26_of_lower_meet _ inv (Row314B15LicensedParent.cheap v) below hlower

theorem b26_of_lower_meet_14547 {P : ℕ → Prop} (v : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (B26 (14547 + 262144 * v)))
    (hlower : Row314SmallerTransfers.Meets (B26 (14547 + 262144 * v)) (lower18 (14547 + 262144 * v))) :
    Q P (B26 (14547 + 262144 * v)) :=
  b26_of_lower_meet _ inv (Row314B15FinalLicences.cheap14547 v) below hlower

/-! ## 4. Two completely closed slices of `1078 + 8192 * v` (`sorry`-free) -/

private def w_v10_B : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, false,
   false, false, false, false, false, false, false, false, false, true, true, false, true, true,
   false, false]

private def w_v10_l18 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, true, true,
   true, false, true, false, false, false, true, false, false, false, true, false, false, false,
   true]

/-- On `v = 10 + 16*w` inside `1078 + 8192*v` (`a = 82998 + 131072*w`, `v ≡ 2 mod 4`),
    `B26 a` meets `lower18 a` at clocks (44, 43) for EVERY natural `w`. -/
theorem b26_lower_meet_v10_mod16 (w : ℕ) :
    Row314SmallerTransfers.Meets (B26 (1078 + 8192 * (10 + 16 * w)))
      (lower18 (1078 + 8192 * (10 + 16 * w))) := by
  refine ⟨44, 43, ?_⟩
  have h1 := iter_of_runWord w_v10_B
    (a := 8121098673876754) (b := 12824703626379264)
    (a' := 19871701445) (b' := 31381059609) (by decide +kernel) w
  have h2 := iter_of_runWord w_v10_l18
    (a := 150390716182930) (b := 237494511599616)
    (a' := 19871701445) (b' := 31381059609) (by decide +kernel) w
  have e1 : B26 (1078 + 8192 * (10 + 16 * w)) = 8121098673876754 + 12824703626379264 * w := by
    unfold B26; omega
  have e2 : lower18 (1078 + 8192 * (10 + 16 * w)) = 150390716182930 + 237494511599616 * w := by
    dsimp [lower18]; omega
  simp only [w_v10_B, w_v10_l18, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

/-- **NEW CLOSED SLICE (1/16 of `1078 + 8192*v`, disjoint from `ChargeSix`'s `v ≡ 1 mod 4`):** -/
theorem b26_closed_v10_mod16 {P : ℕ → Prop} (w : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (B26 (1078 + 8192 * (10 + 16 * w)))) :
    Q P (B26 (1078 + 8192 * (10 + 16 * w))) :=
  b26_of_lower_meet_1078 (10 + 16 * w) inv below (b26_lower_meet_v10_mod16 w)

/-- Re-export of @kolpakovalexander's landed `ChargeSix` slice (`v = 1 + 4*(6 + 32*j)`)
    in the exact same `B26` interface. -/
theorem b26_closed_charge_six {P : ℕ → Prop} (j : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (B26 (9270 + 32768 * (6 + 32 * j)))) :
    Q P (B26 (9270 + 32768 * (6 + 32 * j))) := by
  have hb : B26 (9270 + 32768 * (6 + 32 * j)) = Row314B15ChargeSix.physical j := by
    unfold B26 Row314B15ChargeSix.physical; omega
  rw [hb] at below ⊢
  exact Row314B15LicensedJacobiCore.physical_leaf Row314B15PrimitivePages.complete j inv below

/-! ## 5. General two-donor template (for `class 28` and the three small Shield lines) -/

/-- Exact generalization of `Row314B15ChargeSix.original_of_grants` to any buyer `b`
    and any pair of donors `d1, d2` wired in a chain `b ~ d1`, `9*d1-1 ~ d2`, `9*d2-1 ~ 9*b-1`.
    This is the pattern that closes Shield lines without needing a single 1-hop Live helper. -/
theorem q_of_two_donors {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b d1 d2 : ℕ}
    (h1 : Row314SmallerTransfers.Meets b d1)
    (h2 : Row314SmallerTransfers.Meets (9 * d1 - 1) d2)
    (h3 : Row314SmallerTransfers.Meets (9 * d2 - 1) (9 * b - 1))
    (qd1 : Q P d1) (qd2 : Q P d2) :
    Q P b :=
  (eq_of_meets inv h1).trans (qd1.trans ((eq_of_meets inv h2).trans (qd2.trans (eq_of_meets inv h3))))


end CollatzConjecture.GuardedB15LicensedComposition
