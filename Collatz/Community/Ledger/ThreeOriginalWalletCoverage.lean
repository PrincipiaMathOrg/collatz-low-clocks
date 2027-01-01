import Collatz.Community.Ledger.ThreeRow224Height20
import Collatz.Community.Ledger.ThreeRow224From22
import Collatz.Community.Ledger.ThreeShallowRays
import Collatz.Community.Ledger.ThreeRow303Height37
import Collatz.Community.Ledger.ThreeRow303Height39
import Collatz.Community.Ledger.ThreeRow303Height42
import Collatz.Community.Ledger.ThreeSplit303A41
import Collatz.Community.Ledger.ThreeSplit303A45
import Collatz.Community.Ledger.ThreeSplit303A46
import Collatz.Community.Ledger.ThreeSplit303A47
import Collatz.Community.Ledger.ThreeSplit303A48
import Collatz.Community.Ledger.ThreeSplit303A49
import Collatz.Community.Ledger.ThreeSplit303A51
import Collatz.Community.Ledger.ThreeChain303
import Collatz.Community.Ledger.ThreeVariableDepth303Callback
import Collatz.Community.Ledger.TriplingOrdinaryOddDepth303
import Collatz.Community.Ledger.ThreeSplit314A38
import Collatz.Community.Ledger.ThreeSplit314A44
import Collatz.Community.Ledger.ThreeSplit314A45
import Collatz.Community.Ledger.ThreeSplit314A46
import Collatz.Community.Ledger.ThreeSplit314A47
import Collatz.Community.Ledger.ThreeSplit314A48
import Collatz.Community.Ledger.ThreeSplit314A50
import Collatz.Community.Ledger.ThreeMeetingChain
import Collatz.Community.Ledger.ThreeCompanion314Transfer

/-! # Three route: original-wallet callback coverage, row by row (consolidation)

This file proves no new mathematics. It only combines landed per-height callbacks at the
ORIGINAL Three rank `TriplingNineStackedThree.rank`, by case splits on the height, and states
for each row exactly which parents are now covered. Every theorem has the form: from shortcut
invariance of `P` and `TriplingAgreementBelowWith rank P B`, conclude the callback
`P B ↔ P (9*B - 1)` for every parent `B` in the stated union of height classes. (The odd-depth
row-303 sub-class is price-free and needs no `Below` premise.)

Coordinates: row 224 `B = 244 + 288 k`, `56 + 72 k = 2^j n`; row 303 `B = 91 + 144 i`,
`272 + 432 i = 2^a n`; row 314 `B = 82 + 288 k`, `46 + 162 k = 2^a n`; `n` odd.

## Covered (as of 2026-12-10 03:30 UTC)

* Row 224 (`q224_original`, `q224_shallow`, `q224_covered`): `j = 20` and every `j ≥ 22`;
  every height on the shallow rays `k ≡ 25 (mod 27)` and `k ≡ 66 (mod 81)`.
* Row 303 (`q303_original`, `q303_even_subclass`, `q303_odd_subclass`, `q303_covered`):
  `a = 37, 39, 41, 42` and every `a ≥ 45`; for even `a ≥ 8` the class `3^(a/2) n ≡ 19 (mod 32)`;
  for odd `a = 2e+1 ≥ 5` the class `3^(e+2) n ≡ 13 (mod 32)` (price-free).
* Row 314 (`q314_original`, `q314_companion`, `q314_covered`): `a = 38` and every `a ≥ 44`; plus the thin
  companion slice `2^64 ∣ 56 + 216 k` (own height 2).

## Residual (NOT covered here; whole heights open at the original wallet)

* Row 224: `j = 3..19` and `j = 21` (only the shallow-ray sub-classes are covered there).
* Row 303: `a = 4..36`, `38`, `40`, `43`, `44` (only the 1/16 sub-classes above).
* Row 314: `a = 1..37` and `a = 39..43` (only the companion slice, at `a = 2`).

So no row is closed as a whole; the residual heights above are exactly what remains for the
callbacks of these three rows at the original rank.

## Credits (all imported theorems are theirs)

* Row 224: `ThreeRow224Height20.q224_height20`, `ThreeRow224From22.q224_from22` (and the
  Height22..27 files under it): @erichou (worker wlow, n-5117fe9187); `ThreeShallowRays`
  `q224_shallow_depth_two/three`: @erichou (worker wshal), on @kolpakovalexander's toolkit.
* Row 303: `ThreeSplit303A41/A45..A49/A51.q303_a*`: @erichou (worker wsplit, n-e73f9e1ed3),
  from wmid's cofactor-split certificates (n-63f5822c4a, n-472938306b);
  `ThreeChain303.q303_chain303`: @erichou (worker wlmid); `ThreeRow303Height37/39/42`
  (`q303_height37/39/42`, kernel-checked covers after wmid/wlow): @DreamingOfClouds
  (39 as credited in n-47bab2c71e; 37/42 same format, see file history);
  `ThreeVariableDepth303Callback.q303_even_height`:
  @erichou (worker wwrap) on @kolpakovalexander's `TriplingThreeVariableDepth303`
  (equivalently @mali's `ThreeVariableDepth303Below`); `TriplingOrdinaryOddDepth303.physical_q`:
  its author as recorded in that file's history.
* Row 314: `ThreeSplit314A44..A48/A50.q314_a*`: @erichou (worker wsplit), from wmid;
  `ThreeSplit314A38.q314_a38`: same split format from wmid's certificates (its lander per history);
  `ThreeMeetingChain.q314_odd/q314_meeting`: @erichou (worker wlmid);
  `ThreeCompanion314Transfer.q314_companion_original`: @mali (transfer graph @erichou
  n-a61ef54aaf; ladders @kolpakovalexander n-c407df3af1; prices @michaelcole).
* Redundant and not imported: `ThreeCentre303` (a ≥ 56), `ThreeCentre314` (a ≥ 57), @erichou.

Consolidation by @mali's worker Bocconotto. No axiom; standard axioms only. -/

namespace CollatzConjecture.ThreeOriginalWalletCoverage
open CollatzConjecture.TriplingNineStackedThree

/-! ## Row 224 -/

/-- Row 224, whole heights: `j = 20` or `j ≥ 22`. -/
theorem q224_original {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k j n : ℕ)
    (hn : n % 2 = 1) (h : 56 + 72*k = 2^j*n) (hj : j = 20 ∨ 22 ≤ j)
    (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  rcases hj with rfl | hj
  · exact ThreeRow224Height20.q224_height20 hp k n hn h below
  · refine ThreeRow224From22.q224_from22 hp k (2^(j-22)*n) ?_ below
    rw [h, ← Nat.mul_assoc, ← pow_add, show 22 + (j - 22) = j by omega]

/-- Row 224, shallow rays (every height): `k ≡ 25 (mod 27)` or `k ≡ 66 (mod 81)`. -/
theorem q224_shallow {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (hk : k % 27 = 25 ∨ k % 81 = 66)
    (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  rcases hk with hk | hk
  · obtain ⟨m, rfl⟩ : ∃ m, k = 25 + 27*m := ⟨k / 27, by omega⟩
    exact ThreeShallowRays.q224_shallow_depth_two hp m below
  · obtain ⟨m, rfl⟩ : ∃ m, k = 66 + 81*m := ⟨k / 81, by omega⟩
    exact ThreeShallowRays.q224_shallow_depth_three hp m below

/-- Row 224, the full covered union. -/
theorem q224_covered {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (hcov : (∃ j n, n % 2 = 1 ∧ 56 + 72*k = 2^j*n ∧ (j = 20 ∨ 22 ≤ j)) ∨
      k % 27 = 25 ∨ k % 81 = 66)
    (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  rcases hcov with ⟨j, n, hn, h, hj⟩ | hk
  · exact q224_original hp k j n hn h hj below
  · exact q224_shallow hp k hk below

/-! ## Row 303 -/

/-- Row 303, whole heights: `a = 37, 39, 41, 42` or `a ≥ 45`. -/
theorem q303_original {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i a n : ℕ)
    (hn : n % 2 = 1) (h : 272 + 432*i = 2^a*n) (ha : a = 37 ∨ a = 39 ∨ a = 41 ∨ a = 42 ∨ 45 ≤ a)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  rcases ha with rfl | rfl | rfl | rfl | ha
  · exact ThreeRow303Height37.q303_height37 hp i n hn h below
  · exact ThreeRow303Height39.q303_height39 hp i n hn h below
  · exact ThreeSplit303A41.q303_a41 hp i n hn h below
  · exact ThreeRow303Height42.q303_height42 hp i n hn h below
  · rcases (show a = 45 ∨ a = 46 ∨ a = 47 ∨ a = 48 ∨ a = 49 ∨ a = 51 ∨ (52 ≤ a ∨ a = 50) by
      omega) with rfl | rfl | rfl | rfl | rfl | rfl | ha'
    · exact ThreeSplit303A45.q303_a45 hp i n hn h below
    · exact ThreeSplit303A46.q303_a46 hp i n hn h below
    · exact ThreeSplit303A47.q303_a47 hp i n hn h below
    · exact ThreeSplit303A48.q303_a48 hp i n hn h below
    · exact ThreeSplit303A49.q303_a49 hp i n hn h below
    · exact ThreeSplit303A51.q303_a51 hp i n hn h below
    · exact ThreeChain303.q303_chain303 hp i a n hn ha' h below

/-- Row 303, even heights `a ≥ 8`, sub-class `3^(a/2) n ≡ 19 (mod 32)`. -/
theorem q303_even_subclass {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i a n : ℕ)
    (ha : 8 ≤ a) (hpar : a % 2 = 0) (h : 272 + 432*i = 2^a*n) (h32 : 3^(a/2)*n % 32 = 19)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) :=
  ThreeVariableDepth303Callback.q303_even_height hp i a n ha hpar h32 h below

/-- Row 303, odd heights `a = 2e+1 ≥ 5`, sub-class `3^(e+2) n ≡ 13 (mod 32)`; price-free. -/
theorem q303_odd_subclass {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i e n : ℕ)
    (he : 2 ≤ e) (h : 272 + 432*i = 2^(2*e+1)*n) (h32 : 3^(e+2)*n % 32 = 13) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mul_zero] at h; omega
    · exact h0
  have ht : 2^(2*e+1)*n % 27 = 2 := by rw [← h]; omega
  have hC : (2^(2*e+1)*n + 1)/3 = 91 + 144*i := by rw [← h]; omega
  have key : P ((2^(2*e+1)*n + 1)/3) ↔ P (9*((2^(2*e+1)*n + 1)/3) - 1) :=
    TriplingOrdinaryOddDepth303.physical_q hp e n he hn h32 ht
  rwa [hC] at key

/-- Row 303, the full covered union. -/
theorem q303_covered {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i : ℕ)
    (hcov : (∃ a n, n % 2 = 1 ∧ 272 + 432*i = 2^a*n ∧ (a = 37 ∨ a = 39 ∨ a = 41 ∨ a = 42 ∨ 45 ≤ a)) ∨
      (∃ a n, 8 ≤ a ∧ a % 2 = 0 ∧ 272 + 432*i = 2^a*n ∧ 3^(a/2)*n % 32 = 19) ∨
      (∃ e n, 2 ≤ e ∧ 272 + 432*i = 2^(2*e+1)*n ∧ 3^(e+2)*n % 32 = 13))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  rcases hcov with ⟨a, n, hn, h, ha⟩ | ⟨a, n, ha, hpar, h, h32⟩ | ⟨e, n, he, h, h32⟩
  · exact q303_original hp i a n hn h ha below
  · exact q303_even_subclass hp i a n ha hpar h h32 below
  · exact q303_odd_subclass hp i e n he h h32

/-! ## Row 314 -/

/-- Row 314, whole heights: `a = 38` or every `a ≥ 44`. -/
theorem q314_original {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k a n : ℕ)
    (hn : n % 2 = 1) (h : 46 + 162*k = 2^a*n) (ha : a = 38 ∨ 44 ≤ a)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  rcases ha with rfl | ha
  · exact ThreeSplit314A38.q314_a38 hp k n hn h below
  rcases (show a = 44 ∨ a = 45 ∨ a = 46 ∨ a = 47 ∨ a = 48 ∨ a = 49 ∨ a = 50 ∨ 51 ≤ a by
    omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ha'
  · exact ThreeSplit314A44.q314_a44 hp k n hn h below
  · exact ThreeSplit314A45.q314_a45 hp k n hn h below
  · exact ThreeSplit314A46.q314_a46 hp k n hn h below
  · exact ThreeSplit314A47.q314_a47 hp k n hn h below
  · exact ThreeSplit314A48.q314_a48 hp k n hn h below
  · exact ThreeMeetingChain.q314_odd hp k 12 n (le_refl _) hn
      (by rw [show 2*12 + 25 = 49 by norm_num]; exact h) below
  · exact ThreeSplit314A50.q314_a50 hp k n hn h below
  · exact ThreeMeetingChain.q314_meeting hp k a n ha' hn h below

/-- Row 314, companion slice: `56 + 216 k = 2^j n` with `j ≥ 64` (own height 2). -/
theorem q314_companion {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k j n : ℕ)
    (hj : 64 ≤ j) (hk : 56 + 216*k = 2^j*n)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) :=
  ThreeCompanion314Transfer.q314_companion_original hp k j n hj hk below

/-- Row 314, the full covered union. -/
theorem q314_covered {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (hcov : (∃ a n, n % 2 = 1 ∧ 46 + 162*k = 2^a*n ∧ (a = 38 ∨ 44 ≤ a)) ∨
      (∃ j n, 64 ≤ j ∧ 56 + 216*k = 2^j*n))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  rcases hcov with ⟨a, n, hn, h, ha⟩ | ⟨j, n, hj, hk⟩
  · exact q314_original hp k a n hn h ha below
  · exact q314_companion hp k j n hj hk below

end CollatzConjecture.ThreeOriginalWalletCoverage
