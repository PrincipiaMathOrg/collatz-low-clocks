import Collatz.Community.Ledger.Row314LinkCoalescence
import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.Row314CompSixCuts

/-!
# Coalescence-Link Rank Purchases & Other-Half Cylinders (`Row314LinkCoalescenceRank`)

Connects the shortcut coalescence identities of `Row314LinkCoalescence` (`9c = 16B + 2`)
to `Row314CommonRank.Paid` at any rank of the shape `ThreeRow314Price.weight L price ceiling`:
1. Proves unconditional `Live` membership for the caller family `c = 658 + 4608 * v` and the
   companion-five helper family `B = 15922 + 20736 * k` (`v = 6 + 8 * k`), plus guarded `Live`
   for the companion-six helper family `B = 5554 + 41472 * k` (`v = 2 + 16 * k`).
2. Extends `Row314LinkCoalescence.coalesce` to explicit fastest `3^a * u = 4 * q + 1` equal-clock
   coalescence cylinders (`q ≡ 46 mod 64` at clock `a + 8`, `q ≡ 30, 59 mod 128` at clock `a + 9`,
   and `q ≡ 118, 190, 219 mod 256` at clock `a + 10`) alongside `coalesce_link_other_half`.
3. Provides bidirectional `Row314CommonRank.Paid` theorems at `ThreeRow314Price.weight`:
   - `paid_h1_of_link`: pays even-`h` caller `h = 98 + 128 * k` (`c = 28306 + 36864 * k`) via
     companion-five helper `B = 15922 + 20736 * k` whenever `price B * B < price c * c`
     (in particular, `price B ≤ price c` with `0 < price c`).
   - `paid_compFive_of_link` and `paid_compFive_of_link_fees`: pays companion-five caller
     `h = 55 + 72 * k` (`B = 15922 + 20736 * k`) via even-`h` helper `c = 28306 + 36864 * k`
     whenever `price c ≤ 2^60` and `2^65 ≤ price B` (since `c < 2 * B`).
   - `paid_compSix_of_link`: pays companion-six caller `h = 19 + 144 * k` via `c = 9874 + 73728 * k`.
4. Proves `link_caller_avoids_six_even` (`k % 2 = 0` avoids `Six` and `special`) and refines
   `Row314CompSixCuts.open_steps_iff_two` cleanly (`open_steps_iff_two_not_linked`).
-/

namespace CollatzConjecture.Row314LinkCoalescenceRank

open TowerJumpIsCollatz
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314CommonRank (parent Guard Below Paid)
open Row314SmallerTransfers (Meets)
open Row314CompSixCuts (Six TwoClasses open_steps_iff_two)
open Row314LinkCoalescence (link prefix_arms pow_ladder coalesce coalesce_link meets_link)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

private theorem guard_two {h : ℕ} (family : h % 2 = 0 ∨ h % 8 = 7) : Guard h := by
  rintro (own | comp | ⟨g, w, e, _⟩)
  · norm_num at own; omega
  · norm_num at comp; omega
  · have dvd : (4194304 : ℕ) ∣ 4 ^ (g + 11) * w := by
      apply dvd_mul_of_dvd_left _ w
      change (4 : ℕ) ^ 11 ∣ 4 ^ (g + 11)
      exact Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨z, hz⟩ := dvd
    rw [hz] at e
    unfold Row314SeedContraction.parent at e
    omega

private theorem live_of_guard {h : ℕ} (guard : Guard h) : Live (parent h) :=
  ⟨Or.inr (Or.inr ⟨h, rfl, guard⟩), Or.inr (by unfold parent; omega)⟩

theorem live_link_caller (v : ℕ) : Live (658 + 4608 * v) := by
  have eq : 658 + 4608 * v = parent (2 + 16 * v) := by unfold parent; omega
  rw [eq]
  exact live_of_guard (guard_two (Or.inl (by omega)))

theorem live_link_helper_compFive (k : ℕ) : Live (15922 + 20736 * k) := by
  have eq : 15922 + 20736 * k = parent (55 + 72 * k) := by unfold parent; omega
  rw [eq]
  exact live_of_guard (guard_two (Or.inr (by omega)))

theorem live_link_helper_compSix_of_guard {k : ℕ} (hg : Guard (19 + 144 * k)) :
    Live (5554 + 41472 * k) := by
  have eq : 5554 + 41472 * k = parent (19 + 144 * k) := by unfold parent; omega
  rw [eq]
  exact live_of_guard hg

/-! ## 1. Other-half (`3^a * u = 4 * q + 1`) equal-clock coalescence cylinders -/

theorem prefix_one_mod_four (a u q : ℕ) (hu : u % 2 = 1) (h3 : 3 ^ a * u = 4 * q + 1) :
    shortcutStep^[a + 2] (3 * (2 ^ a * u - 1) + 2) = 9 * q + 2 ∧
    shortcutStep^[a + 2] (2 ^ a * u - 1) = q := by
  have hpos : 0 < 2 ^ a * u := Nat.mul_pos (pow_pos (by decide) a) (by omega)
  have hpow : 3 * (2 ^ a * u - 1) + 2 = 2 ^ a * (3 * u) - 1 := by
    have hmul : 2 ^ a * (3 * u) = 3 * (2 ^ a * u) := by ring
    omega
  have hl1 : shortcutStep^[a] (3 * (2 ^ a * u - 1) + 2) = 12 * q + 2 := by
    rw [hpow, pow_ladder a (3 * u) (by omega)]
    have hmul : 3 ^ a * (3 * u) = 3 * (3 ^ a * u) := by ring
    rw [hmul, h3]
    omega
  have hl2 : shortcutStep^[a] (2 ^ a * u - 1) = 4 * q := by
    rw [pow_ladder a u (by omega), h3]
    omega
  have split2 : ∀ y, shortcutStep^[a + 2] y = shortcutStep (shortcutStep (shortcutStep^[a] y)) :=
    fun y => by rw [show a + 2 = 1 + (1 + a) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply]; simp only [Function.iterate_one]
  refine ⟨?_, ?_⟩
  · rw [split2, hl1]
    have e0 : shortcutStep (12 * q + 2) = 6 * q + 1 := by rw [ss_even _ (by omega)]; omega
    have e1 : shortcutStep (6 * q + 1) = 9 * q + 2 := by rw [ss_odd _ (by omega)]; omega
    rw [e0, e1]
  · rw [split2, hl2]
    have e0 : shortcutStep (4 * q) = 2 * q := by rw [ss_even _ (by omega)]; omega
    have e1 : shortcutStep (2 * q) = q := by rw [ss_even _ (by omega)]; omega
    rw [e0, e1]

theorem tail_q46_mod64 (z : ℕ) :
    shortcutStep^[6] (9 * (46 + 64 * z) + 2) = shortcutStep^[6] (46 + 64 * z) := by
  have a0 : shortcutStep (416 + 576 * z) = 208 + 288 * z := by rw [ss_even _ (by omega)]; omega
  have a1 : shortcutStep (208 + 288 * z) = 104 + 144 * z := by rw [ss_even _ (by omega)]; omega
  have a2 : shortcutStep (104 + 144 * z) = 52 + 72 * z := by rw [ss_even _ (by omega)]; omega
  have a3 : shortcutStep (52 + 72 * z) = 26 + 36 * z := by rw [ss_even _ (by omega)]; omega
  have a4 : shortcutStep (26 + 36 * z) = 13 + 18 * z := by rw [ss_even _ (by omega)]; omega
  have a5 : shortcutStep (13 + 18 * z) = 20 + 27 * z := by rw [ss_odd _ (by omega)]; omega
  have b0 : shortcutStep (46 + 64 * z) = 23 + 32 * z := by rw [ss_even _ (by omega)]; omega
  have b1 : shortcutStep (23 + 32 * z) = 35 + 48 * z := by rw [ss_odd _ (by omega)]; omega
  have b2 : shortcutStep (35 + 48 * z) = 53 + 72 * z := by rw [ss_odd _ (by omega)]; omega
  have b3 : shortcutStep (53 + 72 * z) = 80 + 108 * z := by rw [ss_odd _ (by omega)]; omega
  have b4 : shortcutStep (80 + 108 * z) = 40 + 54 * z := by rw [ss_even _ (by omega)]; omega
  have b5 : shortcutStep (40 + 54 * z) = 20 + 27 * z := by rw [ss_even _ (by omega)]; omega
  rw [show 9 * (46 + 64 * z) + 2 = 416 + 576 * z by omega]
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (416 + 576 * z)))))) =
    shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (46 + 64 * z))))))
  rw [a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5]

theorem tail_q30_mod128 (z : ℕ) :
    shortcutStep^[7] (9 * (30 + 128 * z) + 2) = shortcutStep^[7] (30 + 128 * z) := by
  have a0 : shortcutStep (272 + 1152 * z) = 136 + 576 * z := by rw [ss_even _ (by omega)]; omega
  have a1 : shortcutStep (136 + 576 * z) = 68 + 288 * z := by rw [ss_even _ (by omega)]; omega
  have a2 : shortcutStep (68 + 288 * z) = 34 + 144 * z := by rw [ss_even _ (by omega)]; omega
  have a3 : shortcutStep (34 + 144 * z) = 17 + 72 * z := by rw [ss_even _ (by omega)]; omega
  have a4 : shortcutStep (17 + 72 * z) = 26 + 108 * z := by rw [ss_odd _ (by omega)]; omega
  have a5 : shortcutStep (26 + 108 * z) = 13 + 54 * z := by rw [ss_even _ (by omega)]; omega
  have a6 : shortcutStep (13 + 54 * z) = 20 + 81 * z := by rw [ss_odd _ (by omega)]; omega
  have b0 : shortcutStep (30 + 128 * z) = 15 + 64 * z := by rw [ss_even _ (by omega)]; omega
  have b1 : shortcutStep (15 + 64 * z) = 23 + 96 * z := by rw [ss_odd _ (by omega)]; omega
  have b2 : shortcutStep (23 + 96 * z) = 35 + 144 * z := by rw [ss_odd _ (by omega)]; omega
  have b3 : shortcutStep (35 + 144 * z) = 53 + 216 * z := by rw [ss_odd _ (by omega)]; omega
  have b4 : shortcutStep (53 + 216 * z) = 80 + 324 * z := by rw [ss_odd _ (by omega)]; omega
  have b5 : shortcutStep (80 + 324 * z) = 40 + 162 * z := by rw [ss_even _ (by omega)]; omega
  have b6 : shortcutStep (40 + 162 * z) = 20 + 81 * z := by rw [ss_even _ (by omega)]; omega
  rw [show 9 * (30 + 128 * z) + 2 = 272 + 1152 * z by omega]
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (272 + 1152 * z))))))) =
    shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (30 + 128 * z)))))))
  rw [a0, a1, a2, a3, a4, a5, a6, b0, b1, b2, b3, b4, b5, b6]

theorem tail_q59_mod128 (z : ℕ) :
    shortcutStep^[7] (9 * (59 + 128 * z) + 2) = shortcutStep^[7] (59 + 128 * z) := by
  have a0 : shortcutStep (533 + 1152 * z) = 800 + 1728 * z := by rw [ss_odd _ (by omega)]; omega
  have a1 : shortcutStep (800 + 1728 * z) = 400 + 864 * z := by rw [ss_even _ (by omega)]; omega
  have a2 : shortcutStep (400 + 864 * z) = 200 + 432 * z := by rw [ss_even _ (by omega)]; omega
  have a3 : shortcutStep (200 + 432 * z) = 100 + 216 * z := by rw [ss_even _ (by omega)]; omega
  have a4 : shortcutStep (100 + 216 * z) = 50 + 108 * z := by rw [ss_even _ (by omega)]; omega
  have a5 : shortcutStep (50 + 108 * z) = 25 + 54 * z := by rw [ss_even _ (by omega)]; omega
  have a6 : shortcutStep (25 + 54 * z) = 38 + 81 * z := by rw [ss_odd _ (by omega)]; omega
  have b0 : shortcutStep (59 + 128 * z) = 89 + 192 * z := by rw [ss_odd _ (by omega)]; omega
  have b1 : shortcutStep (89 + 192 * z) = 134 + 288 * z := by rw [ss_odd _ (by omega)]; omega
  have b2 : shortcutStep (134 + 288 * z) = 67 + 144 * z := by rw [ss_even _ (by omega)]; omega
  have b3 : shortcutStep (67 + 144 * z) = 101 + 216 * z := by rw [ss_odd _ (by omega)]; omega
  have b4 : shortcutStep (101 + 216 * z) = 152 + 324 * z := by rw [ss_odd _ (by omega)]; omega
  have b5 : shortcutStep (152 + 324 * z) = 76 + 162 * z := by rw [ss_even _ (by omega)]; omega
  have b6 : shortcutStep (76 + 162 * z) = 38 + 81 * z := by rw [ss_even _ (by omega)]; omega
  rw [show 9 * (59 + 128 * z) + 2 = 533 + 1152 * z by omega]
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (533 + 1152 * z))))))) =
    shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (59 + 128 * z)))))))
  rw [a0, a1, a2, a3, a4, a5, a6, b0, b1, b2, b3, b4, b5, b6]

theorem tail_q118_mod256 (z : ℕ) :
    shortcutStep^[8] (9 * (118 + 256 * z) + 2) = shortcutStep^[8] (118 + 256 * z) := by
  have a0 : shortcutStep (1064 + 2304 * z) = 532 + 1152 * z := by rw [ss_even _ (by omega)]; omega
  have a1 : shortcutStep (532 + 1152 * z) = 266 + 576 * z := by rw [ss_even _ (by omega)]; omega
  have a2 : shortcutStep (266 + 576 * z) = 133 + 288 * z := by rw [ss_even _ (by omega)]; omega
  have a3 : shortcutStep (133 + 288 * z) = 200 + 432 * z := by rw [ss_odd _ (by omega)]; omega
  have a4 : shortcutStep (200 + 432 * z) = 100 + 216 * z := by rw [ss_even _ (by omega)]; omega
  have a5 : shortcutStep (100 + 216 * z) = 50 + 108 * z := by rw [ss_even _ (by omega)]; omega
  have a6 : shortcutStep (50 + 108 * z) = 25 + 54 * z := by rw [ss_even _ (by omega)]; omega
  have a7 : shortcutStep (25 + 54 * z) = 38 + 81 * z := by rw [ss_odd _ (by omega)]; omega
  have b0 : shortcutStep (118 + 256 * z) = 59 + 128 * z := by rw [ss_even _ (by omega)]; omega
  have b1 : shortcutStep (59 + 128 * z) = 89 + 192 * z := by rw [ss_odd _ (by omega)]; omega
  have b2 : shortcutStep (89 + 192 * z) = 134 + 288 * z := by rw [ss_odd _ (by omega)]; omega
  have b3 : shortcutStep (134 + 288 * z) = 67 + 144 * z := by rw [ss_even _ (by omega)]; omega
  have b4 : shortcutStep (67 + 144 * z) = 101 + 216 * z := by rw [ss_odd _ (by omega)]; omega
  have b5 : shortcutStep (101 + 216 * z) = 152 + 324 * z := by rw [ss_odd _ (by omega)]; omega
  have b6 : shortcutStep (152 + 324 * z) = 76 + 162 * z := by rw [ss_even _ (by omega)]; omega
  have b7 : shortcutStep (76 + 162 * z) = 38 + 81 * z := by rw [ss_even _ (by omega)]; omega
  rw [show 9 * (118 + 256 * z) + 2 = 1064 + 2304 * z by omega]
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (1064 + 2304 * z)))))))) =
    shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (118 + 256 * z))))))))
  rw [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7]

theorem tail_q190_mod256 (z : ℕ) :
    shortcutStep^[8] (9 * (190 + 256 * z) + 2) = shortcutStep^[8] (190 + 256 * z) := by
  have a0 : shortcutStep (1712 + 2304 * z) = 856 + 1152 * z := by rw [ss_even _ (by omega)]; omega
  have a1 : shortcutStep (856 + 1152 * z) = 428 + 576 * z := by rw [ss_even _ (by omega)]; omega
  have a2 : shortcutStep (428 + 576 * z) = 214 + 288 * z := by rw [ss_even _ (by omega)]; omega
  have a3 : shortcutStep (214 + 288 * z) = 107 + 144 * z := by rw [ss_even _ (by omega)]; omega
  have a4 : shortcutStep (107 + 144 * z) = 161 + 216 * z := by rw [ss_odd _ (by omega)]; omega
  have a5 : shortcutStep (161 + 216 * z) = 242 + 324 * z := by rw [ss_odd _ (by omega)]; omega
  have a6 : shortcutStep (242 + 324 * z) = 121 + 162 * z := by rw [ss_even _ (by omega)]; omega
  have a7 : shortcutStep (121 + 162 * z) = 182 + 243 * z := by rw [ss_odd _ (by omega)]; omega
  have b0 : shortcutStep (190 + 256 * z) = 95 + 128 * z := by rw [ss_even _ (by omega)]; omega
  have b1 : shortcutStep (95 + 128 * z) = 143 + 192 * z := by rw [ss_odd _ (by omega)]; omega
  have b2 : shortcutStep (143 + 192 * z) = 215 + 288 * z := by rw [ss_odd _ (by omega)]; omega
  have b3 : shortcutStep (215 + 288 * z) = 323 + 432 * z := by rw [ss_odd _ (by omega)]; omega
  have b4 : shortcutStep (323 + 432 * z) = 485 + 648 * z := by rw [ss_odd _ (by omega)]; omega
  have b5 : shortcutStep (485 + 648 * z) = 728 + 972 * z := by rw [ss_odd _ (by omega)]; omega
  have b6 : shortcutStep (728 + 972 * z) = 364 + 486 * z := by rw [ss_even _ (by omega)]; omega
  have b7 : shortcutStep (364 + 486 * z) = 182 + 243 * z := by rw [ss_even _ (by omega)]; omega
  rw [show 9 * (190 + 256 * z) + 2 = 1712 + 2304 * z by omega]
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (1712 + 2304 * z)))))))) =
    shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (190 + 256 * z))))))))
  rw [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7]

theorem tail_q219_mod256 (z : ℕ) :
    shortcutStep^[8] (9 * (219 + 256 * z) + 2) = shortcutStep^[8] (219 + 256 * z) := by
  have a0 : shortcutStep (1973 + 2304 * z) = 2960 + 3456 * z := by rw [ss_odd _ (by omega)]; omega
  have a1 : shortcutStep (2960 + 3456 * z) = 1480 + 1728 * z := by rw [ss_even _ (by omega)]; omega
  have a2 : shortcutStep (1480 + 1728 * z) = 740 + 864 * z := by rw [ss_even _ (by omega)]; omega
  have a3 : shortcutStep (740 + 864 * z) = 370 + 432 * z := by rw [ss_even _ (by omega)]; omega
  have a4 : shortcutStep (370 + 432 * z) = 185 + 216 * z := by rw [ss_even _ (by omega)]; omega
  have a5 : shortcutStep (185 + 216 * z) = 278 + 324 * z := by rw [ss_odd _ (by omega)]; omega
  have a6 : shortcutStep (278 + 324 * z) = 139 + 162 * z := by rw [ss_even _ (by omega)]; omega
  have a7 : shortcutStep (139 + 162 * z) = 209 + 243 * z := by rw [ss_odd _ (by omega)]; omega
  have b0 : shortcutStep (219 + 256 * z) = 329 + 384 * z := by rw [ss_odd _ (by omega)]; omega
  have b1 : shortcutStep (329 + 384 * z) = 494 + 576 * z := by rw [ss_odd _ (by omega)]; omega
  have b2 : shortcutStep (494 + 576 * z) = 247 + 288 * z := by rw [ss_even _ (by omega)]; omega
  have b3 : shortcutStep (247 + 288 * z) = 371 + 432 * z := by rw [ss_odd _ (by omega)]; omega
  have b4 : shortcutStep (371 + 432 * z) = 557 + 648 * z := by rw [ss_odd _ (by omega)]; omega
  have b5 : shortcutStep (557 + 648 * z) = 836 + 972 * z := by rw [ss_odd _ (by omega)]; omega
  have b6 : shortcutStep (836 + 972 * z) = 418 + 486 * z := by rw [ss_even _ (by omega)]; omega
  have b7 : shortcutStep (418 + 486 * z) = 209 + 243 * z := by rw [ss_even _ (by omega)]; omega
  rw [show 9 * (219 + 256 * z) + 2 = 1973 + 2304 * z by omega]
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (1973 + 2304 * z)))))))) =
    shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (219 + 256 * z))))))))
  rw [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7]

theorem coalesce_other_half (a u q k : ℕ) (hu : u % 2 = 1) (h3 : 3 ^ a * u = 4 * q + 1)
    (htail : shortcutStep^[k] (9 * q + 2) = shortcutStep^[k] q) :
    shortcutStep^[a + k + 2] (3 * (2 ^ a * u - 1) + 2) =
      shortcutStep^[a + k + 2] (2 ^ a * u - 1) := by
  obtain ⟨e1, e2⟩ := prefix_one_mod_four a u q hu h3
  have hsplit : ∀ y, shortcutStep^[a + k + 2] y = shortcutStep^[k] (shortcutStep^[a + 2] y) :=
    fun y => by rw [show a + k + 2 = k + (a + 2) by omega, Function.iterate_add_apply]
  rw [hsplit, hsplit, e1, e2, htail]

theorem meets_link_other_half (a u s v q k : ℕ) (hu : u % 2 = 1) (h3 : 3 ^ a * u = 4 * q + 1)
    (hs : 1797 + 2187 * s = 2 ^ a * u) (hv : 4 * s + 2 = 9 * v)
    (htail : shortcutStep^[k] (9 * q + 2) = shortcutStep^[k] q) :
    Meets (658 + 4608 * v) (370 + 2592 * v) ∧
    Meets (9 * (658 + 4608 * v) - 1) (9 * (370 + 2592 * v) - 1) := by
  obtain ⟨-, -, -, -, l8, l4, lu⟩ := link v
  refine ⟨⟨8, 4, by rw [l8, l4]⟩, ?_⟩
  have hB : 946 + 1152 * s = 370 + 2592 * v := by omega
  obtain ⟨p1, p2⟩ := prefix_arms s
  have hpref : shortcutStep^[a + k + 9] (9 * (946 + 1152 * s) - 1) =
      shortcutStep^[a + k + 9] (9 * (946 + 1152 * s) + 1) := by
    have hsplit : ∀ y, shortcutStep^[a + k + 9] y = shortcutStep^[a + k + 2] (shortcutStep^[7] y) :=
      fun y => by rw [show a + k + 9 = (a + k + 2) + 7 by omega, Function.iterate_add_apply]
    rw [hsplit, hsplit, p1, p2, show 1796 + 2187 * s = 2 ^ a * u - 1 by omega]
    exact (coalesce_other_half a u q k hu h3 htail).symm
  rw [hB] at hpref
  have hsplit4 : ∀ y, shortcutStep^[a + k + 13] y = shortcutStep^[a + k + 9] (shortcutStep^[4] y) :=
    fun y => by rw [show a + k + 13 = (a + k + 9) + 4 by omega, Function.iterate_add_apply]
  refine ⟨a + k + 13, a + k + 9, ?_⟩
  rw [hsplit4, lu]
  exact hpref.symm

/-! ## 2. Bidirectional `Row314CommonRank.Paid` theorems at `ThreeRow314Price.weight` -/

theorem paid_h1_of_link {L ceiling : ℕ} {price : ℕ → ℕ} {k : ℕ}
    (ord : price (15922 + 20736 * k) * (15922 + 20736 * k) < price (28306 + 36864 * k) * (28306 + 36864 * k))
    (uMeet : Meets (9 * (28306 + 36864 * k) - 1) (9 * (15922 + 20736 * k) - 1)) :
    Paid (ThreeRow314Price.weight L price ceiling) (98 + 128 * k) := by
  have hc : 28306 + 36864 * k = parent (98 + 128 * k) := by unfold parent; omega
  have hB : 15922 + 20736 * k = 370 + 2592 * (6 + 8 * k) := by omega
  have hc' : 28306 + 36864 * k = 658 + 4608 * (6 + 8 * k) := by omega
  obtain ⟨-, -, -, -, l8, l4, -⟩ := link (6 + 8 * k)
  have lMeet : Meets (parent (98 + 128 * k)) (15922 + 20736 * k) := by
    rw [← hc, hc', hB]
    exact ⟨8, 4, by rw [l8, l4]⟩
  have wLt : ThreeRow314Price.weight L price ceiling (15922 + 20736 * k) <
      ThreeRow314Price.weight L price ceiling (parent (98 + 128 * k)) := by
    rw [← hc, ThreeRow314Price.at_open314 (live_link_helper_compFive k) (by omega),
      ThreeRow314Price.at_open314 (by rw [hc']; exact live_link_caller _) (by omega)]
    exact ord
  rw [hc] at uMeet
  exact Or.inr (Or.inr (Or.inl ⟨15922 + 20736 * k, by omega, by omega, wLt, lMeet, uMeet⟩))

theorem paid_h1_of_link_fees {L ceiling : ℕ} {price : ℕ → ℕ} {k : ℕ}
    (hp : price (15922 + 20736 * k) ≤ price (28306 + 36864 * k))
    (hpos : 0 < price (28306 + 36864 * k))
    (uMeet : Meets (9 * (28306 + 36864 * k) - 1) (9 * (15922 + 20736 * k) - 1)) :
    Paid (ThreeRow314Price.weight L price ceiling) (98 + 128 * k) :=
  paid_h1_of_link
    ((Nat.mul_le_mul_right _ hp).trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) hpos)) uMeet

theorem paid_compFive_of_link {L ceiling : ℕ} {price : ℕ → ℕ} {k : ℕ}
    (ord : price (28306 + 36864 * k) * (28306 + 36864 * k) < price (15922 + 20736 * k) * (15922 + 20736 * k))
    (uMeet : Meets (9 * (28306 + 36864 * k) - 1) (9 * (15922 + 20736 * k) - 1)) :
    Paid (ThreeRow314Price.weight L price ceiling) (55 + 72 * k) := by
  have hB : 15922 + 20736 * k = parent (55 + 72 * k) := by unfold parent; omega
  have hB' : 15922 + 20736 * k = 370 + 2592 * (6 + 8 * k) := by omega
  have hc : 28306 + 36864 * k = 658 + 4608 * (6 + 8 * k) := by omega
  obtain ⟨-, -, -, -, l8, l4, -⟩ := link (6 + 8 * k)
  have lMeet : Meets (parent (55 + 72 * k)) (28306 + 36864 * k) := by
    rw [← hB, hB', hc]
    exact ⟨4, 8, by rw [l8, l4]⟩
  obtain ⟨ui, uj, ue⟩ := uMeet
  have uMeet' : Meets (9 * parent (55 + 72 * k) - 1) (9 * (28306 + 36864 * k) - 1) := by
    rw [← hB]
    exact ⟨uj, ui, ue.symm⟩
  have wLt : ThreeRow314Price.weight L price ceiling (28306 + 36864 * k) <
      ThreeRow314Price.weight L price ceiling (parent (55 + 72 * k)) := by
    rw [← hB, ThreeRow314Price.at_open314 (by rw [hc]; exact live_link_caller _) (by omega),
      ThreeRow314Price.at_open314 (live_link_helper_compFive k) (by omega)]
    exact ord
  exact Or.inr (Or.inr (Or.inl ⟨28306 + 36864 * k, by omega, by omega, wLt, lMeet, uMeet'⟩))

theorem paid_compFive_of_link_fees {L ceiling : ℕ} {price : ℕ → ℕ} {k : ℕ}
    (hc_le : price (28306 + 36864 * k) ≤ 2 ^ 60)
    (hB_ge : 2 ^ 65 ≤ price (15922 + 20736 * k))
    (uMeet : Meets (9 * (28306 + 36864 * k) - 1) (9 * (15922 + 20736 * k) - 1)) :
    Paid (ThreeRow314Price.weight L price ceiling) (55 + 72 * k) := by
  apply paid_compFive_of_link _ uMeet
  calc
    price (28306 + 36864 * k) * (28306 + 36864 * k)
        ≤ 2 ^ 60 * (28306 + 36864 * k) := Nat.mul_le_mul_right _ hc_le
    _ < 2 ^ 60 * (2 * (15922 + 20736 * k)) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by norm_num)
    _ < 2 ^ 65 * (15922 + 20736 * k) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_lt_mul_of_pos_right (by norm_num : 2 ^ 60 * 2 < 2 ^ 65) (by omega)
    _ ≤ price (15922 + 20736 * k) * (15922 + 20736 * k) := Nat.mul_le_mul_right _ hB_ge

theorem paid_compSix_of_link {L ceiling : ℕ} {price : ℕ → ℕ} {k : ℕ}
    (hlive : Live (5554 + 41472 * k))
    (ord : price (9874 + 73728 * k) * (9874 + 73728 * k) < price (5554 + 41472 * k) * (5554 + 41472 * k))
    (uMeet : Meets (9 * (9874 + 73728 * k) - 1) (9 * (5554 + 41472 * k) - 1)) :
    Paid (ThreeRow314Price.weight L price ceiling) (19 + 144 * k) := by
  have hB : 5554 + 41472 * k = parent (19 + 144 * k) := by unfold parent; omega
  have hB' : 5554 + 41472 * k = 370 + 2592 * (2 + 16 * k) := by omega
  have hc : 9874 + 73728 * k = 658 + 4608 * (2 + 16 * k) := by omega
  obtain ⟨-, -, -, -, l8, l4, -⟩ := link (2 + 16 * k)
  have lMeet : Meets (parent (19 + 144 * k)) (9874 + 73728 * k) := by
    rw [← hB, hB', hc]
    exact ⟨4, 8, by rw [l8, l4]⟩
  obtain ⟨ui, uj, ue⟩ := uMeet
  have uMeet' : Meets (9 * parent (19 + 144 * k) - 1) (9 * (9874 + 73728 * k) - 1) := by
    rw [← hB]
    exact ⟨uj, ui, ue.symm⟩
  have wLt : ThreeRow314Price.weight L price ceiling (9874 + 73728 * k) <
      ThreeRow314Price.weight L price ceiling (parent (19 + 144 * k)) := by
    rw [← hB, ThreeRow314Price.at_open314 (by rw [hc]; exact live_link_caller _) (by omega),
      ThreeRow314Price.at_open314 hlive (by omega)]
    exact ord
  exact Or.inr (Or.inr (Or.inl ⟨9874 + 73728 * k, by omega, by omega, wLt, lMeet, uMeet'⟩))

/-! ## 3. Avoidance of `Six`/`special` and `open_steps_iff_two_not_linked` -/

theorem link_caller_avoids_six_even {k : ℕ} (hk : k % 2 = 0) :
    ¬ Six (98 + 128 * k) ∧ (98 + 128 * k) % 32768 ≠ 20871 := by
  refine ⟨?_, by omega⟩
  rintro ⟨t, e | e | e | e | e | e⟩ <;> omega

def LinkUpperCoalesced (k : ℕ) : Prop :=
  ∃ a u : ℕ, u % 2 = 1 ∧ 1797 + 2187 * (13 + 18 * k) = 2 ^ a * u ∧
    ((3 ^ a * u) % 4 = 3 ∨
     (∃ z, 3 ^ a * u = 4 * (46 + 64 * z) + 1) ∨
     (∃ z, 3 ^ a * u = 4 * (30 + 128 * z) + 1) ∨
     (∃ z, 3 ^ a * u = 4 * (59 + 128 * z) + 1) ∨
     (∃ z, 3 ^ a * u = 4 * (118 + 256 * z) + 1) ∨
     (∃ z, 3 ^ a * u = 4 * (190 + 256 * z) + 1) ∨
     (∃ z, 3 ^ a * u = 4 * (219 + 256 * z) + 1))

theorem meets_upper_of_linkCoalesced {k : ℕ} (hl : LinkUpperCoalesced k) :
    Meets (9 * (28306 + 36864 * k) - 1) (9 * (15922 + 20736 * k) - 1) := by
  obtain ⟨a, u, hu, hs, hc⟩ := hl
  have hc' : 28306 + 36864 * k = 658 + 4608 * (6 + 8 * k) := by omega
  have hB' : 15922 + 20736 * k = 370 + 2592 * (6 + 8 * k) := by omega
  have hv : 4 * (13 + 18 * k) + 2 = 9 * (6 + 8 * k) := by omega
  rw [hc', hB']
  rcases hc with h3 | ⟨z, hq⟩ | ⟨z, hq⟩ | ⟨z, hq⟩ | ⟨z, hq⟩ | ⟨z, hq⟩ | ⟨z, hq⟩
  · exact (meets_link a u (13 + 18 * k) (6 + 8 * k) hu h3 hs hv).2
  · exact (meets_link_other_half a u (13 + 18 * k) (6 + 8 * k) (46 + 64 * z) 6 hu hq hs hv
      (tail_q46_mod64 z)).2
  · exact (meets_link_other_half a u (13 + 18 * k) (6 + 8 * k) (30 + 128 * z) 7 hu hq hs hv
      (tail_q30_mod128 z)).2
  · exact (meets_link_other_half a u (13 + 18 * k) (6 + 8 * k) (59 + 128 * z) 7 hu hq hs hv
      (tail_q59_mod128 z)).2
  · exact (meets_link_other_half a u (13 + 18 * k) (6 + 8 * k) (118 + 256 * z) 8 hu hq hs hv
      (tail_q118_mod256 z)).2
  · exact (meets_link_other_half a u (13 + 18 * k) (6 + 8 * k) (190 + 256 * z) 8 hu hq hs hv
      (tail_q190_mod256 z)).2
  · exact (meets_link_other_half a u (13 + 18 * k) (6 + 8 * k) (219 + 256 * z) 8 hu hq hs hv
      (tail_q219_mod256 z)).2

private theorem compSixRank_price_one_at_link (k : ℕ) (hns : (15922 + 20736 * k) % 9437184 ≠ 6010930) :
    Row314CompSixRank.price (15922 + 20736 * k) = 1 ∧
    Row314CompSixRank.price (28306 + 36864 * k) = 1 := by
  have nrB : ¬ Row314OwnThreeFourFive.Raised (15922 + 20736 * k) := by
    rintro (h | h | h | h) <;> omega
  have nrc : ¬ Row314OwnThreeFourFive.Raised (28306 + 36864 * k) := by
    rintro (h | h | h | h) <;> omega
  refine ⟨?_, ?_⟩
  · unfold Row314CompSixRank.price
    rw [ite_eq_right nrB, ite_eq_right (by omega)]
  · unfold Row314CompSixRank.price
    rw [ite_eq_right nrc, ite_eq_right (by omega)]

def LinkedAtCompSixRank (h : ℕ) : Prop :=
  ∃ k, h = 98 + 128 * k ∧ (15922 + 20736 * k) % 9437184 ≠ 6010930 ∧ LinkUpperCoalesced k

theorem open_steps_iff_two_not_linked {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      (∀ h, (h % 2 = 0 ∨ h % 8 = 7) → h % 32768 ≠ 20871 →
        ¬ Paid (Row314CompSixRank.weight L) h →
        ¬ LinkedAtCompSixRank h →
        TriplingAgreementBelowWith (Row314CompSixRank.weight L) ReachesOne (parent h) →
        Q ReachesOne (parent h)) := by
  rw [open_steps_iff_two big]
  constructor
  · intro two h fam spec np _ below
    exact two h fam spec np below
  · intro red h fam spec np below
    by_cases hlink : LinkedAtCompSixRank h
    · obtain ⟨k, rfl, hns, hl⟩ := hlink
      have ⟨pB, pc⟩ := compSixRank_price_one_at_link k hns
      have p : Paid (Row314CompSixRank.weight L) (98 + 128 * k) :=
        paid_h1_of_link_fees (by rw [pB, pc]) (by rw [pc]; decide) (meets_upper_of_linkCoalesced hl)
      exact (np p).elim
    · exact red h fam spec np hlink below

#print axioms live_link_caller
#print axioms live_link_helper_compFive
#print axioms coalesce_other_half
#print axioms meets_link_other_half
#print axioms paid_h1_of_link
#print axioms paid_compFive_of_link_fees
#print axioms paid_compSix_of_link
#print axioms open_steps_iff_two_not_linked

end CollatzConjecture.Row314LinkCoalescenceRank
