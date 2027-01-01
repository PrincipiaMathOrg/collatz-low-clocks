import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-!
# Single two-premise calls on 2-adic classes of the missing middle (S46)

For an invariant label `P` (`∀ n, P n ↔ P (shortcutStep n)`), the strict extra rule below `w`
(`PowerPairedHeight.Early P w`: odd `r < w`, `P r`, `P (3r)` give `P (6r+1)`) and `P (3w)`,
each theorem below derives `P (6w+1)` on a whole residue class of `w` modulo `2^11` or `2^12`.
One call `r` is used; both premises meet the orbit of `3w` and `6r+1` meets the orbit of `6w+1`,
with fixed shortcut words. No first failure, no size bound and no Demand/Site/Limit/Buy enter.
These are the minimal such classes modulo `2^12` outside the classes where `6w+1` already meets
`w` or `3w` (for example `PowerSixOrbit.right`). Each class contains `w ≡ 0, 1` and `2 mod 3`.
With `PowerPairedMultiple.inv` and `PowerPairedMultiple.early` they give Cross for every
retained S46 configuration whose missing middle `w` lies in one of these classes.
-/

namespace CollatzConjecture.SingleCallClasses

open Function

theorem c1951_r (t : ℕ) :
    shortcutStep^[1] (823 + 864 * t) = 1235 + 1296 * t := by
  rw [iterate_succ_apply, show shortcutStep (823 + 864 * t) = 1235 + 1296 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rfl

theorem c1951_r_tgt (t : ℕ) :
    shortcutStep^[7] (5853 + 6144 * t) = 1235 + 1296 * t := by
  rw [iterate_succ_apply, show shortcutStep (5853 + 6144 * t) = 8780 + 9216 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (8780 + 9216 * t) = 4390 + 4608 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (4390 + 4608 * t) = 2195 + 2304 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2195 + 2304 * t) = 3293 + 3456 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (3293 + 3456 * t) = 4940 + 5184 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (4940 + 5184 * t) = 2470 + 2592 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2470 + 2592 * t) = 1235 + 1296 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rfl

theorem c1951_tr (t : ℕ) :
    shortcutStep^[5] (2469 + 2592 * t) = 695 + 729 * t := by
  rw [iterate_succ_apply, show shortcutStep (2469 + 2592 * t) = 3704 + 3888 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (3704 + 3888 * t) = 1852 + 1944 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (1852 + 1944 * t) = 926 + 972 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (926 + 972 * t) = 463 + 486 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (463 + 486 * t) = 695 + 729 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rfl

theorem c1951_tr_tgt (t : ℕ) :
    shortcutStep^[11] (5853 + 6144 * t) = 695 + 729 * t := by
  rw [iterate_succ_apply, show shortcutStep (5853 + 6144 * t) = 8780 + 9216 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (8780 + 9216 * t) = 4390 + 4608 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (4390 + 4608 * t) = 2195 + 2304 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2195 + 2304 * t) = 3293 + 3456 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (3293 + 3456 * t) = 4940 + 5184 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (4940 + 5184 * t) = 2470 + 2592 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2470 + 2592 * t) = 1235 + 1296 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (1235 + 1296 * t) = 1853 + 1944 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (1853 + 1944 * t) = 2780 + 2916 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2780 + 2916 * t) = 1390 + 1458 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (1390 + 1458 * t) = 695 + 729 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rfl

theorem c1951_six_r (t : ℕ) :
    shortcutStep^[1] (4939 + 5184 * t) = 7409 + 7776 * t := by
  rw [iterate_succ_apply, show shortcutStep (4939 + 5184 * t) = 7409 + 7776 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rfl

theorem c1951_six_w (t : ℕ) :
    shortcutStep^[7] (11707 + 12288 * t) = 7409 + 7776 * t := by
  rw [iterate_succ_apply, show shortcutStep (11707 + 12288 * t) = 17561 + 18432 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (17561 + 18432 * t) = 26342 + 27648 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (26342 + 27648 * t) = 13171 + 13824 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (13171 + 13824 * t) = 19757 + 20736 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (19757 + 20736 * t) = 29636 + 31104 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (29636 + 31104 * t) = 14818 + 15552 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (14818 + 15552 * t) = 7409 + 7776 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rfl

/-- Class `w ≡ 1951 mod 2^11`: the call `r = 823 + 864 * t` (with `w = 1951 + 2048 t`). -/
theorem class_1951 {P : ℕ → Prop} (f : ∀ n, P n ↔ P (shortcutStep n)) {w : ℕ} (hw : w % 2048 = 1951)
    (e : ∀ r, r % 2 = 1 → r < w → P r → P (3 * r) → P (6 * r + 1)) (p3 : P (3 * w)) :
    P (6 * w + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, w = 1951 + 2048 * t := ⟨w / 2048, by omega⟩
  have hr : P (823 + 864 * t) := by
    have q : shortcutStep^[1] (823 + 864 * t) = shortcutStep^[7] (5853 + 6144 * t) := by
      rw [c1951_r t, c1951_r_tgt t]
    rw [invariantLabel_of_meet f q]
    rw [show 5853 + 6144 * t = 3 * (1951 + 2048 * t) by ring]; exact p3
  have h3 : P (3 * (823 + 864 * t)) := by
    have q : shortcutStep^[5] (2469 + 2592 * t) = shortcutStep^[11] (5853 + 6144 * t) := by
      rw [c1951_tr t, c1951_tr_tgt t]
    rw [show 3 * (823 + 864 * t) = 2469 + 2592 * t by ring, invariantLabel_of_meet f q]
    rw [show 5853 + 6144 * t = 3 * (1951 + 2048 * t) by ring]; exact p3
  have j := e _ (by omega) (by omega) hr h3
  have q : shortcutStep^[1] (4939 + 5184 * t) = shortcutStep^[7] (11707 + 12288 * t) := by
    rw [c1951_six_r t, c1951_six_w t]
  rw [show 6 * (823 + 864 * t) + 1 = 4939 + 5184 * t by ring, invariantLabel_of_meet f q] at j
  rw [show 6 * (1951 + 2048 * t) + 1 = 11707 + 12288 * t by ring]
  exact j

theorem c1823_r (t : ℕ) :
    shortcutStep^[1] (769 + 1728 * t) = 1154 + 2592 * t := by
  rw [iterate_succ_apply, show shortcutStep (769 + 1728 * t) = 1154 + 2592 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rfl

theorem c1823_r_tgt (t : ℕ) :
    shortcutStep^[7] (5469 + 12288 * t) = 1154 + 2592 * t := by
  rw [iterate_succ_apply, show shortcutStep (5469 + 12288 * t) = 8204 + 18432 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (8204 + 18432 * t) = 4102 + 9216 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (4102 + 9216 * t) = 2051 + 4608 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2051 + 4608 * t) = 3077 + 6912 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (3077 + 6912 * t) = 4616 + 10368 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (4616 + 10368 * t) = 2308 + 5184 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2308 + 5184 * t) = 1154 + 2592 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rfl

theorem c1823_tr (t : ℕ) :
    shortcutStep^[6] (2307 + 5184 * t) = 974 + 2187 * t := by
  rw [iterate_succ_apply, show shortcutStep (2307 + 5184 * t) = 3461 + 7776 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (3461 + 7776 * t) = 5192 + 11664 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (5192 + 11664 * t) = 2596 + 5832 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2596 + 5832 * t) = 1298 + 2916 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (1298 + 2916 * t) = 649 + 1458 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (649 + 1458 * t) = 974 + 2187 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rfl

theorem c1823_tr_tgt (t : ℕ) :
    shortcutStep^[12] (1823 + 4096 * t) = 974 + 2187 * t := by
  rw [iterate_succ_apply, show shortcutStep (1823 + 4096 * t) = 2735 + 6144 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2735 + 6144 * t) = 4103 + 9216 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (4103 + 9216 * t) = 6155 + 13824 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (6155 + 13824 * t) = 9233 + 20736 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (9233 + 20736 * t) = 13850 + 31104 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (13850 + 31104 * t) = 6925 + 15552 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (6925 + 15552 * t) = 10388 + 23328 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (10388 + 23328 * t) = 5194 + 11664 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (5194 + 11664 * t) = 2597 + 5832 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2597 + 5832 * t) = 3896 + 8748 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (3896 + 8748 * t) = 1948 + 4374 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (1948 + 4374 * t) = 974 + 2187 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rfl

theorem c1823_six_r (t : ℕ) :
    shortcutStep^[1] (4615 + 10368 * t) = 6923 + 15552 * t := by
  rw [iterate_succ_apply, show shortcutStep (4615 + 10368 * t) = 6923 + 15552 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rfl

theorem c1823_six_w (t : ℕ) :
    shortcutStep^[7] (10939 + 24576 * t) = 6923 + 15552 * t := by
  rw [iterate_succ_apply, show shortcutStep (10939 + 24576 * t) = 16409 + 36864 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (16409 + 36864 * t) = 24614 + 55296 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (24614 + 55296 * t) = 12307 + 27648 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (12307 + 27648 * t) = 18461 + 41472 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (18461 + 41472 * t) = 27692 + 62208 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (27692 + 62208 * t) = 13846 + 31104 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (13846 + 31104 * t) = 6923 + 15552 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rfl

/-- Class `w ≡ 1823 mod 2^12`: the call `r = 769 + 1728 * t` (with `w = 1823 + 4096 t`). -/
theorem class_1823 {P : ℕ → Prop} (f : ∀ n, P n ↔ P (shortcutStep n)) {w : ℕ} (hw : w % 4096 = 1823)
    (e : ∀ r, r % 2 = 1 → r < w → P r → P (3 * r) → P (6 * r + 1)) (pw : P w) (p3 : P (3 * w)) :
    P (6 * w + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, w = 1823 + 4096 * t := ⟨w / 4096, by omega⟩
  have hr : P (769 + 1728 * t) := by
    have q : shortcutStep^[1] (769 + 1728 * t) = shortcutStep^[7] (5469 + 12288 * t) := by
      rw [c1823_r t, c1823_r_tgt t]
    rw [invariantLabel_of_meet f q]
    rw [show 5469 + 12288 * t = 3 * (1823 + 4096 * t) by ring]; exact p3
  have h3 : P (3 * (769 + 1728 * t)) := by
    have q : shortcutStep^[6] (2307 + 5184 * t) = shortcutStep^[12] (1823 + 4096 * t) := by
      rw [c1823_tr t, c1823_tr_tgt t]
    rw [show 3 * (769 + 1728 * t) = 2307 + 5184 * t by ring, invariantLabel_of_meet f q]
    exact pw
  have j := e _ (by omega) (by omega) hr h3
  have q : shortcutStep^[1] (4615 + 10368 * t) = shortcutStep^[7] (10939 + 24576 * t) := by
    rw [c1823_six_r t, c1823_six_w t]
  rw [show 6 * (769 + 1728 * t) + 1 = 4615 + 10368 * t by ring, invariantLabel_of_meet f q] at j
  rw [show 6 * (1823 + 4096 * t) + 1 = 10939 + 24576 * t by ring]
  exact j

theorem c2463_r (t : ℕ) :
    shortcutStep^[1] (1039 + 1728 * t) = 1559 + 2592 * t := by
  rw [iterate_succ_apply, show shortcutStep (1039 + 1728 * t) = 1559 + 2592 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rfl

theorem c2463_r_tgt (t : ℕ) :
    shortcutStep^[7] (7389 + 12288 * t) = 1559 + 2592 * t := by
  rw [iterate_succ_apply, show shortcutStep (7389 + 12288 * t) = 11084 + 18432 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (11084 + 18432 * t) = 5542 + 9216 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (5542 + 9216 * t) = 2771 + 4608 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2771 + 4608 * t) = 4157 + 6912 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (4157 + 6912 * t) = 6236 + 10368 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (6236 + 10368 * t) = 3118 + 5184 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (3118 + 5184 * t) = 1559 + 2592 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rfl

theorem c2463_tr (t : ℕ) :
    shortcutStep^[6] (3117 + 5184 * t) = 1316 + 2187 * t := by
  rw [iterate_succ_apply, show shortcutStep (3117 + 5184 * t) = 4676 + 7776 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (4676 + 7776 * t) = 2338 + 3888 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2338 + 3888 * t) = 1169 + 1944 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (1169 + 1944 * t) = 1754 + 2916 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (1754 + 2916 * t) = 877 + 1458 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (877 + 1458 * t) = 1316 + 2187 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rfl

theorem c2463_tr_tgt (t : ℕ) :
    shortcutStep^[12] (7389 + 12288 * t) = 1316 + 2187 * t := by
  rw [iterate_succ_apply, show shortcutStep (7389 + 12288 * t) = 11084 + 18432 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (11084 + 18432 * t) = 5542 + 9216 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (5542 + 9216 * t) = 2771 + 4608 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2771 + 4608 * t) = 4157 + 6912 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (4157 + 6912 * t) = 6236 + 10368 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (6236 + 10368 * t) = 3118 + 5184 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (3118 + 5184 * t) = 1559 + 2592 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (1559 + 2592 * t) = 2339 + 3888 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2339 + 3888 * t) = 3509 + 5832 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (3509 + 5832 * t) = 5264 + 8748 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (5264 + 8748 * t) = 2632 + 4374 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2632 + 4374 * t) = 1316 + 2187 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rfl

theorem c2463_six_r (t : ℕ) :
    shortcutStep^[1] (6235 + 10368 * t) = 9353 + 15552 * t := by
  rw [iterate_succ_apply, show shortcutStep (6235 + 10368 * t) = 9353 + 15552 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rfl

theorem c2463_six_w (t : ℕ) :
    shortcutStep^[7] (14779 + 24576 * t) = 9353 + 15552 * t := by
  rw [iterate_succ_apply, show shortcutStep (14779 + 24576 * t) = 22169 + 36864 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (22169 + 36864 * t) = 33254 + 55296 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (33254 + 55296 * t) = 16627 + 27648 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (16627 + 27648 * t) = 24941 + 41472 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (24941 + 41472 * t) = 37412 + 62208 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (37412 + 62208 * t) = 18706 + 31104 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (18706 + 31104 * t) = 9353 + 15552 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rfl

/-- Class `w ≡ 2463 mod 2^12`: the call `r = 1039 + 1728 * t` (with `w = 2463 + 4096 t`). -/
theorem class_2463 {P : ℕ → Prop} (f : ∀ n, P n ↔ P (shortcutStep n)) {w : ℕ} (hw : w % 4096 = 2463)
    (e : ∀ r, r % 2 = 1 → r < w → P r → P (3 * r) → P (6 * r + 1)) (p3 : P (3 * w)) :
    P (6 * w + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, w = 2463 + 4096 * t := ⟨w / 4096, by omega⟩
  have hr : P (1039 + 1728 * t) := by
    have q : shortcutStep^[1] (1039 + 1728 * t) = shortcutStep^[7] (7389 + 12288 * t) := by
      rw [c2463_r t, c2463_r_tgt t]
    rw [invariantLabel_of_meet f q]
    rw [show 7389 + 12288 * t = 3 * (2463 + 4096 * t) by ring]; exact p3
  have h3 : P (3 * (1039 + 1728 * t)) := by
    have q : shortcutStep^[6] (3117 + 5184 * t) = shortcutStep^[12] (7389 + 12288 * t) := by
      rw [c2463_tr t, c2463_tr_tgt t]
    rw [show 3 * (1039 + 1728 * t) = 3117 + 5184 * t by ring, invariantLabel_of_meet f q]
    rw [show 7389 + 12288 * t = 3 * (2463 + 4096 * t) by ring]; exact p3
  have j := e _ (by omega) (by omega) hr h3
  have q : shortcutStep^[1] (6235 + 10368 * t) = shortcutStep^[7] (14779 + 24576 * t) := by
    rw [c2463_six_r t, c2463_six_w t]
  rw [show 6 * (1039 + 1728 * t) + 1 = 6235 + 10368 * t by ring, invariantLabel_of_meet f q] at j
  rw [show 6 * (2463 + 4096 * t) + 1 = 14779 + 24576 * t by ring]
  exact j

theorem c3121_r (t : ℕ) :
    shortcutStep^[1] (1975 + 2592 * t) = 2963 + 3888 * t := by
  rw [iterate_succ_apply, show shortcutStep (1975 + 2592 * t) = 2963 + 3888 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rfl

theorem c3121_r_tgt (t : ℕ) :
    shortcutStep^[8] (9363 + 12288 * t) = 2963 + 3888 * t := by
  rw [iterate_succ_apply, show shortcutStep (9363 + 12288 * t) = 14045 + 18432 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (14045 + 18432 * t) = 21068 + 27648 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (21068 + 27648 * t) = 10534 + 13824 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (10534 + 13824 * t) = 5267 + 6912 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (5267 + 6912 * t) = 7901 + 10368 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (7901 + 10368 * t) = 11852 + 15552 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (11852 + 15552 * t) = 5926 + 7776 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (5926 + 7776 * t) = 2963 + 3888 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rfl

theorem c3121_tr (t : ℕ) :
    shortcutStep^[5] (5925 + 7776 * t) = 1667 + 2187 * t := by
  rw [iterate_succ_apply, show shortcutStep (5925 + 7776 * t) = 8888 + 11664 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (8888 + 11664 * t) = 4444 + 5832 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (4444 + 5832 * t) = 2222 + 2916 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2222 + 2916 * t) = 1111 + 1458 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (1111 + 1458 * t) = 1667 + 2187 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rfl

theorem c3121_tr_tgt (t : ℕ) :
    shortcutStep^[12] (9363 + 12288 * t) = 1667 + 2187 * t := by
  rw [iterate_succ_apply, show shortcutStep (9363 + 12288 * t) = 14045 + 18432 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (14045 + 18432 * t) = 21068 + 27648 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (21068 + 27648 * t) = 10534 + 13824 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (10534 + 13824 * t) = 5267 + 6912 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (5267 + 6912 * t) = 7901 + 10368 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (7901 + 10368 * t) = 11852 + 15552 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (11852 + 15552 * t) = 5926 + 7776 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (5926 + 7776 * t) = 2963 + 3888 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2963 + 3888 * t) = 4445 + 5832 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (4445 + 5832 * t) = 6668 + 8748 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (6668 + 8748 * t) = 3334 + 4374 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (3334 + 4374 * t) = 1667 + 2187 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rfl

theorem c3121_six_r (t : ℕ) :
    shortcutStep^[1] (11851 + 15552 * t) = 17777 + 23328 * t := by
  rw [iterate_succ_apply, show shortcutStep (11851 + 15552 * t) = 17777 + 23328 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rfl

theorem c3121_six_w (t : ℕ) :
    shortcutStep^[8] (18727 + 24576 * t) = 17777 + 23328 * t := by
  rw [iterate_succ_apply, show shortcutStep (18727 + 24576 * t) = 28091 + 36864 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (28091 + 36864 * t) = 42137 + 55296 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (42137 + 55296 * t) = 63206 + 82944 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (63206 + 82944 * t) = 31603 + 41472 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (31603 + 41472 * t) = 47405 + 62208 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (47405 + 62208 * t) = 71108 + 93312 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (71108 + 93312 * t) = 35554 + 46656 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (35554 + 46656 * t) = 17777 + 23328 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rfl

/-- Class `w ≡ 3121 mod 2^12`: the call `r = 1975 + 2592 * t` (with `w = 3121 + 4096 t`). -/
theorem class_3121 {P : ℕ → Prop} (f : ∀ n, P n ↔ P (shortcutStep n)) {w : ℕ} (hw : w % 4096 = 3121)
    (e : ∀ r, r % 2 = 1 → r < w → P r → P (3 * r) → P (6 * r + 1)) (p3 : P (3 * w)) :
    P (6 * w + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, w = 3121 + 4096 * t := ⟨w / 4096, by omega⟩
  have hr : P (1975 + 2592 * t) := by
    have q : shortcutStep^[1] (1975 + 2592 * t) = shortcutStep^[8] (9363 + 12288 * t) := by
      rw [c3121_r t, c3121_r_tgt t]
    rw [invariantLabel_of_meet f q]
    rw [show 9363 + 12288 * t = 3 * (3121 + 4096 * t) by ring]; exact p3
  have h3 : P (3 * (1975 + 2592 * t)) := by
    have q : shortcutStep^[5] (5925 + 7776 * t) = shortcutStep^[12] (9363 + 12288 * t) := by
      rw [c3121_tr t, c3121_tr_tgt t]
    rw [show 3 * (1975 + 2592 * t) = 5925 + 7776 * t by ring, invariantLabel_of_meet f q]
    rw [show 9363 + 12288 * t = 3 * (3121 + 4096 * t) by ring]; exact p3
  have j := e _ (by omega) (by omega) hr h3
  have q : shortcutStep^[1] (11851 + 15552 * t) = shortcutStep^[8] (18727 + 24576 * t) := by
    rw [c3121_six_r t, c3121_six_w t]
  rw [show 6 * (1975 + 2592 * t) + 1 = 11851 + 15552 * t by ring, invariantLabel_of_meet f q] at j
  rw [show 6 * (3121 + 4096 * t) + 1 = 18727 + 24576 * t by ring]
  exact j

theorem c3447_r (t : ℕ) :
    shortcutStep^[1] (727 + 864 * t) = 1091 + 1296 * t := by
  rw [iterate_succ_apply, show shortcutStep (727 + 864 * t) = 1091 + 1296 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rfl

theorem c3447_r_tgt (t : ℕ) :
    shortcutStep^[8] (10341 + 12288 * t) = 1091 + 1296 * t := by
  rw [iterate_succ_apply, show shortcutStep (10341 + 12288 * t) = 15512 + 18432 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (15512 + 18432 * t) = 7756 + 9216 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (7756 + 9216 * t) = 3878 + 4608 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (3878 + 4608 * t) = 1939 + 2304 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (1939 + 2304 * t) = 2909 + 3456 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2909 + 3456 * t) = 4364 + 5184 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (4364 + 5184 * t) = 2182 + 2592 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2182 + 2592 * t) = 1091 + 1296 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rfl

theorem c3447_tr (t : ℕ) :
    shortcutStep^[5] (2181 + 2592 * t) = 614 + 729 * t := by
  rw [iterate_succ_apply, show shortcutStep (2181 + 2592 * t) = 3272 + 3888 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (3272 + 3888 * t) = 1636 + 1944 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (1636 + 1944 * t) = 818 + 972 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (818 + 972 * t) = 409 + 486 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (409 + 486 * t) = 614 + 729 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rfl

theorem c3447_tr_tgt (t : ℕ) :
    shortcutStep^[12] (10341 + 12288 * t) = 614 + 729 * t := by
  rw [iterate_succ_apply, show shortcutStep (10341 + 12288 * t) = 15512 + 18432 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (15512 + 18432 * t) = 7756 + 9216 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (7756 + 9216 * t) = 3878 + 4608 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (3878 + 4608 * t) = 1939 + 2304 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (1939 + 2304 * t) = 2909 + 3456 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2909 + 3456 * t) = 4364 + 5184 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (4364 + 5184 * t) = 2182 + 2592 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2182 + 2592 * t) = 1091 + 1296 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (1091 + 1296 * t) = 1637 + 1944 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (1637 + 1944 * t) = 2456 + 2916 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (2456 + 2916 * t) = 1228 + 1458 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (1228 + 1458 * t) = 614 + 729 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rfl

theorem c3447_six_r (t : ℕ) :
    shortcutStep^[0] (4363 + 5184 * t) = 4363 + 5184 * t := by
  rfl

theorem c3447_six_w (t : ℕ) :
    shortcutStep^[7] (20683 + 24576 * t) = 4363 + 5184 * t := by
  rw [iterate_succ_apply, show shortcutStep (20683 + 24576 * t) = 31025 + 36864 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (31025 + 36864 * t) = 46538 + 55296 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (46538 + 55296 * t) = 23269 + 27648 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (23269 + 27648 * t) = 34904 + 41472 * t by rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (34904 + 41472 * t) = 17452 + 20736 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (17452 + 20736 * t) = 8726 + 10368 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rw [iterate_succ_apply, show shortcutStep (8726 + 10368 * t) = 4363 + 5184 * t by rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega]
  rfl

/-- Class `w ≡ 3447 mod 2^12`: the call `r = 727 + 864 * t` (with `w = 3447 + 4096 t`). -/
theorem class_3447 {P : ℕ → Prop} (f : ∀ n, P n ↔ P (shortcutStep n)) {w : ℕ} (hw : w % 4096 = 3447)
    (e : ∀ r, r % 2 = 1 → r < w → P r → P (3 * r) → P (6 * r + 1)) (p3 : P (3 * w)) :
    P (6 * w + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, w = 3447 + 4096 * t := ⟨w / 4096, by omega⟩
  have hr : P (727 + 864 * t) := by
    have q : shortcutStep^[1] (727 + 864 * t) = shortcutStep^[8] (10341 + 12288 * t) := by
      rw [c3447_r t, c3447_r_tgt t]
    rw [invariantLabel_of_meet f q]
    rw [show 10341 + 12288 * t = 3 * (3447 + 4096 * t) by ring]; exact p3
  have h3 : P (3 * (727 + 864 * t)) := by
    have q : shortcutStep^[5] (2181 + 2592 * t) = shortcutStep^[12] (10341 + 12288 * t) := by
      rw [c3447_tr t, c3447_tr_tgt t]
    rw [show 3 * (727 + 864 * t) = 2181 + 2592 * t by ring, invariantLabel_of_meet f q]
    rw [show 10341 + 12288 * t = 3 * (3447 + 4096 * t) by ring]; exact p3
  have j := e _ (by omega) (by omega) hr h3
  have q : shortcutStep^[0] (4363 + 5184 * t) = shortcutStep^[7] (20683 + 24576 * t) := by
    rw [c3447_six_r t, c3447_six_w t]
  rw [show 6 * (727 + 864 * t) + 1 = 4363 + 5184 * t by ring, invariantLabel_of_meet f q] at j
  rw [show 6 * (3447 + 4096 * t) + 1 = 20683 + 24576 * t by ring]
  exact j

#print axioms class_1951
#print axioms class_1823
#print axioms class_2463
#print axioms class_3121
#print axioms class_3447

end CollatzConjecture.SingleCallClasses
