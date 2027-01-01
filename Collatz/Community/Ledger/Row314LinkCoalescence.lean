import Collatz.Community.Ledger.TowerJumpIsCollatz
import Collatz.Community.Ledger.Row314SmallerTransfers

/-!
# Row 314: the link `B = (9c-2)/16` and variable-clock coalescence

Part lean-a01cc6c97942, from note n-ed98ea5edc (@mali). `T = shortcutStep`.

* `link`: for `B = 370+2592v`, `c = 658+4608v`: `9c = 16B+2`, `B < c`, `c ≡ 82 (mod 576)`,
  `B ≡ 82 (mod 288)`, `T^[8] c = T^[4] B = 209+1458v` and `T^[4] (9c-1) = 9B+1`.
* `prefix_arms`: for `B = 946+1152s`: `T^[7] (9B-1) = 1796+2187s`, `T^[7] (9B+1) = 3(1796+2187s)+2`.
* `pow_ladder`: `T^[a] (2^a m - 1) = 3^a m - 1` for `m > 0`.
* `coalesce`: for odd `u` with `3^a u ≡ 3 (mod 4)` and `x = 2^a u - 1`,
  `T^[a+2] (3x+2) = T^[a+2] x` (the clock `a+2` depends on the input).
* `coalesce_prefix`, `coalesce_link`, `meets_link`: if `1797+2187s = 2^a u` as above, then
  `9B-1` and `9B+1` meet at clock `a+9`; if also `4s+2 = 9v`, the caller `c = 658+4608v` and
  the smaller helper `B = 370+2592v` meet (clocks 8, 4), and so do `9c-1`, `9B-1`
  (clocks `a+13`, `a+9`).

No rank, price, `Live` or footprint hypothesis is used or claimed.
-/

namespace CollatzConjecture.Row314LinkCoalescence

open TowerJumpIsCollatz

theorem link_caller (v : ℕ) : shortcutStep^[8] (658 + 4608 * v) = 209 + 1458 * v := by
  have e0 : shortcutStep (658 + 4608 * v) = 329 + 2304 * v := by rw [ss_even _ (by omega)]; omega
  have e1 : shortcutStep (329 + 2304 * v) = 494 + 3456 * v := by rw [ss_odd _ (by omega)]; omega
  have e2 : shortcutStep (494 + 3456 * v) = 247 + 1728 * v := by rw [ss_even _ (by omega)]; omega
  have e3 : shortcutStep (247 + 1728 * v) = 371 + 2592 * v := by rw [ss_odd _ (by omega)]; omega
  have e4 : shortcutStep (371 + 2592 * v) = 557 + 3888 * v := by rw [ss_odd _ (by omega)]; omega
  have e5 : shortcutStep (557 + 3888 * v) = 836 + 5832 * v := by rw [ss_odd _ (by omega)]; omega
  have e6 : shortcutStep (836 + 5832 * v) = 418 + 2916 * v := by rw [ss_even _ (by omega)]; omega
  have e7 : shortcutStep (418 + 2916 * v) = 209 + 1458 * v := by rw [ss_even _ (by omega)]; omega
  show (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (658 + 4608 * v))))))))) = _
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

theorem link_helper (v : ℕ) : shortcutStep^[4] (370 + 2592 * v) = 209 + 1458 * v := by
  have e0 : shortcutStep (370 + 2592 * v) = 185 + 1296 * v := by rw [ss_even _ (by omega)]; omega
  have e1 : shortcutStep (185 + 1296 * v) = 278 + 1944 * v := by rw [ss_odd _ (by omega)]; omega
  have e2 : shortcutStep (278 + 1944 * v) = 139 + 972 * v := by rw [ss_even _ (by omega)]; omega
  have e3 : shortcutStep (139 + 972 * v) = 209 + 1458 * v := by rw [ss_odd _ (by omega)]; omega
  show (shortcutStep (shortcutStep (shortcutStep (shortcutStep (370 + 2592 * v))))) = _
  rw [e0, e1, e2, e3]

theorem link_upper_aux (v : ℕ) : shortcutStep^[4] (5921 + 41472 * v) = 3331 + 23328 * v := by
  have e0 : shortcutStep (5921 + 41472 * v) = 8882 + 62208 * v := by rw [ss_odd _ (by omega)]; omega
  have e1 : shortcutStep (8882 + 62208 * v) = 4441 + 31104 * v := by rw [ss_even _ (by omega)]; omega
  have e2 : shortcutStep (4441 + 31104 * v) = 6662 + 46656 * v := by rw [ss_odd _ (by omega)]; omega
  have e3 : shortcutStep (6662 + 46656 * v) = 3331 + 23328 * v := by rw [ss_even _ (by omega)]; omega
  show (shortcutStep (shortcutStep (shortcutStep (shortcutStep (5921 + 41472 * v))))) = _
  rw [e0, e1, e2, e3]

theorem prefix_low_aux (s : ℕ) : shortcutStep^[7] (8513 + 10368 * s) = 1796 + 2187 * s := by
  have e0 : shortcutStep (8513 + 10368 * s) = 12770 + 15552 * s := by rw [ss_odd _ (by omega)]; omega
  have e1 : shortcutStep (12770 + 15552 * s) = 6385 + 7776 * s := by rw [ss_even _ (by omega)]; omega
  have e2 : shortcutStep (6385 + 7776 * s) = 9578 + 11664 * s := by rw [ss_odd _ (by omega)]; omega
  have e3 : shortcutStep (9578 + 11664 * s) = 4789 + 5832 * s := by rw [ss_even _ (by omega)]; omega
  have e4 : shortcutStep (4789 + 5832 * s) = 7184 + 8748 * s := by rw [ss_odd _ (by omega)]; omega
  have e5 : shortcutStep (7184 + 8748 * s) = 3592 + 4374 * s := by rw [ss_even _ (by omega)]; omega
  have e6 : shortcutStep (3592 + 4374 * s) = 1796 + 2187 * s := by rw [ss_even _ (by omega)]; omega
  show (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (8513 + 10368 * s)))))))) = _
  rw [e0, e1, e2, e3, e4, e5, e6]

theorem prefix_high_aux (s : ℕ) : shortcutStep^[7] (8515 + 10368 * s) = 5390 + 6561 * s := by
  have e0 : shortcutStep (8515 + 10368 * s) = 12773 + 15552 * s := by rw [ss_odd _ (by omega)]; omega
  have e1 : shortcutStep (12773 + 15552 * s) = 19160 + 23328 * s := by rw [ss_odd _ (by omega)]; omega
  have e2 : shortcutStep (19160 + 23328 * s) = 9580 + 11664 * s := by rw [ss_even _ (by omega)]; omega
  have e3 : shortcutStep (9580 + 11664 * s) = 4790 + 5832 * s := by rw [ss_even _ (by omega)]; omega
  have e4 : shortcutStep (4790 + 5832 * s) = 2395 + 2916 * s := by rw [ss_even _ (by omega)]; omega
  have e5 : shortcutStep (2395 + 2916 * s) = 3593 + 4374 * s := by rw [ss_odd _ (by omega)]; omega
  have e6 : shortcutStep (3593 + 4374 * s) = 5390 + 6561 * s := by rw [ss_odd _ (by omega)]; omega
  show (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (8515 + 10368 * s)))))))) = _
  rw [e0, e1, e2, e3, e4, e5, e6]

/-- **The link**: caller `c = 658+4608v` and helper `B = 370+2592v = (9c-2)/16`. -/
theorem link (v : ℕ) :
    9 * (658 + 4608 * v) = 16 * (370 + 2592 * v) + 2 ∧ 370 + 2592 * v < 658 + 4608 * v ∧
    (658 + 4608 * v) % 576 = 82 ∧ (370 + 2592 * v) % 288 = 82 ∧
    shortcutStep^[8] (658 + 4608 * v) = 209 + 1458 * v ∧
    shortcutStep^[4] (370 + 2592 * v) = 209 + 1458 * v ∧
    shortcutStep^[4] (9 * (658 + 4608 * v) - 1) = 9 * (370 + 2592 * v) + 1 := by
  refine ⟨by omega, by omega, by omega, by omega, link_caller v, link_helper v, ?_⟩
  rw [show 9 * (658 + 4608 * v) - 1 = 5921 + 41472 * v by omega, link_upper_aux v]
  omega

/-- **The prefix**: both upper arms of `B = 946+1152s` after seven steps. -/
theorem prefix_arms (s : ℕ) :
    shortcutStep^[7] (9 * (946 + 1152 * s) - 1) = 1796 + 2187 * s ∧
    shortcutStep^[7] (9 * (946 + 1152 * s) + 1) = 3 * (1796 + 2187 * s) + 2 := by
  constructor
  · rw [show 9 * (946 + 1152 * s) - 1 = 8513 + 10368 * s by omega, prefix_low_aux s]
  · rw [show 9 * (946 + 1152 * s) + 1 = 8515 + 10368 * s by omega, prefix_high_aux s]
    omega

/-- `a` odd steps down the ladder `2^a m - 1`. -/
theorem pow_ladder (a m : ℕ) (hm : 0 < m) :
    shortcutStep^[a] (2 ^ a * m - 1) = 3 ^ a * m - 1 := by
  induction a generalizing m with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    have hp : 0 < 2 ^ a * m := by positivity
    have e : shortcutStep (2 ^ (a + 1) * m - 1) = 2 ^ a * (3 * m) - 1 := by
      have h2 : 2 ^ (a + 1) * m = 2 * (2 ^ a * m) := by ring
      have h3 : 2 ^ a * (3 * m) = 3 * (2 ^ a * m) := by ring
      rw [h2, h3]
      generalize 2 ^ a * m = N at hp ⊢
      rw [ss_odd _ (by omega)]
      omega
    rw [e, ih (3 * m) (by omega), show 3 ^ (a + 1) * m = 3 ^ a * (3 * m) by ring]

/-- **Variable-clock coalescence**: `3x+2` and `x = 2^a u - 1` meet after `a+2` steps. -/
theorem coalesce (a u : ℕ) (hu : u % 2 = 1) (h3 : (3 ^ a * u) % 4 = 3) :
    shortcutStep^[a + 2] (3 * (2 ^ a * u - 1) + 2) = shortcutStep^[a + 2] (2 ^ a * u - 1) := by
  have hu0 : 0 < u := by omega
  have hx : 3 * (2 ^ a * u - 1) + 2 = 2 ^ a * (3 * u) - 1 := by
    have : 0 < 2 ^ a * u := by positivity
    have : 2 ^ a * (3 * u) = 3 * (2 ^ a * u) := by ring
    omega
  rw [hx, show a + 2 = 2 + a by omega, Function.iterate_add_apply, Function.iterate_add_apply,
    pow_ladder a (3 * u) (by omega), pow_ladder a u hu0,
    show 3 ^ a * (3 * u) = 3 * (3 ^ a * u) by ring]
  generalize 3 ^ a * u = w at h3 ⊢
  obtain ⟨q, rfl⟩ : ∃ q, w = 4 * q + 3 := ⟨w / 4, by omega⟩
  have e1 : shortcutStep (3 * (4 * q + 3) - 1) = 6 * q + 4 := by rw [ss_even _ (by omega)]; omega
  have e2 : shortcutStep (6 * q + 4) = 3 * q + 2 := by rw [ss_even _ (by omega)]; omega
  have e3 : shortcutStep (4 * q + 3 - 1) = 2 * q + 1 := by rw [ss_even _ (by omega)]; omega
  have e4 : shortcutStep (2 * q + 1) = 3 * q + 2 := by rw [ss_odd _ (by omega)]; omega
  show shortcutStep (shortcutStep (3 * (4 * q + 3) - 1)) =
    shortcutStep (shortcutStep (4 * q + 3 - 1))
  rw [e1, e2, e3, e4]

/-- The two upper arms of `B = 946+1152s` meet at clock `a+9` when `1797+2187s = 2^a u`. -/
theorem coalesce_prefix (a u s : ℕ) (hu : u % 2 = 1) (h3 : (3 ^ a * u) % 4 = 3)
    (hs : 1797 + 2187 * s = 2 ^ a * u) :
    shortcutStep^[a + 9] (9 * (946 + 1152 * s) - 1) =
      shortcutStep^[a + 9] (9 * (946 + 1152 * s) + 1) := by
  obtain ⟨p1, p2⟩ := prefix_arms s
  have hsplit : ∀ y, shortcutStep^[a + 9] y = shortcutStep^[a + 2] (shortcutStep^[7] y) :=
    fun y => by rw [show a + 9 = (a + 2) + 7 by omega, Function.iterate_add_apply]
  rw [hsplit, hsplit, p1, p2, show 1796 + 2187 * s = 2 ^ a * u - 1 by omega]
  exact (coalesce a u hu h3).symm

/-- **The variable-clock link**: caller `c = 658+4608v` and smaller helper `B = 370+2592v`. -/
theorem coalesce_link (a u s v : ℕ) (hu : u % 2 = 1) (h3 : (3 ^ a * u) % 4 = 3)
    (hs : 1797 + 2187 * s = 2 ^ a * u) (hv : 4 * s + 2 = 9 * v) :
    0 < 370 + 2592 * v ∧ 370 + 2592 * v < 658 + 4608 * v ∧
    shortcutStep^[8] (658 + 4608 * v) = shortcutStep^[4] (370 + 2592 * v) ∧
    shortcutStep^[a + 13] (9 * (658 + 4608 * v) - 1) =
      shortcutStep^[a + 9] (9 * (370 + 2592 * v) - 1) := by
  have hB : 946 + 1152 * s = 370 + 2592 * v := by omega
  have h := coalesce_prefix a u s hu h3 hs
  rw [hB] at h
  obtain ⟨-, -, -, -, l8, l4, lu⟩ := link v
  refine ⟨by omega, by omega, by rw [l8, l4], ?_⟩
  have hsplit : ∀ y, shortcutStep^[a + 13] y = shortcutStep^[a + 9] (shortcutStep^[4] y) :=
    fun y => by rw [show a + 13 = (a + 9) + 4 by omega, Function.iterate_add_apply]
  rw [hsplit, lu]
  exact h.symm

/-- The same in `Row314SmallerTransfers.Meets` form. -/
theorem meets_link (a u s v : ℕ) (hu : u % 2 = 1) (h3 : (3 ^ a * u) % 4 = 3)
    (hs : 1797 + 2187 * s = 2 ^ a * u) (hv : 4 * s + 2 = 9 * v) :
    Row314SmallerTransfers.Meets (658 + 4608 * v) (370 + 2592 * v) ∧
    Row314SmallerTransfers.Meets (9 * (658 + 4608 * v) - 1) (9 * (370 + 2592 * v) - 1) := by
  obtain ⟨-, -, e1, e2⟩ := coalesce_link a u s v hu h3 hs hv
  exact ⟨⟨8, 4, e1⟩, ⟨a + 13, a + 9, e2⟩⟩

end CollatzConjecture.Row314LinkCoalescence
