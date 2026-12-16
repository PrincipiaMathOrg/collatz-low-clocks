import Collatz.Community.Ledger.LinkOddSixtyFour

/-!
# More helper classes for the link: thirteen even classes and three sharper odd ones

Continues `LinkOddSixtyFour` (`T = shortcutStep`, `G P v : P (4v-1) → P (8v-1)`): for
`v = r + M j` an affine helper `g = g₀ + g₁ j < v` whose lower arm joins the lower arm of `v`,
and `link : G P g → (P H → P U) → G P v` with `H` on the upper arm of `g`, `U` on the upper arm
of `v`.

Selection rule used here: the upper arm of `g` must not run into the lower arm of `v` on the
affine level, and the upper arm of `v` must not run into the lower arm of `g`. Otherwise
`P H → P U` is the link at `v` again. This excludes `g = v/2` and `g = 3v/4` on even `v`, and
it also shows that in `LinkOddSixtyFour` the helpers of the classes `5, 29, 61 (mod 64)` give
nothing beyond "the two arms of `v` meet"; those three classes get new helpers here.

Table `r mod M : g ; H ; U`:
`5 mod 64: 4+48j; 182+2187j; 19+243j`,
`29 mod 64: 22+48j; 334+729j; 992+2187j`,
`61 mod 64: 26+27j; 701+729j; 695+729j`,
`6 mod 64: 1+9j; 26+243j; 206+2187j`,
`14 mod 64: 8+36j; 485+2187j; 479+2187j`,
`20 mod 64: 17+54j; 229+729j; 2051+6561j`,
`30 mod 64: 17+36j; 344+729j; 3077+6561j`,
`46 mod 64: 26+36j; 526+729j; 524+729j`,
`52 mod 64: 44+54j; 1781+2187j; 1777+2187j`,
`54 mod 64: 23+27j; 620+729j; 205+243j`,
`4 mod 128: 1+27j; 26+729j; 206+6561j`,
`36 mod 128: 23+81j; 620+2187j; 205+729j`,
`38 mod 128: 1+3j; 26+81j; 650+2187j`,
`86 mod 128: 73+108j; 1478+2187j; 490+729j`,
`102 mod 128: 29+36j; 587+729j; 581+729j`,
`126 mod 128: 80+81j; 2159+2187j; 2153+2187j`.

The even classes are those found with `M ≤ 128`; the other even classes of the `EG` shape keep
splitting under this rule and are not covered here.

* `MeetMore v`: `v = r + M j`, `j ≥ 1`, and the orbits of `H` and `U` meet at some clocks;
  `meetMore_strong : StrongHelper MeetMore`.
* `EGCoreMore = EGCore64` minus `MeetMore`, `collatz_iff_link_on_EGCoreMore`.
* `strict_meetMore`: `70 = 6 + 64 ∈ EG` lies in `MeetMore` (`T^11 269 = T^38 2393`).
-/

namespace CollatzConjecture.LinkEvenHelpers

open ForwardLinkOnEG (G EG)
open ForwardLinkOnEGFourShadows (fastStep shortcutStep_eq_fast iterate_shortcutStep_eq_fast
  no_offset_one_of_phase)
open LinkAllHelpersResidual
open LinkOddSixtyFour (st meet_imp MeetSixtyFour meetSixtyFour_strong EGCore64)

section inv
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem lv5m64 (j : ℕ) : P (4 * (5 + 64 * j) - 1) ↔ P (20 + 243 * j) := by
  calc P (4 * (5 + 64 * j) - 1) ↔ P (29 + 384 * j) := st inv (by omega)
    _ ↔ P (44 + 576 * j) := st inv (by omega)
    _ ↔ P (22 + 288 * j) := st inv (by omega)
    _ ↔ P (11 + 144 * j) := st inv (by omega)
    _ ↔ P (17 + 216 * j) := st inv (by omega)
    _ ↔ P (26 + 324 * j) := st inv (by omega)
    _ ↔ P (13 + 162 * j) := st inv (by omega)
    _ ↔ P (20 + 243 * j) := st inv (by omega)

theorem lg5m64 (j : ℕ) : P (4 * (4 + 48 * j) - 1) ↔ P (20 + 243 * j) := by
  calc P (4 * (4 + 48 * j) - 1) ↔ P (23 + 288 * j) := st inv (by omega)
    _ ↔ P (35 + 432 * j) := st inv (by omega)
    _ ↔ P (53 + 648 * j) := st inv (by omega)
    _ ↔ P (80 + 972 * j) := st inv (by omega)
    _ ↔ P (40 + 486 * j) := st inv (by omega)
    _ ↔ P (20 + 243 * j) := st inv (by omega)

theorem uv5m64 (j : ℕ) : P (8 * (5 + 64 * j) - 1) ↔ P (19 + 243 * j) := by
  calc P (8 * (5 + 64 * j) - 1) ↔ P (59 + 768 * j) := st inv (by omega)
    _ ↔ P (89 + 1152 * j) := st inv (by omega)
    _ ↔ P (134 + 1728 * j) := st inv (by omega)
    _ ↔ P (67 + 864 * j) := st inv (by omega)
    _ ↔ P (101 + 1296 * j) := st inv (by omega)
    _ ↔ P (152 + 1944 * j) := st inv (by omega)
    _ ↔ P (76 + 972 * j) := st inv (by omega)
    _ ↔ P (38 + 486 * j) := st inv (by omega)
    _ ↔ P (19 + 243 * j) := st inv (by omega)

theorem ug5m64 (j : ℕ) : P (8 * (4 + 48 * j) - 1) ↔ P (182 + 2187 * j) := by
  calc P (8 * (4 + 48 * j) - 1) ↔ P (47 + 576 * j) := st inv (by omega)
    _ ↔ P (71 + 864 * j) := st inv (by omega)
    _ ↔ P (107 + 1296 * j) := st inv (by omega)
    _ ↔ P (161 + 1944 * j) := st inv (by omega)
    _ ↔ P (242 + 2916 * j) := st inv (by omega)
    _ ↔ P (121 + 1458 * j) := st inv (by omega)
    _ ↔ P (182 + 2187 * j) := st inv (by omega)

theorem link5m64 (j : ℕ) (hg : G P (4 + 48 * j))
    (hx : P (182 + 2187 * j) → P (19 + 243 * j)) : G P (5 + 64 * j) := fun h =>
  (uv5m64 inv j).mpr (hx ((ug5m64 inv j).mp (hg ((lg5m64 inv j).mpr ((lv5m64 inv j).mp h)))))

theorem lv29m64 (j : ℕ) : P (4 * (29 + 64 * j) - 1) ↔ P (74 + 162 * j) := by
  calc P (4 * (29 + 64 * j) - 1) ↔ P (173 + 384 * j) := st inv (by omega)
    _ ↔ P (260 + 576 * j) := st inv (by omega)
    _ ↔ P (130 + 288 * j) := st inv (by omega)
    _ ↔ P (65 + 144 * j) := st inv (by omega)
    _ ↔ P (98 + 216 * j) := st inv (by omega)
    _ ↔ P (49 + 108 * j) := st inv (by omega)
    _ ↔ P (74 + 162 * j) := st inv (by omega)

theorem lg29m64 (j : ℕ) : P (4 * (22 + 48 * j) - 1) ↔ P (74 + 162 * j) := by
  calc P (4 * (22 + 48 * j) - 1) ↔ P (131 + 288 * j) := st inv (by omega)
    _ ↔ P (197 + 432 * j) := st inv (by omega)
    _ ↔ P (296 + 648 * j) := st inv (by omega)
    _ ↔ P (148 + 324 * j) := st inv (by omega)
    _ ↔ P (74 + 162 * j) := st inv (by omega)

theorem uv29m64 (j : ℕ) : P (8 * (29 + 64 * j) - 1) ↔ P (992 + 2187 * j) := by
  calc P (8 * (29 + 64 * j) - 1) ↔ P (347 + 768 * j) := st inv (by omega)
    _ ↔ P (521 + 1152 * j) := st inv (by omega)
    _ ↔ P (782 + 1728 * j) := st inv (by omega)
    _ ↔ P (391 + 864 * j) := st inv (by omega)
    _ ↔ P (587 + 1296 * j) := st inv (by omega)
    _ ↔ P (881 + 1944 * j) := st inv (by omega)
    _ ↔ P (1322 + 2916 * j) := st inv (by omega)
    _ ↔ P (661 + 1458 * j) := st inv (by omega)
    _ ↔ P (992 + 2187 * j) := st inv (by omega)

theorem ug29m64 (j : ℕ) : P (8 * (22 + 48 * j) - 1) ↔ P (334 + 729 * j) := by
  calc P (8 * (22 + 48 * j) - 1) ↔ P (263 + 576 * j) := st inv (by omega)
    _ ↔ P (395 + 864 * j) := st inv (by omega)
    _ ↔ P (593 + 1296 * j) := st inv (by omega)
    _ ↔ P (890 + 1944 * j) := st inv (by omega)
    _ ↔ P (445 + 972 * j) := st inv (by omega)
    _ ↔ P (668 + 1458 * j) := st inv (by omega)
    _ ↔ P (334 + 729 * j) := st inv (by omega)

theorem link29m64 (j : ℕ) (hg : G P (22 + 48 * j))
    (hx : P (334 + 729 * j) → P (992 + 2187 * j)) : G P (29 + 64 * j) := fun h =>
  (uv29m64 inv j).mpr (hx ((ug29m64 inv j).mp (hg ((lg29m64 inv j).mpr ((lv29m64 inv j).mp h)))))

theorem lv61m64 (j : ℕ) : P (4 * (61 + 64 * j) - 1) ↔ P (103 + 108 * j) := by
  calc P (4 * (61 + 64 * j) - 1) ↔ P (365 + 384 * j) := st inv (by omega)
    _ ↔ P (548 + 576 * j) := st inv (by omega)
    _ ↔ P (274 + 288 * j) := st inv (by omega)
    _ ↔ P (137 + 144 * j) := st inv (by omega)
    _ ↔ P (206 + 216 * j) := st inv (by omega)
    _ ↔ P (103 + 108 * j) := st inv (by omega)

theorem lg61m64 (j : ℕ) : P (4 * (26 + 27 * j) - 1) ↔ P (103 + 108 * j) := by
  rw [show 4 * (26 + 27 * j) - 1 = 103 + 108 * j by omega]

theorem uv61m64 (j : ℕ) : P (8 * (61 + 64 * j) - 1) ↔ P (695 + 729 * j) := by
  calc P (8 * (61 + 64 * j) - 1) ↔ P (731 + 768 * j) := st inv (by omega)
    _ ↔ P (1097 + 1152 * j) := st inv (by omega)
    _ ↔ P (1646 + 1728 * j) := st inv (by omega)
    _ ↔ P (823 + 864 * j) := st inv (by omega)
    _ ↔ P (1235 + 1296 * j) := st inv (by omega)
    _ ↔ P (1853 + 1944 * j) := st inv (by omega)
    _ ↔ P (2780 + 2916 * j) := st inv (by omega)
    _ ↔ P (1390 + 1458 * j) := st inv (by omega)
    _ ↔ P (695 + 729 * j) := st inv (by omega)

theorem ug61m64 (j : ℕ) : P (8 * (26 + 27 * j) - 1) ↔ P (701 + 729 * j) := by
  calc P (8 * (26 + 27 * j) - 1) ↔ P (311 + 324 * j) := st inv (by omega)
    _ ↔ P (467 + 486 * j) := st inv (by omega)
    _ ↔ P (701 + 729 * j) := st inv (by omega)

theorem link61m64 (j : ℕ) (hg : G P (26 + 27 * j))
    (hx : P (701 + 729 * j) → P (695 + 729 * j)) : G P (61 + 64 * j) := fun h =>
  (uv61m64 inv j).mpr (hx ((ug61m64 inv j).mp (hg ((lg61m64 inv j).mpr ((lv61m64 inv j).mp h)))))

theorem lv6m64 (j : ℕ) : P (4 * (6 + 64 * j) - 1) ↔ P (5 + 54 * j) := by
  calc P (4 * (6 + 64 * j) - 1) ↔ P (35 + 384 * j) := st inv (by omega)
    _ ↔ P (53 + 576 * j) := st inv (by omega)
    _ ↔ P (80 + 864 * j) := st inv (by omega)
    _ ↔ P (40 + 432 * j) := st inv (by omega)
    _ ↔ P (20 + 216 * j) := st inv (by omega)
    _ ↔ P (10 + 108 * j) := st inv (by omega)
    _ ↔ P (5 + 54 * j) := st inv (by omega)

theorem lg6m64 (j : ℕ) : P (4 * (1 + 9 * j) - 1) ↔ P (5 + 54 * j) := by
  calc P (4 * (1 + 9 * j) - 1) ↔ P (5 + 54 * j) := st inv (by omega)

theorem uv6m64 (j : ℕ) : P (8 * (6 + 64 * j) - 1) ↔ P (206 + 2187 * j) := by
  calc P (8 * (6 + 64 * j) - 1) ↔ P (71 + 768 * j) := st inv (by omega)
    _ ↔ P (107 + 1152 * j) := st inv (by omega)
    _ ↔ P (161 + 1728 * j) := st inv (by omega)
    _ ↔ P (242 + 2592 * j) := st inv (by omega)
    _ ↔ P (121 + 1296 * j) := st inv (by omega)
    _ ↔ P (182 + 1944 * j) := st inv (by omega)
    _ ↔ P (91 + 972 * j) := st inv (by omega)
    _ ↔ P (137 + 1458 * j) := st inv (by omega)
    _ ↔ P (206 + 2187 * j) := st inv (by omega)

theorem ug6m64 (j : ℕ) : P (8 * (1 + 9 * j) - 1) ↔ P (26 + 243 * j) := by
  calc P (8 * (1 + 9 * j) - 1) ↔ P (11 + 108 * j) := st inv (by omega)
    _ ↔ P (17 + 162 * j) := st inv (by omega)
    _ ↔ P (26 + 243 * j) := st inv (by omega)

theorem link6m64 (j : ℕ) (hg : G P (1 + 9 * j))
    (hx : P (26 + 243 * j) → P (206 + 2187 * j)) : G P (6 + 64 * j) := fun h =>
  (uv6m64 inv j).mpr (hx ((ug6m64 inv j).mp (hg ((lg6m64 inv j).mpr ((lv6m64 inv j).mp h)))))

theorem lv14m64 (j : ℕ) : P (4 * (14 + 64 * j) - 1) ↔ P (47 + 216 * j) := by
  calc P (4 * (14 + 64 * j) - 1) ↔ P (83 + 384 * j) := st inv (by omega)
    _ ↔ P (125 + 576 * j) := st inv (by omega)
    _ ↔ P (188 + 864 * j) := st inv (by omega)
    _ ↔ P (94 + 432 * j) := st inv (by omega)
    _ ↔ P (47 + 216 * j) := st inv (by omega)

theorem lg14m64 (j : ℕ) : P (4 * (8 + 36 * j) - 1) ↔ P (47 + 216 * j) := by
  calc P (4 * (8 + 36 * j) - 1) ↔ P (47 + 216 * j) := st inv (by omega)

theorem uv14m64 (j : ℕ) : P (8 * (14 + 64 * j) - 1) ↔ P (479 + 2187 * j) := by
  calc P (8 * (14 + 64 * j) - 1) ↔ P (167 + 768 * j) := st inv (by omega)
    _ ↔ P (251 + 1152 * j) := st inv (by omega)
    _ ↔ P (377 + 1728 * j) := st inv (by omega)
    _ ↔ P (566 + 2592 * j) := st inv (by omega)
    _ ↔ P (283 + 1296 * j) := st inv (by omega)
    _ ↔ P (425 + 1944 * j) := st inv (by omega)
    _ ↔ P (638 + 2916 * j) := st inv (by omega)
    _ ↔ P (319 + 1458 * j) := st inv (by omega)
    _ ↔ P (479 + 2187 * j) := st inv (by omega)

theorem ug14m64 (j : ℕ) : P (8 * (8 + 36 * j) - 1) ↔ P (485 + 2187 * j) := by
  calc P (8 * (8 + 36 * j) - 1) ↔ P (95 + 432 * j) := st inv (by omega)
    _ ↔ P (143 + 648 * j) := st inv (by omega)
    _ ↔ P (215 + 972 * j) := st inv (by omega)
    _ ↔ P (323 + 1458 * j) := st inv (by omega)
    _ ↔ P (485 + 2187 * j) := st inv (by omega)

theorem link14m64 (j : ℕ) (hg : G P (8 + 36 * j))
    (hx : P (485 + 2187 * j) → P (479 + 2187 * j)) : G P (14 + 64 * j) := fun h =>
  (uv14m64 inv j).mpr (hx ((ug14m64 inv j).mp (hg ((lg14m64 inv j).mpr ((lv14m64 inv j).mp h)))))

theorem lv20m64 (j : ℕ) : P (4 * (20 + 64 * j) - 1) ↔ P (101 + 324 * j) := by
  calc P (4 * (20 + 64 * j) - 1) ↔ P (119 + 384 * j) := st inv (by omega)
    _ ↔ P (179 + 576 * j) := st inv (by omega)
    _ ↔ P (269 + 864 * j) := st inv (by omega)
    _ ↔ P (404 + 1296 * j) := st inv (by omega)
    _ ↔ P (202 + 648 * j) := st inv (by omega)
    _ ↔ P (101 + 324 * j) := st inv (by omega)

theorem lg20m64 (j : ℕ) : P (4 * (17 + 54 * j) - 1) ↔ P (101 + 324 * j) := by
  calc P (4 * (17 + 54 * j) - 1) ↔ P (101 + 324 * j) := st inv (by omega)

theorem uv20m64 (j : ℕ) : P (8 * (20 + 64 * j) - 1) ↔ P (2051 + 6561 * j) := by
  calc P (8 * (20 + 64 * j) - 1) ↔ P (239 + 768 * j) := st inv (by omega)
    _ ↔ P (359 + 1152 * j) := st inv (by omega)
    _ ↔ P (539 + 1728 * j) := st inv (by omega)
    _ ↔ P (809 + 2592 * j) := st inv (by omega)
    _ ↔ P (1214 + 3888 * j) := st inv (by omega)
    _ ↔ P (607 + 1944 * j) := st inv (by omega)
    _ ↔ P (911 + 2916 * j) := st inv (by omega)
    _ ↔ P (1367 + 4374 * j) := st inv (by omega)
    _ ↔ P (2051 + 6561 * j) := st inv (by omega)

theorem ug20m64 (j : ℕ) : P (8 * (17 + 54 * j) - 1) ↔ P (229 + 729 * j) := by
  calc P (8 * (17 + 54 * j) - 1) ↔ P (203 + 648 * j) := st inv (by omega)
    _ ↔ P (305 + 972 * j) := st inv (by omega)
    _ ↔ P (458 + 1458 * j) := st inv (by omega)
    _ ↔ P (229 + 729 * j) := st inv (by omega)

theorem link20m64 (j : ℕ) (hg : G P (17 + 54 * j))
    (hx : P (229 + 729 * j) → P (2051 + 6561 * j)) : G P (20 + 64 * j) := fun h =>
  (uv20m64 inv j).mpr (hx ((ug20m64 inv j).mp (hg ((lg20m64 inv j).mpr ((lv20m64 inv j).mp h)))))

theorem lv30m64 (j : ℕ) : P (4 * (30 + 64 * j) - 1) ↔ P (101 + 216 * j) := by
  calc P (4 * (30 + 64 * j) - 1) ↔ P (179 + 384 * j) := st inv (by omega)
    _ ↔ P (269 + 576 * j) := st inv (by omega)
    _ ↔ P (404 + 864 * j) := st inv (by omega)
    _ ↔ P (202 + 432 * j) := st inv (by omega)
    _ ↔ P (101 + 216 * j) := st inv (by omega)

theorem lg30m64 (j : ℕ) : P (4 * (17 + 36 * j) - 1) ↔ P (101 + 216 * j) := by
  calc P (4 * (17 + 36 * j) - 1) ↔ P (101 + 216 * j) := st inv (by omega)

theorem uv30m64 (j : ℕ) : P (8 * (30 + 64 * j) - 1) ↔ P (3077 + 6561 * j) := by
  calc P (8 * (30 + 64 * j) - 1) ↔ P (359 + 768 * j) := st inv (by omega)
    _ ↔ P (539 + 1152 * j) := st inv (by omega)
    _ ↔ P (809 + 1728 * j) := st inv (by omega)
    _ ↔ P (1214 + 2592 * j) := st inv (by omega)
    _ ↔ P (607 + 1296 * j) := st inv (by omega)
    _ ↔ P (911 + 1944 * j) := st inv (by omega)
    _ ↔ P (1367 + 2916 * j) := st inv (by omega)
    _ ↔ P (2051 + 4374 * j) := st inv (by omega)
    _ ↔ P (3077 + 6561 * j) := st inv (by omega)

theorem ug30m64 (j : ℕ) : P (8 * (17 + 36 * j) - 1) ↔ P (344 + 729 * j) := by
  calc P (8 * (17 + 36 * j) - 1) ↔ P (203 + 432 * j) := st inv (by omega)
    _ ↔ P (305 + 648 * j) := st inv (by omega)
    _ ↔ P (458 + 972 * j) := st inv (by omega)
    _ ↔ P (229 + 486 * j) := st inv (by omega)
    _ ↔ P (344 + 729 * j) := st inv (by omega)

theorem link30m64 (j : ℕ) (hg : G P (17 + 36 * j))
    (hx : P (344 + 729 * j) → P (3077 + 6561 * j)) : G P (30 + 64 * j) := fun h =>
  (uv30m64 inv j).mpr (hx ((ug30m64 inv j).mp (hg ((lg30m64 inv j).mpr ((lv30m64 inv j).mp h)))))

theorem lv46m64 (j : ℕ) : P (4 * (46 + 64 * j) - 1) ↔ P (155 + 216 * j) := by
  calc P (4 * (46 + 64 * j) - 1) ↔ P (275 + 384 * j) := st inv (by omega)
    _ ↔ P (413 + 576 * j) := st inv (by omega)
    _ ↔ P (620 + 864 * j) := st inv (by omega)
    _ ↔ P (310 + 432 * j) := st inv (by omega)
    _ ↔ P (155 + 216 * j) := st inv (by omega)

theorem lg46m64 (j : ℕ) : P (4 * (26 + 36 * j) - 1) ↔ P (155 + 216 * j) := by
  calc P (4 * (26 + 36 * j) - 1) ↔ P (155 + 216 * j) := st inv (by omega)

theorem uv46m64 (j : ℕ) : P (8 * (46 + 64 * j) - 1) ↔ P (524 + 729 * j) := by
  calc P (8 * (46 + 64 * j) - 1) ↔ P (551 + 768 * j) := st inv (by omega)
    _ ↔ P (827 + 1152 * j) := st inv (by omega)
    _ ↔ P (1241 + 1728 * j) := st inv (by omega)
    _ ↔ P (1862 + 2592 * j) := st inv (by omega)
    _ ↔ P (931 + 1296 * j) := st inv (by omega)
    _ ↔ P (1397 + 1944 * j) := st inv (by omega)
    _ ↔ P (2096 + 2916 * j) := st inv (by omega)
    _ ↔ P (1048 + 1458 * j) := st inv (by omega)
    _ ↔ P (524 + 729 * j) := st inv (by omega)

theorem ug46m64 (j : ℕ) : P (8 * (26 + 36 * j) - 1) ↔ P (526 + 729 * j) := by
  calc P (8 * (26 + 36 * j) - 1) ↔ P (311 + 432 * j) := st inv (by omega)
    _ ↔ P (467 + 648 * j) := st inv (by omega)
    _ ↔ P (701 + 972 * j) := st inv (by omega)
    _ ↔ P (1052 + 1458 * j) := st inv (by omega)
    _ ↔ P (526 + 729 * j) := st inv (by omega)

theorem link46m64 (j : ℕ) (hg : G P (26 + 36 * j))
    (hx : P (526 + 729 * j) → P (524 + 729 * j)) : G P (46 + 64 * j) := fun h =>
  (uv46m64 inv j).mpr (hx ((ug46m64 inv j).mp (hg ((lg46m64 inv j).mpr ((lv46m64 inv j).mp h)))))

theorem lv52m64 (j : ℕ) : P (4 * (52 + 64 * j) - 1) ↔ P (263 + 324 * j) := by
  calc P (4 * (52 + 64 * j) - 1) ↔ P (311 + 384 * j) := st inv (by omega)
    _ ↔ P (467 + 576 * j) := st inv (by omega)
    _ ↔ P (701 + 864 * j) := st inv (by omega)
    _ ↔ P (1052 + 1296 * j) := st inv (by omega)
    _ ↔ P (526 + 648 * j) := st inv (by omega)
    _ ↔ P (263 + 324 * j) := st inv (by omega)

theorem lg52m64 (j : ℕ) : P (4 * (44 + 54 * j) - 1) ↔ P (263 + 324 * j) := by
  calc P (4 * (44 + 54 * j) - 1) ↔ P (263 + 324 * j) := st inv (by omega)

theorem uv52m64 (j : ℕ) : P (8 * (52 + 64 * j) - 1) ↔ P (1777 + 2187 * j) := by
  calc P (8 * (52 + 64 * j) - 1) ↔ P (623 + 768 * j) := st inv (by omega)
    _ ↔ P (935 + 1152 * j) := st inv (by omega)
    _ ↔ P (1403 + 1728 * j) := st inv (by omega)
    _ ↔ P (2105 + 2592 * j) := st inv (by omega)
    _ ↔ P (3158 + 3888 * j) := st inv (by omega)
    _ ↔ P (1579 + 1944 * j) := st inv (by omega)
    _ ↔ P (2369 + 2916 * j) := st inv (by omega)
    _ ↔ P (3554 + 4374 * j) := st inv (by omega)
    _ ↔ P (1777 + 2187 * j) := st inv (by omega)

theorem ug52m64 (j : ℕ) : P (8 * (44 + 54 * j) - 1) ↔ P (1781 + 2187 * j) := by
  calc P (8 * (44 + 54 * j) - 1) ↔ P (527 + 648 * j) := st inv (by omega)
    _ ↔ P (791 + 972 * j) := st inv (by omega)
    _ ↔ P (1187 + 1458 * j) := st inv (by omega)
    _ ↔ P (1781 + 2187 * j) := st inv (by omega)

theorem link52m64 (j : ℕ) (hg : G P (44 + 54 * j))
    (hx : P (1781 + 2187 * j) → P (1777 + 2187 * j)) : G P (52 + 64 * j) := fun h =>
  (uv52m64 inv j).mpr (hx ((ug52m64 inv j).mp (hg ((lg52m64 inv j).mpr ((lv52m64 inv j).mp h)))))

theorem lv54m64 (j : ℕ) : P (4 * (54 + 64 * j) - 1) ↔ P (91 + 108 * j) := by
  calc P (4 * (54 + 64 * j) - 1) ↔ P (323 + 384 * j) := st inv (by omega)
    _ ↔ P (485 + 576 * j) := st inv (by omega)
    _ ↔ P (728 + 864 * j) := st inv (by omega)
    _ ↔ P (364 + 432 * j) := st inv (by omega)
    _ ↔ P (182 + 216 * j) := st inv (by omega)
    _ ↔ P (91 + 108 * j) := st inv (by omega)

theorem lg54m64 (j : ℕ) : P (4 * (23 + 27 * j) - 1) ↔ P (91 + 108 * j) := by
  rw [show 4 * (23 + 27 * j) - 1 = 91 + 108 * j by omega]

theorem uv54m64 (j : ℕ) : P (8 * (54 + 64 * j) - 1) ↔ P (205 + 243 * j) := by
  calc P (8 * (54 + 64 * j) - 1) ↔ P (647 + 768 * j) := st inv (by omega)
    _ ↔ P (971 + 1152 * j) := st inv (by omega)
    _ ↔ P (1457 + 1728 * j) := st inv (by omega)
    _ ↔ P (2186 + 2592 * j) := st inv (by omega)
    _ ↔ P (1093 + 1296 * j) := st inv (by omega)
    _ ↔ P (1640 + 1944 * j) := st inv (by omega)
    _ ↔ P (820 + 972 * j) := st inv (by omega)
    _ ↔ P (410 + 486 * j) := st inv (by omega)
    _ ↔ P (205 + 243 * j) := st inv (by omega)

theorem ug54m64 (j : ℕ) : P (8 * (23 + 27 * j) - 1) ↔ P (620 + 729 * j) := by
  calc P (8 * (23 + 27 * j) - 1) ↔ P (275 + 324 * j) := st inv (by omega)
    _ ↔ P (413 + 486 * j) := st inv (by omega)
    _ ↔ P (620 + 729 * j) := st inv (by omega)

theorem link54m64 (j : ℕ) (hg : G P (23 + 27 * j))
    (hx : P (620 + 729 * j) → P (205 + 243 * j)) : G P (54 + 64 * j) := fun h =>
  (uv54m64 inv j).mpr (hx ((ug54m64 inv j).mp (hg ((lg54m64 inv j).mpr ((lv54m64 inv j).mp h)))))

theorem lv4m128 (j : ℕ) : P (4 * (4 + 128 * j) - 1) ↔ P (5 + 162 * j) := by
  calc P (4 * (4 + 128 * j) - 1) ↔ P (23 + 768 * j) := st inv (by omega)
    _ ↔ P (35 + 1152 * j) := st inv (by omega)
    _ ↔ P (53 + 1728 * j) := st inv (by omega)
    _ ↔ P (80 + 2592 * j) := st inv (by omega)
    _ ↔ P (40 + 1296 * j) := st inv (by omega)
    _ ↔ P (20 + 648 * j) := st inv (by omega)
    _ ↔ P (10 + 324 * j) := st inv (by omega)
    _ ↔ P (5 + 162 * j) := st inv (by omega)

theorem lg4m128 (j : ℕ) : P (4 * (1 + 27 * j) - 1) ↔ P (5 + 162 * j) := by
  calc P (4 * (1 + 27 * j) - 1) ↔ P (5 + 162 * j) := st inv (by omega)

theorem uv4m128 (j : ℕ) : P (8 * (4 + 128 * j) - 1) ↔ P (206 + 6561 * j) := by
  calc P (8 * (4 + 128 * j) - 1) ↔ P (47 + 1536 * j) := st inv (by omega)
    _ ↔ P (71 + 2304 * j) := st inv (by omega)
    _ ↔ P (107 + 3456 * j) := st inv (by omega)
    _ ↔ P (161 + 5184 * j) := st inv (by omega)
    _ ↔ P (242 + 7776 * j) := st inv (by omega)
    _ ↔ P (121 + 3888 * j) := st inv (by omega)
    _ ↔ P (182 + 5832 * j) := st inv (by omega)
    _ ↔ P (91 + 2916 * j) := st inv (by omega)
    _ ↔ P (137 + 4374 * j) := st inv (by omega)
    _ ↔ P (206 + 6561 * j) := st inv (by omega)

theorem ug4m128 (j : ℕ) : P (8 * (1 + 27 * j) - 1) ↔ P (26 + 729 * j) := by
  calc P (8 * (1 + 27 * j) - 1) ↔ P (11 + 324 * j) := st inv (by omega)
    _ ↔ P (17 + 486 * j) := st inv (by omega)
    _ ↔ P (26 + 729 * j) := st inv (by omega)

theorem link4m128 (j : ℕ) (hg : G P (1 + 27 * j))
    (hx : P (26 + 729 * j) → P (206 + 6561 * j)) : G P (4 + 128 * j) := fun h =>
  (uv4m128 inv j).mpr (hx ((ug4m128 inv j).mp (hg ((lg4m128 inv j).mpr ((lv4m128 inv j).mp h)))))

theorem lv36m128 (j : ℕ) : P (4 * (36 + 128 * j) - 1) ↔ P (91 + 324 * j) := by
  calc P (4 * (36 + 128 * j) - 1) ↔ P (215 + 768 * j) := st inv (by omega)
    _ ↔ P (323 + 1152 * j) := st inv (by omega)
    _ ↔ P (485 + 1728 * j) := st inv (by omega)
    _ ↔ P (728 + 2592 * j) := st inv (by omega)
    _ ↔ P (364 + 1296 * j) := st inv (by omega)
    _ ↔ P (182 + 648 * j) := st inv (by omega)
    _ ↔ P (91 + 324 * j) := st inv (by omega)

theorem lg36m128 (j : ℕ) : P (4 * (23 + 81 * j) - 1) ↔ P (91 + 324 * j) := by
  rw [show 4 * (23 + 81 * j) - 1 = 91 + 324 * j by omega]

theorem uv36m128 (j : ℕ) : P (8 * (36 + 128 * j) - 1) ↔ P (205 + 729 * j) := by
  calc P (8 * (36 + 128 * j) - 1) ↔ P (431 + 1536 * j) := st inv (by omega)
    _ ↔ P (647 + 2304 * j) := st inv (by omega)
    _ ↔ P (971 + 3456 * j) := st inv (by omega)
    _ ↔ P (1457 + 5184 * j) := st inv (by omega)
    _ ↔ P (2186 + 7776 * j) := st inv (by omega)
    _ ↔ P (1093 + 3888 * j) := st inv (by omega)
    _ ↔ P (1640 + 5832 * j) := st inv (by omega)
    _ ↔ P (820 + 2916 * j) := st inv (by omega)
    _ ↔ P (410 + 1458 * j) := st inv (by omega)
    _ ↔ P (205 + 729 * j) := st inv (by omega)

theorem ug36m128 (j : ℕ) : P (8 * (23 + 81 * j) - 1) ↔ P (620 + 2187 * j) := by
  calc P (8 * (23 + 81 * j) - 1) ↔ P (275 + 972 * j) := st inv (by omega)
    _ ↔ P (413 + 1458 * j) := st inv (by omega)
    _ ↔ P (620 + 2187 * j) := st inv (by omega)

theorem link36m128 (j : ℕ) (hg : G P (23 + 81 * j))
    (hx : P (620 + 2187 * j) → P (205 + 729 * j)) : G P (36 + 128 * j) := fun h =>
  (uv36m128 inv j).mpr
    (hx ((ug36m128 inv j).mp (hg ((lg36m128 inv j).mpr ((lv36m128 inv j).mp h)))))

theorem lv38m128 (j : ℕ) : P (4 * (38 + 128 * j) - 1) ↔ P (8 + 27 * j) := by
  calc P (4 * (38 + 128 * j) - 1) ↔ P (227 + 768 * j) := st inv (by omega)
    _ ↔ P (341 + 1152 * j) := st inv (by omega)
    _ ↔ P (512 + 1728 * j) := st inv (by omega)
    _ ↔ P (256 + 864 * j) := st inv (by omega)
    _ ↔ P (128 + 432 * j) := st inv (by omega)
    _ ↔ P (64 + 216 * j) := st inv (by omega)
    _ ↔ P (32 + 108 * j) := st inv (by omega)
    _ ↔ P (16 + 54 * j) := st inv (by omega)
    _ ↔ P (8 + 27 * j) := st inv (by omega)

theorem lg38m128 (j : ℕ) : P (4 * (1 + 3 * j) - 1) ↔ P (8 + 27 * j) := by
  calc P (4 * (1 + 3 * j) - 1) ↔ P (5 + 18 * j) := st inv (by omega)
    _ ↔ P (8 + 27 * j) := st inv (by omega)

theorem uv38m128 (j : ℕ) : P (8 * (38 + 128 * j) - 1) ↔ P (650 + 2187 * j) := by
  calc P (8 * (38 + 128 * j) - 1) ↔ P (455 + 1536 * j) := st inv (by omega)
    _ ↔ P (683 + 2304 * j) := st inv (by omega)
    _ ↔ P (1025 + 3456 * j) := st inv (by omega)
    _ ↔ P (1538 + 5184 * j) := st inv (by omega)
    _ ↔ P (769 + 2592 * j) := st inv (by omega)
    _ ↔ P (1154 + 3888 * j) := st inv (by omega)
    _ ↔ P (577 + 1944 * j) := st inv (by omega)
    _ ↔ P (866 + 2916 * j) := st inv (by omega)
    _ ↔ P (433 + 1458 * j) := st inv (by omega)
    _ ↔ P (650 + 2187 * j) := st inv (by omega)

theorem ug38m128 (j : ℕ) : P (8 * (1 + 3 * j) - 1) ↔ P (26 + 81 * j) := by
  calc P (8 * (1 + 3 * j) - 1) ↔ P (11 + 36 * j) := st inv (by omega)
    _ ↔ P (17 + 54 * j) := st inv (by omega)
    _ ↔ P (26 + 81 * j) := st inv (by omega)

theorem link38m128 (j : ℕ) (hg : G P (1 + 3 * j))
    (hx : P (26 + 81 * j) → P (650 + 2187 * j)) : G P (38 + 128 * j) := fun h =>
  (uv38m128 inv j).mpr
    (hx ((ug38m128 inv j).mp (hg ((lg38m128 inv j).mpr ((lv38m128 inv j).mp h)))))

theorem lv86m128 (j : ℕ) : P (4 * (86 + 128 * j) - 1) ↔ P (164 + 243 * j) := by
  calc P (4 * (86 + 128 * j) - 1) ↔ P (515 + 768 * j) := st inv (by omega)
    _ ↔ P (773 + 1152 * j) := st inv (by omega)
    _ ↔ P (1160 + 1728 * j) := st inv (by omega)
    _ ↔ P (580 + 864 * j) := st inv (by omega)
    _ ↔ P (290 + 432 * j) := st inv (by omega)
    _ ↔ P (145 + 216 * j) := st inv (by omega)
    _ ↔ P (218 + 324 * j) := st inv (by omega)
    _ ↔ P (109 + 162 * j) := st inv (by omega)
    _ ↔ P (164 + 243 * j) := st inv (by omega)

theorem lg86m128 (j : ℕ) : P (4 * (73 + 108 * j) - 1) ↔ P (164 + 243 * j) := by
  calc P (4 * (73 + 108 * j) - 1) ↔ P (437 + 648 * j) := st inv (by omega)
    _ ↔ P (656 + 972 * j) := st inv (by omega)
    _ ↔ P (328 + 486 * j) := st inv (by omega)
    _ ↔ P (164 + 243 * j) := st inv (by omega)

theorem uv86m128 (j : ℕ) : P (8 * (86 + 128 * j) - 1) ↔ P (490 + 729 * j) := by
  calc P (8 * (86 + 128 * j) - 1) ↔ P (1031 + 1536 * j) := st inv (by omega)
    _ ↔ P (1547 + 2304 * j) := st inv (by omega)
    _ ↔ P (2321 + 3456 * j) := st inv (by omega)
    _ ↔ P (3482 + 5184 * j) := st inv (by omega)
    _ ↔ P (1741 + 2592 * j) := st inv (by omega)
    _ ↔ P (2612 + 3888 * j) := st inv (by omega)
    _ ↔ P (1306 + 1944 * j) := st inv (by omega)
    _ ↔ P (653 + 972 * j) := st inv (by omega)
    _ ↔ P (980 + 1458 * j) := st inv (by omega)
    _ ↔ P (490 + 729 * j) := st inv (by omega)

theorem ug86m128 (j : ℕ) : P (8 * (73 + 108 * j) - 1) ↔ P (1478 + 2187 * j) := by
  calc P (8 * (73 + 108 * j) - 1) ↔ P (875 + 1296 * j) := st inv (by omega)
    _ ↔ P (1313 + 1944 * j) := st inv (by omega)
    _ ↔ P (1970 + 2916 * j) := st inv (by omega)
    _ ↔ P (985 + 1458 * j) := st inv (by omega)
    _ ↔ P (1478 + 2187 * j) := st inv (by omega)

theorem link86m128 (j : ℕ) (hg : G P (73 + 108 * j))
    (hx : P (1478 + 2187 * j) → P (490 + 729 * j)) : G P (86 + 128 * j) := fun h =>
  (uv86m128 inv j).mpr
    (hx ((ug86m128 inv j).mp (hg ((lg86m128 inv j).mpr ((lv86m128 inv j).mp h)))))

theorem lv102m128 (j : ℕ) : P (4 * (102 + 128 * j) - 1) ↔ P (65 + 81 * j) := by
  calc P (4 * (102 + 128 * j) - 1) ↔ P (611 + 768 * j) := st inv (by omega)
    _ ↔ P (917 + 1152 * j) := st inv (by omega)
    _ ↔ P (1376 + 1728 * j) := st inv (by omega)
    _ ↔ P (688 + 864 * j) := st inv (by omega)
    _ ↔ P (344 + 432 * j) := st inv (by omega)
    _ ↔ P (172 + 216 * j) := st inv (by omega)
    _ ↔ P (86 + 108 * j) := st inv (by omega)
    _ ↔ P (43 + 54 * j) := st inv (by omega)
    _ ↔ P (65 + 81 * j) := st inv (by omega)

theorem lg102m128 (j : ℕ) : P (4 * (29 + 36 * j) - 1) ↔ P (65 + 81 * j) := by
  calc P (4 * (29 + 36 * j) - 1) ↔ P (173 + 216 * j) := st inv (by omega)
    _ ↔ P (260 + 324 * j) := st inv (by omega)
    _ ↔ P (130 + 162 * j) := st inv (by omega)
    _ ↔ P (65 + 81 * j) := st inv (by omega)

theorem uv102m128 (j : ℕ) : P (8 * (102 + 128 * j) - 1) ↔ P (581 + 729 * j) := by
  calc P (8 * (102 + 128 * j) - 1) ↔ P (1223 + 1536 * j) := st inv (by omega)
    _ ↔ P (1835 + 2304 * j) := st inv (by omega)
    _ ↔ P (2753 + 3456 * j) := st inv (by omega)
    _ ↔ P (4130 + 5184 * j) := st inv (by omega)
    _ ↔ P (2065 + 2592 * j) := st inv (by omega)
    _ ↔ P (3098 + 3888 * j) := st inv (by omega)
    _ ↔ P (1549 + 1944 * j) := st inv (by omega)
    _ ↔ P (2324 + 2916 * j) := st inv (by omega)
    _ ↔ P (1162 + 1458 * j) := st inv (by omega)
    _ ↔ P (581 + 729 * j) := st inv (by omega)

theorem ug102m128 (j : ℕ) : P (8 * (29 + 36 * j) - 1) ↔ P (587 + 729 * j) := by
  calc P (8 * (29 + 36 * j) - 1) ↔ P (347 + 432 * j) := st inv (by omega)
    _ ↔ P (521 + 648 * j) := st inv (by omega)
    _ ↔ P (782 + 972 * j) := st inv (by omega)
    _ ↔ P (391 + 486 * j) := st inv (by omega)
    _ ↔ P (587 + 729 * j) := st inv (by omega)

theorem link102m128 (j : ℕ) (hg : G P (29 + 36 * j))
    (hx : P (587 + 729 * j) → P (581 + 729 * j)) : G P (102 + 128 * j) := fun h =>
  (uv102m128 inv j).mpr
    (hx ((ug102m128 inv j).mp (hg ((lg102m128 inv j).mpr ((lv102m128 inv j).mp h)))))

theorem lv126m128 (j : ℕ) : P (4 * (126 + 128 * j) - 1) ↔ P (319 + 324 * j) := by
  calc P (4 * (126 + 128 * j) - 1) ↔ P (755 + 768 * j) := st inv (by omega)
    _ ↔ P (1133 + 1152 * j) := st inv (by omega)
    _ ↔ P (1700 + 1728 * j) := st inv (by omega)
    _ ↔ P (850 + 864 * j) := st inv (by omega)
    _ ↔ P (425 + 432 * j) := st inv (by omega)
    _ ↔ P (638 + 648 * j) := st inv (by omega)
    _ ↔ P (319 + 324 * j) := st inv (by omega)

theorem lg126m128 (j : ℕ) : P (4 * (80 + 81 * j) - 1) ↔ P (319 + 324 * j) := by
  rw [show 4 * (80 + 81 * j) - 1 = 319 + 324 * j by omega]

theorem uv126m128 (j : ℕ) : P (8 * (126 + 128 * j) - 1) ↔ P (2153 + 2187 * j) := by
  calc P (8 * (126 + 128 * j) - 1) ↔ P (1511 + 1536 * j) := st inv (by omega)
    _ ↔ P (2267 + 2304 * j) := st inv (by omega)
    _ ↔ P (3401 + 3456 * j) := st inv (by omega)
    _ ↔ P (5102 + 5184 * j) := st inv (by omega)
    _ ↔ P (2551 + 2592 * j) := st inv (by omega)
    _ ↔ P (3827 + 3888 * j) := st inv (by omega)
    _ ↔ P (5741 + 5832 * j) := st inv (by omega)
    _ ↔ P (8612 + 8748 * j) := st inv (by omega)
    _ ↔ P (4306 + 4374 * j) := st inv (by omega)
    _ ↔ P (2153 + 2187 * j) := st inv (by omega)

theorem ug126m128 (j : ℕ) : P (8 * (80 + 81 * j) - 1) ↔ P (2159 + 2187 * j) := by
  calc P (8 * (80 + 81 * j) - 1) ↔ P (959 + 972 * j) := st inv (by omega)
    _ ↔ P (1439 + 1458 * j) := st inv (by omega)
    _ ↔ P (2159 + 2187 * j) := st inv (by omega)

theorem link126m128 (j : ℕ) (hg : G P (80 + 81 * j))
    (hx : P (2159 + 2187 * j) → P (2153 + 2187 * j)) : G P (126 + 128 * j) := fun h =>
  (uv126m128 inv j).mpr
    (hx ((ug126m128 inv j).mp (hg ((lg126m128 inv j).mpr ((lv126m128 inv j).mp h)))))

end inv

/-- `v = r + M j`, `j ≥ 1`, and the orbits of `h₀ + h₁ j` and `u₀ + u₁ j` meet. -/
def ClsM (M r h₁ h₀ u₁ u₀ v : ℕ) : Prop :=
  ∃ j s t : ℕ, 0 < j ∧ v = r + M * j ∧
    shortcutStep^[s] (h₀ + h₁ * j) = shortcutStep^[t] (u₀ + u₁ * j)

/-- The meeting family over the sixteen classes of the table. -/
def MeetMore (v : ℕ) : Prop :=
  ClsM 64 5 2187 182 243 19 v ∨
    ClsM 64 29 729 334 2187 992 v ∨
    ClsM 64 61 729 701 729 695 v ∨
    ClsM 64 6 243 26 2187 206 v ∨
    ClsM 64 14 2187 485 2187 479 v ∨
    ClsM 64 20 729 229 6561 2051 v ∨
    ClsM 64 30 729 344 6561 3077 v ∨
    ClsM 64 46 729 526 729 524 v ∨
    ClsM 64 52 2187 1781 2187 1777 v ∨
    ClsM 64 54 729 620 243 205 v ∨
    ClsM 128 4 729 26 6561 206 v ∨
    ClsM 128 36 2187 620 729 205 v ∨
    ClsM 128 38 81 26 2187 650 v ∨
    ClsM 128 86 2187 1478 729 490 v ∨
    ClsM 128 102 729 587 729 581 v ∨
    ClsM 128 126 2187 2159 2187 2153 v

theorem meetMore_strong : StrongHelper MeetMore := by
  intro P inv w h ih
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link5m64 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link29m64 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link61m64 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link6m64 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link14m64 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link20m64 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link30m64 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link46m64 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link52m64 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link54m64 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link4m128 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link36m128 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link38m128 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link86m128 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link102m128 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link126m128 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)

/-- The residual set after `MeetSixtyFour` and `MeetMore`. -/
def EGCoreMore (w : ℕ) : Prop := EGCore64 w ∧ ¬ MeetMore w

/-- **Collatz ⇔ the one-step link on `EGCoreMore`.** -/
theorem collatz_iff_link_on_EGCoreMore :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ w, EGCoreMore w → ReachesOne (4 * w - 1) → ReachesOne (8 * w - 1) := by
  have hX : StrongHelper (fun w => (AllHelpers w ∨ MeetSixtyFour w) ∨ MeetMore w) := by
    intro P inv w h ih
    rcases h with (h | h) | h
    · exact strongHelper_all P inv w h ih
    · exact meetSixtyFour_strong P inv w h ih
    · exact meetMore_strong P inv w h ih
  rw [collatz_iff_link_off hX]
  constructor
  · intro H w h
    exact H w h.1.1.1 (fun hh => hh.elim (fun h2 => h2.elim h.1.1.2 h.1.2) h.2)
  · intro H w a b
    exact H w ⟨⟨⟨a, fun hh => b (Or.inl (Or.inl hh))⟩, fun hh => b (Or.inl (Or.inr hh))⟩,
      fun hh => b (Or.inr hh)⟩

/-! ### A member of `EG` in the family -/

private theorem step_chain {f : ℕ → ℕ} {a b c m n k : ℕ}
    (hk : n + m = k) (h1 : f^[m] a = b) (h2 : f^[n] b = c) : f^[k] a = c := by
  rw [← hk, Function.iterate_add_apply, h1, h2]

private theorem wL : fastStep^[55] 279 = 1 := by
  have c1 : fastStep^[20] 279 = 17 := rfl
  have c2 : fastStep^[40] 279 = 2 :=
    step_chain rfl c1 (show fastStep^[20] 17 = 2 from rfl)
  have c3 : fastStep^[55] 279 = 1 :=
    step_chain rfl c2 (show fastStep^[15] 2 = 1 from rfl)
  exact c3

private theorem wU : fastStep^[56] 559 = 2 := by
  have c1 : fastStep^[20] 559 = 854 := rfl
  have c2 : fastStep^[40] 559 = 49 :=
    step_chain rfl c1 (show fastStep^[20] 854 = 49 from rfl)
  have c3 : fastStep^[56] 559 = 2 :=
    step_chain rfl c2 (show fastStep^[16] 49 = 2 from rfl)
  exact c3

private theorem wM : fastStep^[38] 2393 = 11 := by
  have c1 : fastStep^[20] 2393 = 407 := rfl
  have c2 : fastStep^[38] 2393 = 11 :=
    step_chain rfl c1 (show fastStep^[18] 407 = 11 from rfl)
  exact c2

/-- `70 = 6 + 64 ∈ EG` lies in `MeetMore`. -/
theorem strict_meetMore : ∃ w, EG w ∧ MeetMore w := by
  refine ⟨70, ⟨by decide, by decide, ⟨1, 35, by decide, by decide, by decide⟩, ?_⟩, ?_⟩
  · exact no_offset_one_of_phase (K := 55) wL wU
  · iterate 3 right
    left
    refine ⟨1, 11, 38, by decide, by decide, ?_⟩
    rw [iterate_shortcutStep_eq_fast, iterate_shortcutStep_eq_fast]
    exact (show fastStep^[11] 269 = 11 from rfl).trans wM.symm

#print axioms collatz_iff_link_on_EGCoreMore
#print axioms strict_meetMore

end CollatzConjecture.LinkEvenHelpers
