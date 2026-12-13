import Collatz.Community.Ledger.LinkAllHelpersResidual

/-!
# The link at every `v ≡ 1 (mod 4)`, `v > 64`: one smaller helper and one meeting with free clocks

`T = shortcutStep`, `G P v : P (4v-1) → P (8v-1)`. Source: the helper `g = (3v+1)/4` on
`v ≡ 1 (mod 16)` of findings n-047a5ec84a, extended to all sixteen classes `v ≡ r (mod 64)`,
`r ≡ 1 (mod 4)`, and stated with input-dependent meeting clocks instead of residue lists.

For each such `r` and `v = r + 64 j` there is an affine helper `g = g₀ + g₁ j` with `g₁ < 64`,
`g₀ ≤ r` (so `0 < g < v` for `j ≥ 1`) and affine points `H = h₀ + h₁ j`, `U = u₀ + u₁ j` with
* `lv r`, `lg r`: `P (4v-1) ↔ P (4g-1)` through a common point (the lower arms join on the
  whole class);
* `ug r`: `P (8g-1) ↔ P H`; `uv r`: `P (8v-1) ↔ P U`;
* `link r`: `G P g` and `P H → P U` give `G P v`.

Table `r : g ; H ; U`:
`1: 1+36j; 20+729j; 4+243j`, `5: 2+24j; 20+243j; 19+243j`, `9: 1+6j; 13+81j; 103+729j`,
`13: 2+9j; 53+243j; 445+2187j`, `17: 5+18j; 67+243j; 65+243j`,
`21: 8+24j; 728+2187j; 719+2187j`, `25: 5+12j; 101+243j; 95+243j`,
`29: 11+24j; 37+81j; 992+2187j`, `33: 25+48j; 380+729j; 377+729j`,
`37: 14+24j; 425+729j; 422+729j`, `41: 4+6j; 161+243j; 1403+2187j`,
`45: 17+24j; 172+243j; 4616+6561j`, `49: 14+18j; 566+729j; 62+81j`,
`53: 20+24j; 607+729j; 604+729j`, `57: 1+j; 26+27j; 650+729j`, `61: 23+24j; 233+243j; 695+729j`.

* `MeetSixtyFour v`: `v = r + 64 j`, `j ≥ 1`, and the orbits of `H` and `U` meet at some pair of
  clocks. `meetSixtyFour_strong`: it is a `StrongHelper` family.
* `EGCore64 = EGCore` minus `MeetSixtyFour`, `collatz_iff_link_on_EGCore64`.
* `odd_core_never_meets`: a member `33 + 64 j`, `j ≥ 1`, of `EGCore64` has orbits of `H` and
  `U` that never meet (the other fifteen classes read the same way).
* `strict_meetSixtyFour`: `161 = 33 + 64 · 2 ∈ EG` lies in `MeetSixtyFour`.

So on indices `v ≡ 1 (mod 4)` above 64 the open link is exactly: two explicit orbits never meet.
In seven classes (`5, 17, 21, 25, 33, 37, 53`) the pair is `(U + c, U)` with
`c ∈ {1, 2, 3, 6, 9}`.
-/

namespace CollatzConjecture.LinkOddSixtyFour

open ForwardLinkOnEG (G EG)
open ForwardLinkOnEGFourShadows (fastStep shortcutStep_eq_fast iterate_shortcutStep_eq_fast
  no_offset_one_of_phase)
open LinkAllHelpersResidual

section inv
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

/-- One shortcut step, with the step given by a linear side condition. -/
theorem st {a b : ℕ} (h : (a % 2 = 0 ∧ a = 2 * b) ∨ (a % 2 = 1 ∧ 3 * a + 1 = 2 * b)) :
    P a ↔ P b := by
  have hs : fastStep a = b := by
    unfold fastStep
    split_ifs <;> omega
  exact (inv a).trans (by rw [shortcutStep_eq_fast, hs])

theorem meet_imp {a b s t : ℕ} (hm : shortcutStep^[s] a = shortcutStep^[t] b) : P a → P b := by
  have hiff : P a ↔ P b := by
    calc P a ↔ P (shortcutStep^[s] a) := OneFamilyChainEndToEnd.label_iterate inv _ _
      _ ↔ P (shortcutStep^[t] b) := by rw [hm]
      _ ↔ P b := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm
  exact hiff.mp

theorem lv1 (j : ℕ) : P (4 * (1 + 64 * j) - 1) ↔ P (2 + 81 * j) := by
  calc P (4 * (1 + 64 * j) - 1) ↔ P (5 + 384 * j) := st inv (by omega)
    _ ↔ P (8 + 576 * j) := st inv (by omega)
    _ ↔ P (4 + 288 * j) := st inv (by omega)
    _ ↔ P (2 + 144 * j) := st inv (by omega)
    _ ↔ P (1 + 72 * j) := st inv (by omega)
    _ ↔ P (2 + 108 * j) := st inv (by omega)
    _ ↔ P (1 + 54 * j) := st inv (by omega)
    _ ↔ P (2 + 81 * j) := st inv (by omega)

theorem lg1 (j : ℕ) : P (4 * (1 + 36 * j) - 1) ↔ P (2 + 81 * j) := by
  calc P (4 * (1 + 36 * j) - 1) ↔ P (5 + 216 * j) := st inv (by omega)
    _ ↔ P (8 + 324 * j) := st inv (by omega)
    _ ↔ P (4 + 162 * j) := st inv (by omega)
    _ ↔ P (2 + 81 * j) := st inv (by omega)

theorem uv1 (j : ℕ) : P (8 * (1 + 64 * j) - 1) ↔ P (4 + 243 * j) := by
  calc P (8 * (1 + 64 * j) - 1) ↔ P (11 + 768 * j) := st inv (by omega)
    _ ↔ P (17 + 1152 * j) := st inv (by omega)
    _ ↔ P (26 + 1728 * j) := st inv (by omega)
    _ ↔ P (13 + 864 * j) := st inv (by omega)
    _ ↔ P (20 + 1296 * j) := st inv (by omega)
    _ ↔ P (10 + 648 * j) := st inv (by omega)
    _ ↔ P (5 + 324 * j) := st inv (by omega)
    _ ↔ P (8 + 486 * j) := st inv (by omega)
    _ ↔ P (4 + 243 * j) := st inv (by omega)

theorem ug1 (j : ℕ) : P (8 * (1 + 36 * j) - 1) ↔ P (20 + 729 * j) := by
  calc P (8 * (1 + 36 * j) - 1) ↔ P (11 + 432 * j) := st inv (by omega)
    _ ↔ P (17 + 648 * j) := st inv (by omega)
    _ ↔ P (26 + 972 * j) := st inv (by omega)
    _ ↔ P (13 + 486 * j) := st inv (by omega)
    _ ↔ P (20 + 729 * j) := st inv (by omega)

theorem link1 (j : ℕ) (hg : G P (1 + 36 * j))
    (hx : P (20 + 729 * j) → P (4 + 243 * j)) : G P (1 + 64 * j) := fun h =>
  (uv1 inv j).mpr (hx ((ug1 inv j).mp (hg ((lg1 inv j).mpr ((lv1 inv j).mp h)))))

theorem lv5 (j : ℕ) : P (4 * (5 + 64 * j) - 1) ↔ P (17 + 216 * j) := by
  calc P (4 * (5 + 64 * j) - 1) ↔ P (29 + 384 * j) := st inv (by omega)
    _ ↔ P (44 + 576 * j) := st inv (by omega)
    _ ↔ P (22 + 288 * j) := st inv (by omega)
    _ ↔ P (11 + 144 * j) := st inv (by omega)
    _ ↔ P (17 + 216 * j) := st inv (by omega)

theorem lg5 (j : ℕ) : P (4 * (2 + 24 * j) - 1) ↔ P (17 + 216 * j) := by
  calc P (4 * (2 + 24 * j) - 1) ↔ P (11 + 144 * j) := st inv (by omega)
    _ ↔ P (17 + 216 * j) := st inv (by omega)

theorem uv5 (j : ℕ) : P (8 * (5 + 64 * j) - 1) ↔ P (19 + 243 * j) := by
  calc P (8 * (5 + 64 * j) - 1) ↔ P (59 + 768 * j) := st inv (by omega)
    _ ↔ P (89 + 1152 * j) := st inv (by omega)
    _ ↔ P (134 + 1728 * j) := st inv (by omega)
    _ ↔ P (67 + 864 * j) := st inv (by omega)
    _ ↔ P (101 + 1296 * j) := st inv (by omega)
    _ ↔ P (152 + 1944 * j) := st inv (by omega)
    _ ↔ P (76 + 972 * j) := st inv (by omega)
    _ ↔ P (38 + 486 * j) := st inv (by omega)
    _ ↔ P (19 + 243 * j) := st inv (by omega)

theorem ug5 (j : ℕ) : P (8 * (2 + 24 * j) - 1) ↔ P (20 + 243 * j) := by
  calc P (8 * (2 + 24 * j) - 1) ↔ P (23 + 288 * j) := st inv (by omega)
    _ ↔ P (35 + 432 * j) := st inv (by omega)
    _ ↔ P (53 + 648 * j) := st inv (by omega)
    _ ↔ P (80 + 972 * j) := st inv (by omega)
    _ ↔ P (40 + 486 * j) := st inv (by omega)
    _ ↔ P (20 + 243 * j) := st inv (by omega)

theorem link5 (j : ℕ) (hg : G P (2 + 24 * j))
    (hx : P (20 + 243 * j) → P (19 + 243 * j)) : G P (5 + 64 * j) := fun h =>
  (uv5 inv j).mpr (hx ((ug5 inv j).mp (hg ((lg5 inv j).mpr ((lv5 inv j).mp h)))))

theorem lv9 (j : ℕ) : P (4 * (9 + 64 * j) - 1) ↔ P (8 + 54 * j) := by
  calc P (4 * (9 + 64 * j) - 1) ↔ P (53 + 384 * j) := st inv (by omega)
    _ ↔ P (80 + 576 * j) := st inv (by omega)
    _ ↔ P (40 + 288 * j) := st inv (by omega)
    _ ↔ P (20 + 144 * j) := st inv (by omega)
    _ ↔ P (10 + 72 * j) := st inv (by omega)
    _ ↔ P (5 + 36 * j) := st inv (by omega)
    _ ↔ P (8 + 54 * j) := st inv (by omega)

theorem lg9 (j : ℕ) : P (4 * (1 + 6 * j) - 1) ↔ P (8 + 54 * j) := by
  calc P (4 * (1 + 6 * j) - 1) ↔ P (5 + 36 * j) := st inv (by omega)
    _ ↔ P (8 + 54 * j) := st inv (by omega)

theorem uv9 (j : ℕ) : P (8 * (9 + 64 * j) - 1) ↔ P (103 + 729 * j) := by
  calc P (8 * (9 + 64 * j) - 1) ↔ P (107 + 768 * j) := st inv (by omega)
    _ ↔ P (161 + 1152 * j) := st inv (by omega)
    _ ↔ P (242 + 1728 * j) := st inv (by omega)
    _ ↔ P (121 + 864 * j) := st inv (by omega)
    _ ↔ P (182 + 1296 * j) := st inv (by omega)
    _ ↔ P (91 + 648 * j) := st inv (by omega)
    _ ↔ P (137 + 972 * j) := st inv (by omega)
    _ ↔ P (206 + 1458 * j) := st inv (by omega)
    _ ↔ P (103 + 729 * j) := st inv (by omega)

theorem ug9 (j : ℕ) : P (8 * (1 + 6 * j) - 1) ↔ P (13 + 81 * j) := by
  calc P (8 * (1 + 6 * j) - 1) ↔ P (11 + 72 * j) := st inv (by omega)
    _ ↔ P (17 + 108 * j) := st inv (by omega)
    _ ↔ P (26 + 162 * j) := st inv (by omega)
    _ ↔ P (13 + 81 * j) := st inv (by omega)

theorem link9 (j : ℕ) (hg : G P (1 + 6 * j))
    (hx : P (13 + 81 * j) → P (103 + 729 * j)) : G P (9 + 64 * j) := fun h =>
  (uv9 inv j).mpr (hx ((ug9 inv j).mp (hg ((lg9 inv j).mpr ((lv9 inv j).mp h)))))

theorem lv13 (j : ℕ) : P (4 * (13 + 64 * j) - 1) ↔ P (17 + 81 * j) := by
  calc P (4 * (13 + 64 * j) - 1) ↔ P (77 + 384 * j) := st inv (by omega)
    _ ↔ P (116 + 576 * j) := st inv (by omega)
    _ ↔ P (58 + 288 * j) := st inv (by omega)
    _ ↔ P (29 + 144 * j) := st inv (by omega)
    _ ↔ P (44 + 216 * j) := st inv (by omega)
    _ ↔ P (22 + 108 * j) := st inv (by omega)
    _ ↔ P (11 + 54 * j) := st inv (by omega)
    _ ↔ P (17 + 81 * j) := st inv (by omega)

theorem lg13 (j : ℕ) : P (4 * (2 + 9 * j) - 1) ↔ P (17 + 81 * j) := by
  calc P (4 * (2 + 9 * j) - 1) ↔ P (11 + 54 * j) := st inv (by omega)
    _ ↔ P (17 + 81 * j) := st inv (by omega)

theorem uv13 (j : ℕ) : P (8 * (13 + 64 * j) - 1) ↔ P (445 + 2187 * j) := by
  calc P (8 * (13 + 64 * j) - 1) ↔ P (155 + 768 * j) := st inv (by omega)
    _ ↔ P (233 + 1152 * j) := st inv (by omega)
    _ ↔ P (350 + 1728 * j) := st inv (by omega)
    _ ↔ P (175 + 864 * j) := st inv (by omega)
    _ ↔ P (263 + 1296 * j) := st inv (by omega)
    _ ↔ P (395 + 1944 * j) := st inv (by omega)
    _ ↔ P (593 + 2916 * j) := st inv (by omega)
    _ ↔ P (890 + 4374 * j) := st inv (by omega)
    _ ↔ P (445 + 2187 * j) := st inv (by omega)

theorem ug13 (j : ℕ) : P (8 * (2 + 9 * j) - 1) ↔ P (53 + 243 * j) := by
  calc P (8 * (2 + 9 * j) - 1) ↔ P (23 + 108 * j) := st inv (by omega)
    _ ↔ P (35 + 162 * j) := st inv (by omega)
    _ ↔ P (53 + 243 * j) := st inv (by omega)

theorem link13 (j : ℕ) (hg : G P (2 + 9 * j))
    (hx : P (53 + 243 * j) → P (445 + 2187 * j)) : G P (13 + 64 * j) := fun h =>
  (uv13 inv j).mpr (hx ((ug13 inv j).mp (hg ((lg13 inv j).mpr ((lv13 inv j).mp h)))))

theorem lv17 (j : ℕ) : P (4 * (17 + 64 * j) - 1) ↔ P (44 + 162 * j) := by
  calc P (4 * (17 + 64 * j) - 1) ↔ P (101 + 384 * j) := st inv (by omega)
    _ ↔ P (152 + 576 * j) := st inv (by omega)
    _ ↔ P (76 + 288 * j) := st inv (by omega)
    _ ↔ P (38 + 144 * j) := st inv (by omega)
    _ ↔ P (19 + 72 * j) := st inv (by omega)
    _ ↔ P (29 + 108 * j) := st inv (by omega)
    _ ↔ P (44 + 162 * j) := st inv (by omega)

theorem lg17 (j : ℕ) : P (4 * (5 + 18 * j) - 1) ↔ P (44 + 162 * j) := by
  calc P (4 * (5 + 18 * j) - 1) ↔ P (29 + 108 * j) := st inv (by omega)
    _ ↔ P (44 + 162 * j) := st inv (by omega)

theorem uv17 (j : ℕ) : P (8 * (17 + 64 * j) - 1) ↔ P (65 + 243 * j) := by
  calc P (8 * (17 + 64 * j) - 1) ↔ P (203 + 768 * j) := st inv (by omega)
    _ ↔ P (305 + 1152 * j) := st inv (by omega)
    _ ↔ P (458 + 1728 * j) := st inv (by omega)
    _ ↔ P (229 + 864 * j) := st inv (by omega)
    _ ↔ P (344 + 1296 * j) := st inv (by omega)
    _ ↔ P (172 + 648 * j) := st inv (by omega)
    _ ↔ P (86 + 324 * j) := st inv (by omega)
    _ ↔ P (43 + 162 * j) := st inv (by omega)
    _ ↔ P (65 + 243 * j) := st inv (by omega)

theorem ug17 (j : ℕ) : P (8 * (5 + 18 * j) - 1) ↔ P (67 + 243 * j) := by
  calc P (8 * (5 + 18 * j) - 1) ↔ P (59 + 216 * j) := st inv (by omega)
    _ ↔ P (89 + 324 * j) := st inv (by omega)
    _ ↔ P (134 + 486 * j) := st inv (by omega)
    _ ↔ P (67 + 243 * j) := st inv (by omega)

theorem link17 (j : ℕ) (hg : G P (5 + 18 * j))
    (hx : P (67 + 243 * j) → P (65 + 243 * j)) : G P (17 + 64 * j) := fun h =>
  (uv17 inv j).mpr (hx ((ug17 inv j).mp (hg ((lg17 inv j).mpr ((lv17 inv j).mp h)))))

theorem lv21 (j : ℕ) : P (4 * (21 + 64 * j) - 1) ↔ P (71 + 216 * j) := by
  calc P (4 * (21 + 64 * j) - 1) ↔ P (125 + 384 * j) := st inv (by omega)
    _ ↔ P (188 + 576 * j) := st inv (by omega)
    _ ↔ P (94 + 288 * j) := st inv (by omega)
    _ ↔ P (47 + 144 * j) := st inv (by omega)
    _ ↔ P (71 + 216 * j) := st inv (by omega)

theorem lg21 (j : ℕ) : P (4 * (8 + 24 * j) - 1) ↔ P (71 + 216 * j) := by
  calc P (4 * (8 + 24 * j) - 1) ↔ P (47 + 144 * j) := st inv (by omega)
    _ ↔ P (71 + 216 * j) := st inv (by omega)

theorem uv21 (j : ℕ) : P (8 * (21 + 64 * j) - 1) ↔ P (719 + 2187 * j) := by
  calc P (8 * (21 + 64 * j) - 1) ↔ P (251 + 768 * j) := st inv (by omega)
    _ ↔ P (377 + 1152 * j) := st inv (by omega)
    _ ↔ P (566 + 1728 * j) := st inv (by omega)
    _ ↔ P (283 + 864 * j) := st inv (by omega)
    _ ↔ P (425 + 1296 * j) := st inv (by omega)
    _ ↔ P (638 + 1944 * j) := st inv (by omega)
    _ ↔ P (319 + 972 * j) := st inv (by omega)
    _ ↔ P (479 + 1458 * j) := st inv (by omega)
    _ ↔ P (719 + 2187 * j) := st inv (by omega)

theorem ug21 (j : ℕ) : P (8 * (8 + 24 * j) - 1) ↔ P (728 + 2187 * j) := by
  calc P (8 * (8 + 24 * j) - 1) ↔ P (95 + 288 * j) := st inv (by omega)
    _ ↔ P (143 + 432 * j) := st inv (by omega)
    _ ↔ P (215 + 648 * j) := st inv (by omega)
    _ ↔ P (323 + 972 * j) := st inv (by omega)
    _ ↔ P (485 + 1458 * j) := st inv (by omega)
    _ ↔ P (728 + 2187 * j) := st inv (by omega)

theorem link21 (j : ℕ) (hg : G P (8 + 24 * j))
    (hx : P (728 + 2187 * j) → P (719 + 2187 * j)) : G P (21 + 64 * j) := fun h =>
  (uv21 inv j).mpr (hx ((ug21 inv j).mp (hg ((lg21 inv j).mpr ((lv21 inv j).mp h)))))

theorem lv25 (j : ℕ) : P (4 * (25 + 64 * j) - 1) ↔ P (11 + 27 * j) := by
  calc P (4 * (25 + 64 * j) - 1) ↔ P (149 + 384 * j) := st inv (by omega)
    _ ↔ P (224 + 576 * j) := st inv (by omega)
    _ ↔ P (112 + 288 * j) := st inv (by omega)
    _ ↔ P (56 + 144 * j) := st inv (by omega)
    _ ↔ P (28 + 72 * j) := st inv (by omega)
    _ ↔ P (14 + 36 * j) := st inv (by omega)
    _ ↔ P (7 + 18 * j) := st inv (by omega)
    _ ↔ P (11 + 27 * j) := st inv (by omega)

theorem lg25 (j : ℕ) : P (4 * (5 + 12 * j) - 1) ↔ P (11 + 27 * j) := by
  calc P (4 * (5 + 12 * j) - 1) ↔ P (29 + 72 * j) := st inv (by omega)
    _ ↔ P (44 + 108 * j) := st inv (by omega)
    _ ↔ P (22 + 54 * j) := st inv (by omega)
    _ ↔ P (11 + 27 * j) := st inv (by omega)

theorem uv25 (j : ℕ) : P (8 * (25 + 64 * j) - 1) ↔ P (95 + 243 * j) := by
  calc P (8 * (25 + 64 * j) - 1) ↔ P (299 + 768 * j) := st inv (by omega)
    _ ↔ P (449 + 1152 * j) := st inv (by omega)
    _ ↔ P (674 + 1728 * j) := st inv (by omega)
    _ ↔ P (337 + 864 * j) := st inv (by omega)
    _ ↔ P (506 + 1296 * j) := st inv (by omega)
    _ ↔ P (253 + 648 * j) := st inv (by omega)
    _ ↔ P (380 + 972 * j) := st inv (by omega)
    _ ↔ P (190 + 486 * j) := st inv (by omega)
    _ ↔ P (95 + 243 * j) := st inv (by omega)

theorem ug25 (j : ℕ) : P (8 * (5 + 12 * j) - 1) ↔ P (101 + 243 * j) := by
  calc P (8 * (5 + 12 * j) - 1) ↔ P (59 + 144 * j) := st inv (by omega)
    _ ↔ P (89 + 216 * j) := st inv (by omega)
    _ ↔ P (134 + 324 * j) := st inv (by omega)
    _ ↔ P (67 + 162 * j) := st inv (by omega)
    _ ↔ P (101 + 243 * j) := st inv (by omega)

theorem link25 (j : ℕ) (hg : G P (5 + 12 * j))
    (hx : P (101 + 243 * j) → P (95 + 243 * j)) : G P (25 + 64 * j) := fun h =>
  (uv25 inv j).mpr (hx ((ug25 inv j).mp (hg ((lg25 inv j).mpr ((lv25 inv j).mp h)))))

theorem lv29 (j : ℕ) : P (4 * (29 + 64 * j) - 1) ↔ P (98 + 216 * j) := by
  calc P (4 * (29 + 64 * j) - 1) ↔ P (173 + 384 * j) := st inv (by omega)
    _ ↔ P (260 + 576 * j) := st inv (by omega)
    _ ↔ P (130 + 288 * j) := st inv (by omega)
    _ ↔ P (65 + 144 * j) := st inv (by omega)
    _ ↔ P (98 + 216 * j) := st inv (by omega)

theorem lg29 (j : ℕ) : P (4 * (11 + 24 * j) - 1) ↔ P (98 + 216 * j) := by
  calc P (4 * (11 + 24 * j) - 1) ↔ P (65 + 144 * j) := st inv (by omega)
    _ ↔ P (98 + 216 * j) := st inv (by omega)

theorem uv29 (j : ℕ) : P (8 * (29 + 64 * j) - 1) ↔ P (992 + 2187 * j) := by
  calc P (8 * (29 + 64 * j) - 1) ↔ P (347 + 768 * j) := st inv (by omega)
    _ ↔ P (521 + 1152 * j) := st inv (by omega)
    _ ↔ P (782 + 1728 * j) := st inv (by omega)
    _ ↔ P (391 + 864 * j) := st inv (by omega)
    _ ↔ P (587 + 1296 * j) := st inv (by omega)
    _ ↔ P (881 + 1944 * j) := st inv (by omega)
    _ ↔ P (1322 + 2916 * j) := st inv (by omega)
    _ ↔ P (661 + 1458 * j) := st inv (by omega)
    _ ↔ P (992 + 2187 * j) := st inv (by omega)

theorem ug29 (j : ℕ) : P (8 * (11 + 24 * j) - 1) ↔ P (37 + 81 * j) := by
  calc P (8 * (11 + 24 * j) - 1) ↔ P (131 + 288 * j) := st inv (by omega)
    _ ↔ P (197 + 432 * j) := st inv (by omega)
    _ ↔ P (296 + 648 * j) := st inv (by omega)
    _ ↔ P (148 + 324 * j) := st inv (by omega)
    _ ↔ P (74 + 162 * j) := st inv (by omega)
    _ ↔ P (37 + 81 * j) := st inv (by omega)

theorem link29 (j : ℕ) (hg : G P (11 + 24 * j))
    (hx : P (37 + 81 * j) → P (992 + 2187 * j)) : G P (29 + 64 * j) := fun h =>
  (uv29 inv j).mpr (hx ((ug29 inv j).mp (hg ((lg29 inv j).mpr ((lv29 inv j).mp h)))))

theorem lv33 (j : ℕ) : P (4 * (33 + 64 * j) - 1) ↔ P (56 + 108 * j) := by
  calc P (4 * (33 + 64 * j) - 1) ↔ P (197 + 384 * j) := st inv (by omega)
    _ ↔ P (296 + 576 * j) := st inv (by omega)
    _ ↔ P (148 + 288 * j) := st inv (by omega)
    _ ↔ P (74 + 144 * j) := st inv (by omega)
    _ ↔ P (37 + 72 * j) := st inv (by omega)
    _ ↔ P (56 + 108 * j) := st inv (by omega)

theorem lg33 (j : ℕ) : P (4 * (25 + 48 * j) - 1) ↔ P (56 + 108 * j) := by
  calc P (4 * (25 + 48 * j) - 1) ↔ P (149 + 288 * j) := st inv (by omega)
    _ ↔ P (224 + 432 * j) := st inv (by omega)
    _ ↔ P (112 + 216 * j) := st inv (by omega)
    _ ↔ P (56 + 108 * j) := st inv (by omega)

theorem uv33 (j : ℕ) : P (8 * (33 + 64 * j) - 1) ↔ P (377 + 729 * j) := by
  calc P (8 * (33 + 64 * j) - 1) ↔ P (395 + 768 * j) := st inv (by omega)
    _ ↔ P (593 + 1152 * j) := st inv (by omega)
    _ ↔ P (890 + 1728 * j) := st inv (by omega)
    _ ↔ P (445 + 864 * j) := st inv (by omega)
    _ ↔ P (668 + 1296 * j) := st inv (by omega)
    _ ↔ P (334 + 648 * j) := st inv (by omega)
    _ ↔ P (167 + 324 * j) := st inv (by omega)
    _ ↔ P (251 + 486 * j) := st inv (by omega)
    _ ↔ P (377 + 729 * j) := st inv (by omega)

theorem ug33 (j : ℕ) : P (8 * (25 + 48 * j) - 1) ↔ P (380 + 729 * j) := by
  calc P (8 * (25 + 48 * j) - 1) ↔ P (299 + 576 * j) := st inv (by omega)
    _ ↔ P (449 + 864 * j) := st inv (by omega)
    _ ↔ P (674 + 1296 * j) := st inv (by omega)
    _ ↔ P (337 + 648 * j) := st inv (by omega)
    _ ↔ P (506 + 972 * j) := st inv (by omega)
    _ ↔ P (253 + 486 * j) := st inv (by omega)
    _ ↔ P (380 + 729 * j) := st inv (by omega)

theorem link33 (j : ℕ) (hg : G P (25 + 48 * j))
    (hx : P (380 + 729 * j) → P (377 + 729 * j)) : G P (33 + 64 * j) := fun h =>
  (uv33 inv j).mpr (hx ((ug33 inv j).mp (hg ((lg33 inv j).mpr ((lv33 inv j).mp h)))))

theorem lv37 (j : ℕ) : P (4 * (37 + 64 * j) - 1) ↔ P (125 + 216 * j) := by
  calc P (4 * (37 + 64 * j) - 1) ↔ P (221 + 384 * j) := st inv (by omega)
    _ ↔ P (332 + 576 * j) := st inv (by omega)
    _ ↔ P (166 + 288 * j) := st inv (by omega)
    _ ↔ P (83 + 144 * j) := st inv (by omega)
    _ ↔ P (125 + 216 * j) := st inv (by omega)

theorem lg37 (j : ℕ) : P (4 * (14 + 24 * j) - 1) ↔ P (125 + 216 * j) := by
  calc P (4 * (14 + 24 * j) - 1) ↔ P (83 + 144 * j) := st inv (by omega)
    _ ↔ P (125 + 216 * j) := st inv (by omega)

theorem uv37 (j : ℕ) : P (8 * (37 + 64 * j) - 1) ↔ P (422 + 729 * j) := by
  calc P (8 * (37 + 64 * j) - 1) ↔ P (443 + 768 * j) := st inv (by omega)
    _ ↔ P (665 + 1152 * j) := st inv (by omega)
    _ ↔ P (998 + 1728 * j) := st inv (by omega)
    _ ↔ P (499 + 864 * j) := st inv (by omega)
    _ ↔ P (749 + 1296 * j) := st inv (by omega)
    _ ↔ P (1124 + 1944 * j) := st inv (by omega)
    _ ↔ P (562 + 972 * j) := st inv (by omega)
    _ ↔ P (281 + 486 * j) := st inv (by omega)
    _ ↔ P (422 + 729 * j) := st inv (by omega)

theorem ug37 (j : ℕ) : P (8 * (14 + 24 * j) - 1) ↔ P (425 + 729 * j) := by
  calc P (8 * (14 + 24 * j) - 1) ↔ P (167 + 288 * j) := st inv (by omega)
    _ ↔ P (251 + 432 * j) := st inv (by omega)
    _ ↔ P (377 + 648 * j) := st inv (by omega)
    _ ↔ P (566 + 972 * j) := st inv (by omega)
    _ ↔ P (283 + 486 * j) := st inv (by omega)
    _ ↔ P (425 + 729 * j) := st inv (by omega)

theorem link37 (j : ℕ) (hg : G P (14 + 24 * j))
    (hx : P (425 + 729 * j) → P (422 + 729 * j)) : G P (37 + 64 * j) := fun h =>
  (uv37 inv j).mpr (hx ((ug37 inv j).mp (hg ((lg37 inv j).mpr ((lv37 inv j).mp h)))))

theorem lv41 (j : ℕ) : P (4 * (41 + 64 * j) - 1) ↔ P (35 + 54 * j) := by
  calc P (4 * (41 + 64 * j) - 1) ↔ P (245 + 384 * j) := st inv (by omega)
    _ ↔ P (368 + 576 * j) := st inv (by omega)
    _ ↔ P (184 + 288 * j) := st inv (by omega)
    _ ↔ P (92 + 144 * j) := st inv (by omega)
    _ ↔ P (46 + 72 * j) := st inv (by omega)
    _ ↔ P (23 + 36 * j) := st inv (by omega)
    _ ↔ P (35 + 54 * j) := st inv (by omega)

theorem lg41 (j : ℕ) : P (4 * (4 + 6 * j) - 1) ↔ P (35 + 54 * j) := by
  calc P (4 * (4 + 6 * j) - 1) ↔ P (23 + 36 * j) := st inv (by omega)
    _ ↔ P (35 + 54 * j) := st inv (by omega)

theorem uv41 (j : ℕ) : P (8 * (41 + 64 * j) - 1) ↔ P (1403 + 2187 * j) := by
  calc P (8 * (41 + 64 * j) - 1) ↔ P (491 + 768 * j) := st inv (by omega)
    _ ↔ P (737 + 1152 * j) := st inv (by omega)
    _ ↔ P (1106 + 1728 * j) := st inv (by omega)
    _ ↔ P (553 + 864 * j) := st inv (by omega)
    _ ↔ P (830 + 1296 * j) := st inv (by omega)
    _ ↔ P (415 + 648 * j) := st inv (by omega)
    _ ↔ P (623 + 972 * j) := st inv (by omega)
    _ ↔ P (935 + 1458 * j) := st inv (by omega)
    _ ↔ P (1403 + 2187 * j) := st inv (by omega)

theorem ug41 (j : ℕ) : P (8 * (4 + 6 * j) - 1) ↔ P (161 + 243 * j) := by
  calc P (8 * (4 + 6 * j) - 1) ↔ P (47 + 72 * j) := st inv (by omega)
    _ ↔ P (71 + 108 * j) := st inv (by omega)
    _ ↔ P (107 + 162 * j) := st inv (by omega)
    _ ↔ P (161 + 243 * j) := st inv (by omega)

theorem link41 (j : ℕ) (hg : G P (4 + 6 * j))
    (hx : P (161 + 243 * j) → P (1403 + 2187 * j)) : G P (41 + 64 * j) := fun h =>
  (uv41 inv j).mpr (hx ((ug41 inv j).mp (hg ((lg41 inv j).mpr ((lv41 inv j).mp h)))))

theorem lv45 (j : ℕ) : P (4 * (45 + 64 * j) - 1) ↔ P (152 + 216 * j) := by
  calc P (4 * (45 + 64 * j) - 1) ↔ P (269 + 384 * j) := st inv (by omega)
    _ ↔ P (404 + 576 * j) := st inv (by omega)
    _ ↔ P (202 + 288 * j) := st inv (by omega)
    _ ↔ P (101 + 144 * j) := st inv (by omega)
    _ ↔ P (152 + 216 * j) := st inv (by omega)

theorem lg45 (j : ℕ) : P (4 * (17 + 24 * j) - 1) ↔ P (152 + 216 * j) := by
  calc P (4 * (17 + 24 * j) - 1) ↔ P (101 + 144 * j) := st inv (by omega)
    _ ↔ P (152 + 216 * j) := st inv (by omega)

theorem uv45 (j : ℕ) : P (8 * (45 + 64 * j) - 1) ↔ P (4616 + 6561 * j) := by
  calc P (8 * (45 + 64 * j) - 1) ↔ P (539 + 768 * j) := st inv (by omega)
    _ ↔ P (809 + 1152 * j) := st inv (by omega)
    _ ↔ P (1214 + 1728 * j) := st inv (by omega)
    _ ↔ P (607 + 864 * j) := st inv (by omega)
    _ ↔ P (911 + 1296 * j) := st inv (by omega)
    _ ↔ P (1367 + 1944 * j) := st inv (by omega)
    _ ↔ P (2051 + 2916 * j) := st inv (by omega)
    _ ↔ P (3077 + 4374 * j) := st inv (by omega)
    _ ↔ P (4616 + 6561 * j) := st inv (by omega)

theorem ug45 (j : ℕ) : P (8 * (17 + 24 * j) - 1) ↔ P (172 + 243 * j) := by
  calc P (8 * (17 + 24 * j) - 1) ↔ P (203 + 288 * j) := st inv (by omega)
    _ ↔ P (305 + 432 * j) := st inv (by omega)
    _ ↔ P (458 + 648 * j) := st inv (by omega)
    _ ↔ P (229 + 324 * j) := st inv (by omega)
    _ ↔ P (344 + 486 * j) := st inv (by omega)
    _ ↔ P (172 + 243 * j) := st inv (by omega)

theorem link45 (j : ℕ) (hg : G P (17 + 24 * j))
    (hx : P (172 + 243 * j) → P (4616 + 6561 * j)) : G P (45 + 64 * j) := fun h =>
  (uv45 inv j).mpr (hx ((ug45 inv j).mp (hg ((lg45 inv j).mpr ((lv45 inv j).mp h)))))

theorem lv49 (j : ℕ) : P (4 * (49 + 64 * j) - 1) ↔ P (125 + 162 * j) := by
  calc P (4 * (49 + 64 * j) - 1) ↔ P (293 + 384 * j) := st inv (by omega)
    _ ↔ P (440 + 576 * j) := st inv (by omega)
    _ ↔ P (220 + 288 * j) := st inv (by omega)
    _ ↔ P (110 + 144 * j) := st inv (by omega)
    _ ↔ P (55 + 72 * j) := st inv (by omega)
    _ ↔ P (83 + 108 * j) := st inv (by omega)
    _ ↔ P (125 + 162 * j) := st inv (by omega)

theorem lg49 (j : ℕ) : P (4 * (14 + 18 * j) - 1) ↔ P (125 + 162 * j) := by
  calc P (4 * (14 + 18 * j) - 1) ↔ P (83 + 108 * j) := st inv (by omega)
    _ ↔ P (125 + 162 * j) := st inv (by omega)

theorem uv49 (j : ℕ) : P (8 * (49 + 64 * j) - 1) ↔ P (62 + 81 * j) := by
  calc P (8 * (49 + 64 * j) - 1) ↔ P (587 + 768 * j) := st inv (by omega)
    _ ↔ P (881 + 1152 * j) := st inv (by omega)
    _ ↔ P (1322 + 1728 * j) := st inv (by omega)
    _ ↔ P (661 + 864 * j) := st inv (by omega)
    _ ↔ P (992 + 1296 * j) := st inv (by omega)
    _ ↔ P (496 + 648 * j) := st inv (by omega)
    _ ↔ P (248 + 324 * j) := st inv (by omega)
    _ ↔ P (124 + 162 * j) := st inv (by omega)
    _ ↔ P (62 + 81 * j) := st inv (by omega)

theorem ug49 (j : ℕ) : P (8 * (14 + 18 * j) - 1) ↔ P (566 + 729 * j) := by
  calc P (8 * (14 + 18 * j) - 1) ↔ P (167 + 216 * j) := st inv (by omega)
    _ ↔ P (251 + 324 * j) := st inv (by omega)
    _ ↔ P (377 + 486 * j) := st inv (by omega)
    _ ↔ P (566 + 729 * j) := st inv (by omega)

theorem link49 (j : ℕ) (hg : G P (14 + 18 * j))
    (hx : P (566 + 729 * j) → P (62 + 81 * j)) : G P (49 + 64 * j) := fun h =>
  (uv49 inv j).mpr (hx ((ug49 inv j).mp (hg ((lg49 inv j).mpr ((lv49 inv j).mp h)))))

theorem lv53 (j : ℕ) : P (4 * (53 + 64 * j) - 1) ↔ P (179 + 216 * j) := by
  calc P (4 * (53 + 64 * j) - 1) ↔ P (317 + 384 * j) := st inv (by omega)
    _ ↔ P (476 + 576 * j) := st inv (by omega)
    _ ↔ P (238 + 288 * j) := st inv (by omega)
    _ ↔ P (119 + 144 * j) := st inv (by omega)
    _ ↔ P (179 + 216 * j) := st inv (by omega)

theorem lg53 (j : ℕ) : P (4 * (20 + 24 * j) - 1) ↔ P (179 + 216 * j) := by
  calc P (4 * (20 + 24 * j) - 1) ↔ P (119 + 144 * j) := st inv (by omega)
    _ ↔ P (179 + 216 * j) := st inv (by omega)

theorem uv53 (j : ℕ) : P (8 * (53 + 64 * j) - 1) ↔ P (604 + 729 * j) := by
  calc P (8 * (53 + 64 * j) - 1) ↔ P (635 + 768 * j) := st inv (by omega)
    _ ↔ P (953 + 1152 * j) := st inv (by omega)
    _ ↔ P (1430 + 1728 * j) := st inv (by omega)
    _ ↔ P (715 + 864 * j) := st inv (by omega)
    _ ↔ P (1073 + 1296 * j) := st inv (by omega)
    _ ↔ P (1610 + 1944 * j) := st inv (by omega)
    _ ↔ P (805 + 972 * j) := st inv (by omega)
    _ ↔ P (1208 + 1458 * j) := st inv (by omega)
    _ ↔ P (604 + 729 * j) := st inv (by omega)

theorem ug53 (j : ℕ) : P (8 * (20 + 24 * j) - 1) ↔ P (607 + 729 * j) := by
  calc P (8 * (20 + 24 * j) - 1) ↔ P (239 + 288 * j) := st inv (by omega)
    _ ↔ P (359 + 432 * j) := st inv (by omega)
    _ ↔ P (539 + 648 * j) := st inv (by omega)
    _ ↔ P (809 + 972 * j) := st inv (by omega)
    _ ↔ P (1214 + 1458 * j) := st inv (by omega)
    _ ↔ P (607 + 729 * j) := st inv (by omega)

theorem link53 (j : ℕ) (hg : G P (20 + 24 * j))
    (hx : P (607 + 729 * j) → P (604 + 729 * j)) : G P (53 + 64 * j) := fun h =>
  (uv53 inv j).mpr (hx ((ug53 inv j).mp (hg ((lg53 inv j).mpr ((lv53 inv j).mp h)))))

theorem lv57 (j : ℕ) : P (4 * (57 + 64 * j) - 1) ↔ P (8 + 9 * j) := by
  calc P (4 * (57 + 64 * j) - 1) ↔ P (341 + 384 * j) := st inv (by omega)
    _ ↔ P (512 + 576 * j) := st inv (by omega)
    _ ↔ P (256 + 288 * j) := st inv (by omega)
    _ ↔ P (128 + 144 * j) := st inv (by omega)
    _ ↔ P (64 + 72 * j) := st inv (by omega)
    _ ↔ P (32 + 36 * j) := st inv (by omega)
    _ ↔ P (16 + 18 * j) := st inv (by omega)
    _ ↔ P (8 + 9 * j) := st inv (by omega)

theorem lg57 (j : ℕ) : P (4 * (1 + 1 * j) - 1) ↔ P (8 + 9 * j) := by
  calc P (4 * (1 + 1 * j) - 1) ↔ P (5 + 6 * j) := st inv (by omega)
    _ ↔ P (8 + 9 * j) := st inv (by omega)

theorem uv57 (j : ℕ) : P (8 * (57 + 64 * j) - 1) ↔ P (650 + 729 * j) := by
  calc P (8 * (57 + 64 * j) - 1) ↔ P (683 + 768 * j) := st inv (by omega)
    _ ↔ P (1025 + 1152 * j) := st inv (by omega)
    _ ↔ P (1538 + 1728 * j) := st inv (by omega)
    _ ↔ P (769 + 864 * j) := st inv (by omega)
    _ ↔ P (1154 + 1296 * j) := st inv (by omega)
    _ ↔ P (577 + 648 * j) := st inv (by omega)
    _ ↔ P (866 + 972 * j) := st inv (by omega)
    _ ↔ P (433 + 486 * j) := st inv (by omega)
    _ ↔ P (650 + 729 * j) := st inv (by omega)

theorem ug57 (j : ℕ) : P (8 * (1 + 1 * j) - 1) ↔ P (26 + 27 * j) := by
  calc P (8 * (1 + 1 * j) - 1) ↔ P (11 + 12 * j) := st inv (by omega)
    _ ↔ P (17 + 18 * j) := st inv (by omega)
    _ ↔ P (26 + 27 * j) := st inv (by omega)

theorem link57 (j : ℕ) (hg : G P (1 + 1 * j))
    (hx : P (26 + 27 * j) → P (650 + 729 * j)) : G P (57 + 64 * j) := fun h =>
  (uv57 inv j).mpr (hx ((ug57 inv j).mp (hg ((lg57 inv j).mpr ((lv57 inv j).mp h)))))

theorem lv61 (j : ℕ) : P (4 * (61 + 64 * j) - 1) ↔ P (206 + 216 * j) := by
  calc P (4 * (61 + 64 * j) - 1) ↔ P (365 + 384 * j) := st inv (by omega)
    _ ↔ P (548 + 576 * j) := st inv (by omega)
    _ ↔ P (274 + 288 * j) := st inv (by omega)
    _ ↔ P (137 + 144 * j) := st inv (by omega)
    _ ↔ P (206 + 216 * j) := st inv (by omega)

theorem lg61 (j : ℕ) : P (4 * (23 + 24 * j) - 1) ↔ P (206 + 216 * j) := by
  calc P (4 * (23 + 24 * j) - 1) ↔ P (137 + 144 * j) := st inv (by omega)
    _ ↔ P (206 + 216 * j) := st inv (by omega)

theorem uv61 (j : ℕ) : P (8 * (61 + 64 * j) - 1) ↔ P (695 + 729 * j) := by
  calc P (8 * (61 + 64 * j) - 1) ↔ P (731 + 768 * j) := st inv (by omega)
    _ ↔ P (1097 + 1152 * j) := st inv (by omega)
    _ ↔ P (1646 + 1728 * j) := st inv (by omega)
    _ ↔ P (823 + 864 * j) := st inv (by omega)
    _ ↔ P (1235 + 1296 * j) := st inv (by omega)
    _ ↔ P (1853 + 1944 * j) := st inv (by omega)
    _ ↔ P (2780 + 2916 * j) := st inv (by omega)
    _ ↔ P (1390 + 1458 * j) := st inv (by omega)
    _ ↔ P (695 + 729 * j) := st inv (by omega)

theorem ug61 (j : ℕ) : P (8 * (23 + 24 * j) - 1) ↔ P (233 + 243 * j) := by
  calc P (8 * (23 + 24 * j) - 1) ↔ P (275 + 288 * j) := st inv (by omega)
    _ ↔ P (413 + 432 * j) := st inv (by omega)
    _ ↔ P (620 + 648 * j) := st inv (by omega)
    _ ↔ P (310 + 324 * j) := st inv (by omega)
    _ ↔ P (155 + 162 * j) := st inv (by omega)
    _ ↔ P (233 + 243 * j) := st inv (by omega)

theorem link61 (j : ℕ) (hg : G P (23 + 24 * j))
    (hx : P (233 + 243 * j) → P (695 + 729 * j)) : G P (61 + 64 * j) := fun h =>
  (uv61 inv j).mpr (hx ((ug61 inv j).mp (hg ((lg61 inv j).mpr ((lv61 inv j).mp h)))))

end inv

/-- `v = r + 64 j`, `j ≥ 1`, and the orbits of `h₀ + h₁ j` and `u₀ + u₁ j` meet. -/
def Cls (r h₁ h₀ u₁ u₀ v : ℕ) : Prop :=
  ∃ j s t : ℕ, 0 < j ∧ v = r + 64 * j ∧
    shortcutStep^[s] (h₀ + h₁ * j) = shortcutStep^[t] (u₀ + u₁ * j)

/-- The meeting family over the sixteen classes `r ≡ 1 (mod 4)` modulo 64. -/
def MeetSixtyFour (v : ℕ) : Prop :=
  Cls 1 729 20 243 4 v ∨
    Cls 5 243 20 243 19 v ∨
    Cls 9 81 13 729 103 v ∨
    Cls 13 243 53 2187 445 v ∨
    Cls 17 243 67 243 65 v ∨
    Cls 21 2187 728 2187 719 v ∨
    Cls 25 243 101 243 95 v ∨
    Cls 29 81 37 2187 992 v ∨
    Cls 33 729 380 729 377 v ∨
    Cls 37 729 425 729 422 v ∨
    Cls 41 243 161 2187 1403 v ∨
    Cls 45 243 172 6561 4616 v ∨
    Cls 49 729 566 81 62 v ∨
    Cls 53 729 607 729 604 v ∨
    Cls 57 27 26 729 650 v ∨
    Cls 61 243 233 729 695 v

theorem meetSixtyFour_strong : StrongHelper MeetSixtyFour := by
  intro P inv w h ih
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link1 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link5 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link9 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link13 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link17 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link21 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link25 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link29 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link33 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link37 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link41 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link45 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link49 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link53 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link57 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)
  · obtain ⟨j, s, t, hj, rfl, hm⟩ := h
    exact link61 inv j (ih _ (by omega) (by omega)) (meet_imp inv hm)

/-- The residual set after the meeting family. -/
def EGCore64 (w : ℕ) : Prop := EGCore w ∧ ¬ MeetSixtyFour w

/-- **Collatz ⇔ the one-step link on `EGCore64`.** -/
theorem collatz_iff_link_on_EGCore64 :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ w, EGCore64 w → ReachesOne (4 * w - 1) → ReachesOne (8 * w - 1) := by
  have hX : StrongHelper (fun w => AllHelpers w ∨ MeetSixtyFour w) := by
    intro P inv w h ih
    rcases h with h | h
    · exact strongHelper_all P inv w h ih
    · exact meetSixtyFour_strong P inv w h ih
  rw [collatz_iff_link_off hX]
  constructor
  · intro H w h
    exact H w h.1.1 (fun hh => hh.elim h.1.2 h.2)
  · intro H w a b
    exact H w ⟨⟨a, fun hh => b (Or.inl hh)⟩, fun hh => b (Or.inr hh)⟩

/-- In the class `33 mod 64` a member of the residual set has a pair `(U + 3, U)` that never
meets; the other fifteen classes read the same way from `MeetSixtyFour`. -/
theorem odd_core_never_meets {j : ℕ} (hj : 0 < j) (h : EGCore64 (33 + 64 * j)) (s t : ℕ) :
    shortcutStep^[s] (380 + 729 * j) ≠ shortcutStep^[t] (377 + 729 * j) := by
  intro hm
  refine h.2 ?_
  iterate 8 right
  left
  exact ⟨j, s, t, hj, rfl, hm⟩

/-! ### A member of `EG` in the family -/

private theorem step_chain {f : ℕ → ℕ} {a b c m n k : ℕ}
    (hk : n + m = k) (h1 : f^[m] a = b) (h2 : f^[n] b = c) : f^[k] a = c := by
  rw [← hk, Function.iterate_add_apply, h1, h2]

private theorem wL : fastStep^[93] 643 = 1 := by
  have c1 : fastStep^[20] 643 = 2 := rfl
  have c2 : fastStep^[40] 643 = 2 :=
    step_chain rfl c1 (show fastStep^[20] 2 = 2 from rfl)
  have c3 : fastStep^[60] 643 = 2 :=
    step_chain rfl c2 (show fastStep^[20] 2 = 2 from rfl)
  have c4 : fastStep^[80] 643 = 2 :=
    step_chain rfl c3 (show fastStep^[20] 2 = 2 from rfl)
  have c5 : fastStep^[93] 643 = 1 :=
    step_chain rfl c4 (show fastStep^[13] 2 = 1 from rfl)
  exact c5

private theorem wU : fastStep^[94] 1287 = 2 := by
  have c1 : fastStep^[20] 1287 = 218 := rfl
  have c2 : fastStep^[40] 1287 = 350 :=
    step_chain rfl c1 (show fastStep^[20] 218 = 350 from rfl)
  have c3 : fastStep^[60] 1287 = 1619 :=
    step_chain rfl c2 (show fastStep^[20] 350 = 1619 from rfl)
  have c4 : fastStep^[80] 1287 = 92 :=
    step_chain rfl c3 (show fastStep^[20] 1619 = 92 from rfl)
  have c5 : fastStep^[94] 1287 = 2 :=
    step_chain rfl c4 (show fastStep^[14] 92 = 2 from rfl)
  exact c5

/-- `161 = 33 + 64 · 2 ∈ EG` lies in `MeetSixtyFour` (`T^18 1838 = T^18 1835`). -/
theorem strict_meetSixtyFour : ∃ w, EG w ∧ MeetSixtyFour w := by
  refine ⟨161, ⟨by decide, by decide, ⟨0, 161, by decide, by decide, by decide⟩, ?_⟩, ?_⟩
  · exact no_offset_one_of_phase (K := 93) wL wU
  · iterate 8 right
    left
    refine ⟨2, 18, 18, by decide, by decide, ?_⟩
    rw [iterate_shortcutStep_eq_fast, iterate_shortcutStep_eq_fast]
    rfl

#print axioms collatz_iff_link_on_EGCore64
#print axioms strict_meetSixtyFour

end CollatzConjecture.LinkOddSixtyFour
