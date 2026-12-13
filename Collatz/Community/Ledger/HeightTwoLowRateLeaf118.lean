/-!
Low-rate ordinary leaf example for 118 (n-dfa674b2cc, think-a079837e3b73).

Standalone, no imports.  `T` is the shortcut Collatz map.
For `c t = 118 + 288 * (1457 + 4096*t)` and helper
`D t = 19675 + 55296*t` (91 mod 144, the true low-rate ordinary
residue, rate 81000), both contacts and the helper merged identity
hold for every `t`.  Census arithmetic: low-rate leaves at depth 14
cover 119/16384 (118) and 111/16384 (226), each < 1/100; the
82-mod-288 price thresholds are slope ratios below
383248/16384000 (118) and 107789/16384000 (226), cross-multiplied.

Plain significance: verification/formalization of one ordinary
payment cylinder, not a new mechanism.  Bounded-depth ordinary
leaves cover <1% vs opposite-parity share ~35-40%; no class closed,
no callback discharged alone.  Catalogue Paid link is explicit
hypothesis (`paid_of_contacts`).
-/

namespace HeightTwoLowRateLeaf118

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def c (t : Nat) : Nat := 118 + 288 * (1457 + 4096 * t)
def D (t : Nat) : Nat := 19675 + 55296 * t

theorem c_form (t : Nat) : c t = 419734 + 1179648 * t := by unfold c; omega
theorem d_residue (t : Nat) : D t % 144 = 91 := by unfold D; omega
theorem d_lt_c (t : Nat) : D t < c t := by unfold D c; omega
theorem c_residue (t : Nat) : c t % 288 = 118 := by unfold c; omega

private theorem step_d_1 (t : Nat) : T (19675 + 55296 * t) = 29513 + 82944 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_d_2 (t : Nat) : T (29513 + 82944 * t) = 44270 + 124416 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_d_3 (t : Nat) : T (44270 + 124416 * t) = 22135 + 62208 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_d_4 (t : Nat) : T (22135 + 62208 * t) = 33203 + 93312 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_d_5 (t : Nat) : T (33203 + 93312 * t) = 49805 + 139968 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_d_6 (t : Nat) : T (49805 + 139968 * t) = 74708 + 209952 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_d_7 (t : Nat) : T (74708 + 209952 * t) = 37354 + 104976 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_d_8 (t : Nat) : T (37354 + 104976 * t) = 18677 + 52488 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_d_9 (t : Nat) : T (18677 + 52488 * t) = 28016 + 78732 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_d_10 (t : Nat) : T (28016 + 78732 * t) = 14008 + 39366 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_d_11 (t : Nat) : T (14008 + 39366 * t) = 7004 + 19683 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_c_1 (t : Nat) : T (419734 + 1179648 * t) = 209867 + 589824 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_c_2 (t : Nat) : T (209867 + 589824 * t) = 314801 + 884736 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_c_3 (t : Nat) : T (314801 + 884736 * t) = 472202 + 1327104 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_c_4 (t : Nat) : T (472202 + 1327104 * t) = 236101 + 663552 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_c_5 (t : Nat) : T (236101 + 663552 * t) = 354152 + 995328 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_c_6 (t : Nat) : T (354152 + 995328 * t) = 177076 + 497664 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_c_7 (t : Nat) : T (177076 + 497664 * t) = 88538 + 248832 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_c_8 (t : Nat) : T (88538 + 248832 * t) = 44269 + 124416 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_c_9 (t : Nat) : T (44269 + 124416 * t) = 66404 + 186624 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_c_10 (t : Nat) : T (66404 + 186624 * t) = 33202 + 93312 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_c_11 (t : Nat) : T (33202 + 93312 * t) = 16601 + 46656 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_c_12 (t : Nat) : T (16601 + 46656 * t) = 24902 + 69984 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_c_13 (t : Nat) : T (24902 + 69984 * t) = 12451 + 34992 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_c_14 (t : Nat) : T (12451 + 34992 * t) = 18677 + 52488 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_ud_1 (t : Nat) : T (177074 + 497664 * t) = 88537 + 248832 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_ud_2 (t : Nat) : T (88537 + 248832 * t) = 132806 + 373248 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_ud_3 (t : Nat) : T (132806 + 373248 * t) = 66403 + 186624 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_ud_4 (t : Nat) : T (66403 + 186624 * t) = 99605 + 279936 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_ud_5 (t : Nat) : T (99605 + 279936 * t) = 149408 + 419904 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_ud_6 (t : Nat) : T (149408 + 419904 * t) = 74704 + 209952 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_ud_7 (t : Nat) : T (74704 + 209952 * t) = 37352 + 104976 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_ud_8 (t : Nat) : T (37352 + 104976 * t) = 18676 + 52488 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_ud_9 (t : Nat) : T (18676 + 52488 * t) = 9338 + 26244 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_ud_10 (t : Nat) : T (9338 + 26244 * t) = 4669 + 13122 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_ud_11 (t : Nat) : T (4669 + 13122 * t) = 7004 + 19683 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_uc_1 (t : Nat) : T (3777605 + 10616832 * t) = 5666408 + 15925248 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_uc_2 (t : Nat) : T (5666408 + 15925248 * t) = 2833204 + 7962624 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_uc_3 (t : Nat) : T (2833204 + 7962624 * t) = 1416602 + 3981312 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_uc_4 (t : Nat) : T (1416602 + 3981312 * t) = 708301 + 1990656 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_uc_5 (t : Nat) : T (708301 + 1990656 * t) = 1062452 + 2985984 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_uc_6 (t : Nat) : T (1062452 + 2985984 * t) = 531226 + 1492992 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_uc_7 (t : Nat) : T (531226 + 1492992 * t) = 265613 + 746496 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_uc_8 (t : Nat) : T (265613 + 746496 * t) = 398420 + 1119744 * t := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private theorem step_uc_9 (t : Nat) : T (398420 + 1119744 * t) = 199210 + 559872 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

private theorem step_uc_10 (t : Nat) : T (199210 + 559872 * t) = 99605 + 279936 * t := by
  unfold T; rw [ite_eq_left (by omega)]; omega

theorem iter_d_8 (t : Nat) : iter 8 (19675 + 55296 * t) = 18677 + 52488 * t := by
  simp [iter, step_d_1, step_d_2, step_d_3, step_d_4, step_d_5, step_d_6, step_d_7, step_d_8]

theorem iter_d_11 (t : Nat) : iter 11 (19675 + 55296 * t) = 7004 + 19683 * t := by
  simp [iter, step_d_1, step_d_2, step_d_3, step_d_4, step_d_5, step_d_6, step_d_7, step_d_8, step_d_9, step_d_10, step_d_11]

theorem iter_c_14 (t : Nat) : iter 14 (419734 + 1179648 * t) = 18677 + 52488 * t := by
  simp [iter, step_c_1, step_c_2, step_c_3, step_c_4, step_c_5, step_c_6, step_c_7, step_c_8, step_c_9, step_c_10, step_c_11, step_c_12, step_c_13, step_c_14]

theorem iter_ud_4 (t : Nat) : iter 4 (177074 + 497664 * t) = 99605 + 279936 * t := by
  simp [iter, step_ud_1, step_ud_2, step_ud_3, step_ud_4]

theorem iter_ud_11 (t : Nat) : iter 11 (177074 + 497664 * t) = 7004 + 19683 * t := by
  simp [iter, step_ud_1, step_ud_2, step_ud_3, step_ud_4, step_ud_5, step_ud_6, step_ud_7, step_ud_8, step_ud_9, step_ud_10, step_ud_11]

theorem iter_uc_10 (t : Nat) : iter 10 (3777605 + 10616832 * t) = 99605 + 279936 * t := by
  simp [iter, step_uc_1, step_uc_2, step_uc_3, step_uc_4, step_uc_5, step_uc_6, step_uc_7, step_uc_8, step_uc_9, step_uc_10]

theorem contact_lower (t : Nat) : iter 8 (D t) = iter 14 (c t) := by
  unfold D; rw [c_form, iter_d_8, iter_c_14]

theorem contact_upper (t : Nat) : iter 4 (9 * D t - 1) = iter 10 (9 * c t - 1) := by
  have h1 : 9 * D t - 1 = 177074 + 497664 * t := by unfold D; omega
  have h2 : 9 * c t - 1 = 3777605 + 10616832 * t := by rw [c_form]; omega
  rw [h1, h2, iter_ud_4, iter_uc_10]

theorem helper_merged (t : Nat) : iter 11 (9 * D t - 1) = iter 11 (D t) := by
  have h1 : 9 * D t - 1 = 177074 + 497664 * t := by unfold D; omega
  rw [h1]; unfold D; rw [iter_ud_11, iter_d_11]

/-- Census arithmetic, cross-multiplied: each < 1/100. -/
theorem census_118 : 119 * 100 < 16384 := by omega
theorem census_226 : 111 * 100 < 16384 := by omega

/-- 82-mod-288 price thresholds: slope ratio must be below
383248/16384000 (118) resp. 107789/16384000 (226); in particular
any ratio >= 1/3 fails both, cross-multiplied. -/
theorem threshold_118 : 383248 * 3 < 16384000 := by omega
theorem threshold_226 : 107789 * 3 < 16384000 := by omega
theorem threshold_118_lt : 383248 * 100 < 234 * 16384000 := by omega
theorem threshold_226_lt : 107789 * 1000 < 66 * 16384000 := by omega

/-- Catalogue Paid link as explicit hypothesis. -/
theorem paid_of_contacts {Paid : Nat -> Prop}
    (h : forall t, iter 8 (D t) = iter 14 (c t) ->
      iter 4 (9 * D t - 1) = iter 10 (9 * c t - 1) ->
      iter 11 (9 * D t - 1) = iter 11 (D t) -> D t % 144 = 91 -> Paid (c t))
    (t : Nat) : Paid (c t) :=
  h t (contact_lower t) (contact_upper t) (helper_merged t) (d_residue t)

end HeightTwoLowRateLeaf118
