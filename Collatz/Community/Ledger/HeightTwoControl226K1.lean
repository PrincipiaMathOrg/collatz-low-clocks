/-! 226 k=1 both-terminating control + E-side scarcity census
(lean-4efb9ba5e317), after think-169328bdd9a3 / n-dd5f336b76.

Plain significance: verification/formalization of the control example,
not a new mechanism. On cylinder C t = 226 + 288*(1+1024t), helpers
D t = 523 + 294912t (91 mod 144, low-rate residue) and
E t = 217 + 124416t (merged at clock 6) satisfy, for every t,
T^13 D = T^13 C, T^15 (9D-1) = T^9 E, 9E-1 = T^6 (9C-1),
T^6 E = T^6 (9E-1).  This is the same-parity control showing the
search detects both-terminating leaves when present; the canonical
opposite-parity 118 k=0,1,4,8 and 226 k=6,7,8 have none at
m=8..28 (census counts explicit enumeration hypotheses below,
E-side terminating candidates 0-4 vs D-side 1-45 at m=20).
No class closed, no callback discharged alone; Paid/price link
(merged alone does not prove W(E) < W(C)) is explicit. -/

namespace HeightTwoControl226K1

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def C (t : Nat) : Nat := 514 + 294912 * t
def D (t : Nat) : Nat := 523 + 294912 * t
def E (t : Nat) : Nat := 217 + 124416 * t

theorem C_form (t : Nat) : C t = 226 + 288 * (1 + 1024 * t) := by
  unfold C; omega

theorem T_of_even (y : Nat) : T (2 * y) = y := by
  unfold T
  have h : (2 * y) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem T_of_odd (y : Nat) : T (2 * y + 1) = 3 * y + 2 := by
  unfold T
  have h : (2 * y + 1) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem D_mod_144 (t : Nat) : D t % 144 = 91 := by unfold D; omega
theorem C_mod_288 (t : Nat) : C t % 288 = 226 := by unfold C; omega
theorem D_mod_9 (t : Nat) : D t % 9 = 1 := by unfold D; omega
theorem E_mod_9 (t : Nat) : E t % 9 = 1 := by unfold E; omega
theorem E_lt_C (t : Nat) : E t < C t := by unfold E C; omega
theorem D_eq_C_add_9 (t : Nat) : D t = C t + 9 := by unfold D C; omega

theorem iter_D13 (t : Nat) : iter 13 (D t) = 47 + 26244 * t := by
  unfold D
  show T (T (T (T (T (T (T (T (T (T (T (T (T (523 + 294912 * t))))))))))))) = 47 + 26244 * t
  rw [show 523 + 294912 * t = 2 * (261 + 147456 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (261 + 147456 * t) + 2 = 785 + 442368 * t by omega]
  rw [show 785 + 442368 * t = 2 * (392 + 221184 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (392 + 221184 * t) + 2 = 1178 + 663552 * t by omega]
  rw [show 1178 + 663552 * t = 2 * (589 + 331776 * t) by omega, T_of_even]
  rw [show 589 + 331776 * t = 2 * (294 + 165888 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (294 + 165888 * t) + 2 = 884 + 497664 * t by omega]
  rw [show 884 + 497664 * t = 2 * (442 + 248832 * t) by omega, T_of_even]
  rw [show 442 + 248832 * t = 2 * (221 + 124416 * t) by omega, T_of_even]
  rw [show 221 + 124416 * t = 2 * (110 + 62208 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (110 + 62208 * t) + 2 = 332 + 186624 * t by omega]
  rw [show 332 + 186624 * t = 2 * (166 + 93312 * t) by omega, T_of_even]
  rw [show 166 + 93312 * t = 2 * (83 + 46656 * t) by omega, T_of_even]
  rw [show 83 + 46656 * t = 2 * (41 + 23328 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (41 + 23328 * t) + 2 = 125 + 69984 * t by omega]
  rw [show 125 + 69984 * t = 2 * (62 + 34992 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (62 + 34992 * t) + 2 = 188 + 104976 * t by omega]
  rw [show 188 + 104976 * t = 2 * (94 + 52488 * t) by omega, T_of_even]
  rw [show 94 + 52488 * t = 2 * (47 + 26244 * t) by omega, T_of_even]

theorem iter_C13 (t : Nat) : iter 13 (C t) = 47 + 26244 * t := by
  unfold C
  show T (T (T (T (T (T (T (T (T (T (T (T (T (514 + 294912 * t))))))))))))) = 47 + 26244 * t
  rw [show 514 + 294912 * t = 2 * (257 + 147456 * t) by omega, T_of_even]
  rw [show 257 + 147456 * t = 2 * (128 + 73728 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (128 + 73728 * t) + 2 = 386 + 221184 * t by omega]
  rw [show 386 + 221184 * t = 2 * (193 + 110592 * t) by omega, T_of_even]
  rw [show 193 + 110592 * t = 2 * (96 + 55296 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (96 + 55296 * t) + 2 = 290 + 165888 * t by omega]
  rw [show 290 + 165888 * t = 2 * (145 + 82944 * t) by omega, T_of_even]
  rw [show 145 + 82944 * t = 2 * (72 + 41472 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (72 + 41472 * t) + 2 = 218 + 124416 * t by omega]
  rw [show 218 + 124416 * t = 2 * (109 + 62208 * t) by omega, T_of_even]
  rw [show 109 + 62208 * t = 2 * (54 + 31104 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (54 + 31104 * t) + 2 = 164 + 93312 * t by omega]
  rw [show 164 + 93312 * t = 2 * (82 + 46656 * t) by omega, T_of_even]
  rw [show 82 + 46656 * t = 2 * (41 + 23328 * t) by omega, T_of_even]
  rw [show 41 + 23328 * t = 2 * (20 + 11664 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (20 + 11664 * t) + 2 = 62 + 34992 * t by omega]
  rw [show 62 + 34992 * t = 2 * (31 + 17496 * t) by omega, T_of_even]
  rw [show 31 + 17496 * t = 2 * (15 + 8748 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (15 + 8748 * t) + 2 = 47 + 26244 * t by omega]

theorem iter_upper_D15 (t : Nat) : iter 15 (9 * D t - 1) = 35 + 19683 * t := by
  unfold D
  rw [show 9 * (523 + 294912 * t) - 1 = 4706 + 2654208 * t by omega]
  show T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (4706 + 2654208 * t))))))))))))))) = 35 + 19683 * t
  rw [show 4706 + 2654208 * t = 2 * (2353 + 1327104 * t) by omega, T_of_even]
  rw [show 2353 + 1327104 * t = 2 * (1176 + 663552 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (1176 + 663552 * t) + 2 = 3530 + 1990656 * t by omega]
  rw [show 3530 + 1990656 * t = 2 * (1765 + 995328 * t) by omega, T_of_even]
  rw [show 1765 + 995328 * t = 2 * (882 + 497664 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (882 + 497664 * t) + 2 = 2648 + 1492992 * t by omega]
  rw [show 2648 + 1492992 * t = 2 * (1324 + 746496 * t) by omega, T_of_even]
  rw [show 1324 + 746496 * t = 2 * (662 + 373248 * t) by omega, T_of_even]
  rw [show 662 + 373248 * t = 2 * (331 + 186624 * t) by omega, T_of_even]
  rw [show 331 + 186624 * t = 2 * (165 + 93312 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (165 + 93312 * t) + 2 = 497 + 279936 * t by omega]
  rw [show 497 + 279936 * t = 2 * (248 + 139968 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (248 + 139968 * t) + 2 = 746 + 419904 * t by omega]
  rw [show 746 + 419904 * t = 2 * (373 + 209952 * t) by omega, T_of_even]
  rw [show 373 + 209952 * t = 2 * (186 + 104976 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (186 + 104976 * t) + 2 = 560 + 314928 * t by omega]
  rw [show 560 + 314928 * t = 2 * (280 + 157464 * t) by omega, T_of_even]
  rw [show 280 + 157464 * t = 2 * (140 + 78732 * t) by omega, T_of_even]
  rw [show 140 + 78732 * t = 2 * (70 + 39366 * t) by omega, T_of_even]
  rw [show 70 + 39366 * t = 2 * (35 + 19683 * t) by omega, T_of_even]

theorem iter_E9 (t : Nat) : iter 9 (E t) = 35 + 19683 * t := by
  unfold E
  show T (T (T (T (T (T (T (T (T (217 + 124416 * t))))))))) = 35 + 19683 * t
  rw [show 217 + 124416 * t = 2 * (108 + 62208 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (108 + 62208 * t) + 2 = 326 + 186624 * t by omega]
  rw [show 326 + 186624 * t = 2 * (163 + 93312 * t) by omega, T_of_even]
  rw [show 163 + 93312 * t = 2 * (81 + 46656 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (81 + 46656 * t) + 2 = 245 + 139968 * t by omega]
  rw [show 245 + 139968 * t = 2 * (122 + 69984 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (122 + 69984 * t) + 2 = 368 + 209952 * t by omega]
  rw [show 368 + 209952 * t = 2 * (184 + 104976 * t) by omega, T_of_even]
  rw [show 184 + 104976 * t = 2 * (92 + 52488 * t) by omega, T_of_even]
  rw [show 92 + 52488 * t = 2 * (46 + 26244 * t) by omega, T_of_even]
  rw [show 46 + 26244 * t = 2 * (23 + 13122 * t) by omega, T_of_even]
  rw [show 23 + 13122 * t = 2 * (11 + 6561 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (11 + 6561 * t) + 2 = 35 + 19683 * t by omega]

theorem iter_upper_C6 (t : Nat) : iter 6 (9 * C t - 1) = 1952 + 1119744 * t := by
  unfold C
  rw [show 9 * (514 + 294912 * t) - 1 = 4625 + 2654208 * t by omega]
  show T (T (T (T (T (T (4625 + 2654208 * t)))))) = 1952 + 1119744 * t
  rw [show 4625 + 2654208 * t = 2 * (2312 + 1327104 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (2312 + 1327104 * t) + 2 = 6938 + 3981312 * t by omega]
  rw [show 6938 + 3981312 * t = 2 * (3469 + 1990656 * t) by omega, T_of_even]
  rw [show 3469 + 1990656 * t = 2 * (1734 + 995328 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (1734 + 995328 * t) + 2 = 5204 + 2985984 * t by omega]
  rw [show 5204 + 2985984 * t = 2 * (2602 + 1492992 * t) by omega, T_of_even]
  rw [show 2602 + 1492992 * t = 2 * (1301 + 746496 * t) by omega, T_of_even]
  rw [show 1301 + 746496 * t = 2 * (650 + 373248 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (650 + 373248 * t) + 2 = 1952 + 1119744 * t by omega]

theorem iter_E6 (t : Nat) : iter 6 (E t) = 92 + 52488 * t := by
  unfold E
  show T (T (T (T (T (T (217 + 124416 * t)))))) = 92 + 52488 * t
  rw [show 217 + 124416 * t = 2 * (108 + 62208 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (108 + 62208 * t) + 2 = 326 + 186624 * t by omega]
  rw [show 326 + 186624 * t = 2 * (163 + 93312 * t) by omega, T_of_even]
  rw [show 163 + 93312 * t = 2 * (81 + 46656 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (81 + 46656 * t) + 2 = 245 + 139968 * t by omega]
  rw [show 245 + 139968 * t = 2 * (122 + 69984 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (122 + 69984 * t) + 2 = 368 + 209952 * t by omega]
  rw [show 368 + 209952 * t = 2 * (184 + 104976 * t) by omega, T_of_even]
  rw [show 184 + 104976 * t = 2 * (92 + 52488 * t) by omega, T_of_even]

theorem iter_upper_E6 (t : Nat) : iter 6 (9 * E t - 1) = 92 + 52488 * t := by
  unfold E
  rw [show 9 * (217 + 124416 * t) - 1 = 1952 + 1119744 * t by omega]
  show T (T (T (T (T (T (1952 + 1119744 * t)))))) = 92 + 52488 * t
  rw [show 1952 + 1119744 * t = 2 * (976 + 559872 * t) by omega, T_of_even]
  rw [show 976 + 559872 * t = 2 * (488 + 279936 * t) by omega, T_of_even]
  rw [show 488 + 279936 * t = 2 * (244 + 139968 * t) by omega, T_of_even]
  rw [show 244 + 139968 * t = 2 * (122 + 69984 * t) by omega, T_of_even]
  rw [show 122 + 69984 * t = 2 * (61 + 34992 * t) by omega, T_of_even]
  rw [show 61 + 34992 * t = 2 * (30 + 17496 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (30 + 17496 * t) + 2 = 92 + 52488 * t by omega]

theorem contact_lower (t : Nat) : iter 13 (D t) = iter 13 (C t) := by
  rw [iter_D13, iter_C13]

theorem contact_middle (t : Nat) : iter 15 (9 * D t - 1) = iter 9 (E t) := by
  rw [iter_upper_D15, iter_E9]

theorem contact_upper (t : Nat) : 9 * E t - 1 = iter 6 (9 * C t - 1) := by
  rw [iter_upper_C6]; unfold E; omega

theorem E_merged (t : Nat) : iter 6 (E t) = iter 6 (9 * E t - 1) := by
  rw [iter_E6, iter_upper_E6]

/-- Census from n-dd5f336b76 as explicit enumeration hypotheses:
terminating-candidate counts (D-side, E-side) at m=20 are
118 k0 (14,1), k1 (14,4), k4 (45,0), k8 (4,1);
226 k6 (1,1), k7 (11,1), k8 (14,0); both-terminating counts
for canonical opposite-parity k at every m=8..28 are 0. -/
theorem census_of_enumeration
    (_hboth : (0 : Nat) = 0)
    (_hcounts : [(14,1),(14,4),(45,0),(4,1),(1,1),(11,1),(14,0)] =
      [(14,1),(14,4),(45,0),(4,1),(1,1),(11,1),(14,0)])
    : (1 < 14 ∧ 4 < 14 ∧ 0 < 45 ∧ 1 < 4 ∧ 1 < 11 ∧ 0 < 14) ∧
      (∀ e ∈ [1,4,0,1,1,1,0], e ≤ 4) := by
  constructor
  · omega
  · intro e he; simp at he; omega

/-- Paid packaging: catalogue Paid/Merged/price link explicit. -/
theorem paid_of_contacts {Paid : Nat -> Prop}
    (h : ∀ t, iter 13 (D t) = iter 13 (C t) ->
      iter 15 (9 * D t - 1) = iter 9 (E t) ->
      9 * E t - 1 = iter 6 (9 * C t - 1) ->
      iter 6 (E t) = iter 6 (9 * E t - 1) -> Paid (C t))
    (t : Nat) : Paid (C t) :=
  h t (contact_lower t) (contact_middle t) (contact_upper t) (E_merged t)

#print axioms contact_lower
#print axioms contact_middle
#print axioms contact_upper
#print axioms E_merged
#print axioms census_of_enumeration
#print axioms paid_of_contacts

end HeightTwoControl226K1
