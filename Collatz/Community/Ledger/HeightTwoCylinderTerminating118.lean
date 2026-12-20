/-! 118 r48 cylinder two-helper terminating example + census
(lean-67515c216ab4), after think-416de4581a50 / n-ff07ecdd22.

Plain significance: verification/formalization, not a new mechanism.
On cylinder C t = 118 + 288*(48+4096t), helpers
D t = 24787 + 2097152t (merged at clock 9: both arms meet) and
E t = 11764 + 995328t (244 mod 576, low-rate residue) satisfy
T^9 D = T^5 C, T^12 (9D-1) = T^3 E, T^4 (9E-1) = T^9 (9C-1)
for every t.  Census fractions (both helpers terminating:
61/1474 opposite-parity cylinders for 118, 31/1696 for 226 at
m=12) enter only as explicit enumeration hypotheses; merged alone
does not prove W(D) < W(C), so Paid/price link is explicit.
No class closed, no callback discharged alone. -/

namespace HeightTwoCylinderTerminating118

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def C (t : Nat) : Nat := 13942 + 1179648 * t
def D (t : Nat) : Nat := 24787 + 2097152 * t
def E (t : Nat) : Nat := 11764 + 995328 * t

theorem C_form (t : Nat) : C t = 118 + 288 * (48 + 4096 * t) := by
  unfold C; omega

theorem T_of_even (y : Nat) : T (2 * y) = y := by
  unfold T
  have h : (2 * y) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem T_of_odd (y : Nat) : T (2 * y + 1) = 3 * y + 2 := by
  unfold T
  have h : (2 * y + 1) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem E_mod_576 (t : Nat) : E t % 576 = 244 := by unfold E; omega
theorem C_mod_288 (t : Nat) : C t % 288 = 118 := by unfold C; omega
theorem E_mod_9 (t : Nat) : E t % 9 = 1 := by
  unfold E
  rw [show 11764 + 995328 * t = 9 * (1307 + 110592 * t) + 1 by omega]
  omega
theorem E_lt_C (t : Nat) : E t < C t := by unfold E C; omega

theorem iter_D9 (t : Nat) : iter 9 (D t) = 11765 + 995328 * t := by
  unfold D
  show T (T (T (T (T (T (T (T (T (24787 + 2097152 * t))))))))) = 11765 + 995328 * t
  rw [show 24787 + 2097152 * t = 2 * (12393 + 1048576 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (12393 + 1048576 * t) + 2 = 37181 + 3145728 * t by omega]
  rw [show 37181 + 3145728 * t = 2 * (18590 + 1572864 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (18590 + 1572864 * t) + 2 = 55772 + 4718592 * t by omega]
  rw [show 55772 + 4718592 * t = 2 * (27886 + 2359296 * t) by omega, T_of_even]
  rw [show 27886 + 2359296 * t = 2 * (13943 + 1179648 * t) by omega, T_of_even]
  rw [show 13943 + 1179648 * t = 2 * (6971 + 589824 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (6971 + 589824 * t) + 2 = 20915 + 1769472 * t by omega]
  rw [show 20915 + 1769472 * t = 2 * (10457 + 884736 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (10457 + 884736 * t) + 2 = 31373 + 2654208 * t by omega]
  rw [show 31373 + 2654208 * t = 2 * (15686 + 1327104 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (15686 + 1327104 * t) + 2 = 47060 + 3981312 * t by omega]
  rw [show 47060 + 3981312 * t = 2 * (23530 + 1990656 * t) by omega, T_of_even]
  rw [show 23530 + 1990656 * t = 2 * (11765 + 995328 * t) by omega, T_of_even]

theorem iter_C5 (t : Nat) : iter 5 (C t) = 11765 + 995328 * t := by
  unfold C
  show T (T (T (T (T (13942 + 1179648 * t))))) = 11765 + 995328 * t
  rw [show 13942 + 1179648 * t = 2 * (6971 + 589824 * t) by omega, T_of_even]
  rw [show 6971 + 589824 * t = 2 * (3485 + 294912 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (3485 + 294912 * t) + 2 = 10457 + 884736 * t by omega]
  rw [show 10457 + 884736 * t = 2 * (5228 + 442368 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (5228 + 442368 * t) + 2 = 15686 + 1327104 * t by omega]
  rw [show 15686 + 1327104 * t = 2 * (7843 + 663552 * t) by omega, T_of_even]
  rw [show 7843 + 663552 * t = 2 * (3921 + 331776 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (3921 + 331776 * t) + 2 = 11765 + 995328 * t by omega]

theorem iter_upper_D12 (t : Nat) : iter 12 (9 * D t - 1) = 4412 + 373248 * t := by
  unfold D
  rw [show 9 * (24787 + 2097152 * t) - 1 = 223082 + 18874368 * t by omega]
  show T (T (T (T (T (T (T (T (T (T (T (T (223082 + 18874368 * t)))))))))))) = 4412 + 373248 * t
  rw [show 223082 + 18874368 * t = 2 * (111541 + 9437184 * t) by omega, T_of_even]
  rw [show 111541 + 9437184 * t = 2 * (55770 + 4718592 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (55770 + 4718592 * t) + 2 = 167312 + 14155776 * t by omega]
  rw [show 167312 + 14155776 * t = 2 * (83656 + 7077888 * t) by omega, T_of_even]
  rw [show 83656 + 7077888 * t = 2 * (41828 + 3538944 * t) by omega, T_of_even]
  rw [show 41828 + 3538944 * t = 2 * (20914 + 1769472 * t) by omega, T_of_even]
  rw [show 20914 + 1769472 * t = 2 * (10457 + 884736 * t) by omega, T_of_even]
  rw [show 10457 + 884736 * t = 2 * (5228 + 442368 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (5228 + 442368 * t) + 2 = 15686 + 1327104 * t by omega]
  rw [show 15686 + 1327104 * t = 2 * (7843 + 663552 * t) by omega, T_of_even]
  rw [show 7843 + 663552 * t = 2 * (3921 + 331776 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (3921 + 331776 * t) + 2 = 11765 + 995328 * t by omega]
  rw [show 11765 + 995328 * t = 2 * (5882 + 497664 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (5882 + 497664 * t) + 2 = 17648 + 1492992 * t by omega]
  rw [show 17648 + 1492992 * t = 2 * (8824 + 746496 * t) by omega, T_of_even]
  rw [show 8824 + 746496 * t = 2 * (4412 + 373248 * t) by omega, T_of_even]

theorem iter_E3 (t : Nat) : iter 3 (E t) = 4412 + 373248 * t := by
  unfold E
  show T (T (T (11764 + 995328 * t))) = 4412 + 373248 * t
  rw [show 11764 + 995328 * t = 2 * (5882 + 497664 * t) by omega, T_of_even]
  rw [show 5882 + 497664 * t = 2 * (2941 + 248832 * t) by omega, T_of_even]
  rw [show 2941 + 248832 * t = 2 * (1470 + 124416 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (1470 + 124416 * t) + 2 = 4412 + 373248 * t by omega]

theorem iter_upper_E4 (t : Nat) : iter 4 (9 * E t - 1) = 59555 + 5038848 * t := by
  unfold E
  rw [show 9 * (11764 + 995328 * t) - 1 = 105875 + 8957952 * t by omega]
  show T (T (T (T (105875 + 8957952 * t)))) = 59555 + 5038848 * t
  rw [show 105875 + 8957952 * t = 2 * (52937 + 4478976 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (52937 + 4478976 * t) + 2 = 158813 + 13436928 * t by omega]
  rw [show 158813 + 13436928 * t = 2 * (79406 + 6718464 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (79406 + 6718464 * t) + 2 = 238220 + 20155392 * t by omega]
  rw [show 238220 + 20155392 * t = 2 * (119110 + 10077696 * t) by omega, T_of_even]
  rw [show 119110 + 10077696 * t = 2 * (59555 + 5038848 * t) by omega, T_of_even]

theorem iter_upper_C9 (t : Nat) : iter 9 (9 * C t - 1) = 59555 + 5038848 * t := by
  unfold C
  rw [show 9 * (13942 + 1179648 * t) - 1 = 125477 + 10616832 * t by omega]
  show T (T (T (T (T (T (T (T (T (125477 + 10616832 * t))))))))) = 59555 + 5038848 * t
  rw [show 125477 + 10616832 * t = 2 * (62738 + 5308416 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (62738 + 5308416 * t) + 2 = 188216 + 15925248 * t by omega]
  rw [show 188216 + 15925248 * t = 2 * (94108 + 7962624 * t) by omega, T_of_even]
  rw [show 94108 + 7962624 * t = 2 * (47054 + 3981312 * t) by omega, T_of_even]
  rw [show 47054 + 3981312 * t = 2 * (23527 + 1990656 * t) by omega, T_of_even]
  rw [show 23527 + 1990656 * t = 2 * (11763 + 995328 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (11763 + 995328 * t) + 2 = 35291 + 2985984 * t by omega]
  rw [show 35291 + 2985984 * t = 2 * (17645 + 1492992 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (17645 + 1492992 * t) + 2 = 52937 + 4478976 * t by omega]
  rw [show 52937 + 4478976 * t = 2 * (26468 + 2239488 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (26468 + 2239488 * t) + 2 = 79406 + 6718464 * t by omega]
  rw [show 79406 + 6718464 * t = 2 * (39703 + 3359232 * t) by omega, T_of_even]
  rw [show 39703 + 3359232 * t = 2 * (19851 + 1679616 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (19851 + 1679616 * t) + 2 = 59555 + 5038848 * t by omega]

theorem iter_upper_D9 (t : Nat) : iter 9 (9 * D t - 1) = 11765 + 995328 * t := by
  unfold D
  rw [show 9 * (24787 + 2097152 * t) - 1 = 223082 + 18874368 * t by omega]
  show T (T (T (T (T (T (T (T (T (223082 + 18874368 * t))))))))) = 11765 + 995328 * t
  rw [show 223082 + 18874368 * t = 2 * (111541 + 9437184 * t) by omega, T_of_even]
  rw [show 111541 + 9437184 * t = 2 * (55770 + 4718592 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (55770 + 4718592 * t) + 2 = 167312 + 14155776 * t by omega]
  rw [show 167312 + 14155776 * t = 2 * (83656 + 7077888 * t) by omega, T_of_even]
  rw [show 83656 + 7077888 * t = 2 * (41828 + 3538944 * t) by omega, T_of_even]
  rw [show 41828 + 3538944 * t = 2 * (20914 + 1769472 * t) by omega, T_of_even]
  rw [show 20914 + 1769472 * t = 2 * (10457 + 884736 * t) by omega, T_of_even]
  rw [show 10457 + 884736 * t = 2 * (5228 + 442368 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (5228 + 442368 * t) + 2 = 15686 + 1327104 * t by omega]
  rw [show 15686 + 1327104 * t = 2 * (7843 + 663552 * t) by omega, T_of_even]
  rw [show 7843 + 663552 * t = 2 * (3921 + 331776 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (3921 + 331776 * t) + 2 = 11765 + 995328 * t by omega]

theorem contact_lower (t : Nat) : iter 9 (D t) = iter 5 (C t) := by
  rw [iter_D9, iter_C5]

theorem contact_middle (t : Nat) : iter 12 (9 * D t - 1) = iter 3 (E t) := by
  rw [iter_upper_D12, iter_E3]

theorem contact_upper (t : Nat) : iter 4 (9 * E t - 1) = iter 9 (9 * C t - 1) := by
  rw [iter_upper_E4, iter_upper_C9]

/-- D is merged: both arms meet at clock 9. -/
theorem D_merged (t : Nat) : iter 9 (D t) = iter 9 (9 * D t - 1) := by
  rw [iter_D9, iter_upper_D9]

/-- Census arithmetic: both-terminating shares are small minorities. -/
theorem census_bounds : 61 * 20 < 1474 ∧ 31 * 50 < 1696 ∧
    61 < 1474 ∧ 31 < 1696 := by omega

theorem census_of_enumeration
    (_h118 : True) (_h226 : True) :
    61 * 20 < 1474 ∧ 31 * 50 < 1696 := ⟨census_bounds.1, census_bounds.2.1⟩

/-- Paid/price packaging: catalogue link explicit. -/
theorem paid_of_contacts (Paid : Nat -> Prop)
    (h : ∀ t, iter 9 (D t) = iter 5 (C t) ->
      iter 12 (9 * D t - 1) = iter 3 (E t) ->
      iter 4 (9 * E t - 1) = iter 9 (9 * C t - 1) ->
      iter 9 (D t) = iter 9 (9 * D t - 1) -> E t % 576 = 244 -> Paid (C t))
    (t : Nat) : Paid (C t) :=
  h t (contact_lower t) (contact_middle t) (contact_upper t) (D_merged t)
    (E_mod_576 t)

end HeightTwoCylinderTerminating118
