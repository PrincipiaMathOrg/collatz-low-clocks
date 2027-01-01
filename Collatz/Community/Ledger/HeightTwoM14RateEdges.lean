/-! 118 m14 both-terminating example + rate edges 118->19, 226->64
(lean-8bac0c61a8b9), after think-c0f35ee28130 / n-39ca5c2884.

Plain significance: verification/formalization, not a new mechanism.
M14 cylinder C t = 118 + 288*(48 + 16384*t) (the m12 r=48 example
restricted to t multiple of 4, an m14 cylinder) with helpers
D t = 24787 + 8388608*t (merged at clock 9) and
E t = 11764 + 3981312*t (244 mod 576, low-rate residue):
T^9 D = T^5 C, T^12 (9D-1) = T^3 E, T^4 (9E-1) = T^9 (9C-1),
T^9 D = T^9 (9D-1), for every t.
Rate edges as exact affine identities on subcylinders:
T^9 (118 + 147456*t) = 19 + 23328*t (slope ratio 81/512),
T^5 (226 + 9216*t) = 64 + 2592*t (slope ratio 9/32).
For orbit-monotone W these give only rate upper bounds
R_118 <= (81/512) R_19, R_226 <= (9/32) R_64 (abstract form below);
no strict payment comparison, no class closed, no callback discharged.
Census (118 m14 both-terminating 346/5774) is an explicit hypothesis. -/

namespace HeightTwoM14RateEdges

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def C (t : Nat) : Nat := 13942 + 4718592 * t
def D (t : Nat) : Nat := 24787 + 8388608 * t
def E (t : Nat) : Nat := 11764 + 3981312 * t

theorem C_form (t : Nat) : C t = 118 + 288 * (48 + 16384 * t) := by
  unfold C; omega

theorem T_of_even (y : Nat) : T (2 * y) = y := by
  unfold T
  have h : (2 * y) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem T_of_odd (y : Nat) : T (2 * y + 1) = 3 * y + 2 := by
  unfold T
  have h : (2 * y + 1) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem E_mod_576 (t : Nat) : E t % 576 = 244 := by
  unfold E
  rw [show 11764 + 3981312 * t = 244 + 576 * (20 + 6912 * t) by omega, Nat.add_mul_mod_self_left]
theorem C_mod_288 (t : Nat) : C t % 288 = 118 := by
  unfold C
  rw [show 13942 + 4718592 * t = 118 + 288 * (48 + 16384 * t) by omega, Nat.add_mul_mod_self_left]
theorem E_mod_9 (t : Nat) : E t % 9 = 1 := by
  unfold E
  rw [show 11764 + 3981312 * t = 1 + 9 * (1307 + 442368 * t) by omega, Nat.add_mul_mod_self_left]


theorem iter_D9 (t : Nat) : iter 9 (D t) = 11765 + 3981312 * t := by
  unfold D
  show T (T (T (T (T (T (T (T (T (24787 + 8388608 * t))))))))) = 11765 + 3981312 * t
  rw [show 24787 + 8388608 * t = 2 * (12393 + 4194304 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (12393 + 4194304 * t) + 2 = 37181 + 12582912 * t by omega]
  rw [show 37181 + 12582912 * t = 2 * (18590 + 6291456 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (18590 + 6291456 * t) + 2 = 55772 + 18874368 * t by omega]
  rw [show 55772 + 18874368 * t = 2 * (27886 + 9437184 * t) by omega, T_of_even]
  rw [show 27886 + 9437184 * t = 2 * (13943 + 4718592 * t) by omega, T_of_even]
  rw [show 13943 + 4718592 * t = 2 * (6971 + 2359296 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (6971 + 2359296 * t) + 2 = 20915 + 7077888 * t by omega]
  rw [show 20915 + 7077888 * t = 2 * (10457 + 3538944 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (10457 + 3538944 * t) + 2 = 31373 + 10616832 * t by omega]
  rw [show 31373 + 10616832 * t = 2 * (15686 + 5308416 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (15686 + 5308416 * t) + 2 = 47060 + 15925248 * t by omega]
  rw [show 47060 + 15925248 * t = 2 * (23530 + 7962624 * t) by omega, T_of_even]
  rw [show 23530 + 7962624 * t = 2 * (11765 + 3981312 * t) by omega, T_of_even]

theorem iter_C5 (t : Nat) : iter 5 (C t) = 11765 + 3981312 * t := by
  unfold C
  show T (T (T (T (T (13942 + 4718592 * t))))) = 11765 + 3981312 * t
  rw [show 13942 + 4718592 * t = 2 * (6971 + 2359296 * t) by omega, T_of_even]
  rw [show 6971 + 2359296 * t = 2 * (3485 + 1179648 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (3485 + 1179648 * t) + 2 = 10457 + 3538944 * t by omega]
  rw [show 10457 + 3538944 * t = 2 * (5228 + 1769472 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (5228 + 1769472 * t) + 2 = 15686 + 5308416 * t by omega]
  rw [show 15686 + 5308416 * t = 2 * (7843 + 2654208 * t) by omega, T_of_even]
  rw [show 7843 + 2654208 * t = 2 * (3921 + 1327104 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (3921 + 1327104 * t) + 2 = 11765 + 3981312 * t by omega]

theorem iter_upper_D12 (t : Nat) : iter 12 (9 * D t - 1) = 4412 + 1492992 * t := by
  unfold D
  rw [show 9 * (24787 + 8388608 * t) - 1 = 223082 + 75497472 * t by omega]
  show T (T (T (T (T (T (T (T (T (T (T (T (223082 + 75497472 * t)))))))))))) = 4412 + 1492992 * t
  rw [show 223082 + 75497472 * t = 2 * (111541 + 37748736 * t) by omega, T_of_even]
  rw [show 111541 + 37748736 * t = 2 * (55770 + 18874368 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (55770 + 18874368 * t) + 2 = 167312 + 56623104 * t by omega]
  rw [show 167312 + 56623104 * t = 2 * (83656 + 28311552 * t) by omega, T_of_even]
  rw [show 83656 + 28311552 * t = 2 * (41828 + 14155776 * t) by omega, T_of_even]
  rw [show 41828 + 14155776 * t = 2 * (20914 + 7077888 * t) by omega, T_of_even]
  rw [show 20914 + 7077888 * t = 2 * (10457 + 3538944 * t) by omega, T_of_even]
  rw [show 10457 + 3538944 * t = 2 * (5228 + 1769472 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (5228 + 1769472 * t) + 2 = 15686 + 5308416 * t by omega]
  rw [show 15686 + 5308416 * t = 2 * (7843 + 2654208 * t) by omega, T_of_even]
  rw [show 7843 + 2654208 * t = 2 * (3921 + 1327104 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (3921 + 1327104 * t) + 2 = 11765 + 3981312 * t by omega]
  rw [show 11765 + 3981312 * t = 2 * (5882 + 1990656 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (5882 + 1990656 * t) + 2 = 17648 + 5971968 * t by omega]
  rw [show 17648 + 5971968 * t = 2 * (8824 + 2985984 * t) by omega, T_of_even]
  rw [show 8824 + 2985984 * t = 2 * (4412 + 1492992 * t) by omega, T_of_even]

theorem iter_E3 (t : Nat) : iter 3 (E t) = 4412 + 1492992 * t := by
  unfold E
  show T (T (T (11764 + 3981312 * t))) = 4412 + 1492992 * t
  rw [show 11764 + 3981312 * t = 2 * (5882 + 1990656 * t) by omega, T_of_even]
  rw [show 5882 + 1990656 * t = 2 * (2941 + 995328 * t) by omega, T_of_even]
  rw [show 2941 + 995328 * t = 2 * (1470 + 497664 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (1470 + 497664 * t) + 2 = 4412 + 1492992 * t by omega]

theorem iter_upper_E4 (t : Nat) : iter 4 (9 * E t - 1) = 59555 + 20155392 * t := by
  unfold E
  rw [show 9 * (11764 + 3981312 * t) - 1 = 105875 + 35831808 * t by omega]
  show T (T (T (T (105875 + 35831808 * t)))) = 59555 + 20155392 * t
  rw [show 105875 + 35831808 * t = 2 * (52937 + 17915904 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (52937 + 17915904 * t) + 2 = 158813 + 53747712 * t by omega]
  rw [show 158813 + 53747712 * t = 2 * (79406 + 26873856 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (79406 + 26873856 * t) + 2 = 238220 + 80621568 * t by omega]
  rw [show 238220 + 80621568 * t = 2 * (119110 + 40310784 * t) by omega, T_of_even]
  rw [show 119110 + 40310784 * t = 2 * (59555 + 20155392 * t) by omega, T_of_even]

theorem iter_upper_C9 (t : Nat) : iter 9 (9 * C t - 1) = 59555 + 20155392 * t := by
  unfold C
  rw [show 9 * (13942 + 4718592 * t) - 1 = 125477 + 42467328 * t by omega]
  show T (T (T (T (T (T (T (T (T (125477 + 42467328 * t))))))))) = 59555 + 20155392 * t
  rw [show 125477 + 42467328 * t = 2 * (62738 + 21233664 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (62738 + 21233664 * t) + 2 = 188216 + 63700992 * t by omega]
  rw [show 188216 + 63700992 * t = 2 * (94108 + 31850496 * t) by omega, T_of_even]
  rw [show 94108 + 31850496 * t = 2 * (47054 + 15925248 * t) by omega, T_of_even]
  rw [show 47054 + 15925248 * t = 2 * (23527 + 7962624 * t) by omega, T_of_even]
  rw [show 23527 + 7962624 * t = 2 * (11763 + 3981312 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (11763 + 3981312 * t) + 2 = 35291 + 11943936 * t by omega]
  rw [show 35291 + 11943936 * t = 2 * (17645 + 5971968 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (17645 + 5971968 * t) + 2 = 52937 + 17915904 * t by omega]
  rw [show 52937 + 17915904 * t = 2 * (26468 + 8957952 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (26468 + 8957952 * t) + 2 = 79406 + 26873856 * t by omega]
  rw [show 79406 + 26873856 * t = 2 * (39703 + 13436928 * t) by omega, T_of_even]
  rw [show 39703 + 13436928 * t = 2 * (19851 + 6718464 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (19851 + 6718464 * t) + 2 = 59555 + 20155392 * t by omega]

theorem iter_upper_D9 (t : Nat) : iter 9 (9 * D t - 1) = 11765 + 3981312 * t := by
  unfold D
  rw [show 9 * (24787 + 8388608 * t) - 1 = 223082 + 75497472 * t by omega]
  show T (T (T (T (T (T (T (T (T (223082 + 75497472 * t))))))))) = 11765 + 3981312 * t
  rw [show 223082 + 75497472 * t = 2 * (111541 + 37748736 * t) by omega, T_of_even]
  rw [show 111541 + 37748736 * t = 2 * (55770 + 18874368 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (55770 + 18874368 * t) + 2 = 167312 + 56623104 * t by omega]
  rw [show 167312 + 56623104 * t = 2 * (83656 + 28311552 * t) by omega, T_of_even]
  rw [show 83656 + 28311552 * t = 2 * (41828 + 14155776 * t) by omega, T_of_even]
  rw [show 41828 + 14155776 * t = 2 * (20914 + 7077888 * t) by omega, T_of_even]
  rw [show 20914 + 7077888 * t = 2 * (10457 + 3538944 * t) by omega, T_of_even]
  rw [show 10457 + 3538944 * t = 2 * (5228 + 1769472 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (5228 + 1769472 * t) + 2 = 15686 + 5308416 * t by omega]
  rw [show 15686 + 5308416 * t = 2 * (7843 + 2654208 * t) by omega, T_of_even]
  rw [show 7843 + 2654208 * t = 2 * (3921 + 1327104 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (3921 + 1327104 * t) + 2 = 11765 + 3981312 * t by omega]

theorem edge_118_19 (t : Nat) : iter 9 (118 + 147456 * t) = 19 + 23328 * t := by
  
  show T (T (T (T (T (T (T (T (T (118 + 147456 * t))))))))) = 19 + 23328 * t
  rw [show 118 + 147456 * t = 2 * (59 + 73728 * t) by omega, T_of_even]
  rw [show 59 + 73728 * t = 2 * (29 + 36864 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (29 + 36864 * t) + 2 = 89 + 110592 * t by omega]
  rw [show 89 + 110592 * t = 2 * (44 + 55296 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (44 + 55296 * t) + 2 = 134 + 165888 * t by omega]
  rw [show 134 + 165888 * t = 2 * (67 + 82944 * t) by omega, T_of_even]
  rw [show 67 + 82944 * t = 2 * (33 + 41472 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (33 + 41472 * t) + 2 = 101 + 124416 * t by omega]
  rw [show 101 + 124416 * t = 2 * (50 + 62208 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (50 + 62208 * t) + 2 = 152 + 186624 * t by omega]
  rw [show 152 + 186624 * t = 2 * (76 + 93312 * t) by omega, T_of_even]
  rw [show 76 + 93312 * t = 2 * (38 + 46656 * t) by omega, T_of_even]
  rw [show 38 + 46656 * t = 2 * (19 + 23328 * t) by omega, T_of_even]

theorem edge_226_64 (t : Nat) : iter 5 (226 + 9216 * t) = 64 + 2592 * t := by
  
  show T (T (T (T (T (226 + 9216 * t))))) = 64 + 2592 * t
  rw [show 226 + 9216 * t = 2 * (113 + 4608 * t) by omega, T_of_even]
  rw [show 113 + 4608 * t = 2 * (56 + 2304 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (56 + 2304 * t) + 2 = 170 + 6912 * t by omega]
  rw [show 170 + 6912 * t = 2 * (85 + 3456 * t) by omega, T_of_even]
  rw [show 85 + 3456 * t = 2 * (42 + 1728 * t) + 1 by omega, T_of_odd]
  rw [show 3 * (42 + 1728 * t) + 2 = 128 + 5184 * t by omega]
  rw [show 128 + 5184 * t = 2 * (64 + 2592 * t) by omega, T_of_even]


theorem contact_lower (t : Nat) : iter 9 (D t) = iter 5 (C t) := by
  rw [iter_D9, iter_C5]

theorem contact_middle (t : Nat) : iter 12 (9 * D t - 1) = iter 3 (E t) := by
  rw [iter_upper_D12, iter_E3]

theorem D_merged (t : Nat) : iter 9 (D t) = iter 9 (9 * D t - 1) := by
  rw [iter_D9, iter_upper_D9]

theorem contact_upper (t : Nat) : iter 4 (9 * E t - 1) = iter 9 (9 * C t - 1) := by
  rw [iter_upper_E4, iter_upper_C9]

theorem edge_118_residue (t : Nat) : (19 + 23328 * t) % 288 = 19 := by
  rw [show 19 + 23328 * t = 19 + 288 * (81 * t) by omega, Nat.add_mul_mod_self_left]
theorem edge_226_residue (t : Nat) : (64 + 2592 * t) % 288 = 64 := by
  rw [show 64 + 2592 * t = 64 + 288 * (9 * t) by omega, Nat.add_mul_mod_self_left]

/-- Slope ratios cross-multiplied: 23328/147456 = 81/512, 2592/9216 = 9/32. -/
theorem slope_ratios : 23328 * 512 = 81 * 147456 ∧ 2592 * 32 = 9 * 9216 := by
  constructor <;> omega

/-- Abstract rate bound: orbit-monotone W gives W(target) <= W(source)
along each edge; no strict comparison is asserted. -/
theorem W_iter_le (W : Nat -> Nat) (hW : ∀ x, W (T x) ≤ W x) :
    ∀ n x, W (iter n x) ≤ W x
  | 0, _ => Nat.le_refl _
  | n + 1, x => Nat.le_trans (W_iter_le W hW n (T x)) (hW x)

theorem rate_edge_118 (W : Nat -> Nat) (hW : ∀ x, W (T x) ≤ W x) (t : Nat) :
    W (19 + 23328 * t) ≤ W (118 + 147456 * t) := by
  have h := W_iter_le W hW 9 (118 + 147456 * t)
  rw [edge_118_19] at h; exact h

theorem rate_edge_226 (W : Nat -> Nat) (hW : ∀ x, W (T x) ≤ W x) (t : Nat) :
    W (64 + 2592 * t) ≤ W (226 + 9216 * t) := by
  have h := W_iter_le W hW 5 (226 + 9216 * t)
  rw [edge_226_64] at h; exact h

/-- Census enters only as explicit enumeration hypothesis. -/
theorem census_of_enumeration (both opp : Nat)
    (hboth : both = 346) (hopp : opp = 5774) :
    both * 100 < opp * 6 ∧ 0 < both := by
  omega

end HeightTwoM14RateEdges
