/-! 118/226 two-helper matched census identities
(lean-3b5e3288ddba), after think-ff3c4383639c / n-0f25fe6c45.

Plain significance: verification/formalization, not a new mechanism.
For C k = 288118 + 288000k (residue 118 form), the only joinable
generic two-helper matched pair in budget is
D k = 256105 + 256000k (intercept residue 73 mod 288, slope ratio 8/9)
and E k = 512209 + 512000k (intercept residue 145 mod 288, slope
ratio 16/9), with lower contact iter 8 (D k) = iter 5 (C k), upper
contact iter 7 (9 * E k - 1) = iter 3 (9 * C k - 1), and middle meet
iter 2 (9 * D k - 1) = iter 3 (E k) for every k.  But E is circular:
iter 4 (E k) = C k exactly, so no orbit-monotone measure can price
E strictly below C.  Census facts (118 low-rate helpers absent,
226 upper helper absent in budget / no matched pair at ratio <= 8,
cylinder D-residue counts with 118<->226 cross-dependency) are
explicit enumeration hypotheses below.  No class closed and no
callback discharged by this file alone. -/

namespace HeightTwoTwoHelperMatched

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def C (k : Nat) : Nat := 288118 + 288000 * k
def D (k : Nat) : Nat := 256105 + 256000 * k
def E (k : Nat) : Nat := 512209 + 512000 * k

theorem T_of_even (y : Nat) : T (2 * y) = y := by
  unfold T
  have h : (2 * y) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem T_of_odd (y : Nat) : T (2 * y + 1) = 3 * y + 2 := by
  unfold T
  have h : (2 * y + 1) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

/-- Intercept residues (form residues; slopes cycle mod 288). -/
theorem residues : 256105 % 288 = 73 ∧ 512209 % 288 = 145 ∧
    288118 % 288 = 118 ∧ 256105 % 9 = 1 ∧ 512209 % 9 = 1 ∧
    288118 % 9 = 1 := by omega

theorem C_mod_288 (k : Nat) : C k % 288 = 118 := by unfold C; omega

/-- Slope ratios D/C = 8/9 and E/C = 16/9, cross-multiplied. -/
theorem slope_ratios : 9 * 256000 = 8 * 288000 ∧ 9 * 512000 = 16 * 288000 := by
  omega

/-- Apparent rates at low rate 81000: D 72000, E 144000, both below
the 118 needed rate 383248 -- price is not the obstruction for this
pair; E circularity is. -/
theorem apparent_rates : 8 * 81000 = 9 * 72000 ∧ 16 * 81000 = 9 * 144000 ∧
    72000 < 383248 ∧ 144000 < 383248 := by omega

/-- Budget slope bounds: ratios <= 4731/1000 (118) cross-multiplied. -/
theorem budget_118 : 256000 * 1000 ≤ 4731 * 288000 ∧
    512000 * 1000 ≤ 4731 * 288000 := by omega

theorem iter_D (k : Nat) : iter 8 (D k) = 243101 + 243000 * k := by
  unfold D
  show T (T (T (T (T (T (T (T (256105 + 256000 * k)))))))) = 243101 + 243000 * k
  rw [show 256105 + 256000 * k = 2 * (128052 + 128000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (128052 + 128000 * k) + 2 = 384158 + 384000 * k by omega]
  rw [show 384158 + 384000 * k = 2 * (192079 + 192000 * k) by omega, T_of_even]
  rw [show 192079 + 192000 * k = 2 * (96039 + 96000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (96039 + 96000 * k) + 2 = 288119 + 288000 * k by omega]
  rw [show 288119 + 288000 * k = 2 * (144059 + 144000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (144059 + 144000 * k) + 2 = 432179 + 432000 * k by omega]
  rw [show 432179 + 432000 * k = 2 * (216089 + 216000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (216089 + 216000 * k) + 2 = 648269 + 648000 * k by omega]
  rw [show 648269 + 648000 * k = 2 * (324134 + 324000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (324134 + 324000 * k) + 2 = 972404 + 972000 * k by omega]
  rw [show 972404 + 972000 * k = 2 * (486202 + 486000 * k) by omega, T_of_even]
  rw [show 486202 + 486000 * k = 2 * (243101 + 243000 * k) by omega, T_of_even]

theorem iter_C5 (k : Nat) : iter 5 (C k) = 243101 + 243000 * k := by
  unfold C
  show T (T (T (T (T (288118 + 288000 * k))))) = 243101 + 243000 * k
  rw [show 288118 + 288000 * k = 2 * (144059 + 144000 * k) by omega, T_of_even]
  rw [show 144059 + 144000 * k = 2 * (72029 + 72000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (72029 + 72000 * k) + 2 = 216089 + 216000 * k by omega]
  rw [show 216089 + 216000 * k = 2 * (108044 + 108000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (108044 + 108000 * k) + 2 = 324134 + 324000 * k by omega]
  rw [show 324134 + 324000 * k = 2 * (162067 + 162000 * k) by omega, T_of_even]
  rw [show 162067 + 162000 * k = 2 * (81033 + 81000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (81033 + 81000 * k) + 2 = 243101 + 243000 * k by omega]

theorem iter_E (k : Nat) : iter 4 (E k) = 288118 + 288000 * k := by
  unfold E
  show T (T (T (T (512209 + 512000 * k)))) = 288118 + 288000 * k
  rw [show 512209 + 512000 * k = 2 * (256104 + 256000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (256104 + 256000 * k) + 2 = 768314 + 768000 * k by omega]
  rw [show 768314 + 768000 * k = 2 * (384157 + 384000 * k) by omega, T_of_even]
  rw [show 384157 + 384000 * k = 2 * (192078 + 192000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (192078 + 192000 * k) + 2 = 576236 + 576000 * k by omega]
  rw [show 576236 + 576000 * k = 2 * (288118 + 288000 * k) by omega, T_of_even]

theorem iter_upper_D (k : Nat) : iter 2 (9 * D k - 1) = 576236 + 576000 * k := by
  unfold D
  rw [show 9 * (256105 + 256000 * k) - 1 = 2304944 + 2304000 * k by omega]
  show T (T (2304944 + 2304000 * k)) = 576236 + 576000 * k
  rw [show 2304944 + 2304000 * k = 2 * (1152472 + 1152000 * k) by omega, T_of_even]
  rw [show 1152472 + 1152000 * k = 2 * (576236 + 576000 * k) by omega, T_of_even]

theorem iter_E3 (k : Nat) : iter 3 (E k) = 576236 + 576000 * k := by
  unfold E
  show T (T (T (512209 + 512000 * k))) = 576236 + 576000 * k
  rw [show 512209 + 512000 * k = 2 * (256104 + 256000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (256104 + 256000 * k) + 2 = 768314 + 768000 * k by omega]
  rw [show 768314 + 768000 * k = 2 * (384157 + 384000 * k) by omega, T_of_even]
  rw [show 384157 + 384000 * k = 2 * (192078 + 192000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (192078 + 192000 * k) + 2 = 576236 + 576000 * k by omega]

theorem iter_upper_E (k : Nat) : iter 7 (9 * E k - 1) = 972398 + 972000 * k := by
  unfold E
  rw [show 9 * (512209 + 512000 * k) - 1 = 4609880 + 4608000 * k by omega]
  show T (T (T (T (T (T (T (4609880 + 4608000 * k))))))) = 972398 + 972000 * k
  rw [show 4609880 + 4608000 * k = 2 * (2304940 + 2304000 * k) by omega, T_of_even]
  rw [show 2304940 + 2304000 * k = 2 * (1152470 + 1152000 * k) by omega, T_of_even]
  rw [show 1152470 + 1152000 * k = 2 * (576235 + 576000 * k) by omega, T_of_even]
  rw [show 576235 + 576000 * k = 2 * (288117 + 288000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (288117 + 288000 * k) + 2 = 864353 + 864000 * k by omega]
  rw [show 864353 + 864000 * k = 2 * (432176 + 432000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (432176 + 432000 * k) + 2 = 1296530 + 1296000 * k by omega]
  rw [show 1296530 + 1296000 * k = 2 * (648265 + 648000 * k) by omega, T_of_even]
  rw [show 648265 + 648000 * k = 2 * (324132 + 324000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (324132 + 324000 * k) + 2 = 972398 + 972000 * k by omega]

theorem iter_upper_C (k : Nat) : iter 3 (9 * C k - 1) = 972398 + 972000 * k := by
  unfold C
  rw [show 9 * (288118 + 288000 * k) - 1 = 2593061 + 2592000 * k by omega]
  show T (T (T (2593061 + 2592000 * k))) = 972398 + 972000 * k
  rw [show 2593061 + 2592000 * k = 2 * (1296530 + 1296000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (1296530 + 1296000 * k) + 2 = 3889592 + 3888000 * k by omega]
  rw [show 3889592 + 3888000 * k = 2 * (1944796 + 1944000 * k) by omega, T_of_even]
  rw [show 1944796 + 1944000 * k = 2 * (972398 + 972000 * k) by omega, T_of_even]

theorem lower_contact (k : Nat) : iter 8 (D k) = iter 5 (C k) := by
  rw [iter_D, iter_C5]

theorem upper_contact (k : Nat) :
    iter 7 (9 * E k - 1) = iter 3 (9 * C k - 1) := by
  rw [iter_upper_E, iter_upper_C]

/-- Middle meet of the matched pair, affine for every k. -/
theorem middle_meet (k : Nat) : iter 2 (9 * D k - 1) = iter 3 (E k) := by
  rw [iter_upper_D, iter_E3]

/-- E is circular: its orbit reaches the C form exactly. -/
theorem e_reaches_c (k : Nat) : iter 4 (E k) = C k := by
  rw [iter_E]; unfold C; omega

/-- Hence no orbit-monotone measure prices E strictly below C. -/
theorem no_orbit_monotone_price (W : Nat -> Nat)
    (hW : ∀ x, W (T x) ≤ W x) (k : Nat) : ¬ W (E k) < W (C k) := by
  have h1 : W (T (E k)) ≤ W (E k) := hW _
  have h2 : W (T (T (E k))) ≤ W (T (E k)) := hW _
  have h3 : W (T (T (T (E k)))) ≤ W (T (T (E k))) := hW _
  have h4 : W (T (T (T (T (E k))))) ≤ W (T (T (T (E k)))) := hW _
  have hC : W (C k) = W (T (T (T (T (E k))))) := by
    rw [← e_reaches_c k]
    rfl
  omega

/-- Census packaging: enumeration counts are explicit hypotheses
(exact search, inverse depth 36, stable at depths 24/28/32;
cylinders m=8 opposite-parity, budget, depth 28, first D).
118: low-rate D=0, E=0; joinable D=2, E=1, matched=1 (the pair
above); any-residue matched=2, all with circular E.
226: low/joinable E=0, matched=0 in budget; at ratio <= 8 exactly
one E form and still matched=0.
Cylinders: 118 opposite 103, with D 68, distinct residues 15,
top 253x32, 163x8, 226x4; 226 opposite 126, with D 37, distinct
15, top 82x4, 172x4, 244x4, 55x4, 118x3.  The 226-forms among
118 cylinder helpers and 118-forms among 226 helpers are the
cross-dependency: a rank paying cylinder D forms must pay both
classes (plus 253/163/82 forms) simultaneously. -/
theorem census_of_enumeration
    (lowD118 lowE118 joinD118 joinE118 matched118 anyMatched118 : Nat)
    (lowE226 joinE226 matched226 ratio8E226 ratio8Matched226 : Nat)
    (opp118 withD118 distinct118 top253 top163 top226in118 : Nat)
    (opp226 withD226 distinct226 top82 top172 top244 top55 top118in226 : Nat)
    (h1 : lowD118 = 0 ∧ lowE118 = 0 ∧ joinD118 = 2 ∧ joinE118 = 1 ∧
      matched118 = 1 ∧ anyMatched118 = 2)
    (h2 : lowE226 = 0 ∧ joinE226 = 0 ∧ matched226 = 0 ∧
      ratio8E226 = 1 ∧ ratio8Matched226 = 0)
    (h3 : opp118 = 103 ∧ withD118 = 68 ∧ distinct118 = 15 ∧
      top253 = 32 ∧ top163 = 8 ∧ top226in118 = 4)
    (h4 : opp226 = 126 ∧ withD226 = 37 ∧ distinct226 = 15 ∧
      top82 = 4 ∧ top172 = 4 ∧ top244 = 4 ∧ top55 = 4 ∧
      top118in226 = 3) :
    lowD118 + lowE118 + matched226 + ratio8Matched226 = 0 ∧
    matched118 = 1 ∧ anyMatched118 = 2 ∧
    withD118 < opp118 ∧ withD226 < opp226 ∧
    0 < top226in118 ∧ 0 < top118in226 := by
  omega

end HeightTwoTwoHelperMatched

#print axioms HeightTwoTwoHelperMatched.middle_meet
#print axioms HeightTwoTwoHelperMatched.e_reaches_c
#print axioms HeightTwoTwoHelperMatched.no_orbit_monotone_price
#print axioms HeightTwoTwoHelperMatched.census_of_enumeration
