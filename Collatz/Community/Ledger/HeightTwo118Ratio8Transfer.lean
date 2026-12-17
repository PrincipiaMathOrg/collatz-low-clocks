/-! 118 ratio-8 non-circular transfer contacts and rate gap
(lean-7a6f9d27b207), after think-bb03511d9150 / n-e1841a2cc9.

Plain significance: verification/formalization, not a new mechanism.
The only generic non-circular single-form transfer for the 118 class
at slope ratio <= 8 is D k = 2304946 + 2304000k, residue 82 mod 288
(the caller row), slope ratio exactly 8, with contacts
iter 11 (2304946 + 2304000 * k) = iter 8 (288118 + 288000 * k) and
iter 9 (9 * D k - 1) = iter 6 (9 * C k - 1) for every k.
Paying via D would need D's rate < 383248 / 8 = 47906, but the
caller-row rate is 16384000, a factor 342 too large.  So this
transfer cannot pay 118 at the caller rate.  Census completeness
(exactly 3 transfers, 226 none) is an explicit hypothesis below.
No class closed, no callback discharged by this file alone. -/

namespace HeightTwo118Ratio8Transfer

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def C (k : Nat) : Nat := 288118 + 288000 * k
def D (k : Nat) : Nat := 2304946 + 2304000 * k

theorem T_of_even (y : Nat) : T (2 * y) = y := by
  unfold T
  have h : (2 * y) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem T_of_odd (y : Nat) : T (2 * y + 1) = 3 * y + 2 := by
  unfold T
  have h : (2 * y + 1) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem D_mod_288 (k : Nat) : D k % 288 = 82 := by
  unfold D; omega

theorem D_mod_9 (k : Nat) : D k % 9 = 1 := by
  unfold D; omega

theorem C_mod_288 (k : Nat) : C k % 288 = 118 := by
  unfold C; omega

/-- Slope ratio exactly 8: D slope = 8 * C slope. -/
theorem slope_ratio : 2304000 = 8 * 288000 := by omega

theorem D_eq (k : Nat) : D k = 8 * C k + 2 := by
  unfold D C; omega

theorem iter_D (k : Nat) : iter 11 (D k) = 91163 + 91125 * k := by
  unfold D
  show T (T (T (T (T (T (T (T (T (T (T (2304946 + 2304000 * k))))))))))) = 91163 + 91125 * k
  rw [show 2304946 + 2304000 * k = 2 * (1152473 + 1152000 * k) by omega, T_of_even]
  rw [show 1152473 + 1152000 * k = 2 * (576236 + 576000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (576236 + 576000 * k) + 2 = 1728710 + 1728000 * k by omega]
  rw [show 1728710 + 1728000 * k = 2 * (864355 + 864000 * k) by omega, T_of_even]
  rw [show 864355 + 864000 * k = 2 * (432177 + 432000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (432177 + 432000 * k) + 2 = 1296533 + 1296000 * k by omega]
  rw [show 1296533 + 1296000 * k = 2 * (648266 + 648000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (648266 + 648000 * k) + 2 = 1944800 + 1944000 * k by omega]
  rw [show 1944800 + 1944000 * k = 2 * (972400 + 972000 * k) by omega, T_of_even]
  rw [show 972400 + 972000 * k = 2 * (486200 + 486000 * k) by omega, T_of_even]
  rw [show 486200 + 486000 * k = 2 * (243100 + 243000 * k) by omega, T_of_even]
  rw [show 243100 + 243000 * k = 2 * (121550 + 121500 * k) by omega, T_of_even]
  rw [show 121550 + 121500 * k = 2 * (60775 + 60750 * k) by omega, T_of_even]
  rw [show 60775 + 60750 * k = 2 * (30387 + 30375 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (30387 + 30375 * k) + 2 = 91163 + 91125 * k by omega]

theorem iter_C (k : Nat) : iter 8 (C k) = 91163 + 91125 * k := by
  unfold C
  show T (T (T (T (T (T (T (T (288118 + 288000 * k)))))))) = 91163 + 91125 * k
  rw [show 288118 + 288000 * k = 2 * (144059 + 144000 * k) by omega, T_of_even]
  rw [show 144059 + 144000 * k = 2 * (72029 + 72000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (72029 + 72000 * k) + 2 = 216089 + 216000 * k by omega]
  rw [show 216089 + 216000 * k = 2 * (108044 + 108000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (108044 + 108000 * k) + 2 = 324134 + 324000 * k by omega]
  rw [show 324134 + 324000 * k = 2 * (162067 + 162000 * k) by omega, T_of_even]
  rw [show 162067 + 162000 * k = 2 * (81033 + 81000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (81033 + 81000 * k) + 2 = 243101 + 243000 * k by omega]
  rw [show 243101 + 243000 * k = 2 * (121550 + 121500 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (121550 + 121500 * k) + 2 = 364652 + 364500 * k by omega]
  rw [show 364652 + 364500 * k = 2 * (182326 + 182250 * k) by omega, T_of_even]
  rw [show 182326 + 182250 * k = 2 * (91163 + 91125 * k) by omega, T_of_even]

theorem iter_UD (k : Nat) : iter 9 (9 * D k - 1) = 1093949 + 1093500 * k := by
  unfold D
  rw [show 9 * (2304946 + 2304000 * k) - 1 = 20744513 + 20736000 * k by omega]
  show T (T (T (T (T (T (T (T (T (20744513 + 20736000 * k))))))))) = 1093949 + 1093500 * k
  rw [show 20744513 + 20736000 * k = 2 * (10372256 + 10368000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (10372256 + 10368000 * k) + 2 = 31116770 + 31104000 * k by omega]
  rw [show 31116770 + 31104000 * k = 2 * (15558385 + 15552000 * k) by omega, T_of_even]
  rw [show 15558385 + 15552000 * k = 2 * (7779192 + 7776000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (7779192 + 7776000 * k) + 2 = 23337578 + 23328000 * k by omega]
  rw [show 23337578 + 23328000 * k = 2 * (11668789 + 11664000 * k) by omega, T_of_even]
  rw [show 11668789 + 11664000 * k = 2 * (5834394 + 5832000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (5834394 + 5832000 * k) + 2 = 17503184 + 17496000 * k by omega]
  rw [show 17503184 + 17496000 * k = 2 * (8751592 + 8748000 * k) by omega, T_of_even]
  rw [show 8751592 + 8748000 * k = 2 * (4375796 + 4374000 * k) by omega, T_of_even]
  rw [show 4375796 + 4374000 * k = 2 * (2187898 + 2187000 * k) by omega, T_of_even]
  rw [show 2187898 + 2187000 * k = 2 * (1093949 + 1093500 * k) by omega, T_of_even]

theorem iter_UC (k : Nat) : iter 6 (9 * C k - 1) = 1093949 + 1093500 * k := by
  unfold C
  rw [show 9 * (288118 + 288000 * k) - 1 = 2593061 + 2592000 * k by omega]
  show T (T (T (T (T (T (2593061 + 2592000 * k)))))) = 1093949 + 1093500 * k
  rw [show 2593061 + 2592000 * k = 2 * (1296530 + 1296000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (1296530 + 1296000 * k) + 2 = 3889592 + 3888000 * k by omega]
  rw [show 3889592 + 3888000 * k = 2 * (1944796 + 1944000 * k) by omega, T_of_even]
  rw [show 1944796 + 1944000 * k = 2 * (972398 + 972000 * k) by omega, T_of_even]
  rw [show 972398 + 972000 * k = 2 * (486199 + 486000 * k) by omega, T_of_even]
  rw [show 486199 + 486000 * k = 2 * (243099 + 243000 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (243099 + 243000 * k) + 2 = 729299 + 729000 * k by omega]
  rw [show 729299 + 729000 * k = 2 * (364649 + 364500 * k) + 1 by omega, T_of_odd]
  rw [show 3 * (364649 + 364500 * k) + 2 = 1093949 + 1093500 * k by omega]

theorem lower_contact (k : Nat) : iter 11 (D k) = iter 8 (C k) := by
  rw [iter_D, iter_C]

theorem upper_contact (k : Nat) :
    iter 9 (9 * D k - 1) = iter 6 (9 * C k - 1) := by
  rw [iter_UD, iter_UC]

/-- Rate threshold arithmetic: paying 118 (needed rate < 383248)
via a slope-ratio-8 helper needs helper rate < 47906. -/
theorem rate_threshold : 383248 / 8 = 47906 := by omega

theorem rate_gap : 47906 < 16384000 := by omega

/-- Factor gap: caller-row rate exceeds 342 * threshold. -/
theorem rate_factor : 342 * 47906 < 16384000 := by omega

/-- If D were paid at rate r (weight = r * D form slope-scaled),
payment of C needs 8 * r < 383248, i.e. r < 47906; the caller-row
rate 16384000 does not satisfy this. -/
theorem no_pay_at_caller_rate : ¬ 8 * 16384000 < 383248 := by omega

theorem rate_needed (r : Nat) (h : 8 * r < 383248) : r < 47906 := by
  omega

/-- Census packaging: completeness of the depth-36 ratio<=8
single-form census is an explicit hypothesis (enumeration is not
replayed in Lean here). -/
theorem census_of_enumeration
    (transfers118 transfers226 : Nat)
    (h118 : transfers118 = 3) (h226 : transfers226 = 0) :
    transfers118 = 3 ∧ transfers226 = 0 := ⟨h118, h226⟩

end HeightTwo118Ratio8Transfer
