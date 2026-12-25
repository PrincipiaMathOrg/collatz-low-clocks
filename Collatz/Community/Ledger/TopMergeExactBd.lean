import Mathlib
import Collatz.Community.Ledger.TopMergeLTE

/-!
[lean-h] Next-stage draft (do-not-submit until TopMergeLTE lands):
exact-bd 42-class instantiation, conditional form. The 42 classes fall
into 11 patterns (s,k,A,B,denX,denY); for each, m = denX/gcd(A,denX) and
c = bd mod m is constant across the pattern's r values (exact-verified,
bd = oddpart(3^r-1)). Given bd = c (mod m), denX and denY divide
A*bd+B. Caller obligation: bd = c (mod m) from bd residue mod 2^(14-s)
(2-part of m) plus 2^s*bd+1 = 3^r (3-part of m, r >= exponent).
mu/Gamma NOT Lean-established.
-/

namespace CollatzConjecture.TopMergeExactBd

/-- Congruence transfer: bd = c mod m, denX | A*m and denX | A*c+B
imply denX | A*bd+B. -/
theorem dvd_of_bd_modEq {A B dx m c bd : ℕ} (h : bd ≡ c [MOD m])
    (hm : dx ∣ A * m) (hc : dx ∣ A * c + B) : dx ∣ A * bd + B := by
  have h1 : A * bd ≡ A * c [MOD A * m] := Nat.ModEq.mul_left' A h
  have h2 : A * bd ≡ A * c [MOD dx] := Nat.ModEq.of_dvd hm h1
  have h3 : A * bd + B ≡ A * c + B [MOD dx] := h2.add_right B
  exact Nat.modEq_zero_iff_dvd.mp
    (h3.trans (Nat.modEq_zero_iff_dvd.mpr hc))

/-- Pattern s=4 k=2, r in [188, 700]: bd = 59 mod 576 gives both den divisibilities. -/
theorem pattern_0 {bd : ℕ} (h : bd ≡ 59 [MOD 576]) :
    1728 ∣ 3189 * bd + 201 ∧ 432 ∣ 3189 * bd + 201 := by
  have hx : 1728 ∣ 3189 * bd + 201 :=
    dvd_of_bd_modEq h (by norm_num) (by norm_num)
  exact ⟨hx, dvd_trans (by norm_num) hx⟩
/-- Pattern s=4 k=3, r in [572]: bd = 2651 mod 3456 gives both den divisibilities. -/
theorem pattern_1 {bd : ℕ} (h : bd ≡ 2651 [MOD 3456]) :
    31104 ∣ 33309 * bd + 2097 ∧ 7776 ∣ 33309 * bd + 2097 := by
  have hx : 31104 ∣ 33309 * bd + 2097 :=
    dvd_of_bd_modEq h (by norm_num) (by norm_num)
  exact ⟨hx, dvd_trans (by norm_num) hx⟩
/-- Pattern s=5 k=2, r in [56, 312, 568, 824]: bd = 43 mod 144 gives both den divisibilities. -/
theorem pattern_2 {bd : ℕ} (h : bd ≡ 43 [MOD 144]) :
    432 ∣ 1797 * bd + 57 ∧ 108 ∣ 1797 * bd + 57 := by
  have hx : 432 ∣ 1797 * bd + 57 :=
    dvd_of_bd_modEq h (by norm_num) (by norm_num)
  exact ⟨hx, dvd_trans (by norm_num) hx⟩
/-- Pattern s=5 k=3, r in [248, 760]: bd = 691 mod 864 gives both den divisibilities. -/
theorem pattern_3 {bd : ℕ} (h : bd ≡ 691 [MOD 864]) :
    7776 ∣ 18477 * bd + 585 ∧ 1944 ∣ 18477 * bd + 585 := by
  have hx : 7776 ∣ 18477 * bd + 585 :=
    dvd_of_bd_modEq h (by norm_num) (by norm_num)
  exact ⟨hx, dvd_trans (by norm_num) hx⟩
/-- Pattern s=5 k=3, r in [600]: bd = 367 mod 1728 gives both den divisibilities. -/
theorem pattern_4 {bd : ℕ} (h : bd ≡ 367 [MOD 1728]) :
    15552 ∣ 24237 * bd + 765 ∧ 3888 ∣ 24237 * bd + 765 := by
  have hx : 15552 ∣ 24237 * bd + 765 :=
    dvd_of_bd_modEq h (by norm_num) (by norm_num)
  exact ⟨hx, dvd_trans (by norm_num) hx⟩
/-- Pattern s=5 k=4, r in [888]: bd = 1987 mod 5184 gives both den divisibilities. -/
theorem pattern_5 {bd : ℕ} (h : bd ≡ 1987 [MOD 5184]) :
    139968 ∣ 180117 * bd + 5697 ∧ 34992 ∣ 180117 * bd + 5697 := by
  have hx : 139968 ∣ 180117 * bd + 5697 :=
    dvd_of_bd_modEq h (by norm_num) (by norm_num)
  exact ⟨hx, dvd_trans (by norm_num) hx⟩
/-- Pattern s=6 k=2, r in [48, 176, 304, 432, 560, 688, 816, 944]: bd = 35 mod 36 gives both den divisibilities. -/
theorem pattern_6 {bd : ℕ} (h : bd ≡ 35 [MOD 36]) :
    108 ∣ 1317 * bd + 21 ∧ 27 ∣ 1317 * bd + 21 := by
  have hx : 108 ∣ 1317 * bd + 21 :=
    dvd_of_bd_modEq h (by norm_num) (by norm_num)
  exact ⟨hx, dvd_trans (by norm_num) hx⟩
/-- Pattern s=6 k=3, r in [144, 400, 656, 912]: bd = 197 mod 216 gives both den divisibilities. -/
theorem pattern_7 {bd : ℕ} (h : bd ≡ 197 [MOD 216]) :
    1944 ∣ 13005 * bd + 207 ∧ 486 ∣ 13005 * bd + 207 := by
  have hx : 1944 ∣ 13005 * bd + 207 :=
    dvd_of_bd_modEq h (by norm_num) (by norm_num)
  exact ⟨hx, dvd_trans (by norm_num) hx⟩
/-- Pattern s=6 k=4, r in [208, 720]: bd = 953 mod 1296 gives both den divisibilities. -/
theorem pattern_8 {bd : ℕ} (h : bd ≡ 953 [MOD 1296]) :
    34992 ∣ 123957 * bd + 1971 ∧ 8748 ∣ 123957 * bd + 1971 := by
  have hx : 34992 ∣ 123957 * bd + 1971 :=
    dvd_of_bd_modEq h (by norm_num) (by norm_num)
  exact ⟨hx, dvd_trans (by norm_num) hx⟩
/-- Pattern s=6 k=5, r in [80]: bd = 2897 mod 7776 gives both den divisibilities. -/
theorem pattern_9 {bd : ℕ} (h : bd ≡ 2897 [MOD 7776]) :
    629856 ∣ 1157085 * bd + 18387 ∧ 157464 ∣ 1157085 * bd + 18387 := by
  have hx : 629856 ∣ 1157085 * bd + 18387 :=
    dvd_of_bd_modEq h (by norm_num) (by norm_num)
  exact ⟨hx, dvd_trans (by norm_num) hx⟩
/-- Pattern s=7 k=1, r in [32, 96, 160, 224, 288, 352, 416, 480, 544, 608, 672, 736, 800, 864, 928, 992]: bd = 1 mod 3 gives both den divisibilities. -/
theorem pattern_10 {bd : ℕ} (h : bd ≡ 1 [MOD 3]) :
    3 ∣ 125 * bd + 1 ∧ 3 ∣ 125 * bd + 1 := by
  have hx : 3 ∣ 125 * bd + 1 :=
    dvd_of_bd_modEq h (by norm_num) (by norm_num)
  exact ⟨hx, dvd_trans (by norm_num) hx⟩

end CollatzConjecture.TopMergeExactBd
