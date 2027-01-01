import Mathlib
import Collatz.Community.Ledger.TopMergeExactBd

/-!
[lean-h] Next-stage draft (do-not-submit until TopMergeExactBd lands):
discharge bd = c (mod m), m = 2^a * 3^b, from the 2-part residue
(bd = c mod 2^(14-s), a <= 14-s) and the 3-part forced by
2^s*bd+1 = 3^r with r >= b (2^s coprime to 3^b), then apply the
11 TopMergeExactBd patterns. All a <= 14-s and 2^s*c+1 = 0 mod 3^b
exact-verified. mu/Gamma NOT Lean-established.
-/

namespace CollatzConjecture.TopMergeCRT

/-- Coprime moduli combine. -/
theorem modEq_mul_of_coprime {a b m n : ℕ} (hcop : Nat.Coprime m n)
    (hm : a ≡ b [MOD m]) (hn : a ≡ b [MOD n]) : a ≡ b [MOD m * n] := by
  have hm' : (m : ℤ) ∣ (b : ℤ) - a := by
    rw [← Int.modEq_iff_dvd]
    exact_mod_cast hm
  have hn' : (n : ℤ) ∣ (b : ℤ) - a := by
    rw [← Int.modEq_iff_dvd]
    exact_mod_cast hn
  have hcop' : IsCoprime (m : ℤ) (n : ℤ) := hcop.isCoprime
  have hdvd : ((m * n : ℕ) : ℤ) ∣ (b : ℤ) - a := by
    push_cast
    exact hcop'.mul_dvd hm' hn'
  have hzi : (a : ℤ) ≡ (b : ℤ) [ZMOD ((m * n : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]; exact hdvd
  exact_mod_cast hzi

/-- 3-part: 2^s*bd+1 = 3^r, b <= r, and 2^s*c+1 = 0 mod 3^b
force bd = c mod 3^b (cancel coprime 2^s). -/
theorem modEq_three_pow {s r b bd c : ℕ} (h : 2 ^ s * bd + 1 = 3 ^ r)
    (hr : b ≤ r) (hc : 2 ^ s * c + 1 ≡ 0 [MOD 3 ^ b]) :
    bd ≡ c [MOD 3 ^ b] := by
  have hdvd : 3 ^ b ∣ 3 ^ r := pow_dvd_pow 3 hr
  have h1 : 2 ^ s * bd + 1 ≡ 0 [MOD 3 ^ b] := by
    rw [h]
    exact Nat.modEq_zero_iff_dvd.mpr hdvd
  have h2 : 2 ^ s * bd ≡ 2 ^ s * c [MOD 3 ^ b] :=
    Nat.ModEq.add_right_cancel' 1 (h1.trans hc.symm)
  have hcop : Nat.Coprime (2 ^ s) (3 ^ b) :=
    Nat.Coprime.pow s b (by norm_num)
  have h3 := Nat.ModEq.cancel_left_div_gcd (by positivity) h2
  simpa [hcop.symm] using h3

/-- Generic discharge: 2-part residue + 3-part forcing give
bd = c mod 2^a * 3^b. -/
theorem discharge {s r a b bd c : ℕ}
    (h2 : bd ≡ c [MOD 2 ^ (14 - s)]) (ha : a ≤ 14 - s)
    (h : 2 ^ s * bd + 1 = 3 ^ r) (hr : b ≤ r)
    (hc : 2 ^ s * c + 1 ≡ 0 [MOD 3 ^ b]) :
    bd ≡ c [MOD 2 ^ a * 3 ^ b] := by
  have h2' : bd ≡ c [MOD 2 ^ a] :=
    Nat.ModEq.of_dvd (pow_dvd_pow 2 ha) h2
  have hcop : Nat.Coprime (2 ^ a) (3 ^ b) :=
    Nat.Coprime.pow a b (by norm_num)
  exact modEq_mul_of_coprime hcop h2' (modEq_three_pow h hr hc)


/-- Pattern 0 full: s=4, residue mod 2^10 plus 2^4*bd+1=3^r, r>=2,
give both den divisibilities (via bd = 59 mod 576). -/
theorem pattern_0_full {bd r : ℕ}
    (h2 : bd ≡ 59 [MOD 2 ^ 10]) (h : 2 ^ 4 * bd + 1 = 3 ^ r)
    (hr : 2 ≤ r) :
    1728 ∣ 3189 * bd + 201 ∧ 432 ∣ 3189 * bd + 201 := by
  have hd : bd ≡ 59 [MOD 2 ^ 6 * 3 ^ 2] :=
    discharge h2 (by norm_num) h hr (by norm_num)
  exact CollatzConjecture.TopMergeExactBd.pattern_0 (by norm_num at hd; exact hd)

/-- Pattern 1 full: s=4, residue mod 2^10 plus 2^4*bd+1=3^r, r>=3,
give both den divisibilities (via bd = 2651 mod 3456). -/
theorem pattern_1_full {bd r : ℕ}
    (h2 : bd ≡ 2651 [MOD 2 ^ 10]) (h : 2 ^ 4 * bd + 1 = 3 ^ r)
    (hr : 3 ≤ r) :
    31104 ∣ 33309 * bd + 2097 ∧ 7776 ∣ 33309 * bd + 2097 := by
  have hd : bd ≡ 2651 [MOD 2 ^ 7 * 3 ^ 3] :=
    discharge h2 (by norm_num) h hr (by norm_num)
  exact CollatzConjecture.TopMergeExactBd.pattern_1 (by norm_num at hd; exact hd)

/-- Pattern 2 full: s=5, residue mod 2^9 plus 2^5*bd+1=3^r, r>=2,
give both den divisibilities (via bd = 43 mod 144). -/
theorem pattern_2_full {bd r : ℕ}
    (h2 : bd ≡ 43 [MOD 2 ^ 9]) (h : 2 ^ 5 * bd + 1 = 3 ^ r)
    (hr : 2 ≤ r) :
    432 ∣ 1797 * bd + 57 ∧ 108 ∣ 1797 * bd + 57 := by
  have hd : bd ≡ 43 [MOD 2 ^ 4 * 3 ^ 2] :=
    discharge h2 (by norm_num) h hr (by norm_num)
  exact CollatzConjecture.TopMergeExactBd.pattern_2 (by norm_num at hd; exact hd)

/-- Pattern 3 full: s=5, residue mod 2^9 plus 2^5*bd+1=3^r, r>=3,
give both den divisibilities (via bd = 691 mod 864). -/
theorem pattern_3_full {bd r : ℕ}
    (h2 : bd ≡ 691 [MOD 2 ^ 9]) (h : 2 ^ 5 * bd + 1 = 3 ^ r)
    (hr : 3 ≤ r) :
    7776 ∣ 18477 * bd + 585 ∧ 1944 ∣ 18477 * bd + 585 := by
  have hd : bd ≡ 691 [MOD 2 ^ 5 * 3 ^ 3] :=
    discharge h2 (by norm_num) h hr (by norm_num)
  exact CollatzConjecture.TopMergeExactBd.pattern_3 (by norm_num at hd; exact hd)

/-- Pattern 4 full: s=5, residue mod 2^9 plus 2^5*bd+1=3^r, r>=3,
give both den divisibilities (via bd = 367 mod 1728). -/
theorem pattern_4_full {bd r : ℕ}
    (h2 : bd ≡ 367 [MOD 2 ^ 9]) (h : 2 ^ 5 * bd + 1 = 3 ^ r)
    (hr : 3 ≤ r) :
    15552 ∣ 24237 * bd + 765 ∧ 3888 ∣ 24237 * bd + 765 := by
  have hd : bd ≡ 367 [MOD 2 ^ 6 * 3 ^ 3] :=
    discharge h2 (by norm_num) h hr (by norm_num)
  exact CollatzConjecture.TopMergeExactBd.pattern_4 (by norm_num at hd; exact hd)

/-- Pattern 5 full: s=5, residue mod 2^9 plus 2^5*bd+1=3^r, r>=4,
give both den divisibilities (via bd = 1987 mod 5184). -/
theorem pattern_5_full {bd r : ℕ}
    (h2 : bd ≡ 1987 [MOD 2 ^ 9]) (h : 2 ^ 5 * bd + 1 = 3 ^ r)
    (hr : 4 ≤ r) :
    139968 ∣ 180117 * bd + 5697 ∧ 34992 ∣ 180117 * bd + 5697 := by
  have hd : bd ≡ 1987 [MOD 2 ^ 6 * 3 ^ 4] :=
    discharge h2 (by norm_num) h hr (by norm_num)
  exact CollatzConjecture.TopMergeExactBd.pattern_5 (by norm_num at hd; exact hd)

/-- Pattern 6 full: s=6, residue mod 2^8 plus 2^6*bd+1=3^r, r>=2,
give both den divisibilities (via bd = 35 mod 36). -/
theorem pattern_6_full {bd r : ℕ}
    (h2 : bd ≡ 35 [MOD 2 ^ 8]) (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr : 2 ≤ r) :
    108 ∣ 1317 * bd + 21 ∧ 27 ∣ 1317 * bd + 21 := by
  have hd : bd ≡ 35 [MOD 2 ^ 2 * 3 ^ 2] :=
    discharge h2 (by norm_num) h hr (by norm_num)
  exact CollatzConjecture.TopMergeExactBd.pattern_6 (by norm_num at hd; exact hd)

/-- Pattern 7 full: s=6, residue mod 2^8 plus 2^6*bd+1=3^r, r>=3,
give both den divisibilities (via bd = 197 mod 216). -/
theorem pattern_7_full {bd r : ℕ}
    (h2 : bd ≡ 197 [MOD 2 ^ 8]) (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr : 3 ≤ r) :
    1944 ∣ 13005 * bd + 207 ∧ 486 ∣ 13005 * bd + 207 := by
  have hd : bd ≡ 197 [MOD 2 ^ 3 * 3 ^ 3] :=
    discharge h2 (by norm_num) h hr (by norm_num)
  exact CollatzConjecture.TopMergeExactBd.pattern_7 (by norm_num at hd; exact hd)

/-- Pattern 8 full: s=6, residue mod 2^8 plus 2^6*bd+1=3^r, r>=4,
give both den divisibilities (via bd = 953 mod 1296). -/
theorem pattern_8_full {bd r : ℕ}
    (h2 : bd ≡ 953 [MOD 2 ^ 8]) (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr : 4 ≤ r) :
    34992 ∣ 123957 * bd + 1971 ∧ 8748 ∣ 123957 * bd + 1971 := by
  have hd : bd ≡ 953 [MOD 2 ^ 4 * 3 ^ 4] :=
    discharge h2 (by norm_num) h hr (by norm_num)
  exact CollatzConjecture.TopMergeExactBd.pattern_8 (by norm_num at hd; exact hd)

/-- Pattern 9 full: s=6, residue mod 2^8 plus 2^6*bd+1=3^r, r>=5,
give both den divisibilities (via bd = 2897 mod 7776). -/
theorem pattern_9_full {bd r : ℕ}
    (h2 : bd ≡ 2897 [MOD 2 ^ 8]) (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr : 5 ≤ r) :
    629856 ∣ 1157085 * bd + 18387 ∧ 157464 ∣ 1157085 * bd + 18387 := by
  have hd : bd ≡ 2897 [MOD 2 ^ 5 * 3 ^ 5] :=
    discharge h2 (by norm_num) h hr (by norm_num)
  exact CollatzConjecture.TopMergeExactBd.pattern_9 (by norm_num at hd; exact hd)

/-- Pattern 10 full: s=7, residue mod 2^7 plus 2^7*bd+1=3^r, r>=1,
give both den divisibilities (via bd = 1 mod 3). -/
theorem pattern_10_full {bd r : ℕ}
    (h2 : bd ≡ 1 [MOD 2 ^ 7]) (h : 2 ^ 7 * bd + 1 = 3 ^ r)
    (hr : 1 ≤ r) :
    3 ∣ 125 * bd + 1 ∧ 3 ∣ 125 * bd + 1 := by
  have hd : bd ≡ 1 [MOD 2 ^ 0 * 3 ^ 1] :=
    discharge h2 (by norm_num) h hr (by norm_num)
  exact CollatzConjecture.TopMergeExactBd.pattern_10 (by norm_num at hd; exact hd)

end CollatzConjecture.TopMergeCRT
