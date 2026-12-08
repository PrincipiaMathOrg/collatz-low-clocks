import Mathlib

open scoped BigOperators

namespace CollatzConjecture.OneSidedShapes

def rationalBox (N : ℕ) : Finset ℚ :=
  ((Finset.range (3 * N + 1)).product (Finset.range (N + 1))).image
    (fun ab : ℕ × ℕ => (ab.1 : ℚ) / ab.2)

theorem mem_rationalBox (N : ℕ) (q : ℚ)
    (hq0 : (0 : ℝ) < q) (hq3 : (q : ℝ) < 3) (hd : q.den ≤ N) :
    q ∈ rationalBox N := by
  have hnum : 0 ≤ q.num := (Rat.num_pos.mpr (by exact_mod_cast hq0)).le
  have ha : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum
  have haQ : (q.num.natAbs : ℚ) = q.num := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) ha
  have hclear : (q.num.natAbs : ℝ) = (q : ℝ) * q.den := by
    have h := (Rat.mul_den_eq_num q).symm
    rw [← haQ] at h
    exact_mod_cast h
  have hdQ : (q.den : ℝ) ≤ N := by exact_mod_cast hd
  have hnumQ : (q.num.natAbs : ℝ) ≤ 3 * (N : ℝ) := by
    rw [hclear]
    have h := mul_le_mul_of_nonneg_right hq3.le (show (0 : ℝ) ≤ q.den by positivity)
    linarith
  have hnumN : q.num.natAbs ≤ 3 * N := by exact_mod_cast hnumQ
  unfold rationalBox
  apply Finset.mem_image.mpr
  refine ⟨(q.num.natAbs, q.den), ?_, ?_⟩
  · exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · rw [haQ]
    exact q.num_div_den

theorem good_denominators_unbounded (α : ℝ) (hα : Irrational α)
    (h1 : 1 < α) (h2 : α < 2) (N : ℕ) :
    ∃ q : ℚ, |α - q| < 1 / (q.den : ℝ) ^ 2 ∧ N < q.den := by
  by_contra hn
  push Not at hn
  have hi := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hα
  obtain ⟨q, hq, hnot⟩ := hi.exists_notMem_finset (rationalBox N)
  have hd := hn q hq
  have hd1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
  have hsq : (1 : ℝ) ≤ (q.den : ℝ) ^ 2 := by nlinarith
  have he : |α - q| < 1 := hq.trans_le ((div_le_one (by positivity)).mpr hsq)
  obtain ⟨hlo, hhi⟩ := abs_lt.mp he
  exact hnot (mem_rationalBox N q (by linarith) (by linarith) hd)

theorem finite_separation (α : ℝ) (hα : Irrational α) (S : Finset ℚ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ S, ε ≤ |α - q| := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert q S hq ih =>
    obtain ⟨ε, hε, hb⟩ := ih
    have hdist : 0 < |α - q| := abs_pos.mpr (sub_ne_zero.mpr (hα.ne_rat q))
    refine ⟨min ε |α - q|, lt_min hε hdist, ?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hb r hr)

#print axioms good_denominators_unbounded
#print axioms finite_separation


theorem upper_neighbor (α : ℝ) (hα : Irrational α) (h1 : 1 < α)
    (q : ℚ) (hq : |α - q| < 1 / (q.den : ℝ) ^ 2) (hd2 : 1 < q.den) :
    ∃ r : ℚ, α < r ∧ (r : ℝ) - α < 1 / (r.den : ℝ) ^ 2 ∧
      (r : ℝ) - α ≤ 1 / (q.den : ℝ) := by
  have hd1Q : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
  have hsq : (q.den : ℝ) ≤ (q.den : ℝ) ^ 2 := by nlinarith
  have hunit : 1 / (q.den : ℝ) ^ 2 ≤ 1 / (q.den : ℝ) :=
    one_div_le_one_div_of_le (by positivity) hsq
  by_cases hup : α < (q : ℝ)
  · refine ⟨q, hup, ?_, ?_⟩
    · rw [abs_of_neg (sub_neg.mpr hup)] at hq
      linarith
    · rw [abs_of_neg (sub_neg.mpr hup)] at hq
      linarith
  have hlo : (q : ℝ) < α := lt_of_le_of_ne (le_of_not_gt hup) (Ne.symm (hα.ne_rat q))
  have herr1 : |α - q| < 1 :=
    hq.trans_le ((div_le_one (by positivity)).mpr (by nlinarith : (1 : ℝ) ≤ (q.den : ℝ) ^ 2))
  have hqpos : (0 : ℝ) < q := by have := (abs_lt.mp herr1).2; linarith
  let a := q.num.natAbs
  let d := q.den
  have hd : 1 < d := hd2
  have haZ : (a : ℤ) = q.num :=
    Int.natAbs_of_nonneg (Rat.num_pos.mpr (by exact_mod_cast hqpos)).le
  have haQ : (a : ℚ) = q.num := by exact_mod_cast haZ
  have hqrep : (q : ℝ) = (a : ℝ) / d := by
    have h : (a : ℚ) / d = q := by rw [haQ]; exact q.num_div_den
    have hc := congrArg (fun z : ℚ => (z : ℝ)) h
    push_cast at hc
    exact hc.symm
  have hcop : a.Coprime d := q.reduced
  obtain ⟨b, hbd, hbmod⟩ := Nat.exists_mul_mod_eq_of_coprime (d - 1) hcop (by omega)
  rw [Nat.mod_eq_of_lt (by omega : d - 1 < d)] at hbmod
  have hb : 0 < b := by
    by_contra h
    have he : b = 0 := by omega
    simp only [he, mul_zero, Nat.zero_mod] at hbmod
    omega
  have hdiv : d ∣ a * b + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hbmod, Nat.mod_eq_of_lt (by omega : 1 < d)]
    rw [show d - 1 + 1 = d by omega, Nat.mod_self]
  let c := (a * b + 1) / d
  have hc : d * c = a * b + 1 := by
    dsimp [c]
    simpa only [mul_comm] using Nat.div_mul_cancel hdiv
  let r : ℚ := (c : ℚ) / b
  have hbQ : (0 : ℝ) < b := by exact_mod_cast hb
  have hdQ : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hrrep : (r : ℝ) = (c : ℝ) / b := by simp [r]
  have hcQ : (d : ℝ) * c = (a : ℝ) * b + 1 := by exact_mod_cast hc
  have hdiff : (r : ℝ) - q = 1 / ((d : ℝ) * b) := by
    rw [hrrep, hqrep]
    field_simp
    nlinarith only [hcQ]
  have hbdQ : (b : ℝ) ≤ d := by exact_mod_cast hbd.le
  have hrec : 1 / (d : ℝ) ^ 2 ≤ 1 / ((d : ℝ) * b) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hbelow : α - q < 1 / ((d : ℝ) * b) := (abs_lt.mp hq).2.trans_le hrec
  have hrα : α < (r : ℝ) := by linarith
  have herr : (r : ℝ) - α < 1 / ((d : ℝ) * b) := by linarith
  have hrden : r.den ≤ b := by
    dsimp [r]
    change (((c : ℤ) : ℚ) / ((b : ℤ) : ℚ)).den ≤ b
    rw [Rat.intCast_div_eq_divInt, Rat.den_divInt]
    simp only [Int.natCast_eq_zero, hb.ne', ite_false, Int.natAbs_natCast]
    exact Nat.div_le_self _ _
  have hrdQ : (r.den : ℝ) ≤ b := by exact_mod_cast hrden
  have hb1Q : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hdenbound : (r.den : ℝ) ^ 2 ≤ (d : ℝ) * b := by
    calc
      _ ≤ (b : ℝ) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith
  refine ⟨r, hrα, herr.trans_le (one_div_le_one_div_of_le (by positivity) hdenbound), ?_⟩
  exact herr.le.trans (one_div_le_one_div_of_le hdQ (by nlinarith))

#print axioms upper_neighbor



theorem upper_approximants_unbounded (α : ℝ) (hα : Irrational α)
    (h1 : 1 < α) (h2 : α < 2) (N : ℕ) :
    ∃ r : ℚ, N < r.den ∧ α < r ∧ (r : ℝ) - α < 1 / (r.den : ℝ) ^ 2 := by
  obtain ⟨ε, hε, hsep⟩ := finite_separation α hα (rationalBox N)
  obtain ⟨M, hM⟩ := exists_nat_gt (max (1 / ε) 2)
  obtain ⟨q, hq, hqd⟩ := good_denominators_unbounded α hα h1 h2 M
  have hM2 : (2 : ℝ) < M := lt_of_le_of_lt (le_max_right _ _) hM
  have hd2 : 1 < q.den := by
    have hM2N : 2 < M := by exact_mod_cast hM2
    omega
  obtain ⟨r, hrα, hrgood, hrnear⟩ := upper_neighbor α hα h1 q hq hd2
  have hdQ : (0 : ℝ) < q.den := by positivity
  have hqdQ : (M : ℝ) < q.den := by exact_mod_cast hqd
  have hlarge : 1 / ε < (q.den : ℝ) :=
    (lt_of_le_of_lt (le_max_left _ _) hM).trans hqdQ
  have hsmall : 1 / (q.den : ℝ) < ε := (one_div_lt hdQ hε).mpr hlarge
  have hd1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
  have hrec : 1 / (q.den : ℝ) ≤ 1 := (div_le_one hdQ).mpr hd1
  have hr0 : (0 : ℝ) < r := by linarith
  have hr3 : (r : ℝ) < 3 := by linarith
  refine ⟨r, ?_, hrα, hrgood⟩
  by_contra hn
  have hrN : r.den ≤ N := by omega
  have hdist := hsep r (mem_rationalBox N r hr0 hr3 hrN)
  rw [abs_of_neg (sub_neg.mpr hrα)] at hdist
  linarith

noncomputable def slope : ℝ := Real.log 3 / Real.log 2

theorem log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
theorem log_three_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)

theorem slope_lower : (3 : ℝ) / 2 < slope := by
  have h : (3 : ℝ) * Real.log 2 < 2 * Real.log 3 := by
    have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 3)
      (by norm_num : (2 : ℝ) ^ 3 < (3 : ℝ) ^ 2)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hlog
  apply (lt_div_iff₀ log_two_pos).mpr
  linarith

theorem slope_upper : slope < (8 : ℝ) / 5 := by
  have h : (5 : ℝ) * Real.log 3 < 8 * Real.log 2 := by
    have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < (3 : ℝ) ^ 5)
      (by norm_num : (3 : ℝ) ^ 5 < (2 : ℝ) ^ 8)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hlog
  apply (div_lt_iff₀ log_two_pos).mpr
  linarith

theorem slope_irrational : Irrational slope := by
  rintro ⟨q, hq0⟩
  have hq : slope = (q : ℝ) := hq0.symm
  have hs : slope * Real.log 2 = Real.log 3 := by
    exact div_mul_cancel₀ _ log_two_pos.ne'
  have hclear : (q : ℝ) * q.den = q.num := by
    exact_mod_cast Rat.mul_den_eq_num q
  have hlog : (q.den : ℝ) * Real.log 3 = (q.num : ℝ) * Real.log 2 := by
    rw [hq] at hs
    linear_combination Real.log 2 * hclear - (q.den : ℝ) * hs
  have hqpos : (0 : ℚ) < q := by
    have hpos : (0 : ℝ) < q := by rw [← hq]; linarith [slope_lower]
    exact_mod_cast hpos
  let m := q.num.toNat
  have hmZ : (m : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hqpos).le
  have hmR : (m : ℝ) = q.num := by exact_mod_cast hmZ
  rw [← hmR, ← Real.log_pow, ← Real.log_pow] at hlog
  have he := congrArg Real.exp hlog
  rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at he
  have heN : (3 : ℕ) ^ q.den = 2 ^ m := by exact_mod_cast he
  have hd : 3 ∣ 2 ^ m := by
    rw [← heN]
    exact dvd_pow_self 3 q.pos.ne'
  have hbad := Nat.prime_three.dvd_of_dvd_pow hd
  norm_num at hbad

#print axioms upper_approximants_unbounded
#print axioms slope_irrational
#print axioms slope_lower
#print axioms slope_upper



theorem exists_positive_shapes (N : ℕ) :
    ∃ k s : ℕ, N < k ∧ 512 ≤ k ∧ k.Coprime s ∧ k < s ∧ s < 2 * k ∧
      k ≤ 3 * (s - k) ∧ 3 * (s - k) ≤ 2 * k ∧
      0 < (s : ℝ) * Real.log 2 - k * Real.log 3 ∧
      (s : ℝ) * Real.log 2 - k * Real.log 3 ≤ Real.log 2 / k := by
  obtain ⟨q, hqden, hqlo, hqerr⟩ := upper_approximants_unbounded slope slope_irrational
    (by linarith [slope_lower]) (by linarith [slope_upper]) (max N 512)
  let k := q.den
  let s := q.num.natAbs
  have hk : 512 ≤ k := by dsimp [k]; omega
  have hkQ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hqpos : (0 : ℚ) < q := by
    have h : (0 : ℝ) < q := by linarith [slope_lower]
    exact_mod_cast h
  have hsZ : (s : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hqpos).le
  have hsQ : (s : ℚ) = q.num := by exact_mod_cast hsZ
  have hs : (s : ℝ) = (q : ℝ) * k := by
    have h := (Rat.mul_den_eq_num q).symm
    rw [← hsQ] at h
    exact_mod_cast h
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
  have hbound : 1 / (k : ℝ) ^ 2 ≤ 1 / 16 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hqupper : (q : ℝ) < 5 / 3 := by
    have hqerr' : (q : ℝ) - slope < 1 / (k : ℝ) ^ 2 := hqerr
    linarith [slope_upper]
  have hq_lower : (3 : ℝ) / 2 < q := slope_lower.trans hqlo
  have hlo := mul_lt_mul_of_pos_right hq_lower hkQ
  have hhi := mul_lt_mul_of_pos_right hqupper hkQ
  rw [← hs] at hlo hhi
  have hslo : k < s := by exact_mod_cast (show (k : ℝ) < s by linarith)
  have hshi : s < 2 * k := by exact_mod_cast (show (s : ℝ) < 2 * k by linarith)
  have hcompLo : 4 * k ≤ 3 * s := by
    exact_mod_cast (show 4 * (k : ℝ) ≤ 3 * s by linarith)
  have hcompHi : 3 * s ≤ 5 * k := by
    exact_mod_cast (show 3 * (s : ℝ) ≤ 5 * k by linarith)
  have hslope : slope * Real.log 2 = Real.log 3 := div_mul_cancel₀ _ log_two_pos.ne'
  have hdelta : (s : ℝ) * Real.log 2 - k * Real.log 3 =
      ((q : ℝ) - slope) * k * Real.log 2 := by
    rw [hs]
    linear_combination (k : ℝ) * hslope
  have hpos : 0 < (s : ℝ) * Real.log 2 - k * Real.log 3 := by
    rw [hdelta]
    exact mul_pos (mul_pos (sub_pos.mpr hqlo) hkQ) log_two_pos
  have hgap : (s : ℝ) * Real.log 2 - k * Real.log 3 ≤ Real.log 2 / k := by
    rw [hdelta]
    calc
      _ ≤ (1 / (k : ℝ) ^ 2) * k * Real.log 2 := by
        gcongr
      _ = _ := by field_simp
  exact ⟨k, s, (by dsimp [k]; omega), hk, q.reduced.symm, hslo, hshi,
    (by omega), (by omega), hpos, hgap⟩

#print axioms exists_positive_shapes


end CollatzConjecture.OneSidedShapes
