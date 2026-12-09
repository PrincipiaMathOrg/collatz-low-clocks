import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Analytic ingredients for the quantitative joint-resultant bound

The binomial resultant estimate uses actual complex root multiplicities and
Mathlib's Mahler product identity. Positive short relations are obtained from
Dirichlet approximation; the final integer-window lemma optimizes their cost.
-/

namespace CollatzConjecture.JointResultantQuantitative

open Polynomial
open scoped BigOperators

theorem binomial_eval_norm_le (A B z : ℂ) (e : ℕ) :
    ‖(C A * X ^ e - C B).eval z‖ ≤
      (‖A‖ + ‖B‖) * (max 1 ‖z‖) ^ e := by
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  have hp : ‖z‖ ^ e ≤ (max 1 ‖z‖) ^ e :=
    pow_le_pow_left₀ (norm_nonneg z) (le_max_right 1 ‖z‖) e
  have h1 : 1 ≤ (max 1 ‖z‖) ^ e := one_le_pow₀ (le_max_left 1 ‖z‖)
  calc
    ‖A * z ^ e - B‖ ≤ ‖A * z ^ e‖ + ‖B‖ := norm_sub_le _ _
    _ = ‖A‖ * ‖z‖ ^ e + ‖B‖ * 1 := by rw [norm_mul, norm_pow]; ring
    _ ≤ ‖A‖ * (max 1 ‖z‖) ^ e + ‖B‖ * (max 1 ‖z‖) ^ e :=
      add_le_add (mul_le_mul_of_nonneg_left hp (norm_nonneg A))
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg B))
    _ = _ := by ring

theorem norm_resultant_binomial_le (F : ℂ[X]) (hF : F.Monic)
    (A B : ℂ) (e n : ℕ) (hn : (C A * X ^ e - C B).natDegree ≤ n) :
    ‖resultant F (C A * X ^ e - C B) F.natDegree n‖ ≤
      (‖A‖ + ‖B‖) ^ F.natDegree * F.mahlerMeasure ^ e := by
  rw [resultant_eq_prod_eval F (C A * X ^ e - C B) n hn (IsAlgClosed.splits F)]
  simp only [hF.leadingCoeff, one_pow, one_mul, Multiset.norm_prod, Multiset.map_map]
  have hM := mahlerMeasure_eq_leadingCoeff_mul_prod_roots F
  rw [hF.leadingCoeff, norm_one, one_mul] at hM
  calc
    (F.roots.map (fun z => ‖(C A * X ^ e - C B).eval z‖)).prod ≤
        (F.roots.map (fun z => (‖A‖ + ‖B‖) * (max 1 ‖z‖) ^ e)).prod :=
      Multiset.prod_map_le_prod_map₀ _ _ (fun z _ => norm_nonneg _)
        (fun z _ => binomial_eval_norm_le A B z e)
    _ = _ := by
      rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
        Multiset.prod_map_pow, ← hM, ← (IsAlgClosed.splits F).natDegree_eq_card_roots]

noncomputable def logMahler (F : ℤ[X]) : ℝ :=
  (F.map (Int.castRingHom ℂ)).logMahlerMeasure

theorem logMahler_nonneg (F : ℤ[X]) (hF : F.Monic) : 0 ≤ logMahler F := by
  have hm : (F.map (Int.castRingHom ℂ)).Monic := hF.map _
  have hM : 1 ≤ (F.map (Int.castRingHom ℂ)).mahlerMeasure :=
    one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by rw [hm.leadingCoeff]; simp)
  rw [logMahler, logMahlerMeasure_eq_log_MahlerMeasure]
  exact Real.log_nonneg hM

theorem int_resultant_binomial_le (F : ℤ[X]) (hF : F.Monic)
    (A B : ℤ) (e : ℕ) :
    ((F.resultant (C A * X ^ e - C B)).natAbs : ℝ) ≤
      ((A.natAbs : ℝ) + (B.natAbs : ℝ)) ^ F.natDegree *
        (F.map (Int.castRingHom ℂ)).mahlerMeasure ^ e := by
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  let J : ℤ[X] := C A * X ^ e - C B
  have hJ : J.map φ = C (A : ℂ) * X ^ e - C (B : ℂ) := by
    simp only [J, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X]
    rfl
  have hn : (C (A : ℂ) * X ^ e - C (B : ℂ)).natDegree ≤ J.natDegree := by
    rw [← hJ]
    exact natDegree_map_le
  have h := norm_resultant_binomial_le (F.map φ) (hF.map φ)
    (A : ℂ) (B : ℂ) e J.natDegree hn
  have hres : resultant (F.map φ) (C (A : ℂ) * X ^ e - C (B : ℂ))
      (F.map φ).natDegree J.natDegree = (F.resultant J : ℂ) := by
    rw [hF.natDegree_map φ, ← hJ, resultant_map_map]
    rfl
  rw [hres, hF.natDegree_map φ] at h
  simpa [φ, J] using h

theorem log_int_resultant_binomial_le (F : ℤ[X]) (hF : F.Monic)
    (A B : ℤ) (e : ℕ) (hR : F.resultant (C A * X ^ e - C B) ≠ 0)
    (hAB : 0 < (A.natAbs : ℝ) + (B.natAbs : ℝ)) :
    Real.log ((F.resultant (C A * X ^ e - C B)).natAbs : ℝ) ≤
      F.natDegree * Real.log ((A.natAbs : ℝ) + (B.natAbs : ℝ)) + e * logMahler F := by
  have hM : 0 < (F.map (Int.castRingHom ℂ)).mahlerMeasure :=
    mahlerMeasure_pos_of_ne_zero (hF.map _).ne_zero
  have hpos : 0 < ((F.resultant (C A * X ^ e - C B)).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr hR
  have h := Real.log_le_log hpos (int_resultant_binomial_le F hF A B e)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    ← logMahlerMeasure_eq_log_MahlerMeasure] at h
  exact h

end CollatzConjecture.JointResultantQuantitative


namespace CollatzConjecture.JointResultantQuantitative

theorem positive_short_relation (k s H : ℕ)
    (hk : 0 < k) (hks : k < s) (hsk : s ≤ 2 * k) (hH : 0 < H) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p ≤ 2 * H ∧ q ≤ H ∧
      |(k : ℝ) * p - (s : ℝ) * q| ≤ (k : ℝ) / (H + 1) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hratio : (1 : ℝ) < (s : ℝ) / k :=
    (lt_div_iff₀ hkR).mpr (by simpa only [one_mul] using (show (k : ℝ) < s by exact_mod_cast hks))
  have hratio2 : (s : ℝ) / k ≤ 2 :=
    (div_le_iff₀ hkR).mpr (by exact_mod_cast hsk)
  obtain ⟨p, q, hq, hqH, herr⟩ :=
    Real.exists_int_int_abs_mul_sub_le ((s : ℝ) / k) hH
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqHR : (q : ℝ) ≤ H := by exact_mod_cast hqH
  have he1 : |(q : ℝ) * ((s : ℝ) / k) - p| < 1 := by
    apply herr.trans_lt
    apply (div_lt_one (by positivity : (0 : ℝ) < H + 1)).mpr
    linarith
  have hqratio : (1 : ℝ) < q * ((s : ℝ) / k) := by
    have hh := mul_le_mul_of_nonneg_right hq1 (le_of_lt (zero_lt_one.trans hratio))
    nlinarith
  have hpR : (0 : ℝ) < p := by
    have he := (abs_lt.mp he1).2
    linarith
  have hp : (0 : ℤ) < p := by exact_mod_cast hpR
  have hqratio2 : (q : ℝ) * ((s : ℝ) / k) ≤ 2 * H := by
    have hh := mul_le_mul_of_nonneg_left hratio2 hqR.le
    nlinarith
  have hpHR : (p : ℝ) < 2 * H + 1 := by
    have he := (abs_lt.mp he1).1
    linarith
  have hpHZ : p ≤ 2 * (H : ℤ) := by
    have he : p < 2 * (H : ℤ) + 1 := by exact_mod_cast hpHR
    omega
  have hpn : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp.le
  have hqn : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq.le
  have hpnR : (p.toNat : ℝ) = p := by exact_mod_cast hpn
  have hqnR : (q.toNat : ℝ) = q := by exact_mod_cast hqn
  refine ⟨p.toNat, q.toNat, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (0 : ℤ) < p.toNat by simpa only [hpn] using hp)
  · exact_mod_cast (show (0 : ℤ) < q.toNat by simpa only [hqn] using hq)
  · exact_mod_cast (show (p.toNat : ℤ) ≤ 2 * (H : ℤ) by simpa only [hpn] using hpHZ)
  · exact_mod_cast (show (q.toNat : ℤ) ≤ H by simpa only [hqn] using hqH)
  · have herr' : |(q.toNat : ℝ) * ((s : ℝ) / k) - p.toNat| ≤ 1 / (H + 1) := by
      simpa only [hpnR, hqnR] using herr
    have heq : (k : ℝ) * ((q.toNat : ℝ) * ((s : ℝ) / k) - p.toNat) =
        (s : ℝ) * q.toNat - (k : ℝ) * p.toNat := by
      field_simp
    calc
      |(k : ℝ) * p.toNat - (s : ℝ) * q.toNat| =
          |(s : ℝ) * q.toNat - (k : ℝ) * p.toNat| := abs_sub_comm _ _
      _ = |(k : ℝ) * ((q.toNat : ℝ) * ((s : ℝ) / k) - p.toNat)| :=
        congrArg abs heq.symm
      _ = (k : ℝ) * |(q.toNat : ℝ) * ((s : ℝ) / k) - p.toNat| := by
        rw [abs_mul, abs_of_pos hkR]
      _ ≤ (k : ℝ) * (1 / (H + 1)) := mul_le_mul_of_nonneg_left herr' hkR.le
      _ = (k : ℝ) / (H + 1) := by ring

theorem exists_integer_window_bound (u v : ℝ) (hu : 0 < u) (hv : 0 ≤ v) :
    ∃ H : ℕ, 0 < H ∧
      u + 4 * u * H + v / (H + 1) ≤ 5 * u + 5 * Real.sqrt (u * v) := by
  let S := Real.sqrt (u * v)
  let t := S / u
  let H : ℕ := max 1 ⌈t⌉₊
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have ht : 0 ≤ t := div_nonneg hS hu.le
  have hH : 0 < H := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  have htH : t ≤ (H : ℝ) := (Nat.le_ceil t).trans (by
    exact_mod_cast (le_max_right 1 ⌈t⌉₊))
  have hHle : (H : ℝ) ≤ 1 + t := by
    by_cases hc : 1 ≤ ⌈t⌉₊
    · dsimp [H]
      rw [max_eq_right hc]
      have he := Nat.ceil_lt_add_one ht
      linarith
    · dsimp [H]
      rw [max_eq_left (by omega)]
      norm_num
      exact ht
  have hut : u * t = S := by
    dsimp [t]
    field_simp
  have hsq : S ^ 2 = u * v := Real.sq_sqrt (mul_nonneg hu.le hv)
  have hSt : S * t = v := by
    dsimp [t]
    field_simp [hu.ne']; nlinarith [hsq]
  have hfrac : v / ((H : ℝ) + 1) ≤ S := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < H + 1)).mpr
    have hh := mul_le_mul_of_nonneg_left htH hS
    nlinarith
  refine ⟨H, hH, ?_⟩
  have hU := mul_le_mul_of_nonneg_left hHle (by positivity : 0 ≤ 4 * u)
  calc
    u + 4 * u * H + v / (H + 1) ≤ u + 4 * u * (1 + t) + S := by linarith
    _ = 5 * u + 5 * Real.sqrt (u * v) := by dsimp [S] at hut ⊢; nlinarith

end CollatzConjecture.JointResultantQuantitative

#print axioms CollatzConjecture.JointResultantQuantitative.binomial_eval_norm_le
#print axioms CollatzConjecture.JointResultantQuantitative.norm_resultant_binomial_le
#print axioms CollatzConjecture.JointResultantQuantitative.logMahler_nonneg
#print axioms CollatzConjecture.JointResultantQuantitative.int_resultant_binomial_le
#print axioms CollatzConjecture.JointResultantQuantitative.log_int_resultant_binomial_le
#print axioms CollatzConjecture.JointResultantQuantitative.positive_short_relation
#print axioms CollatzConjecture.JointResultantQuantitative.exists_integer_window_bound
