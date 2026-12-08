import Collatz.Community.Ledger.JointResultantAnalysis
import Collatz.Community.Ledger.JointResultantCertificates
import Collatz.Ledger.CycleRealization

/-!
# Quantitative joint-resultant bounds for actual cycle words

For monic F, the two modular powers give the explicit cancellation bound
log gcd(D, F(z^m)) <= 5*d*m + 5*sqrt(d*m*k*logMahler(F)).
The actual-word interfaces import the canonical rank polynomial and derive
all modular-root/divisor inputs. The stated factorization and coprime shape
remain explicit; no universal low-cost factorization is asserted.
-/

namespace CollatzConjecture.JointResultantQuantitative

open Polynomial
open scoped BigOperators

theorem log_resultant_shortRelation_le (F : ℤ[X]) (hF : F.Monic)
    (k s m p q : ℕ) (hm : 0 < m) (hp : 0 < p) (hq : 0 < q) :
    Real.log ((F.resultant (JointResultantCertificates.shortRelation k s m p q)).natAbs : ℝ) ≤
      F.natDegree * Real.log ((3 : ℝ) ^ (m * q) + 2 ^ (m * p)) +
        |(k : ℝ) * p - (s : ℝ) * q| * logMahler F := by
  have hR := JointResultantCertificates.resultant_shortRelation_ne_zero F hF k s m p q hm hp hq
  have hAbs2 : (2 : ℤ).natAbs = 2 := by decide
  have hAbs3 : (3 : ℤ).natAbs = 3 := by decide
  by_cases hle : s * q ≤ k * p
  · have hJ : JointResultantCertificates.shortRelation k s m p q =
        C ((3 : ℤ) ^ (m * q)) * X ^ (k * p - s * q) - C (2 ^ (m * p)) := by
      simp only [JointResultantCertificates.shortRelation, hle, ↓reduceIte]
    have hres := congrArg (fun J : ℤ[X] => F.resultant J) hJ
    have hR' : F.resultant
        (C ((3 : ℤ) ^ (m * q)) * X ^ (k * p - s * q) - C (2 ^ (m * p))) ≠ 0 := by
      rw [← hres]
      exact hR
    have hb := log_int_resultant_binomial_le F hF
      ((3 : ℤ) ^ (m * q)) (2 ^ (m * p)) (k * p - s * q) hR' (by positivity)
    have hER : (s : ℝ) * q ≤ (k : ℝ) * p := by exact_mod_cast hle
    have hE : ((k * p - s * q : ℕ) : ℝ) =
        |(k : ℝ) * p - (s : ℝ) * q| := by
      rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul, abs_of_nonneg (sub_nonneg.mpr hER)]
    simpa only [Int.natAbs_pow, hAbs2, hAbs3, Nat.cast_pow, Nat.cast_ofNat, hE,
      ← hres] using hb
  · have hle' : k * p ≤ s * q := le_of_lt (lt_of_not_ge hle)
    have hJ : JointResultantCertificates.shortRelation k s m p q =
        C ((2 : ℤ) ^ (m * p)) * X ^ (s * q - k * p) - C (3 ^ (m * q)) := by
      simp only [JointResultantCertificates.shortRelation, hle, ↓reduceIte]
    have hres := congrArg (fun J : ℤ[X] => F.resultant J) hJ
    have hR' : F.resultant
        (C ((2 : ℤ) ^ (m * p)) * X ^ (s * q - k * p) - C (3 ^ (m * q))) ≠ 0 := by
      rw [← hres]
      exact hR
    have hb := log_int_resultant_binomial_le F hF
      ((2 : ℤ) ^ (m * p)) (3 ^ (m * q)) (s * q - k * p) hR' (by positivity)
    have hER : (k : ℝ) * p ≤ (s : ℝ) * q := by exact_mod_cast hle'
    have hE : ((s * q - k * p : ℕ) : ℝ) =
        |(k : ℝ) * p - (s : ℝ) * q| := by
      rw [Nat.cast_sub hle', Nat.cast_mul, Nat.cast_mul, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hER)]
    simpa only [Int.natAbs_pow, hAbs2, hAbs3, Nat.cast_pow, Nat.cast_ofNat, hE,
      ← hres, add_comm] using hb

theorem short_coefficients_log_bound (m p q H : ℕ) (hp : p ≤ 2 * H) (hq : q ≤ H) :
    Real.log ((3 : ℝ) ^ (m * q) + 2 ^ (m * p)) ≤
      Real.log 2 + 2 * (m : ℝ) * H * Real.log 3 := by
  have hq' : m * q ≤ 2 * m * H := by
    have hh := Nat.mul_le_mul_left m hq
    nlinarith
  have hp' : m * p ≤ 2 * m * H := by
    have hh := Nat.mul_le_mul_left m hp
    nlinarith
  have h3 : (3 : ℝ) ^ (m * q) ≤ 3 ^ (2 * m * H) :=
    pow_le_pow_right₀ (by norm_num) hq'
  have h2 : (2 : ℝ) ^ (m * p) ≤ 3 ^ (2 * m * H) := by
    apply (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)
      (m * p)).trans
    exact pow_le_pow_right₀ (by norm_num) hp'
  have hs : (3 : ℝ) ^ (m * q) + 2 ^ (m * p) ≤ 2 * 3 ^ (2 * m * H) := by linarith
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 3 ^ (m * q) + 2 ^ (m * p)) hs
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hl

theorem log_gcd_window_bound (F : ℤ[X]) (hF : F.Monic)
    (D k s m H : ℕ) (z : ℤ)
    (hD : 0 < D) (hk : 0 < k) (hks : k < s) (hsk : s ≤ 2 * k)
    (hm : 0 < m) (hH : 0 < H)
    (hz2 : Int.ModEq (D : ℤ) (z ^ k) 2)
    (hz3 : Int.ModEq (D : ℤ) (z ^ s) 3) :
    Real.log (Nat.gcd D (F.eval (z ^ m)).natAbs : ℝ) ≤
      F.natDegree * Real.log 2 +
      2 * (F.natDegree : ℝ) * m * H * Real.log 3 +
      (k : ℝ) * logMahler F / (H + 1) := by
  obtain ⟨p, q, hp, hq, hpH, hqH, hE⟩ := positive_short_relation k s H hk hks hsk hH
  have hbound := JointResultantCertificates.gcd_le_resultant F hF D k s m p q z hm hp hq hz2 hz3
  have hGpos : 0 < (Nat.gcd D (F.eval (z ^ m)).natAbs : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left (F.eval (z ^ m)).natAbs hD
  have hboundR : (Nat.gcd D (F.eval (z ^ m)).natAbs : ℝ) ≤
      ((F.resultant (JointResultantCertificates.shortRelation k s m p q)).natAbs : ℝ) := by
    exact_mod_cast hbound
  have hlog := Real.log_le_log hGpos hboundR
  have hres := log_resultant_shortRelation_le F hF k s m p q hm hp hq
  have hc := short_coefficients_log_bound m p q H hpH hqH
  have hL := logMahler_nonneg F hF
  calc
    Real.log (Nat.gcd D (F.eval (z ^ m)).natAbs : ℝ) ≤
        Real.log ((F.resultant (JointResultantCertificates.shortRelation k s m p q)).natAbs : ℝ) :=
      hlog
    _ ≤ F.natDegree * Real.log ((3 : ℝ) ^ (m * q) + 2 ^ (m * p)) +
        |(k : ℝ) * p - (s : ℝ) * q| * logMahler F := hres
    _ ≤ F.natDegree * (Real.log 2 + 2 * (m : ℝ) * H * Real.log 3) +
        ((k : ℝ) / (H + 1)) * logMahler F :=
      add_le_add (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right hE hL)
    _ = _ := by ring

noncomputable def factorCost (F : ℤ[X]) (k m : ℕ) : ℝ :=
  5 * (F.natDegree : ℝ) * m +
    5 * Real.sqrt ((F.natDegree : ℝ) * m * k * logMahler F)

theorem factorCost_nonneg (F : ℤ[X]) (k m : ℕ) : 0 ≤ factorCost F k m := by
  unfold factorCost
  positivity

theorem log_gcd_le_factorCost (F : ℤ[X]) (hF : F.Monic)
    (D k s m : ℕ) (z : ℤ)
    (hD : 0 < D) (hk : 0 < k) (hks : k < s) (hsk : s ≤ 2 * k)
    (hm : 0 < m)
    (hz2 : Int.ModEq (D : ℤ) (z ^ k) 2)
    (hz3 : Int.ModEq (D : ℤ) (z ^ s) 3) :
    Real.log (Nat.gcd D (F.eval (z ^ m)).natAbs : ℝ) ≤ factorCost F k m := by
  by_cases hd : F.natDegree = 0
  · have he : F = 1 := eq_one_of_monic_natDegree_zero hF hd
    subst F
    simp [factorCost, logMahler]
  · let u : ℝ := F.natDegree * m
    let v : ℝ := k * logMahler F
    have hu : 0 < u := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hd) (by exact_mod_cast hm)
    have hv : 0 ≤ v := mul_nonneg (Nat.cast_nonneg k) (logMahler_nonneg F hF)
    obtain ⟨H, hH, hopt⟩ := exists_integer_window_bound u v hu hv
    have hwindow := log_gcd_window_bound F hF D k s m H z hD hk hks hsk hm hH hz2 hz3
    have hlog2 : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hh
      exact hh
    have hlog3 : Real.log 3 ≤ 2 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      norm_num at hh
      exact hh
    have hdle : (F.natDegree : ℝ) ≤ u := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      dsimp [u]
      nlinarith [Nat.cast_nonneg (α := ℝ) F.natDegree]
    have hterm : F.natDegree * Real.log 2 +
        2 * (F.natDegree : ℝ) * m * H * Real.log 3 +
        (k : ℝ) * logMahler F / (H + 1) ≤ u + 4 * u * H + v / (H + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg F.natDegree)
      have h2 := mul_le_mul_of_nonneg_left hlog3
        (by positivity : 0 ≤ 2 * (F.natDegree : ℝ) * m * H)
      dsimp [u, v] at hdle ⊢
      nlinarith
    have hfinal := hwindow.trans (hterm.trans hopt)
    simpa only [factorCost, u, v, mul_assoc] using hfinal

theorem actual_factor_cost_bound {ι : Type*}
    (w : List ℕ) (hd : 0 < cycleDenominator w) (hcop : Nat.Coprime w.length w.sum)
    (hks : w.length < w.sum) (hsk : w.sum ≤ 2 * w.length)
    (t : Finset ι) (F : ι → ℤ[X]) (m : ι → ℕ) (P : ℤ[X])
    (hF : ∀ i ∈ t, (F i).Monic) (hm : ∀ i ∈ t, 0 < m i)
    (hfactor : X ^ w.length - C 2 ∣ P * CycleRankPolynomial.polynomial w -
      ∏ i ∈ t, (F i).comp (X ^ m i)) :
    Real.log ((cycleDenominatorNat w / (cycleRoot w).den : ℕ) : ℝ) ≤
      ∑ i ∈ t, factorCost (F i) w.length (m i) := by
  have hk : 0 < w.length := List.length_pos_iff.mpr (CycleRankPolynomial.word_nonempty w hd)
  apply CycleRankPolynomial.actual_factor_log_cost w hd hcop t F m
    (fun i => factorCost (F i) w.length (m i)) P hfactor
  intro a ha2 ha3 i hi
  exact log_gcd_le_factorCost (F i) (hF i hi) (cycleDenominatorNat w)
    w.length w.sum (m i) a (CycleRankPolynomial.denominator_pos w hd)
    hk hks hsk (hm i hi) ha2 ha3

theorem actual_denominator_lower_bound {ι : Type*}
    (w : List ℕ) (hd : 0 < cycleDenominator w) (hcop : Nat.Coprime w.length w.sum)
    (hks : w.length < w.sum) (hsk : w.sum ≤ 2 * w.length)
    (t : Finset ι) (F : ι → ℤ[X]) (m : ι → ℕ) (P : ℤ[X])
    (hF : ∀ i ∈ t, (F i).Monic) (hm : ∀ i ∈ t, 0 < m i)
    (hfactor : X ^ w.length - C 2 ∣ P * CycleRankPolynomial.polynomial w -
      ∏ i ∈ t, (F i).comp (X ^ m i)) :
    (cycleDenominatorNat w : ℝ) *
        Real.exp (-(∑ i ∈ t, factorCost (F i) w.length (m i))) ≤
      ((cycleRoot w).den : ℝ) := by
  let D := cycleDenominatorNat w
  let b := (cycleRoot w).den
  let C := ∑ i ∈ t, factorCost (F i) w.length (m i)
  have hD : 0 < D := CycleRankPolynomial.denominator_pos w hd
  have hb : b ∣ D := by
    dsimp [b, D]
    rw [cycleRoot_den w hd]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hA : 0 < D / b := Nat.div_pos (Nat.le_of_dvd hD hb) (Rat.pos _)
  have hlog := actual_factor_cost_bound w hd hcop hks hsk t F m P hF hm hfactor
  change Real.log ((D / b : ℕ) : ℝ) ≤ C at hlog
  have hbound : ((D / b : ℕ) : ℝ) ≤ Real.exp C := by
    have hh := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (by exact_mod_cast hA)] at hh
  have hprod : ((D / b : ℕ) : ℝ) * b = D := by
    exact_mod_cast Nat.div_mul_cancel hb
  have hmul : (D : ℝ) ≤ Real.exp C * b := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg b)
  change (D : ℝ) * Real.exp (-C) ≤ (b : ℝ)
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos C)).mpr (by simpa only [mul_comm] using hmul)

theorem integral_cycle_factor_cost_barrier {ι : Type*}
    (w : List ℕ) (hd : 0 < cycleDenominator w) (hcop : Nat.Coprime w.length w.sum)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1)
    (t : Finset ι) (F : ι → ℤ[X]) (m : ι → ℕ) (P : ℤ[X])
    (hF : ∀ i ∈ t, (F i).Monic) (hm : ∀ i ∈ t, 0 < m i)
    (hfactor : X ^ w.length - C 2 ∣ P * CycleRankPolynomial.polynomial w -
      ∏ i ∈ t, (F i).comp (X ^ m i)) :
    Real.log (cycleDenominatorNat w : ℝ) ≤
      ∑ i ∈ t, factorCost (F i) w.length (m i) := by
  obtain ⟨hks, hsk⟩ := cycleWord_sum_range_of_nontrivial_integral_root hd hi hne
  have hbound := actual_factor_cost_bound w hd hcop hks hsk.le t F m P hF hm hfactor
  simpa only [hi, Nat.div_one] using hbound

theorem root_eq_one_of_small_factor_cost {ι : Type*}
    (w : List ℕ) (hd : 0 < cycleDenominator w) (hcop : Nat.Coprime w.length w.sum)
    (hi : (cycleRoot w).den = 1)
    (t : Finset ι) (F : ι → ℤ[X]) (m : ι → ℕ) (P : ℤ[X])
    (hF : ∀ i ∈ t, (F i).Monic) (hm : ∀ i ∈ t, 0 < m i)
    (hfactor : X ^ w.length - C 2 ∣ P * CycleRankPolynomial.polynomial w -
      ∏ i ∈ t, (F i).comp (X ^ m i))
    (hsmall : (∑ i ∈ t, factorCost (F i) w.length (m i)) <
      Real.log (cycleDenominatorNat w : ℝ)) :
    cycleRoot w = 1 := by
  by_contra hne
  exact (not_lt_of_ge (integral_cycle_factor_cost_barrier w hd hcop hi hne
    t F m P hF hm hfactor)) hsmall

end CollatzConjecture.JointResultantQuantitative

#print axioms CollatzConjecture.JointResultantQuantitative.log_resultant_shortRelation_le
#print axioms CollatzConjecture.JointResultantQuantitative.short_coefficients_log_bound
#print axioms CollatzConjecture.JointResultantQuantitative.log_gcd_window_bound
#print axioms CollatzConjecture.JointResultantQuantitative.factorCost_nonneg
#print axioms CollatzConjecture.JointResultantQuantitative.log_gcd_le_factorCost
#print axioms CollatzConjecture.JointResultantQuantitative.actual_factor_cost_bound
#print axioms CollatzConjecture.JointResultantQuantitative.actual_denominator_lower_bound
#print axioms CollatzConjecture.JointResultantQuantitative.integral_cycle_factor_cost_barrier
#print axioms CollatzConjecture.JointResultantQuantitative.root_eq_one_of_small_factor_cost
