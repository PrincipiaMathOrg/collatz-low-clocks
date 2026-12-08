import Collatz.Community.Ledger.JointResultantQuantitative
import Collatz.Community.Ledger.MerleTwoLogBound

/-!
Explicit joint-root denominator bounds for the lacunary rank-polynomial
family from the campaign's joint-resultants.md.  The factorization is a
structural premise on the canonical polynomial of the actual word.
All analytic costs and the logarithmic separation are proved; no low-cost
factorization for arbitrary words or global cycle exclusion is asserted.
-/

namespace CollatzConjecture.LacunaryRankDenominators

open Polynomial Finset JointResultantQuantitative
open scoped BigOperators

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

noncomputable def seed : ℤ[X] := X^3-X+1

noncomputable def product (J : ℕ) : ℤ[X] :=
  ∏ j ∈ range J, seed.comp (X^(4^j))

theorem seed_monic : seed.Monic := by
  unfold seed
  monicity; norm_num

theorem seed_natDegree : seed.natDegree = 3 := by
  unfold seed
  compute_degree; norm_num

theorem seed_logMahler_le_two : logMahler seed ≤ 2 := by
  let p : ℂ[X] := X^3-X+1
  have hmap : seed.map (Int.castRingHom ℂ) = p := by simp [seed, p]
  have hs : p.support ⊆ {0,1,3} := by
    intro i hi
    by_contra hn
    have h0 : i ≠ 0 := by intro h; subst i; simp at hn
    have h1 : i ≠ 1 := by intro h; subst i; simp at hn
    have h3 : i ≠ 3 := by intro h; subst i; simp at hn
    have hz : p.coeff i = 0 := by
      simp [p, Polynomial.coeff_X, Polynomial.coeff_one, h0, Ne.symm h1, h3]
    exact (mem_support_iff.mp hi) hz
  have hsum : p.sum (fun _ a => ‖a‖) ≤ 3 := by
    change (∑ i ∈ p.support, ‖p.coeff i‖) ≤ 3
    calc
      _ ≤ ∑ i ∈ ({0,1,3} : Finset ℕ), ‖p.coeff i‖ :=
        sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
      _ = 3 := by norm_num [p, Polynomial.coeff_X, Polynomial.coeff_one]
  have hp : p ≠ 0 := by
    have hm : p.Monic := by dsimp [p]; monicity; norm_num
    exact hm.ne_zero
  have hmeasure := (mahlerMeasure_le_sum_norm_coeff p).trans hsum
  unfold logMahler
  rw [hmap, logMahlerMeasure_eq_log_MahlerMeasure]
  exact (Real.log_le_log (mahlerMeasure_pos_of_ne_zero hp) hmeasure).trans
    (by linarith [Real.log_three_lt_d9])

theorem seed_factorCost_le (k j : ℕ) :
    factorCost seed k (4^j) ≤
      15*(4:ℝ)^j+15*(2:ℝ)^j*Real.sqrt k := by
  have hsqrt : Real.sqrt (3*(4:ℝ)^j*k*logMahler seed) ≤
      3*(2:ℝ)^j*Real.sqrt k := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hsq : ((2:ℝ)^j)^2 = (4:ℝ)^j := by
      rw [sq, ← mul_pow]
      norm_num
    have hL := mul_le_mul_of_nonneg_left seed_logMahler_le_two
      (by positivity : 0 ≤ 3*(4:ℝ)^j*k)
    have hk := Real.sq_sqrt (Nat.cast_nonneg k)
    calc
      _ ≤ 6*(4:ℝ)^j*k := by nlinarith only [hL]
      _ ≤ 9*(4:ℝ)^j*k := by
        nlinarith only [mul_nonneg (by positivity : 0 ≤ (4:ℝ)^j)
          (Nat.cast_nonneg (α:=ℝ) k)]
      _ = (3*(2:ℝ)^j*Real.sqrt k)^2 := by
        rw [mul_pow, mul_pow, hsq, hk]
        ring
  unfold factorCost
  rw [seed_natDegree]
  push_cast
  linarith

theorem total_factorCost_le_quarter (k J : ℕ) (hscale : 4096*4^J ≤ k) :
    (∑ j ∈ range J, factorCost seed k (4^j)) ≤ (k:ℝ)/4 := by
  have hsum := sum_le_sum (fun j (_ : j ∈ range J) => seed_factorCost_le k j)
  have h4 := geom_sum_mul (4:ℝ) J
  have h2 := geom_sum_mul (2:ℝ) J
  have hscaleR : 4096*(4:ℝ)^J ≤ (k:ℝ) := by exact_mod_cast hscale
  have hsq : ((2:ℝ)^J)^2 = (4:ℝ)^J := by
    rw [sq, ← mul_pow]
    norm_num
  have hroot : 64*(2:ℝ)^J ≤ Real.sqrt k := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, hsq, Real.sq_sqrt (Nat.cast_nonneg k)]
    norm_num only [Nat.reducePow]
    exact hscaleR
  have hmul := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg k)
  have hroot2 := Real.sq_sqrt (Nat.cast_nonneg k)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at hsum
  have hnon : 0 ≤ Real.sqrt k := Real.sqrt_nonneg k
  nlinarith only [hsum,h4,h2,hscaleR,hmul,hroot2,hnon,
    show (0:ℝ) ≤ k from Nat.cast_nonneg k]

/-- A reciprocal lower bound for the actual logarithmic defect gives a
linear lower bound for the logarithm of the positive power difference. -/
theorem log_power_difference_lower (k s D : ℕ) (hk : 0 < k)
    (hD : 0 < D) (hvalue : (D:ℝ) = (2:ℝ)^s-(3:ℝ)^k)
    (hgap : 1/((2:ℝ)^k-1) ≤ (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3) :
    (k:ℝ)*(Real.log 3-Real.log 2) < Real.log D := by
  have h2 : (1:ℝ) < 2^k := one_lt_pow₀ (by norm_num) hk.ne'
  have hdiv := Real.log_le_sub_one_of_pos
    (by positivity : 0 < (2:ℝ)^s/(3:ℝ)^k)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_pow] at hdiv
  have hup : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 ≤ (D:ℝ)/(3:ℝ)^k := by
    rw [hvalue, sub_div, div_self (by positivity : (3:ℝ)^k ≠ 0)]
    exact hdiv
  have hlo : 1/(2:ℝ)^k < 1/((2:ℝ)^k-1) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hh := (div_lt_div_iff₀ (by positivity : 0 < (2:ℝ)^k)
    (by positivity : 0 < (3:ℝ)^k)).mp ((hlo.trans_le hgap).trans_le hup)
  have hDR : (0:ℝ) < D := by exact_mod_cast hD
  have hl := Real.log_lt_log (by positivity : 0 < (3:ℝ)^k)
    (show (3:ℝ)^k < (D:ℝ)*2^k by nlinarith only [hh])
  rw [Real.log_mul hDR.ne' (by positivity), Real.log_pow, Real.log_pow] at hl
  linarith


/-- The accepted all-period two-log bound supplies the needed separation,
without an additional hypothesis on the defect or on the denominator. -/
theorem log_cycleDenominator_lower (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hks : w.length ≤ w.sum) (hk : 20000 < w.length) :
    (2/5:ℝ)*w.length < Real.log (cycleDenominatorNat w) := by
  have hpow : (3:ℝ)^w.length < (2:ℝ)^w.sum := by
    exact_mod_cast sub_pos.mp hd
  have hp := Real.log_lt_log (by positivity : 0 < (3:ℝ)^w.length) hpow
  rw [Real.log_pow,Real.log_pow] at hp
  have hgap := Logs23.lam_lower_standard w.length (w.sum-w.length) hk
  rw [Nat.add_sub_of_le hks] at hgap
  rw [abs_of_pos (sub_pos.mpr hp)] at hgap
  have hvalue : (cycleDenominatorNat w:ℝ) = (2:ℝ)^w.sum-(3:ℝ)^w.length := by
    have hc := cycleDenominatorNat_cast w hd
    unfold cycleDenominator at hc
    exact_mod_cast hc
  have hl := log_power_difference_lower w.length w.sum (cycleDenominatorNat w)
    (by omega) (CycleRankPolynomial.denominator_pos w hd) hvalue hgap
  have hsmall : (2/5:ℝ) ≤ Real.log 3-Real.log 2 := by
    linarith [Real.log_three_gt_d9,Real.log_two_lt_d9]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg w.length))
    (by simpa only [mul_comm] using hl)

/-- An explicit exponential denominator bound for the lacunary family.
The only profile premise is the displayed polynomial factorization. -/
theorem denominator_exp_lower_bound (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum)
    (hks : w.length < w.sum) (hsk : w.sum ≤ 2*w.length)
    (J : ℕ) (hscale : 4096*4^J ≤ w.length) (hk : 20000 < w.length)
    (hfactor : X^w.length-C 2 ∣
      (X-1)*CycleRankPolynomial.polynomial w-product J) :
    Real.exp ((3/20:ℝ)*w.length) < ((cycleRoot w).den:ℝ) := by
  have hcost := total_factorCost_le_quarter w.length J hscale
  have hDlog := log_cycleDenominator_lower w hd hks.le hk
  have hbound := actual_denominator_lower_bound w hd hcop hks hsk
    (range J) (fun _ => seed) (fun j => 4^j) (X-1)
    (by intros; exact seed_monic) (by intros; positivity) hfactor
  have hDR : (0:ℝ) < cycleDenominatorNat w := by
    exact_mod_cast CycleRankPolynomial.denominator_pos w hd
  apply lt_of_lt_of_le _ hbound
  rw [← Real.exp_log hDR, ← Real.exp_add]
  apply Real.exp_lt_exp.mpr
  linarith only [hDlog,hcost]

theorem denominator_gt_one (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum)
    (hks : w.length < w.sum) (hsk : w.sum ≤ 2*w.length)
    (J : ℕ) (hscale : 4096*4^J ≤ w.length) (hk : 20000 < w.length)
    (hfactor : X^w.length-C 2 ∣
      (X-1)*CycleRankPolynomial.polynomial w-product J) :
    1 < (cycleRoot w).den := by
  have he := denominator_exp_lower_bound w hd hcop hks hsk J hscale hk hfactor
  have h1 : (1:ℝ) ≤ Real.exp ((3/20:ℝ)*w.length) :=
    Real.one_le_exp (by positivity)
  exact_mod_cast h1.trans_lt he

/-- The infinite structural class contains no nontrivial integral cycle word. -/
theorem root_one_of_lacunary_rank (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) (hi : (cycleRoot w).den = 1)
    (J : ℕ) (hscale : 4096*4^J ≤ w.length) (hk : 20000 < w.length)
    (hfactor : X^w.length-C 2 ∣
      (X-1)*CycleRankPolynomial.polynomial w-product J) :
    cycleRoot w = 1 := by
  by_contra hne
  obtain ⟨hks,hsk⟩ := cycleWord_sum_range_of_nontrivial_integral_root hd hi hne
  have h := denominator_gt_one w hd hcop hks hsk.le J hscale hk hfactor
  omega

end CollatzConjecture.LacunaryRankDenominators
