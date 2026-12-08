import Collatz.Community.Ledger.RealizedPeriodSpacing
import Mathlib
import Collatz.Community.Ledger.OneSidedShapes

namespace CollatzConjecture.RealizedCyclePeriods

open Function BinaryAlphabet PrimitiveCycleReduction CycleOrbitCounting

/-- Record the successive positive dyadic exponents on an actual odd-return orbit segment. -/
private theorem word_of_odd_segment (k n : ℕ) (hn : Odd n) :
    ∃ w : List ℕ, w.length = k ∧ (∀ a ∈ w, 0 < a) ∧ AffineWord w n (oddReturn^[k] n) := by
  induction k generalizing n with
  | zero => exact ⟨[], rfl, by simp, .nil n⟩
  | succ k ih =>
    have hpos : 3*n+1 ≠ 0 := by omega
    have ho : Odd (oddReturn n) :=
      Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_ordCompl Nat.prime_two hpos
        (even_iff_two_dvd.mp h))
    obtain ⟨w, hlen, ha, hpath⟩ := ih (oddReturn n) ho
    let e := (3*n+1).factorization 2
    have he : 0 < e := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hpos
      (by obtain ⟨u, hu⟩ := hn; omega)
    have hedge : 2 ^ e * oddReturn n = 3*n+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
    refine ⟨e :: w, by simp [hlen], ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact he
      · exact ha b hb
    · rw [iterate_succ_apply]
      exact .cons hedge hpath

/-- Every least positive odd-return period has a primitive positive integral word,
and that word's actual root is the specified starting integer. -/
theorem word_of_odd_period {n k : ℕ} (hn : Odd n) (hk : 0 < k)
    (hperiod : minimalPeriod oddReturn n = k) :
    ∃ w : List ℕ, w.length = k ∧ (∀ a ∈ w, 0 < a) ∧
      0 < cycleDenominator w ∧ (cycleRoot w).den = 1 ∧
      PrimitiveRotations w ∧ cycleRoot w = (n : ℚ) := by
  obtain ⟨w, hw, ha, hpath⟩ := word_of_odd_segment k n hn
  have hclosed : AffineWord w n n := by
    rwa [← hperiod, iterate_minimalPeriod] at hpath
  have hne : w ≠ [] := by intro h; simp [h] at hw; omega
  have hd := cycleDenominator_pos_of_affineWord hne hclosed
  have hr := cycleRoot_of_affineWord hne hclosed
  have hi : (cycleRoot w).den = 1 := by simp [hr]
  obtain ⟨v, hv, _, hva, hvp, hvd, hvi, hvr⟩ :=
    exists_primitive_representative w ha hd hi
  have hroot := hvr.trans hr
  let i : Fin v.length := ⟨0, List.length_pos_iff.mpr hv⟩
  have h0 : phaseHeight v i = n := by
    have hvn : cycleValue v = n := by
      exact_mod_cast (cycleRoot_eq_cycleValue hvd hvi).symm.trans hroot
    rw [phaseHeight_eq_cycleValue_rotate v hvd hvi i]
    simpa [i] using hvn
  have he := odd_period_eq_length v hva hvd hvi hvp i
  rw [h0, hperiod] at he
  exact ⟨v, he.symm, hva, hvd, hvi, hvp, hroot⟩

/-- The counted odd periods are exactly the least positive dynamical periods
of actual positive odd natural numbers. -/
theorem realized_iff_dynamical (k : ℕ) :
    Realized k ↔ 0 < k ∧ ∃ n : ℕ, 0 < n ∧ Odd n ∧ minimalPeriod oddReturn n = k := by
  constructor
  · rintro ⟨w, hw, ha, hd, hi, hp⟩
    have hne : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
    have hk := List.length_pos_iff.mpr hne
    let i : Fin w.length := ⟨0, hk⟩
    exact ⟨hw ▸ hk, phaseHeight w i, phaseHeight_pos w hd i,
      Nat.not_even_iff_odd.mp (phaseHeight_not_even w ha hd hi i),
      (odd_period_eq_length w ha hd hi hp i).trans hw⟩
  · rintro ⟨hk, n, _, hn, hperiod⟩
    obtain ⟨w, hw, ha, hd, hi, hp, _⟩ := word_of_odd_period hn hk hperiod
    exact ⟨w, hw, ha, hd, hi, hp⟩

end CollatzConjecture.RealizedCyclePeriods

namespace CollatzConjecture.SpacedPeriodDensity

open Finset

/-- An additive cost budget pays for all exceptional periods in the interval.
Every pair of nearby allowed lengths must have at least one expensive member. -/
theorem windowCount_le_of_cost (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ) {B t : ℝ} {H : ℕ}
    (hH : 0 < H) (ht : 0 < t) (x N : ℕ)
    (hcost : ∀ n, P n → 0 ≤ f n)
    (hbudget : ∑ n ∈ (Ico x (x+N)).filter P, f n ≤ B)
    (hpair : ∀ a b, P a → P b → a < b → b ≤ a + H → t ≤ f a ∨ t ≤ f b) :
    (windowCount P x N : ℝ) ≤ ((N/H : ℕ) : ℝ) + 1 + B/t := by
  classical
  let S := (Ico x (x+N)).filter P
  let A := S.filter (fun n => f n < t)
  let E := S.filter (fun n => ¬ f n < t)
  have hgood : A.card ≤ N/H+1 := by
    have hg : ∀ a b : ℕ, (P a ∧ f a < t) → (P b ∧ f b < t) →
        0 ≤ a → a < b → a + H ≤ b := by
      intro a b ha hb _ hab
      by_contra! hh
      rcases hpair a b ha.1 hb.1 hab hh.le with h | h
      · exact (not_le.mpr ha.2) h
      · exact (not_le.mpr hb.2) h
    have hr := windowCount_le (fun n => P n ∧ f n < t) hH hg x N
    have hEq : A.card = windowCount (fun n => P n ∧ f n < t) x N := by
      unfold windowCount
      congr 1
      ext n
      simp [A, S, and_assoc]
    rw [hEq]
    simpa only [Nat.zero_add] using hr
  have hbad : (E.card : ℝ) ≤ B/t := by
    apply (le_div_iff₀ ht).mpr
    calc
      (E.card : ℝ) * t = ∑ _n ∈ E, t := by simp
      _ ≤ ∑ n ∈ E, f n := sum_le_sum (fun n hn => le_of_not_gt (mem_filter.mp hn).2)
      _ ≤ ∑ n ∈ S, f n := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun n hn _ => hcost n (mem_filter.mp hn).2)
      _ ≤ B := hbudget
  have heq : A.card + E.card = S.card := card_filter_add_card_filter_not _
  have hsum : (A.card : ℝ) + E.card = (windowCount P x N : ℝ) := by
    have hS : S.card = windowCount P x N := by
      unfold windowCount
      congr 1
      ext n
      simp [S]
    rw [← hS]
    exact_mod_cast heq
  have hgR : (A.card : ℝ) ≤ ((N/H : ℕ) : ℝ) + 1 := by exact_mod_cast hgood
  linarith

end CollatzConjecture.SpacedPeriodDensity

/-! An explicit logarithmic rate for the nearby-period counting inequality. -/
namespace CollatzConjecture.UniformLogRate

private theorem linear_le_pow (m : ℕ) : 2 * m + 1 ≤ 3 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ]
    omega

private theorem log_reciprocal_bound (H : ℕ) :
    1 / (2 * (3 : ℝ)^H) ≤ Real.log (1 + 1 / (3 : ℝ)^H) := by
  let A : ℝ := 3^H
  have hA : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hapos : 0 < A := by positivity
  have hu : 1 / A ≤ 1 := (div_le_one hapos).mpr hA
  have hl := Real.le_log_one_add_of_nonneg (show 0 ≤ 1 / A by positivity)
  change 1 / (2*A) ≤ Real.log (1 + 1/A)
  apply le_trans _ hl
  apply (le_div_iff₀ (by positivity : 0 < 1/A + 2)).mpr
  field_simp
  nlinarith

/-- A bound holding for every spacing scale gives a uniform explicit O(N/log N)
bound, with the discrete logarithm rounded down. -/
theorem count_log_rate (N : ℕ) (Z B : ℝ) (hN : 81 ≤ N) (hB : 0 ≤ B)
    (hbudget : ∀ H : ℕ, 0 < H → Z ≤ (N : ℝ)/H + 1 +
      B / Real.log (1 + 1 / (3 : ℝ)^H)) :
    Z ≤ (5 + 2*B) * (N : ℝ) / (Nat.log 3 N : ℝ) := by
  let K := Nat.log 3 N
  let H := K / 2
  have hK4 : 4 ≤ K := (Nat.le_log_iff_pow_le (by decide) (by omega : N ≠ 0)).mpr
    (by norm_num; omega)
  have hH : 0 < H := by dsimp [H]; omega
  have hK : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hKpow : K ≤ 3^H := by
    apply le_trans _ (linear_le_pow H)
    dsimp [H]; omega
  have hsize : K * 3^H ≤ N := by
    calc
      K * 3^H ≤ 3^H * 3^H := Nat.mul_le_mul_right _ hKpow
      _ = 3^(H+H) := (pow_add ..).symm
      _ ≤ 3^K := Nat.pow_le_pow_right (by decide) (by dsimp [H]; omega)
      _ ≤ N := Nat.pow_log_le_self _ (by omega)
  have hbig : (K : ℝ) * 3^H ≤ N := by exact_mod_cast hsize
  have hlow : (1:ℝ) ≤ 3^H := one_le_pow₀ (by norm_num)
  have hNK : (K:ℝ) ≤ N :=
    (by simpa using mul_le_mul_of_nonneg_left hlow hK.le : (K:ℝ) ≤ K * 3^H).trans hbig
  have hKH : (K:ℝ) ≤ 3 * H := by exact_mod_cast (show K ≤ 3 * H by dsimp [H]; omega)
  have hfirst : (N : ℝ)/H ≤ 3 * N / K := by
    apply (div_le_div_iff₀ hHr hK).mpr
    nlinarith [mul_le_mul_of_nonneg_left hKH (Nat.cast_nonneg (α := ℝ) N)]
  have hlog := log_reciprocal_bound H
  have hpos : 0 < Real.log (1 + 1/(3:ℝ)^H) :=
    lt_of_lt_of_le (by positivity : 0 < 1/(2*(3:ℝ)^H)) hlog
  have hcoeff : B / Real.log (1 + 1 / (3 : ℝ)^H) ≤ 2 * B * 3^H := by
    have hh := (div_le_iff₀ (by positivity : (0:ℝ) < 2*3^H)).mp hlog
    apply (div_le_iff₀ hpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hh hB]
  have hs := hbudget H hH
  change Z ≤ (5 + 2*B) * (N:ℝ) / K
  apply (le_div_iff₀ hK).mpr
  have hv : Z ≤ 3 * N / (K:ℝ) + 1 + 2*B*3^H := by linarith
  have hw := mul_le_mul_of_nonneg_right hv hK.le
  rw [add_mul, add_mul, div_mul_cancel₀ _ hK.ne', one_mul] at hw
  nlinarith only [hw, mul_le_mul_of_nonneg_left hbig (show 0 ≤ 2*B by positivity),
    hNK, Nat.cast_nonneg (α := ℝ) N]

/-- Version accepting the integer quotient produced by interval packing. -/
theorem count_log_rate_of_nat_div (N : ℕ) (Z B : ℝ) (hN : 81 ≤ N) (hB : 0 ≤ B)
    (hbudget : ∀ H : ℕ, 0 < H → Z ≤ ((N/H : ℕ):ℝ) + 1 +
      B / Real.log (1 + 1 / (3 : ℝ)^H)) :
    Z ≤ (5 + 2*B) * (N : ℝ) / (Nat.log 3 N : ℝ) := by
  apply count_log_rate N Z B hN hB
  intro H hH
  apply (hbudget H hH).trans
  have hh : ((N/H : ℕ):ℝ) ≤ (N:ℝ)/H := by
    apply (le_div_iff₀ (by exact_mod_cast hH : (0:ℝ) < H)).mpr
    exact_mod_cast Nat.div_mul_le_self N H
  linarith

end CollatzConjecture.UniformLogRate

namespace CollatzConjecture.ConvergentSpacing

open OneSidedShapes

/-- A reduced rational has a nonzero determinant against every fraction of smaller
positive denominator, independently of the sign of either numerator. -/
private theorem determinant_ne (r : ℚ) (e : ℤ) (d : ℕ) (hd : 0 < d)
    (hdq : d < r.den) : e * r.den - (d : ℤ) * r.num ≠ 0 := by
  intro hn
  have he := congrArg Int.natAbs (sub_eq_zero.mp hn)
  have hp : e.natAbs * r.den = d * r.num.natAbs := by simpa [Int.natAbs_mul] using he
  have hm : r.den ∣ d * r.num.natAbs := hp ▸ Nat.dvd_mul_left _ _
  have hdiv : r.den ∣ d := r.reduced.symm.dvd_of_dvd_mul_right hm
  exact (not_le.mpr hdq) (Nat.le_of_dvd hd hdiv)

/-- For a good reduced approximation, integer log offsets have a reciprocal
spacing through half the approximant denominator. -/
theorem abs_log_difference (r : ℚ) (hr : |OneSidedShapes.slope - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    (e : ℤ) (d : ℕ) (hd : 0 < d) (hdq : 2*d ≤ r.den) :
    Real.log 2 / (2 * (r.den : ℝ)) ≤ |(e : ℝ)*Real.log 2 - (d : ℝ)*Real.log 3| := by
  have hQ : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdqR : 2*(d : ℝ) ≤ r.den := by exact_mod_cast hdq
  have he := determinant_ne r e d hd (by omega)
  have hAbs : (1 : ℤ) ≤ |e * r.den - (d : ℤ) * r.num| := by
    have := abs_pos.mpr he
    omega
  have hA : (1 : ℝ) ≤ |(e : ℝ) * r.den - (d : ℝ) * r.num| := by exact_mod_cast hAbs
  have hRep : (r : ℝ) * r.den = r.num := by exact_mod_cast r.mul_den_eq_num
  have hB : 1/(r.den : ℝ) ≤ |(e : ℝ)-(d : ℝ)*r| := by
    apply (div_le_iff₀ hQ).mpr
    rw [← abs_of_pos hQ, ← abs_mul]
    convert hA using 2; nlinarith [congrArg (fun x : ℝ => (d : ℝ)*x) hRep]
  have hNoise : |(d : ℝ)*(OneSidedShapes.slope-r)| ≤ 1/(2*(r.den : ℝ)) := by
    rw [abs_mul, abs_of_pos hdR]
    calc
      _ ≤ (d : ℝ)*(1 / (r.den : ℝ)^2) := by gcongr
      _ ≤ _ := by apply (le_div_iff₀ (by positivity : (0 : ℝ)<2*r.den)).mpr
                  field_simp
                  nlinarith [mul_nonneg (sub_nonneg.mpr hdqR) hQ.le]
  have htri : |(e : ℝ)-(d : ℝ)*r| ≤ |(e : ℝ)-(d : ℝ)*OneSidedShapes.slope| + |(d : ℝ)*(OneSidedShapes.slope-r)| := by
    convert abs_add_le ((e : ℝ)-(d : ℝ)*OneSidedShapes.slope) ((d : ℝ)*(OneSidedShapes.slope-r)) using 2; ring
  have hmin : 1/(2*(r.den : ℝ)) ≤ |(e : ℝ)-(d : ℝ)*OneSidedShapes.slope| := by
    have hx : 2 * (1/(2*(r.den : ℝ))) = 1/(r.den : ℝ) := by field_simp
    linarith
  have heq : OneSidedShapes.slope * Real.log 2 = Real.log 3 := div_mul_cancel₀ _ log_two_pos.ne'
  have hscaled := mul_le_mul_of_nonneg_right hmin log_two_pos.le
  rw [← abs_of_pos log_two_pos, ← abs_mul] at hscaled
  convert hscaled using 1
  · rw [abs_of_pos log_two_pos]
    ring
  · congr 1
    nlinarith [congrArg (fun z : ℝ => (d : ℝ)*z) heq]

theorem exists_large_denominator_spacing (N : ℕ) :
    ∃ q : ℕ, N < q ∧ ∀ e : ℤ, ∀ d : ℕ, 0 < d → 2*d ≤ q →
      Real.log 2 / (2 * (q : ℝ)) ≤ |(e : ℝ)*Real.log 2 - (d : ℝ)*Real.log 3| := by
  obtain ⟨r, hr, hden⟩ := good_denominators_unbounded OneSidedShapes.slope slope_irrational
    (by linarith [slope_lower]) (by linarith [slope_upper]) N
  exact ⟨r.den, hden, abs_log_difference r hr⟩

end CollatzConjecture.ConvergentSpacing

namespace CollatzConjecture.ConvergentSpacing

/-- An additive cost budget and the available integer-log spacing force a
square-root count simultaneously on every translate of arbitrarily long intervals. -/
theorem cofinal_square_count (count : ℕ → ℕ → ℕ) (B : ℝ)
    (hcount : ∀ {H : ℕ} {t : ℝ}, 0 < H → 0 < t →
      (∀ e : ℤ, ∀ d : ℕ, 0 < d → d ≤ H →
        t ≤ |(e : ℝ)*Real.log 2 - (d : ℝ)*Real.log 3|) →
      ∀ x N : ℕ, (count x N : ℝ) ≤ ((N/H : ℕ) : ℝ) + 1 + B/t)
    (L : ℕ) :
    ∃ q : ℕ, L < q ∧ 2 ≤ q ∧ ∀ x : ℕ,
      (count x (q^2) : ℝ) ≤ (5 + 2*B/Real.log 2) * q := by
  obtain ⟨q,hq,hsep⟩ := exists_large_denominator_spacing (max L 1)
  have hq2 : 2 ≤ q := by omega
  have hhalf : 0 < q/2 := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have h2 := OneSidedShapes.log_two_pos
  have ht : 0 < Real.log 2 / (2*(q : ℝ)) := by positivity
  have hquot : q^2/(q/2) ≤ 3*q := by
    apply Nat.div_le_of_le_mul
    calc
      q^2 = q*q := by ring
      _ ≤ (3*(q/2))*q := Nat.mul_le_mul_right _ (by omega)
      _ = (q/2)*(3*q) := by ring
  have hquotR : ((q^2/(q/2) : ℕ) : ℝ) ≤ 3*(q : ℝ) := by exact_mod_cast hquot
  refine ⟨q, by omega, hq2, ?_⟩
  intro x
  have hc := hcount hhalf ht (fun e d hd hdh => hsep e d hd (by omega)) x (q^2)
  have hcost : B/(Real.log 2 / (2*(q : ℝ))) = (2*B/Real.log 2)*q := by
    rw [div_div_eq_mul_div]
    ring
  rw [hcost] at hc
  linarith

end CollatzConjecture.ConvergentSpacing

namespace CollatzConjecture.RealizedCyclePeriods

open Finset BinaryAlphabet

/-- The joint upper bound for the sum of defects with phase floor one. -/
noncomputable def budget : ℝ := (1/3 : ℝ) * CycleHarmonicTail.tailConstant

theorem budget_pos : 0 < budget := mul_pos (by norm_num) CycleHarmonicTail.tailConstant_pos

private noncomputable def representative (k : ℕ) : List ℕ := by
  classical
  exact if h : Realized k then Classical.choose h else []

private theorem representative_spec {k : ℕ} (h : Realized k) :
    (representative k).length = k ∧ (∀ a ∈ representative k, 0 < a) ∧
    0 < cycleDenominator (representative k) ∧ (cycleRoot (representative k)).den = 1 ∧
    PrimitiveRotations (representative k) := by
  simpa only [representative, dite_eq_left h] using Classical.choose_spec h

private theorem representative_budget (S : Finset ℕ) (hS : ∀ k ∈ S, Realized k) :
    ∑ k ∈ S, defect (representative k) ≤ budget := by
  classical
  have hw (k : ℕ) (hk : k ∈ S) := representative_spec (hS k hk)
  have hdis : Set.PairwiseDisjoint (↑S)
      (fun k => CycleShapeSparsity.phaseSet (representative k)) := by
    intro k hk l hl hkl
    apply disjoint_left.mpr
    intro n hn hm
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    obtain ⟨j, _, h⟩ := mem_image.mp hm
    obtain ⟨hkv,ha,hd,hi,hp⟩ := hw k hk
    obtain ⟨hlv,la,ld,li,lp⟩ := hw l hl
    exact CycleOrbitCounting.phase_ne_of_length_ne _ _ ha hd hi hp la ld li lp
      (by rwa [hkv,hlv]) i j h.symm
  have h := CycleShapeSparsity.total_defect_le S representative
    (fun k hk => (hw k hk).2.1) (fun k hk => (hw k hk).2.2.1)
    (fun k hk => (hw k hk).2.2.2.1) (fun k hk => (hw k hk).2.2.2.2)
    hdis (M := 1) (by decide) (fun k hk i => phaseHeight_pos _ (hw k hk).2.2.1 i)
  simpa [defect, budget] using h

private theorem rep_pos {k : ℕ} (h : Realized k) : 0 < defect (representative k) := by
  obtain ⟨_,ha,hd,hi,hp⟩ := representative_spec h
  exact defect_pos _ ha hd hi hp

private theorem count_from_pair {H : ℕ} {t : ℝ} (hH : 0 < H) (ht : 0 < t)
    (hpair : ∀ a b, Realized a → Realized b → a < b → b ≤ a + H →
      t ≤ defect (representative a) ∨ t ≤ defect (representative b)) (x N : ℕ) :
    (SpacedPeriodDensity.windowCount Realized x N : ℝ) ≤
      ((N/H : ℕ):ℝ) + 1 + budget / t := by
  classical
  apply SpacedPeriodDensity.windowCount_le_of_cost Realized
    (fun k => defect (representative k)) hH ht x N (fun k h => (rep_pos h).le) _ hpair
  exact representative_budget _ (fun _ hn => (mem_filter.mp hn).2)

theorem count_of_separation {H : ℕ} {t : ℝ} (hH : 0 < H) (ht : 0 < t)
    (hsep : ∀ e : ℤ, ∀ d : ℕ, 0 < d → d ≤ H →
      t ≤ |(e : ℝ)*Real.log 2 - (d : ℝ)*Real.log 3|) (x N : ℕ) :
    (SpacedPeriodDensity.windowCount Realized x N : ℝ) ≤
      ((N/H : ℕ):ℝ) + 1 + budget / t := by
  apply count_from_pair hH ht _ x N
  intro a b ha hb hab hclose
  have he := hsep ((representative b).sum - (representative a).sum : ℤ) (b-a)
    (by omega) (by omega)
  simp only [Int.cast_sub, Int.cast_natCast] at he
  rw [Nat.cast_sub hab.le] at he
  have hx : t ≤ |defect (representative b) - defect (representative a)| := by
    unfold defect
    rw [(representative_spec ha).1, (representative_spec hb).1]
    convert he using 2
    ring
  by_contra! h
  have Habs := abs_lt.mpr (show -t < defect (representative b) - defect (representative a) ∧
      defect (representative b) - defect (representative a) < t by
    constructor <;> linarith [rep_pos ha, rep_pos hb, h.1, h.2])
  exact (not_lt_of_ge hx) Habs

theorem count_with_block (x N H : ℕ) (hH : 0 < H) :
    (SpacedPeriodDensity.windowCount Realized x N : ℝ) ≤
      ((N/H : ℕ):ℝ) + 1 + budget / PeriodSpacing.threshold H := by
  apply count_from_pair hH (PeriodSpacing.threshold_pos H) _ x N
  intro a b ha hb hab hc
  have hw := PeriodSpacing.nearby_period_obstruction H a (representative a).sum
    b (representative b).sum hab hc
  simpa only [defect, (representative_spec ha).1, (representative_spec hb).1] using
    hw (by simpa [defect, (representative_spec ha).1] using rep_pos ha)
       (by simpa [defect, (representative_spec hb).1] using rep_pos hb)

theorem uniform_log_rate (x N : ℕ) (hN : 81 ≤ N) :
    (SpacedPeriodDensity.windowCount Realized x N : ℝ) ≤
      (5 + 2*budget) * (N : ℝ) / (Nat.log 3 N : ℝ) :=
  UniformLogRate.count_log_rate_of_nat_div N _ _ hN budget_pos.le (count_with_block x N)

end CollatzConjecture.RealizedCyclePeriods

namespace CollatzConjecture.RealizedCyclePeriods

/-- On arbitrarily large square window lengths, the same explicit square-root
bound holds at every translate, for all realized primitive integer periods. -/
theorem cofinal_square_root_rate (L : ℕ) : ∃ q : ℕ, L < q ∧ 2 ≤ q ∧
    ∀ x : ℕ, (SpacedPeriodDensity.windowCount Realized x (q^2) : ℝ) ≤
      (5 + 2*budget / Real.log 2) * q :=
  ConvergentSpacing.cofinal_square_count (SpacedPeriodDensity.windowCount Realized) budget
    (fun hH ht hs x N => count_of_separation hH ht hs x N) L

end CollatzConjecture.RealizedCyclePeriods
