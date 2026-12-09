import Collatz.Ledger.MinimumScoreDownstream
import Collatz.Ledger.ShortcutCriticalEntryTail

/-! # Centered affine approximants along actual odd corridors -/

namespace CollatzConjecture

open Finset Function Set Filter
open scoped Topology

/-- This rational score pulls back the shifted height. Along a block of
odd inputs the shift removes the inhomogeneous term exactly. -/
noncomputable def shortcutCenteredEndpointScore (t n : ℕ) : ℝ :=
  (2 : ℝ)^t * ((shortcutStep^[t] n : ℝ)+1) / (3 : ℝ)^shortcutOddCount t n

private theorem oddCount_eq_length_of_allOdd {j y : ℕ} (h : AllOddShortcutPrefix j y) :
    shortcutOddCount j y = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hinit : AllOddShortcutPrefix j y := fun i hi => h i (by omega)
    have hj : ¬Even (shortcutStep^[j] y) := h j (by omega)
    rw [shortcutOddCount_add, ih hinit]
    simp [shortcutOddCount,hj]

private theorem shortcut_iterate_after_prefix (t j n : ℕ) :
    shortcutStep^[t+j] n = shortcutStep^[j] (shortcutStep^[t] n) := by
  rw [Nat.add_comm t j, iterate_add_apply]

/-- The real centered score is unchanged by any genuine all-odd extension. -/
theorem shortcutCenteredEndpointScore_add_eq_of_allOdd {n t j : ℕ}
    (ho : AllOddShortcutPrefix j (shortcutStep^[t] n)) :
    shortcutCenteredEndpointScore (t+j) n = shortcutCenteredEndpointScore t n := by
  have hNat := shortcutIterate_add_one_of_allOdd ho
  have h : (2 : ℝ)^j * ((shortcutStep^[j] (shortcutStep^[t] n) : ℝ)+1) =
      (3 : ℝ)^j * ((shortcutStep^[t] n : ℝ)+1) := by exact_mod_cast hNat
  unfold shortcutCenteredEndpointScore
  rw [shortcut_iterate_after_prefix, shortcutOddCount_add, oddCount_eq_length_of_allOdd ho,
    pow_add (2 : ℝ), pow_add (3 : ℝ), mul_assoc, h]
  field_simp

/-- The numerator of the centered score is divisible by the dyadic clock
of the end of the corridor while the denominator uses its starting clock. -/
theorem shortcutCenteredEndpointScore_exists_late_dyadic_numerator {n t j : ℕ}
    (ho : AllOddShortcutPrefix j (shortcutStep^[t] n)) :
    ∃ m : ℕ, 0 < m ∧ shortcutStep^[t] n+1 = 2^j*m ∧
      shortcutCenteredEndpointScore t n = (2 : ℝ)^(t+j) * (m : ℝ) / (3 : ℝ)^shortcutOddCount t n := by
  have hd : (2 : ℕ)^j ∣ shortcutStep^[t] n+1 := by
    have hc : ((2 : ℕ)^j).Coprime ((3 : ℕ)^j) :=
      ((by decide : Nat.Coprime 2 3).pow_left j).pow_right j
    apply hc.dvd_of_dvd_mul_left
    rw [← shortcutIterate_add_one_of_allOdd ho]
    exact dvd_mul_right _ _
  obtain ⟨m,hm⟩ := hd
  have hmpos : 0 < m := by
    by_contra! hz
    have hz' : m = 0 := by omega
    simp [hz'] at hm
  refine ⟨m,hmpos,hm,?_⟩
  have hmR : (shortcutStep^[t] n : ℝ)+1 = (2 : ℝ)^j * (m : ℝ) := by exact_mod_cast hm
  rw [shortcutCenteredEndpointScore, hmR, pow_add, mul_assoc]

/-- An uncentered truncation at an odd input stays at least one third of
one affine unit from the limit. -/
theorem shortcutRawScore_scaled_limit_gap_ge {n t : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n)
    (ho : Odd (shortcutStep^[t] n)) :
    (1/3 : ℝ) ≤ ((3 : ℝ)^shortcutOddCount t n / (2 : ℝ)^t) *
      |shortcutLimitScore n - shortcutEndpointScore t n| := by
  have hscore : shortcutEndpointScore (t+1) n ≤ shortcutLimitScore n :=
    le_csSup (bddAbove_shortcutEndpointScore_of_unbounded hn hu) (Set.mem_range_self (t+1))
  rw [shortcutEndpointScore_succ, ite_eq_right (Nat.not_even_iff_odd.mpr ho), pow_succ (3 : ℝ)] at hscore
  have hgap : (2 : ℝ)^t / ((3 : ℝ)^shortcutOddCount t n * 3) ≤
      shortcutLimitScore n - shortcutEndpointScore t n := by linarith only [hscore]
  have hnonneg : 0 ≤ shortcutLimitScore n-shortcutEndpointScore t n := (by positivity :
    0 ≤ (2 : ℝ)^t / ((3 : ℝ)^shortcutOddCount t n * 3)).trans hgap
  rw [abs_of_nonneg hnonneg]
  calc
    _ = ((3 : ℝ)^shortcutOddCount t n / (2 : ℝ)^t) *
        ((2 : ℝ)^t / ((3 : ℝ)^shortcutOddCount t n * 3)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap (by positivity)

/-- In the centered approximation, the product of the denominator, the
real error and the inverse of the later dyadic clock is an exact tail error. -/
theorem shortcutCenteredScore_scaled_limit_gap_eq {n t j : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n)
    (ho : AllOddShortcutPrefix j (shortcutStep^[t] n)) :
    ((3 : ℝ)^shortcutOddCount t n / (2 : ℝ)^(t+j)) *
      |shortcutLimitScore n - shortcutCenteredEndpointScore t n| =
    |shortcutLimitScore (shortcutStep^[t+j] n) - ((shortcutStep^[t+j] n : ℝ)+1)| / (3 : ℝ)^j := by
  rw [← shortcutCenteredEndpointScore_add_eq_of_allOdd ho, shortcutLimitScore_iterate hn hu (t+j)]
  unfold shortcutCenteredEndpointScore
  rw [show (2 : ℝ)^(t+j) * ((shortcutStep^[t+j] n : ℝ)+1) / (3 : ℝ)^shortcutOddCount (t+j) n =
    ((2 : ℝ)^(t+j) / (3 : ℝ)^shortcutOddCount (t+j) n) * ((shortcutStep^[t+j] n : ℝ)+1) by ring,
    ← mul_sub, abs_mul, abs_of_pos (by positivity :
      0 < (2 : ℝ)^(t+j) / (3 : ℝ)^shortcutOddCount (t+j) n),
    shortcutOddCount_add, oddCount_eq_length_of_allOdd ho, pow_add (3 : ℝ)]
  field_simp

/-- A high escaping tail controls its own additive error using the explicit
logarithmic correction from dyadic packing. -/
theorem shortcutLimitScore_sub_start_le_of_dyadicLower {x a : ℕ}
    (hx : 0 < x) (hu : HasUnboundedOrbit x) (hhigh : ∀ i, 2^a ≤ shortcutStep^[i] x) :
    shortcutLimitScore x - (x : ℝ) ≤ (x : ℝ) *
      (Real.exp (300 * (99/50 : ℝ)^10 * (99/100 : ℝ)^a) - 1) := by
  let E := 300 * (99/50 : ℝ)^10 * (99/100 : ℝ)^a
  suffices h : shortcutLimitScore x ≤ (x : ℝ)*Real.exp E by
    change shortcutLimitScore x - (x : ℝ) ≤ (x : ℝ)*(Real.exp E-1)
    linarith only [h]
  unfold shortcutLimitScore
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨i,rfl⟩
  have hw := shortcutHeight_eq_coefficient_mul_exp hx i
  have hc := shortcutCorrection_prefix_le_of_unbounded_of_dyadicLower hx hu (k := i) (a := a)
    (fun j _ => hhigh j)
  calc
    shortcutEndpointScore i x = (x : ℝ) * Real.exp (∑ j ∈ range i, shortcutLogCorrection (shortcutStep^[j] x)) := by
      unfold shortcutEndpointScore
      rw [hw]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc) (Nat.cast_nonneg _)

/-- An explicit upper bound for the centered product. The coefficient of
the correction is the shifted odd-run cofactor, rather than the starting
height of the run. -/
theorem shortcutCenteredScore_scaled_limit_gap_le_of_dyadicLower {n t j a m : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n) (ho : AllOddShortcutPrefix j (shortcutStep^[t] n))
    (hm : shortcutStep^[t] n+1 = 2^j*m)
    (hhigh : ∀ i, 2^a ≤ shortcutStep^[i] (shortcutStep^[t+j] n)) :
    ((3 : ℝ)^shortcutOddCount t n / (2 : ℝ)^(t+j)) *
      |shortcutLimitScore n - shortcutCenteredEndpointScore t n| ≤
    1 / (3 : ℝ)^j + (m : ℝ) * (Real.exp (300*(99/50 : ℝ)^10*(99/100 : ℝ)^a)-1) := by
  let z := shortcutStep^[t+j] n
  let E := 300 * (99/50 : ℝ)^10 * (99/100 : ℝ)^a
  have hz : 0 < z := (Nat.pow_pos (by decide : 0 < 2)).trans_le (by simpa [z] using hhigh 0)
  have hzU : HasUnboundedOrbit z := by
    have he := hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := t+j) (u := 0) (n := n) (r := z)
      (by simp [z])
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit z).2 (fun hzB =>
      (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).1 hu (he.2 hzB))
  have hzNat : z+1 = 3^j*m := by
    have h := shortcutIterate_add_one_of_allOdd ho
    rw [hm, ← shortcut_iterate_after_prefix] at h
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
    simpa only [z,mul_assoc,mul_left_comm (3^j) (2^j)] using h
  have hzR : (z : ℝ)+1 = (3 : ℝ)^j*(m : ℝ) := by exact_mod_cast hzNat
  have hδ : 0 ≤ Real.exp E-1 := sub_nonneg.mpr (Real.one_le_exp (by dsimp [E]; positivity))
  have htail := shortcutLimitScore_sub_start_le_of_dyadicLower hz hzU (by simpa [z] using hhigh)
  change shortcutLimitScore z - (z : ℝ) ≤ (z : ℝ)*(Real.exp E-1) at htail
  have hlo := shortcutLimitScore_ge_start hz hzU
  have habs : |shortcutLimitScore z - ((z : ℝ)+1)| ≤ (z : ℝ)* (Real.exp E-1) + 1 := by
    apply abs_le.mpr
    have hzδ := mul_nonneg (Nat.cast_nonneg z) hδ
    exact ⟨by linarith only [hzδ,hlo], by linarith only [htail]⟩
  rw [shortcutCenteredScore_scaled_limit_gap_eq hn hu ho]
  change |shortcutLimitScore z - ((z : ℝ)+1)| / (3 : ℝ)^j ≤ 1/(3 : ℝ)^j + (m : ℝ)*(Real.exp E-1)
  calc
    _ ≤ ((z : ℝ)*(Real.exp E-1)+1)/(3 : ℝ)^j := div_le_div_of_nonneg_right habs (by positivity)
    _ ≤ (((z : ℝ)+1)*(Real.exp E-1)+1)/(3 : ℝ)^j := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith : (z : ℝ) ≤ (z : ℝ)+1) hδ) le_rfl
    _ = _ := by rw [hzR]; field_simp; ring

/-- A fixed positive rational with a power-of-three denominator can equal
the centered score at only finitely many clocks. -/
theorem eventually_shortcutCenteredEndpointScore_ne_ternary_rational (n p k : ℕ) (hp : 0 < p) :
    ∀ᶠ t in atTop, shortcutCenteredEndpointScore t n ≠ (p : ℝ)/(3 : ℝ)^k := by
  apply eventually_atTop.2
  refine ⟨p, fun t ht he => ?_⟩
  unfold shortcutCenteredEndpointScore at he
  have hcR : ((2 : ℝ)^t * ((shortcutStep^[t] n : ℝ)+1)) * (3 : ℝ)^k =
      (p : ℝ)*(3 : ℝ)^shortcutOddCount t n := (div_eq_div_iff (by positivity) (by positivity)).mp he
  have hc : (2 : ℕ)^t * (shortcutStep^[t] n+1) * 3^k = p * 3^shortcutOddCount t n := by exact_mod_cast hcR
  have hdiv : (2 : ℕ)^t ∣ (3 : ℕ)^shortcutOddCount t n * p := by
    refine ⟨(shortcutStep^[t] n+1)*3^k, ?_⟩
    rw [mul_comm _ p, ← hc, mul_assoc]
  have hcp : ((2 : ℕ)^t).Coprime ((3 : ℕ)^shortcutOddCount t n) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hle := Nat.le_of_dvd hp (hcp.dvd_of_dvd_mul_left hdiv)
  exact (not_lt_of_ge hle) (ht.trans_lt (Nat.lt_two_pow_self (n := t)))

/-- Values singled out by a simultaneous real and dyadic/ternary linear-form
estimate. Finiteness is supplied explicitly when a Diophantine theorem is used. -/
def centeredApproximationCandidates (L ε : ℝ) : Set ℝ :=
  {r | ∃ (b k m : ℕ), 0 < m ∧ r = (2 : ℝ)^b * (m : ℝ)/(3 : ℝ)^k ∧
    ((3 : ℝ)^k/(2 : ℝ)^b) * |L-r| < (max ((2 : ℝ)^b * (m : ℝ)) ((3 : ℝ)^k))^(-ε)}

private theorem eventually_centeredScore_notin_finite_candidates {n : ℕ} {L ε : ℝ}
    (hf : (centeredApproximationCandidates L ε).Finite) :
    ∀ᶠ t in atTop, shortcutCenteredEndpointScore t n ∉ centeredApproximationCandidates L ε := by
  classical
  have h : ∀ᶠ t in atTop, ∀ r ∈ hf.toFinset, shortcutCenteredEndpointScore t n ≠ r :=
    (eventually_all_finset hf.toFinset).2 (by
    intro r hr
    obtain ⟨b,k,m,hm,he,_⟩ := hf.mem_toFinset.mp hr
    have hrepr : r = (((2 : ℕ)^b*m : ℕ) : ℝ)/(3 : ℝ)^k := by push_cast; exact he
    rw [hrepr]
    exact eventually_shortcutCenteredEndpointScore_ne_ternary_rational n _ k (by positivity))
  exact h.mono (fun t ht hm => ht _ (hf.mem_toFinset.mpr hm) rfl)

/-- A finiteness theorem for the simultaneous approximants forbids any
cofinal supply of genuine long odd corridors that beats the threshold. -/
theorem eventual_shortcutCenteredScore_threshold_of_finite_candidates
    {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) {ε : ℝ}
    (hf : (centeredApproximationCandidates (shortcutLimitScore n) ε).Finite) :
    ∀ᶠ t in atTop, ∀ j a m : ℕ, AllOddShortcutPrefix j (shortcutStep^[t] n) →
      shortcutStep^[t] n+1 = 2^j*m →
      (∀ i, 2^a ≤ shortcutStep^[i] (shortcutStep^[t+j] n)) →
      (max ((2 : ℝ)^(t+j) * (m : ℝ)) ((3 : ℝ)^shortcutOddCount t n))^(-ε) ≤
        1 / (3 : ℝ)^j + (m : ℝ) * (Real.exp (300*(99/50 : ℝ)^10*(99/100 : ℝ)^a)-1) := by
  filter_upwards [eventually_centeredScore_notin_finite_candidates (n := n) hf] with t ht
  intro j a m ho hm hhigh
  by_contra! hbad
  apply ht
  have hmpos : 0 < m := by
    by_contra! hz
    have he : m = 0 := by omega
    simp [he] at hm
  have hmR : (shortcutStep^[t] n : ℝ)+1 = (2 : ℝ)^j*(m : ℝ) := by exact_mod_cast hm
  have hreal : shortcutCenteredEndpointScore t n =
      (2 : ℝ)^(t+j)*(m : ℝ)/(3 : ℝ)^shortcutOddCount t n := by
    rw [shortcutCenteredEndpointScore, hmR, pow_add, mul_assoc]
  exact ⟨t+j, shortcutOddCount t n,m,hmpos,hreal,
    (shortcutCenteredScore_scaled_limit_gap_le_of_dyadicLower hn hu ho hm hhigh).trans_lt hbad⟩

#print axioms shortcutCenteredEndpointScore_add_eq_of_allOdd
#print axioms shortcutCenteredEndpointScore_exists_late_dyadic_numerator
#print axioms shortcutRawScore_scaled_limit_gap_ge
#print axioms shortcutCenteredScore_scaled_limit_gap_eq
#print axioms shortcutLimitScore_sub_start_le_of_dyadicLower
#print axioms shortcutCenteredScore_scaled_limit_gap_le_of_dyadicLower
#print axioms eventually_shortcutCenteredEndpointScore_ne_ternary_rational
#print axioms eventual_shortcutCenteredScore_threshold_of_finite_candidates

end CollatzConjecture
