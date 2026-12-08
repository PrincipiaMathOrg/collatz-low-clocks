import Collatz.Ledger.PhaseCorrection
import Collatz.Ledger.LastExit
import Collatz.Ledger.BoundedOrbitDensity

/-! # The critical parity drift on an actual orbit -/

namespace CollatzConjecture

open Filter Function

/-- For the first `k` shortcut steps, the odd count times `log 3` minus `k * log 2`. -/
noncomputable def shortcutParityDrift (k n : ℕ) : ℝ :=
  Real.log (shortcutSlope k n : ℝ) - (k : ℝ) * Real.log 2

private theorem shortcutSlope_pos (k n : ℕ) : 0 < shortcutSlope k n := by
  induction k generalizing n with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    rw [shortcutSlope]
    exact Nat.mul_pos (by split <;> decide) (ih _)

private theorem shortcutIterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < shortcutStep^[k] n := by
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate k n
  rw [← hi]
  exact iterate_collatzStep_pos hn i

private theorem log_shortcutStep {n : ℕ} (hn : 0 < n) :
    Real.log (shortcutStep n : ℝ) = Real.log (n : ℝ) +
      Real.log (if Even n then (1 : ℝ) else 3) - Real.log 2 + shortcutLogCorrection n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases he : Even n
  · have hNat : shortcutStep n * 2 = n := by
      rw [shortcutStep, ite_eq_left he]
      rw [Nat.even_iff] at he
      omega
    have hR : (shortcutStep n : ℝ) = (n : ℝ) / 2 := by
      apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
      exact_mod_cast hNat
    rw [hR, Real.log_div hnR.ne' (by norm_num), shortcutLogCorrection,
      ite_eq_left he, ite_eq_left he, Real.log_one]
    ring
  · have hNat : shortcutStep n * 2 = 3 * n + 1 := by
      rw [shortcutStep, ite_eq_right he]
      rw [Nat.even_iff] at he
      omega
    have hR : (shortcutStep n : ℝ) = (3 * (n : ℝ) + 1) / 2 := by
      apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
      exact_mod_cast hNat
    have hfactor : 3 * (n : ℝ) + 1 = 3 * (n : ℝ) * (1 + 1 / (3 * (n : ℝ))) := by
      field_simp [hnR.ne']
    rw [hR, Real.log_div (by positivity) (by norm_num), hfactor,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hnR.ne',
      shortcutLogCorrection, ite_eq_right he, ite_eq_right he]
    ring

/-- The exact log height is the initial log height, parity drift, and accumulated correction. -/
theorem log_shortcutIterate_eq_parityDrift_add_correction {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Real.log (shortcutStep^[k] n : ℝ) = Real.log (n : ℝ) + shortcutParityDrift k n +
      ∑ j ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[j] n) := by
  induction k generalizing n with
  | zero => simp [shortcutParityDrift, shortcutSlope]
  | succ k ih =>
    have hn' : 0 < shortcutStep n := by simpa using shortcutIterate_pos hn 1
    rw [iterate_succ_apply, ih hn', Finset.sum_range_succ']
    simp only [iterate_zero_apply, iterate_succ_apply]
    simp only [shortcutParityDrift, shortcutSlope, Nat.cast_mul, Nat.cast_succ]
    have hm : ((if Even n then 1 else 3 : ℕ) : ℝ) = if Even n then 1 else 3 := by
      split <;> norm_num
    rw [hm, Real.log_mul (by split <;> norm_num) (by exact_mod_cast (shortcutSlope_pos k _).ne'),
      log_shortcutStep hn]
    ring

private theorem ordinaryIterate_eq_shortcut_or_intermediate (n i : ℕ) :
    ∃ j : ℕ, collatzStep^[i] n = shortcutStep^[j] n ∨
      (¬Even (shortcutStep^[j] n) ∧ collatzStep^[i] n = 3 * shortcutStep^[j] n + 1) := by
  induction i with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ i ih =>
    obtain ⟨j, hj | ⟨hnj, hj⟩⟩ := ih
    · by_cases hEven : Even (shortcutStep^[j] n)
      · refine ⟨j + 1, Or.inl ?_⟩
        rw [iterate_succ_apply', hj, iterate_succ_apply', collatzStep, shortcutStep,
          ite_eq_left hEven, ite_eq_left hEven]
      · exact ⟨j, Or.inr ⟨hEven, by rw [iterate_succ_apply', hj, collatzStep, ite_eq_right hEven]⟩⟩
    · have he : Even (3 * shortcutStep^[j] n + 1) := by
        rw [Nat.even_iff] at hnj ⊢
        omega
      refine ⟨j + 1, Or.inl ?_⟩
      rw [iterate_succ_apply', hj, iterate_succ_apply', collatzStep, shortcutStep,
        ite_eq_left he, ite_eq_right hnj]

/-- An odd ordinary iterate is present in the shortcut orbit. -/
theorem exists_shortcutIterate_eq_oddCollatzIterate {n i : ℕ}
    (ho : Odd (collatzStep^[i] n)) : ∃ j, shortcutStep^[j] n = collatzStep^[i] n := by
  obtain ⟨j, hj | ⟨he, hj⟩⟩ := ordinaryIterate_eq_shortcut_or_intermediate n i
  · exact ⟨j, hj.symm⟩
  · rw [hj, Nat.odd_iff] at ho
    rw [Nat.even_iff] at he
    omega

/-- Ordinary states outside the residue class one modulo three cannot be
the intermediate state omitted by a shortcut step. -/
theorem exists_shortcutIterate_eq_collatzIterate_of_mod_three_ne_one {n i : ℕ}
    (hmod : collatzStep^[i] n % 3 ≠ 1) : ∃ j, shortcutStep^[j] n = collatzStep^[i] n := by
  obtain ⟨j, hj | ⟨_, hj⟩⟩ := ordinaryIterate_eq_shortcut_or_intermediate n i
  · exact ⟨j, hj.symm⟩
  · rw [hj] at hmod
    omega

/-- An ordinary orbit is bounded exactly when its shortcut orbit is bounded. -/
theorem hasBoundedOrbit_iff_shortcutBound (n : ℕ) :
    HasBoundedOrbit n ↔ ∃ B : ℕ, ∀ k : ℕ, shortcutStep^[k] n ≤ B := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, fun k => ?_⟩
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate k n
    rw [← hi]
    exact hB i
  · rintro ⟨B, hB⟩
    refine ⟨3 * B + 1, fun i => ?_⟩
    obtain ⟨j, hj | ⟨_, hj⟩⟩ := ordinaryIterate_eq_shortcut_or_intermediate n i <;>
      rw [hj] <;> have := hB j <;> omega

/-- Bounded orbits have bounded parity drift, without any assumption about corrections. -/
theorem shortcutParityDrift_bounded_of_boundedOrbit {n : ℕ} (hn : 0 < n)
    (hb : HasBoundedOrbit n) : ∃ C : ℝ, ∀ k, shortcutParityDrift k n ≤ C := by
  obtain ⟨B, hB⟩ := (hasBoundedOrbit_iff_shortcutBound n).mp hb
  refine ⟨Real.log (B : ℝ) - Real.log (n : ℝ), fun k => ?_⟩
  have hpos : (0 : ℝ) < shortcutStep^[k] n := by exact_mod_cast shortcutIterate_pos hn k
  have hle : (shortcutStep^[k] n : ℝ) ≤ B := by exact_mod_cast hB k
  have hlog := Real.log_le_log hpos hle
  rw [log_shortcutIterate_eq_parityDrift_add_correction hn] at hlog
  have hcorr : 0 ≤ ∑ j ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[j] n) :=
    Finset.sum_nonneg (fun _ _ => shortcutLogCorrection_nonneg _)
  linarith

/-- With bounded accumulated corrections, an escaping orbit has parity drift tending to infinity. -/
theorem tendsto_shortcutParityDrift_of_unbounded {n : ℕ} (hn : 0 < n)
    (hdiv : HasUnboundedOrbit n) {C : ℝ}
    (hC : ∀ k, (∑ j ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[j] n)) ≤ C) :
    Tendsto (fun k => shortcutParityDrift k n) atTop atTop := by
  have hshort : ∀ B, ∃ k, B < shortcutStep^[k] n := by
    by_contra! hB
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit n).mp hdiv)
      ((hasBoundedOrbit_iff_shortcutBound n).mpr hB)
  have hheight : Tendsto (fun k => shortcutStep^[k] n) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    obtain ⟨j, _, hj⟩ := exists_last_visit_of_unbounded (le_max_left n B) hshort
    filter_upwards [eventually_gt_atTop j] with k hk
    exact (le_max_right n B).trans (hj k hk).le
  have hlog : Tendsto (fun k => Real.log (shortcutStep^[k] n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hheight)
  apply tendsto_atTop.2
  intro u
  filter_upwards [tendsto_atTop.1 hlog (u + Real.log (n : ℝ) + C)] with k hk
  rw [log_shortcutIterate_eq_parityDrift_add_correction hn] at hk
  linarith [hC k]

/-- A cofinal bounded subsequence of the critical parity drift suffices for boundedness,
assuming the correction bound on unbounded orbits. -/
theorem noDivergentOrbit_of_cofinally_bounded_shortcutParityDrift
    (hcorrection : ∀ n, 0 < n → HasUnboundedOrbit n →
      ∃ C : ℝ, ∀ k, (∑ j ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[j] n)) ≤ C)
    (hdrift : ∀ n, 0 < n → HasUnboundedOrbit n →
      ∃ B : ℝ, ∀ K : ℕ, ∃ k ≥ K, shortcutParityDrift k n ≤ B) : NoDivergentOrbit := by
  intro n hn
  by_contra hnot
  have hdiv := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).mpr hnot
  obtain ⟨C, hC⟩ := hcorrection n hn hdiv
  obtain ⟨B, hB⟩ := hdrift n hn hdiv
  have hlarge := tendsto_atTop.1 (tendsto_shortcutParityDrift_of_unbounded hn hdiv hC) (B + 1)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hlarge
  obtain ⟨k, hk, hsmall⟩ := hB K
  linarith [hK k hk]

/-- The reciprocal mass of selected clock indices above a dyadic cutoff
is bounded by the corresponding geometric tail of the height counts. -/
theorem shortcutReciprocalSum_le_of_dyadicCounts_on {n : ℕ} (hn : 0 < n)
    {C q : ℝ} (hC : 0 ≤ C) (hq₀ : 0 ≤ q) (hq₂ : q < 2)
    {k a : ℕ} {J : Finset ℕ} (hJ : J ⊆ Finset.range k)
    (hcount : ∀ b : ℕ, (((Finset.range k).filter fun j => shortcutStep^[j] n < 2^(b + 1)).card : ℝ)
      ≤ C * q^b)
    (hlow : ∀ j ∈ J, 2^a ≤ shortcutStep^[j] n) :
    (∑ j ∈ J, 1 / (shortcutStep^[j] n : ℝ)) ≤
      C * (q / 2)^a / (1 - q / 2) := by
  let x := fun j : ℕ => shortcutStep^[j] n
  let bin := fun j : ℕ => (x j).log2 - a
  let bound := fun b : ℕ => (C * (q / 2)^a) * (q / 2)^b
  have hbound : Summable bound := (summable_geometric_of_lt_one (by positivity)
    (show q / 2 < 1 by linarith)).mul_left (C * (q / 2)^a)
  have hsum : (∑' b : ℕ, bound b) = C * (q / 2)^a / (1 - q / 2) := by
    dsimp only [bound]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity : 0 ≤ q / 2)
      (show q / 2 < 1 by linarith)]
    simp only [div_eq_mul_inv]
  rw [← hsum]
  let bins := J.image bin
  have hb j (hj : j ∈ J) : bin j ∈ bins := Finset.mem_image_of_mem bin hj
  rw [← Finset.sum_fiberwise_of_maps_to hb]
  refine (Finset.sum_le_sum (fun b _ => ?_)).trans (hbound.sum_le_tsum bins (fun _ _ => by
    dsimp [bound]
    positivity))
  let I := J.filter (fun j => bin j = b)
  have hlog (j : ℕ) (hj : j ∈ I) : (x j).log2 = a + b := by
    have hj' := (Finset.mem_filter.mp hj).1
    have hb' : (x j).log2 - a = b := (Finset.mem_filter.mp hj).2
    have ha := (Nat.le_log2 (shortcutIterate_pos hn j).ne').2 (hlow j hj')
    change a ≤ (x j).log2 at ha
    omega
  have hsubset : I ⊆ (Finset.range k).filter (fun j => x j < 2^(a + b + 1)) := by
    intro j hj
    apply Finset.mem_filter.mpr
    exact ⟨hJ (Finset.mem_filter.mp hj).1,
      (Nat.log2_lt (shortcutIterate_pos hn j).ne').1 (by rw [hlog j hj]; omega)⟩
  have hcard : (I.card : ℝ) ≤ C * q^(a + b) :=
    (show (I.card : ℝ) ≤ ((Finset.range k).filter (fun j => x j < 2^(a + b + 1))).card by
      exact_mod_cast Finset.card_le_card hsubset).trans (hcount (a + b))
  calc
    (∑ j ∈ I, 1 / (x j : ℝ)) ≤ ∑ _j ∈ I, 1 / (2 : ℝ)^(a + b) := by
      apply Finset.sum_le_sum
      intro j hj
      have hn' : 2^(a + b) ≤ x j :=
        (Nat.le_log2 (shortcutIterate_pos hn j).ne').1 (hlog j hj).ge
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hn')
    _ = (I.card : ℝ) * (1 / (2 : ℝ)^(a + b)) := by simp
    _ ≤ (C * q^(a + b)) * (1 / (2 : ℝ)^(a + b)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = bound b := by simp only [bound, div_pow]; ring

/-- The reciprocal mass in a prefix staying above the dyadic cutoff
is bounded by the corresponding geometric tail of the height counts. -/
theorem shortcutReciprocalSum_le_of_dyadicCounts {n : ℕ} (hn : 0 < n)
    {C q : ℝ} (hC : 0 ≤ C) (hq₀ : 0 ≤ q) (hq₂ : q < 2)
    {k a : ℕ}
    (hcount : ∀ b : ℕ, (((Finset.range k).filter fun j => shortcutStep^[j] n < 2^(b + 1)).card : ℝ)
      ≤ C * q^b)
    (hlow : ∀ j < k, 2^a ≤ shortcutStep^[j] n) :
    (∑ j ∈ Finset.range k, 1 / (shortcutStep^[j] n : ℝ)) ≤
      C * (q / 2)^a / (1 - q / 2) :=
  shortcutReciprocalSum_le_of_dyadicCounts_on hn hC hq₀ hq₂ (fun _ h => h) hcount
    (fun j hj => hlow j (Finset.mem_range.mp hj))

/-- A geometric bound on visits to dyadic height ranges makes reciprocals summable. -/
theorem summable_shortcutReciprocals_of_dyadicCounts {n : ℕ} (hn : 0 < n)
    {C q : ℝ} (hC : 0 ≤ C) (hq₀ : 0 ≤ q) (hq₂ : q < 2)
    (hcount : ∀ k b : ℕ, (((Finset.range k).filter fun j => shortcutStep^[j] n < 2^(b + 1)).card : ℝ)
      ≤ C * q^b) : Summable (fun j : ℕ => 1 / (shortcutStep^[j] n : ℝ)) := by
  apply summable_of_sum_range_le (c := C / (1 - q / 2)) (fun _ => by positivity)
  intro k
  simpa using shortcutReciprocalSum_le_of_dyadicCounts hn hC hq₀ hq₂ (a := 0) (hcount k)
    (fun j _ => by simpa using Nat.succ_le_of_lt (shortcutIterate_pos hn j))

/-- Reciprocal packing bounds the total log correction, independently of the parity statistics. -/
theorem shortcutCorrection_bounded_of_summable_reciprocals {n : ℕ} (hn : 0 < n)
    (hs : Summable (fun j : ℕ => 1 / (shortcutStep^[j] n : ℝ))) :
    ∃ C : ℝ, ∀ k, (∑ j ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[j] n)) ≤ C := by
  refine ⟨∑' j : ℕ, 1 / (shortcutStep^[j] n : ℝ), fun k => ?_⟩
  refine (Finset.sum_le_sum (fun j _ => (shortcutLogCorrection_le _).trans ?_)).trans
    (hs.sum_le_tsum (Finset.range k) (fun _ _ => by positivity))
  have hstate : (0 : ℝ) < shortcutStep^[j] n := by exact_mod_cast shortcutIterate_pos hn j
  apply div_le_div_of_nonneg_left zero_le_one hstate
  linarith

/-- A bounded critical parity ratio at arbitrarily late times suffices under reciprocal packing.
In terms of the odd count `A`, the ratio is `3^A / 2^k`. -/
theorem noDivergentOrbit_of_cofinally_bounded_shortcutSlopeRatio
    (hreciprocal : ∀ n, 0 < n → HasUnboundedOrbit n →
      Summable (fun j : ℕ => 1 / (shortcutStep^[j] n : ℝ)))
    (hratio : ∀ n, 0 < n → HasUnboundedOrbit n → ∃ B : ℝ, 0 < B ∧
      ∀ K : ℕ, ∃ k ≥ K, (shortcutSlope k n : ℝ) ≤ B * 2^k) : NoDivergentOrbit := by
  apply noDivergentOrbit_of_cofinally_bounded_shortcutParityDrift
  · exact fun n hn hdiv => shortcutCorrection_bounded_of_summable_reciprocals hn (hreciprocal n hn hdiv)
  · intro n hn hdiv
    obtain ⟨B, hB, hsmall⟩ := hratio n hn hdiv
    refine ⟨Real.log B, fun K => ?_⟩
    obtain ⟨k, hk, hle⟩ := hsmall K
    refine ⟨k, hk, ?_⟩
    have hSlope : (0 : ℝ) < shortcutSlope k n := by exact_mod_cast shortcutSlope_pos k n
    have hpow : (0 : ℝ) < 2^k := by positivity
    rw [shortcutParityDrift, ← Real.log_pow, ← Real.log_div hSlope.ne' hpow.ne']
    exact Real.log_le_log (div_pos hSlope hpow) ((div_le_iff₀ hpow).2 hle)

end CollatzConjecture
