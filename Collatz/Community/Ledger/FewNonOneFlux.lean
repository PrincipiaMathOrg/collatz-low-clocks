import Collatz.Community.Ledger.ShallowHistoryFlux

/-!
# All-source flux for arbitrary-depth histories with growingly few non-one gaps

Let T=(8/5)^(M+1). For every finite set of distinct ORIGINAL-source/target
pairs, certified by actual canonical first-hit odd words with at most M
non-one gaps, target at least R>=1 and arbitrary initial dyadic lifts,
the inverse-three-halves source mass is at most
  1024 T (R+1)^(-1/(4T)).
Depth, gap magnitudes, source sizes and target upper heights are unrestricted.
No escape, outside analytic, height, count or multiplicity input is assumed.

Actual unit-run divisibility and shifted growth give a sourcewise height
and depth budget; the complete physical fibre sum and p-series tail are
then derived. For every fixed 0<eps<1, a common cutoff works for all pair
families and all budgets T<=log(R+1)^(1-eps). The mass tends to zero along
ALL natural cutoffs, also with arbitrary coefficients in [0,1].

Actual first-hit words of every depth and nonempty support above every
threshold are checked, including every initial dyadic lift. The helpers
and complete flux consumer form ONE task. This is not a proof of the
full R2 joint-mask bound, deep signed flux condition, or Collatz.
-/

namespace CollatzConjecture.FewNonOneBase

/-- The count of genuine non-one odd division exponents. -/
def nonOnes (w : List ℕ) : ℕ := w.countP (fun a => a != 1)

noncomputable def beta : ℝ := 8 / 5

noncomputable def binaryHeight (n : ℕ) : ℝ := Real.log ((n : ℝ) + 1) / Real.log 2

noncomputable def complexity (M : ℕ) : ℝ := beta ^ (M + 1)

end CollatzConjecture.FewNonOneBase

namespace CollatzConjecture.FewNonOneRuns

open FewNonOneBase

theorem binaryHeight_nonneg (n : ℕ) : 0 ≤ binaryHeight n := by
  unfold binaryHeight
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := by
    apply Real.log_nonneg
    have hn : (0 : ℝ) ≤ n := by positivity
    linarith
  exact div_nonneg hlog
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

theorem one_le_height {n : ℕ} (hn : 1 ≤ n) : 1 ≤ binaryHeight n := by
  unfold binaryHeight
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  simp only [one_mul]
  apply Real.log_le_log (by norm_num : (0 : ℝ) < 2)
  exact_mod_cast (show 2 ≤ n + 1 by omega)

theorem binaryHeight_mono {n m : ℕ} (h : n ≤ m) : binaryHeight n ≤ binaryHeight m := by
  unfold binaryHeight
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  apply Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) + 1)
  exact_mod_cast Nat.add_le_add_right h 1

/-- The exact shifted endpoint identity of an actual all-one block. -/
theorem ones_identity {j U v : ℕ} (hw : AffineWord (List.replicate j 1) U v) :
    2 ^ j * (v + 1) = 3 ^ j * (U + 1) := by
  induction j generalizing U with
  | zero =>
    simp only [List.replicate_zero] at hw
    cases hw
    simp
  | succ j ih =>
    rw [List.replicate_succ] at hw
    cases hw with
    | @cons _ _ _ mid _ hstep htail =>
      have ht := ih htail
      have hshift : 2 * (mid + 1) = 3 * (U + 1) := by
        norm_num only [pow_one] at hstep
        omega
      have hm := congrArg (fun t : ℕ => 3 ^ j * t) hshift
      rw [pow_succ, pow_succ]
      nlinarith

theorem ones_divides {j U v : ℕ} (hw : AffineWord (List.replicate j 1) U v) :
    2 ^ j ∣ U + 1 := by
  have hcop : Nat.Coprime ((2 : ℕ) ^ j) ((3 : ℕ) ^ j) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  apply hcop.dvd_of_dvd_mul_left
  exact ⟨v + 1, (ones_identity hw).symm⟩

theorem ones_numerator_identity (j : ℕ) :
    wordNumerator (List.replicate j 1) + 2 ^ j = 3 ^ j := by
  induction j with
  | zero => simp [wordNumerator]
  | succ j ih =>
    simp only [List.replicate_succ, wordNumerator, List.length_replicate, pow_one]
    rw [pow_succ, pow_succ]
    nlinarith

theorem ones_affineWord_iff {j U v : ℕ} :
    AffineWord (List.replicate j 1) U v ↔ 2 ^ j * (v + 1) = 3 ^ j * (U + 1) := by
  refine ⟨ones_identity, ?_⟩
  intro h
  apply affineWord_of_formula
  have hs : (List.replicate j (1 : ℕ)).sum = j := by simp
  rw [hs, List.length_replicate]
  nlinarith [ones_numerator_identity j]

theorem ones_target_ge_source {j U v : ℕ} (hw : AffineWord (List.replicate j 1) U v) :
    U ≤ v := by
  have hmul : 2 ^ j * (U + 1) ≤ 2 ^ j * (v + 1) := by
    calc
      _ ≤ 3 ^ j * (U + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) j)
      _ = _ := (ones_identity hw).symm
  have hh : U + 1 ≤ v + 1 := Nat.le_of_mul_le_mul_left hmul (by positivity)
  omega

/-- Dyadic divisibility bounds an entire one-block by its actual source height. -/
theorem ones_length_le_height {j U v : ℕ} (hw : AffineWord (List.replicate j 1) U v) :
    (j : ℝ) ≤ binaryHeight U := by
  have hnat : (2 : ℕ) ^ j ≤ U + 1 := Nat.le_of_dvd (by omega) (ones_divides hw)
  have hreal : (2 : ℝ) ^ j ≤ (U : ℝ) + 1 := by exact_mod_cast hnat
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ j) hreal
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog

/-- The numerical exponent `8/5` is justified by `3^5 < 2^8`. -/
theorem ones_height_le {j U v : ℕ} (hw : AffineWord (List.replicate j 1) U v) :
    binaryHeight v ≤ beta * binaryHeight U := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hidentity : (2 : ℝ) ^ j * ((v : ℝ) + 1) =
      3 ^ j * ((U : ℝ) + 1) := by exact_mod_cast ones_identity hw
  have hlogs := congrArg Real.log hidentity
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlogs
  have hratio := Real.log_lt_log (by norm_num : (0 : ℝ) < 3 ^ 5)
    (by norm_num : (3 : ℝ) ^ 5 < 2 ^ 8)
  rw [Real.log_pow, Real.log_pow] at hratio
  norm_num only [Nat.cast_ofNat] at hratio
  have hratioj := mul_le_mul_of_nonneg_right hratio.le (Nat.cast_nonneg j)
  have hj : (j : ℝ) * Real.log 2 ≤ Real.log ((U : ℝ) + 1) :=
    (le_div_iff₀ hlog2).mp (ones_length_le_height hw)
  have hlogv : Real.log ((v : ℝ) + 1) ≤ (8 / 5 : ℝ) * Real.log ((U : ℝ) + 1) := by
    nlinarith
  calc
    _ ≤ ((8 / 5 : ℝ) * Real.log ((U : ℝ) + 1)) / Real.log 2 :=
      div_le_div_of_nonneg_right hlogv hlog2.le
    _ = _ := by unfold beta binaryHeight; ring

/-- Every gap of at least two weakly decreases the actual integer state. -/
theorem non_one_step_le {a U v : ℕ} (ha : 2 ≤ a)
    (hs : 2 ^ a * v = 3 * U + 1) : v ≤ U := by
  have hp : 4 ≤ (2 : ℕ) ^ a := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hm : 4 * v ≤ 3 * U + 1 := by
    simpa only [hs] using Nat.mul_le_mul_right v hp
  omega

theorem non_one_step_height {a U v : ℕ} (ha : 2 ≤ a)
    (hs : 2 ^ a * v = 3 * U + 1) : binaryHeight v ≤ binaryHeight U :=
  binaryHeight_mono (non_one_step_le ha hs)

theorem affineWord_target_pos {w : List ℕ} {U y : ℕ} (hw : AffineWord w U y)
    (hU : 1 ≤ U) : 1 ≤ y := by
  induction hw with
  | nil => exact hU
  | @cons a w U mid y hs _ ih =>
    have hmid : 1 ≤ mid := by
      by_contra! h
      have hz : mid = 0 := by omega
      simp [hz] at hs
    exact ih hmid

/-- Splitting the actual word produces an actual intermediate integer state. -/
theorem affineWord_append_split {p q : List ℕ} {U y : ℕ}
    (hw : AffineWord (p ++ q) U y) :
    ∃ v, AffineWord p U v ∧ AffineWord q v y := by
  refine ⟨ForwardWordPhases.phase (p ++ q) U p.length, ?_, ?_⟩
  · simpa only [List.take_append_length] using ForwardWordPhases.prefix_affineWord hw p.length
  · simpa only [List.drop_append_length] using ForwardWordPhases.suffix_affineWord hw p.length

theorem word_first_non_one (w : List ℕ) :
    (∃ j, w = List.replicate j 1) ∨
      ∃ j a v, w = List.replicate j 1 ++ a :: v ∧ a ≠ 1 := by
  induction w with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons a w ih =>
    by_cases ha : a = 1
    · subst a
      rcases ih with ⟨j, hj⟩ | ⟨j, a, v, hj, ha⟩
      · exact Or.inl ⟨j + 1, by simpa only [List.replicate_succ] using congrArg (List.cons 1) hj⟩
      · exact Or.inr ⟨j + 1, a, v, by
          simpa only [List.replicate_succ, List.cons_append] using congrArg (List.cons 1) hj, ha⟩
    · exact Or.inr ⟨0, a, w, rfl, ha⟩

#print axioms ones_identity
#print axioms ones_length_le_height
#print axioms ones_height_le
#print axioms non_one_step_height

end CollatzConjecture.FewNonOneRuns

namespace CollatzConjecture.FewNonOneWordBudget

open FewNonOneBase FewNonOneRuns FirstHitOddWords

@[simp] theorem nonOnes_ones (j : ℕ) : nonOnes (List.replicate j 1) = 0 := by
  simp [nonOnes]

theorem nonOnes_prefix_non_one (j a : ℕ) (v : List ℕ) (ha : a ≠ 1) :
    nonOnes (List.replicate j 1 ++ a :: v) = nonOnes v + 1 := by
  simp [nonOnes, ha, Nat.add_comm]

theorem one_le_complexity (m : ℕ) : 1 ≤ complexity m := by
  exact one_le_pow₀ (by norm_num [beta])

theorem complexity_succ (m : ℕ) : complexity (m + 1) = beta * complexity m := by
  simp only [complexity, pow_succ]
  ring

theorem complexity_mono {m M : ℕ} (hm : m ≤ M) : complexity m ≤ complexity M :=
  pow_le_pow_right₀ (by norm_num [beta]) (Nat.add_le_add_right hm 1)

/-- The coefficient solving the exact block-length recurrence. -/
theorem length_coefficient_succ (m : ℕ) :
    (5 / 3 : ℝ) * (complexity (m + 1) - 1) =
      1 + beta * ((5 / 3 : ℝ) * (complexity m - 1)) := by
  rw [complexity_succ]
  unfold beta
  ring

private theorem all_ones_budgets {j U y : ℕ}
    (hw : AffineWord (List.replicate j 1) U y) :
    binaryHeight y ≤ complexity (nonOnes (List.replicate j 1)) * binaryHeight U ∧
      ((List.replicate j 1).length : ℝ) ≤
        (5 / 3 : ℝ) * (complexity (nonOnes (List.replicate j 1)) - 1) *
          binaryHeight U + (nonOnes (List.replicate j 1) : ℝ) := by
  constructor
  · simpa only [nonOnes_ones, complexity, zero_add, pow_one] using ones_height_le hw
  · have hh := ones_length_le_height hw
    norm_num only [nonOnes_ones, complexity, beta, zero_add, pow_one,
      List.length_replicate, Nat.cast_zero, add_zero] at ⊢
    simpa only [one_mul] using hh

/-- Every actual positive-gap word has a simultaneous height and exact length
budget depending only on its number of non-one gaps. Depth and all gap sizes
are unbounded. -/
theorem affineWord_budgets {w : List ℕ} {U y : ℕ}
    (hw : AffineWord w U y) (hwp : ∀ a ∈ w, 0 < a) (hU : 1 ≤ U) :
    binaryHeight y ≤ complexity (nonOnes w) * binaryHeight U ∧
      (w.length : ℝ) ≤
        (5 / 3 : ℝ) * (complexity (nonOnes w) - 1) * binaryHeight U +
          (nonOnes w : ℝ) := by
  have main : ∀ M : ℕ, ∀ (w : List ℕ) (U y : ℕ), nonOnes w ≤ M →
      AffineWord w U y → (∀ a ∈ w, 0 < a) → 1 ≤ U →
      binaryHeight y ≤ complexity (nonOnes w) * binaryHeight U ∧
      (w.length : ℝ) ≤
        (5 / 3 : ℝ) * (complexity (nonOnes w) - 1) * binaryHeight U +
          (nonOnes w : ℝ) := by
    intro M
    induction M with
    | zero =>
      intro w U y hm hw hwp hU
      rcases word_first_non_one w with ⟨j, rfl⟩ | ⟨j, a, v, he, ha⟩
      · exact all_ones_budgets hw
      · have hc : nonOnes w = nonOnes v + 1 := by
          rw [he]
          exact nonOnes_prefix_non_one j a v ha
        omega
    | succ M ih =>
      intro w U y hm hw hwp hU
      rcases word_first_non_one w with ⟨j, rfl⟩ | ⟨j, a, v, he, ha⟩
      · exact all_ones_budgets hw
      · have hc : nonOnes w = nonOnes v + 1 := by
          rw [he]
          exact nonOnes_prefix_non_one j a v ha
        have hvM : nonOnes v ≤ M := by omega
        have hword : AffineWord (List.replicate j 1 ++ a :: v) U y := by
          simpa only [← he] using hw
        obtain ⟨mid, hones, hrest⟩ := affineWord_append_split hword
        cases hrest with
        | @cons _ _ _ next _ hstep htail =>
          have haPos : 0 < a := hwp a (by rw [he]; simp)
          have haTwo : 2 ≤ a := by omega
          have hvpos : ∀ c ∈ v, 0 < c := by
            intro c hcv
            apply hwp c
            rw [he]
            simp [hcv]
          have hmid : 1 ≤ mid := affineWord_target_pos hones hU
          have hnext : 1 ≤ next :=
            affineWord_target_pos (AffineWord.cons hstep (AffineWord.nil next)) hmid
          have ht := ih v next y hvM htail hvpos hnext
          have hnextHeight : binaryHeight next ≤ beta * binaryHeight U :=
            (non_one_step_height haTwo hstep).trans (ones_height_le hones)
          have hprefix := ones_length_le_height hones
          have hT : 0 ≤ complexity (nonOnes v) := le_trans zero_le_one (one_le_complexity _)
          have hC : 0 ≤ (5 / 3 : ℝ) * (complexity (nonOnes v) - 1) :=
            mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_complexity _))
          have htailLen : (v.length : ℝ) ≤
              (5 / 3 : ℝ) * (complexity (nonOnes v) - 1) *
                (beta * binaryHeight U) + (nonOnes v : ℝ) :=
            ht.2.trans (add_le_add
              (mul_le_mul_of_nonneg_left hnextHeight hC) le_rfl)
          rw [hc]
          constructor
          · calc
              binaryHeight y ≤ complexity (nonOnes v) * binaryHeight next := ht.1
              _ ≤ complexity (nonOnes v) * (beta * binaryHeight U) :=
                mul_le_mul_of_nonneg_left hnextHeight hT
              _ = complexity (nonOnes v + 1) * binaryHeight U := by
                rw [complexity_succ]
                ring
          · have hlen : w.length = j + 1 + v.length := by
              rw [he, List.length_append, List.length_replicate, List.length_cons]
              omega
            calc
              (w.length : ℝ) = (j : ℝ) + 1 + (v.length : ℝ) := by exact_mod_cast hlen
              _ ≤ binaryHeight U + 1 +
                  ((5 / 3 : ℝ) * (complexity (nonOnes v) - 1) *
                    (beta * binaryHeight U) + (nonOnes v : ℝ)) := by
                linarith only [hprefix, htailLen]
              _ = (5 / 3 : ℝ) * (complexity (nonOnes v + 1) - 1) *
                    binaryHeight U + ((nonOnes v + 1 : ℕ) : ℝ) := by
                rw [length_coefficient_succ]
                push_cast
                ring
  exact main (nonOnes w) w U y le_rfl hw hwp hU

/-- A linear count is dominated by the same exponential complexity scale. -/
theorem count_le_complexity (m : ℕ) : (m : ℝ) ≤ (5 / 3 : ℝ) * complexity m := by
  induction m with
  | zero =>
    have h := one_le_complexity 0
    norm_num only [Nat.cast_zero]
    positivity
  | succ m ih =>
    have ht := one_le_complexity m
    rw [complexity_succ]
    push_cast
    norm_num only [beta]
    nlinarith only [ih, ht]

/-- A convenient uniform order bound obtained from the exact budget. -/
theorem affineWord_length_le {w : List ℕ} {U y M : ℕ}
    (hw : AffineWord w U y) (hwp : ∀ a ∈ w, 0 < a) (hU : 1 ≤ U)
    (hm : nonOnes w ≤ M) :
    (w.length : ℝ) ≤ 4 * complexity M * (binaryHeight U + 1) := by
  have hh := (affineWord_budgets hw hwp hU).2
  have hc := count_le_complexity (nonOnes w)
  have hH := binaryHeight_nonneg U
  have hT : 0 ≤ complexity (nonOnes w) := le_trans zero_le_one (one_le_complexity _)
  have hp : 0 ≤ complexity (nonOnes w) * (binaryHeight U + 1) := by positivity
  have hsmall : (w.length : ℝ) ≤
      4 * complexity (nonOnes w) * (binaryHeight U + 1) := by
    nlinarith only [hh, hc, hH, hp]
  exact hsmall.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (complexity_mono hm) (by norm_num))
    (by linarith : 0 ≤ binaryHeight U + 1))

/-- The height bound before initial dyadic lifts are restored. -/
theorem affineWord_height_le {w : List ℕ} {U y M : ℕ}
    (hw : AffineWord w U y) (hwp : ∀ a ∈ w, 0 < a) (hU : 1 ≤ U)
    (hm : nonOnes w ≤ M) :
    binaryHeight y ≤ complexity M * binaryHeight U :=
  (affineWord_budgets hw hwp hU).1.trans
    (mul_le_mul_of_nonneg_right (complexity_mono hm) (binaryHeight_nonneg U))

/-- A logarithmic height inequality is the corresponding endpoint power bound. -/
theorem endpoint_power_of_height {n y : ℕ} {T : ℝ}
    (hh : binaryHeight y ≤ T * binaryHeight n) :
    (y : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  apply (Real.log_le_log_iff (by positivity : (0 : ℝ) < (y : ℝ) + 1)
    (Real.rpow_pos_of_pos hnpos T)).mp
  rw [Real.log_rpow hnpos]
  change Real.log ((y : ℝ) + 1) / Real.log 2 ≤
    T * (Real.log ((n : ℝ) + 1) / Real.log 2) at hh
  have he : T * (Real.log ((n : ℝ) + 1) / Real.log 2) =
      (T * Real.log ((n : ℝ) + 1)) / Real.log 2 := by ring
  rw [he] at hh
  exact (div_le_div_iff_of_pos_right hlog2).mp hh

/-- Actual first-hit words retain both budgets after all initial halvings.
No assumption is imposed on the number of odd steps or the gap magnitudes. -/
theorem firstHit_lift_budgets {M n y d U : ℕ} {w : List ℕ}
    (hw : FirstHitWord y U w) (hn : n = 2 ^ d * U) (hm : nonOnes w ≤ M) :
    (y : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ complexity M ∧
      (w.length : ℝ) ≤ 4 * complexity M * (binaryHeight n + 1) := by
  have hU : 1 ≤ U := hw.1.pos
  have hUn : U ≤ n := by
    rw [hn]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hH : binaryHeight U ≤ binaryHeight n := binaryHeight_mono hUn
  have hT : 0 ≤ complexity M := le_trans zero_le_one (one_le_complexity M)
  constructor
  · apply endpoint_power_of_height
    exact (affineWord_height_le hw.2.2.2.1 hw.2.2.1 hU hm).trans
      (mul_le_mul_of_nonneg_left hH hT)
  · exact (affineWord_length_le hw.2.2.2.1 hw.2.2.1 hU hm).trans
      (mul_le_mul_of_nonneg_left (add_le_add hH le_rfl) (by positivity))

theorem firstHit_lift_endpoint_power {M n y d U : ℕ} {w : List ℕ}
    (hw : FirstHitWord y U w) (hn : n = 2 ^ d * U) (hm : nonOnes w ≤ M) :
    (y : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ complexity M :=
  (firstHit_lift_budgets hw hn hm).1

theorem firstHit_lift_length_le {M n y d U : ℕ} {w : List ℕ}
    (hw : FirstHitWord y U w) (hn : n = 2 ^ d * U) (hm : nonOnes w ≤ M) :
    (w.length : ℝ) ≤ 4 * complexity M * (binaryHeight n + 1) :=
  (firstHit_lift_budgets hw hn hm).2

#print axioms affineWord_budgets
#print axioms count_le_complexity
#print axioms affineWord_length_le
#print axioms affineWord_height_le
#print axioms endpoint_power_of_height
#print axioms firstHit_lift_budgets
#print axioms firstHit_lift_endpoint_power
#print axioms firstHit_lift_length_le

end CollatzConjecture.FewNonOneWordBudget

namespace CollatzConjecture.FewNonOneAnalysis

open scoped BigOperators
open Filter FewNonOneBase

theorem two_quarter_le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 5 / 4 := by
  rw [one_div]
  apply (Real.rpow_inv_le_iff_of_pos (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 5 / 4) (by norm_num : (0 : ℝ) < 4)).mpr
  norm_num

/-- A deliberately generous uniform polynomial bound for the binary height. -/
theorem binaryHeight_add_one_le {n : ℕ} (hn : 1 ≤ n) :
    binaryHeight n + 1 ≤ 12 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hnreal
  have hrootone : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hnreal (by norm_num)
  have hplus : ((n : ℝ) + 1) ^ (1 / 4 : ℝ) ≤
      (5 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ (2 * (n : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by norm_num) hnpos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right two_quarter_le (by positivity)
  have hlog := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hlogupper : Real.log ((n : ℝ) + 1) ≤ 5 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    nlinarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hheight : binaryHeight n ≤ 10 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    unfold binaryHeight
    apply (div_le_iff₀ hlog2pos).mpr
    have hh := mul_le_mul_of_nonneg_left hlog2
      (by positivity : (0 : ℝ) ≤ 10 * (n : ℝ) ^ (1 / 4 : ℝ))
    nlinarith
  nlinarith

theorem interval_tail_le {A M : ℕ} (hA : 1 ≤ A) (hAM : A ≤ M) :
    (∑ n ∈ Finset.Icc A M, (n : ℝ) ^ (-5 / 4 : ℝ)) ≤
      5 * (A : ℝ) ^ (-1 / 4 : ℝ) := by
  have hApos : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hAone : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hAMreal : (A : ℝ) ≤ M := by exact_mod_cast hAM
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-5 / 4 : ℝ)) (Set.Icc (A : ℝ) M) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hApos.trans_le hx.1) hxy (by norm_num)
  have hsum := hanti.sum_le_integral_Ico hAM
  have hzero : (0 : ℝ) ∉ Set.uIcc (A : ℝ) M := by
    rw [Set.uIcc_of_le hAMreal]
    simp only [Set.mem_Icc, not_and]
    intro hh
    linarith
  have heval : (∫ x in (A : ℝ)..(M : ℝ), x ^ (-5 / 4 : ℝ)) =
      4 * ((A : ℝ) ^ (-1 / 4 : ℝ) - (M : ℝ) ^ (-1 / 4 : ℝ)) := by
    rw [integral_rpow (Or.inr ⟨by norm_num, hzero⟩)]
    norm_num
    ring
  have hset : Finset.Icc A M = insert A (Finset.Icc (A + 1) M) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hsplit : (∑ n ∈ Finset.Icc A M, (n : ℝ) ^ (-5 / 4 : ℝ)) =
      (A : ℝ) ^ (-5 / 4 : ℝ) +
        ∑ n ∈ Finset.Ico A M, ((n + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
    rw [hset, Finset.sum_insert (by simp)]
    congr 1
    symm
    simpa only [Finset.Ico_add_one_right_eq_Icc] using
      (Finset.sum_Ico_add' (fun k : ℕ => (k : ℝ) ^ (-5 / 4 : ℝ)) A M 1)
  have hfirst : (A : ℝ) ^ (-5 / 4 : ℝ) ≤ (A : ℝ) ^ (-1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hAone (by norm_num)
  have hlast : 0 ≤ (M : ℝ) ^ (-1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  rw [hsplit]
  rw [heval] at hsum
  nlinarith

theorem finite_tail_nat_le (S : Finset ℕ) {A : ℕ} (hA : 1 ≤ A)
    (hS : ∀ n ∈ S, A ≤ n) :
    (∑ n ∈ S, (n : ℝ) ^ (-5 / 4 : ℝ)) ≤
      5 * (A : ℝ) ^ (-1 / 4 : ℝ) := by
  let M := max A (S.sup id)
  have hsub : S ⊆ Finset.Icc A M := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨hS n hn,
      (Finset.le_sup (f := id) hn).trans (le_max_right A (S.sup id))⟩
  calc
    _ ≤ ∑ n ∈ Finset.Icc A M, (n : ℝ) ^ (-5 / 4 : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n _ _
      exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    _ ≤ _ := interval_tail_le hA (le_max_left A (S.sup id))

/-- The p-series tail is uniform for every positive real lower cutoff. -/
theorem finite_tail_le (S : Finset ℕ) {A : ℝ} (hA : 0 < A)
    (hS : ∀ n ∈ S, A ≤ n) :
    (∑ n ∈ S, (n : ℝ) ^ (-5 / 4 : ℝ)) ≤ 5 * A ^ (-1 / 4 : ℝ) := by
  have hceil : 1 ≤ ⌈A⌉₊ := by have := Nat.ceil_pos.mpr hA; omega
  have hSc : ∀ n ∈ S, ⌈A⌉₊ ≤ n := by
    intro n hn
    exact Nat.ceil_le.mpr (hS n hn)
  have hp := Real.rpow_le_rpow_of_nonpos hA (Nat.le_ceil A)
    (by norm_num : (-1 / 4 : ℝ) ≤ 0)
  exact (finite_tail_nat_le S hceil hSc).trans (mul_le_mul_of_nonneg_left hp (by norm_num))

/-- The finite flux budget is bounded by a stretched-exponential logarithmic
envelope uniformly over every permitted complexity parameter. -/
theorem budget_envelope_le {R : ℕ} {T eps : ℝ}
    (hR : 8 ≤ R) (hT : 1 ≤ T) (heps : 0 ≤ eps)
    (hbudget : T ≤ (Real.log ((R : ℝ) + 1)) ^ (1 - eps)) :
    1024 * T * ((R : ℝ) + 1) ^ (-1 / (4 * T)) ≤
      1024 * (1 + Real.log ((R : ℝ) + 1)) *
        Real.exp (-(Real.log ((R : ℝ) + 1) ^ eps) / 4) := by
  let L : ℝ := Real.log ((R : ℝ) + 1)
  have hbase : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  have hL : 1 ≤ L := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2)
      (by exact_mod_cast (show 4 ≤ R + 1 by omega) : (2 : ℝ) ^ 2 ≤ (R : ℝ) + 1)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    dsimp only [L]
    linarith [Real.log_two_gt_d9]
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hbudget' : T ≤ L ^ (1 - eps) := hbudget
  have hTone : T ≤ L := by
    have hh := Real.rpow_le_rpow_of_exponent_le hL
      (show 1 - eps ≤ (1 : ℝ) by linarith)
    exact hbudget'.trans (by simpa only [Real.rpow_one] using hh)
  have hid : L ^ eps * L ^ (1 - eps) = L := by
    rw [← Real.rpow_add hLpos, show eps + (1 - eps) = 1 by ring, Real.rpow_one]
  have hproduct : L ^ eps * T ≤ L := by
    have hh := mul_le_mul_of_nonneg_left hbudget' (Real.rpow_nonneg hLpos.le eps)
    rwa [hid] at hh
  have hfrac : L ^ eps / 4 ≤ L / (4 * T) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * T)).mpr
    nlinarith
  have hE : Real.exp (-L / (4 * T)) ≤ Real.exp (-(L ^ eps) / 4) :=
    Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg hfrac)
  have hrpow : ((R : ℝ) + 1) ^ (-1 / (4 * T)) = Real.exp (-L / (4 * T)) := by
    rw [Real.rpow_def_of_pos hbase]
    dsimp only [L]
    congr 1
    ring
  change 1024 * T * ((R : ℝ) + 1) ^ (-1 / (4 * T)) ≤
    1024 * (1 + L) * Real.exp (-(L ^ eps) / 4)
  rw [hrpow]
  have hm := mul_le_mul (show T ≤ 1 + L by linarith) hE
    (Real.exp_pos _).le (show (0 : ℝ) ≤ 1 + L by linarith)
  have hh := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 1024)
  convert hh using 1 <;> ring

/-- The uniform envelope vanishes for every positive epsilon along all
natural cutoffs. No bound on a chosen subsequence is substituted. -/
theorem few_nonone_envelope_tendsto {eps : ℝ} (heps : 0 < eps) :
    Tendsto (fun R : ℕ =>
      1024 * (1 + Real.log ((R : ℝ) + 1)) *
        Real.exp (-(Real.log ((R : ℝ) + 1) ^ eps) / 4)) atTop (nhds 0) := by
  have hcast : Tendsto (fun R : ℕ => ((R + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlog : Tendsto (fun R : ℕ => Real.log ((R : ℝ) + 1)) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      Real.tendsto_log_atTop.comp hcast
  have hpow : Tendsto (fun R : ℕ => (Real.log ((R : ℝ) + 1)) ^ eps) atTop atTop :=
    (tendsto_rpow_atTop heps).comp hlog
  have hzero := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0 : ℝ) (1 / 4)
    (by norm_num)).comp hpow
  have hone := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (eps⁻¹ : ℝ) (1 / 4)
    (by norm_num)).comp hpow
  have hfull : Tendsto (fun R : ℕ =>
      1024 * (((Real.log ((R : ℝ) + 1) ^ eps) ^ (0 : ℝ)) *
          Real.exp (-(1 / 4 : ℝ) * (Real.log ((R : ℝ) + 1) ^ eps)) +
        ((Real.log ((R : ℝ) + 1) ^ eps) ^ (eps⁻¹ : ℝ)) *
          Real.exp (-(1 / 4 : ℝ) * (Real.log ((R : ℝ) + 1) ^ eps)))) atTop (nhds 0) := by
    simpa only [Function.comp_apply, zero_add, mul_zero] using
      tendsto_const_nhds.mul (hzero.add hone)
  convert hfull using 1
  ext R
  let L : ℝ := Real.log ((R : ℝ) + 1)
  have hLn : 0 ≤ L := by
    apply Real.log_nonneg
    have hh : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    linarith
  change 1024 * (1 + L) * Real.exp (-(L ^ eps) / 4) =
    1024 * ((L ^ eps) ^ (0 : ℝ) * Real.exp (-(1 / 4 : ℝ) * (L ^ eps)) +
      (L ^ eps) ^ eps⁻¹ * Real.exp (-(1 / 4 : ℝ) * (L ^ eps)))
  rw [Real.rpow_zero, one_mul, Real.rpow_rpow_inv hLn heps.ne']
  rw [show -(1 / 4 : ℝ) * (L ^ eps) = -(L ^ eps) / 4 by ring]
  ring

#print axioms binaryHeight_add_one_le
#print axioms finite_tail_le
#print axioms budget_envelope_le
#print axioms few_nonone_envelope_tendsto

end CollatzConjecture.FewNonOneAnalysis

namespace CollatzConjecture.FewNonOnePhysical

open Finset FewNonOneBase
open scoped BigOperators

/-- An actual first-hit word from the odd core of the original source,
with only the number of non-one exponents restricted. -/
def FewPair (M n y : ℕ) : Prop :=
  ∃ d U w, n = 2 ^ d * U ∧ FirstHitOddWords.FirstHitWord y U w ∧ nonOnes w ≤ M

/-- Finite sets of actual original-source/high-target pairs.  There is no
bound on odd depth, positive gap sizes, or initial dyadic lifts. -/
def Supported (R M : ℕ) (F : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ F, FewPair M p.1 p.2 ∧ R ≤ p.2

theorem source_pos {M n y : ℕ} (h : FewPair M n y) : 0 < n := by
  obtain ⟨d, U, w, hn, hw, _⟩ := h
  rw [hn]
  exact Nat.mul_pos (by positivity) hw.1.pos

theorem target_pos {M n y : ℕ} (h : FewPair M n y) : 0 < y := by
  obtain ⟨_, _, _, _, hw, _⟩ := h
  exact hw.2.1.pos

theorem complexity_one_le (M : ℕ) : 1 ≤ complexity M := by
  exact one_le_pow₀ (by norm_num [beta] : (1 : ℝ) ≤ beta)

theorem complexity_pos (M : ℕ) : 0 < complexity M :=
  lt_of_lt_of_le zero_lt_one (complexity_one_le M)

theorem binaryHeight_nonneg (n : ℕ) : 0 ≤ binaryHeight n := by
  apply div_nonneg
  · exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- The actual word law forces a lower cutoff on the original source. -/
theorem source_lower_bound {R M n y : ℕ} (h : FewPair M n y) (hRy : R ≤ y) :
    ((R : ℝ) + 1) ^ (1 / complexity M) / 2 ≤ (n : ℝ) := by
  obtain ⟨d, U, w, hn, hw, hm⟩ := h
  have hp := FewNonOneWordBudget.firstHit_lift_endpoint_power hw hn hm
  have hT := complexity_pos M
  have hR : (R : ℝ) + 1 ≤ (y : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hRy 1
  have hpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (R : ℝ) + 1)
    (hR.trans hp) (one_div_nonneg.mpr hT.le)
  rw [one_div, Real.rpow_rpow_inv (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) hT.ne'] at hpow
  have hnpos : (1 : ℝ) ≤ n := by exact_mod_cast source_pos ⟨d, U, w, hn, hw, hm⟩
  simp only [one_div]
  linarith only [hpow, hnpos]

/-- The actual word-depth law and equal-depth endpoint uniqueness bound the
number of targets from one original source. -/
theorem targets_card_le (Y : Finset ℕ) (n M : ℕ)
    (hY : ∀ y ∈ Y, FewPair M n y) :
    (Y.card : ℝ) ≤ 5 * complexity M * (binaryHeight n + 1) := by
  let B : ℝ := 4 * complexity M * (binaryHeight n + 1)
  let K : ℕ := ⌊B⌋₊
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (mul_nonneg (by norm_num) (complexity_pos M).le)
      (by linarith [binaryHeight_nonneg n])
  have hY' : ∀ y ∈ Y, ShallowEndpointMultiplicity.ShallowPair K n y := by
    intro y hy
    obtain ⟨d, U, w, hn, hw, hm⟩ := hY y hy
    refine ⟨d, U, w, hn, hw, Nat.le_floor ?_⟩
    exact FewNonOneWordBudget.firstHit_lift_length_le hw hn hm
  have hc : (Y.card : ℝ) ≤ (K : ℝ) + 1 := by
    exact_mod_cast ShallowEndpointMultiplicity.targets_card_le Y n K hY'
  have hf : (K : ℝ) ≤ B := Nat.floor_le hB
  have hprod : 1 ≤ complexity M * (binaryHeight n + 1) := by
    have hp := mul_nonneg (complexity_pos M).le (binaryHeight_nonneg n)
    nlinarith only [hp, complexity_one_le M]
  dsimp [B] at hf
  nlinarith only [hc, hf, hprod]

/-- The physical sum uses the proved endpoint multiplicity at each original
source.  Its remaining weight is a summable source tail. -/
theorem flux_le_source_tail {R M : ℕ} {F : Finset (ℕ × ℕ)}
    (hF : Supported R M F) :
    ShallowPhysicalFlux.flux F ≤
      60 * complexity M * ∑ n ∈ F.image Prod.fst, (n : ℝ) ^ (-5 / 4 : ℝ) := by
  classical
  have hT := complexity_pos M
  let S := F.image Prod.fst
  have hmap : ∀ p ∈ F, p.1 ∈ S := fun p hp => mem_image_of_mem Prod.fst hp
  have hnpos : ∀ n ∈ S, 0 < n := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
    exact source_pos (hF p hp).1
  have hfibre (n : ℕ) : ((F.filter (fun p => p.1 = n)).card : ℝ) ≤
      5 * complexity M * (binaryHeight n + 1) := by
    let Q := F.filter (fun p => p.1 = n)
    let Y := Q.image Prod.snd
    have hY : ∀ y ∈ Y, FewPair M n y := by
      intro y hy
      obtain ⟨p, hp, hpy⟩ := mem_image.mp hy
      obtain ⟨hpF, hpn⟩ := mem_filter.mp hp
      simpa only [hpn, hpy] using (hF p hpF).1
    have hinj : Set.InjOn Prod.snd (Q : Set (ℕ × ℕ)) := by
      intro p hp q hq hy
      have hpn := (mem_filter.mp hp).2
      have hqn := (mem_filter.mp hq).2
      exact Prod.ext (hpn.trans hqn.symm) hy
    have hc : Q.card = Y.card := (card_image_iff.mpr hinj).symm
    rw [show (F.filter (fun p => p.1 = n)).card = Y.card from hc]
    exact targets_card_le Y n M hY
  have hsum (n : ℕ) :
      (∑ p ∈ F.filter (fun p => p.1 = n), (p.1 : ℝ) ^ (-3 / 2 : ℝ)) =
        ((F.filter (fun p => p.1 = n)).card : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ) := by
    calc
      _ = ∑ _p ∈ F.filter (fun p => p.1 = n), (n : ℝ) ^ (-3 / 2 : ℝ) := by
        apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2]
      _ = _ := by simp
  calc
    ShallowPhysicalFlux.flux F = ∑ n ∈ S, ∑ p ∈ F.filter (fun p => p.1 = n),
        (p.1 : ℝ) ^ (-3 / 2 : ℝ) := (sum_fiberwise_of_maps_to hmap _).symm
    _ = ∑ n ∈ S, ((F.filter (fun p => p.1 = n)).card : ℝ) *
        (n : ℝ) ^ (-3 / 2 : ℝ) := sum_congr rfl (fun n _ => hsum n)
    _ ≤ ∑ n ∈ S, 60 * complexity M * (n : ℝ) ^ (-5 / 4 : ℝ) := by
      apply sum_le_sum
      intro n hn
      have hheight := FewNonOneAnalysis.binaryHeight_add_one_le (hnpos n hn)
      have hcard : ((F.filter (fun p => p.1 = n)).card : ℝ) ≤
          60 * complexity M * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have hh := mul_le_mul_of_nonneg_left hheight (by positivity : 0 ≤ 5 * complexity M)
        exact (hfibre n).trans (by nlinarith only [hh])
      have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos n hn
      calc
        _ ≤ (60 * complexity M * (n : ℝ) ^ (1 / 4 : ℝ)) *
            (n : ℝ) ^ (-3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (60 * complexity M) *
            ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hnR]; norm_num
    _ = _ := (mul_sum _ _ _).symm

/-- Exact evaluation of the tail at the source cutoff. -/
theorem cutoff_rpow (R M : ℕ) :
    (((R : ℝ) + 1) ^ (1 / complexity M) / 2) ^ (-1 / 4 : ℝ) =
      (2 : ℝ) ^ (1 / 4 : ℝ) * ((R : ℝ) + 1) ^ (-1 / (4 * complexity M)) := by
  have hT := complexity_pos M
  have he : (1 / complexity M) * (-1 / 4 : ℝ) = -1 / (4 * complexity M) := by
    field_simp
  rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ ((R : ℝ) + 1) ^ (1 / complexity M))
    (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (R : ℝ) + 1), he,
    show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  exact mul_comm _ _

/-- Full finite original-source flux bound for arbitrary positive gap sizes,
odd depths, target heights, and initial dyadic lifts. -/
theorem flux_le {R M : ℕ} {F : Finset (ℕ × ℕ)} (hR : 1 ≤ R)
    (hF : Supported R M F) :
    ShallowPhysicalFlux.flux F ≤ 1024 * complexity M *
      ((R : ℝ) + 1) ^ (-1 / (4 * complexity M)) := by
  let A : ℝ := ((R : ℝ) + 1) ^ (1 / complexity M) / 2
  have hT := complexity_pos M
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hA : 0 < A := by dsimp [A]; positivity
  have hsource : ∀ n ∈ F.image Prod.fst, A ≤ (n : ℝ) := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
    exact source_lower_bound (hF p hp).1 (hF p hp).2
  have htail := FewNonOneAnalysis.finite_tail_le (F.image Prod.fst) hA hsource
  have hroot2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hcoef : 300 * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 1024 := by linarith
  calc
    ShallowPhysicalFlux.flux F ≤ 60 * complexity M *
        ∑ n ∈ F.image Prod.fst, (n : ℝ) ^ (-5 / 4 : ℝ) := flux_le_source_tail hF
    _ ≤ 60 * complexity M * (5 * A ^ (-1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (300 * (2 : ℝ) ^ (1 / 4 : ℝ)) * complexity M *
        ((R : ℝ) + 1) ^ (-1 / (4 * complexity M)) := by
      dsimp [A]
      rw [cutoff_rpow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (complexity_pos M).le) (by positivity)

end CollatzConjecture.FewNonOnePhysical

namespace CollatzConjecture.FewNonOneExamples

open Function FirstHitOddWords FewNonOneBase

def source (j : ℕ) : ℕ := 2 ^ (j + 1) - 1
def target (j : ℕ) : ℕ := 2 * 3 ^ j - 1

theorem source_add_one (j : ℕ) : source j + 1 = 2 ^ (j + 1) := by
  have hp : 0 < (2 : ℕ) ^ (j + 1) := by positivity
  simp only [source]
  omega

theorem target_add_one (j : ℕ) : target j + 1 = 2 * 3 ^ j := by
  have hp : 0 < (3 : ℕ) ^ j := by positivity
  simp only [target]
  omega

theorem source_odd (j : ℕ) : Odd (source j) := by
  have he : source j + 1 = 2 * 2 ^ j := by rw [source_add_one, pow_succ]; ring
  rw [Nat.odd_iff]
  omega

theorem target_odd (j : ℕ) : Odd (target j) := by
  have he := target_add_one j
  rw [Nat.odd_iff]
  omega

/-- A unit-run family of arbitrary depth with actual odd endpoints. -/
theorem family_affine (j : ℕ) :
    AffineWord (List.replicate j 1) (source j) (target j) := by
  apply FewNonOneRuns.ones_affineWord_iff.mpr
  rw [source_add_one, target_add_one, pow_succ]
  ring

theorem family_firstHit (j : ℕ) :
    FirstHitWord (target j) (source j) (List.replicate j 1) := by
  have hpos : ∀ a ∈ List.replicate j 1, 0 < a := by
    intro a ha
    have he := List.eq_of_mem_replicate ha
    omega
  have hw := family_affine j
  have hhit : shortcutStep^[j] (source j) = target j := by
    simpa using InitialSiblingMerger.shortcut_of_affineWord hw hpos
  have hall : AllOddShortcutPrefix j (source j) := by
    apply allOddShortcutPrefix_of_dvd_add_one
    rw [source_add_one, pow_succ]
    exact dvd_mul_right _ _
  have hmono : StrictMonoOn (fun t => shortcutStep^[t] (source j)) (Set.Iic j) := by
    apply strictMonoOn_Iic_of_lt_succ
    intro t ht
    have hodd := hall t ht
    have hmod := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hodd)
    change shortcutStep^[t] (source j) < shortcutStep^[t + 1] (source j)
    rw [Function.iterate_succ_apply', shortcutStep, ite_eq_right hodd]
    omega
  refine ⟨source_odd j, target_odd j, hpos, hw, ?_⟩
  intro t ht
  have htj : t < j := by simpa using ht
  have hlt := hmono htj.le (le_refl j) htj
  dsimp only at hlt
  rw [hhit] at hlt
  exact hlt.ne

theorem family_nonOnes (j : ℕ) : nonOnes (List.replicate j 1) = 0 := by
  simp [nonOnes]

theorem target_ge_depth (j : ℕ) : j ≤ target j := by
  have hp : j + 1 ≤ (3 : ℕ) ^ j := by
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ]; nlinarith
  have he := target_add_one j
  omega

theorem family_unbounded_depth (D : ℕ) :
    ∃ n y : ℕ, ∃ w : List ℕ,
      FirstHitWord y n w ∧ nonOnes w = 0 ∧ D ≤ w.length := by
  exact ⟨source D, target D, List.replicate D 1,
    family_firstHit D, family_nonOnes D, by simp⟩

#print axioms family_affine
#print axioms family_firstHit
#print axioms family_unbounded_depth

end CollatzConjecture.FewNonOneExamples

namespace CollatzConjecture.FewNonOneUniform

open Finset Filter FewNonOneBase FewNonOnePhysical
open scoped BigOperators

theorem complexity_ge_one (M : ℕ) : 1 ≤ complexity M := by
  unfold complexity
  exact one_le_pow₀ (by norm_num [beta])

/-- The arbitrary-depth physical flux estimate permits any pair-dependent
coefficient between zero and one. -/
theorem weighted_flux_le {R M : ℕ} {F : Finset (ℕ × ℕ)} (hR : 1 ≤ R)
    (hF : Supported R M F) (b : ℕ × ℕ → ℝ)
    (hb : ∀ p ∈ F, 0 ≤ b p ∧ b p ≤ 1) :
    (∑ p ∈ F, b p * (p.1 : ℝ) ^ (-3 / 2 : ℝ)) ≤
      1024 * complexity M * ((R : ℝ) + 1) ^ (-1 / (4 * complexity M)) := by
  apply le_trans _ (flux_le hR hF)
  exact sum_le_sum (fun p hp => mul_le_of_le_one_left (by positivity) (hb p hp).2)

/-- A common cutoff works for every permitted growing exception budget and
every finite family of actual pairs. Odd-word depth is unrestricted. -/
theorem uniform_flux_vanishing {eps : ℝ} (heps : 0 < eps) (_heps1 : eps < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R0 : ℕ, ∀ R ≥ R0, ∀ M : ℕ,
      complexity M ≤ (Real.log ((R : ℝ) + 1)) ^ (1 - eps) →
      ∀ F : Finset (ℕ × ℕ), Supported R M F → ShallowPhysicalFlux.flux F < δ := by
  have hev : ∀ᶠ R : ℕ in atTop,
      1024 * (1 + Real.log ((R : ℝ) + 1)) *
        Real.exp (-(Real.log ((R : ℝ) + 1)) ^ eps / 4) < δ :=
    (tendsto_order.mp (FewNonOneAnalysis.few_nonone_envelope_tendsto heps)).2 δ hδ
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp hev
  refine ⟨max R0 8, ?_⟩
  intro R hR M hM F hF
  have hR8 : 8 ≤ R := (le_max_right R0 8).trans hR
  have hraw := flux_le (show 1 ≤ R by omega) hF
  have henv := FewNonOneAnalysis.budget_envelope_le hR8 (complexity_ge_one M) heps.le hM
  exact (hraw.trans henv).trans_lt (hR0 R ((le_max_left R0 8).trans hR))

theorem uniform_weighted_flux_vanishing {eps : ℝ} (heps : 0 < eps) (heps1 : eps < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R0 : ℕ, ∀ R ≥ R0, ∀ M : ℕ,
      complexity M ≤ (Real.log ((R : ℝ) + 1)) ^ (1 - eps) →
      ∀ F : Finset (ℕ × ℕ), Supported R M F →
      ∀ b : ℕ × ℕ → ℝ, (∀ p ∈ F, 0 ≤ b p ∧ b p ≤ 1) →
        (∑ p ∈ F, b p * (p.1 : ℝ) ^ (-3 / 2 : ℝ)) < δ := by
  obtain ⟨R0, hR0⟩ := uniform_flux_vanishing heps heps1 hδ
  refine ⟨R0, ?_⟩
  intro R hR M hM F hF b hb
  have hsum : (∑ p ∈ F, b p * (p.1 : ℝ) ^ (-3 / 2 : ℝ)) ≤
      ShallowPhysicalFlux.flux F :=
    sum_le_sum (fun p hp => mul_le_of_le_one_left (by positivity) (hb p hp).2)
  exact hsum.trans_lt (hR0 R hR M hM F hF)

/-- Actual zero-exception words exist at every odd depth; every initial
dyadic lift is admitted by the exact support. -/
theorem actual_family_all_lifts (j d : ℕ) :
    FewPair 0 (2 ^ d * FewNonOneExamples.source j) (FewNonOneExamples.target j) := by
  refine ⟨d, FewNonOneExamples.source j, List.replicate j 1, rfl,
    FewNonOneExamples.family_firstHit j, ?_⟩
  rw [FewNonOneExamples.family_nonOnes]

/-- The full supported domain is nonempty above every target threshold,
including every chosen initial halving count. -/
theorem nonempty_supported (R d : ℕ) :
    ∃ F : Finset (ℕ × ℕ), F.Nonempty ∧ Supported R 0 F := by
  classical
  let p : ℕ × ℕ := (2 ^ d * FewNonOneExamples.source R, FewNonOneExamples.target R)
  refine ⟨{p}, by simp, ?_⟩
  intro q hq
  have hqp : q = p := mem_singleton.mp hq
  subst q
  exact ⟨actual_family_all_lifts R d, FewNonOneExamples.target_ge_depth R⟩

#print axioms weighted_flux_le
#print axioms uniform_flux_vanishing
#print axioms uniform_weighted_flux_vanishing
#print axioms actual_family_all_lifts
#print axioms nonempty_supported

end CollatzConjecture.FewNonOneUniform
