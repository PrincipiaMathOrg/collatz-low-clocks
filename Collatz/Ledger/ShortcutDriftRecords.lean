import Collatz.Ledger.InfiniteCoefficientStopping

/-! # Consecutive minima of the coefficient drift on escaping orbits -/

namespace CollatzConjecture

open Filter Function

/-- The coefficient drift is additive over successive shortcut segments. -/
theorem shortcutParityDrift_add (i j n : ℕ) :
    shortcutParityDrift (i+j) n =
      shortcutParityDrift i n + shortcutParityDrift j (shortcutStep^[i] n) := by
  simp only [shortcutParityDrift, shortcutSlope_eq_three_pow, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow, shortcutOddCount_add, Nat.cast_add]
  ring

private theorem shortcutParityDrift_ne_zero {h : ℕ} (hh : 0 < h) (n : ℕ) :
    shortcutParityDrift h n ≠ 0 := by
  intro hz
  simp only [shortcutParityDrift, shortcutSlope_eq_three_pow, Nat.cast_pow, Nat.cast_ofNat,
    ← Real.log_pow, sub_eq_zero] at hz
  have hzexp := congrArg Real.exp hz
  rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hzexp
  have he : (3 : ℕ)^(shortcutOddCount h n) = 2^h := by exact_mod_cast hzexp
  have hcop : Nat.Coprime (2^h) (3^(shortcutOddCount h n)) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  rw [he] at hcop
  have hone : (2 : ℕ)^h = 1 := by simpa using hcop
  have ht : (2 : ℕ)^1 ≤ 2^h := Nat.pow_le_pow_right (by decide) hh
  omega

/-- Distinct times have distinct drifts. An equality would equate positive
powers of two and three over the intervening segment. -/
theorem injective_shortcutParityDrift (n : ℕ) :
    Injective (fun i => shortcutParityDrift i n) := by
  have hlt (i j : ℕ) (hij : i < j) :
      shortcutParityDrift i n ≠ shortcutParityDrift j n := by
    intro he
    have hadd := shortcutParityDrift_add i (j-i) n
    rw [Nat.add_sub_of_le hij.le] at hadd
    exact shortcutParityDrift_ne_zero (by omega : 0 < j-i) (shortcutStep^[i] n)
      (by linarith)
  intro i j he
  rcases lt_trichotomy i j with hi | hi | hi
  · exact (hlt i j hi he).elim
  · exact hi
  · exact (hlt j i hi he.symm).elim

private theorem exists_strict_tail_minimum {D : ℕ → ℝ} (hD : Tendsto D atTop atTop)
    (hi : Injective D) (K : ℕ) :
    ∃ t ≥ K, ∀ j ≥ K, j ≠ t → D t < D j := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hD (D K + 1))
  let W := Finset.Icc K (max K N)
  have hK : K ∈ W := Finset.mem_Icc.2 ⟨le_rfl, le_max_left _ _⟩
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image W D ⟨K, hK⟩
  refine ⟨t, (Finset.mem_Icc.mp ht).1, fun j hj hne => ?_⟩
  by_cases hmem : j ≤ max K N
  · exact lt_of_le_of_ne (hmin j (Finset.mem_Icc.2 ⟨hj,hmem⟩))
      (fun he => hne (hi he.symm))
  · have hjN : N ≤ j := by omega
    linarith [hmin K hK, hN j hjN]

/-- An increasing sequence of strict drift minima, with the next minimum
chosen over every time strictly after the current one. -/
structure ShortcutDriftRecords (n : ℕ) where
  clock : ℕ → ℕ
  increasing : StrictMono clock
  minimum : ∀ i j, clock i < j →
    shortcutParityDrift (clock i) n < shortcutParityDrift j n
  nextMinimum : ∀ i j, clock i < j → j ≠ clock (i+1) →
    shortcutParityDrift (clock (i+1)) n < shortcutParityDrift j n

/-- Every escaping orbit has a sequence of consecutive strict drift minima
starting after any prescribed clock. -/
theorem exists_shortcutDriftRecords_of_unbounded {n : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n) (L : ℕ) :
    ∃ R : ShortcutDriftRecords n, L ≤ R.clock 0 := by
  classical
  obtain ⟨C, hC⟩ := shortcutCorrection_bounded_of_summable_reciprocals hn
    (summable_shortcutReciprocals_of_unbounded hn hu)
  have hD := tendsto_shortcutParityDrift_of_unbounded hn hu hC
  have hmins (K : ℕ) := exists_strict_tail_minimum hD (injective_shortcutParityDrift n) K
  choose t ht hmin using hmins
  let c : ℕ → ℕ := Nat.rec (t L) (fun _ m => t (m+1))
  have hc (i : ℕ) : c i < c (i+1) := Nat.lt_of_succ_le (ht (c i+1))
  refine ⟨⟨c, strictMono_nat_of_lt_succ hc, ?_, ?_⟩, ht L⟩
  · intro i j hij
    cases i with
    | zero => exact hmin L j ((ht L).trans hij.le) hij.ne'
    | succ i =>
      exact hmin (c i+1) j ((ht (c i+1)).trans hij.le) hij.ne'
  · intro i j hij hne
    exact hmin (c i+1) j (Nat.succ_le_of_lt hij) hne

private theorem shortcutParityDrift_one_le (n : ℕ) :
    shortcutParityDrift 1 n ≤ Real.log (3/2 : ℝ) := by
  have hle : (shortcutOddCount 1 n : ℝ) ≤ 1 := by exact_mod_cast shortcutOddCount_le 1 n
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hm := mul_le_mul_of_nonneg_right hle hlog
  simp only [shortcutParityDrift, shortcutSlope_eq_three_pow, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow, Nat.cast_one, one_mul]
  rw [Real.log_div (by norm_num) (by norm_num)]
  simpa only [one_mul] using sub_le_sub_right hm (Real.log 2)

/-- A block between consecutive drift minima increases the drift by at most
one odd step. Its terminal drift is below every interior drift. -/
theorem shortcutDrift_block_of_records {n : ℕ} (R : ShortcutDriftRecords n) (i : ℕ) :
    let h := R.clock (i+1)-R.clock i
    let y := shortcutStep^[R.clock i] n
    0 < shortcutParityDrift h y ∧
      shortcutParityDrift h y ≤ Real.log (3/2 : ℝ) ∧
      ∀ j : ℕ, 0 < j → j < h → shortcutParityDrift h y < shortcutParityDrift j y := by
  let t := R.clock i
  let s := R.clock (i+1)
  have hts : t < s := R.increasing (by omega)
  have hspan : t+(s-t) = s := Nat.add_sub_of_le hts.le
  have hadd := shortcutParityDrift_add t (s-t) n
  rw [hspan] at hadd
  have hpos := R.minimum i s hts
  have hupper : shortcutParityDrift s n ≤ shortcutParityDrift (t+1) n := by
    by_cases h : t+1 = s
    · rw [h]
    · exact (R.nextMinimum i (t+1) (by omega) h).le
  have hstep := shortcutParityDrift_add t 1 n
  have hone := shortcutParityDrift_one_le (shortcutStep^[t] n)
  refine ⟨by linarith, by linarith, ?_⟩
  intro j hj hjh
  change j < s-t at hjh
  have hmid := R.nextMinimum i (t+j) (by omega) (by omega)
  have hsum := shortcutParityDrift_add t j n
  linarith

/-- A strict drift minimum is odd, since an even input would decrease the
drift immediately. -/
theorem ShortcutDriftRecords.not_even {n : ℕ} (R : ShortcutDriftRecords n) (i : ℕ) :
    ¬Even (shortcutStep^[R.clock i] n) := by
  intro he
  have h := R.minimum i (R.clock i+1) (by omega)
  rw [shortcutParityDrift_add] at h
  have hstep : shortcutParityDrift 1 (shortcutStep^[R.clock i] n) = -Real.log 2 := by
    simp [shortcutParityDrift, shortcutSlope, he]
  rw [hstep] at h
  linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

/-- The log height increase between consecutive records is positive and at
most one odd-step drift plus the corrections on that intervening block. -/
theorem ShortcutDriftRecords.log_height_gap {n : ℕ} (R : ShortcutDriftRecords n)
    (hn : 0 < n) (i : ℕ) :
    let t := R.clock i
    let s := R.clock (i+1)
    let E := fun k => ∑ j ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[j] n)
    0 < Real.log (shortcutStep^[s] n : ℝ) - Real.log (shortcutStep^[t] n : ℝ) ∧
      Real.log (shortcutStep^[s] n : ℝ) - Real.log (shortcutStep^[t] n : ℝ) ≤
        Real.log (3/2 : ℝ) + E s - E t := by
  let t := R.clock i
  let s := R.clock (i+1)
  let E := fun k => ∑ j ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[j] n)
  have hts : t < s := R.increasing (by omega)
  have hE : E t ≤ E s :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hts.le)
      (fun j _ _ => shortcutLogCorrection_nonneg _)
  obtain ⟨_, hblock, _⟩ := shortcutDrift_block_of_records R i
  have hd : shortcutParityDrift t n < shortcutParityDrift s n := R.minimum i s hts
  have hadd := shortcutParityDrift_add t (s-t) n
  rw [Nat.add_sub_of_le hts.le] at hadd
  change shortcutParityDrift (s-t) (shortcutStep^[t] n) ≤ _ at hblock
  change
    0 < Real.log (shortcutStep^[s] n : ℝ) - Real.log (shortcutStep^[t] n : ℝ) ∧
      Real.log (shortcutStep^[s] n : ℝ) - Real.log (shortcutStep^[t] n : ℝ) ≤
        Real.log (3/2 : ℝ) + E s - E t
  rw [log_shortcutIterate_eq_parityDrift_add_correction hn s,
    log_shortcutIterate_eq_parityDrift_add_correction hn t]
  change 0 < _ + shortcutParityDrift s n + E s - (_ + shortcutParityDrift t n + E t) ∧
    _ + shortcutParityDrift s n + E s - (_ + shortcutParityDrift t n + E t) ≤ _
  constructor <;> linarith

/-- Immediately before a strict drift minimum, either there is a previous
strict minimum or every earlier state is above the terminal drift. In the
first case the intervening block ends below every interior drift. -/
theorem previous_shortcutDriftMinimum_or_first (n h : ℕ)
    (hmin : ∀ j > h, shortcutParityDrift h n < shortcutParityDrift j n) :
    (∃ i < h, (∀ j > i, shortcutParityDrift i n < shortcutParityDrift j n) ∧
      ∀ j, i < j → j < h → shortcutParityDrift h n < shortcutParityDrift j n) ∨
    (∀ i < h, shortcutParityDrift h n < shortcutParityDrift i n) := by
  classical
  let D := fun i => shortcutParityDrift i n
  let S := (Finset.range h).filter fun i => D i < D h
  by_cases hs : S.Nonempty
  · let i := S.max' hs
    obtain ⟨hi, hDi⟩ := Finset.mem_filter.1 (Finset.max'_mem S hs)
    have hih : i < h := Finset.mem_range.1 hi
    have hinner (j : ℕ) (hij : i < j) (hjh : j < h) : D h < D j := by
      by_contra! hle
      have hne : D j ≠ D h := fun he => (ne_of_lt hjh) (injective_shortcutParityDrift n he)
      have hj : j ∈ S :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 hjh, lt_of_le_of_ne hle hne⟩
      exact (not_le_of_gt hij) (Finset.le_max' S j hj)
    refine Or.inl ⟨i, hih, ?_, hinner⟩
    intro j hij
    rcases lt_trichotomy j h with hj | rfl | hj
    · exact hDi.trans (hinner j hij hj)
    · exact hDi
    · exact hDi.trans (hmin j hj)
  · refine Or.inr fun i hi => ?_
    by_contra! hle
    have hne : D i ≠ D h := fun he => (ne_of_lt hi) (injective_shortcutParityDrift n he)
    exact hs ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, lt_of_le_of_ne hle hne⟩⟩

/-- A first strict drift minimum confines the entire orbit above a fixed
multiple of its height. The logarithmic loss is the correction up to that minimum. -/
theorem log_shortcutHeight_lower_of_first_driftMinimum {n h : ℕ} (hn : 0 < n)
    (hbefore : ∀ i < h, shortcutParityDrift h n < shortcutParityDrift i n)
    (hafter : ∀ i > h, shortcutParityDrift h n < shortcutParityDrift i n)
    {C : ℝ} (hC : (∑ j ∈ Finset.range h, shortcutLogCorrection (shortcutStep^[j] n)) ≤ C)
    (i : ℕ) : Real.log (shortcutStep^[h] n : ℝ) - C ≤
      Real.log (shortcutStep^[i] n : ℝ) := by
  have hd : shortcutParityDrift h n ≤ shortcutParityDrift i n := by
    rcases lt_trichotomy i h with hlt | he | hgt
    · exact (hbefore i hlt).le
    · rw [he]
    · exact (hafter i hgt).le
  have hi : 0 ≤ ∑ j ∈ Finset.range i, shortcutLogCorrection (shortcutStep^[j] n) :=
    Finset.sum_nonneg fun _ _ => shortcutLogCorrection_nonneg _
  rw [log_shortcutIterate_eq_parityDrift_add_correction hn h,
    log_shortcutIterate_eq_parityDrift_add_correction hn i]
  linarith

end CollatzConjecture
