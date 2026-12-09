import Collatz.Community.Ledger.ElevenValleyExclusion

set_option exponentiation.threshold 600

namespace CollatzConjecture.HeavyExponentDefect
open ValleyBlocks BinaryAlphabet Finset MatchingBlocks

private theorem transitions_budget (p : ℕ) (w : List ℕ) (ha : ∀ a ∈ w, 0 < a) :
    transitions p w + (if w.getLastD p ≠ 1 then 1 else 0) ≤
      w.countP (fun a => decide (2 ≤ a)) + (if p ≠ 1 then 1 else 0) := by
  induction w generalizing p with
  | nil => simp [transitions]
  | cons a w ih =>
    have h := ih a (fun b hb => ha b (List.mem_cons_of_mem a hb))
    have hp := ha a (by simp)
    simp only [transitions, List.getLastD_cons, List.countP_cons]
    by_cases hone : a = 1 <;> by_cases hprev : p = 1 <;>
      simp_all [show (2 ≤ a) ↔ a ≠ 1 by omega] <;> omega

theorem valleyCount_le_heavy (w : List ℕ) (ha : ∀ a ∈ w, 0 < a) :
    valleyCount w ≤ w.countP (fun a => decide (2 ≤ a)) := by
  cases w with
  | nil => decide
  | cons a w =>
    have h := transitions_budget ((a::w).getLastD 0) (a::w) ha
    unfold valleyCount
    simp only [List.getLastD_cons] at h ⊢
    omega

theorem twelve_le_heavy (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 12 ≤ w.countP (fun a => decide (2 ≤ a)) :=
  (ElevenValleys.twelve_le_valleys w ha hd hi hne).trans (valleyCount_le_heavy w ha)

private theorem sum_heavy (w : List ℕ) :
    (∑ i : Fin w.length, (if 2 ≤ phaseExponent w i then (1:ℝ) else 0)) =
      (w.countP (fun a => decide (2 ≤ a)) : ℝ) := by
  simp only [phaseExponent_eq_getElem]
  induction w with
  | nil => simp
  | cons a w ih =>
    let f (i : Fin (w.length+1)) : ℝ := if 2 ≤ (a::w)[i.val] then 1 else 0
    exact (Fin.sum_univ_succ f).trans (by
      simp only [f, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
        List.countP_cons, ih]
      by_cases h : 2 ≤ a <;> simp [h] <;> ring)

/-- The shifted height x+1 cancels every exponent-one edge exactly. -/
theorem defect_le_heavy_log (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    {M : ℕ} (hM : 0 < M) (hf : ∀ i, M ≤ phaseHeight w i) :
    (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3 ≤
      (w.countP (fun a => decide (2 ≤ a)) : ℝ) * Real.log (1 + 1/(M:ℝ)) := by
  let Y (i : Fin w.length) : ℝ := phaseHeight w i
  have hp (i) : 0 < Y i := by dsimp [Y]; exact_mod_cast phaseHeight_pos w hd i
  have hMR : (0:ℝ) < M := by exact_mod_cast hM
  have step (i : Fin w.length) :
      (phaseExponent w i:ℝ)*Real.log 2 + Real.log (Y (finRotate w.length i)+1) -
        Real.log (Y i+1) - Real.log 3 ≤
      (if 2 ≤ phaseExponent w i then (1:ℝ) else 0) * Real.log (1+1/(M:ℝ)) := by
    let j := finRotate w.length i
    have e := phaseHeight_edge w hd i
    rw [hi] at e
    have he : (2:ℝ)^phaseExponent w i * Y j = 3*Y i+1 := by
      dsimp [Y,j]
      exact_mod_cast e
    have pi := hp i
    have pj := hp j
    let R := (2:ℝ)^phaseExponent w i * (Y j+1) / (3*(Y i+1))
    have hlog : Real.log R = (phaseExponent w i:ℝ)*Real.log 2 +
        Real.log (Y j+1) - Real.log (Y i+1) - Real.log 3 := by
      dsimp only [R]
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      ring
    change _ + Real.log (Y j+1) - _ - _ ≤ _
    rw [← hlog]
    by_cases h : 2 ≤ phaseExponent w i
    · simp only [ite_eq_left h, one_mul]
      apply Real.log_le_log (by dsimp [R]; positivity)
      have hlo : (M:ℝ) ≤ Y j := by dsimp [Y]; exact_mod_cast hf j
      calc
        R ≤ (Y j+1)/Y j := by
          apply (div_le_div_iff₀ (by positivity : 0 < 3*(Y i+1)) pj).mpr
          nlinarith [mul_nonneg (show 0 ≤ Y j+1 by positivity) (show 0 ≤ 3*(Y i+1)-(2:ℝ)^phaseExponent w i * Y j by linarith)]
        _ = 1+1/Y j := by field_simp
        _ ≤ _ := by gcongr
    · have hone : phaseExponent w i = 1 := by have := phaseExponent_pos w ha i; omega
      simp only [ite_eq_right h, zero_mul]
      have hR : R = 1 := by
        dsimp only [R]
        apply (div_eq_one_iff_eq (by positivity)).mpr
        rw [hone, pow_one] at he ⊢
        linarith
      simp [hR]
  have hs := sum_le_sum (s:=univ) (fun i _ => step i)
  simp only [sum_sub_distrib, sum_add_distrib, ←sum_mul, ←Nat.cast_sum,
    MatchingBlocks.sum_phaseExponent, Equiv.sum_comp (finRotate w.length) (fun i => Real.log (Y i+1)),
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_heavy] at hs
  linarith

theorem defect_lt_heavy_div_floor (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    {M : ℕ} (hM : 0 < M) (hf : ∀ i, M ≤ phaseHeight w i) :
    (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3 <
      (w.countP (fun a => decide (2 ≤ a)) : ℝ) / M := by
  have hb := defect_le_heavy_log w ha hd hi hM hf
  have hpow : (3:ℝ)^w.length < 2^w.sum := by exact_mod_cast sub_pos.mp hd
  have hdpos := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hdpos
  have hm : (0:ℝ) < (w.countP (fun a => decide (2 ≤ a)) : ℝ) := by
    by_contra! hn
    have hz := le_antisymm hn (Nat.cast_nonneg _)
    rw [hz, zero_mul] at hb
    linarith
  have hMR : (0:ℝ)<M := by exact_mod_cast hM
  have hl := Real.log_lt_sub_one_of_pos (by positivity : (0:ℝ)<1+1/(M:ℝ))
    (show (1:ℝ)+1/(M:ℝ) ≠ 1 by
      have hpos : (0:ℝ)<1/(M:ℝ) := by positivity
      linarith)
  rw [div_eq_mul_one_div]
  exact hb.trans_lt (mul_lt_mul_of_pos_left (by linarith) hm)

private theorem ones_add_heavy (w : List ℕ) (ha : ∀ a ∈ w, 0 < a) :
    w.count 1 + w.countP (fun a => decide (2 ≤ a)) = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have h := ih (fun b hb => ha b (List.mem_cons_of_mem a hb))
    have hp := ha a (by simp)
    by_cases he : a = 1
    · subst a
      simp_all
      omega
    · have hh : 2 ≤ a := by omega
      simp_all
      omega

/-- All-period exclusion of words with at most twelve heavy exponents. -/
theorem thirteen_le_heavy (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 13 ≤ w.countP (fun a => decide (2 ≤ a)) := by
  by_contra! hm
  have hv := valleyCount_le_heavy w ha
  have hv12 : valleyCount w ≤ 12 := by omega
  by_cases hbig : 2^334 ≤ w.length
  · have hh := ValleyAnalytic.valley_count_ge_375 w ha hd hi hne hbig
    omega
  obtain ⟨i,r,X,hmin,hM,hX,_,_,hone,hdiv,hstep⟩ :=
    actual_minimum_valleys w ha hd hi hne
  let M := phaseHeight w i
  have hfloor : 1000000 < M := CycleFrontierMillion.nontrivial_phase_above_million w ha hd hi hne i
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have hbudget := ValleyAnalytic.sum_ascents_le (valleyCount w) r X hdiv hstep
  rw [hX] at hbudget
  have hslope : ValleyAnalytic.slope ≤ (1.585:ℝ) := by
    unfold ValleyAnalytic.slope
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    linarith [Real.log_two_gt_d9,Real.log_three_lt_d9]
  have hsum : (∑ t ∈ range (valleyCount w), ValleyAnalytic.slope^t) ≤ 430 := by
    calc
      _ ≤ ∑ t ∈ range (valleyCount w), (1.585:ℝ)^t :=
        sum_le_sum (fun t _ => pow_le_pow_left₀ ValleyAnalytic.slope_pos.le hslope t)
      _ ≤ ∑ t ∈ range 12, (1.585:ℝ)^t :=
        sum_le_sum_of_subset_of_nonneg (range_mono hv12) (by intros; positivity)
      _ ≤ _ := by norm_num [sum_range_succ]
  have hMR : (2:ℝ) ≤ M := by exact_mod_cast (by omega : 2 ≤ M)
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) hMR
  have hbud : ValleyAnalytic.budget M ≤ Real.log M :=
    Real.log_le_log (by positivity) (by change ((M:ℝ)+1)/2 ≤ _; linarith)
  have hsum0 : (0:ℝ) ≤ ∑ t ∈ range (valleyCount w), ValleyAnalytic.slope^t :=
    sum_nonneg (fun _ _ => pow_nonneg ValleyAnalytic.slope_pos.le _)
  have hclock := hbudget.trans ((mul_le_mul_of_nonneg_left hbud hsum0).trans
    (mul_le_mul_of_nonneg_right hsum (Real.log_nonneg (by linarith))))
  have hparts := ones_add_heavy w ha
  rw [hone] at hparts
  have hkcount : (w.length:ℝ) ≤ (∑ t ∈ range (valleyCount w), (r t:ℝ))+12 := by
    exact_mod_cast (by omega : w.length ≤ (∑ t ∈ range (valleyCount w), r t)+12)
  have hsumr : (0:ℝ) ≤ ∑ t ∈ range (valleyCount w), (r t:ℝ) :=
    sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hs := mul_le_mul_of_nonneg_right (show (0.69:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) hsumr
  have hgeom : (w.length:ℝ) ≤ 937*Real.log M := by
    linarith only [hs,hclock,hkcount,hlog,Real.log_two_gt_d9]
  have hdft := defect_lt_heavy_div_floor w ha hd hi (M:=M) (by omega) hmin
  have hmr : (w.countP (fun a => decide (2 ≤ a)) : ℝ) ≤ 12 := by exact_mod_cast (by omega : w.countP _ ≤ 12)
  have hval : (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 ≤ 22/((M:ℝ)-1) := by
    apply hdft.le.trans
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith [mul_nonneg (show 0 ≤ 12-(w.countP (fun a => decide (2 ≤ a)) : ℝ) by linarith)
      (show 0 ≤ (M:ℝ)-1 by linarith)]
  have hpow : (3:ℝ)^w.length < 2^w.sum := by exact_mod_cast sub_pos.mp hd
  have hpos := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hpos
  exact ElevenValleys.impossible_log_floor w.length w.sum M hk hfloor hgeom
    (sub_pos.mpr hpos) hval (by omega)

end CollatzConjecture.HeavyExponentDefect
