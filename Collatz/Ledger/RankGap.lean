import Collatz.Ledger.RankLift

/-!
# The gap above three for a low-span cycle word

Geometric weights diagonalize transport. Applying the signed stencil estimate
to two dyadic differences bounds the excess of the cycle's eigenvalue above
three by `2 * (ω - 1)^2`, where `ω` is the positive dyadic root.
-/

namespace CollatzConjecture.RankGap

open RankLift RankSign

/-- The exact weight identity along the rank predecessor. -/
theorem transport_calibration (k t : ℕ) {ω : ℝ} (hω : ω ^ (k + 1) = 2) (r : Fin (k + 1)) :
    ω ^ r.val * (((2 : ℤ) ^ wrap k t r : ℤ) : ℝ) = ω ^ t * ω ^ (predecessor k t r).val := by
  push_cast
  rw [← hω, ← pow_mul, ← pow_add, ← pow_add, wrap_identity]

private theorem eval_positive {k : ℕ} {ω : ℝ} (hw : 0 < ω) {V : Fin (k + 1) → ℤ}
    (hV : ∀ i, 0 < V i) : 0 < eval (fun i => ω ^ i.val) V := by
  refine Finset.sum_pos (fun i _ => mul_pos (pow_pos hw _) ?_) Finset.univ_nonempty
  exact_mod_cast hV i

/-- The second-difference estimate before bounding the average of the forcing. -/
theorem low_span_weighted_gap {k s : ℕ} (C : CycleData (k + 1) s)
    (hcop : Nat.Coprime s (k + 2))
    (hcenter : ∀ i < k + 2, i * s ≤ (k + 2) * C.cumulative i)
    (hspan : ∀ i < k + 2, (k + 2) * C.cumulative i < i * s + (2 * (k + 2) - 1))
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 2) = 2) :
    0 < ω ^ s - 3 ∧ (ω ^ s - 3) * (∑ i : Fin (k + 2), ω ^ i.val) ≤
      (ω - 1) ^ 2 * eval (fun i => ω ^ i.val) (forcing C hcop 0) := by
  let T := (dyadicDifference (k := k + 1)).comp dyadicDifference
  have hcomm (V : Fin (k + 2) → ℤ) :
      T (transport (k + 1) s V) = transport (k + 1) s (T V) := by
    change dyadicDifference (dyadicDifference (transport (k + 1) s V)) =
      transport (k + 1) s (dyadicDifference (dyadicDifference V))
    rw [dyadicDifference_transport, dyadicDifference_transport]
  have hTeval (V : Fin (k + 2) → ℤ) :
      eval (fun i => ω ^ i.val) (T V) = (ω - 1) ^ 2 * eval (fun i => ω ^ i.val) V := by
    change eval (fun i => ω ^ i.val) (dyadicDifference (dyadicDifference V)) = _
    rw [eval_dyadicDifference _ hω, eval_dyadicDifference _ hω]
    ring
  have hrec := recurrence_centered C hcop hcenter
  obtain ⟨hF, hFzero, hFlast⟩ := low_span_forcing C hcop hcenter hspan
  have hwpos : 0 < ω := lt_trans zero_lt_one hw
  have hEvalG := eval_positive hwpos (liftedState_positive C hcop 0)
  have hEvalF : 0 < eval (fun i => ω ^ i.val) (forcing C hcop 0) :=
    eval_positive hwpos (fun i => lt_of_lt_of_le Int.zero_lt_one (hF i).1)
  have hcal := transport_calibration (k + 1) s hω
  have hbalance := hrec.eval_balance hcal
  have hgap : 0 < ω ^ s - 3 := by
    rw [hbalance] at hEvalF
    exact (mul_pos_iff_of_pos_right hEvalG).mp hEvalF
  refine ⟨hgap, ?_⟩
  have h := hrec.stencil_eval_gap (fun _ => pow_pos (by norm_num) _)
    (predecessor_transitive (k + 1) s hcop) T hcomm
    (dyadicDifference_second_abs_le_two hF hFzero hFlast)
    (fun _ => (pow_pos hwpos _).le) (by linarith) hcal
    (pow_ne_zero _ (sub_ne_zero.mpr hw.ne')) hEvalG.ne' hTeval
  simpa only [abs_of_nonneg (sq_nonneg (ω - 1)), abs_of_pos hEvalF] using h

/-- A centered low-span positive integral cycle has dyadic eigenvalue gap at most `2 * (ω - 1)^2`. -/
theorem low_span_gap {k s : ℕ} (C : CycleData (k + 1) s) (hcop : Nat.Coprime s (k + 2))
    (hcenter : ∀ i < k + 2, i * s ≤ (k + 2) * C.cumulative i)
    (hspan : ∀ i < k + 2, (k + 2) * C.cumulative i < i * s + (2 * (k + 2) - 1))
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 2) = 2) :
    0 < ω ^ s - 3 ∧ ω ^ s - 3 ≤ 2 * (ω - 1) ^ 2 := by
  obtain ⟨hpos, hgap⟩ := low_span_weighted_gap C hcop hcenter hspan hw hω
  obtain ⟨hF, _, _⟩ := low_span_forcing C hcop hcenter hspan
  have hwpos : 0 < ω := lt_trans zero_lt_one hw
  have hsum : 0 < ∑ i : Fin (k + 2), ω ^ i.val :=
    Finset.sum_pos (fun _ _ => pow_pos hwpos _) Finset.univ_nonempty
  have hbound : eval (fun i => ω ^ i.val) (forcing C hcop 0) ≤
      2 * ∑ i : Fin (k + 2), ω ^ i.val := by
    rw [eval, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hF i).2) (pow_nonneg hwpos.le _)
  refine ⟨hpos, (mul_le_mul_iff_left₀ hsum).mp (le_trans hgap ?_)⟩
  calc
    _ ≤ (ω - 1) ^ 2 * (2 * ∑ i : Fin (k + 2), ω ^ i.val) :=
      mul_le_mul_of_nonneg_left hbound (sq_nonneg (ω - 1))
    _ = _ := by ring

/-- The same gap estimate directly in terms of a closed word and its prefix sums. -/
theorem affineWord_low_span_gap {k x : ℕ} {w : List ℕ} (hlen : w.length = k + 2)
    (hx : 0 < x) (hword : AffineWord w x x) (hcop : Nat.Coprime w.sum (k + 2))
    (hcenter : ∀ i < w.length, i * w.sum ≤ w.length * (w.take i).sum)
    (hspan : ∀ i < w.length, w.length * (w.take i).sum < i * w.sum + (2 * w.length - 1))
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ w.length = 2) :
    0 < ω ^ w.sum - 3 ∧ ω ^ w.sum - 3 ≤ 2 * (ω - 1) ^ 2 := by
  obtain ⟨C, _, hExp⟩ := CycleData.of_affineWord hlen hx hword
  refine low_span_gap C hcop ?_ ?_ hw (by simpa [hlen] using hω)
  · intro i hi
    rw [C.cumulative_eq_take_sum hlen hExp hi.le, ← hlen]
    exact hcenter i (by simpa [hlen] using hi)
  · intro i hi
    rw [C.cumulative_eq_take_sum hlen hExp hi.le, ← hlen]
    exact hspan i (by simpa [hlen] using hi)

private theorem log_dyadic_root {n : ℕ} (hn : 0 < n) {ω : ℝ} (hω : ω ^ n = 2) :
    Real.log ω = Real.log 2 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := congrArg Real.log hω
  rw [Real.log_pow] at hl
  exact (eq_div_iff hn'.ne').mpr (by linarith)

/-- The logarithmic excess of the mean clock is smaller than the rescaled dyadic gap. -/
theorem mean_gap_of_dyadic_gap {n s : ℕ} (hn : 0 < n) {ω : ℝ} (hw : 1 < ω)
    (hω : ω ^ n = 2) (hgap : 0 < ω ^ s - 3) :
    0 < (s : ℝ) / n - Real.log 3 / Real.log 2 ∧
      (s : ℝ) / n - Real.log 3 / Real.log 2 < (ω ^ s - 3) / (3 * Real.log 2) := by
  have hwpos : 0 < ω := lt_trans zero_lt_one hw
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hratio : 1 < ω ^ s / 3 := (lt_div_iff₀ (by norm_num)).mpr (by linarith)
  have hdiff : (s : ℝ) / n - Real.log 3 / Real.log 2 = Real.log (ω ^ s / 3) / Real.log 2 := by
    rw [Real.log_div (pow_ne_zero _ hwpos.ne') (by norm_num), Real.log_pow, log_dyadic_root hn hω]
    field_simp
  rw [hdiff]
  refine ⟨div_pos (Real.log_pos hratio) hlog2, ?_⟩
  calc
    _ < (ω ^ s / 3 - 1) / Real.log 2 :=
      div_lt_div_of_pos_right (Real.log_lt_sub_one_of_pos (lt_trans zero_lt_one hratio) hratio.ne') hlog2
    _ = _ := by field_simp

private theorem dyadic_root_deviation {n : ℕ} (hn : 11 ≤ n) {ω : ℝ} (hw : 1 < ω)
    (hω : ω ^ n = 2) : (n : ℝ) * (ω - 1) ≤ (31 / 30) * Real.log 2 := by
  have hn' : (11 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2upper : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  let u : ℝ := Real.log 2 / n
  have hu₀ : 0 ≤ u := (div_pos hlog2 hnpos).le
  have hu : u ≤ 7 / 110 := by
    apply (div_le_iff₀ hnpos).mpr
    linarith
  have hTaylor := Real.exp_bound' hu₀ (by linarith [hu]) (n := 3) (by decide)
  norm_num [Finset.sum_range_succ] at hTaylor
  have hsq : u ^ 2 ≤ (7 / 110) * u := by
    nlinarith [mul_le_mul_of_nonneg_right hu hu₀]
  have hcu : u ^ 3 ≤ (7 / 110 : ℝ) ^ 2 * u := by
    nlinarith [mul_le_mul_of_nonneg_right hsq hu₀,
      mul_le_mul_of_nonneg_left hsq (by norm_num : 0 ≤ (7 / 110 : ℝ))]
  have hexp : Real.exp u - 1 ≤ (31 / 30) * u := by nlinarith
  have hroot : ω = Real.exp u := by
    change ω = Real.exp (Real.log 2 / n)
    rw [← log_dyadic_root (by omega : 0 < n) hω, Real.exp_log (by linarith)]
  calc
    (n : ℝ) * (ω - 1) = (n : ℝ) * (Real.exp u - 1) := by rw [hroot]
    _ ≤ (n : ℝ) * ((31 / 30) * u) := mul_le_mul_of_nonneg_left hexp hnpos.le
    _ = _ := by dsimp [u]; field_simp

/-- For length at least eleven, the dyadic upper bound is strictly below Legendre's error threshold. -/
theorem dyadic_gap_below_legendre_threshold {n : ℕ} (hn : 11 ≤ n) {ω : ℝ} (hw : 1 < ω)
    (hω : ω ^ n = 2) :
    2 * (ω - 1) ^ 2 / (3 * Real.log 2) < 1 / (2 * (n : ℝ) ^ 2) := by
  have hn' : (11 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2upper : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlog2sq : Real.log 2 ^ 2 < (7 / 10) * Real.log 2 := by
    simpa [pow_two] using mul_lt_mul_of_pos_right hlog2upper hlog2
  have hbound : ((n : ℝ) * (ω - 1)) ^ 2 ≤ ((31 / 30) * Real.log 2) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hnpos.le (sub_nonneg.mpr hw.le)) (dyadic_root_deviation hn hw hω) 2
  rw [mul_pow, mul_pow] at hbound
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

/-- The mean of a centered low-span coprime closed word of length at least eleven lies in the upper Legendre interval. -/
theorem affineWord_low_span_mean_gap {x : ℕ} {w : List ℕ} (hlen : 11 ≤ w.length)
    (hx : 0 < x) (hword : AffineWord w x x) (hcop : Nat.Coprime w.sum w.length)
    (hcenter : ∀ i < w.length, i * w.sum ≤ w.length * (w.take i).sum)
    (hspan : ∀ i < w.length, w.length * (w.take i).sum < i * w.sum + (2 * w.length - 1)) :
    0 < (w.sum : ℝ) / w.length - Real.log 3 / Real.log 2 ∧
      (w.sum : ℝ) / w.length - Real.log 3 / Real.log 2 < 1 / (2 * (w.length : ℝ) ^ 2) := by
  have hn : 0 < w.length := by omega
  let ω : ℝ := (2 : ℝ) ^ (w.length : ℝ)⁻¹
  have hw : 1 < ω := Real.one_lt_rpow (by norm_num) (by positivity)
  have hω : ω ^ w.length = 2 := by
    dsimp only [ω]
    rw [← Real.rpow_mul_natCast (by norm_num), inv_mul_cancel₀ (by positivity), Real.rpow_one]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, w.length = k + 2 := ⟨w.length - 2, by omega⟩
  obtain ⟨hpos, hup⟩ := affineWord_low_span_gap hk hx hword (by simpa [hk] using hcop) hcenter hspan hw hω
  obtain ⟨hmean, hmean_lt⟩ := mean_gap_of_dyadic_gap hn hw hω hpos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨hmean, lt_trans (lt_of_lt_of_le hmean_lt (div_le_div_of_nonneg_right hup (by positivity)))
    (dyadic_gap_below_legendre_threshold hlen hw hω)⟩

/-- The reduced mean clock is an upper continued-fraction convergent to `log 3 / log 2`. -/
theorem affineWord_low_span_mean_convergent {x : ℕ} {w : List ℕ} (hlen : 11 ≤ w.length)
    (hx : 0 < x) (hword : AffineWord w x x) (hcop : Nat.Coprime w.sum w.length)
    (hcenter : ∀ i < w.length, i * w.sum ≤ w.length * (w.take i).sum)
    (hspan : ∀ i < w.length, w.length * (w.take i).sum < i * w.sum + (2 * w.length - 1)) :
    Real.log 3 / Real.log 2 < (w.sum : ℝ) / w.length ∧
      ∃ j, (GenContFract.of (Real.log 3 / Real.log 2)).convs j =
        (((w.sum : ℚ) / (w.length : ℚ) : ℚ) : ℝ) := by
  obtain ⟨hpos, hsmall⟩ := affineWord_low_span_mean_gap hlen hx hword hcop hcenter hspan
  let q : ℚ := (w.sum : ℚ) / w.length
  have hden : q.den = w.length := by
    have hc : 0 < (w.length : ℤ) := by exact_mod_cast (show 0 < w.length by omega)
    have hd := Rat.den_div_eq_of_coprime (a := (w.sum : ℤ)) (b := (w.length : ℤ)) hc
      (by simpa only [Int.natAbs_natCast] using hcop)
    exact Int.natCast_inj.mp (by simpa only [q, Int.cast_natCast] using hd)
  have hq : (q : ℝ) = (w.sum : ℝ) / w.length := by
    simp only [q, Rat.cast_div, Rat.cast_natCast]
  have habs : |Real.log 3 / Real.log 2 - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) := by
    rw [hden, hq, abs_of_neg (by linarith)]
    linarith
  exact ⟨by linarith, Real.exists_convs_eq_rat habs⟩

#print axioms transport_calibration
#print axioms low_span_weighted_gap
#print axioms low_span_gap
#print axioms affineWord_low_span_gap
#print axioms mean_gap_of_dyadic_gap
#print axioms dyadic_gap_below_legendre_threshold
#print axioms affineWord_low_span_mean_gap
#print axioms affineWord_low_span_mean_convergent

end CollatzConjecture.RankGap
