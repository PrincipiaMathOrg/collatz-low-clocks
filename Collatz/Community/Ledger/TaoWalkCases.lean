import Mathlib
import Collatz.Community.Ledger.TaoWalk

/-! # Tao §7, Prop 7.8 Cases 1–2 for the paired walk

Built on `TaoWalk` (the Pascal law, `Ex`, `Qrec`, the comparison principle).
* `case_white`, `decay_of_monotone`: Case 1 and the induction skeleton.
* `Srec`: the walk stopped on leaving a region; comparison, linearity.
* `tail_dom`, `Ex_Hpot`, `exit_mgf`: an exact exit-time bound `E a^τ ≤ ρ(z)^{-1} z^{-d}`
  (`ρ(z) = z²/(2-z)²`, `a ρ(z) ≤ 1`), valid despite overshoot.
* `Ex_tail`, `overshoot`: `P(exit more than R above the level) ≤ (R+1) 2^{-R}`.
* `stopped_gain`, `ratio_bound`, `tao_case12`: Tao's (7.41) in Cases 1 and 2. -/
namespace CollatzConjecture.TaoWalk
open Real

/-! ### Tao's `Q_m` induction (Proposition 7.8 skeleton) -/

/-- One step with the white-test weight: `w x y b = e^{-λ}` if `b = 3` and `(x+1, y+3)` is white. -/
noncomputable def wt (W : ℤ → ℤ → Prop) (lam : ℝ) (x y : ℤ) (b : ℕ) : ℝ := by
  classical exact if b = 3 ∧ W (x + 1) (y + 3) then exp (-lam) else 1

lemma wt_nonneg (W : ℤ → ℤ → Prop) (lam : ℝ) (x y : ℤ) (b : ℕ) : 0 ≤ wt W lam x y b := by
  unfold wt; split_ifs <;> positivity

lemma wt_le_one (W : ℤ → ℤ → Prop) {lam : ℝ} (hlam : 0 ≤ lam) (x y : ℤ) (b : ℕ) :
    wt W lam x y b ≤ 1 := by
  unfold wt; split_ifs
  · exact exp_le_one_iff.mpr (by linarith)
  · exact le_refl _

/-- `E w = 1 - (1 - e^{-λ})/4` when the test point is white. -/
lemma Ex_wt_white (W : ℤ → ℤ → Prop) (lam : ℝ) {x y : ℤ} (hW : W (x + 1) (y + 3)) :
    Ex (wt W lam x y) = 1 - (1 - exp (-lam)) / 4 := by
  classical
  have : wt W lam x y = fun b => 1 - (1 - exp (-lam)) * (if b = 3 then 1 else 0) := by
    funext b; unfold wt; by_cases hb : b = 3 <;> simp [hb, hW]
  rw [this]; unfold Ex
  have hs : Summable fun b => pas b * (if b = 3 then (1:ℝ) else 0) :=
    summable_mul (C := 1) (fun b => by split_ifs <;> simp)
  rw [show (fun b => pas b * (1 - (1 - exp (-lam)) * (if b = 3 then (1:ℝ) else 0))) =
      fun b => pas b - (1 - exp (-lam)) * (pas b * (if b = 3 then 1 else 0)) by
        funext b; ring,
    Summable.tsum_sub summable_pas (hs.mul_left _), tsum_pas, tsum_mul_left]
  rw [tsum_eq_single 3 (fun b hb => by simp [hb]), pas_three]; simp; ring

/-- **Case 1** (white test point). If every value one step later is `≤ B`, then
`Q ≤ (1 - (1-e^{-λ})/4) B`. -/
lemma case_white (W : ℤ → ℤ → Prop) {lam : ℝ} (hlam : 0 ≤ lam) {g : ℤ → ℤ → ℝ}
    (hg0 : ∀ x y, 0 ≤ g x y) (hg1 : ∀ x y, g x y ≤ 1) {k : ℕ} {x y : ℤ}
    (hW : W (x + 1) (y + 3)) {B : ℝ}
    (hB : ∀ x' y', Qrec (wt W lam) g k x' y' ≤ B) :
    Qrec (wt W lam) g (k + 1) x y ≤ (1 - (1 - exp (-lam)) / 4) * B := by
  have hb := Qrec_bounds (wt_nonneg W lam) (wt_le_one W hlam) hg0 hg1
  have hB0 : 0 ≤ B := (hb k 0 0).1.trans (hB 0 0)
  show Ex _ ≤ _
  rw [← Ex_wt_white W lam hW]
  unfold Ex
  rw [← tsum_mul_right]
  have hsw : Summable fun b => pas b * wt W lam x y b := summable_mul (C := 1) (fun b => by
    rw [abs_of_nonneg (wt_nonneg W lam x y b)]; exact wt_le_one W hlam x y b)
  refine Summable.tsum_le_tsum (fun b => ?_) (summable_mul (C := 1) (fun b => ?_))
    (hsw.mul_right B)
  · show pas b * (wt W lam x y b * Qrec (wt W lam) g k (x + 1) (y + b)) ≤
      pas b * wt W lam x y b * B
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hB _ _) (wt_nonneg W lam x y b)) (pas_nonneg b)
  · show |wt W lam x y b * Qrec (wt W lam) g k (x + 1) (y + b)| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (wt_nonneg W lam x y b) (hb _ _ _).1)]
    exact mul_le_one₀ (wt_le_one W hlam x y b) (hb _ _ _).1 (hb _ _ _).2

/-- **The induction of Proposition 7.8.** Let `q m := sup_{x,y} Q(m,x,y)` be bounded by `1`.
If for all `m ≥ m₀` every value satisfies `m^A Q(m,·) ≤ max_{k<m} k^A q k`, then
`m^A q m ≤ max_{k ≤ m₀} k^A` for all `m ≥ 1`, i.e. `Q(m,·) ≤ m₀^A m^{-A}`. -/
theorem decay_of_monotone (q : ℕ → ℝ) (hq0 : ∀ m : ℕ, 0 ≤ q m) (hq1 : ∀ m : ℕ, q m ≤ 1) (A : ℝ)
    (hA : 0 ≤ A) (m₀ : ℕ)
    (hmono : ∀ m : ℕ, m₀ < m → ∀ C, (∀ k : ℕ, 1 ≤ k → k < m → (k : ℝ) ^ A * q k ≤ C) →
      (m : ℝ) ^ A * q m ≤ C) :
    ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ A * q m ≤ (m₀ : ℝ) ^ A + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h : m ≤ m₀
    · have h1 : (m : ℝ) ^ A ≤ (m₀ : ℝ) ^ A :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) hA
      have := hq1 m; have := hq0 m
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg m) A]
    · exact hmono m (by omega) _ fun k hk hkm => ih k hkm hk

/-- **Optional stopping for the dynamic program.** If `U` dominates `Q` at the stopped states
(including the deadline `k = 0`) and is a supersolution at the unstopped ones, then `Q ≤ U`. -/
theorem Qrec_le_stop {w : ℤ → ℤ → ℕ → ℝ} {g : ℤ → ℤ → ℝ} (hw0 : ∀ x y b, 0 ≤ w x y b)
    (hw1 : ∀ x y b, w x y b ≤ 1) (hg0 : ∀ x y, 0 ≤ g x y) (hg1 : ∀ x y, g x y ≤ 1)
    (stop : ℕ → ℤ → ℤ → Prop) (U : ℕ → ℤ → ℤ → ℝ) (hU0 : ∀ k x y, 0 ≤ U k x y)
    (hUb : ∀ k, ∃ C, ∀ x y, U k x y ≤ C) (hbase : ∀ x y, g x y ≤ U 0 x y)
    (hstopped : ∀ k x y, stop (k + 1) x y → Qrec w g (k + 1) x y ≤ U (k + 1) x y)
    (hstep : ∀ k x y, ¬ stop (k + 1) x y →
      Ex (fun b => w x y b * U k (x + 1) (y + b)) ≤ U (k + 1) x y) :
    ∀ k x y, Qrec w g k x y ≤ U k x y := by
  classical
  intro k
  induction k with
  | zero => intro x y; exact hbase x y
  | succ k ih =>
    intro x y
    by_cases hs : stop (k + 1) x y
    · exact hstopped k x y hs
    obtain ⟨C, hC⟩ := hUb k
    refine le_trans (Ex_mono (C := C + 1) (fun b => ?_) (fun b => ?_) (fun b => ?_))
      (hstep k x y hs)
    · exact mul_le_mul_of_nonneg_left (ih _ _) (hw0 _ _ _)
    · have h := Qrec_bounds hw0 hw1 hg0 hg1 k (x + 1) (y + b)
      have h1 : 0 ≤ w x y b * Qrec w g k (x + 1) (y + b) := mul_nonneg (hw0 _ _ _) h.1
      rw [abs_of_nonneg h1]
      have := mul_le_one₀ (hw1 x y b) h.1 h.2
      have := hU0 k (x + 1) (y + b); have := hC (x + 1) (y + b)
      linarith
    · have h1 : 0 ≤ w x y b * U k (x + 1) (y + b) := mul_nonneg (hw0 _ _ _) (hU0 _ _ _)
      rw [abs_of_nonneg h1]
      calc w x y b * U k (x + 1) (y + b) ≤ 1 * U k (x + 1) (y + b) :=
            mul_le_mul_of_nonneg_right (hw1 _ _ _) (hU0 _ _ _)
        _ ≤ C + 1 := by rw [one_mul]; linarith [hC (x + 1) (y + b)]

/-! ### The stopped dynamic program -/

/-- `Srec stop F k x y = E[F(k - τ, X_τ, Y_τ)]` where `τ` is the first time `≥ 1` the walk is in a
state with `stop`, or `k` if none (the weights are dropped: they are `≤ 1`). -/
noncomputable def Srec (stop : ℤ → ℤ → Prop) (F : ℕ → ℤ → ℤ → ℝ) : ℕ → ℤ → ℤ → ℝ
  | 0, x, y => F 0 x y
  | k + 1, x, y => Ex fun b => by
      classical exact if stop (x + 1) (y + b) then F k (x + 1) (y + b)
        else Srec stop F k (x + 1) (y + b)

section stopped
variable (stop : ℤ → ℤ → Prop)

lemma Srec_bounds {F : ℕ → ℤ → ℤ → ℝ} {C : ℝ} (hF0 : ∀ k x y, 0 ≤ F k x y)
    (hF1 : ∀ k x y, F k x y ≤ C) : ∀ k x y, 0 ≤ Srec stop F k x y ∧ Srec stop F k x y ≤ C := by
  classical
  intro k
  induction k with
  | zero => intro x y; exact ⟨hF0 0 x y, hF1 0 x y⟩
  | succ k ih =>
    intro x y
    simp only [Srec]
    have hb : ∀ b : ℕ, 0 ≤ (if stop (x + 1) (y + b) then F k (x + 1) (y + b)
        else Srec stop F k (x + 1) (y + b)) ∧ (if stop (x + 1) (y + b) then F k (x + 1) (y + b)
        else Srec stop F k (x + 1) (y + b)) ≤ C := fun b => by
      split_ifs
      · exact ⟨hF0 _ _ _, hF1 _ _ _⟩
      · exact ih _ _
    have hC : 0 ≤ C := (hF0 0 0 0).trans (hF1 0 0 0)
    refine ⟨Ex_nonneg fun b => (hb b).1, ?_⟩
    have := Ex_mono (C := C) (fun b => (hb b).2) (fun b => by rw [abs_of_nonneg (hb b).1]; exact (hb b).2)
      (fun b => by rw [abs_of_nonneg hC])
    rwa [Ex_const] at this

/-- Monotonicity of the stopped program in its payoff. -/
lemma Srec_mono {F G : ℕ → ℤ → ℤ → ℝ} {C : ℝ} (hF0 : ∀ k x y, 0 ≤ F k x y)
    (hG1 : ∀ k x y, G k x y ≤ C) (hFG : ∀ k x y, F k x y ≤ G k x y) :
    ∀ k x y, Srec stop F k x y ≤ Srec stop G k x y := by
  classical
  have hG0 : ∀ k x y, 0 ≤ G k x y := fun k x y => (hF0 k x y).trans (hFG k x y)
  have hF1 : ∀ k x y, F k x y ≤ C := fun k x y => (hFG k x y).trans (hG1 k x y)
  have bF := Srec_bounds stop hF0 hF1
  have bG := Srec_bounds stop hG0 hG1
  intro k
  induction k with
  | zero => intro x y; exact hFG 0 x y
  | succ k ih =>
    intro x y
    simp only [Srec]
    refine Ex_mono (C := C) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    · split_ifs
      · exact hFG _ _ _
      · exact ih _ _
    · split_ifs
      · rw [abs_of_nonneg (hF0 _ _ _)]; exact hF1 _ _ _
      · rw [abs_of_nonneg (bF _ _ _).1]; exact (bF _ _ _).2
    · split_ifs
      · rw [abs_of_nonneg (hG0 _ _ _)]; exact hG1 _ _ _
      · rw [abs_of_nonneg (bG _ _ _).1]; exact (bG _ _ _).2

/-- `Q` is bounded by the stopped program of any payoff dominating `Q` at stopped states. -/
theorem Qrec_le_Srec {w : ℤ → ℤ → ℕ → ℝ} {g : ℤ → ℤ → ℝ} (hw0 : ∀ x y b, 0 ≤ w x y b)
    (hw1 : ∀ x y b, w x y b ≤ 1) (hg0 : ∀ x y, 0 ≤ g x y) (hg1 : ∀ x y, g x y ≤ 1)
    {F : ℕ → ℤ → ℤ → ℝ} {C : ℝ} (hF1 : ∀ k x y, F k x y ≤ C)
    (hF : ∀ k x y, Qrec w g k x y ≤ F k x y) :
    ∀ k x y, Qrec w g k x y ≤ Srec stop F k x y := by
  classical
  have hb := Qrec_bounds hw0 hw1 hg0 hg1
  have hF0 : ∀ k x y, 0 ≤ F k x y := fun k x y => (hb k x y).1.trans (hF k x y)
  have bF := Srec_bounds stop hF0 hF1
  intro k
  induction k with
  | zero => intro x y; exact hF 0 x y
  | succ k ih =>
    intro x y
    simp only [Qrec, Srec]
    refine Ex_mono (C := max C 1) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    · calc w x y b * Qrec w g k (x + 1) (y + b) ≤ 1 * Qrec w g k (x + 1) (y + b) :=
            mul_le_mul_of_nonneg_right (hw1 _ _ _) (hb _ _ _).1
        _ ≤ _ := by
          rw [one_mul]; split_ifs
          · exact hF _ _ _
          · exact ih _ _
    · rw [abs_of_nonneg (mul_nonneg (hw0 _ _ _) (hb _ _ _).1)]
      exact (mul_le_one₀ (hw1 _ _ _) (hb _ _ _).1 (hb _ _ _).2).trans (le_max_right _ _)
    · split_ifs
      · rw [abs_of_nonneg (hF0 _ _ _)]; exact (hF1 _ _ _).trans (le_max_left _ _)
      · rw [abs_of_nonneg (bF _ _ _).1]; exact (bF _ _ _).2.trans (le_max_left _ _)

/-- Comparison for the stopped program: a supersolution at unstopped states dominating `F` at
stopped ones (and at the deadline) dominates `Srec`. -/
theorem Srec_le {F : ℕ → ℤ → ℤ → ℝ} {C : ℝ} (hF0 : ∀ k x y, 0 ≤ F k x y)
    (hF1 : ∀ k x y, F k x y ≤ C) (U : ℕ → ℤ → ℤ → ℝ) (hU0 : ∀ k x y, 0 ≤ U k x y)
    (hUb : ∀ k, ∃ D, ∀ x y, U k x y ≤ D) (hbase : ∀ x y, F 0 x y ≤ U 0 x y)
    (hstopU : ∀ k x y, stop x y → F k x y ≤ U k x y)
    (hstep : ∀ k x y, Ex (fun b => U k (x + 1) (y + b)) ≤ U (k + 1) x y) :
    ∀ k x y, Srec stop F k x y ≤ U k x y := by
  classical
  have bF := Srec_bounds stop hF0 hF1
  intro k
  induction k with
  | zero => intro x y; exact hbase x y
  | succ k ih =>
    intro x y
    obtain ⟨D, hD⟩ := hUb k
    refine le_trans ?_ (hstep k x y)
    simp only [Srec]
    refine Ex_mono (C := max C D + 1) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    · split_ifs with h
      · exact hstopU _ _ _ h
      · exact ih _ _
    · split_ifs
      · rw [abs_of_nonneg (hF0 _ _ _)]; linarith [hF1 k (x + 1) (y + b), le_max_left C D]
      · rw [abs_of_nonneg (bF _ _ _).1]; linarith [(bF k (x + 1) (y + b)).2, le_max_left C D]
    · rw [abs_of_nonneg (hU0 _ _ _)]; linarith [hD (x + 1) (y + b), le_max_right C D]

/-- Comparison for the stopped program, needing the supersolution property only at unstopped
states; the conclusion holds at unstopped starting states. -/
theorem Srec_le' {F : ℕ → ℤ → ℤ → ℝ} {C : ℝ} (hF0 : ∀ k x y, 0 ≤ F k x y)
    (hF1 : ∀ k x y, F k x y ≤ C) (U : ℕ → ℤ → ℤ → ℝ) (hU0 : ∀ k x y, 0 ≤ U k x y)
    (hUb : ∀ k, ∃ D, ∀ x y, U k x y ≤ D) (hbase : ∀ x y, F 0 x y ≤ U 0 x y)
    (hstopU : ∀ k x y, stop x y → F k x y ≤ U k x y)
    (hstep : ∀ k x y, ¬ stop x y → Ex (fun b => U k (x + 1) (y + b)) ≤ U (k + 1) x y) :
    ∀ k x y, ¬ stop x y → Srec stop F k x y ≤ U k x y := by
  classical
  have bF := Srec_bounds stop hF0 hF1
  intro k
  induction k with
  | zero => intro x y _; exact hbase x y
  | succ k ih =>
    intro x y hxy
    obtain ⟨D, hD⟩ := hUb k
    refine le_trans ?_ (hstep k x y hxy)
    simp only [Srec]
    refine Ex_mono (C := max C D + 1) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    · split_ifs with h
      · exact hstopU _ _ _ h
      · exact ih _ _ h
    · split_ifs
      · rw [abs_of_nonneg (hF0 _ _ _)]; linarith [hF1 k (x + 1) (y + b), le_max_left C D]
      · rw [abs_of_nonneg (bF _ _ _).1]; linarith [(bF k (x + 1) (y + b)).2, le_max_left C D]
    · rw [abs_of_nonneg (hU0 _ _ _)]; linarith [hD (x + 1) (y + b), le_max_right C D]


/-- Tail of the Pascal generating function: `∑_{b>d} P(b) z^b`. -/
lemma hasSum_pas_tail {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 2) (d : ℕ) :
    HasSum (fun j : ℕ => pas (j + (d + 1)) * z ^ (j + (d + 1)))
      ((z / 2) ^ (d + 1) * ((z / 2) / (1 - z / 2) ^ 2 + d / (1 - z / 2))) := by
  have hr0 : 0 ≤ z / 2 := by positivity
  have hr1 : z / 2 < 1 := by linarith
  have hn : ‖z / 2‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have A := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have B := hasSum_geometric_of_lt_one hr0 hr1
  have := (A.add (B.mul_left (d : ℝ))).mul_left ((z / 2) ^ (d + 1))
  convert this using 1
  swap; · ring
  funext j; unfold pas
  rw [show j + (d + 1) - 1 = j + d by omega]; push_cast
  rw [show (z / 2) ^ (d + 1) * (j * (z / 2) ^ j + d * (z / 2) ^ j) =
    (j + d) * (z / 2) ^ (j + (d + 1)) by ring, div_pow, div_pow, one_pow]
  ring

/-- **Overshoot domination.** `z^d P(b > d) ≤ ρ(z)^{-1} E[z^b; b > d]` for `0 < z ≤ 1`. -/
lemma tail_dom {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) (d : ℕ) :
    z ^ d * ∑' j : ℕ, pas (j + (d + 1)) ≤
      (2 - z) ^ 2 / z ^ 2 * ∑' j : ℕ, pas (j + (d + 1)) * z ^ (j + (d + 1)) := by
  have e1 := (hasSum_pas_tail (z := 1) (by norm_num) (by norm_num) d)
  simp only [one_pow, mul_one] at e1
  rw [e1.tsum_eq, (hasSum_pas_tail h0.le (by linarith) d).tsum_eq]
  have h2 : 0 < 2 - z := by linarith
  rw [div_pow, div_pow, one_pow]
  field_simp
  have hz : z ^ (d + 1) = z ^ d * z := pow_succ z d
  rw [hz]
  have hzd : (0:ℝ) ≤ z ^ d * z := by positivity
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [mul_nonneg (mul_nonneg hzd hd) (sub_nonneg.mpr h1)]

/-- The exit potential `H(d) = ρ(z)^{-1} z^{-d}` for `d ≥ 0` and `1` above the level. -/
noncomputable def Hpot (z : ℝ) (d : ℤ) : ℝ :=
  if 0 ≤ d then (2 - z) ^ 2 / z ^ 2 * z ^ (-d) else 1

lemma one_le_Hpot {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) (d : ℤ) : 1 ≤ Hpot z d := by
  unfold Hpot; split_ifs with hd
  · have e1 : 1 ≤ (2 - z) ^ 2 / z ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have e2 : 1 ≤ z ^ (-d) := one_le_zpow_of_nonpos₀ h0 h1 (by omega)
    nlinarith
  · exact le_rfl

/-- **One step of the exit potential** (uses the overshoot domination `tail_dom`). -/
lemma Ex_Hpot {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) (n : ℕ) :
    Ex (fun b : ℕ => Hpot z ((n : ℤ) - b)) ≤ z ^ (-(n : ℤ)) := by
  have h2z : 0 < 2 - z := by linarith
  have hρ : 0 < (2 - z) ^ 2 / z ^ 2 := by positivity
  have hb : ∀ b : ℕ, |Hpot z ((n : ℤ) - b)| ≤ (2 - z) ^ 2 / z ^ 2 * z ^ (-(n : ℤ)) := by
    intro b
    rw [abs_of_nonneg ((zero_le_one).trans (one_le_Hpot h0 h1 _))]
    unfold Hpot; split_ifs
    · exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ h0 h1 (by omega)) hρ.le
    · have := one_le_Hpot h0 h1 (n : ℤ); unfold Hpot at this; rw [if_pos (by omega)] at this
      exact this
  have hs := summable_mul hb
  unfold Ex
  rw [← hs.sum_add_tsum_nat_add (n + 1)]
  have hfin : ∀ b ∈ Finset.range (n + 1), pas b * Hpot z ((n : ℤ) - b) =
      (2 - z) ^ 2 / z ^ 2 * z ^ (-(n : ℤ)) * (pas b * z ^ b) := by
    intro b hb'
    rw [Finset.mem_range] at hb'
    unfold Hpot; rw [if_pos (by omega)]
    rw [show -((n : ℤ) - b) = -(n : ℤ) + (b : ℤ) by ring, zpow_add₀ h0.ne', zpow_natCast]; ring
  have htail : ∀ j : ℕ, pas (j + (n + 1)) * Hpot z ((n : ℤ) - ((j + (n + 1) : ℕ) : ℤ)) =
      pas (j + (n + 1)) := by
    intro j; unfold Hpot; rw [if_neg (by push_cast; omega), mul_one]
  rw [Finset.sum_congr rfl hfin, ← Finset.mul_sum, tsum_congr htail]
  have hsz := (hasSum_pas_mgf h0.le (by linarith))
  have hsplit := hsz.summable.sum_add_tsum_nat_add (n + 1)
  rw [hsz.tsum_eq] at hsplit
  have hdom := tail_dom h0 h1 n
  have hzn : z ^ (-(n : ℤ)) * z ^ n = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ h0.ne')]
  have hznp : 0 < z ^ (-(n : ℤ)) := zpow_pos h0 _
  -- tail ≤ ρ^{-1} z^{-n} E[z^b; b > n]
  have htail' : ∑' j : ℕ, pas (j + (n + 1)) ≤ (2 - z) ^ 2 / z ^ 2 * z ^ (-(n : ℤ)) *
      ∑' j : ℕ, pas (j + (n + 1)) * z ^ (j + (n + 1)) := by
    have := mul_le_mul_of_nonneg_left hdom hznp.le
    rw [← mul_assoc, mul_comm (z ^ (-(n : ℤ))) (z ^ n), mul_comm (z ^ n), hzn, one_mul] at this
    linarith
  calc _ ≤ (2 - z) ^ 2 / z ^ 2 * z ^ (-(n : ℤ)) * ∑ b ∈ Finset.range (n + 1), pas b * z ^ b +
        (2 - z) ^ 2 / z ^ 2 * z ^ (-(n : ℤ)) *
          ∑' j : ℕ, pas (j + (n + 1)) * z ^ (j + (n + 1)) := by linarith
    _ = (2 - z) ^ 2 / z ^ 2 * z ^ (-(n : ℤ)) * (z ^ 2 / (2 - z) ^ 2) := by rw [← mul_add, hsplit]
    _ = _ := by
      have : (2 - z) ≠ 0 := by linarith
      field_simp

/-- **Exit-time bound.** If unstopped states lie at or below level `L`, then for `a ≥ 1` with
`a ρ(z) ≤ 1`: `E[a^{-(k-τ)}] ≤ a^{-k} ρ(z)^{-1} z^{-(L-y)}`, i.e. `E a^τ ≤ ρ^{-1} z^{-(L-y)}`. -/
theorem exit_mgf {L : ℤ} (hL : ∀ x y, ¬ stop x y → y ≤ L) {z a : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1)
    (ha : 1 ≤ a) (haz : a * (z ^ 2 / (2 - z) ^ 2) ≤ 1) :
    ∀ k x y, ¬ stop x y →
      Srec stop (fun k _ _ => (a ^ k)⁻¹) k x y ≤ min 1 ((a ^ k)⁻¹ * Hpot z (L - y)) := by
  have ha0 : 0 < a := by linarith
  have hH := one_le_Hpot hz0 hz1
  have hak : ∀ k : ℕ, (a ^ k)⁻¹ ≤ 1 := fun k => inv_le_one_of_one_le₀ (one_le_pow₀ ha)
  refine Srec_le' stop (C := 1) (fun k _ _ => by positivity) (fun k _ _ => hak k) _
    (fun k x y => le_min zero_le_one (mul_nonneg (by positivity) (by linarith [hH (L - y)])))
    (fun k => ⟨1, fun _ _ => min_le_left _ _⟩)
    (fun x y => by simp only [pow_zero, inv_one, one_mul]; exact le_min le_rfl (hH _))
    (fun k x y _ => le_min (hak k) (le_mul_of_one_le_right (by positivity) (hH _))) ?_
  intro k x y hxy
  have hy := hL x y hxy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, L - y = n := ⟨(L - y).toNat, by omega⟩
  have hHn : 0 ≤ Hpot z (L - y) := by linarith [hH (L - y)]
  apply le_min
  · refine Ex_le_const (fun b => min_le_left _ _) (fun b => ?_)
    rw [abs_of_nonneg (le_min zero_le_one (mul_nonneg (by positivity) (by linarith [hH (L - (y + b))])))]
    linarith [min_le_left (1:ℝ) ((a ^ k)⁻¹ * Hpot z (L - (y + b)))]
  · calc _ ≤ Ex (fun b : ℕ => (a ^ k)⁻¹ * Hpot z ((n : ℤ) - b)) := by
          refine Ex_mono (C := (a ^ k)⁻¹ * ((2 - z) ^ 2 / z ^ 2 * z ^ (-(n : ℤ))) + 1)
            (fun b => ?_) (fun b => ?_) (fun b => ?_)
          · refine (min_le_right _ _).trans (le_of_eq ?_)
            rw [show L - (y + b) = (n : ℤ) - b by omega]
          · rw [abs_of_nonneg (le_min zero_le_one (mul_nonneg (by positivity)
              (by linarith [hH (L - (y + b))])))]
            have : (0:ℝ) ≤ (a ^ k)⁻¹ * ((2 - z) ^ 2 / z ^ 2 * z ^ (-(n : ℤ))) := by
              have : 0 < 2 - z := by linarith
              positivity
            linarith [min_le_left (1:ℝ) ((a ^ k)⁻¹ * Hpot z (L - (y + b)))]
          · rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith [hH ((n : ℤ) - b)]))]
            have hb' : Hpot z ((n : ℤ) - b) ≤ (2 - z) ^ 2 / z ^ 2 * z ^ (-(n : ℤ)) := by
              unfold Hpot; split_ifs
              · exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hz0 hz1 (by omega))
                  (by have : 0 < 2 - z := by linarith
                      positivity)
              · have := hH (n : ℤ); unfold Hpot at this; rw [if_pos (by omega)] at this
                exact this
            have := mul_le_mul_of_nonneg_left hb' (inv_nonneg.mpr (pow_nonneg ha0.le k))
            linarith
      _ = (a ^ k)⁻¹ * Ex (fun b : ℕ => Hpot z ((n : ℤ) - b)) := by
          unfold Ex; rw [← tsum_mul_left]; congr 1; funext b; ring
      _ ≤ (a ^ k)⁻¹ * z ^ (-(n : ℤ)) :=
          mul_le_mul_of_nonneg_left (Ex_Hpot hz0 hz1 n) (by positivity)
      _ ≤ _ := by
          rw [hn]; unfold Hpot; rw [if_pos (by omega), pow_succ, mul_inv]
          have hρ : 0 < z ^ 2 / (2 - z) ^ 2 := by
            have : 0 < 2 - z := by linarith
            positivity
          have h1 : 1 ≤ a⁻¹ * ((2 - z) ^ 2 / z ^ 2) := by
            have e : a⁻¹ * ((2 - z) ^ 2 / z ^ 2) = 1 / (a * (z ^ 2 / (2 - z) ^ 2)) := by
              field_simp
            rw [e, le_div_iff₀ (by positivity)]; linarith
          have := zpow_pos hz0 (-(n : ℤ))
          have := inv_pos.mpr (pow_pos ha0 k)
          nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg this.le (zpow_pos hz0 (-(n:ℤ))).le)]

/-- Pascal tail: `P(b > t) = (t+1) 2^{-t}`. -/
lemma Ex_tail (t : ℕ) : Ex (fun b => if t < b then (1:ℝ) else 0) = (t + 1) * (1 / 2) ^ t := by
  classical
  have hs : Summable fun b => pas b * (if t < b then (1:ℝ) else 0) :=
    summable_mul (C := 1) (fun b => by split_ifs <;> simp)
  unfold Ex
  rw [← hs.sum_add_tsum_nat_add (t + 1)]
  rw [Finset.sum_eq_zero (fun b hb => by
    rw [Finset.mem_range] at hb; rw [if_neg (by omega), mul_zero])]
  have e := hasSum_pas_tail (z := 1) (by norm_num) (by norm_num) t
  simp only [one_pow, mul_one] at e
  rw [zero_add, tsum_congr (fun j => by rw [if_pos (by omega), mul_one]), e.tsum_eq]
  rw [pow_succ]; ring

/-- **Overshoot bound.** If unstopped states lie at or below level `L`, the walk is stopped
above `L + R` with probability at most `(R+1) 2^{-R}`. -/
theorem overshoot {L : ℤ} (hL : ∀ x y, ¬ stop x y → y ≤ L) (R : ℕ) :
    ∀ k x y, ¬ stop x y →
      Srec stop (fun _ _ y => by classical exact if L + R < y then (1:ℝ) else 0) k x y ≤
        (R + 1) * (1 / 2) ^ R := by
  classical
  have hU0 : (0:ℝ) ≤ (R + 1) * (1 / 2) ^ R := by positivity
  have hU1 : (R + 1) * (1 / 2 : ℝ) ^ R ≤ 1 := by
    have : ((R : ℝ) + 1) ≤ 2 ^ R := by
      have := Nat.lt_two_pow_self (n := R); exact_mod_cast this
    rw [one_div_pow, mul_one_div, div_le_one (by positivity)]; exact this
  let U : ℕ → ℤ → ℤ → ℝ := fun _ x y =>
    if stop x y then (if L + R < y then 1 else 0) else (R + 1) * (1 / 2) ^ R
  have key := Srec_le' stop (C := 1) (F := fun _ _ y => if L + R < y then (1:ℝ) else 0)
    (fun k x y => by split_ifs <;> norm_num)
    (fun k x y => by split_ifs <;> norm_num) U
    (fun k x y => by dsimp only [U]; split_ifs <;> first | exact hU0 | norm_num)
    (fun k => ⟨1, fun x y => by dsimp only [U]; split_ifs <;> first | exact hU1 | norm_num⟩)
    (fun x y => by
      dsimp only [U]
      by_cases h1 : stop x y
      · rw [if_pos h1]
      · rw [if_neg h1, if_neg (by have := hL x y h1; omega)]; exact hU0)
    (fun k x y h => by dsimp only [U]; rw [if_pos h]) ?_
  · intro k x y hxy
    have := key k x y hxy
    dsimp only [U] at this; rwa [if_neg hxy] at this
  intro k x y hxy
  have hy := hL x y hxy
  obtain ⟨d, hd⟩ : ∃ d : ℕ, L - y = d := ⟨(L - y).toNat, by omega⟩
  have hle : ∀ b : ℕ, U k (x + 1) (y + b) ≤ (if d + R < b then (1:ℝ) else 0) +
      (R + 1) * (1 / 2) ^ R * (1 - if d < b then (1:ℝ) else 0) := by
    intro b
    dsimp only [U]
    by_cases hs : stop (x + 1) (y + b)
    · rw [if_pos hs]
      split_ifs <;> first | omega | nlinarith
    · rw [if_neg hs]
      have := hL _ _ hs
      rw [if_neg (by omega : ¬ (d + R < b)), if_neg (by omega : ¬ (d < b))]; simp
  have hb1 : ∀ b : ℕ, |U k (x + 1) (y + b)| ≤ 2 := fun b => by
    dsimp only [U]; rw [abs_le]; split_ifs <;> constructor <;> linarith
  have hb2 : ∀ b : ℕ, |(if d + R < b then (1:ℝ) else 0) +
      (R + 1) * (1 / 2) ^ R * (1 - if d < b then (1:ℝ) else 0)| ≤ 2 := fun b => by
    rw [abs_le]; split_ifs <;> constructor <;> nlinarith
  refine (Ex_mono (C := 2) hle hb1 hb2).trans ?_
  -- linearity of `Ex`
  have hsA : Summable fun b => pas b * (if d + R < b then (1:ℝ) else 0) :=
    summable_mul (C := 1) (fun b => by split_ifs <;> simp)
  have hsB : Summable fun b => pas b * (if d < b then (1:ℝ) else 0) :=
    summable_mul (C := 1) (fun b => by split_ifs <;> simp)
  have hlin : Ex (fun b : ℕ => (if d + R < b then (1:ℝ) else 0) +
      (R + 1) * (1 / 2) ^ R * (1 - if d < b then (1:ℝ) else 0)) =
      Ex (fun b => if d + R < b then (1:ℝ) else 0) + (R + 1) * (1 / 2) ^ R *
        (1 - Ex (fun b => if d < b then (1:ℝ) else 0)) := by
    unfold Ex
    rw [show (fun b : ℕ => pas b * ((if d + R < b then (1:ℝ) else 0) +
      (R + 1) * (1 / 2) ^ R * (1 - if d < b then (1:ℝ) else 0))) =
      fun b => pas b * (if d + R < b then (1:ℝ) else 0) + ((R + 1) * (1 / 2) ^ R * pas b -
        (R + 1) * (1 / 2) ^ R * (pas b * (if d < b then (1:ℝ) else 0))) by funext b; ring]
    rw [hsA.tsum_add ((summable_pas.mul_left _).sub (hsB.mul_left _)),
      (summable_pas.mul_left _).tsum_sub (hsB.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_pas]; ring
  rw [hlin, Ex_tail, Ex_tail]
  dsimp only [U]; rw [if_neg hxy]
  -- (d+R+1) 2^{-(d+R)} ≤ (R+1) 2^{-R} (d+1) 2^{-d}
  have key2 : ((d + R : ℕ) + 1 : ℝ) * (1 / 2) ^ (d + R) ≤
      (R + 1) * (1 / 2) ^ R * ((d + 1) * (1 / 2) ^ d) := by
    rw [pow_add]; push_cast
    have : (0:ℝ) < (1 / 2) ^ d * (1 / 2) ^ R := by positivity
    have hdR : (d : ℝ) + R + 1 ≤ (R + 1) * (d + 1) := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) R); nlinarith
    nlinarith
  push_cast at key2 ⊢
  nlinarith

lemma Ex_lin {f g : ℕ → ℝ} {C : ℝ} (hf : ∀ b, |f b| ≤ C) (hg : ∀ b, |g b| ≤ C) (α β : ℝ) :
    Ex (fun b => α * f b + β * g b) = α * Ex f + β * Ex g := by
  unfold Ex
  rw [show (fun b => pas b * (α * f b + β * g b)) =
    fun b => α * (pas b * f b) + β * (pas b * g b) by funext b; ring,
    ((summable_mul hf).mul_left α).tsum_add ((summable_mul hg).mul_left β),
    tsum_mul_left, tsum_mul_left]

lemma Srec_abs {F : ℕ → ℤ → ℤ → ℝ} {C : ℝ} (hF : ∀ k x y, |F k x y| ≤ C) :
    ∀ k x y, |Srec stop F k x y| ≤ C := by
  classical
  intro k
  induction k with
  | zero => intro x y; exact hF 0 x y
  | succ k ih =>
    intro x y
    simp only [Srec]
    have hb : ∀ b : ℕ, |(if stop (x + 1) (y + b) then F k (x + 1) (y + b)
        else Srec stop F k (x + 1) (y + b))| ≤ C := fun b => by split_ifs; exacts [hF _ _ _, ih _ _]
    have hC : 0 ≤ C := (abs_nonneg _).trans (hF 0 0 0)
    rw [abs_le]; constructor
    · have := Ex_mono (C := C) (f := fun _ => -C) (fun b => (abs_le.mp (hb b)).1)
        (fun b => by rw [abs_neg, abs_of_nonneg hC]) hb
      rwa [Ex_const] at this
    · have := Ex_mono (C := C) (g := fun _ => C) (fun b => (abs_le.mp (hb b)).2) hb
        (fun b => by rw [abs_of_nonneg hC])
      rwa [Ex_const] at this

/-- `Srec` is linear in the payoff. -/
lemma Srec_lin {F G : ℕ → ℤ → ℤ → ℝ} {C : ℝ} (hF : ∀ k x y, |F k x y| ≤ C)
    (hG : ∀ k x y, |G k x y| ≤ C) (α β : ℝ) :
    ∀ k x y, Srec stop (fun k x y => α * F k x y + β * G k x y) k x y =
      α * Srec stop F k x y + β * Srec stop G k x y := by
  classical
  intro k
  induction k with
  | zero => intro x y; rfl
  | succ k ih =>
    intro x y
    simp only [Srec]
    have hF' := Srec_abs stop hF k
    have hG' := Srec_abs stop hG k
    rw [← Ex_lin (C := C) (fun b => by split_ifs; exacts [hF _ _ _, hF' _ _])
      (fun b => by split_ifs; exacts [hG _ _ _, hG' _ _])]
    congr 1; funext b; split_ifs
    · rfl
    · exact ih _ _

lemma Srec_const (c : ℝ) : ∀ k x y, Srec stop (fun _ _ _ => c) k x y = c := by
  classical
  intro k
  induction k with
  | zero => intro x y; rfl
  | succ k ih =>
    intro x y; simp only [Srec]
    rw [show (fun b : ℕ => if stop (x + 1) (y + b) then c else Srec stop (fun _ _ _ => c) k (x + 1) (y + b))
      = fun _ => c by funext b; split_ifs; rfl; exact ih _ _, Ex_const]

/-- Monotonicity of `Srec` from an unstopped state, needing the comparison only at unstopped
states at the horizon and at stopped states one step after an unstopped state. -/
lemma Srec_mono' {F G : ℕ → ℤ → ℤ → ℝ} {C : ℝ} (hF : ∀ k x y, |F k x y| ≤ C)
    (hG : ∀ k x y, |G k x y| ≤ C) (h0 : ∀ x y, ¬ stop x y → F 0 x y ≤ G 0 x y)
    (K : ℕ) (hs : ∀ k < K, ∀ x y (b : ℕ), ¬ stop x y → stop (x + 1) (y + b) →
      F k (x + 1) (y + b) ≤ G k (x + 1) (y + b)) :
    ∀ k ≤ K, ∀ x y, ¬ stop x y → Srec stop F k x y ≤ Srec stop G k x y := by
  classical
  intro k
  induction k with
  | zero => intro _ x y h; exact h0 x y h
  | succ k ih =>
    intro hk x y hxy; simp only [Srec]
    have hF' := Srec_abs stop hF k
    have hG' := Srec_abs stop hG k
    refine Ex_mono (C := C) (fun b => ?_) (fun b => by split_ifs; exacts [hF _ _ _, hF' _ _])
      (fun b => by split_ifs; exacts [hG _ _ _, hG' _ _])
    split_ifs with h
    · exact hs k (by omega) _ _ _ hxy h
    · exact ih (by omega) _ _ h

/-- **Gain on exiting a triangle (Tao, Case 2, one-step DP form).** Unstopped states lie at or
below level `L`. If at a stopped state the payoff `F` is at most
`β (a^{K+1-k} - γ)` (a gain `γ`, e.g. from a white exit point) unless the state is more
than `R` above `L`, then from an unstopped state at depth `d = L - y`,
`Srec F K ≤ β (a H(d) - γ (1 - (R+1) 2^{-R}))`, where `H(d) = ρ(z)^{-1} z^{-d}`. -/
theorem stopped_gain {L : ℤ} (hL : ∀ x y, ¬ stop x y → y ≤ L) (R : ℕ) {z a : ℝ} (hz0 : 0 < z)
    (hz1 : z ≤ 1) (ha : 1 ≤ a) (haz : a * (z ^ 2 / (2 - z) ^ 2) ≤ 1) (K : ℕ) {β γ C : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {F : ℕ → ℤ → ℤ → ℝ} (hFC : ∀ k x y, |F k x y| ≤ C)
    (hF0 : ∀ x y, ¬ stop x y →
      F 0 x y ≤ β * (a ^ (K + 1) - γ + γ * (if L + R < y then 1 else 0)))
    (hFs : ∀ k < K, ∀ x y (b : ℕ), ¬ stop x y → stop (x + 1) (y + b) →
      F k (x + 1) (y + b) ≤ β * (a ^ (K + 1) * (a ^ k)⁻¹ - γ +
        γ * (if L + R < y + b then 1 else 0))) :
    ∀ x y, ¬ stop x y →
      Srec stop F K x y ≤ β * (a * Hpot z (L - y) - γ + γ * ((R + 1) * (1 / 2) ^ R)) := by
  classical
  intro x y hxy
  have ha0 : 0 < a := by linarith
  set F1 : ℕ → ℤ → ℤ → ℝ := fun k _ _ => (a ^ k)⁻¹ with hF1
  set F2 : ℕ → ℤ → ℤ → ℝ := fun _ _ y => if L + R < y then 1 else 0 with hF2
  have b1 : ∀ k x y, |F1 k x y| ≤ 1 := fun k _ _ => by
    simp only [hF1]; rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ ha)
  have b2 : ∀ k x y, |F2 k x y| ≤ 1 := fun k _ y => by simp only [hF2]; split_ifs <;> norm_num
  set D : ℝ := a ^ (K + 1) + γ with hD
  have hD1 : 1 ≤ D := by have := one_le_pow₀ (n := K + 1) ha; linarith
  have b1' : ∀ k x y, |F1 k x y| ≤ D := fun k x y => (b1 k x y).trans hD1
  have b2' : ∀ k x y, |F2 k x y| ≤ D := fun k x y => (b2 k x y).trans hD1
  set G : ℕ → ℤ → ℤ → ℝ := fun k x y => a ^ (K + 1) * F1 k x y + γ * F2 k x y with hG
  have bG : ∀ k x y, |G k x y| ≤ D := fun k x y => by
    simp only [hG]
    calc _ ≤ |a ^ (K + 1) * F1 k x y| + |γ * F2 k x y| := abs_add_le _ _
      _ ≤ a ^ (K + 1) * 1 + γ * 1 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hγ]
          exact add_le_add (mul_le_mul_of_nonneg_left (b1 k x y) (by positivity))
            (mul_le_mul_of_nonneg_left (b2 k x y) hγ)
      _ = D := by ring
  have bOne : ∀ (k : ℕ) (x y : ℤ), |(fun (_ : ℕ) (_ _ : ℤ) => (1:ℝ)) k x y| ≤ D :=
    fun _ _ _ => by simpa using hD1
  set Φ : ℕ → ℤ → ℤ → ℝ := fun k x y => β * G k x y + (-(β * γ)) * 1 with hΦ
  have bΦ : ∀ k x y, |Φ k x y| ≤ β * D + β * γ := fun k x y => by
    simp only [hΦ]
    calc _ ≤ |β * G k x y| + |(-(β * γ)) * 1| := abs_add_le _ _
      _ ≤ β * D + β * γ := by
          rw [abs_mul, abs_of_nonneg hβ, mul_one, abs_neg]
          exact add_le_add (mul_le_mul_of_nonneg_left (bG k x y) hβ)
            (abs_of_nonneg (mul_nonneg hβ hγ)).le
  set C' := max C (β * D + β * γ)
  have step1 : Srec stop F K x y ≤ Srec stop Φ K x y := by
    refine Srec_mono' stop (C := C') (fun k x y => (hFC k x y).trans (le_max_left _ _))
      (fun k x y => (bΦ k x y).trans (le_max_right _ _)) (fun x y h => ?_)
      K (fun k hk x y b h h' => ?_) K le_rfl x y hxy
    · refine (hF0 x y h).trans (le_of_eq ?_); simp only [hΦ, hG, hF1, hF2]; simp; ring
    · refine (hFs k hk x y b h h').trans (le_of_eq ?_); simp only [hΦ, hG, hF1, hF2]; ring
  have e1 : Srec stop Φ K x y = β * Srec stop G K x y + (-(β * γ)) * 1 := by
    rw [Srec_lin stop bG bOne β (-(β * γ)) K x y, Srec_const]
  have e2 : Srec stop G K x y = a ^ (K + 1) * Srec stop F1 K x y + γ * Srec stop F2 K x y :=
    Srec_lin stop b1' b2' _ _ K x y
  have m1 : Srec stop F1 K x y ≤ (a ^ K)⁻¹ * Hpot z (L - y) :=
    (exit_mgf stop hL hz0 hz1 ha haz K x y hxy).trans (min_le_right _ _)
  have m2 : Srec stop F2 K x y ≤ (R + 1) * (1 / 2) ^ R := overshoot stop hL R K x y hxy
  refine step1.trans ?_
  rw [e1, e2]
  have : a ^ (K + 1) * ((a ^ K)⁻¹ * Hpot z (L - y)) = a * Hpot z (L - y) := by
    rw [pow_succ]; field_simp
  have h3 : a ^ (K + 1) * Srec stop F1 K x y ≤ a * Hpot z (L - y) :=
    this ▸ mul_le_mul_of_nonneg_left m1 (by positivity)
  have h4 := mul_le_mul_of_nonneg_left m2 hγ
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h3 h4) hβ]

end stopped

/-- Tao (7.42) in exponential form: with `a = exp(2 A log K / K)`,
`K^A ≤ max(K-j,1)^A a^j` for every `j`. -/
lemma ratio_bound {A : ℝ} (hA : 0 ≤ A) {K : ℕ} (hK : 3 ≤ K) (j : ℕ) :
    (K : ℝ) ^ A ≤ ((max (K - j) 1 : ℕ) : ℝ) ^ A * exp (2 * A * log K / K) ^ j := by
  have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hlogK : 1 ≤ log (K : ℝ) := by
    rw [le_log_iff_exp_le hK0]
    have : exp 1 < 3 := by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    have : (3:ℝ) ≤ K := by exact_mod_cast hK
    linarith
  set m : ℕ := max (K - j) 1 with hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [← exp_nat_mul]
  rw [rpow_def_of_pos hK0, rpow_def_of_pos hm0, ← exp_add, exp_le_exp]
  -- log K * A ≤ log m * A + j * (2 A log K / K)
  have key : log K - log m ≤ 2 * j * log K / K := by
    by_cases hj : 2 * j ≤ K
    · have hmj : m = K - j := by rw [hm]; omega
      have hKj : ((K - j : ℕ) : ℝ) = K - j := by push_cast [Nat.cast_sub (by omega : j ≤ K)]; ring
      rw [hmj, hKj]
      have hpos : (0:ℝ) < K - j := by
        have : (2 * j : ℝ) ≤ K := by exact_mod_cast hj
        linarith [hK0]
      rw [← log_div hK0.ne' hpos.ne']
      have h1 := log_le_sub_one_of_pos (div_pos hK0 hpos)
      have h2 : (K : ℝ) / (K - j) - 1 = j / (K - j) := by field_simp; ring
      have h3 : (j : ℝ) / (K - j) ≤ 2 * j / K := by
        rw [div_le_div_iff₀ hpos hK0]
        have : (2 * j : ℝ) ≤ K := by exact_mod_cast hj
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have h4 : 2 * (j : ℝ) / K ≤ 2 * j * log K / K := by
        apply div_le_div_of_nonneg_right _ hK0.le
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      linarith
    · have hlm : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      have : log (K : ℝ) ≤ 2 * j * log K / K := by
        rw [le_div_iff₀ hK0]
        have : (K : ℝ) ≤ 2 * j := by exact_mod_cast (by omega : K ≤ 2 * j)
        nlinarith [le_trans zero_le_one hlogK]
      linarith
  have := mul_le_mul_of_nonneg_left key hA
  have e : (j : ℝ) * (2 * A * log K / K) = A * (2 * j * log K / K) := by ring
  rw [e]; nlinarith

lemma pow_big {A : ℝ} (hA : 1 ≤ A) {K : ℕ} (hK : 3 ≤ K) {γ : ℝ} (hγ : γ ≤ 1) :
    (K : ℝ) ^ A ≤ exp (2 * A * log K / K) ^ (K + 1) - γ := by
  have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have ha : 1 ≤ exp (2 * A * log K / K) := one_le_exp (by
    have : 0 ≤ log (K : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ K)); positivity)
  have e : exp (2 * A * log K / K) ^ K = ((K : ℝ) ^ A) ^ 2 := by
    rw [← exp_nat_mul, rpow_def_of_pos hK0, ← exp_nat_mul]; congr 1; field_simp; ring
  have h3 : (3:ℝ) ≤ (K : ℝ) ^ A := by
    calc (3:ℝ) ≤ K := by exact_mod_cast hK
      _ = (K : ℝ) ^ (1:ℝ) := (rpow_one _).symm
      _ ≤ (K : ℝ) ^ A := rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ K)) hA
  have : exp (2 * A * log K / K) ^ K ≤ exp (2 * A * log K / K) ^ (K + 1) :=
    pow_le_pow_right₀ ha (by omega)
  nlinarith

/-- **Tao, Prop 7.8, Cases 1 and 2: the induction step (7.41)** for the paired walk.
`Q_k(x,y) = Qrec (wt W λ) 1 k x y`. Assume `max(k,1)^A Q_k ≤ B` for all `k < K` (`K ≥ 3`,
`A ≥ 1`) and put `a = exp(2 A log K / K)`, `c = 1 - (1-e^{-λ})/4` with `c a ≤ 1`.
Then `K^A Q_K(x,y) ≤ B` at a state whose test point is white (Case 1), and at a state inside a
black "triangle" `T` with top `L`, whose exits below `L + R` are white, provided its depth `L-y`
is small enough that `a H(L-y) ≤ 1 + (1-c)(1 - (R+1)2^{-R})` (Case 2). -/
theorem tao_case12 (W : ℤ → ℤ → Prop) {lam : ℝ} (hlam : 0 ≤ lam) {A : ℝ} (hA : 1 ≤ A)
    {K : ℕ} (hK : 3 ≤ K) {Bm : ℝ} (hBm : 1 ≤ Bm)
    (hind : ∀ k < K, ∀ x y,
      ((max k 1 : ℕ) : ℝ) ^ A * Qrec (wt W lam) (fun _ _ => 1) k x y ≤ Bm)
    (hca : (1 - (1 - exp (-lam)) / 4) * exp (2 * A * log K / K) ≤ 1)
    {x y : ℤ}
    (hcase : W (x + 1) (y + 3) ∨ ∃ (T : ℤ → ℤ → Prop) (L : ℤ) (R : ℕ) (z : ℝ), T x y ∧
      (∀ x' y', T x' y' → y' ≤ L) ∧
      (∀ x' y' (b : ℕ), T x' y' → ¬ T (x' + 1) (y' + b) → y' + b ≤ L + R →
        W (x' + 1 + 1) (y' + b + 3)) ∧
      0 < z ∧ z ≤ 1 ∧ exp (2 * A * log K / K) * (z ^ 2 / (2 - z) ^ 2) ≤ 1 ∧
      exp (2 * A * log K / K) * Hpot z (L - y) ≤
        1 + (1 - exp (-lam)) / 4 * (1 - (R + 1) * (1 / 2) ^ R)) :
    (K : ℝ) ^ A * Qrec (wt W lam) (fun _ _ => 1) K x y ≤ Bm := by
  classical
  set a := exp (2 * A * log K / K) with ha_def
  set γ := (1 - exp (-lam)) / 4 with hγ_def
  have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hKA : 0 < (K : ℝ) ^ A := rpow_pos_of_pos hK0 A
  have hA0 : 0 ≤ A := by linarith
  have ha1 : 1 ≤ a := one_le_exp (by
    have : 0 ≤ log (K : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ K)); positivity)
  have ha0 : 0 < a := by linarith
  have hel : exp (-lam) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hγ0 : 0 ≤ γ := by rw [hγ_def]; linarith [exp_pos (-lam)]
  have hγ1 : γ ≤ 1 := by rw [hγ_def]; linarith [exp_pos (-lam)]
  have hc : 1 - (1 - exp (-lam)) / 4 = 1 - γ := by rw [hγ_def]
  rw [hc] at hca
  set Q := Qrec (wt W lam) (fun _ _ => (1:ℝ)) with hQ
  have hb := Qrec_bounds (wt_nonneg W lam) (wt_le_one W hlam) (fun _ _ => zero_le_one)
    (fun _ _ => le_rfl)
  have hm1 : ∀ k : ℕ, 1 ≤ ((max k 1 : ℕ) : ℝ) ^ A := fun k =>
    one_le_rpow (by exact_mod_cast (by omega : 1 ≤ max k 1)) hA0
  set Bf : ℕ → ℝ := fun k => Bm / ((max k 1 : ℕ) : ℝ) ^ A with hBf
  have hBf0 : ∀ k, 0 ≤ Bf k := fun k => div_nonneg (by linarith) (by linarith [hm1 k])
  have hBfm : ∀ k, Bf k ≤ Bm := fun k => div_le_self (by linarith) (hm1 k)
  have hQB : ∀ k < K, ∀ x y, Q k x y ≤ Bf k := fun k hk x y => by
    rw [hBf]; dsimp only
    rw [le_div_iff₀ (by linarith [hm1 k]), mul_comm]; exact hind k hk x y
  -- ratio bounds: K^A Bf (K - j) ≤ Bm a^j, phrased for `m = max (K-j) 1`
  have rb := fun j => ratio_bound hA0 hK j
  -- key estimate: `K^A Bf k ≤ Bm a^(K-k)` and `K^A Bf (k-1) ≤ Bm a^(K+1-k)`
  have kB : ∀ k j : ℕ, max (K - j) 1 = max k 1 → (K : ℝ) ^ A * Bf k ≤ Bm * a ^ j := by
    intro k j hkj
    have := rb j; rw [hkj] at this
    rw [hBf]; dsimp only
    rw [mul_div_assoc', div_le_iff₀ (by linarith [hm1 k])]
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ Bm)]
  rcases hcase with hW | ⟨T, L, R, z, hT, hTL, hTex, hz0, hz1, haz, hdepth⟩
  · -- Case 1
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have h1 := case_white W hlam (g := fun _ _ => (1:ℝ)) (fun _ _ => zero_le_one)
      (fun _ _ => le_rfl) hW (B := Bf K') (fun x' y' => hQB K' (by omega) x' y')
    rw [hc] at h1
    have h2 := kB K' 1 (by omega)
    rw [pow_one] at h2
    calc _ ≤ ((K' + 1 : ℕ) : ℝ) ^ A * ((1 - γ) * Bf K') :=
          mul_le_mul_of_nonneg_left h1 hKA.le
      _ = (1 - γ) * (((K' + 1 : ℕ) : ℝ) ^ A * Bf K') := by ring
      _ ≤ (1 - γ) * (Bm * a) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Bm * ((1 - γ) * a) := by ring
      _ ≤ Bm * 1 := mul_le_mul_of_nonneg_left hca (by linarith)
      _ = Bm := mul_one _
  · -- Case 2
    let stop : ℤ → ℤ → Prop := fun x y => ¬ T x y
    have hL : ∀ x y, ¬ stop x y → y ≤ L := fun x y h => hTL x y (not_not.mp h)
    let F : ℕ → ℤ → ℤ → ℝ := fun k x' y' =>
      if k < K then (if W (x' + 1) (y' + 3) ∧ 1 ≤ k then (1 - γ) * Bf (k - 1) else Bf k) else 1
    have hF0' : ∀ k x' y', 0 ≤ F k x' y' := fun k x' y' => by
      dsimp only [F]; split_ifs
      · exact mul_nonneg (by linarith) (hBf0 _)
      · exact hBf0 _
      · exact zero_le_one
    have hF1 : ∀ k x' y', F k x' y' ≤ Bm := fun k x' y' => by
      dsimp only [F]; split_ifs
      · nlinarith [hBfm (k - 1), hBf0 (k - 1)]
      · exact hBfm _
      · exact hBm
    have hFQ : ∀ k x' y', Q k x' y' ≤ F k x' y' := fun k x' y' => by
      dsimp only [F]; split_ifs with hk hw
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have := case_white W hlam (g := fun _ _ => (1:ℝ)) (fun _ _ => zero_le_one)
          (fun _ _ => le_rfl) hw.1 (B := Bf k') (fun x'' y'' => hQB k' (by omega) x'' y'')
        rw [hc] at this; simpa using this
      · exact hQB k hk x' y'
      · exact (hb k x' y').2
    have step1 : Q K x y ≤ Srec stop F K x y :=
      Qrec_le_Srec stop (wt_nonneg W lam) (wt_le_one W hlam) (fun _ _ => zero_le_one)
        (fun _ _ => le_rfl) hF1 hFQ K x y
    set β := Bm / (K : ℝ) ^ A with hβ
    have hβ0 : 0 ≤ β := div_nonneg (by linarith) hKA.le
    have hKβ : (K : ℝ) ^ A * β = Bm := by rw [hβ]; field_simp
    -- bounds on F in units of β
    have apow : ∀ k ≤ K + 1, a ^ (K + 1) * (a ^ k)⁻¹ = a ^ (K + 1 - k) := fun k hk => by
      rw [pow_sub₀ _ ha0.ne' hk]
    have big : Bm ≤ β * (a ^ (K + 1) - γ) := by
      have := pow_big hA hK hγ1
      rw [hβ, div_mul_eq_mul_div, le_div_iff₀ hKA]; nlinarith
    have Fgen : ∀ k < K, ∀ x' y', F k x' y' ≤ β * a ^ (K + 1 - k) := fun k hk x' y' => by
      have e : β * a ^ (K + 1 - k) = Bm * a ^ (K + 1 - k) / (K : ℝ) ^ A := by
        rw [hβ]; ring
      rw [e, le_div_iff₀ hKA]
      dsimp only [F]; rw [if_pos hk]; split_ifs with hw
      · have := kB (k - 1) (K + 1 - k) (by omega)
        nlinarith [mul_le_mul_of_nonneg_left (hBf0 (k - 1)) hKA.le]
      · have := kB k (K - k) (by omega)
        have : a ^ (K - k) ≤ a ^ (K + 1 - k) := pow_le_pow_right₀ ha1 (by omega)
        nlinarith [hBf0 k]
    have Fwhite : ∀ k < K, ∀ x' y', W (x' + 1) (y' + 3) →
        F k x' y' ≤ β * (a ^ (K + 1 - k) - γ) := fun k hk x' y' hw => by
      dsimp only [F]; rw [if_pos hk]
      by_cases hk1 : 1 ≤ k
      · rw [if_pos ⟨hw, hk1⟩]
        have e : β * (a ^ (K + 1 - k) - γ) = (Bm * a ^ (K + 1 - k) - Bm * γ) / (K : ℝ) ^ A := by
          rw [hβ]; ring
        rw [e, le_div_iff₀ hKA]
        have := kB (k - 1) (K + 1 - k) (by omega)
        have hap : 1 ≤ a ^ (K + 1 - k) := one_le_pow₀ ha1
        nlinarith [mul_le_mul_of_nonneg_left hap (mul_nonneg (by linarith : (0:ℝ) ≤ Bm) hγ0)]
      · rw [if_neg (fun h => hk1 h.2)]
        have : k = 0 := by omega
        subst this
        simp only [Nat.sub_zero]
        have e : Bf 0 = Bm := by rw [hBf]; simp
        rw [e]; exact big
    have hFC : ∀ k x' y', |F k x' y'| ≤ Bm := fun k x' y' => by
      rw [abs_of_nonneg (hF0' k x' y')]; exact hF1 k x' y'
    have main := stopped_gain stop hL R hz0 hz1 ha1 haz K hβ0 hγ0 hFC
      (fun x' y' _ => by
        have : F 0 x' y' = Bf 0 := by
          dsimp only [F]; rw [if_pos (by omega), if_neg (by omega)]
        have e : Bf 0 = Bm := by rw [hBf]; simp
        rw [this, e]
        have : 0 ≤ γ * (if L + (R : ℤ) < y' then (1:ℝ) else 0) := by
          split_ifs <;> simp [hγ0]
        nlinarith)
      (fun k hk x' y' b hun hst => by
        rw [apow k (by omega)]
        by_cases hy : L + (R : ℤ) < y' + b
        · rw [if_pos hy, mul_one, sub_add_cancel]; exact Fgen k hk _ _
        · rw [if_neg hy, mul_zero, add_zero]
          exact Fwhite k hk _ _ (hTex x' y' b (not_not.mp hun) hst (by omega)))
      x y (not_not.mpr hT)
    have fin : Q K x y ≤ β := by
      refine step1.trans (main.trans ?_)
      have : γ * ((R + 1) * (1 / 2) ^ R) = γ - γ * (1 - (R + 1) * (1 / 2) ^ R) := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hdepth hβ0]
    calc _ ≤ (K : ℝ) ^ A * β := mul_le_mul_of_nonneg_left fin hKA.le
      _ = Bm := hKβ

end CollatzConjecture.TaoWalk
