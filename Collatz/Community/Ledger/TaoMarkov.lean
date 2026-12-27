import Mathlib
import Collatz.Community.Ledger.TaoWalk
import Collatz.Community.Ledger.TaoExitTime

/-! # Path functionals of the paired walk on augmented state spaces

A general dynamic program `Vrec nx w g k s = E[∏ w · g(final state)]` for a Markov chain on any
state type `σ` driven by iid paired gaps `b ~ pas` (`nx` = transition). Augmented states (position
plus counters, phases, flags) turn path events — counts of good visits, big jumps, first passage
windows — into such programs. Provides: bounds, the comparison principle, monotonicity in the
payoff and the weights, linearity, the (super)martingale identity, and absorption at a stopping
set (strong Markov property in recursion form). Infrastructure for Tao §7 Case 3. -/

namespace CollatzConjecture.TaoWalk
open Real

lemma Ex_abs_le {f : ℕ → ℝ} {C : ℝ} (hf : ∀ b, |f b| ≤ C) : |Ex f| ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf 0)
  have hC' : |C| = C := abs_of_nonneg hC
  rw [abs_le]; constructor
  · have := Ex_mono (C := C) (f := fun _ => -C) (g := f) (fun b => (abs_le.mp (hf b)).1)
      (fun _ => by rw [abs_neg, hC']) hf
    rwa [Ex_const] at this
  · have := Ex_mono (C := C) (f := f) (g := fun _ => C) (fun b => (abs_le.mp (hf b)).2) hf
      (fun _ => by rw [hC'])
    rwa [Ex_const] at this

lemma Ex_add {f g : ℕ → ℝ} {C D : ℝ} (hf : ∀ b, |f b| ≤ C) (hg : ∀ b, |g b| ≤ D) :
    Ex (fun b => f b + g b) = Ex f + Ex g := by
  unfold Ex; simp_rw [mul_add]; exact (summable_mul hf).tsum_add (summable_mul hg)

lemma Ex_smul (c : ℝ) (f : ℕ → ℝ) : Ex (fun b => c * f b) = c * Ex f := by
  unfold Ex; simp_rw [mul_left_comm (pas _) c]; exact tsum_mul_left

section Vrec
variable {σ : Type*} (nx : σ → ℕ → σ)

/-- `Vrec nx w g k s = E[∏_{t<k} w(s_t, b_t) · g(s_k)]`, `s_{t+1} = nx s_t b_t`, `b_t ~ pas` iid. -/
noncomputable def Vrec (w : σ → ℕ → ℝ) (g : σ → ℝ) : ℕ → σ → ℝ
  | 0, s => g s
  | k + 1, s => Ex fun b => w s b * Vrec w g k (nx s b)

variable {nx}

lemma Vrec_zero (w : σ → ℕ → ℝ) (g : σ → ℝ) (s : σ) : Vrec nx w g 0 s = g s := rfl

lemma Vrec_succ (w : σ → ℕ → ℝ) (g : σ → ℝ) (k : ℕ) (s : σ) :
    Vrec nx w g (k + 1) s = Ex fun b => w s b * Vrec nx w g k (nx s b) := rfl

lemma Vrec_abs_le {w : σ → ℕ → ℝ} {g : σ → ℝ} {Cw C : ℝ} (hw0 : ∀ s b, 0 ≤ w s b)
    (hw : ∀ s b, w s b ≤ Cw) (hg : ∀ s, |g s| ≤ C) : ∀ k s, |Vrec nx w g k s| ≤ Cw ^ k * C := by
  intro k
  induction k with
  | zero => intro s; rw [pow_zero, one_mul]; exact hg s
  | succ k ih =>
    intro s
    rw [Vrec_succ]
    refine Ex_abs_le fun b => ?_
    rw [abs_mul, abs_of_nonneg (hw0 s b), pow_succ', mul_assoc]
    exact mul_le_mul (hw s b) (ih _) (abs_nonneg _) ((hw0 s b).trans (hw s b))

lemma Vrec_bdd {w : σ → ℕ → ℝ} {g : σ → ℝ} {Cw C : ℝ} (hw0 : ∀ s b, 0 ≤ w s b)
    (hw : ∀ s b, w s b ≤ Cw) (hg : ∀ s, |g s| ≤ C) (k : ℕ) : ∃ D, ∀ s, |Vrec nx w g k s| ≤ D :=
  ⟨_, Vrec_abs_le hw0 hw hg k⟩

/-- **Comparison principle** for supersolutions. -/
theorem Vrec_le {w : σ → ℕ → ℝ} {g : σ → ℝ} {Cw C : ℝ} (hw0 : ∀ s b, 0 ≤ w s b)
    (hw : ∀ s b, w s b ≤ Cw) (hg : ∀ s, |g s| ≤ C) (U : ℕ → σ → ℝ)
    (hU : ∀ k, ∃ D, ∀ s, |U k s| ≤ D) (hbase : ∀ s, g s ≤ U 0 s)
    (hstep : ∀ k s, Ex (fun b => w s b * U k (nx s b)) ≤ U (k + 1) s) :
    ∀ k s, Vrec nx w g k s ≤ U k s := by
  intro k
  induction k with
  | zero => exact hbase
  | succ k ih =>
    intro s
    obtain ⟨D, hD⟩ := hU k
    have hV := Vrec_abs_le (nx := nx) hw0 hw hg k
    have hCw : 0 ≤ Cw := (hw0 s 0).trans (hw s 0)
    refine le_trans ?_ (hstep k s)
    rw [Vrec_succ]
    refine Ex_mono (C := Cw * max D (Cw ^ k * C)) (fun b => mul_le_mul_of_nonneg_left (ih _)
      (hw0 s b)) (fun b => ?_) (fun b => ?_)
    · rw [abs_mul, abs_of_nonneg (hw0 s b)]
      exact mul_le_mul (hw s b) ((hV _).trans (le_max_right _ _)) (abs_nonneg _) hCw
    · rw [abs_mul, abs_of_nonneg (hw0 s b)]
      exact mul_le_mul (hw s b) ((hD _).trans (le_max_left _ _)) (abs_nonneg _) hCw

/-- **Comparison principle** for subsolutions. -/
theorem le_Vrec {w : σ → ℕ → ℝ} {g : σ → ℝ} {Cw C : ℝ} (hw0 : ∀ s b, 0 ≤ w s b)
    (hw : ∀ s b, w s b ≤ Cw) (hg : ∀ s, |g s| ≤ C) (U : ℕ → σ → ℝ)
    (hU : ∀ k, ∃ D, ∀ s, |U k s| ≤ D) (hbase : ∀ s, U 0 s ≤ g s)
    (hstep : ∀ k s, U (k + 1) s ≤ Ex (fun b => w s b * U k (nx s b))) :
    ∀ k s, U k s ≤ Vrec nx w g k s := by
  intro k
  induction k with
  | zero => exact hbase
  | succ k ih =>
    intro s
    obtain ⟨D, hD⟩ := hU k
    have hV := Vrec_abs_le (nx := nx) hw0 hw hg k
    have hCw : 0 ≤ Cw := (hw0 s 0).trans (hw s 0)
    refine le_trans (hstep k s) ?_
    rw [Vrec_succ]
    refine Ex_mono (C := Cw * max D (Cw ^ k * C)) (fun b => mul_le_mul_of_nonneg_left (ih _)
      (hw0 s b)) (fun b => ?_) (fun b => ?_)
    · rw [abs_mul, abs_of_nonneg (hw0 s b)]
      exact mul_le_mul (hw s b) ((hD _).trans (le_max_left _ _)) (abs_nonneg _) hCw
    · rw [abs_mul, abs_of_nonneg (hw0 s b)]
      exact mul_le_mul (hw s b) ((hV _).trans (le_max_right _ _)) (abs_nonneg _) hCw

/-- Monotonicity in the payoff. -/
theorem Vrec_mono_g {w : σ → ℕ → ℝ} {g g' : σ → ℝ} {Cw C : ℝ} (hw0 : ∀ s b, 0 ≤ w s b)
    (hw : ∀ s b, w s b ≤ Cw) (hg : ∀ s, |g s| ≤ C) (hg' : ∀ s, |g' s| ≤ C)
    (hgg : ∀ s, g s ≤ g' s) : ∀ k s, Vrec nx w g k s ≤ Vrec nx w g' k s :=
  Vrec_le hw0 hw hg _ (Vrec_bdd hw0 hw hg') hgg (fun _ _ => le_rfl)

lemma Vrec_nonneg {w : σ → ℕ → ℝ} {g : σ → ℝ} (hw0 : ∀ s b, 0 ≤ w s b)
    (hg : ∀ s, 0 ≤ g s) : ∀ k s, 0 ≤ Vrec nx w g k s := by
  intro k
  induction k with
  | zero => exact hg
  | succ k ih => intro s; exact Ex_nonneg fun b => mul_nonneg (hw0 s b) (ih _)

/-- Monotonicity in the weights (nonnegative payoff). -/
theorem Vrec_mono_w {w w' : σ → ℕ → ℝ} {g : σ → ℝ} {Cw C : ℝ} (hw0 : ∀ s b, 0 ≤ w s b)
    (hww : ∀ s b, w s b ≤ w' s b) (hw' : ∀ s b, w' s b ≤ Cw) (hg0 : ∀ s, 0 ≤ g s)
    (hg : ∀ s, |g s| ≤ C) : ∀ k s, Vrec nx w g k s ≤ Vrec nx w' g k s := by
  have hw'0 : ∀ s b, 0 ≤ w' s b := fun s b => (hw0 s b).trans (hww s b)
  refine Vrec_le hw0 (fun s b => (hww s b).trans (hw' s b)) hg _ (Vrec_bdd hw'0 hw' hg)
    (fun _ => le_rfl) fun k s => ?_
  rw [Vrec_succ]
  obtain ⟨D, hD⟩ := Vrec_bdd (nx := nx) hw'0 hw' hg k
  have hCw : 0 ≤ Cw := (hw'0 s 0).trans (hw' s 0)
  refine Ex_mono (C := Cw * D) (fun b => mul_le_mul_of_nonneg_right (hww s b)
    (Vrec_nonneg hw'0 hg0 _ _)) (fun b => ?_) (fun b => ?_)
  · rw [abs_mul, abs_of_nonneg (hw0 s b)]
    exact mul_le_mul ((hww s b).trans (hw' s b)) (hD _) (abs_nonneg _) hCw
  · rw [abs_mul, abs_of_nonneg (hw'0 s b)]
    exact mul_le_mul (hw' s b) (hD _) (abs_nonneg _) hCw

/-- Linearity: sums of payoffs. -/
theorem Vrec_add {w : σ → ℕ → ℝ} {g g' : σ → ℝ} {Cw C : ℝ} (hw0 : ∀ s b, 0 ≤ w s b)
    (hw : ∀ s b, w s b ≤ Cw) (hg : ∀ s, |g s| ≤ C) (hg' : ∀ s, |g' s| ≤ C) :
    ∀ k s, Vrec nx w (fun s => g s + g' s) k s = Vrec nx w g k s + Vrec nx w g' k s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    have hCw : 0 ≤ Cw := (hw0 s 0).trans (hw s 0)
    simp only [Vrec_succ, ih, mul_add]
    refine Ex_add (C := Cw * (Cw ^ k * C)) (D := Cw * (Cw ^ k * C)) (fun b => ?_) (fun b => ?_)
    · rw [abs_mul, abs_of_nonneg (hw0 s b)]
      exact mul_le_mul (hw s b) (Vrec_abs_le hw0 hw hg k _) (abs_nonneg _) hCw
    · rw [abs_mul, abs_of_nonneg (hw0 s b)]
      exact mul_le_mul (hw s b) (Vrec_abs_le hw0 hw hg' k _) (abs_nonneg _) hCw

/-- Linearity: scalar multiples. -/
theorem Vrec_smul (w : σ → ℕ → ℝ) (g : σ → ℝ) (c : ℝ) :
    ∀ k s, Vrec nx w (fun s => c * g s) k s = c * Vrec nx w g k s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    simp only [Vrec_succ, ih, mul_left_comm (w s _) c]
    exact Ex_smul c _

/-- **Supermartingale bound**: if each step has `E w ≤ 1`, the program with payoff `1` is `≤ 1`. -/
theorem Vrec_one_le {w : σ → ℕ → ℝ} {Cw : ℝ} (hw0 : ∀ s b, 0 ≤ w s b) (hw : ∀ s b, w s b ≤ Cw)
    (hE : ∀ s, Ex (w s) ≤ 1) : ∀ k s, Vrec nx w (fun _ => 1) k s ≤ 1 := by
  refine Vrec_le hw0 hw (C := 1) (fun _ => by norm_num) (fun _ _ => 1)
    (fun _ => ⟨1, fun _ => by norm_num⟩) (fun _ => le_rfl) fun k s => ?_
  simp only [mul_one]; exact hE s

/-! ### Absorption at a stopping set -/

/-- The program absorbed at `stop`, with horizon-dependent payoff `h` there. -/
noncomputable def Vabs (w : σ → ℕ → ℝ) (g : σ → ℝ) (stop : σ → Prop) [DecidablePred stop]
    (h : ℕ → σ → ℝ) : ℕ → σ → ℝ
  | 0, s => if stop s then h 0 s else g s
  | k + 1, s => if stop s then h (k + 1) s else Ex fun b => w s b * Vabs w g stop h k (nx s b)

/-- **Strong Markov property (inequality form).** If the program is bounded by `h` on the
stopping set, it is bounded by the absorbed program. -/
theorem Vrec_le_Vabs {w : σ → ℕ → ℝ} {g : σ → ℝ} {Cw C : ℝ} (hw0 : ∀ s b, 0 ≤ w s b)
    (hw : ∀ s b, w s b ≤ Cw) (hg : ∀ s, |g s| ≤ C) (stop : σ → Prop) [DecidablePred stop]
    (h : ℕ → σ → ℝ) (hh : ∀ k, ∃ D, ∀ s, |h k s| ≤ D)
    (hstop : ∀ k s, stop s → Vrec nx w g k s ≤ h k s) :
    ∀ k s, Vrec nx w g k s ≤ Vabs (nx := nx) w g stop h k s := by
  have hb : ∀ k, ∃ D, ∀ s, |Vabs (nx := nx) w g stop h k s| ≤ D := by
    intro k
    induction k with
    | zero =>
      obtain ⟨D, hD⟩ := hh 0
      exact ⟨max D C, fun s => by
        simp only [Vabs]; split_ifs
        · exact (hD s).trans (le_max_left _ _)
        · exact (hg s).trans (le_max_right _ _)⟩
    | succ k ih =>
      obtain ⟨D, hD⟩ := hh (k + 1)
      obtain ⟨E, hE⟩ := ih
      refine ⟨max D (Cw * E), fun s => ?_⟩
      simp only [Vabs]; split_ifs
      · exact (hD s).trans (le_max_left _ _)
      · refine (Ex_abs_le fun b => ?_).trans (le_max_right _ _)
        rw [abs_mul, abs_of_nonneg (hw0 s b)]
        exact mul_le_mul (hw s b) (hE _) (abs_nonneg _) ((hw0 s b).trans (hw s b))
  intro k
  induction k with
  | zero =>
    intro s; simp only [Vabs]; split_ifs with hs
    · exact hstop 0 s hs
    · exact le_rfl
  | succ k ih =>
    intro s
    simp only [Vabs]; split_ifs with hs
    · exact hstop _ s hs
    · rw [Vrec_succ]
      obtain ⟨E, hE⟩ := hb k
      have hCw : 0 ≤ Cw := (hw0 s 0).trans (hw s 0)
      refine Ex_mono (C := Cw * max E (Cw ^ k * C)) (fun b => mul_le_mul_of_nonneg_left (ih _)
        (hw0 s b)) (fun b => ?_) (fun b => ?_)
      · rw [abs_mul, abs_of_nonneg (hw0 s b)]
        exact mul_le_mul (hw s b) ((Vrec_abs_le hw0 hw hg k _).trans (le_max_right _ _))
          (abs_nonneg _) hCw
      · rw [abs_mul, abs_of_nonneg (hw0 s b)]
        exact mul_le_mul (hw s b) ((hE _).trans (le_max_left _ _)) (abs_nonneg _) hCw

end Vrec

/-- The planar walk program `Qrec` is the special case `σ = ℤ × ℤ`, `nx (x,y) b = (x+1, y+b)`. -/
theorem Qrec_eq_Vrec (w : ℤ → ℤ → ℕ → ℝ) (g : ℤ → ℤ → ℝ) :
    ∀ k x y, Qrec w g k x y = Vrec (fun p b => (p.1 + 1, p.2 + (b : ℤ)))
      (fun p b => w p.1 p.2 b) (fun p => g p.1 p.2) k (x, y) := by
  intro k
  induction k with
  | zero => intro x y; rfl
  | succ k ih => intro x y; simp only [Qrec, Vrec_succ, ih]

end CollatzConjecture.TaoWalk
