import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.Row314SignBudget
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.OneFamilyChainEndToEnd

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Bounds for actual odd visits from normalized shortcut summaries, with both original price consumers. -/

namespace CollatzConjecture.Row314PhysicalMeetingWallet

open Function

private theorem twice (x : ℕ) :
    2 * shortcutStep x = (if Even x then 1 else 3) * x + (if Even x then 0 else 1) := by
  by_cases ev : Even x
  · have := Nat.even_iff.mp ev
    simp [shortcutStep, ev]
    omega
  · have := mt Nat.even_iff.mpr ev
    simp [shortcutStep, ev]
    omega

/-- The linear and additive parts of the actual shortcut path, with a bound
    on the additive part whenever all its odd states satisfy a given floor. -/
private theorem path_estimates (h x C : ℕ)
    (floor : ∀ j < h, ¬Even (shortcutStep^[j] x) → C ≤ 3 * shortcutStep^[j] x + 1) :
    shortcutSlope h x * x ≤ 2^h * shortcutStep^[h] x ∧
    (2^h * shortcutStep^[h] x) * C ≤
      (shortcutSlope h x * x) * C + h * (2^h * shortcutStep^[h] x) := by
  induction h generalizing x with
  | zero => simp [shortcutSlope]
  | succ h ih =>
    have after (j : ℕ) (hj : j < h) :
        ¬Even (shortcutStep^[j] (shortcutStep x)) →
        C ≤ 3 * shortcutStep^[j] (shortcutStep x) + 1 := by
      simpa only [iterate_succ_apply] using floor (j+1) (by omega)
    obtain ⟨lin, bound⟩ := ih (shortcutStep x) after
    have dbl := twice x
    simp only [shortcutSlope, iterate_succ_apply, pow_succ]
    by_cases ev : Even x
    · simp only [ev, ite_true, one_mul, add_zero] at dbl ⊢
      constructor
      · nlinarith only [Nat.mul_le_mul_left 2 lin, congrArg (shortcutSlope h (shortcutStep x) * ·) dbl]
      · nlinarith only [Nat.mul_le_mul_left 2 bound, congrArg (fun n => shortcutSlope h (shortcutStep x) * n * C) dbl,
          Nat.zero_le (2^h * shortcutStep^[h] (shortcutStep x))]
    · simp only [ev, ite_false] at dbl ⊢
      have head : C ≤ 3*x+1 := by
        simpa only [iterate_zero_apply] using floor 0 (by omega) (by simpa using ev)
      have extra := (Nat.mul_le_mul_left (shortcutSlope h (shortcutStep x)) head)
      have cancel := congrArg (shortcutSlope h (shortcutStep x) * ·) dbl
      constructor
      · nlinarith only [Nat.mul_le_mul_left 2 lin, cancel, Nat.zero_le (shortcutSlope h (shortcutStep x))]
      · nlinarith only [Nat.mul_le_mul_left 2 bound,
          congrArg (fun n => shortcutSlope h (shortcutStep x) * n * C) dbl,
          Nat.mul_le_mul_left 2 lin, extra, cancel]

private theorem slope_pos (h x : ℕ) : 0 < shortcutSlope h x := by
  induction h generalizing x with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    rw [shortcutSlope]
    exact Nat.mul_pos (by split <;> decide) (ih _)

/-- Any certified normalized growth from x to at least N/D exposes an actual
    small odd state.  N and D are integer bounds in the starting coordinate. -/
theorem small_odd_of_growth (h x N D : ℕ) (rise : D*x < N)
    (growth : shortcutSlope h x * N ≤ D * (2^h * shortcutStep^[h] x)) :
    ∃ j < h, ¬Even (shortcutStep^[j] x) ∧
      (N-D*x) * (3 * shortcutStep^[j] x + 1) ≤ h*N := by
  by_contra missing
  let g := N-D*x
  have gp : 0 < g := by dsimp [g]; omega
  let C := h*N/g + 1
  have floor (j : ℕ) (hj : j < h) (odd : ¬Even (shortcutStep^[j] x)) :
      C ≤ 3*shortcutStep^[j] x+1 := by
    have strict : h*N < (3*shortcutStep^[j] x+1)*g := by
      apply Nat.lt_of_not_ge
      intro b
      exact missing ⟨j,hj,odd,by simpa only [g,Nat.mul_comm (3 * _ + 1) _] using b⟩
    exact (Nat.div_lt_iff_lt_mul gp).mpr strict
  obtain ⟨_, bound⟩ := path_estimates h x C floor
  have budget : h*N < g*C := by
    rw [Nat.mul_comm g C]
    exact (Nat.div_lt_iff_lt_mul gp).mp (show h*N/g < C from Nat.lt_succ_self _)
  have gap : N = D*x+g := by dsimp [g]; omega
  have nonzero := slope_pos h x
  let Y := 2^h * shortcutStep^[h] x
  change Y*C ≤ _ + h*Y at bound
  have hc : h < C := by
    by_contra! le
    exact (Nat.not_lt_of_ge ((Nat.mul_le_mul (by omega : g ≤ N) le).trans_eq (Nat.mul_comm _ _))) budget
  obtain ⟨e,ce⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hc)
  have tail : Y*e ≤ shortcutSlope h x*x*C := by
    nlinarith only [bound, congrArg (Y*·) ce]
  have comp : shortcutSlope h x*(N*e) ≤ shortcutSlope h x*(D*x*C) := by
    calc
      _ = (shortcutSlope h x*N)*e := by ring
      _ ≤ (D*Y)*e := Nat.mul_le_mul_right _ growth
      _ = D*(Y*e) := by ring
      _ ≤ D*(shortcutSlope h x*x*C) := Nat.mul_le_mul_left _ tail
      _ = _ := by ring
  have a := Nat.le_of_mul_le_mul_left comp nonzero
  nlinarith only [a,budget,congrArg (·*C) gap,congrArg (N*·) ce]

/-- Two asynchronously observed trajectories need only meet and have a
    strict normalized gap; neither input is assumed to reach 1. -/
theorem small_odd_of_meeting (h l x d : ℕ)
    (meet : shortcutStep^[h] x = shortcutStep^[l] d)
    (rise : (2^l * shortcutSlope h x)*x < (2^h * shortcutSlope l d)*d) :
    ∃ j < h, ¬Even (shortcutStep^[j] x) ∧
      ((2^h * shortcutSlope l d)*d - (2^l * shortcutSlope h x)*x) *
        (3*shortcutStep^[j] x+1) ≤ h*((2^h * shortcutSlope l d)*d) := by
  have lin := (path_estimates l d 0 (by intros; omega)).1
  apply small_odd_of_growth h x _ _ rise
  rw [meet]
  nlinarith only [Nat.mul_le_mul_left (2^h * shortcutSlope h x) lin]

/-- An exact terminal summary paid at the caller's unchanged budget. -/
def AffordableGrowth (x rate budget : ℕ) : Prop :=
  ∃ h N D : ℕ, D*x < N ∧
    shortcutSlope h x * N ≤ D * (2^h * shortcutStep^[h] x) ∧
    rate*(h*N) ≤ 3*budget*(N-D*x)

/-- A normalized rise locates an affordable actual odd input, irrespective
    of the terminal state's size or its convergence. -/
theorem affordable_port {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x rate budget : ℕ} (w : AffordableGrowth x rate budget)
    (pay : ∀ z : ℕ, 0 < z → rate*z ≤ budget → (P z ↔ P 1)) : P x ↔ P 1 := by
  obtain ⟨h,N,D,rise,growth,cap⟩ := w
  obtain ⟨j,_,odd,bound⟩ := small_odd_of_growth h x N D rise growth
  let z := shortcutStep^[j] x
  have pos : 0 < z := by
    by_contra! nz
    have : z = 0 := by omega
    exact odd (show Even z by rw [this]; exact ⟨0,rfl⟩)
  have gap : 0 < N-D*x := Nat.sub_pos_of_lt rise
  have scaled : (3*(N-D*x))*(rate*z) ≤ (3*(N-D*x))*budget := by
    calc
      _ ≤ rate*((N-D*x)*(3*z+1)) := by
        nlinarith only [Nat.zero_le (rate*(N-D*x))]
      _ ≤ rate*(h*N) := Nat.mul_le_mul_left _ bound
      _ ≤ 3*budget*(N-D*x) := cap
      _ = _ := by ring
  have cost : rate*z ≤ budget := Nat.le_of_mul_le_mul_left scaled (by omega)
  have along (i n : ℕ) : P n ↔ P (shortcutStep^[i] n) := by
    induction i generalizing n with
    | zero => simp
    | succ i ih => rw [iterate_succ_apply]; exact (inv n).trans (ih _)
  exact (along j x).trans (pay z pos cost)
open Row314CriticalOriginal (old)
open OneFamilyChainEndToEnd (V)

set_option exponentiation.threshold 8192

/-- Summaries for the two actual ports use one unchanged Three Rows wallet. -/
theorem crossed {P : ℕ → Prop} {b : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below old P b)
    (lo : AffordableGrowth b (2^1029) (old b))
    (hi : AffordableGrowth (9*b-1) (2^1029) (old b)) : ThreeLowPairRank.Q P b := by
  have pay (z : ℕ) (pos : 0 < z) (cash : 2^1029*z ≤ old b) : P z ↔ P 1 :=
    Row314SignBudget.small inv below pos cash
  exact (affordable_port inv lo pay).trans (affordable_port inv hi pay).symm

/-- The Sparse consumer buys both implications out of the original rank V b. -/
theorem sparse {P : ℕ → Prop} {b : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P b)
    (lo : AffordableGrowth b 196609 (V b))
    (hi : AffordableGrowth (9*b-1) 196609 (V b)) : TriplingOneFamilySparseRequests.Q P b := by
  have pay (z : ℕ) (pos : 0 < z) (cash : 196609*z ≤ V b) : P z ↔ P 1 :=
    TriplingOneFamilySparseRequests.interval (fuel := Nat.size)
      OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos cash
  exact (affordable_port inv lo pay).trans (affordable_port inv hi pay).symm

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 8192

private theorem slope_period (h x t : ℕ) :
    shortcutSlope h (x+2^h*t) = shortcutSlope h x := by
  have a := shortcutIterate_add_pow h x (t+1)
  rw [show x+2^h*(t+1) = (x+2^h*t)+2^h*1 by ring,
      shortcutIterate_add_pow, shortcutIterate_add_pow] at a
  nlinarith only [a]

private theorem translate (h x s y A W B K g : ℕ)
    (slope : shortcutSlope h x = s) (endpt : shortcutStep^[h] x = y)
    (gap : 2^h*y = s*x+g) (pos : 0<g)
    (at_base : K*(h*(2^h*y)) ≤ 3*W*g)
    (at_step : K*(h*(2^h*(s*A))) ≤ 3*B*g) (v : ℕ) :
    AffordableGrowth (x+2^h*(A*v)) K (W+B*v) := by
  have debt : 2^h*(y+s*(A*v)) = s*(x+2^h*(A*v)) + g := by
    nlinarith only [gap]
  refine ⟨h,2^h*(y+s*(A*v)),s,by omega,?_,?_⟩
  · rw [slope_period, slope, shortcutIterate_add_pow, endpt, slope]
  · rw [show 2^h*(y+s*(A*v))-s*(x+2^h*(A*v))=g by omega]
    nlinarith only [at_base,Nat.mul_le_mul_right v at_step]

/-- Original request 2 at parameter 62010 + 2^227 v. -/
def q2Buyer (v : ℕ) := 9144017866 + (9*2^241)*v

theorem q2_certificates (v : ℕ) :
    AffordableGrowth (q2Buyer v) 196609 (q2Buyer v) ∧
    AffordableGrowth (9*q2Buyer v-1) 196609 (q2Buyer v) := by
  constructor
  · have a := translate 138 9144017866 (3^76) 47978 (9*2^103) 9144017866 (9*2^241)
      196609 (2^138*47978-3^76*9144017866)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) v
    convert a using 2 <;> unfold q2Buyer <;> ring
  · have a := translate 241 82296160793 (3^139) 48788 81 9144017866 (9*2^241)
      196609 (2^241*48788-3^139*82296160793)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) v
    have arm : 9*q2Buyer v-1 = 82296160793+2^241*(81*v) := by unfold q2Buyer; omega
    rw [arm]
    exact a

/-- Every member is paid at its actual Sparse rank, including discounted members. -/
theorem q2_paid {P : ℕ → Prop} (v : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (q2Buyer v)) :
    TriplingOneFamilySparseRequests.Q P (q2Buyer v) := by
  have price : q2Buyer v ≤ V (q2Buyer v) := by
    unfold V TriplingOneFamilySparseRequests.rank
    split <;> omega
  have up {x : ℕ} (a : AffordableGrowth x 196609 (q2Buyer v)) :
      AffordableGrowth x 196609 (V (q2Buyer v)) := by
    obtain ⟨h,N,D,h1,h2,h3⟩ := a
    exact ⟨h,N,D,h1,h2,h3.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ price))⟩
  exact sparse inv below (up (q2_certificates v).1) (up (q2_certificates v).2)

end CollatzConjecture.Row314PhysicalMeetingWallet
