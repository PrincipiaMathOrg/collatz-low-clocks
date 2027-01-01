import Mathlib

/-!
Abstract exact-steps DP potential arithmetic.

A finite-horizon dynamic program over an abstract state type: from
state `s` one may move to any `s' ∈ moves s`, collecting nonnegative
reward `cost s s'`, or stop (reward `0`). The value `V t s` is the
best total reward in at most `t` steps, defined by the recurrence
`V 0 s = 0`, `V (t+1) s = max (0, max_{s' ∈ moves s} (cost s s' + V t s'))`.

This is the arithmetic core of potentials of the shape
`H[D][Q][t] = max_{d,q} (gamma(d)/2^(D-LQ) + H[D+d][Q+q][t-1])`:
we prove `t`-monotonicity `V t s ≤ V (t+1) s`, nonnegativity, the
one-step Bellman inequalities, and the crude horizon bound
`V t s ≤ t * c` when every step reward is at most `c`.

Honest scope: abstract recurrence arithmetic only. The concrete
`(179, 306)` grid, gamma weights, `L = log2 (3/2)` enclosure, the
numeric bound `H[0][0][60] ≤ 43.63`, and any Word/Below/DFS closure
are explicit open links, not proved here.
-/

namespace CollatzConjecture.ExactStepsDPPotential

open Finset

variable {σ : Type*} [DecidableEq σ]
variable (moves : σ → Finset σ) (cost : σ → σ → ℚ)

/-- Best total reward in at most `t` steps from `s`. -/
def V : ℕ → σ → ℚ
  | 0, _ => 0
  | t + 1, s =>
      (insert 0 ((moves s).image fun s' => cost s s' + V t s')).max'
        (by simp)

theorem V_zero (s : σ) : V moves cost 0 s = 0 := rfl

theorem V_succ (t : ℕ) (s : σ) :
    V moves cost (t + 1) s =
      (insert 0 ((moves s).image fun s' => cost s s' + V moves cost t s')).max'
        (by simp) := rfl

/-- Stopping is always allowed: values are nonnegative. -/
theorem V_nonneg (t : ℕ) (s : σ) : 0 ≤ V moves cost t s := by
  cases t with
  | zero => simp [V_zero]
  | succ t =>
    rw [V_succ moves cost t s]
    exact Finset.le_max' _ _ (by simp)

/-- Bellman upper bound: every one-step candidate is at most the value. -/
theorem candidate_le_V_succ (t : ℕ) {s s' : σ} (hs' : s' ∈ moves s) :
    cost s s' + V moves cost t s' ≤ V moves cost (t + 1) s := by
  rw [V_succ moves cost t s]
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s', hs', rfl⟩)

/-- `t`-monotonicity: more steps never hurt. -/
theorem V_mono (t : ℕ) (s : σ) :
    V moves cost t s ≤ V moves cost (t + 1) s := by
  induction t generalizing s with
  | zero =>
    rw [V_zero]
    exact V_nonneg moves cost 1 s
  | succ t ih =>
    rw [V_succ moves cost t s]
    apply Finset.max'_le
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨s', hs', rfl⟩
    · exact V_nonneg moves cost (t + 2) s
    · have h1 : cost s s' + V moves cost t s'
          ≤ cost s s' + V moves cost (t + 1) s' := by
        have := ih s'
        linarith
      exact le_trans h1 (candidate_le_V_succ moves cost (t + 1) hs')

/-- Monotonicity in the horizon, general form. -/
theorem V_mono_of_le {t u : ℕ} (h : t ≤ u) (s : σ) :
    V moves cost t s ≤ V moves cost u s := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : V moves cost t s ≤ V moves cost (t + k) s :=
      ih (Nat.le_add_right t k)
    have h2 := V_mono moves cost (t + k) s
    have heq : t + (k + 1) = t + k + 1 := by omega
    rw [heq]
    exact le_trans h1 h2

/-- Crude horizon bound: step rewards at most `c` give `V t s ≤ t * c`
(for `c ≥ 0`). -/
theorem V_le_horizon_mul {c : ℚ} (hc : 0 ≤ c)
    (hcost : ∀ s s', cost s s' ≤ c) (t : ℕ) (s : σ) :
    V moves cost t s ≤ t * c := by
  induction t generalizing s with
  | zero => simp [V_zero]
  | succ t ih =>
    rw [V_succ moves cost t s]
    apply Finset.max'_le
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨s', _, rfl⟩
    · have : (0 : ℚ) ≤ (t + 1 : ℕ) * c := by positivity
      exact this
    · have h1 := ih s'
      have h2 := hcost s s'
      have hcast : ((t + 1 : ℕ) : ℚ) = t + 1 := by push_cast; ring
      rw [hcast]
      linarith

end CollatzConjecture.ExactStepsDPPotential
