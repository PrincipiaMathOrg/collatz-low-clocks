import Mathlib
import Collatz.Community.Ledger.SharpFourPhaseOrders

/- [lean-i] BACKUP do-not-submit until SharpFourPhaseComparisons landed
(queue/account-cap discipline; Orders already landed).
Q(B) 4-phase sequence assembly (lean-a1ad7c370e95): beta of a finite
step sequence over A/C/D/E, append and replicate-block lemmas, and
identification of the 4-phase sequence value with acde at
X=(1/2)^a, Y=(1/2)^g, U=(3/2)^d, V=(3/2)^e.
Abstract only; optimality/Q(B)/Collatz NOT established. -/

namespace SharpFourPhaseSeq

inductive QStep
  | A | C | D | E
deriving DecidableEq

noncomputable def qstep (c : ℝ) : QStep → ℝ → ℝ
  | .A, v => (v - 2) / 2
  | .C, v => (v + c) / 2
  | .D, v => (3 * v + c) / 2
  | .E, v => (3 * v - 2) / 2

noncomputable def qbetaFrom (c : ℝ) : ℝ → List QStep → ℝ
  | v, [] => v
  | v, s :: l => qbetaFrom c (qstep c s v) l

noncomputable def qbeta (c : ℝ) (l : List QStep) : ℝ := qbetaFrom c 0 l

theorem qbetaFrom_append (c : ℝ) (v : ℝ) (l₁ l₂ : List QStep) :
    qbetaFrom c v (l₁ ++ l₂) = qbetaFrom c (qbetaFrom c v l₁) l₂ := by
  induction l₁ generalizing v with
  | nil => rfl
  | cons s l ih => exact ih (v := qstep c s v)

theorem qbeta_append (c : ℝ) (l₁ l₂ : List QStep) :
    qbeta c (l₁ ++ l₂) = qbetaFrom c (qbeta c l₁) l₂ :=
  qbetaFrom_append c 0 l₁ l₂

theorem qbetaFrom_replicate_A (c v : ℝ) (a : ℕ) :
    qbetaFrom c v (List.replicate a QStep.A) =
      SharpFourPhaseOrders.aff ((1 / 2 : ℝ) ^ a) (-2) v := by
  induction a generalizing v with
  | zero => simp [qbetaFrom, SharpFourPhaseOrders.aff]
  | succ n ih =>
    rw [List.replicate_succ]
    show qbetaFrom c (qstep c QStep.A v) (List.replicate n QStep.A) = _
    rw [ih]
    simp only [qstep, SharpFourPhaseOrders.aff, pow_succ]
    ring

theorem qbetaFrom_replicate_C (c v : ℝ) (g : ℕ) :
    qbetaFrom c v (List.replicate g QStep.C) =
      SharpFourPhaseOrders.aff ((1 / 2 : ℝ) ^ g) c v := by
  induction g generalizing v with
  | zero => simp [qbetaFrom, SharpFourPhaseOrders.aff]
  | succ n ih =>
    rw [List.replicate_succ]
    show qbetaFrom c (qstep c QStep.C v) (List.replicate n QStep.C) = _
    rw [ih]
    simp only [qstep, SharpFourPhaseOrders.aff, pow_succ]
    ring

theorem qbetaFrom_replicate_D (c v : ℝ) (d : ℕ) :
    qbetaFrom c v (List.replicate d QStep.D) =
      SharpFourPhaseOrders.aff ((3 / 2 : ℝ) ^ d) (-c) v := by
  induction d generalizing v with
  | zero => simp [qbetaFrom, SharpFourPhaseOrders.aff]
  | succ n ih =>
    rw [List.replicate_succ]
    show qbetaFrom c (qstep c QStep.D v) (List.replicate n QStep.D) = _
    rw [ih]
    simp only [qstep, SharpFourPhaseOrders.aff, pow_succ]
    ring

theorem qbetaFrom_replicate_E (c v : ℝ) (e : ℕ) :
    qbetaFrom c v (List.replicate e QStep.E) =
      SharpFourPhaseOrders.aff ((3 / 2 : ℝ) ^ e) 2 v := by
  induction e generalizing v with
  | zero => simp [qbetaFrom, SharpFourPhaseOrders.aff]
  | succ n ih =>
    rw [List.replicate_succ]
    show qbetaFrom c (qstep c QStep.E v) (List.replicate n QStep.E) = _
    rw [ih]
    simp only [qstep, SharpFourPhaseOrders.aff, pow_succ]
    ring

theorem qbeta_four_phase (c : ℝ) (a g d e : ℕ) :
    qbeta c (List.replicate a QStep.A ++ List.replicate g QStep.C
        ++ List.replicate d QStep.D ++ List.replicate e QStep.E) =
      SharpFourPhaseOrders.acde ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ g)
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ e) c := by
  unfold qbeta SharpFourPhaseOrders.acde
  rw [qbetaFrom_append, qbetaFrom_append, qbetaFrom_append,
    qbetaFrom_replicate_A, qbetaFrom_replicate_C,
    qbetaFrom_replicate_D, qbetaFrom_replicate_E]

end SharpFourPhaseSeq
