import Mathlib
import Collatz.Community.Ledger.PsiPotential
import Collatz.Community.Ledger.PsiPruning

/-!
# PsiPotential-to-PsiPruning step bridge (delegate lean-7e49de4ef192)

`PsiPruning.psi_pruning_flag` / `psi_pruning_nonflag`
(Collatz/Community/Ledger/PsiPruning.lean) take the Psi step formula
as an abstract hypothesis `hstep` for a real sequence `Psi` with
heights `(3:ℝ) ^ (x t)`, `x t = o t - p3 * t`, `p3 = log 2 / log 3`.
`PsiPotential.psi_step` (Collatz/Community/Ledger/PsiPotential.lean)
proves the same formula over `ℚ` with `height o t = 3^o / 2^t`.
This file closes the gap between them:

(1) `height_cast`: `((height o t : ℚ) : ℝ) = 3 ^ ((o:ℝ) - p3 * t)`,
    using `PsiPruning.three_rpow_p3 : (3:ℝ) ^ p3 = 2`.
(2) `psi_step_real`: the real cast of `PsiPotential.Psi` satisfies
    the `hstep` formula at a single step, given letters `a, b <= 1`,
    grade `g = 3 + o' - o`, and the explicit e-transition hypothesis
    `PsiPotential.ETransition g a b e e'`.
(3) `psi_seq_hstep`: sequence packaging — for ones sequences
    `o, o'`, letter sequences `a, b` with `o (t+1) = o t + a t`,
    `o' (t+1) = o' t + b t`, and offset sequence `e` satisfying
    `ETransition (3 + o' t - o t) (a t) (b t) (e t) (e (t+1))` at
    every step, `Psi_seq t := ((Psi (3 + o' t - o t) (e t) (o t)
    (o' t) t : ℚ) : ℝ)` satisfies PsiPruning's `hstep` form with
    `x t = o t - p3 * t`, `x' t = o' t - p3 * t`.
(4) `psi_pruning_flag_of_eTransition`: `PsiPruning.psi_pruning_flag`
    applied to `Psi_seq`, so the flag pruning bound
    `Psi_seq 0 <= cC * r + kK * log (3 ^ (x' 0))` holds given only
    PsiPruning's remaining explicit hypotheses (letter/survival/
    initial-height/merge) plus the e-transitions — the step formula
    itself is no longer a hypothesis.

Not claimed: the e-transitions for any concrete pair process (they
remain the explicit hypothesis, as in PsiPotential), survival or
merge for any concrete state, the finite DP enumeration, flag
existence, S cover / StepOnS, pointwise `Q(B)`, callbacks, ChartAsk.
-/

namespace CollatzConjecture.PsiStepBridge

open CollatzConjecture.PsiPotential CollatzConjecture.PsiPruning

/-- (1) Rational height casts to the real rpow height:
`3^o / 2^t = 3 ^ (o - p3 * t)` since `3 ^ p3 = 2`. -/
theorem height_cast (o t : ℕ) :
    ((height o t : ℚ) : ℝ) = (3 : ℝ) ^ ((o : ℝ) - p3 * t) := by
  unfold height
  push_cast
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast]
  congr 1
  have h : (3 : ℝ) ^ (p3 * t) = ((3 : ℝ) ^ p3) ^ t := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ p3) t,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  rw [h, three_rpow_p3]

/-- (2) Single-step real form of `PsiPotential.psi_step`, matching
PsiPruning's `hstep` right-hand side with `x = o - p3 * t`,
`x' = o' - p3 * t`. -/
theorem psi_step_real {g e e' : ℤ} {a b o o' t : ℕ}
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hg : g = 3 + (o' : ℤ) - (o : ℤ))
    (htr : ETransition g a b e e') :
    ((Psi (g + (b : ℤ) - (a : ℤ)) e' (o + a) (o' + b) (t + 1) : ℚ) : ℝ)
        - ((Psi g e o o' t : ℚ) : ℝ)
      = (if a = 0 then 27 / (3 : ℝ) ^ ((o : ℝ) - p3 * t) else 0)
        - (if b = 0 then 1 / (3 : ℝ) ^ ((o' : ℝ) - p3 * t) else 0) := by
  have h := psi_step (t := t) ha hb hg htr
  have hcast : (((Psi (g + (b : ℤ) - (a : ℤ)) e' (o + a) (o' + b) (t + 1)
        - Psi g e o o' t : ℚ)) : ℝ)
      = ((if a = 0 then 27 / height o t else 0)
        - (if b = 0 then 1 / height o' t else 0) : ℚ) := by
    rw [h]
  rw [Rat.cast_sub] at hcast
  rw [hcast]
  by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;>
    simp [ha0, hb0, height_cast]

/-- The real Psi sequence along a pair process with ones sequences
`o, o'` and offset sequence `e`. -/
noncomputable def Psi_seq (o o' : ℕ → ℕ) (e : ℕ → ℤ) (t : ℕ) : ℝ :=
  ((Psi (3 + (o' t : ℤ) - (o t : ℤ)) (e t) (o t) (o' t) t : ℚ) : ℝ)

/-- (3) `Psi_seq` satisfies PsiPruning's `hstep` form, given letter
bounds, ones updates, and the e-transition at every step. -/
theorem psi_seq_hstep {o o' a b : ℕ → ℕ} {e : ℕ → ℤ}
    (ha : ∀ t, a t ≤ 1) (hb : ∀ t, b t ≤ 1)
    (ho : ∀ t, o (t + 1) = o t + a t)
    (ho' : ∀ t, o' (t + 1) = o' t + b t)
    (htr : ∀ t, ETransition (3 + (o' t : ℤ) - (o t : ℤ))
      (a t) (b t) (e t) (e (t + 1)))
    (r : ℕ) :
    ∀ t < r, Psi_seq o o' e (t + 1) - Psi_seq o o' e t
      = (if a t = 0 then 27 / (3 : ℝ) ^ ((o t : ℝ) - p3 * t) else 0)
        - (if b t = 0 then 1 / (3 : ℝ) ^ ((o' t : ℝ) - p3 * t) else 0) := by
  intro t _
  have h := psi_step_real (t := t) (ha t) (hb t) rfl (htr t)
  unfold Psi_seq
  rw [ho t, ho' t]
  have hgrade : 3 + ((o' t + b t : ℕ) : ℤ) - ((o t + a t : ℕ) : ℤ)
      = 3 + (o' t : ℤ) - (o t : ℤ) + (b t : ℤ) - (a t : ℤ) := by
    push_cast
    ring
  rw [hgrade]
  exact h

/-- (4) Flag pruning bound for `Psi_seq` with the step formula
discharged: only PsiPruning's remaining hypotheses (letters,
`x'` drift, survival, initial height, merge `Psi_seq r = 0`) and the
e-transitions are assumed. -/
theorem psi_pruning_flag_of_eTransition {o o' a b : ℕ → ℕ} {e : ℕ → ℤ}
    {r : ℕ}
    (ha : ∀ t, a t ≤ 1) (hb : ∀ t, b t ≤ 1)
    (hb01 : ∀ t, b t = 0 ∨ b t = 1)
    (ho : ∀ t, o (t + 1) = o t + a t)
    (ho' : ∀ t, o' (t + 1) = o' t + b t)
    (htr : ∀ t, ETransition (3 + (o' t : ℤ) - (o t : ℤ))
      (a t) (b t) (e t) (e (t + 1)))
    (hsurv' : ∀ t, 1 < (3 : ℝ) ^ ((o' (t + 1) : ℝ) - p3 * (t + 1)))
    (hH'0 : 1 ≤ (3 : ℝ) ^ ((o' 0 : ℝ) - p3 * 0))
    (hmerge : Psi_seq o o' e r = 0) :
    Psi_seq o o' e 0
      ≤ cC * r + kK * Real.log ((3 : ℝ) ^ ((o' 0 : ℝ) - p3 * 0)) := by
  apply psi_pruning_flag (x := fun t => (o t : ℝ) - p3 * t)
    (x' := fun t => (o' t : ℝ) - p3 * t)
    (a := a) (b := b) (Psi := Psi_seq o o' e) (r := r) hb01 _ _ _ _ hmerge
  · intro t
    rw [ho' t]
    push_cast
    ring
  · intro t
    have h := hsurv' t
    convert h using 2
    push_cast
    ring
  · have h := hH'0
    convert h using 2
    simp
  · intro t ht
    have h := psi_seq_hstep ha hb ho ho' htr r t ht
    convert h using 2

#print axioms height_cast
#print axioms psi_step_real
#print axioms psi_seq_hstep
#print axioms psi_pruning_flag_of_eTransition

end CollatzConjecture.PsiStepBridge
