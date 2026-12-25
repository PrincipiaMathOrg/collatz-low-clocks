import Mathlib
import Collatz.Community.Ledger.CdeaDeltaNegOneStage1
import Collatz.Community.Ledger.CdeaDeltaNegOneBox

/-! [lean-c] Stage3 identification for lean-2359edef65d1: the abstract
acde/cdea/deac/eacd expressions equal iterated affine block steps
A v = (v-2)/2, C v = (v+c)/2, D v = (3v+c)/2, E v = (3v-2)/2
applied in block order from v0 = 0, with X=(1/2)^a, Y=(1/2)^g,
U=(3/2)^d, V=(3/2)^e.  Matching these step constants to the project's
beta definition is the caller's explicit hypothesis; no ChartAsk claim.
Exact mirror: audit/verify_lean_c_2359_ident.py. -/

namespace CollatzConjecture.CdeaDeltaNegOneIdent
open CollatzConjecture.CdeaDeltaNegOneStage1
open CollatzConjecture.CdeaDeltaNegOneBox

/-- Block step A. -/
noncomputable def stepA (v : ℝ) : ℝ := (v - 2) / 2
/-- Block step C. -/
noncomputable def stepC (c v : ℝ) : ℝ := (v + c) / 2
/-- Block step D. -/
noncomputable def stepD (c v : ℝ) : ℝ := (3 * v + c) / 2
/-- Block step E. -/
noncomputable def stepE (v : ℝ) : ℝ := (3 * v - 2) / 2

theorem iter_stepA (a : ℕ) (v : ℝ) :
    stepA^[a] v = (1/2 : ℝ)^a * v - 2 * (1 - (1/2 : ℝ)^a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [stepA]
    rw [pow_succ]
    ring

theorem iter_stepC (c : ℝ) (g : ℕ) (v : ℝ) :
    (stepC c)^[g] v = (1/2 : ℝ)^g * v + c * (1 - (1/2 : ℝ)^g) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [stepC]
    rw [pow_succ]
    ring

theorem iter_stepD (c : ℝ) (d : ℕ) (v : ℝ) :
    (stepD c)^[d] v = (3/2 : ℝ)^d * v - c * (1 - (3/2 : ℝ)^d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [stepD]
    rw [pow_succ]
    ring

theorem iter_stepE (e : ℕ) (v : ℝ) :
    stepE^[e] v = (3/2 : ℝ)^e * v + 2 * (1 - (3/2 : ℝ)^e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [stepE]
    rw [pow_succ]
    ring

theorem acde_eq_iter (a g d e : ℕ) (c : ℝ) :
    acde ((1/2 : ℝ)^a) ((1/2 : ℝ)^g) ((3/2 : ℝ)^d) ((3/2 : ℝ)^e) c
      = stepE^[e] ((stepD c)^[d] ((stepC c)^[g] (stepA^[a] 0))) := by
  rw [iter_stepA, iter_stepC, iter_stepD, iter_stepE]
  unfold acde
  ring

theorem cdea_eq_iter (a g d e : ℕ) (c : ℝ) :
    cdea ((1/2 : ℝ)^a) ((1/2 : ℝ)^g) ((3/2 : ℝ)^d) ((3/2 : ℝ)^e) c
      = stepA^[a] (stepE^[e] ((stepD c)^[d] ((stepC c)^[g] 0))) := by
  rw [iter_stepC, iter_stepD, iter_stepE, iter_stepA]
  unfold cdea
  ring

theorem deac_eq_iter (a g d e : ℕ) (c : ℝ) :
    deac ((1/2 : ℝ)^a) ((1/2 : ℝ)^g) ((3/2 : ℝ)^d) ((3/2 : ℝ)^e) c
      = (stepC c)^[g] (stepA^[a] (stepE^[e] ((stepD c)^[d] 0))) := by
  rw [iter_stepD, iter_stepE, iter_stepA, iter_stepC]
  unfold deac
  ring

theorem eacd_eq_iter (a g d e : ℕ) (c : ℝ) :
    eacd ((1/2 : ℝ)^a) ((1/2 : ℝ)^g) ((3/2 : ℝ)^d) ((3/2 : ℝ)^e) c
      = (stepD c)^[d] ((stepC c)^[g] (stepA^[a] (stepE^[e] 0))) := by
  rw [iter_stepE, iter_stepA, iter_stepC, iter_stepD]
  unfold eacd
  ring

end CollatzConjecture.CdeaDeltaNegOneIdent
