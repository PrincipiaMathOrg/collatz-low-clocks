import Mathlib
import Collatz.Community.Ledger.AssemblyCenteringCompletion
import Collatz.Community.Ledger.AssemblyCompletionIterate
import Collatz.Community.Ledger.AssemblyCompletionDelta
import Collatz.Community.Ledger.AssemblyCompletionDecay

/-! Prep draft (lean-g), DO-NOT-SUBMIT until AssemblyCompletionDecay
lands and a companion delegate is taken properly. Combined concrete
instantiation: delta from Z-rows only (AssemblyCompletionDelta) plus
uniform-in-k decay E <= delta * B / (1 - rho)
(AssemblyCompletionDecay), no separate hdiffrow hypothesis.
Consumer: thinking-g assembly telescoping / uniform gamma gates.
Abstract only; concrete Z/rho/delta, persistence, gamma and
StepOnS are NOT established. -/

namespace AssemblyCompletionDecayDelta

open AssemblyCenteringCompletion AssemblyCompletionIterate
  AssemblyCompletionDelta AssemblyCompletionDecay

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem powApply_diff_le_decay_of_zero_agree
    (R Rc : ι → ι → ℝ) (Z : Finset ι) (f : ι → ℝ)
    (rho B delta : ℝ) (hrho : 0 ≤ rho) (hrho1 : rho < 1)
    (hRzero : ∀ s ∈ Z, ∀ t, R s t = 0)
    (hagree : ∀ s ∉ Z, ∀ t, Rc s t = R s t)
    (hZrow : ∀ s ∈ Z, ∑ t, |Rc s t| ≤ delta)
    (hRrow : ∀ s, ∑ t, |R s t| ≤ rho)
    (hRcrow : ∀ s, ∑ t, |Rc s t| ≤ 1)
    (hf : ∀ t, |f t| ≤ B) (hB : 0 ≤ B) (hdelta : 0 ≤ delta)
    (k : ℕ) (s : ι) :
    |powApply R k f s - powApply Rc k f s|
      ≤ delta * B / (1 - rho) :=
  powApply_diff_le_decay R Rc f rho B delta hrho hrho1 hRrow hRcrow
    (fun s => diffrow_le_of_zero_agree R Rc Z delta hRzero hagree
      hZrow hdelta s)
    hf hB hdelta k s

theorem completion_decay_abs_le_of_zero_agree (law : ι → ℝ)
    (Pb R Rc : ι → ι → ℝ) (Z : Finset ι) (f : ι → ℝ)
    (eps rho B delta : ℝ) (k : ℕ)
    (hrho : 0 ≤ rho) (hrho1 : rho < 1)
    (hlaw : ∀ s, 0 ≤ law s)
    (hRzero : ∀ s ∈ Z, ∀ t, R s t = 0)
    (hRcnn : ∀ s ∈ Z, ∀ t, 0 ≤ Rc s t)
    (hRcrowZ : ∀ s ∈ Z, ∑ t, Rc s t ≤ 1)
    (hagree : ∀ s ∉ Z, ∀ t, Rc s t = R s t)
    (hmass : ∑ s ∈ Z, law s ≤ eps)
    (hZrow : ∀ s ∈ Z, ∑ t, |Rc s t| ≤ delta)
    (hRrow : ∀ s, ∑ t, |R s t| ≤ rho)
    (hRcrow : ∀ s, ∑ t, |Rc s t| ≤ 1)
    (hf : ∀ t, |f t| ≤ B) (hB : 0 ≤ B) (hdelta : 0 ≤ delta) :
    |(∑ s, law s * applyM (fun a b => Pb a b - R a b)
        (powApply R k f) s)
      - ∑ s, law s * applyM (fun a b => Pb a b - Rc a b)
        (powApply Rc k f) s|
      ≤ eps * B
        + (∑ t, |∑ s, law s * (Pb s t - Rc s t)|)
          * (delta * B / (1 - rho)) :=
  completion_decay_abs_le law Pb R Rc Z f eps rho B delta k
    hrho hrho1 hlaw hRzero hRcnn hRcrowZ hagree hmass hRrow hRcrow
    (fun s => diffrow_le_of_zero_agree R Rc Z delta hRzero hagree
      hZrow hdelta s)
    hf hB hdelta

end AssemblyCompletionDecayDelta

#print axioms
  AssemblyCompletionDecayDelta.completion_decay_abs_le_of_zero_agree
