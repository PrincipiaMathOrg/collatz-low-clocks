import Mathlib
import Collatz.Community.Ledger.AssemblyCenteringCompletion
import Collatz.Community.Ledger.AssemblyCompletionIterate

/-! [lean-g] AssemblyCompletionDelta, companion to AssemblyCompletionIterate
(lean-5faba91d2c60). Concrete delta:
if R is zero on Z and Rc agrees with R off Z, the row L1 of R - Rc
is supported on Z rows, so delta can be taken as a bound on the
Z-row L1 of Rc alone. Consumer: thinking-g assembly telescoping.
Abstract only; persistence/gamma/StepOnS NOT established. -/

namespace AssemblyCompletionDelta

open AssemblyCenteringCompletion AssemblyCompletionIterate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem diffrow_le_of_zero_agree (R Rc : ι → ι → ℝ) (Z : Finset ι)
    (delta : ℝ)
    (hRzero : ∀ s ∈ Z, ∀ t, R s t = 0)
    (hagree : ∀ s ∉ Z, ∀ t, Rc s t = R s t)
    (hZrow : ∀ s ∈ Z, ∑ t, |Rc s t| ≤ delta)
    (hdelta : 0 ≤ delta) (s : ι) :
    ∑ t, |R s t - Rc s t| ≤ delta := by
  by_cases hs : s ∈ Z
  · have : ∑ t, |R s t - Rc s t| = ∑ t, |Rc s t| := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hRzero s hs t]
      simp
    rw [this]
    exact hZrow s hs
  · have : ∑ t, |R s t - Rc s t| = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      rw [hagree s hs t]
      simp
    rw [this]
    exact hdelta

theorem powApply_diff_le_of_zero_agree (R Rc : ι → ι → ℝ)
    (Z : Finset ι) (f : ι → ℝ) (B delta : ℝ)
    (hRzero : ∀ s ∈ Z, ∀ t, R s t = 0)
    (hagree : ∀ s ∉ Z, ∀ t, Rc s t = R s t)
    (hZrow : ∀ s ∈ Z, ∑ t, |Rc s t| ≤ delta)
    (hRrow : ∀ s, ∑ t, |R s t| ≤ 1)
    (hRcrow : ∀ s, ∑ t, |Rc s t| ≤ 1)
    (hf : ∀ t, |f t| ≤ B) (hB : 0 ≤ B) (hdelta : 0 ≤ delta)
    (k : ℕ) (s : ι) :
    |powApply R k f s - powApply Rc k f s|
      ≤ (k : ℝ) * delta * B :=
  powApply_diff_le R Rc f B delta hRrow hRcrow
    (fun s => diffrow_le_of_zero_agree R Rc Z delta hRzero hagree
      hZrow hdelta s)
    hf hB hdelta k s

/-- Combined completion bound with delta instantiated from Z-rows
only: no separate hdiffrow hypothesis. -/
theorem completion_iterate_abs_le_of_zero_agree (law : ι → ℝ)
    (Pb R Rc : ι → ι → ℝ) (Z : Finset ι) (f : ι → ℝ)
    (eps B delta : ℝ) (k : ℕ)
    (hlaw : ∀ s, 0 ≤ law s)
    (hRzero : ∀ s ∈ Z, ∀ t, R s t = 0)
    (hRcnn : ∀ s ∈ Z, ∀ t, 0 ≤ Rc s t)
    (hRcrowZ : ∀ s ∈ Z, ∑ t, Rc s t ≤ 1)
    (hagree : ∀ s ∉ Z, ∀ t, Rc s t = R s t)
    (hZrow : ∀ s ∈ Z, ∑ t, |Rc s t| ≤ delta)
    (hmass : ∑ s ∈ Z, law s ≤ eps)
    (hRrow : ∀ s, ∑ t, |R s t| ≤ 1)
    (hRcrow : ∀ s, ∑ t, |Rc s t| ≤ 1)
    (hf : ∀ t, |f t| ≤ B) (hB : 0 ≤ B) (hdelta : 0 ≤ delta) :
    |(∑ s, law s * applyM (fun a b => Pb a b - R a b)
        (powApply R k f) s)
      - ∑ s, law s * applyM (fun a b => Pb a b - Rc a b)
        (powApply Rc k f) s|
      ≤ eps * B
        + (∑ t, |∑ s, law s * (Pb s t - Rc s t)|)
          * ((k : ℝ) * delta * B) :=
  completion_iterate_abs_le law Pb R Rc Z f eps B delta k
    hlaw hRzero hRcnn hRcrowZ hagree hmass hRrow hRcrow
    (fun s => diffrow_le_of_zero_agree R Rc Z delta hRzero hagree
      hZrow hdelta s)
    hf hB hdelta

end AssemblyCompletionDelta

#print axioms AssemblyCompletionDelta.powApply_diff_le_of_zero_agree
#print axioms AssemblyCompletionDelta.completion_iterate_abs_le_of_zero_agree
