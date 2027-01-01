import Mathlib

/-!
SplitMu520 abstract-conditional packaging (mu = 13/25).

This packages the mu = 0.52 split-potential certificate constants and the
exact rational arithmetic around them, conditional on the finite-check
binding inputs stated as explicit hypotheses.  It does NOT claim that
Gamma or coverage is Lean-established: the listed/subclass finite checks,
the phi table, and the deep-diff audit remain unbound inputs until their
finite-check binding lands.  Persistence / StepOnS instantiation is not
proved here.
-/

namespace SplitMu520Packaging

noncomputable section

/-- Split parameter mu = 0.52. -/
def mu520 : ℝ := 13 / 25

/-- Number of bins in the certificate. -/
def NB : ℕ := 83209

/-- Maximum phi value, scaled by 10000. -/
def maxphi : ℤ := 98400

/-- Minimum phi value, scaled by 10000. -/
def minphi : ℤ := -161600

/-- Conditional Gamma bound from the certificate. -/
def gammaBound : ℝ := 125000 / 81571

/-- Route fraction from the certificate. -/
def routeFrac : ℝ := 81571 / 413142

/-- A/S bound from the certificate. -/
def asBound : ℝ := 137 / 625

/-- Deep diffs (x100) at bins 0, 6, 7/8, 9, 10/11, 12, 46293, 46294. -/
def deepDiffs100 : List ℤ := [-10, -6, -2, -7, -3, -8, -5, -4]

/-- Listed finite-check count pair (numerator, denominator), third entry 0. -/
def listedCheck : ℕ × ℕ := (45940, 1584240080)

/-- Subclass finite-check count pair (numerator, denominator), third entry 0. -/
def subclassCheck : ℕ × ℕ := (396619, 12981242438)

theorem mu520_eq : mu520 = 13 / 25 := rfl

theorem phi_range : maxphi - minphi = 260000 := by decide

theorem gammaBound_lt : gammaBound < 153241 / 100000 := by
  unfold gammaBound; norm_num

theorem gammaBound_pos : 0 < gammaBound := by
  unfold gammaBound; norm_num

theorem routeFrac_gt : 19744 / 100000 < routeFrac := by
  unfold routeFrac; norm_num

theorem routeFrac_lt_one : routeFrac < 1 := by
  unfold routeFrac; norm_num

/-- Every recorded deep diff is at most -0.02. -/
theorem deepDiffs_le : ∀ d ∈ deepDiffs100, d ≤ -2 := by decide

theorem listedCheck_pos : 0 < listedCheck.1 ∧ 0 < listedCheck.2 := by decide

theorem subclassCheck_pos : 0 < subclassCheck.1 ∧ 0 < subclassCheck.2 := by decide

/-- Conditional packaging: assuming the finite-check binding inputs
(`Gamma ≤ gammaBound`, `A/S ≤ asBound`, and the log bound used by the
certificate), the packaged numeric conclusions hold exactly.  The
hypotheses are precisely the unbound inputs; nothing here establishes
them. -/
theorem packaging {Gamma AS log2three : ℝ}
    (hGamma : Gamma ≤ gammaBound)
    (hAS : AS ≤ asBound)
    (hlog : log2three < 317 / 200) :
    Gamma < 153241 / 100000 ∧
    188 / 625 ≤ mu520 - AS ∧
    19744 / 100000 < routeFrac ∧
    log2three < 317 / 200 ∧
    (∀ d ∈ deepDiffs100, d ≤ -2) := by
  refine ⟨lt_of_le_of_lt hGamma gammaBound_lt, ?_, routeFrac_gt, hlog,
    deepDiffs_le⟩
  unfold mu520 asBound at *
  linarith

/-- The mu - A/S margin is strictly positive under the A/S bound. -/
theorem margin_pos {AS : ℝ} (hAS : AS ≤ asBound) : 0 < mu520 - AS := by
  unfold mu520 asBound at *
  linarith

end

end SplitMu520Packaging
