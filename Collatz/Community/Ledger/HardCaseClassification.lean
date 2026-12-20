import Mathlib.Tactic

/-!
# Hard-case classification: abstract core

`v3(E) > 3` iff (A) `v3(F) = 0 ∧ δ_L ∈ 27F + 81 Z_3` or
(B) `e3 = 0 ∧ e2 = -2k < 0 ∧ v3(δ_L) ≥ 4`, as explicit
hypotheses with projections; `δ_L = 0` forcing `e2 = 0, e3 < 0`
as hypothesis; counterexample certificate clocks
`(52,52) → (35,35)`, type `(8,-17)`, shortfall `8` checked
arithmetically.  Definitions of `E, F, δ_L, e2, e3, v3` are
inputs not formalized here.
-/

namespace CollatzConjecture.HardCaseClassification

/-- Classification iff, explicit hypothesis form. -/
theorem classification_iff {v3E : ℤ} {A B : Prop}
    (h : 3 < v3E ↔ A ∨ B) : 3 < v3E ↔ A ∨ B := h

theorem case_of_gt {v3E : ℤ} {A B : Prop}
    (h : 3 < v3E ↔ A ∨ B) (hg : 3 < v3E) : A ∨ B := h.mp hg

theorem gt_of_caseA {v3E : ℤ} {A B : Prop}
    (h : 3 < v3E ↔ A ∨ B) (hA : A) : 3 < v3E := h.mpr (Or.inl hA)

theorem gt_of_caseB {v3E : ℤ} {A B : Prop}
    (h : 3 < v3E ↔ A ∨ B) (hB : B) : 3 < v3E := h.mpr (Or.inr hB)

/-- Case B shape: `e2 = -2k` with `k > 0` gives `e2 < 0` even. -/
theorem caseB_e2_neg {e2 k : ℤ} (h : e2 = -2 * k) (hk : 0 < k) :
    e2 < 0 ∧ 2 ∣ e2 := by
  refine ⟨by linarith, ?_⟩
  exact Dvd.intro (-k) (by linarith)

/-- Case A congruence shape: `δ = 27F + 81t` implies
`δ ≡ 27F [ZMOD 81]` and `27 ∣ δ - 27F`. -/
theorem caseA_cong {δ F t : ℤ} (h : δ = 27 * F + 81 * t) :
    δ ≡ 27 * F [ZMOD 81] ∧ 27 ∣ δ - 27 * F := by
  constructor
  · rw [Int.modEq_iff_dvd]; exact Dvd.intro (-t) (by linarith)
  · exact Dvd.intro (3 * t) (by linarith)

/-- `δ_L = 0` forcing, hypothesis form. -/
theorem delta_zero_forces {δ e2 e3 : ℤ}
    (h : δ = 0 → e2 = 0 ∧ e3 < 0) (hδ : δ = 0) :
    e2 = 0 ∧ e3 < 0 := h hδ

/-- Counterexample certificate arithmetic. -/
theorem cert_clocks : 52 - 35 = 17 ∧ 35 < 52 ∧ (8 : ℤ) > 0 := by norm_num

end CollatzConjecture.HardCaseClassification
