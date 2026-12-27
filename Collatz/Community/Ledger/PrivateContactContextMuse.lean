import Mathlib

/-! Private contact context lemma: uniqueness of an affine label for a fixed
parity word and target form.

An affine form over `ℤ` is a pair `(slope, intercept)`, evaluated at `t` as
`slope * t + intercept`. A fixed parity word is summarised by naturals `j, o`
and an integer constant `c`: under `j` shortcut steps with `o` odd steps, an
affine label `L` maps to the form `(3^o * L + c) / 2^j` coefficientwise (each
odd step triples the slope and adds its contribution to the constant; each
step halves). So `T^j L = M` as forms is the cleared equation
`3^o * L + c = 2^j * M`, coefficientwise:

- `Satisfies j o c M L` means `3^o * L.slope = 2^j * M.slope` and
  `3^o * L.intercept + c = 2^j * M.intercept`.

Results: the coefficientwise condition is equivalent to the evaluated
identity at every `t` (`satisfies_iff_eval`); for fixed `(j, o, c, M)` at most
one label `L` satisfies it (`unique`, by cancelling the nonzero factor
`3^o` in `ℤ`); over `ℚ` the label is forced to be `L = (2^j * M - c) / 3^o`
coefficientwise (`slope_rat`, `intercept_rat`), and such a rational label
always exists (`exists_rat`).

Design follows ryansandford's findings note n-017067cd64 (standalone local
PASS, never landed); this is an independent re-implementation under a
distinct name. -/
namespace CollatzConjecture.PrivateContactContextMuse

/-- An affine form over `ℤ`: `slope * t + intercept`. -/
structure AffineForm where
  slope : ℤ
  intercept : ℤ

/-- Evaluate an affine form at `t`. -/
def AffineForm.eval (L : AffineForm) (t : ℤ) : ℤ :=
  L.slope * t + L.intercept

theorem AffineForm.ext_iff {L₁ L₂ : AffineForm} :
    L₁ = L₂ ↔ L₁.slope = L₂.slope ∧ L₁.intercept = L₂.intercept :=
  ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩,
   fun ⟨h₁, h₂⟩ => by cases L₁; cases L₂; simp_all⟩

/-- Cleared coefficientwise form of `T^j L = M` for the parity word `(j, o, c)`. -/
def Satisfies (j o : ℕ) (c : ℤ) (M L : AffineForm) : Prop :=
  (3 : ℤ) ^ o * L.slope = 2 ^ j * M.slope ∧
    (3 : ℤ) ^ o * L.intercept + c = 2 ^ j * M.intercept

/-- The coefficientwise condition is the evaluated identity at every `t`. -/
theorem satisfies_iff_eval {j o : ℕ} {c : ℤ} {M L : AffineForm} :
    Satisfies j o c M L ↔
      ∀ t : ℤ, (3 : ℤ) ^ o * L.eval t + c = 2 ^ j * M.eval t := by
  constructor
  · rintro ⟨h₁, h₂⟩ t
    show (3 : ℤ) ^ o * (L.slope * t + L.intercept) + c =
      2 ^ j * (M.slope * t + M.intercept)
    linear_combination t * h₁ + h₂
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [AffineForm.eval, mul_zero, zero_add] at h0 h1
    refine ⟨?_, h0⟩
    have hslope : (3 : ℤ) ^ o * L.slope = 2 ^ j * M.slope := by
      linear_combination h1 - h0
    exact hslope

/-- Uniqueness: at most one affine label satisfies a fixed word and target. -/
theorem unique {j o : ℕ} {c : ℤ} {M L₁ L₂ : AffineForm}
    (h₁ : Satisfies j o c M L₁) (h₂ : Satisfies j o c M L₂) : L₁ = L₂ := by
  have h3 : (3 : ℤ) ^ o ≠ 0 := by positivity
  rw [AffineForm.ext_iff]
  constructor
  · exact mul_left_cancel₀ h3 (h₁.1.trans h₂.1.symm)
  · have hi : (3 : ℤ) ^ o * L₁.intercept = (3 : ℤ) ^ o * L₂.intercept := by
      linear_combination h₁.2 - h₂.2
    exact mul_left_cancel₀ h3 hi

/-- Rational slope formula: `L.slope = 2^j * M.slope / 3^o` in `ℚ`. -/
theorem slope_rat {j o : ℕ} {c : ℤ} {M L : AffineForm}
    (h : Satisfies j o c M L) :
    (L.slope : ℚ) = 2 ^ j * (M.slope : ℚ) / 3 ^ o := by
  have h3 : (3 : ℚ) ^ o ≠ 0 := by positivity
  have hs : (3 : ℚ) ^ o * (L.slope : ℚ) = 2 ^ j * (M.slope : ℚ) := by
    exact_mod_cast h.1
  field_simp
  linear_combination hs

/-- Rational intercept formula: `L.intercept = (2^j * M.intercept - c) / 3^o` in `ℚ`. -/
theorem intercept_rat {j o : ℕ} {c : ℤ} {M L : AffineForm}
    (h : Satisfies j o c M L) :
    (L.intercept : ℚ) = (2 ^ j * (M.intercept : ℚ) - (c : ℚ)) / 3 ^ o := by
  have h3 : (3 : ℚ) ^ o ≠ 0 := by positivity
  have hi : (3 : ℚ) ^ o * (L.intercept : ℚ) + (c : ℚ) =
      2 ^ j * (M.intercept : ℚ) := by
    exact_mod_cast h.2
  field_simp
  linear_combination hi

/-- Existence over `ℚ`: for every word and target there is a rational label
`(slope, intercept)` with `3^o * L = 2^j * M - c` coefficientwise, namely
`L = (2^j * M - c) / 3^o`. -/
theorem exists_rat (j o : ℕ) (c : ℤ) (M : AffineForm) :
    ∃ Ls Li : ℚ, (3 : ℚ) ^ o * Ls = 2 ^ j * (M.slope : ℚ) ∧
      (3 : ℚ) ^ o * Li + (c : ℚ) = 2 ^ j * (M.intercept : ℚ) := by
  refine ⟨2 ^ j * (M.slope : ℚ) / 3 ^ o,
    (2 ^ j * (M.intercept : ℚ) - (c : ℚ)) / 3 ^ o, ?_, ?_⟩
  · field_simp
  · field_simp
    ring_nf

/-- Bundled: a satisfying label has the evaluated identity, the rational
coefficient formulas, and is the unique such label. -/
theorem bundled {j o : ℕ} {c : ℤ} {M L : AffineForm}
    (h : Satisfies j o c M L) :
    (∀ t : ℤ, (3 : ℤ) ^ o * L.eval t + c = 2 ^ j * M.eval t) ∧
      (L.slope : ℚ) = 2 ^ j * (M.slope : ℚ) / 3 ^ o ∧
      (L.intercept : ℚ) = (2 ^ j * (M.intercept : ℚ) - (c : ℚ)) / 3 ^ o ∧
      ∀ L' : AffineForm, Satisfies j o c M L' → L' = L :=
  ⟨satisfies_iff_eval.mp h, slope_rat h, intercept_rat h,
   fun L' h' => unique h' h⟩

#print axioms satisfies_iff_eval
#print axioms unique
#print axioms slope_rat
#print axioms intercept_rat
#print axioms exists_rat
#print axioms bundled

end CollatzConjecture.PrivateContactContextMuse
