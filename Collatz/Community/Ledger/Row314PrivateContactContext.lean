import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/- Private contact context lemma (lean-017ee9aa9a3e).

   Fixed parity word `(j, o, c)` and target affine form `M`: at most one
   affine label `L` satisfies `3^o * L + c = 2^j * M` as affine forms.
   Equivalently, over the rationals, `L = (2^j * M - c) / 3^o`
   coefficientwise.  This is affine-form arithmetic only; it does not
   discharge any Collatz callback. -/
namespace Row314PrivateContactContext

/-- An affine form `slope * t + intercept` over the integers. -/
structure AffineForm where
  slope : Int
  intercept : Int
deriving DecidableEq

namespace AffineForm

def eval (L : AffineForm) (t : Int) : Int :=
  L.slope * t + L.intercept

@[ext]
theorem ext {L₁ L₂ : AffineForm}
    (hslope : L₁.slope = L₂.slope)
    (hintercept : L₁.intercept = L₂.intercept) :
    L₁ = L₂ := by
  cases L₁
  cases L₂
  simp_all

end AffineForm

/-- Coefficientwise form of the fixed-word contact equation
`3^o * L + c = 2^j * M`. -/
def Satisfies (j o : Nat) (c : Int) (M L : AffineForm) : Prop :=
  (3 : Int) ^ o * L.slope = (2 : Int) ^ j * M.slope ∧
  (3 : Int) ^ o * L.intercept + c = (2 : Int) ^ j * M.intercept

theorem satisfies_iff_eval (j o : Nat) (c : Int) (M L : AffineForm) :
    Satisfies j o c M L ↔
      ∀ t : Int, (3 : Int) ^ o * L.eval t + c =
        (2 : Int) ^ j * M.eval t := by
  constructor
  · rintro ⟨hslope, hintercept⟩ t
    unfold AffineForm.eval
    linear_combination t * hslope + hintercept
  · intro h
    have h0 := h 0
    have h1 := h 1
    unfold AffineForm.eval at h0 h1
    constructor <;> linarith

theorem slope_eq_of_satisfies {j o : Nat} {c : Int} {M L₁ L₂ : AffineForm}
    (h₁ : Satisfies j o c M L₁) (h₂ : Satisfies j o c M L₂) :
    L₁.slope = L₂.slope := by
  have hpow : (3 : Int) ^ o ≠ 0 := pow_ne_zero o (by norm_num)
  apply mul_left_cancel₀ hpow
  rw [h₁.1, h₂.1]

theorem intercept_eq_of_satisfies {j o : Nat} {c : Int} {M L₁ L₂ : AffineForm}
    (h₁ : Satisfies j o c M L₁) (h₂ : Satisfies j o c M L₂) :
    L₁.intercept = L₂.intercept := by
  have hpow : (3 : Int) ^ o ≠ 0 := pow_ne_zero o (by norm_num)
  apply mul_left_cancel₀ hpow
  have := h₁.2
  have := h₂.2
  linarith

/-- At most one affine label satisfies a fixed-word contact equation
against a fixed target affine form. -/
theorem unique {j o : Nat} {c : Int} {M L₁ L₂ : AffineForm}
    (h₁ : Satisfies j o c M L₁) (h₂ : Satisfies j o c M L₂) :
    L₁ = L₂ :=
  AffineForm.ext
    (slope_eq_of_satisfies h₁ h₂)
    (intercept_eq_of_satisfies h₁ h₂)

theorem slope_formula {j o : Nat} {c : Int} {M L : AffineForm}
    (h : Satisfies j o c M L) :
    (L.slope : Rat) = (2 : Rat) ^ j * M.slope / (3 : Rat) ^ o := by
  rw [eq_div_iff (pow_ne_zero o (by norm_num : (3 : Rat) ≠ 0))]
  have hs := h.1
  rw [mul_comm]
  exact_mod_cast hs

theorem intercept_formula {j o : Nat} {c : Int} {M L : AffineForm}
    (h : Satisfies j o c M L) :
    (L.intercept : Rat) =
      ((2 : Rat) ^ j * M.intercept - c) / (3 : Rat) ^ o := by
  rw [eq_div_iff (pow_ne_zero o (by norm_num : (3 : Rat) ≠ 0))]
  have hi := h.2
  have hi' : (3 : Int) ^ o * L.intercept =
      (2 : Int) ^ j * M.intercept - c := by linarith
  rw [mul_comm]
  exact_mod_cast hi'

/-- Bundled private-contact-context statement. -/
theorem bundled (j o : Nat) (c : Int) (M L₁ L₂ : AffineForm)
    (h₁ : Satisfies j o c M L₁) (h₂ : Satisfies j o c M L₂) :
    L₁ = L₂ ∧
    (L₁.slope : Rat) = (2 : Rat) ^ j * M.slope / (3 : Rat) ^ o ∧
    (L₁.intercept : Rat) =
      ((2 : Rat) ^ j * M.intercept - c) / (3 : Rat) ^ o :=
  ⟨unique h₁ h₂, slope_formula h₁, intercept_formula h₁⟩

end Row314PrivateContactContext

#print axioms Row314PrivateContactContext.unique
#print axioms Row314PrivateContactContext.satisfies_iff_eval
#print axioms Row314PrivateContactContext.bundled
