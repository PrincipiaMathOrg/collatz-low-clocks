import Mathlib
import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Community.Ledger.WideShortClockCount

/-! The prefix-word estimates on subsets apply to actual dyadic source residues. -/
namespace CollatzConjecture.WidePaidWordMass
open Finset Polynomial

theorem sum_word_weights (e : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ range (2^e), f (shortcutOddCount e r) =
      ∑ S ∈ (univ : Finset (Fin e)).powerset, f S.card := by
  have left := sum_shortcutOddCount_pow_dyadic (X : ℝ[X]) e 1
  have right := Finset.sum_pow_mul_eq_add_pow (X : ℝ[X]) 1 (univ : Finset (Fin e))
  simp only [Nat.mul_one,one_smul,add_comm (1:ℝ[X]) X] at left
  simp only [one_pow,mul_one,card_univ,Fintype.card_fin] at right
  have eqn := left.trans right.symm
  let L : ℝ[X] →ₗ[ℝ] ℝ := Polynomial.lsum (fun i => f i • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
  have power (i : ℕ) : L (X^i) = f i := by
    change (X^i : ℝ[X]).sum (fun n c => f n * c) = f i
    rw [← monomial_one_right_eq_X_pow, sum_monomial_index]
    · exact mul_one _
    · simp
  have applied := congrArg (fun p => L p) eqn
  simpa only [map_sum,power] using applied

/-- The analytic bound on subset words applies unchanged to the physical residue classes. -/
theorem residue_sum (e : ℕ) (X₀ : ℝ) :
    (∑ r ∈ range (2^e), if X₀*2^e ≤ (3:ℝ)^shortcutOddCount e r
      then ((3:ℝ)^shortcutOddCount e r)⁻¹ else 0) = WideShortClockCount.eligibleSum e X₀ := by
  exact sum_word_weights e (fun b => if X₀*2^e ≤ (3:ℝ)^b then ((3:ℝ)^b)⁻¹ else 0)

#print axioms sum_word_weights
#print axioms residue_sum

end CollatzConjecture.WidePaidWordMass
