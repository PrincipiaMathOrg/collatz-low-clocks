import Collatz.Ledger.PowerSignedSum

/-!
# Constancy on positive integers for every invariant predicate

Both labels matter. The positive lower bound is applied at an
ordinary forward iterate of a witness for each label. No convergence
of that witness to 1 is assumed.
-/
namespace CollatzConjecture.PowerSignedHart
open PowerPairTransfer (Inv)
open PowerBoundaryBasin (impossible top invert other_zero)
open PowerBoundaryVariation (D)
open PowerBoundaryMeans (Small)
noncomputable section
set_option maxRecDepth 54000
set_option maxHeartbeats 18000000

variable {P : ℕ → Prop} {s x y : ℕ}

theorem ordinary_step (inv : Inv P) (n : ℕ) : P n ↔ P (collatzStep n) := by
  by_cases h : Even n
  · have a:=inv n
    rw [collatzStep,ite_eq_left h]
    rwa [shortcutStep,ite_eq_left h] at a
  rw [collatzStep,ite_eq_right h,Nat.add_comm (3*n)]
  rw [Nat.even_iff] at h
  exact PowerRayTernary.oddStep inv (by omega)

theorem forward (inv : Inv P) (i n : ℕ) : P n ↔ P (collatzStep^[i] n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact (ordinary_step inv n).trans (ih _)

theorem mass_of_witness (inv : Inv P) (p : 0 < x) (a : P x) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ b : ℕ, ∀ n ≥ b, δ ≤ positiveStartsFraction P n := by
  obtain ⟨δ,d,j,b,l⟩:=late_predecessorFraction_uniform_lower_bound
    positiveUnitPredecessorMass_fromMazur p
  refine ⟨δ,d,b,fun n h => (l j le_rfl n h).trans ?_⟩
  apply positiveStartsFraction_mono
  rintro m ⟨i,eq⟩
  apply (forward inv i m).mpr
  rw [eq]
  exact (forward inv j x).mp a

theorem constant_of_small (inv : Inv P) (g : Small (D P)) :
    (∀ n, 0 < n → ¬P n) ∨ (∀ n, 0 < n → P n) := by
  rcases PowerBoundaryBinary.dichotomy inv g with h|h
  · left
    intro n p a
    obtain ⟨δ,d,b,l⟩:=mass_of_witness inv p a
    exact impossible inv h d l
  right
  intro n p
  by_contra a
  obtain ⟨δ,d,b,l⟩:=mass_of_witness (invert inv) p a
  exact impossible (invert inv) (other_zero h) d l

theorem constant (inv : Inv P) (rule : Step P s) (p : 0 < x) (r : 0 < y) :
    P x ↔ P y := by
  rcases constant_of_small inv (line_small inv rule) with h|h
  · exact iff_of_false (h x p) (h y r)
  exact iff_of_true (h x p) (h y r)

#print axioms mass_of_witness
#print axioms constant_of_small
#print axioms constant
end
end CollatzConjecture.PowerSignedHart
