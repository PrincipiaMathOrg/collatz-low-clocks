import Collatz.Community.Ledger.HeightOneAffineBallot
import Collatz.Community.Ledger.HeightOneDyadicRefinements

namespace CollatzConjecture.HeightOneDensePhysicalBallot

open FullHorizonOccupancy Finset HeightOneDyadicRefinements

/-- A pair of integer comparisons at a finite horizon for each prescribed binary depth. -/
def DepthBudget : Prop := ∀ d : ℕ, ∃ m : ℕ, 0 < m ∧ d ≤ 5*m ∧
  (9*2^2131)*769^(3*m) ≤ 2^(5*m)*256^(3*m) ∧
  2*(2^d*5^(5*m)) ≤ (3^(3*m)*2^(2*m))*2^(5*m)

def Escapes (C x : ℕ) : Prop := ∃ n : ℕ, prefixPass (HeightOnePrefixCount.g C) n x = false

private theorem missed {n : ℕ} {S : Finset ℕ} (small : 2*S.card ≤ 2^n) :
    ∃ t < 2^n, t ∉ S := by
  classical
  by_contra no
  have sub : range (2^n) ⊆ S := by
    intro t ht
    exact Classical.byContradiction fun h => no ⟨t,Finset.mem_range.mp ht,h⟩
  have many := Finset.card_le_card sub
  rw [Finset.card_range] at many
  have pos : 0 < (2:ℕ)^n := Nat.pow_pos (by decide)
  omega

private theorem cancel_count {D count K N : ℕ} (pd : 0 < D)
    (h : D*count ≤ K) (hb : 2*K ≤ D*N) : 2*count ≤ N := by
  refine Nat.le_of_mul_le_mul_left ?_ pd
  calc
    D*(2*count) = 2*(D*count) := by ac_rfl
    _ ≤ 2*K := Nat.mul_le_mul_left _ h
    _ ≤ _ := hb

/-- Every prescribed binary progression has a subprogression of actual finite
prefix failures on the unwrapped physical trajectory. -/
theorem dense_escape (budget : DepthBudget) (A u C : ℕ) (odd : Odd u)
    (cp : 0 < C) (cap : C ≤ 9*2^2131) :
    DenseBuy (fun z => Escapes C (A+u*z)) := by
  intro a d
  obtain ⟨m,pm,wide,gate,small⟩ := budget d
  let S := (range (2^(5*m))).filter (fun t =>
    prefixPass (HeightOnePrefixCount.g C) (5*m) ((A+u*a)+2^d*u*t) = true)
  have sc : 2*S.card ≤ 2^(5*m) :=
    cancel_count (D := 3^(3*m)*2^(2*m)) (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      (HeightOneAffineBallot.weighted_affine_bound (a := A+u*a) cp pm
        ((Nat.mul_le_mul_right _ cap).trans gate) wide odd) small
  obtain ⟨r,hr,miss⟩ := missed sc
  have at_r : prefixPass (HeightOnePrefixCount.g C) (5*m) ((A+u*a)+2^d*u*r) = false := by
    cases h : prefixPass (HeightOnePrefixCount.g C) (5*m) ((A+u*a)+2^d*u*r) with
    | false => rfl
    | true => exact False.elim (miss (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,h⟩))
  refine ⟨r,5*m,?_⟩
  intro j
  refine ⟨5*m,?_⟩
  have shift : A+u*(a+2^d*(r+2^(5*m)*j)) =
      ((A+u*a)+2^d*u*r)+2^(5*m)*(2^d*u*j) := by ring
  rw [shift,HeightOneAffineBallot.prefixPass_period _ (le_refl _) _ _,at_r]

#print axioms dense_escape
end CollatzConjecture.HeightOneDensePhysicalBallot
