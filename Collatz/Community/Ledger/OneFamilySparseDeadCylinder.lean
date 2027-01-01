import Collatz.Community.Ledger.TriplingPaperPackedTable
import Collatz.Community.Ledger.OneFamilyResidual

namespace CollatzConjecture.OneFamilySparseDeadCylinder
open TriplingMersenneSupport TriplingOneFamilySparseRequests

/-- Check for one common positive drop of a whole progression. The accumulator
is the current constant and linear coefficient of its true shortcut word. -/
def contracts (a s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, x, z => decide (0 < x ∧ x < a ∧ z ≤ s)
  | h+1, x, z =>
    decide (0 < x ∧ x < a ∧ z ≤ s) ||
    (decide (z%2 = 0) && (if x%2 = 0 then contracts a s h (x/2) (z/2)
                             else contracts a s h ((3*x+1)/2) (3*(z/2))))

private theorem step_affine (x z k : ℕ) (even : z%2 = 0) :
    shortcutStep (x+z*k) = if x%2 = 0 then x/2+(z/2)*k else (3*x+1)/2+3*(z/2)*k := by
  have div : z = 2*(z/2) := by omega
  have mul : z*k = 2*((z/2)*k) := by
    calc z*k = (2*(z/2))*k := congrArg (·*k) div
         _ = _ := Nat.mul_assoc _ _ _
  rw [mul,Nat.mul_assoc 3 (z/2) k]
  unfold shortcutStep
  split_ifs <;> rename_i h
  all_goals try (rw [Nat.even_iff] at *)
  all_goals omega

theorem contracts_sound (a s : ℕ) : ∀ h x z, contracts a s h x z = true →
    ∀ k, drops (a+s*k) h (x+z*k) = true := by
  intro h
  induction h with
  | zero =>
    intro x z ok k
    obtain ⟨pos, lt, le⟩ := of_decide_eq_true ok
    have := Nat.mul_le_mul_right k le
    simp only [drops, decide_eq_true_eq]
    omega
  | succ h ih =>
    intro x z ok k
    simp only [contracts,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [drops,Bool.or_eq_true,decide_eq_true_eq]
    rcases ok with ⟨pos,lt,le⟩ | ⟨div, next⟩
    · have := Nat.mul_le_mul_right k le
      left; omega
    · right
      rw [step_affine x z k div]
      split at next <;> rename_i eqn <;> simp only [eqn,ite_true,ite_false] at * <;> exact ih _ _ next k

/-- An inverse candidate. Every use is checked by a modular identity. -/
def inverseGuess (d m : ℕ) : ℕ :=
  let lift := fun u : ℕ => (u*(m+2-(d*u)%m))%m
  lift (lift (lift (lift (lift 1))))

def rawCheck (B D : ℕ) (r : RequestRay) : Bool :=
  let d := r.parentStride
  let g := Nat.gcd D d
  if B%g ≠ r.parentBase%g then true else
  let m := D/g
  let v := inverseGuess (d/g) m
  let u := (((B%D + D - r.parentBase%D)%D / g)*v)%m
  let n := source r u
  let s := r.sourceStride*m
  decide (0<g ∧ D=g*m ∧ (v*d)%D=g%D ∧ (parent r u)%D=B%D ∧ u < m) &&
    contracts n s (min 31 (Nat.size n)) n s

def lowerBase := 1141976458
def stride := 1207959552
def allowed (r : RequestRay) := rawCheck lowerBase stride r
end CollatzConjecture.OneFamilySparseDeadCylinder
