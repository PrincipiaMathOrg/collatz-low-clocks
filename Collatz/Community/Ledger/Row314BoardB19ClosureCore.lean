import Collatz.Community.Ledger.Row314BoardB19MarkedWitness
import Mathlib.Tactic.Ring

namespace CollatzConjecture.Row314BoardB19ClosureCore
open Row314CommonRank (Guard parent)
open Row314NestedSiblingRule (Mark Base)
open Row314BoardB19MarkedWitness (buyer)

/- The affine segment lemma is the one used in Row314MarkedIssuerSparseCut.
Here it is checked directly beside the complete original marked-witness proof. -/
private theorem shortcutStep_add_double (r t : ℕ) :
    shortcutStep (r + 2 * t) = shortcutStep r + (if Even r then 1 else 3) * t := by
  have he : Even (r + 2 * t) ↔ Even r := by simp only [Nat.even_iff]; omega
  simp only [shortcutStep, he]
  split_ifs <;> omega

private theorem iter_add (k r t : ℕ) :
    shortcutStep^[k] (r + 2 ^ k * t) =
      shortcutStep^[k] r + shortcutSlope k r * t := by
  induction k generalizing r t with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ,
      show r + 2 ^ k * 2 * t = r + 2 * (2 ^ k * t) by ring,
      shortcutStep_add_double]
    rw [show (if Even r then 1 else 3) * (2 ^ k * t) =
      2 ^ k * ((if Even r then 1 else 3) * t) by ring]
    rw [ih, shortcutSlope, Function.iterate_succ_apply]
    ring

private theorem segment (k a s d b e n : ℕ) (hs : s=2^k*d)
    (ha : shortcutStep^[k] a=b) (hd : shortcutSlope k a*d=e) :
    shortcutStep^[k] (a+s*n) = b+e*n := by
  rw [hs,Nat.mul_assoc,iter_add,ha,←Nat.mul_assoc,hd]

theorem lower_clock (z : ℕ) :
    shortcutStep^[9] (11570+32768*z) = 1831+5184*z :=
  segment 9 11570 32768 64 1831 5184 z (by decide) (by decide) (by decide)

theorem upper_clock (z : ℕ) :
    shortcutStep^[15] (9*(11570+32768*z)-1) = 2317+6561*z := by
  rw [show 9*(11570+32768*z)-1 = 104129+294912*z by omega]
  exact segment 15 104129 294912 9 2317 6561 z (by decide) (by decide) (by decide)


private theorem labels (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (ih _)

/-- The data classifier, the two physical source clocks and the original price
bound in one graph-side theorem. The two semantic inputs are the existing
issuer relay and the earlier positive interval for the chosen predicate. -/
theorem impossible (graph : Row314BoardB19IssuerTest.Good 0 4865)
    (P extra : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (relay : ∀ {h}, Guard h → Base extra h → h%8=7 → P (parent h) → P (9*parent h-1) → False)
    (j : ℕ) (mark : Mark extra (buyer j))
    (funded : ∀ x : ℕ, 0<x → 393218*x ≤ buyer j → P x) : False := by
  obtain ⟨h,z,gd,res,phase,_,hs,hb⟩ := Row314BoardB19MarkedWitness.required graph j extra mark
  have cost : buyer j=959737618+2717908992*z := by rw [hb,hs]; omega
  have lo := funded (1831+5184*z) (by omega) (by omega)
  have hi := funded (2317+6561*z) (by omega) (by omega)
  apply relay gd res phase
  · rw [hs]
    exact (labels P inv 9 _).mpr ((lower_clock z).symm ▸ lo)
  · rw [hs]
    exact (labels P inv 15 _).mpr ((upper_clock z).symm ▸ hi)

#print axioms impossible
end CollatzConjecture.Row314BoardB19ClosureCore
