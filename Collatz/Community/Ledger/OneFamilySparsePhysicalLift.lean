import Collatz.Community.Ledger.OneFamilySparsePairTwoPoint

namespace CollatzConjecture.OneFamilySparsePhysicalLift
open HeightOneSparseJacobiOriginal (Accepts actual_membership)
open TriplingOneFamilySparseRequests (Q)

def iter : ℕ → ℕ → ℕ
  | 0, x => x
  | h+1, x => iter h (if x%2 = 0 then x/2 else (3*x+1)/2)

theorem iter_spec (h x : ℕ) : iter h x = shortcutStep^[h] x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    simp only [iter, shortcutStep, Nat.even_iff, ih]

def checkCell (row : ℕ × ℕ) : Bool :=
  let (r,h) := row
  let d := 2^h
  0 < r && iter h r == iter h (9*r-1) &&
    iter h (r+d) == iter h ((9*r-1)+9*d)

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h x : ℕ) : P x ↔ P (shortcutStep^[h] x) := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    exact (inv x).trans (ih _)

theorem paid {r h B : ℕ} (ok : checkCell (r,h) = true)
    (hit : Accepts B r (2^h)) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) : Q P B := by
  simp only [checkCell, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, iter_spec] at ok
  have member := actual_membership B r h 0
  simp only [pow_zero,Nat.mul_one] at member
  obtain ⟨k,hk⟩ := member.mp hit
  have physical : OneFamilySparsePairTwoPoint.Checks r (2^h) h := ⟨ok.1.2,ok.2⟩
  have meet := OneFamilySparsePairTwoPoint.all_cofactors ok.1.1 (dvd_refl (2^h)) physical k
  rw [←hk] at meet
  exact (label inv h B).trans ((Iff.of_eq (congrArg P meet)).trans (label inv h _).symm)

theorem first_cell : checkCell (252187466,34) = true := by decide +kernel

#print axioms paid
#print axioms first_cell
end CollatzConjecture.OneFamilySparsePhysicalLift
