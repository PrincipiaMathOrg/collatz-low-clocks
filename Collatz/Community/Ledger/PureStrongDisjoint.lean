import Collatz.Community.Ledger.PureStrongClassesLate
import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure classes for different exponents are disjoint

Any two classes bought by `PureStrongClasses.strong` receipts at different pure exponents
`t ≠ t'` (each with its clock past the exit) are disjoint: `b + 12` carries the exact power
`2^(exponent t)` (`PureStrongClasses.exact_order`), and `exponent` is injective. In particular
the four landed late classes (`t = 192, 511, 1024, 4096`) remove four pairwise disjoint whole
dyadic classes from the row-224 residual of `PureStrongClasses.criterion`.
-/

namespace CollatzConjecture.PureStrongDisjoint
open MixedLateSquare PureStrongClasses

theorem exponent_injective {t t' : ℕ} (h : exponent t = exponent t') : t = t' := by
  unfold exponent MixedLateSquare.grade MixedBundleTrajectory.a at h
  omega

private theorem clash {a b z w : ℕ} (lt : a<b) :
    2^a*(2*z+1)≠2^b*(2*w+1) := by
  intro eq
  have e : 2^b=(2:ℕ)^a*(2*2^(b-(a+1))) := by
    rw [←pow_succ',←pow_add];congr 1;omega
  rw [e,Nat.mul_assoc] at eq
  have bad:=Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) eq
  rw [Nat.mul_assoc] at bad
  omega

/-- Classes at different exponents never share a row index. -/
theorem disjoint {t t' h h' q q' : ℕ} (clock : exponent t ≤ h) (clock' : exponent t' ≤ h')
    (ne : t ≠ t') : index t h q ≠ index t' h' q' := by
  intro same
  obtain ⟨z, l⟩ := exact_order t h q clock
  obtain ⟨w, r⟩ := exact_order t' h' q' clock'
  rw [same] at l
  have eq := l.symm.trans r
  have ne' : exponent t ≠ exponent t' := fun e => ne (exponent_injective e)
  rcases Nat.lt_or_gt_of_ne ne' with lt | gt
  · exact clash lt eq
  · exact clash gt eq.symm

/-- The four landed late classes, with their clocks. -/
def late : List (ℕ × ℕ) :=
  [(192, max (8*4945+exponent 192) (8*332+exponent 192)),
   (511, max (8*12444+exponent 511) (8*481+exponent 511)),
   (1024, max (8*24104+exponent 1024) (8*667+exponent 1024)),
   (4096, max (8*95785+exponent 4096) (8*1699+exponent 4096))]

theorem late_clock : ∀ p ∈ late, exponent p.1 ≤ p.2 := by
  intro p hp
  simp only [late, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> dsimp only <;> exact le_max_of_le_left (by omega)

/-- The four late classes are pairwise disjoint (for all cofactors `q`, `q'`). -/
theorem late_pairwise {p p' : ℕ × ℕ} (hp : p ∈ late) (hp' : p' ∈ late) (ne : p.1 ≠ p'.1)
    (q q' : ℕ) : index p.1 p.2 q ≠ index p'.1 p'.2 q' :=
  disjoint (late_clock p hp) (late_clock p' hp') ne

#print axioms disjoint
#print axioms late_pairwise
end CollatzConjecture.PureStrongDisjoint
