import Collatz.Ledger.CycleFormula
import Mathlib

namespace CollatzConjecture.CycleForcing

/-- The actual integral cyclic recurrence map. -/
def recurrence (w : List ℕ) : (Fin w.length → ℤ) →+ (Fin w.length → ℤ) where
  toFun x i := (2 : ℤ) ^ w[i.val] * x ((finRotate w.length) i) - 3 * x i
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp only [Pi.add_apply]; ring

/-- The chronological cofactor applied to arbitrary signed integer forcing. -/
def cofactor (w : List ℕ) : (Fin w.length → ℤ) →+ ℤ where
  toFun f := ∑ i : Fin w.length,
    (3 : ℤ) ^ (w.length - 1 - i.val) * (2 : ℤ) ^ (w.take i.val).sum * f i
  map_zero' := by simp
  map_add' f g := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

abbrev Cokernel (w : List ℕ) :=
  (Fin w.length → ℤ) ⧸ (recurrence w).range

def canonicalClass (w : List ℕ) : Cokernel w :=
  QuotientAddGroup.mk' (recurrence w).range (1 : Fin w.length → ℤ)

theorem recurrence_apply (w : List ℕ) (x : Fin w.length → ℤ) (i : Fin w.length) :
    recurrence w x i = (2 : ℤ) ^ w[i.val] * x ((finRotate w.length) i) - 3 * x i := rfl

theorem cofactor_apply (w : List ℕ) (f : Fin w.length → ℤ) :
    cofactor w f = ∑ i : Fin w.length,
      (3 : ℤ) ^ (w.length - 1 - i.val) * (2 : ℤ) ^ (w.take i.val).sum * f i := rfl

end CollatzConjecture.CycleForcing
