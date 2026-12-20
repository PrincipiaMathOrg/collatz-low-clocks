import Collatz.Community.Ledger.Row314BinarySignBudget

namespace CollatzConjecture.Row314TwoClockBudget
open Row314CriticalOriginal (old)
open Row314BinaryIntervalProduct (label_of_product)
open OneFamilySparseBinaryCharge (product)
open private row from Collatz.Community.Ledger.OneFamilySparse15063Direct
open private along from Collatz.Community.Ledger.OneFamilySparseBinaryCharge
open private price_floor from Collatz.Community.Ledger.Row314OriginalPriceWindow
set_option exponentiation.threshold 4096

abbrev buyer (t : ℕ) := 82+576*t
abbrev lo (t : ℕ) := 71+486*t
abbrev hi (t : ℕ) := 623+4374*t
abbrev fee : ℕ := 2^1029

/-- Test the actual size of a single physical endpoint at its own stopping time. -/
def Enough (B z : ℕ) := ∃ n : ℕ, fee * product n z * z ≤ B * 200^n

private theorem heads {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (buyer t) ↔ P (lo t)) ∧ (P (9*buyer t-1) ↔ P (hi t)) := by
  have l := row 82 288 5 71 243 (2*t) (by decide) (by decide +kernel)
  have u := row 737 2592 5 623 2187 (2*t) (by decide) (by decide +kernel)
  have lhs := along inv 5 (82+288*(2*t))
  have rhs := along inv 5 (737+2592*(2*t))
  rw [l] at lhs
  rw [u] at rhs
  have l0 : 82+288*(2*t) = buyer t := by unfold buyer; omega
  have l1 : 71+243*(2*t) = lo t := by unfold lo; omega
  have u0 : 737+2592*(2*t) = 9*buyer t-1 := by unfold buyer; omega
  have u1 : 623+2187*(2*t) = hi t := by unfold hi; omega
  rw [l0,l1] at lhs
  rw [u0,u1] at rhs
  exact ⟨lhs,rhs⟩

theorem original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (left : Enough (buyer t) (lo t)) (right : Enough (buyer t) (hi t))
    (below : Row314CommonRank.Below old P (buyer t)) : ThreeLowPairRank.Q P (buyer t) := by
  obtain ⟨i,li⟩ := left
  obtain ⟨j,rj⟩ := right
  have pay (a : ℕ) (pa : 0 < a) (room : fee*a ≤ buyer t) : P a ↔ P 1 :=
    Row314SignBudget.small inv below pa (room.trans (price_floor t))
  obtain ⟨l,u⟩ := heads inv t
  exact (l.trans (label_of_product inv (by unfold lo; omega) li pay)).trans
    (u.trans (label_of_product inv (by unfold hi; omega) rj pay)).symm

/-- A failed original comparison chooses one fixed physical rail which misses this
    budget at every horizon. -/
theorem persistent_rail {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : Row314CommonRank.Below old P (buyer t)) (bad : ¬ThreeLowPairRank.Q P (buyer t)) :
    ∃ z ∈ ([lo t,hi t] : List ℕ), ∀ n : ℕ, buyer t * 200^n < fee * product n z * z := by
  by_cases first : Enough (buyer t) (lo t)
  · refine ⟨hi t,by simp,?_⟩
    intro n
    exact Nat.lt_of_not_ge (fun cap => bad (original inv t first ⟨n,cap⟩ below))
  · refine ⟨lo t,by simp,?_⟩
    intro n
    exact Nat.lt_of_not_ge (fun cap => first ⟨n,cap⟩)

#print axioms original
#print axioms persistent_rail
end CollatzConjecture.Row314TwoClockBudget
