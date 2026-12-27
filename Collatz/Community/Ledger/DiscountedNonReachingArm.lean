import Collatz.Community.Ledger.Row314ExceptionalMiddleOwner
import Collatz.Ledger.BasinDensityBridge

/-! Discounted_B is vacuous under Collatz, relative to an explicit stock comparison.
Here Residual_B = `Row314BatchPointed.Residual`, Discounted_B = `Row314BatchPointed.Discounted`,
stock = `Row314ExceptionalMiddleOwner.stock` (`oldWeight Row314FootRank.high fee`), and
c0 = 1460530 = parent 5071. Both arms of c0 reach 1, so c0 is a helper for every residual
caller whose stock is above stock c0, and c0 itself is merged. -/
namespace CollatzConjecture.DiscountedNonReachingArm
open Function
open Row314CommonRank (Paid parent Guard)
open Row314ExceptionalMiddleOwner (stock)

def c0 : ℕ := 1460530

theorem c0_parent : parent 5071 = c0 := rfl

theorem c0_hits : shortcutStep^[46] c0 = 1 := by unfold c0; decide +kernel
theorem c0_arm_hits : shortcutStep^[130] (9*c0-1) = 1 := by unfold c0; decide +kernel

theorem c0_merged : OriginalPaidRayResidual.Merged c0 :=
  ⟨130, by
    rw [c0_arm_hits]
    show shortcutStep^[130] 1460530 = 1
    decide +kernel⟩

/-- The caller c0 itself is never residual: it is merged. -/
theorem not_residual_c0 : ¬ Row314BatchPointed.Residual 5071 := fun res =>
  res.2.2.2.1 (Or.inl (by rw [c0_parent]; exact c0_merged))

theorem meets_of_hits {x y : ℕ} (hx : ∃ i, shortcutStep^[i] x = 1)
    (hy : ∃ j, shortcutStep^[j] y = 1) : Row314SmallerTransfers.Meets x y := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨i,j,by rw [hi,hj]⟩

/-- If both arms of a caller reach 1 and its stock is above stock c0, c0 pays it. -/
theorem paid_of_reach {h : ℕ} (cheap : stock c0 < stock (parent h))
    (r1 : ReachesOne (parent h)) (r2 : ReachesOne (9*parent h-1)) : Paid stock h :=
  Or.inr (Or.inr (Or.inl ⟨c0, by unfold c0; omega, by unfold c0; omega, cheap,
    meets_of_hits ((reachesOne_iff_shortcut _).mp r1) ⟨46, c0_hits⟩,
    meets_of_hits ((reachesOne_iff_shortcut _).mp r2) ⟨130, c0_arm_hits⟩⟩))

/-- A residual Batch caller above stock c0 has an arm that does not reach 1. -/
theorem not_both_reach {h : ℕ} (res : Row314BatchPointed.Residual h)
    (cheap : stock c0 < stock (parent h)) :
    ¬ (ReachesOne (parent h) ∧ ReachesOne (9*parent h-1)) :=
  fun r => res.2.2.2.1 (paid_of_reach cheap r.1 r.2)

/-- The stock comparison the thinking track asks for, as an explicit scope hypothesis. -/
def AboveC0 : Prop :=
  ∀ h, Row314BatchPointed.Residual h → parent h ≠ c0 → stock c0 < stock (parent h)

/-- Every Discounted_B terminal has a residual caller with a non-reaching arm. -/
theorem discounted_non_reaching (scope : AboveC0) {c : ℕ}
    (dc : Row314BatchPointed.Discounted c) :
    ∃ h, Guard h ∧ Row314BatchPointed.Residual h ∧ Row314CostedPointed.terminal h c ∧
      stock (parent h) ≤ stock c ∧ ¬ (ReachesOne (parent h) ∧ ReachesOne (9*parent h-1)) := by
  obtain ⟨_, h, g, r, _, tm, le⟩ := dc
  refine ⟨h, g, r, tm, le, ?_⟩
  by_cases e : parent h = c0
  · have e2 : 82+288*h = 1460530 := e
    have : h = 5071 := by omega
    subst this
    exact absurd r not_residual_c0
  · exact not_both_reach r (scope h r e)

/-- Under Collatz, the Discounted_B menu is empty (given the explicit scope). -/
theorem discounted_empty (scope : AboveC0) (col : ∀ n, 0<n → ReachesOne n) (c : ℕ) :
    ¬ Row314BatchPointed.Discounted c := fun dc => by
  obtain ⟨h, _, _, _, _, bad⟩ := discounted_non_reaching scope dc
  exact bad ⟨col _ (show 0 < 82+288*h by omega), col _ (show 0 < 9*(82+288*h)-1 by omega)⟩

#print axioms not_residual_c0
#print axioms not_both_reach
#print axioms discounted_non_reaching
#print axioms discounted_empty
end CollatzConjecture.DiscountedNonReachingArm
