import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314OwnerFloorDiscount

namespace CollatzConjecture.Row314RunTenEightSiblings
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open Row314CriticalOriginal (old)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

def buyer (n : ℕ) : ℕ := 3661936830349714+21641687369515008*n
def second (n : ℕ) : ℕ := 1446691093471378+8549802417586176*n
def third (n : ℕ) : ℕ := 642973819320658+3799912185593856*n

private theorem labels {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (h x : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

private theorem contact {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (a s b z h k e f n : ℕ)
    (left : Row314AffineWordReplay.run h a s = some (e,f))
    (right : Row314AffineWordReplay.run k b z = some (e,f)) :
    P (a+s*n) ↔ P (b+z*n) := by
  have eqn := (Row314AffineWordReplay.sound h a s e f left n).trans
    (Row314AffineWordReplay.sound k b z e f right n).symm
  exact (labels inv h _).trans (eqn ▸ (labels inv k _).symm)

/-- The selected original buyer can purchase both earlier siblings under these two original prices. -/
theorem selected {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (n : ℕ)
    (less2 : old (second n) < old (buyer n)) (less3 : old (third n) < old (buyer n))
    (prior : Below old P (buyer n)) : Q P (buyer n) := by
  have q2 := prior (second n) (by unfold second; omega) (by unfold second; omega) less2
  have q3 := prior (third n) (by unfold third; omega) (by unfold third; omega) less3
  have p0 := contact inv 3661936830349714 21641687369515008 1446691093471378 8549802417586176 26 31 28999200032030 171382426877952 n (by decide +kernel) (by decide +kernel)
  have e00 : buyer n = 3661936830349714+21641687369515008*n := rfl
  have e01 : second n = 1446691093471378+8549802417586176*n := rfl
  rw [← e00, ← e01] at p0
  have p1 := contact inv 13020219841242401 76948221758275584 5786764373885921 34199209670344704 23 25 30550597564601 180551034077184 n (by decide +kernel) (by decide +kernel)
  have e10 : 9*second n-1 = 13020219841242401+76948221758275584*n := by unfold second; omega
  have e11 : 9*third n-1 = 5786764373885921+34199209670344704*n := by unfold third; omega
  rw [← e10, ← e11] at p1
  have p2 := contact inv 642973819320658 3799912185593856 32957431473147425 194775186325635072 28 21 927974401024763 5484237660094464 n (by decide +kernel) (by decide +kernel)
  have e20 : third n = 642973819320658+3799912185593856*n := rfl
  have e21 : 9*buyer n-1 = 32957431473147425+194775186325635072*n := by unfold buyer; omega
  rw [← e20, ← e21] at p2

  exact p0.trans (q2.trans (p1.trans (q3.symm.trans p2)))

abbrev leaf (n : ℕ) := 82+576*(348445+524288*n)

/-- The finite original source census must exclude Shield and propagate both original prices. -/
structure Guards : Prop where
  outside : ∀ n, ¬Row314TwoFamilyIndependentFootprints.Shield (leaf n)
  marked : ∀ n, Row314NestedSiblingRule.Mark Extra (leaf n) →
    ∃ t, leaf n = buyer t ∧ old (second t) < old (buyer t) ∧ old (third t) < old (buyer t)

theorem original (guards : Guards) {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (n : ℕ) (prior : Below old P (82+576*(348445+524288*n))) :
    Q P (82+576*(348445+524288*n)) := by
  change Below old P (leaf n) at prior
  change Q P (leaf n)
  by_cases mark : Row314NestedSiblingRule.Mark Extra (leaf n)
  · obtain ⟨t,eqn,h2,h3⟩ := guards.marked n mark
    rw [eqn] at prior ⊢
    exact selected inv t h2 h3 prior
  · exact Row314OwnerFloorDiscount.unmarked_unshielded inv
      (show Row314OwnTwoLift.OwnOne (leaf n) by constructor <;> unfold leaf <;> omega)
      (guards.outside n) mark prior

#print axioms selected
#print axioms original
end CollatzConjecture.Row314RunTenEightSiblings
