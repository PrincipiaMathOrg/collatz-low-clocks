import Collatz.Community.Ledger.Row314Exact30OriginalClient
import Collatz.Community.Ledger.Row314JacobiTwoPort
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.Row314Exact30ThetaPorts
open Row314Exact30OriginalClient (source buyer)
open Row314RunOneSourceOriginal (stock)
open Row314CommonRank (parent Paid Below)
open Row314SmallerTransfers (Meets)
open Row314JacobiTwoPort (Coupon)
open Row314AffineWordReplay (sound)

abbrev lower (t : ℕ) := 62022513896062 + 68630377364883 * t
abbrev upper (t : ℕ) := 45214412630227379 + 50031545098999707 * t

theorem lower_path (t : ℕ) : Meets (source t) (lower t) := by
  exact ⟨42, 0, sound 42 234695813803886386 259700248434180096 62022513896062 68630377364883 (by decide +kernel) t⟩

theorem upper_path (t : ℕ) : Meets (9 * source t - 1) (upper t) := by
  have shape : 9 * source t - 1 = 2112262324234977473 + 2337302235907620864 * t := by unfold source; omega
  rw [shape]
  exact ⟨42, 0, sound 42 2112262324234977473 2337302235907620864 45214412630227379 50031545098999707 (by decide +kernel) t⟩

/-- The two actual readings choose one donor that meets both physical rails. -/
theorem funded {h t : ℕ} (hit : parent h = source t)
    (options : ∀ a b : Bool, Coupon stock h (lower t) (upper t) (a = true) (b = true)) :
    Paid stock h ∨ Row314PaidCrossed.Crossed stock h := by
  apply Row314JacobiTwoPort.paid_of_four_choices _ _ options
  · rw [hit]
    exact lower_path t
  · rw [hit]
    exact upper_path t

/-- The same selector composes with the original buyer when its table is total. -/
theorem original (options : ∀ {h t : ℕ}, parent h = source t →
    ∀ a b : Bool, Coupon stock h (lower t) (upper t) (a = true) (b = true))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (prior : Below Row314CriticalOriginal.old P (buyer n)) : ThreeLowPairRank.Q P (buyer n) := by
  have buyer_eq : buyer n = 82+576*(14923+16384*(243624+262144*n)) := by unfold buyer; omega
  rw [buyer_eq] at prior ⊢
  refine Row314RunOneSourceOriginalClient.subray (a:=243624) (m:=262144) (r:=236904)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ inv n prior
  intro h t hit
  have same : parent h = source t := by unfold source; omega
  exact funded same (options same)

#print axioms funded
#print axioms original
end CollatzConjecture.Row314Exact30ThetaPorts
