import Collatz.Community.Ledger.Row314JacobiTwoPort
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.Row314Exact32Ports
open Row314SmallerTransfers (Meets)
open Row314AffineWordReplay (sound)
open Row314CommonRank (parent)
open Row314JacobiTwoPort (Fits Coupon)

abbrev owner (t : ℕ) := 104845689586796338 + 1038800993736720384*t
abbrev lower (t : ℕ) := 62341481730647 + 617673396283947*t
abbrev upper (t : ℕ) := 15148980060545645 + 150094635296999121*t

/-- A single strictly affordable donor covers the literal lower endpoint and
the selected upper endpoint in either orientation. -/
def Offer (W : ℕ → ℕ) (t : ℕ) (sign : Bool) : Prop :=
  ∃ d, 0 < d ∧ d % 9 = 1 ∧ W d < 2^65 * owner t ∧
    ∃ u, Fits (sign = true) (upper t) u ∧
    ((Meets (lower t) d ∧ Meets u (9*d-1)) ∨
     (Meets (lower t) (9*d-1) ∧ Meets u d))

theorem lower_contact (t : ℕ) : Meets (owner t) (lower t) := by
  refine ⟨44,0,?_⟩
  exact sound 44 104845689586796338 1038800993736720384 62341481730647 617673396283947 (by decide +kernel) t

theorem upper_contact (t : ℕ) : Meets (9*owner t-1) (upper t) := by
  refine ⟨44,0,?_⟩
  rw [show 9*owner t-1=943611206281167041 + 9349208943630483456*t by dsimp [owner]; omega]
  exact sound 44 943611206281167041 9349208943630483456 15148980060545645 150094635296999121 (by decide +kernel) t

theorem funded {h t : ℕ} {W : ℕ → ℕ} (addr : parent h = owner t)
    (price : W (owner t) = 2^65 * owner t) (book : ∀ b : Bool, Offer W t b) :
    Row314CommonRank.Paid W h ∨ Row314PaidCrossed.Crossed W h := by
  have lo := lower_contact t
  have hi := upper_contact t
  rw [←addr] at lo hi
  apply Row314JacobiTwoPort.paid_of_four_choices lo hi
  intro a b
  obtain ⟨d,pos,unit,cheap,u,fit,dirs⟩ := book b
  exact ⟨d,pos,unit,by rwa [addr,price],lower t,u,Or.inl rfl,fit,dirs⟩

#print axioms lower_contact
#print axioms upper_contact
#print axioms funded
end CollatzConjecture.Row314Exact32Ports
