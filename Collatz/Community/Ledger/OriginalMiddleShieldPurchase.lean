import Collatz.Community.Ledger.OriginalMiddleShieldDonor
import Collatz.Community.Ledger.OriginalMiddleShieldJoins
namespace CollatzConjecture.OriginalMiddleShieldPurchase
open ThreeHeightSixGateCertificates (value)
open OriginalMiddleShieldArithmetic (t b d)
open OriginalMarkedOwner (tariff)
open Row314CommonRank (parent Paid)
set_option maxHeartbeats 3000000
private theorem affordable {h : ℕ} (q : ℕ) (eq : parent h=1156402+2239488*t q) :
    tariff (value d q)<tariff (parent h) :=by
  have exactO : parent h=OriginalMiddleOwnerTariff.point (93+128*q) :=by
    rw [eq];unfold OriginalMiddleOwnerTariff.point OriginalMiddleOwnerTariff.base OriginalMiddleOwnerTariff.step t;ring
  have full : tariff (parent h)=2^65*parent h :=by
    calc
      _ = tariff (OriginalMiddleOwnerTariff.point (93+128*q)) := congrArg tariff exactO
      _ = 2^65*(OriginalMiddleOwnerTariff.point (93+128*q)) := OriginalMiddleOwnerTariff.price _
      _ = _ := congrArg (2^65 * ·) exactO.symm
  calc
    tariff (value d q)=2^30*value d q := OriginalMiddleShieldDonor.price q
    _ < 2^65*(1156402+2239488*t q) := OriginalMiddleShieldArithmetic.cheap q
    _ = 2^65*parent h := congrArg (2^65* ·) eq.symm
    _ = tariff (parent h) := full.symm

/-- The original middle-priced owner can pay this original Shield comparison. -/
theorem purchase {a h : ℕ} (q : ℕ) (eq : parent h=1156402+2239488*t q)
    (room : 2*value b q<a) (least : ∀ n,0<n → n<a → ReachesOne n) : Paid tariff h :=by
  obtain ⟨lo,hi⟩:=OriginalMiddleShieldJoins.contacts q room least
  rw [←eq] at lo hi
  have money:=affordable q eq
  refine .inr (.inr (.inl ⟨value d q,?_,?_,money,lo,hi⟩))
  · change 0<245872084938130+338151365148672*q;omega
  · change (245872084938130+338151365148672*q)%9=1;omega
#print axioms purchase
end CollatzConjecture.OriginalMiddleShieldPurchase
