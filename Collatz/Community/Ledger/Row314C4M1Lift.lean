import Collatz.Community.Ledger.Row314RegisteredCarryWallet
import Collatz.Community.Ledger.SignedM1Return

namespace CollatzConjecture.Row314C4M1Lift
open Row314RegisteredCarryCharts
open Row314DirectAffineCoupons (val)
open Row314RegisteredCarryWallet (registrationFits original_price)
open SignedM1Return (x a b m1_second)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

private def foot_b81_73_0 : FootEntry :=
  ⟨⟨710578,373248⟩, Row314FootRank.b81_73[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_73, .b81_73, .of81_73, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_23_0 : FootEntry :=
  ⟨⟨1226674,1119744⟩, Row314FootRank.b243_23[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_23, .b243_23, .of243_23, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_tickets81_37_0 : UsedEntry :=
  ⟨Row314JointOwnOne.tickets81_37[0]'(by decide +kernel), ⟨Row314JointOwnOne.tickets81_37, .btickets81_37, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_134_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_134[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_134, .breplace243_134, List.getElem_mem (by decide +kernel)⟩⟩

private def left : Chart :=
  ⟨foot_b81_73_0,unit_tickets81_37_0,(373579371282124744700,2361183241434822606848),(7387677996545923905,46693320936577302528),2270241,14348907,84,false⟩
private def right : Chart :=
  ⟨foot_b243_23_0,unit_replace243_134_0,(186789685641062372576,1180591620717411303424),(5540758497409442936,35019990702432976896),2270241,14348907,88,true⟩

private theorem price (c : Chart)
    (ok : registrationFits c.foot c.used c.index c.unitIndex = true) (t : ℕ) :
    Row314RunOneSourceOriginal.stock (val (donor c) t) ≤ 2^30*val (donor c) t :=
  le_of_eq (original_price c.foot c.used c.index c.unitIndex ok t)

theorem purchase (t : ℕ) :
    Row314RunOneSourceOriginalClient.Witness (val source (2270241+14348907*t)) := by
  obtain ⟨hx,m⟩ := m1_second t
  change Row314RunOneSourceOriginalClient.Witness (FourPairedReturns.source (2270241+14348907*t))
  rw [←hx]
  rcases m with ⟨p,u,v⟩ | ⟨p,u,v⟩
  · have hp : Row314RunOneSourceOriginal.stock (a t) ≤ 2^30*a t := price left (by decide +kernel) t
    exact ⟨a t,by unfold a; omega,by unfold a; omega,lt_of_le_of_lt hp p,Or.inl ⟨u,v⟩⟩
  · have hp : Row314RunOneSourceOriginal.stock (b t) ≤ 2^30*b t := price right (by decide +kernel) t
    exact ⟨b t,by unfold b; omega,by unfold b; omega,lt_of_le_of_lt hp p,Or.inr ⟨u,v⟩⟩

theorem original_second (t : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (2270241+14348907*t))) :
    ThreeLowPairRank.Q P (buyer (2270241+14348907*t)) := by
  apply Row314RunOneSourceOriginalClient.consume (321148848+1162261467*(2270241+14348907*t)) _ inv prior
  intro h v addr param
  have ev : v=2270241+14348907*t := by omega
  subst v
  exact Row314RunOneSourceOriginalClient.funded_of_witness addr
    (Row314RunOneSourceOriginalClient.selected_stock _) (purchase t)

#print axioms original_second
end CollatzConjecture.Row314C4M1Lift
