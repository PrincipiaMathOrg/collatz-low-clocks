import Collatz.Community.Ledger.WalletFloorPurchaseCore
import Collatz.Community.Ledger.WalletChartOriginalEvery
namespace CollatzConjecture.WalletFloorOriginal
open WalletFloorAtlas (Kind Entry donor test)
open WalletFloorBall (U)
open WalletCriticalBookTransfer (Licensed)
open WalletCriticalSampleCheck (axis Row)
open WalletCriticalBookPrices (idx)
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
open Row314PaidCrossed (PaidCrossed)
open Row314ResidualBuyerRank (Source)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

theorem gated (f:Kind):RayPackedStock.Ready (donor f).a (donor f).step:=by
  cases f with
  | near=>exact RayPackedStock.interior .b41472_40420Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  | deep=>exact RayPackedStock.interior .b124416_20146Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  | reverse=>exact RayPackedStock.interior .b13824_12978Path 5 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)

theorem cap (k:Entry) (n:ℕ):let D:=k.toCell.a+k.toCell.step*n
    old D≤K*D ∧ D%9=1:=by
  obtain ⟨a,s⟩:=WalletFloorAtlas.stock k
  dsimp only;rw [a,s]
  obtain ⟨fl,res,nr,_⟩:=gated k.f n
  have tariff:=WalletLastPivotRank.stock_floor res nr fl
  have cheap:=Row314BatchMixedPrice.ceiling Extra ((donor k.f).a+(donor k.f).step*n)
  exact ⟨by simpa only [tariff] using cheap,by omega⟩

theorem purchase {z:Row} {k:Entry} (ok:test z k=true) (g R:ℕ)
    (hit:3^(k.T+2*g)∣U k.toCell R) (lic:Licensed z R):
    (∃n:ℕ,2^(7+g)*old (k.toCell.a+k.toCell.step*n)<old (axis z R)) ∧ PaidCrossed old (idx z R):=by
  have ready:=of_decide_eq_true ok
  obtain ⟨e,n,dp,raw,lo,hi⟩:=WalletFloorBall.whole ready (WalletFloorAtlas.positive k) g R hit
  let d:=k.toCell.a+k.toCell.step*n
  obtain ⟨ceil,res⟩:=cap k n
  have cost:2^(7+g)*old d<old (axis z R):=by
    calc
      _≤2^(7+g)*(K*d):=Nat.mul_le_mul_left _ ceil
      _=K*(2^(7+g)*d):=by ring
      _<K*(2^30*axis z R):=Nat.mul_lt_mul_of_pos_left raw (Nat.succ_pos _)
      _=_:=(WalletCriticalBookTransfer.price lic).symm
  refine ⟨⟨n,cost⟩,?_⟩
  have pay:old d<old (Row314CommonRank.parent (idx z R)):=by
    rw [←WalletCriticalBookPrices.index_eq];exact (Nat.le_mul_of_pos_left _ (by positivity)).trans_lt cost
  rw [WalletCriticalBookPrices.index_eq] at lo hi
  cases eb:k.toCell.b with
  | false=>
    rw [eb] at lo hi
    exact Or.inl (Or.inr (Or.inr (Or.inl ⟨d,dp,res,pay,⟨_,_,lo.symm⟩,⟨_,_,hi.symm⟩⟩)))
  | true=>
    rw [eb] at lo hi
    exact Or.inr ⟨d,dp,res,pay,⟨_,_,hi.symm⟩,⟨_,_,lo.symm⟩⟩

theorem excludes {z:Row} {k:Entry} (ok:test z k=true) (g R:ℕ)
    (hit:3^(k.T+2*g)∣U k.toCell R):¬Source (idx z R):=by
  classical
  by_cases lic:Licensed z R
  · exact fun bad=>bad.crossed (purchase ok g R hit lic).2
  · unfold Licensed at lic;push_neg at lic
    obtain ⟨r,sh⟩:=lic;subst z
    rw [WalletCriticalBookTransfer.kshape] at sh
    exact K24GateRayChartPrice.not_source ((WalletCriticalBookPrices.index_eq _ _).symm.trans (WalletCriticalBookTransfer.kshape _)) sh

def Covered (x:ℕ):Prop:=∃z:Row,∃k:Entry,∃R:ℕ,x=idx z R ∧ test z k=true ∧ 3^k.T∣U k.toCell R
theorem criterion:(NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀x,¬Covered x→¬Source x:=by
  rw [←WalletSourceEmptiness.empty_iff]
  constructor
  · exact fun all x _=>all x
  · intro rest x
    by_cases h:Covered x
    · obtain ⟨z,k,R,rfl,ok,hit⟩:=h
      exact excludes ok 0 R (by simpa using hit)
    · exact rest x h
#print axioms gated
#print axioms purchase
#print axioms excludes
#print axioms criterion
end CollatzConjecture.WalletFloorOriginal
