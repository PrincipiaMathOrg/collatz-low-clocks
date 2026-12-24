import Collatz.Community.Ledger.WalletSoleLockPurchases
import Collatz.Community.Ledger.WalletSoleMiddleFloor
import Collatz.Community.Ledger.WalletLastPivotRank
import Collatz.Community.Ledger.Row314BatchCrossedShield
namespace CollatzConjecture.WalletSoleMiddlePrice
open Row314CommonRank (parent Paid)
open Row314BatchRetainedShield (stock)
open Row314TwoFamilyIndependentFootprints (Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open WalletSoleLockPurchases (O)
open WalletSoleSignedFloor (m c Y)
local notation "T" =>shortcutStep
set_option maxHeartbeats 1900000
set_option maxRecDepth 60000

theorem owner_price (t : ℕ) : stock (O t)=2^65*O t :=by
  classical
  have afar : ¬Row314StratifiedPrice.Floor LowDonors (O t) :=
    WalletSoleMiddleFloor.no_floor (e:=⟨⟨227283517234,21134460321792⟩⟩) (by simp [WalletSoleMiddleFloor.cases]) t
  have five : O t%2304=2098 :=by unfold O;omega
  have nr : ¬Row314OwnThreeFourFive.Raised (O t) :=by unfold Row314OwnThreeFourFive.Raised O;omega
  have foot : Row314FootRank.Foot (O t) :=by
    refine ⟨Row314FootRank.b243_126,.of243_126,Row314FootRank.b243_126[15]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (227283517234+21134460321792*t)%9663676416=5018959666%9663676416;omega
  have mid : Row314StratifiedPrice.Middle (O t) := Or.inl foot
  have keep :=(Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inr mid)
  have live : ThreeRow224Price.Live (O t) :=by
    have eq : O t=2098+2304*(O t/2304) :=by omega
    exact eq ▸ Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale _ _ (O t)=_
  rw [ThreeRow314Price.at_open314 live (by omega),
    Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
  have rate : Row314StratifiedPrice.price LowDonors Donors grade (O t) = Row314StratifiedPrice.middleCharge :=by
    simp [Row314StratifiedPrice.price,five,nr,keep,afar,mid]
  rw [rate];rfl

namespace ordinary
open WalletSoleLockPurchases.ordinary (D progression contact small budget)
theorem unit_price (t : ℕ) : stock (D t)=D t :=by
  have ready : RayPackedStock.Ready 746176709170 309237645312 :=RayPackedStock.interior .b124416_51378Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  have eq : D t=746176709170+309237645312*(193729851238197+18014398509481984*t) :=by unfold D;ring
  rw [eq];obtain ⟨fl,row,nr,_⟩:=ready (193729851238197+18014398509481984*t)
  exact WalletLastPivotRank.stock_floor row nr fl

theorem paid (u h : ℕ) (addr : parent h=O u) (hit : 549755813888∣Y u+17)
    (below : ∀ n,0<n → n<c u → ReachesOne n) :
    Paid stock h :=by
  obtain ⟨t,rfl⟩:=progression hit
  let u:=407280986919+549755813888*t
  have fit : stock (D u)<stock (parent h) :=by rw [unit_price,addr,owner_price];exact budget u
  have ordinary : ReachesOne (parent h) :=by
    rw [addr];exact WalletSoleLockPurchases.owner_below u below
  have smallOne :=WalletSoleLockPurchases.preimage (x:=D u) (j:=128) (below _ (small t).1 (small t).2)
  have cheap : 0<D u :=by unfold D;omega
  have mod9 : D u%9=1 :=by unfold D;omega
  refine .inr (.inr (.inl ⟨D u,cheap,mod9,fit,WalletSoleLockPurchases.same ordinary smallOne,?_⟩))
  rw [addr];exact ⟨30,89,(WalletSoleLockPurchases.upper u).trans (contact u).symm⟩
end ordinary
namespace crossed
open WalletSoleLockPurchases.crossed (D progression contact small budget)
theorem unit_price (t : ℕ) : stock (D t)=D t :=by
  have ready : RayPackedStock.Ready 1579979314 1207959552 :=RayPackedStock.interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  have eq : D t=1579979314+1207959552*(957770870989+89060441849856*t) :=by unfold D;ring
  rw [eq];obtain ⟨fl,row,nr,_⟩:=ready (957770870989+89060441849856*t)
  exact WalletLastPivotRank.stock_floor row nr fl

theorem paid (u h : ℕ) (addr : parent h=O u) (hit : 2147483648∣Y u+17)
    (below : ∀ n,0<n → n<c u → ReachesOne n) :
    Row314PaidCrossed.PaidCrossed stock h :=by
  obtain ⟨t,rfl⟩:=progression hit
  let u:=1406577447+2147483648*t
  have fit : stock (D u)<stock (parent h) :=by rw [unit_price,addr,owner_price];exact budget u
  have ordinary : ReachesOne (parent h) :=by
    rw [addr];exact WalletSoleLockPurchases.owner_below u below
  have smallOne :=WalletSoleLockPurchases.preimage (x:=9*D u-1) (j:=98) (below _ (small t).1 (small t).2)
  have cheap : 0<D u :=by unfold D;omega
  have mod9 : D u%9=1 :=by unfold D;omega
  refine .inr ⟨D u,cheap,mod9,fit,WalletSoleLockPurchases.same ordinary smallOne,?_⟩
  rw [addr];exact ⟨30,67,(WalletSoleLockPurchases.upper u).trans (contact u).symm⟩
end crossed
theorem strict (N H : ℕ) : ∃ u≥H,
    (∀ j≤24+11*N,c u<T^[j] (3*m u) ∧ c u<T^[j] (9*m u)) ∧
    (∀ h,parent h=O u → (∀ n,0<n → n<c u → ReachesOne n) →
      Paid stock h ∧ Row314PaidCrossed.PaidCrossed stock h) :=by
  obtain ⟨u,hu,w,hw⟩:=WalletSoleSignedFloor.locked (N+4) H
  have move : 16*2048^(N+4)*w = (16*2048^4)*(2048^N*w) :=by rw [pow_add];ring
  have divs (b : ℕ) (d : b∣16*2048^4) : b∣Y u+17 :=by rw [hw,move];exact d.trans (dvd_mul_right ..)
  exact ⟨u,hu,fun j hj=>WalletSoleSignedFloor.wall u (N+4) w hw j (by omega),fun h addr below=>
    ⟨ordinary.paid u h addr (divs _ (by decide +kernel)) below,
      crossed.paid u h addr (divs _ (by decide +kernel)) below⟩⟩
#print axioms owner_price
#print axioms ordinary.paid
#print axioms crossed.paid
#print axioms strict
end CollatzConjecture.WalletSoleMiddlePrice
