import Collatz.Community.Ledger.WalletHardDonorSupport
import Collatz.Community.Ledger.Lower16ThirdCost
import Collatz.Community.Ledger.Row314UpperRank
import Collatz.Community.Ledger.Row314FloorTable

namespace CollatzConjecture.Row314OwnerExclusion
open Row314CommonRank (parent Guard Paid)
open Row314CriticalTransfer (Active)
open Row314CriticalOriginal (old)
open Row314ResidualBuyerRank (Source rank)
open HeavyLockOriginalPrice (Mark)
open Lower16SiblingPrice (O)
open Lower16DutyEndpoints (b X z)
open WalletHardSharpSpine (a)
open Row314GraphModularAvoid (In)
open Row314BatchRetainedShield (stock)
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open Row314PositiveFloor (Ticket)
open Row314SmallerTransfers (Meets)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 90000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 8192

variable {h t w : ℕ}

/-- Any simple payment at the responsible pre-selector owner prevents
the entire selected buyer from being marked. -/
theorem reject (paid : ∀ j, parent j=O (z t) → Guard j → Paid stock j) :
    ¬Mark Extra (b t) := by
  rintro ⟨_,j,guard,res,five,hit,_⟩
  have keep : Lower16LockPhysical.Keep (parent j) := by
    rcases res.1 with ⟨even,_⟩|⟨_,yes⟩
    · omega
    exact yes
  have locked : In Lower16LockData.target (b t) := by
    dsimp [In,Lower16LockData.target,b,Lower16SiblingPaths.B,NativeUpperPathAPI.value]
    omega
  obtain ⟨k,eq,owner⟩ := Lower16NodeShape.selected five hit locked keep
  change 2223208050643090+5135673858195456*z t=_ at eq
  have e : k=z t := by omega
  rw [e] at owner
  exact res.2.2.2.1 (paid j owner guard)

theorem contact {x y : Form} {i j : ℕ} (prec : 2^i ∣ x.slope) (prec' : 2^j ∣ y.slope)
    (eq : endpoint x i=endpoint y j) (n : ℕ) : Meets (value x n) (value y n) :=
  ⟨i,j,by rw [endpoint_value x i n prec,endpoint_value y j n prec',eq]⟩

def Stops (t : ℕ) :=
  (∀ h, parent h=b t → ¬Source h) ∧ ¬Active old (b t) ∧ ¬Active rank (b t) ∧
    ¬Active Row314UpperRank.cost (b t)

theorem stops (no : ¬Mark Extra (b t)) : Stops t := by
  have miss : ∀ h, parent h=b t → ¬Source h :=
    fun _ addr src => no (WalletHardDonorSupport.marked src.callback addr)
  have orig : ¬Active old (b t) := by
    intro act
    obtain ⟨j,eq,head⟩ := Row314CriticalHead.guards act
    exact miss j eq.symm head.1
  refine ⟨miss,orig,fun x => orig ((Row314CriticalHead.active_iff _).mpr x),?_⟩
  intro active
  have row : b t%72=10 := by dsimp [b,Lower16SiblingPaths.B,NativeUpperPathAPI.value];omega
  obtain ⟨_,root,addr⟩ := (Row314UpperRank.height_one row).mp active
  exact orig (Row314UpperAddress.issued (Row314UpperAddress.assigned addr root))

/-- Price and contact criterion at the original owner. The fee of the
selected terminal is irrelevant once this earlier guard fails. -/
theorem block {c : ℕ} (tag : Ticket c) (lt : c < 2^65*O (z t))
    (l : Meets (O (z t)) c) (u : Meets (9*O (z t)-1) (9*c-1))
    (own : parent h=O (z t)) (guard : Guard h) : Paid stock h := by
  obtain ⟨five,nr,fl⟩ := tag
  have fee : stock c=c := stock_floor (b:=c) five nr fl
  have origin : stock (parent h)=2^65*O (z t) :=
    Lower16ThirdCost.owner_exact (L:=ThreeRow224Closed.scale) (h:=h) (z:=z t) own guard
  have small : stock c < stock (parent h) := by rw [fee,origin]; exact lt
  have atL : Meets (parent h) c := by rw [own];exact l
  have atU : Meets (9*parent h-1) (9*c-1) := by rw [own];exact u
  exact .inr (.inr (.inl ⟨c,by omega,by omega,small,atL,atU⟩))

theorem exclude {c : ℕ} (tag : Ticket c) (lt : c < 2^65*O (z t))
    (l : Meets (O (z t)) c) (u : Meets (9*O (z t)-1) (9*c-1)) : Stops t :=
  stops (reject fun _ => block tag lt l u)

#print axioms reject
#print axioms contact
#print axioms stops
#print axioms block
#print axioms exclude
end CollatzConjecture.Row314OwnerExclusion
