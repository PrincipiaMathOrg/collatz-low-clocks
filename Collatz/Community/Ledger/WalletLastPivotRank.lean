import Collatz.Community.Ledger.WalletLastPivotPurchase
import Collatz.Community.Ledger.WalletDyadicSourceClassification
import Collatz.Community.Ledger.WalletUniversalStockFloor
import Collatz.Community.Ledger.RayPackedReceipts
namespace CollatzConjecture.WalletLastPivotRank
open WalletLastPivotPurchase (O approach)
open WalletDyadicSourceClassification (owner terminal selected terminal_unshielded)
open Row314CommonRank (parent Paid)
open RayFortyClass1841 (Mark)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314BatchRetainedShield (stock)
open RayPackedStock (Ready interior)
open Row314ResidualBuyerRank (Source)
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxHeartbeats 350000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem stock_floor {b : ℕ} (five : b%2304=2098) (nr : ¬Row314OwnThreeFourFive.Raised b)
    (fl : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors b) : stock b=b := by
  have keep := (Row314TwoFamilyIndependentFootprints.protected_five_iff b).2 (Or.inl fl)
  have eqn : b=2098+2304*(b/2304) := by omega
  have live : ThreeRow224Price.Live b := eqn ▸ Original54CrossedRank.h2live _
  change ThreeRow314Price.weight _ _ _ b=b
  rw [ThreeRow314Price.at_open314 live (by omega),
    Row314TwoFamilyPrice.off_six _ (by omega),Row314FlexiblePrice.at_not_one _ (by omega),
    Row314StratifiedPrice.at_floor _ five nr keep fl,Nat.one_mul]

theorem owner_rate (t : ℕ) : stock (owner t)=2^65*owner t :=by
  classical
  have here : WalletDyadicTerminalOwners.occurs (owner t):=by
    refine ⟨(254504242,2293235712),by decide +kernel,?_⟩
    change (23186861362+36691771392*t)%2293235712=254504242%2293235712;omega
  have afar:=WalletDyadicTerminalOwners.no_floor here
  have five : owner t%2304=2098 :=by unfold owner;omega
  have nr : ¬Row314OwnThreeFourFive.Raised (owner t) :=by unfold Row314OwnThreeFourFive.Raised owner;omega
  have foot : Row314FootRank.Foot (owner t) :=by
    refine ⟨Row314FootRank.b243_136,.of243_136,Row314FootRank.b243_136[15]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (23186861362+36691771392*t)%150994944=235629874%150994944;omega
  have mid : Row314StratifiedPrice.Middle (owner t) := Or.inl foot
  have keep :=(Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inr mid)
  have live : ThreeRow224Price.Live (owner t) :=by
    have eq : owner t=2098+2304*(owner t/2304) :=by omega
    exact eq ▸ Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale _ _ (owner t)=_
  rw [ThreeRow314Price.at_open314 live (by omega),
    Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
  have rate : Row314StratifiedPrice.price LowDonors Donors grade (owner t) = Row314StratifiedPrice.middleCharge :=by
    simp [Row314StratifiedPrice.price,five,nr,keep,afar,mid]
  rw [rate];rfl

theorem middle_floor (t : ℕ) : 2^65*owner t ≤ stock (owner t) :=(owner_rate t).ge

theorem without_mark {t : ℕ} (fund : ∀ h,parent h=owner t → Paid stock h) (extra : ℕ→Prop) : ¬Mark extra (terminal t) :=by
  rintro ⟨_,h,_,res,five,⟨z,pick,used,_⟩,_⟩
  obtain ⟨w,hw,head,phys,_⟩:=Row314CompFiveLocate.pick_spec (h/8)
  obtain rfl : z=w :=Option.some.inj (pick.symm.trans hw)
  have kp : Keep (parent h) :=by
    rcases res.1 with ⟨even,_⟩|⟨_,keep⟩
    · omega
    · exact keep
  have buy : ThreeHeightSixGateCertificates.value z.claim.form z.parameter=parent h :=by unfold parent;omega
  obtain ⟨t',_,_,ow,term⟩:=selected used (by unfold terminal;omega) head buy kp
  have eq : t=t' :=by unfold terminal at term;omega
  apply res.2.2.2.1
  exact fund h (eq.symm ▸ ow)

theorem absent {t : ℕ} (fund : ∀ h,parent h=owner t → Paid stock h) {g : ℕ} (parentC : parent g=terminal t) : ¬Source g :=by
  intro src
  rcases src.stalled with ⟨_,shield⟩|⟨m,_⟩
  · exact terminal_unshielded _ (parentC ▸ shield)
  · exact without_mark fund Extra (parentC ▸ m)
namespace physical
open WalletLastPivotPurchase.physical (r depth f chart lower upper margin)
local notation "buyer" =>WalletLastPivotPurchase.physical.owner
private theorem funds (y : ℕ) : stock (f.eval y)=f.eval y :=by
  have ready : Ready 1620665650 603979776 :=interior .b41472_28338Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  obtain ⟨fl,row,nr,_⟩:=ready (102904755076542096971485586246001241266465595742817743470334067081223+673884841700809572420267674002685499401389424171956904322560176422912*y)
  have eq : 1620665650+603979776*(102904755076542096971485586246001241266465595742817743470334067081223+673884841700809572420267674002685499401389424171956904322560176422912*y)=f.eval y :=by unfold f AffineMergeChecker.Aff.eval;dsimp;ring
  change Row314StratifiedPrice.Floor LowDonors (1620665650+603979776*(102904755076542096971485586246001241266465595742817743470334067081223+673884841700809572420267674002685499401389424171956904322560176422912*y)) at fl
  rw [eq] at fl row nr
  exact stock_floor row nr fl
theorem original (y h : ℕ) (addr : parent h=owner (r+2^depth*y)) : Paid stock h :=by
  have be : parent h=(buyer).eval y :=addr.trans (chart y).symm
  have price : stock (f.eval y) < stock (parent h) :=by
    rw [funds,addr,owner_rate]
    change f.eval y < 2^65*O.eval (r+2^depth*y)
    rw [←chart]
    exact (margin y).trans_le (Nat.le_mul_of_pos_left _ (by decide))
  refine Or.inr (Or.inr (Or.inl ⟨f.eval y,?_,?_,price,?_,?_⟩))
  · change 0<62152390920464758583408142768088510595841846828453614310037832480887662011698+407012815740250424569049047604183011326899318500147516554393327102430871027712*y;omega
  · change (62152390920464758583408142768088510595841846828453614310037832480887662011698+407012815740250424569049047604183011326899318500147516554393327102430871027712*y)%9=1;omega
  · refine ⟨163,112,?_⟩;rw [be];exact approach lower y
  · have eq:=approach upper y
    rw [AffineMergeChecker.Aff.eval_nine (buyer) (by decide +kernel) y,AffineMergeChecker.Aff.eval_nine f (by decide +kernel) y,←be] at eq
    exact ⟨247,196,eq⟩
theorem unmarked (extra : ℕ→Prop) (y : ℕ) : ¬Mark extra (terminal (r+2^depth*y)) :=without_mark (original y) extra
theorem no_source (y : ℕ) {g : ℕ} (eq : parent g=terminal (r+2^depth*y)) : ¬Source g :=absent (original y) eq
#print axioms original
#print axioms no_source
end physical
namespace foot
open WalletLastPivotPurchase.foot (r depth f chart lower upper margin)
local notation "buyer" =>WalletLastPivotPurchase.foot.owner
private theorem funds (y : ℕ) : stock (f.eval y)=f.eval y :=by
  have ready : Ready 1579979314 1207959552 :=interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  obtain ⟨fl,row,nr,_⟩:=ready (12854240505763699678934888818254613896688011820444680209+15133202299554932266167184507985899616013737729829371904*y)
  have eq : 1579979314+1207959552*(12854240505763699678934888818254613896688011820444680209+15133202299554932266167184507985899616013737729829371904*y)=f.eval y :=by unfold f AffineMergeChecker.Aff.eval;dsimp;ring
  change Row314StratifiedPrice.Floor LowDonors (1579979314+1207959552*(12854240505763699678934888818254613896688011820444680209+15133202299554932266167184507985899616013737729829371904*y)) at fl
  rw [eq] at fl row nr
  exact stock_floor row nr fl
theorem original (y h : ℕ) (addr : parent h=owner (r+2^depth*y)) : Paid stock h :=by
  have be : parent h=(buyer).eval y :=addr.trans (chart y).symm
  have price : stock (f.eval y) < stock (parent h) :=by
    rw [funds,addr,owner_rate]
    change f.eval y < 2^65*O.eval (r+2^depth*y)
    rw [←chart]
    exact margin y
  refine Or.inr (Or.inr (Or.inl ⟨f.eval y,?_,?_,price,?_,?_⟩))
  · change 0<15527402602642572082028732134068652824576225042395060347626885682+18280296270095745779629656955367987722476926653970185121597227008*y;omega
  · change (15527402602642572082028732134068652824576225042395060347626885682+18280296270095745779629656955367987722476926653970185121597227008*y)%9=1;omega
  · refine ⟨105,74,?_⟩;rw [be];exact approach lower y
  · have eq:=approach upper y
    rw [AffineMergeChecker.Aff.eval_nine (buyer) (by decide +kernel) y,AffineMergeChecker.Aff.eval_nine f (by decide +kernel) y,←be] at eq
    exact ⟨189,158,eq⟩
theorem unmarked (extra : ℕ→Prop) (y : ℕ) : ¬Mark extra (terminal (r+2^depth*y)) :=without_mark (original y) extra
theorem no_source (y : ℕ) {g : ℕ} (eq : parent g=terminal (r+2^depth*y)) : ¬Source g :=absent (original y) eq
#print axioms original
#print axioms no_source
end foot
end CollatzConjecture.WalletLastPivotRank
