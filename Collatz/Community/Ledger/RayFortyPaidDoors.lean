import Collatz.Community.Ledger.FifthBatchPhysical
import Collatz.Community.Ledger.Row314BatchCrossedShield
import Collatz.Community.Ledger.Row314BatchShieldGeometry
import Collatz.Community.Ledger.Row314JointInteriorCore
namespace CollatzConjecture.RayFortyPaidDoors
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open FifthBatchPhysical (stock cost)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048

abbrev b (t : ℕ) := 27023769890578+21134460321792*t
abbrev d (t : ℕ) := 131187391379313202+102597629011034112*t
abbrev e (t : ℕ) := 6005282197906+4696546738176*t
abbrev x (t : ℕ) := 40125677255+31381059609*t

private theorem eval {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k))
    (f lo hi : Form) (j t : ℕ) (pos : 0<f.constant) (prec : 2^j∣f.slope)
    (low : endpoint f j=lo) (top : endpoint (upper f) j=hi) :
    (P (value f t) ↔ P (value lo t)) ∧ (P (9*value f t-1) ↔ P (value hi t)) := by
  simpa only [low,top] using endpoints_labels inv (f:=f) (j:=j) (k:=t) pos prec

theorem arms {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (t : ℕ) :
    (P (b t) ↔ P (x t)) ∧ (P (9*b t-1) ↔ P (3*x t-4)) ∧
    (P (d t) ↔ P (x t)) ∧ (P (9*d t-1) ↔ P (243*x t-1)) ∧
    (P (e t) ↔ P (9*x t-1)) ∧ (P (9*e t-1) ↔ P (3*x t-4)) := by
  have ab := eval inv ⟨27023769890578,21134460321792⟩ ⟨40125677255,31381059609⟩
    ⟨120377031761,94143178827⟩ 30 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have ad := eval inv ⟨131187391379313202,102597629011034112⟩ ⟨40125677255,31381059609⟩
    ⟨9750539572964,7625597484987⟩ 47 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have ae := eval inv ⟨6005282197906,4696546738176⟩ ⟨361131095294,282429536481⟩
    ⟨120377031761,94143178827⟩ 31 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  change (P (b t) ↔ P (x t)) ∧ (P (9*b t-1) ↔ P (120377031761+94143178827*t)) at ab
  change (P (d t) ↔ P (x t)) ∧ (P (9*d t-1) ↔ P (9750539572964+7625597484987*t)) at ad
  change (P (e t) ↔ P (361131095294+282429536481*t)) ∧
    (P (9*e t-1) ↔ P (120377031761+94143178827*t)) at ae
  rw [show 3*x t-4=120377031761+94143178827*t by unfold x;omega,
      show 9*x t-1=361131095294+282429536481*t by unfold x;omega,
      show 243*x t-1=9750539572964+7625597484987*t by unfold x;omega]
  exact ⟨ab.1,ab.2,ad.1,ad.2,ae⟩

theorem prices (t : ℕ) : stock (b t)=2^30*b t ∧ stock (d t)=d t ∧ stock (e t)=2^30*e t := by
  refine ⟨shield_stock (by unfold b;omega)
    (Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray40 t)),?_,
    shield_stock (by unfold e;omega) (Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray30 t))⟩
  have five : d t%2304=2098 := by unfold d;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (d t) := by unfold Row314OwnThreeFourFive.Raised d;omega
  have interior : Row314JointInterior.Donors (d t) := by
    refine ⟨Row314JointInterior.b41472_12772,.b41472_12772Path,
      Row314JointInterior.b41472_12772[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change d t%1207959552=1579979314%1207959552
    unfold d;omega
  have rate : fee (d t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (d t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : d t=2098+2304*(d t/2304) := by omega
  have live : ThreeRow224Price.Live (d t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (d t)=d t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

abbrev Mark (extra : ℕ → Prop) := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra

theorem buyer (extra : ℕ → Prop) (t : ℕ) : cost extra (b t)=Row314CostedPointed.K*(2^30*b t) := by
  classical
  have clear : ¬Mark extra (b t) := by
    rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
    exact Row314BatchShieldGeometry.terminals Row314BatchShieldGeometry.safe used
      (m:=18345885696) (r:=280260370) (by decide +kernel) (by unfold b;omega)
  exact (Row314CostlyTerminalLift.at_retained clear).trans
    (congrArg (fun x => Row314CostedPointed.K*x) (prices t).1)

theorem funded (extra : ℕ → Prop) (t : ℕ) :
    cost extra (d t)<cost extra (b t) ∧ cost extra (e t)<cost extra (b t) := by
  classical
  have k : 0<Row314CostedPointed.K := Nat.succ_pos _
  have buy {c : ℕ} (fit : stock c<2^30*b t) (physical : c<2^30*b t) :
      cost extra c<cost extra (b t) := by
    rw [buyer]
    by_cases hit : Mark extra c
    · rw [show cost extra c=c from Row314CostlyTerminalLift.at_discount hit]
      exact physical.trans_le (Nat.le_mul_of_pos_left _ k)
    rw [show cost extra c=Row314CostedPointed.K*stock c from Row314CostlyTerminalLift.at_retained hit]
    exact Nat.mul_lt_mul_of_pos_left fit k
  obtain ⟨_,pd,pe⟩:=prices t
  constructor
  · apply buy <;> try rw [pd]
    all_goals unfold d b;omega
  · apply buy <;> try rw [pe]
    all_goals unfold e b;omega

theorem labels {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k))
    (extra : ℕ → Prop) (t : ℕ) (below : Below (cost extra) P (b t)) :
    (P (b t) ↔ P (x t)) ∧ (P (b t) ↔ P (243*x t-1)) ∧
    (P (9*b t-1) ↔ P (3*x t-4)) ∧ (P (9*b t-1) ↔ P (9*x t-1)) := by
  obtain ⟨bl,bu,dl,du,el,eu⟩:=arms inv t
  obtain ⟨l,r⟩:=funded extra t
  have qd := below (d t) (by unfold d;omega) (by unfold d;omega) l
  have qe := below (e t) (by unfold e;omega) (by unfold e;omega) r
  exact ⟨bl,bl.trans (dl.symm.trans (qd.trans du)),bu,bu.trans (eu.symm.trans (qe.symm.trans el))⟩

theorem gap {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop)
    (t : ℕ) (below : Below (cost extra) P (b t)) :
    Q P (b t) ↔ (P (9*x t-1) ↔ P (243*x t-1)) := by
  obtain ⟨_,left,_,right⟩:=labels inv extra t below
  exact (iff_congr left right).trans Iff.comm

#print axioms arms
#print axioms prices
#print axioms buyer
#print axioms funded
#print axioms labels
#print axioms gap
end CollatzConjecture.RayFortyPaidDoors
