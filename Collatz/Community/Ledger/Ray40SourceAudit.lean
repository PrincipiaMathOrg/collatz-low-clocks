import Collatz.Community.Ledger.Row314Ray40SmallOdd
import Collatz.Community.Ledger.Row314GlobalLinearPrice
import Collatz.Community.Ledger.Row314BatchShieldCrossed
import Collatz.Community.Ledger.Original54HeightOneRank
import Collatz.Community.Ledger.Ray40IntervalGeometry
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.DirectRayWalletContact
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.RayFortySourcePredecessors
open Function
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open Row314Ray40Expanded (caller)
open Row314Ray40SmallOdd (helper)
open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source Live)
open Row314PrepaidFrontier (old)
open Row314ExternalBudget (previous External)
open Row314CertifiedBudgetRank (Supports)
open Row314SmallerTransfers (Meets)
open ThreeLowPairRank (Q)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

private theorem contacts (t : ℕ) :
    Meets (value caller t) (value helper t) ∧
    Meets (9*value caller t-1) (9*value helper t-1) := by
  constructor
  · refine ⟨30,2,?_⟩
    rw [endpoint_value caller 30 t (by decide +kernel),
      endpoint_value helper 2 t (by decide +kernel)]
    rw [show endpoint caller 30 = endpoint helper 2 by decide +kernel]
  · refine ⟨30,2,?_⟩
    rw [← upper_value caller t (by decide +kernel),
      ← upper_value helper t (by decide +kernel)]
    rw [endpoint_value (upper caller) 30 t (by decide +kernel),
      endpoint_value (upper helper) 2 t (by decide +kernel)]
    rw [show endpoint (upper caller) 30 = endpoint (upper helper) 2 by decide +kernel]

theorem no_previous_support {h t : ℕ} (eq : parent h = value caller t) (src : Source h) :
    ¬ Supports old (parent h) (previous (parent h)) := by
  intro cert
  obtain ⟨cp,cu,odd,_⟩ := Row314Ray40SmallOdd.size t
  have sourceOne : parent h % 576 = 82 :=
    (Row314ResidualBuyerRank.live_facts (show Live (parent h) from ⟨h,rfl,src⟩)).1
  have extB : ¬ External (parent h) := fun bad => bad sourceOne
  have extC : External (value helper t) := by
    unfold External
    omega
  have move : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      Q P (value helper t) → Q P (parent h) := by
    intro P inv hit
    rw [eq]
    exact (Row314Ray40SmallOdd.comparison inv t).mpr hit
  by_cases oldFee : old (value helper t) < old (parent h)
  · apply src.crossed
    apply Or.inl
    right; right; left
    obtain ⟨lo,hi⟩ := contacts t
    exact ⟨value helper t,cp,cu,oldFee,eq.symm ▸ lo,eq.symm ▸ hi⟩
  by_cases previousFee : previous (value helper t) < previous (parent h)
  · exact src.prepaid ⟨value helper t,cp,cu,oldFee,previousFee,move⟩
  have certC : Supports old (value helper t) (previous (parent h)) := by
    rw [eq] at cert
    rw [eq]
    exact (Row314Ray40SmallOdd.support_iff old (previous (value caller t)) t).mp cert
  have prevC : Supports previous (value helper t) (previous (parent h)) :=
    Row314OriginalWallet.supports_iff.mpr certC
  have edge : Row314ExternalBudget.rank (value helper t) <
      Row314ExternalBudget.rank (parent h) :=
    (Row314CertifiedBudgetRank.purchase_iff extB extC previousFee).mpr prevC
  exact src.external ⟨value helper t,cp,cu,extC,previousFee,edge,move⟩

theorem retains_original {h t : ℕ} (eq : parent h = value caller t) (src : Source h) :
    previous (parent h) = old (parent h) := by
  classical
  by_contra different
  have hit : parent h ≤ old (parent h) ∧ Row314PrepaidRank.Certificate old (parent h) := by
    by_contra absent
    apply different
    change Row314PrepaidRank.weight old (parent h) = old (parent h)
    simp [Row314PrepaidRank.weight,absent]
  apply no_previous_support eq src
  have paid : previous (parent h) = parent h := Row314PrepaidRank.at_prepaid hit.1 hit.2
  rw [paid]
  exact hit.2

theorem no_original_support {h t : ℕ} (eq : parent h = value caller t) (src : Source h) :
    ¬ Supports old (parent h) (old (parent h)) := by
  rw [← retains_original eq src]
  exact no_previous_support eq src

theorem no_original_path {h t : ℕ} (eq : parent h = value caller t) (src : Source h) :
    ¬ Row314FundedBasin.Path old (old (parent h)) (parent h) (9*parent h-1) :=
  fun hit => no_original_support eq src
    ((Row314FundedBasin.supports_iff_path old (parent h) (old (parent h))).mpr hit)

#print axioms no_previous_support
#print axioms retains_original
#print axioms no_original_support
#print axioms no_original_path
end CollatzConjecture.RayFortySourcePredecessors

namespace CollatzConjecture.Ray40SourceAudit
open Row314Ray40Expanded (caller)
open ThreeHeightSixGateCertificates (value)
open Row314ResidualBuyerRank (Live rank)
open Row314CertifiedBudgetRank (Supports)
open Row314PrepaidFrontier (old)
private theorem value_def (f : ThreeHeightSixGateCertificates.Form) (k : ℕ) :
    value f k = f.constant+f.slope*k := rfl
open Row314ExternalBudget (previous)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open Row314SmallerTransfers (Meets)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 25000

theorem wall (t : ℕ) (pay : Supports old (value caller t) (old (value caller t))) :
    ¬Live (value caller t) := by
  rintro ⟨h,address,source⟩
  exact RayFortySourcePredecessors.no_original_support address source (address.symm ▸ pay)

theorem head (t : ℕ)
    (pay : ∀ P : ℕ → Prop, (∀ n,P n↔P (shortcutStep n)) → Below rank P (value caller t) → Q P (value caller t)) :
    ¬Live (value caller t) := by
  intro live
  let b := value caller t
  have cert : Supports rank b (rank b) := pay
  have preceding : Supports previous b (previous b) :=
    (Row314BudgetRankFusion.budget_iff (W:=previous) (M:=fun c => ¬Live c) (b:=b) (x:=b)
      (not_not_intro live)).mp cert
  have original : Supports old b (previous b) := Row314OriginalWallet.supports_iff.mp preceding
  exact wall t (Row314CertifiedBudgetRank.mono original (Row314PrepaidRank.le_old old b)) live

theorem funded_not_live (t : ℕ) (f : Row314Ray40ThreeGates.Funded t) : ¬Live (value caller t) :=
  head t (fun _ inv => Row314Ray40ThreeGates.pay inv f)

theorem purchased_not_live (t : ℕ) (p : Row314ResidualBuyerRank.Purchased (value caller t)) :
    ¬Live (value caller t) :=
  head t (fun _ inv => Row314ResidualBuyerRank.pay inv p)

theorem not_meets (t : ℕ) (live : Live (value caller t)) :
    ¬Meets (value caller t) (9*value caller t-1) :=
  fun meeting => wall t (fun _ inv _ => meet_labels inv meeting) live

#print axioms wall
#print axioms head
#print axioms funded_not_live
#print axioms purchased_not_live
#print axioms not_meets
end CollatzConjecture.Ray40SourceAudit


namespace CollatzConjecture.Ray40AuditFloor
open Row314BatchRetainedShield (stock)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314TwoFamilyIndependentPointed (fee Keep)
theorem floor_stock {c : ℕ} (five : c%2304=2098) (nr : ¬Row314OwnThreeFourFive.Raised c)
    (floor : Row314StratifiedPrice.Floor LowDonors c) : stock c=c := by
  have keep : Keep c := (Row314TwoFamilyIndependentFootprints.protected_five_iff c).mpr (.inl floor)
  have unit : fee c=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade c=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.at_floor grade five nr keep floor
  have eq : c=2098+2304*(c/2304) := by omega
  have live : ThreeRow224Price.Live c := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ c=c
  rw [ThreeRow314Price.at_open314 live (by omega),unit,Nat.one_mul]

end CollatzConjecture.Ray40AuditFloor

namespace CollatzConjecture.Ray40AuditDoors
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open Row314BatchShieldCrossed (cost)
open Row314BatchRetainedShield (stock)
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
end CollatzConjecture.Ray40AuditDoors

namespace CollatzConjecture.Ray40AuditWholeTail
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open Ray40AuditDoors (b x)
open Row314BatchShieldCrossed (cost)
open Row314BatchRetainedShield (stock)
open Row314LocalizedFootprints (LowDonors)
open private endpoints_labels endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
theorem door {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (f lo hi : Form) (j t : ℕ) (pos : 0 < f.constant) (prec : 2^j∣f.slope)
    (l : endpoint f j=lo) (r : endpoint (upper f) j=hi) (p : Q P (value f t)) :
    P (value lo t) ↔ P (value hi t) := by
  obtain ⟨a,b⟩:=endpoints_labels inv (k:=t) pos prec
  rw [l] at a
  rw [r] at b
  exact a.symm.trans (p.trans b)

theorem affordable {P : ℕ → Prop} (extra : ℕ → Prop) (t c : ℕ)
    (pos : 0 < c) (five : c%2304=2098) (nr : ¬Row314OwnThreeFourFive.Raised c)
    (floor : Row314StratifiedPrice.Floor LowDonors c) (small : c<2^30*b t)
    (below : Below (cost extra) P (b t)) : Q P c := by
  apply below c pos (by omega)
  classical
  have k : 0<Row314CostedPointed.K := Nat.succ_pos _
  rw [Ray40AuditDoors.buyer]
  by_cases mark : Ray40AuditDoors.Mark extra c
  · rw [show cost extra c=c from Row314CostlyTerminalLift.at_discount mark]
    exact small.trans_le (Nat.le_mul_of_pos_left _ k)
  rw [show cost extra c=Row314CostedPointed.K*stock c from Row314CostlyTerminalLift.at_retained mark,
      Ray40AuditFloor.floor_stock five nr floor]
  exact Nat.mul_lt_mul_of_pos_left small k
theorem endvalue (f endform : Form) (j u : ℕ) (prec : 2^j∣f.slope)
    (same : endpoint f j=endform) : shortcutStep^[j] (value f u)=value endform u := by
  simpa only [same] using endpoint_value f j u prec

theorem follow_label {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (j a : ℕ) :
    P a ↔ P (shortcutStep^[j] a) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply'];exact ih.trans (inv _)

private abbrev node32_0 (t : ℕ) := 77740676366934322+60798594969501696*t
private theorem floor32_0 (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (node32_0 t) := by
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b124416_106674,.b124416_106674Path,Row314JointInterior.b124416_106674[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (77740676366934322+60798594969501696*t)%38654705664=110451958066%38654705664
  omega
private theorem link32_0 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    (t : ℕ) (below : Below (cost extra) P (b t)) : P (40125677255+31381059609*t) ↔ P (9750539572211+7625597484987*t) := by
  apply door inv ⟨77740676366934322,60798594969501696⟩ ⟨40125677255,31381059609⟩ ⟨9750539572211,7625597484987⟩ 51 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply affordable extra t (node32_0 t) (by unfold node32_0;omega) (by unfold node32_0;omega)
    (by unfold Row314OwnThreeFourFive.Raised node32_0;omega) (floor32_0 t) (by unfold node32_0 b;omega) below
private abbrev node32_1 (t : ℕ) := 25187979142886713138+19698744770118549504*t
private theorem floor32_1 (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (node32_1 t) := by
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b124416_106674,.b124416_106674Path,Row314JointInterior.b124416_106674[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (25187979142886713138+19698744770118549504*t)%12524124635136=35786434406194%12524124635136
  omega
private theorem link32_1 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    (t : ℕ) (below : Below (cost extra) P (b t)) : P (9750539572211+7625597484987*t) ↔ P (789793705348996+617673396283947*t) := by
  apply door inv ⟨25187979142886713138,19698744770118549504⟩ ⟨9750539572211,7625597484987⟩ ⟨789793705348996,617673396283947⟩ 53 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply affordable extra t (node32_1 t) (by unfold node32_1;omega) (by unfold node32_1;omega)
    (by unfold Row314OwnThreeFourFive.Raised node32_1;omega) (floor32_1 t) (by unfold node32_1 b;omega) below
private abbrev node32_2 (t : ℕ) := 442757445871055410+346266997912240128*t
private theorem floor32_2 (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (node32_2 t) := by
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b124416_106674,.b124416_106674Path,Row314JointInterior.b124416_106674[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (442757445871055410+346266997912240128*t)%220150628352=629058417202%220150628352
  omega
private theorem link32_2 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    (t : ℕ) (below : Below (cost extra) P (b t)) : P (789793705348996+617673396283947*t) ↔ P (3250179857405+2541865828329*t) := by
  apply door inv ⟨442757445871055410,346266997912240128⟩ ⟨789793705348996,617673396283947⟩ ⟨3250179857405,2541865828329⟩ 44 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply affordable extra t (node32_2 t) (by unfold node32_2;omega) (by unfold node32_2;omega)
    (by unfold Row314OwnThreeFourFive.Raised node32_2;omega) (floor32_2 t) (by unfold node32_2 b;omega) below
private abbrev node32_3 (t : ℕ) := 2865832293714143968306+2241279404955710521344*t
private theorem floor32_3 (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (node32_3 t) := by
  apply Or.inl;apply Or.inl
  refine ⟨⟨546706,419904⟩,Row314JointCheap.book729_220,.of729_220, Row314JointCheap.book729_220[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),(303674517071420+237494511599616*t),?_,?_⟩
  · refine ⟨Row314FootRank.b81_64,.of81_64,Row314FootRank.b81_64[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (546706+419904*(303674517071420+237494511599616*t))%663552=1189522%663552
    omega
  · change (2865832293714143968306+2241279404955710521344*t)=12287026+9437184*(303674517071420+237494511599616*t)
    ring
private theorem link32_3 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    (t : ℕ) (below : Below (cost extra) P (b t)) : P (120377031761+94143178827*t) ↔ P (7108143348447214+5559060566555523*t) := by
  apply door inv ⟨2865832293714143968306,2241279404955710521344⟩ ⟨120377031761,94143178827⟩ ⟨7108143348447214,5559060566555523⟩ 63 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply affordable extra t (node32_3 t) (by unfold node32_3;omega) (by unfold node32_3;omega)
    (by unfold Row314OwnThreeFourFive.Raised node32_3;omega) (floor32_3 t) (by unfold node32_3 b;omega) below
theorem pay32 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop) (u : ℕ)
    (below : Below (cost extra) P (b (2842015265+2^32*u))) : Q P (b (2842015265+2^32*u)) := by
  let t := 2842015265+2^32*u
  obtain ⟨bl,bu,_,_⟩:=Ray40AuditDoors.arms inv t
  change P (9*b t-1) ↔ P (3*x t-4) at bu
  rw [show 3*x t-4=(120377031761+94143178827*t) by unfold x;omega] at bu
  have left := bl.trans ((link32_0 inv extra t below).trans ((link32_1 inv extra t below).trans ((link32_2 inv extra t below))))
  have right := bu.trans ((link32_3 inv extra t below))
  have e0 : shortcutStep^[32] (3250179857405+2541865828329*t)=(651631024152234016550+984770902183611232881*u) := by
    rw [show (3250179857405+2541865828329*t)=(7224021488943067299590+10917230603493005328384*u) by unfold t;ring]
    exact endvalue ⟨7224021488943067299590,10917230603493005328384⟩ ⟨651631024152234016550,984770902183611232881⟩ 32 u (by decide) (by decide +kernel)
  have e1 : shortcutStep^[32] (7108143348447214+5559060566555523*t)=(651631024152234016550+984770902183611232881*u) := by
    rw [show (7108143348447214+5559060566555523*t)=(15798934996318488184505809+23875983329839202653175808*u) by unfold t;ring]
    exact endvalue ⟨15798934996318488184505809,23875983329839202653175808⟩ ⟨651631024152234016550,984770902183611232881⟩ 32 u (by decide) (by decide +kernel)
  have al:=(follow_label inv 32 (3250179857405+2541865828329*t))
  have ar:=(follow_label inv 32 (7108143348447214+5559060566555523*t))
  rw [e0] at al
  rw [e1] at ar
  exact left.trans (al.trans (ar.symm.trans right.symm))
#print axioms pay32
private abbrev node65_0 (t : ℕ) := 7642219450164538606642+5976745079881894723584*t
private theorem floor65_0 (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (node65_0 t) := by
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b13824_11442,.b13824_11442Path,Row314JointInterior.b13824_11442[12]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (7642219450164538606642+5976745079881894723584*t)%4831838208=13663044658%4831838208
  omega
private theorem link65_0 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    (t : ℕ) (below : Below (cost extra) P (b t)) : P (40125677255+31381059609*t) ↔ P (5181836501194417802+4052555153018976267*t) := by
  apply door inv ⟨7642219450164538606642,5976745079881894723584⟩ ⟨40125677255,31381059609⟩ ⟨5181836501194417802,4052555153018976267⟩ 66 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply affordable extra t (node65_0 t) (by unfold node65_0;omega) (by unfold node65_0;omega)
    (by unfold Row314OwnThreeFourFive.Raised node65_0;omega) (floor65_0 t) (by unfold node65_0 b;omega) below
private abbrev node65_1 (t : ℕ) := 14926209862985355826+11673330234144325632*t
private theorem floor65_1 (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (node65_1 t) := by
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b41472_12772,.b41472_12772Path,Row314JointInterior.b41472_12772[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (14926209862985355826+11673330234144325632*t)%1207959552=1579979314%1207959552
  omega
private theorem link65_1 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    (t : ℕ) (below : Below (cost extra) P (b t)) : P (120377031761+94143178827*t) ↔ P (263264568459083+205891132094649*t) := by
  apply door inv ⟨14926209862985355826,11673330234144325632⟩ ⟨120377031761,94143178827⟩ ⟨263264568459083,205891132094649⟩ 57 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply affordable extra t (node65_1 t) (by unfold node65_1;omega) (by unfold node65_1;omega)
    (by unfold Row314OwnThreeFourFive.Raised node65_1;omega) (floor65_1 t) (by unfold node65_1 b;omega) below
theorem pay65 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop) (u : ℕ)
    (below : Below (cost extra) P (b (21867814926590260769+2^65*u))) : Q P (b (21867814926590260769+2^65*u)) := by
  let t := 21867814926590260769+2^65*u
  obtain ⟨bl,bu,_,_⟩:=Ray40AuditDoors.arms inv t
  change P (9*b t-1) ↔ P (3*x t-4) at bu
  rw [show 3*x t-4=(120377031761+94143178827*t) by unfold x;omega] at bu
  have left := bl.trans ((link65_0 inv extra t below))
  have right := bu.trans ((link65_1 inv extra t below))
  have e0 : shortcutStep^[65] (5181836501194417802+4052555153018976267*t)=(54951523530680148929044771170923+92709463147897837085761925410587*u) := by
    rw [show (5181836501194417802+4052555153018976267*t)=(88620526066018647498960091346146587125+149512895504667811135127314759830994944*u) by unfold t;ring]
    exact endvalue ⟨88620526066018647498960091346146587125,149512895504667811135127314759830994944⟩ ⟨54951523530680148929044771170923,92709463147897837085761925410587⟩ 65 u (by decide) (by decide +kernel)
  have e1 : shortcutStep^[65] (263264568459083+205891132094649*t)=(54951523530680148929044771170923+92709463147897837085761925410587*u) := by
    rw [show (263264568459083+205891132094649*t)=(4502389171671932505154706667984164+7596042041592633802526409325805568*u) by unfold t;ring]
    exact endvalue ⟨4502389171671932505154706667984164,7596042041592633802526409325805568⟩ ⟨54951523530680148929044771170923,92709463147897837085761925410587⟩ 65 u (by decide) (by decide +kernel)
  have al:=(follow_label inv 65 (5181836501194417802+4052555153018976267*t))
  have ar:=(follow_label inv 65 (263264568459083+205891132094649*t))
  rw [e0] at al
  rw [e1] at ar
  exact left.trans (al.trans (ar.symm.trans right.symm))
#print axioms pay65
end CollatzConjecture.Ray40AuditWholeTail

namespace CollatzConjecture.Ray40AuditBeyond
open Row314CommonRank (Below)
open Ray40AuditDoors (x b)
open Row314BatchShieldCrossed (cost)
open ThreeLowPairRank (Q)
open Row314LocalizedFootprints (LowDonors)
open Ray40AuditWholeTail (door affordable endvalue follow_label)
set_option maxHeartbeats 8000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 2048
private abbrev donor (t : ℕ) := 26535484201822151986+20752587082923245568*t
private theorem floor (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (donor t) := by
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b41472_28338,.b41472_28338Path,Row314JointInterior.b41472_28338[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (26535484201822151986+20752587082923245568*t)%603979776=1620665650%603979776
  omega
theorem paid {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop) (u : ℕ)
    (below : Below (cost extra) P (b (2066241023243409176+2^61*u))) :
    Q P (b (2066241023243409176+2^61*u)) := by
  let t:=2066241023243409176+2^61*u
  obtain ⟨left,_,_,right⟩:=Ray40AuditDoors.labels inv extra t below
  have extraDoor := affordable extra t (donor t) (by unfold donor;omega) (by unfold donor;omega)
    (by unfold Row314OwnThreeFourFive.Raised donor;omega) (floor t) (by unfold donor b;omega) below
  have link := door inv ⟨26535484201822151986,20752587082923245568⟩ ⟨361131095294,282429536481⟩ ⟨87754856156201,68630377364883⟩ 61 t
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) extraDoor
  change P (361131095294+282429536481*t) ↔ P (87754856156201+68630377364883*t) at link
  rw [show 9*x t-1=361131095294+282429536481*t by unfold x;omega] at right
  have r0 : shortcutStep^[61] (40125677255+31381059609*t)=37986259212384483284837920451+42391158275216203514294433201*u := by
    rw [show 40125677255+31381059609*t=64840832716962577908559249439+72359796921130866126794784768*u by unfold t;ring]
    exact endvalue ⟨64840832716962577908559249439,72359796921130866126794784768⟩ ⟨37986259212384483284837920451,42391158275216203514294433201⟩ 61 u (by decide) (by decide +kernel)
  have r1 : shortcutStep^[61] (87754856156201+68630377364883*t)=37986259212384483284837920451+42391158275216203514294433201*u := by
    rw [show 87754856156201+68630377364883*t=141806901151997157886019078522609+158250875866513204219300194287616*u by unfold t;ring]
    exact endvalue ⟨141806901151997157886019078522609,158250875866513204219300194287616⟩ ⟨37986259212384483284837920451,42391158275216203514294433201⟩ 61 u (by decide) (by decide +kernel)
  have al:=follow_label inv 61 (x t)
  change P (x t) ↔ P (shortcutStep^[61] (40125677255+31381059609*t)) at al
  have ar:=follow_label inv 61 (87754856156201+68630377364883*t)
  rw [r0] at al
  rw [r1] at ar
  exact left.trans (al.trans (ar.symm.trans (link.symm.trans right.symm)))
private theorem recover_address (c d z m r t w : ℕ) (cop : Nat.Coprime m d)
    (sample : Nat.ModEq m (c + d * r) z) (small : r < m) (h : c + d * t = z + m * w) :
    t=r+m*(t/m) := by
  have phase : Nat.ModEq m (c+d*t) z := by
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have mul := Nat.ModEq.add_left_cancel' c (phase.trans sample.symm)
  have same := Nat.ModEq.cancel_left_of_coprime cop mul
  change t%m=r%m at same
  rw [Nat.mod_eq_of_lt small] at same
  calc t = t%m+m*(t/m) := (Nat.mod_add_div t m).symm
       _ = r+m*(t/m) := by rw [same]

theorem address32 {t w : ℕ} (eq : x t=0+2^32*w) : t=2842015265+2^32*(t/2^32) := by
  exact recover_address 40125677255 31381059609 0 (2^32) 2842015265 t w
    (by decide +kernel) (by decide +kernel) (by decide +kernel) eq

theorem address65 {t w : ℕ} (eq : x t=0+2^65*w) : t=21867814926590260769+2^65*(t/2^65) := by
  exact recover_address 40125677255 31381059609 0 (2^65) 21867814926590260769 t w
    (by decide +kernel) (by decide +kernel) (by decide +kernel) eq

theorem address61 {t w : ℕ} (eq : x t=31+2^61*w) : t=2066241023243409176+2^61*(t/2^61) := by
  exact recover_address 40125677255 31381059609 31 (2^61) 2066241023243409176 t w
    (by decide +kernel) (by decide +kernel) (by decide +kernel) eq

#print axioms paid
#print axioms address32
#print axioms address65
#print axioms address61
end CollatzConjecture.Ray40AuditBeyond

namespace CollatzConjecture.Ray40AuditOddCore
open Function
open ThreeHeightSixGateCertificates (Form value endpoint)
open private endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem odd_step {m : ℕ} (pos : 0 < m) : shortcutStep (2*m-1)=3*m-1 := by
  rw [shortcutStep,if_neg (show ¬Even (2*m-1) by intro ⟨i,h⟩;omega)]
  omega

private theorem odd_run (s m : ℕ) (pos : 0 < m) : shortcutStep^[s] (2^s*m-1)=3^s*m-1 := by
  induction s generalizing m with
  | zero => simp
  | succ j ih =>
    have power : 2^(j+1)*m=2*(2^j*m) := by rw [pow_succ];ring
    rw [power,iterate_succ_apply,odd_step (Nat.mul_pos (Nat.pow_pos (by decide)) pos),show 3*(2^j*m)=2^j*(3*m) by ring,ih _ (by omega),pow_succ]
    ring

private theorem double (m : ℕ) : shortcutStep (2*m)=m := by
  simp [shortcutStep,show Even (2*m) by exact ⟨m,by omega⟩]

/-- The two fixed paid arms exit the same odd run into one universal affine pair. -/
theorem exit (s v n : ℕ) (pos : 0 < v) (digit : 9*3^s*v=2*n+1) :
    shortcutStep^[s+1] (9*(2^s*v)-1)=n ∧
    shortcutStep^[s+1] (243*(2^s*v)-1)=27*n+13 := by
  have run (m : ℕ) (hm : 0 < m) :
      shortcutStep^[s+1] (m*(2^s*v)-1)=shortcutStep (3^s*(m*v)-1) := by
    rw [iterate_succ_apply',show m*(2^s*v)=2^s*(m*v) by ring,odd_run s _ (Nat.mul_pos hm pos)]
  rw [run 9 (by decide),run 243 (by decide),
    show 3^s*(9*v)=9*3^s*v by ring,
    show 3^s*(243*v)=27*(9*3^s*v) by ring,digit,
    show 2*n+1-1=2*n by omega,show 27*(2*n+1)-1=2*(27*n+13) by omega,double,double]
  exact ⟨rfl,rfl⟩

private theorem extract (f expected : Form) (j u : ℕ) (prec : 2^j∣f.slope)
    (eq : endpoint f j=expected) : shortcutStep^[j] (value f u)=value expected u := by
  simpa only [eq] using endpoint_value f j u prec

theorem contact (u : ℕ) :
    shortcutStep^[7] (73+128*u)=47+81*u ∧
    shortcutStep^[7] (27*(73+128*u)+13)=47+81*u ∧
    shortcutStep^[6] (73+128*u)=94+162*u ∧
    shortcutStep^[6] (27*(73+128*u)+13)=31+54*u := by
  rw [show 27*(73+128*u)+13=1984+3456*u by omega]
  exact ⟨extract ⟨73,128⟩ ⟨47,81⟩ 7 u (by decide) (by decide +kernel),
    extract ⟨1984,3456⟩ ⟨47,81⟩ 7 u (by decide) (by decide +kernel),
    extract ⟨73,128⟩ ⟨94,162⟩ 6 u (by decide) (by decide +kernel),
    extract ⟨1984,3456⟩ ⟨31,54⟩ 6 u (by decide) (by decide +kernel)⟩

theorem exact_clock (s v u : ℕ) (pos : 0 < v) (digit : 9*3^s*v=2*(73+128*u)+1) :
    shortcutStep^[s+8] (9*(2^s*v)-1)=shortcutStep^[s+8] (243*(2^s*v)-1) ∧
    ∀ j<s+8, shortcutStep^[j] (9*(2^s*v)-1)≠shortcutStep^[j] (243*(2^s*v)-1) := by
  obtain ⟨a,b⟩ := exit s v _ pos digit
  obtain ⟨al,au,bl,bu⟩ := contact u
  constructor
  · rw [show s+8=7+(s+1) by omega,iterate_add_apply shortcutStep 7 (s+1),iterate_add_apply shortcutStep 7 (s+1),a,b,al,au]
  · intro j hj eq
    have eq' := congrArg (shortcutStep^[s+7-j]) eq
    change shortcutStep^[s+7-j] (shortcutStep^[j] _) = shortcutStep^[s+7-j] (shortcutStep^[j] _) at eq'
    rw [←iterate_add_apply,←iterate_add_apply,show s+7-j+j=6+(s+1) by omega] at eq'
    rw [iterate_add_apply shortcutStep 6 (s+1),iterate_add_apply shortcutStep 6 (s+1),a,b,bl,bu] at eq'
    omega

#print axioms exit
#print axioms contact
#print axioms exact_clock
end CollatzConjecture.Ray40AuditOddCore

namespace CollatzConjecture.Ray40AuditEveryValuation
open Ray40AuditDoors (b x)
open private label from Collatz.Community.Ledger.DirectRayWalletContact
open Row314BatchShieldCrossed (cost)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)

theorem pay {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    (t s v u : ℕ) (pos : 0 < v) (address : x t=2^s*v)
    (digit : 9*3^s*v=2*(73+128*u)+1) (below : Below (cost extra) P (b t)) : Q P (b t) := by
  apply (Ray40AuditDoors.gap inv extra t below).mpr
  apply label inv
  refine ⟨s+8,s+8,?_⟩
  rw [address]
  exact (Ray40AuditOddCore.exact_clock s v u pos digit).1

end CollatzConjecture.Ray40AuditEveryValuation

namespace CollatzConjecture.Ray40IntervalPrice
open Row314Ray40Expanded (caller)
open ThreeHeightSixGateCertificates (value)
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeRow224Closed (scale)
open Row314OwnOneFullGradeTable (grade)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private cap off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_old from Collatz.Community.Ledger.ThreeLowPairRank
open private free_mod from Collatz.Community.Ledger.TriplingNineStackedThree

set_option exponentiation.threshold 30000
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

abbrev A : ℕ := 2^1119*(2102928824402888884224*2^34+1)^2 *
  (324518553658426726783156020576256 *
    221464253713733114084818657377881155357234379651943905422706614710235088513393768792064) *
  (24583*2308*3073*3641^2)

private abbrev Mark := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra
private noncomputable abbrev stock := ThreeRow314Price.weight scale fee
  (Row314TariffBottom.ceiling Row314FootRank.high)

private theorem free_at (j : ℕ) : TriplingNineStackedThree.Free (10+288*j) := by
  apply (free_mod (10+288*j)).mp
  have phase : (10+288*j)%576=10 ∨ (10+288*j)%576=298 := by omega
  rcases phase with residue | residue <;> rw [residue] <;> decide +kernel

private theorem stock_at (j : ℕ) : stock (10+288*j)=A*(10+288*j) := by
  classical
  let c := 10+288*j
  have free := free_at j
  change TriplingNineStackedThree.Free c at free
  have off : ¬TriplingNineStackedThree.Bottom c := by
    rintro (row | row | row) <;> unfold c at row <;> omega
  have cheap : ¬ThreeCompanionSevenRank.Cheap7 c := by
    rintro (⟨row,_⟩ | ⟨row,_,_,_⟩ | ⟨row,_,_,_⟩)
    · exact off (.inl row)
    · exact off (.inr (.inl row))
    · exact off (.inr (.inr row))
  have live : ¬ThreeRow224Price.Live c := by
    rintro ⟨_, row | row⟩ <;> unfold c at row <;> omega
  have tier : TriplingNineStackedThree.tier c=5 := by
    have row : c%144=10 := by unfold c; omega
    simp [TriplingNineStackedThree.tier, row]
  have roof : Row314TariffBottom.ceiling Row314FootRank.high * scale^4 = 2^1119 := by
    decide +kernel
  change ThreeRow224Price.W
      (ThreeRow314Price.coefficient scale fee (Row314TariffBottom.ceiling Row314FootRank.high))
      (Row314TariffBottom.ceiling Row314FootRank.high * scale^4) c = A*c
  rw [ThreeRow224Price.W,ite_eq_right live,roof]
  change 2^1119*ThreeLowPairRank.W ThreeRow303Closed.budget c=A*c
  rw [ThreeLowPairRank.W,factor_old ThreeRow303Closed.budget c (Or.inl cheap),off_price c off,
    TriplingNineStackedThree.rank,ite_eq_left free,tier]
  have capValue : cap = 324518553658426726783156020576256 *
      221464253713733114084818657377881155357234379651943905422706614710235088513393768792064 := by
    decide +kernel
  rw [capValue]
  simp only [A,ThreeLowPairRank.step,ThreeLowPairRank.tariff,ThreeRow303Closed.budget,
    TriplingNineStackedThree.weight,pow_two,Nat.mul_assoc]

/-- The only comparisons used by the interval have this exact old fee. -/
theorem row_fee (j : ℕ) : old (10+288*j)=K*A*(10+288*j) := by
  classical
  have off : ¬Mark (10+288*j) := by
    intro hit
    have phase := hit.1.1
    omega
  have priced : old (10+288*j)=K*stock (10+288*j) := Row314CostlyTerminalLift.at_retained off
  exact priced.trans ((congrArg (K*·) (stock_at j)).trans (Nat.mul_assoc K A _).symm)

theorem coefficient_pos : 0 < K*A := Nat.mul_pos (Nat.succ_pos _) (by decide +kernel)

theorem buyer_phase (t : ℕ) : value caller t%576=82 := by rw [show caller = ⟨27023769890578,21134460321792⟩ from rfl]; simp only [CollatzConjecture.Ray40SourceAudit.value_def]; omega

/-- The exact old wallet of the physical ray-40 buyer. -/
theorem buyer_fee (t : ℕ) : old (value caller t)=K*(2^30*value caller t) := by
  classical
  have clear : ¬Mark (value caller t) :=
    Row314BatchShieldCrossed.unmarked (m:=18345885696) (r:=280260370)
      (by decide +kernel) (by rw [show caller = ⟨27023769890578,21134460321792⟩ from rfl]; simp only [CollatzConjecture.Ray40SourceAudit.value_def]; omega)
  have shield : Shield (value caller t) := by
    exact Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray40 t)
  have live : ThreeRow224Price.Live (value caller t) := by
    have addr : value caller t=82+576*(value caller t/576) := by have := buyer_phase t;omega
    rw [addr]
    exact Original54HeightOneRank.live _
  have fee_eq : fee (value caller t)=2^30 := by
    change Row314TwoFamilyPrice.price _ _ _ _ grade (value caller t)=_
    have phase := buyer_phase t
    rw [Row314TwoFamilyPrice.off_six grade (by omega), Row314FlexiblePrice.at_low grade phase shield] <;> rfl
  have row : value caller t%288=82 := by have := buyer_phase t;omega
  have stock_eq : stock (value caller t)=2^30*value caller t :=
    (ThreeRow314Price.at_open314 (L:=scale) (price:=fee)
      (multiplier:=Row314TariffBottom.ceiling Row314FootRank.high) live row).trans
      (congrArg (·*value caller t) fee_eq)
  have retained : old (value caller t)=K*stock (value caller t) := Row314CostlyTerminalLift.at_retained clear
  rw [retained,stock_eq]

#print axioms row_fee
#print axioms buyer_fee
end CollatzConjecture.Ray40IntervalPrice

namespace CollatzConjecture.Ray40IntervalPayment
open Function
open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalPrice (A row_fee coefficient_pos)
open Row314PrepaidFrontier (old)
open Row314ExternalBudget (previous)
open Row314ExternalFrontier (Gap)
open Row314ResidualBuyerRank (rank Source Purchased)
open Row314CostedPointed (K)
open Row314CommonRank (Below parent)
open Row314CertifiedBudgetRank (Supports)
open Row314FundedBasin (Path)
open Row314SmallerTransfers (Meets)
open Row314Ray40Expanded (caller)
open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option exponentiation.threshold 30000
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

private theorem buyer_chart (v : ℕ) : buyer v=value caller (1+8*v) := by
  rw [show caller = ⟨27023769890578,21134460321792⟩ from rfl]
  simp only [buyer,CollatzConjecture.Ray40SourceAudit.value_def]
  ring

/-- Two endpoints reached with the one original Batch wallet. -/
def Fits (b : ℕ) : Prop := ∃ a d,
  Path old (old b) b a ∧ Path old (old b) (9*b-1) d ∧ 0<a ∧ 0<d ∧ K*A*(196609*max a d)≤old b

private theorem support {b : ℕ} (fit : Fits b) : Supports old b (old b) := by
  obtain ⟨a,d,lo,hi,ap,dp,room⟩ := fit
  intro P inv below
  have bridge := Row314GlobalLinearPrice.compare inv (fun j => (row_fee j).le)
    coefficient_pos room below ap (le_max_left a d) dp (le_max_right a d)
  exact (Row314FundedBasin.label inv below lo).trans
    (bridge.trans (Row314FundedBasin.label inv below hi).symm)

theorem path {b : ℕ} (fit : Fits b) : Path old (old b) b (9*b-1) :=
  (Row314FundedBasin.supports_iff_path _ _ _).mp (support fit)

/-- Replay the old-budget support after every applicable buyer repricing. -/
theorem pay {b : ℕ} {P : ℕ → Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fit : Fits b) :
    Below rank P b → Q P b := by
  apply Row314OriginalWallet.pay_if_original inv
  intro retained below
  apply (Row314CertifiedBudgetRank.step_iff inv b).mp _ below
  intro prior
  exact support fit P inv (fun c cp row fee => prior c cp row
    ((Row314PrepaidRank.le_old old c).trans_lt (fee.trans_eq retained.symm)))

private theorem orbit_data {k : ℕ} (positive : 0<k) (v : ℕ) (phase : terminal v%4^k=1) :
  ∃ w, 0<w ∧ 5387*4^k*w≤buyer v ∧
    shortcutStep^[33+2*k] (buyer v)=1+3^k*w ∧
    shortcutStep^[33+2*k] (9*buyer v-1)=2+3^(k+1)*w := by
  obtain ⟨w,wp,addr⟩ := Ray40IntervalGeometry.chart k v phase
  obtain ⟨lo,hi⟩ := Ray40IntervalGeometry.deep_endpoints positive addr
  have wide := Ray40IntervalGeometry.large_buyer v
  rw [addr] at wide
  have smaller : 4^k*w ≤ 1+4^k*w := by omega
  have size : 5387*4^k*w≤buyer v := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ smaller).trans wide.le
  exact ⟨w,wp,size,lo,hi⟩

private theorem maximum (k w : ℕ) : max (1+3^k*w) (2+3^(k+1)*w)=2+3^(k+1)*w := by
  apply max_eq_right
  exact Nat.add_le_add (by decide)
    (Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<3) (by omega)))

private theorem bound (k : ℕ) {w : ℕ} (wp : 0<w) : 2+3^(k+1)*w≤(3^(k+1)+2)*w := by
  calc
    _ ≤ 2*w+3^(k+1)*w := Nat.add_le_add_right (Nat.le_mul_of_pos_right 2 wp) _
    _ = _ := by ring

private theorem affordable : A*196609*(3^4245+2) ≤ 2^30*5387*4^4244 := by decide +kernel
private theorem legacy : 2^4096*196609*(3^9887+2) ≤ 5387*4^9886 := by decide +kernel

private theorem deep_data (v : ℕ) (phase : terminal v%2^8488=1) :
    ∃ w, 0<w ∧ shortcutStep^[8521] (buyer v)=1+3^4244*w ∧
      shortcutStep^[8521] (9*buyer v-1)=2+3^4245*w ∧
      K*A*(196609*max (1+3^4244*w) (2+3^4245*w))≤old (buyer v) := by
  have power : (4:ℕ)^4244=2^8488 := by rw [show (4:ℕ)=2^2 by decide,←pow_mul]
  obtain ⟨w,wp,size,lo,hi⟩ := orbit_data (k:=4244) (by decide) v (power.symm ▸ phase)
  refine ⟨w,wp,lo,hi,?_⟩
  rw [maximum]
  have buyer_price : old (buyer v)=K*(2^30*buyer v) := by rw [buyer_chart,Ray40IntervalPrice.buyer_fee]
  calc
    _ ≤ K*A*(196609*((3^4245+2)*w)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (bound 4244 wp))
    _ = K*((A*196609*(3^4245+2))*w) := by ring
    _ ≤ K*((2^30*5387*4^4244)*w) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ affordable)
    _ = K*(2^30*(5387*4^4244*w)) := by ring
    _ ≤ K*(2^30*buyer v) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)
    _ = _ := buyer_price.symm

/-- At clock 8521 both positive endpoints are within the exact old-wallet interval. -/
theorem endpoints_inside (v : ℕ) (phase : terminal v%2^8488=1) :
    let limit := old (buyer v)/(K*A*196609)
    0<shortcutStep^[8521] (buyer v) ∧ shortcutStep^[8521] (buyer v)≤limit ∧
    0<shortcutStep^[8521] (9*buyer v-1) ∧ shortcutStep^[8521] (9*buyer v-1)≤limit := by
  obtain ⟨w,_,lo,hi,room⟩ := deep_data v phase
  have positive : 0<K*A*196609 := Nat.mul_pos coefficient_pos (by decide)
  have inside : max (1+3^4244*w) (2+3^4245*w) ≤ old (buyer v)/(K*A*196609) := by
    apply (Nat.le_div_iff_mul_le positive).mpr
    calc
      _ = K*A*(196609*max (1+3^4244*w) (2+3^4245*w)) := by ac_rfl
      _ ≤ _ := room
  rw [lo,hi]
  exact ⟨Nat.add_pos_left (by decide) _,(le_max_left _ _).trans inside,
    Nat.add_pos_left (by decide) _,(le_max_right _ _).trans inside⟩

theorem deep_fits (v : ℕ) (phase : terminal v%2^8488=1) : Fits (buyer v) := by
  obtain ⟨w,_,lo,hi,room⟩ := deep_data v phase
  exact ⟨1+3^4244*w,2+3^4245*w,Row314FundedBasin.of_meets ⟨8521,0,lo⟩,
    Row314FundedBasin.of_meets ⟨8521,0,hi⟩,Nat.add_pos_left (by decide) _,
    Nat.add_pos_left (by decide) _,room⟩

theorem deep_pay {P : ℕ → Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (v : ℕ) (phase : terminal v%2^8488=1) :
    Below rank P (value caller (1+8*v)) → Q P (value caller (1+8*v)) := by
  rw [←buyer_chart]
  exact pay inv (deep_fits v phase)
end CollatzConjecture.Ray40IntervalPayment

namespace CollatzConjecture.Ray40SourceAudit
open Row314Ray40Expanded (caller)
open ThreeHeightSixGateCertificates (value)
open Row314ResidualBuyerRank (Live)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option exponentiation.threshold 25000

theorem pay32_not_live (u : ℕ) : ¬Live (value caller (2842015265+2^32*u)) :=
  wall _ (fun _ inv below => Ray40AuditWholeTail.pay32 inv Extra u below)

theorem pay65_not_live (u : ℕ) : ¬Live (value caller (21867814926590260769+2^65*u)) :=
  wall _ (fun _ inv below => Ray40AuditWholeTail.pay65 inv Extra u below)

theorem paid61_not_live (u : ℕ) : ¬Live (value caller (2066241023243409176+2^61*u)) :=
  wall _ (fun _ inv below => Ray40AuditBeyond.paid inv Extra u below)

theorem valuation_not_live (t s v u : ℕ) (pos : 0<v)
    (address : 40125677255+31381059609*t=2^s*v)
    (digit : 9*3^s*v=2*(73+128*u)+1) : ¬Live (value caller t) :=
  wall t (fun _ inv => Ray40AuditEveryValuation.pay inv Extra t s v u pos address digit)

theorem interval_not_live (v : ℕ) (phase : Ray40IntervalGeometry.terminal v%2^8488=1) :
    ¬Live (Ray40IntervalGeometry.buyer v) := by
  have chart : Ray40IntervalGeometry.buyer v=value caller (1+8*v) := by
    rw [show caller = ⟨27023769890578,21134460321792⟩ from rfl]
    simp only [Ray40IntervalGeometry.buyer,value_def]
    ring
  rw [chart]
  exact head (1+8*v) (fun _ inv => Ray40IntervalPayment.deep_pay inv v phase)

#print axioms pay32_not_live
#print axioms pay65_not_live
#print axioms paid61_not_live
#print axioms valuation_not_live
#print axioms interval_not_live
end CollatzConjecture.Ray40SourceAudit
