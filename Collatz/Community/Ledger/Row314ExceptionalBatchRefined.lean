import Collatz.Community.Ledger.Row314ExceptionalBatchFloor
import Collatz.Community.Ledger.Row314Floor127PromotionAudit

namespace CollatzConjecture.Row314ExceptionalBatchRefined
open Function
open Row314CommonRank (parent Below Guard Paid)
open Row314BatchPointed (Callback Discounted weight)
open Row314BatchCrossedShield (buyer)
open Row314CrossedFamilyPurchases (index)
open Row314ExceptionalBatchFloor (u caller_shield)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open ThreeLowPairRank (Q)
open ThreeRow224Closed (scale)
open private upper_value mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private affine_contact selectedBook selected_book selected_gate
  from Collatz.Community.Ledger.Row314ExceptionalBatchFloor
open private ordinary_price marked_price shield_stock stock
  from Collatz.Community.Ledger.Row314BatchCrossedShield
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

structure Receipt where
  seed : ℕ
  period : ℕ
  time : ℕ
  timeStride : ℕ
  donor : Form
  high : ℕ
  lowMate : ℕ
  low : ℕ
  highMate : ℕ

def book : Fin 3 → Fin 5 → Receipt := ![
  ![
    ⟨82401876194,83682825624,1172875247964927043002770777,1191107768249067755173576704,⟨97282964567202908654821819364146,98795242729650675885117146136576⟩,11,43,41,73⟩,
    ⟨4366935626,9298091736,62157209797464796360418649,132345307583229750574841856,⟨5155567609440920069318564459314,10977249192183408431679682904064⟩,11,43,41,73⟩,
    ⟨3282028754,9298091736,46715080621853093366408537,132345307583229750574841856,⟨3874735647098982976183389729586,10977249192183408431679682904064⟩,11,43,41,73⟩,
    ⟨2834857562,3099363912,40350225270032386531599705,44115102527743250191613952,⟨3346809084797566268477005968178,3659083064061136143893227634688⟩,11,43,41,73⟩,
    ⟨98077514,114791256,1395996001906968159921497,1633892686212712970059776,⟨115789492382171567056528683826,135521594965227264588638060544⟩,11,43,41,73⟩],
  ![
    ⟨30100110179,83682825624,428432892809259696019285337,1191107768249067755173576704,⟨35535937861171236226623603028786,98795242729650675885117146136576⟩,11,43,40,72⟩,
    ⟨7853720027,9298091736,111786700141175952825984345,132345307583229750574841856,⟨9272036056509698231198445548338,10977249192183408431679682904064⟩,11,43,40,72⟩,
    ⟨6768813155,9298091736,96344570965564249831974233,132345307583229750574841856,⟨7991204094167761138063270818610,10977249192183408431679682904064⟩,11,43,40,72⟩,
    ⟨122914139,3099363912,1749510558257042613937497,44115102527743250191613952,⟨145111403744072142570431787826,3659083064061136143893227634688⟩,11,43,40,72⟩,
    ⟨26332979,114791256,374813073024022553634137,1633892686212712970059776,⟨31088495528904526688629895986,135521594965227264588638060544⟩,11,43,40,72⟩],
  ![
    ⟨71941522991,83682825624,1023986776933793573606073689,1191107768249067755173576704,⟨84933559225996574169182176097074,98795242729650675885117146136576⟩,11,43,40,72⟩,
    ⟨3204674159,9298091736,45614046349561077538563417,132345307583229750574841856,⟨3783411460417994015358604096306,10977249192183408431679682904064⟩,11,43,40,72⟩,
    ⟨2119767287,9298091736,30171917173949374544553305,132345307583229750574841856,⟨2502579498076056922223429366578,10977249192183408431679682904064⟩,11,43,40,72⟩,
    ⟨1672596095,3099363912,23807061822128667709744473,44115102527743250191613952,⟨1974652935774640214517045605170,3659083064061136143893227634688⟩,11,43,40,72⟩,
    ⟨83728607,114791256,1191759416130379038664025,1633892686212712970059776,⟨98849293011518158982948926258,135521594965227264588638060544⟩,11,43,40,72⟩]]

abbrev rim (r : Receipt) (v : ℕ) := r.seed+r.period*v

def Receipt.source (r : Receipt) : Form :=
  ⟨16126576134864274+16231265527136256*r.seed,16231265527136256*r.period⟩

private def gate (i : Fin 5) := (Row314ExceptionalBatchFloor.cells 0 i).gate

private def Valid (r : Receipt) (i : Fin 5) : Prop :=
  let g := (gate i).form
  2^r.high ∣ (upper r.source).slope ∧ 2^r.lowMate ∣ r.donor.slope ∧
    2^r.low ∣ r.source.slope ∧ 2^r.highMate ∣ (upper r.donor).slope ∧
    endpoint (upper r.source) r.high = endpoint r.donor r.lowMate ∧
    endpoint r.source r.low = endpoint (upper r.donor) r.highMate ∧
    0 < r.donor.constant ∧ r.donor.constant < 2^30*r.source.constant ∧
    r.donor.slope ≤ 2^30*r.source.slope ∧
    r.donor.constant=36658+82944*r.time ∧ r.donor.slope=82944*r.timeStride ∧
    (65170+147456*r.time)%g.slope=g.constant%g.slope ∧
    (147456*r.timeStride)%g.slope=0

private instance (r : Receipt) (i : Fin 5) : Decidable (Valid r i) := by
  unfold Valid
  infer_instance

private theorem checked : ∀ j : Fin 3, ∀ i : Fin 5, Valid (book j i) i := by decide +kernel

private theorem source_eq (r : Receipt) (v : ℕ) : value r.source v = buyer (u (rim r v)) := by
  change 16126576134864274+16231265527136256*r.seed+(16231265527136256*r.period)*v =
    1069882424722+5566277615616*(2897+2916*(r.seed+r.period*v))
  ring

private theorem physical_stock {t : ℕ}
    (foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer t)) :
    stock (Row314Floor127PromotionAudit.caller t) = Row314Floor127PromotionAudit.caller t := by
  have old := Row314Floor127PromotionAudit.old_weight foot scale
  have off : ¬Row314MiddleFootprints.Promoted (Row314Floor127PromotionAudit.caller t) :=
    fun hit => hit.2.2.2.1 (Row314Floor127PromotionAudit.previous_floor foot)
  change Row314MiddleRaise.weight Row314MiddleFootprints.Allowed scale
    (Row314Floor127PromotionAudit.caller t) = _ at old
  rw [Row314MiddleRaise.weight_eq off] at old
  exact old

theorem purchase (j : Fin 3) (i : Fin 5) (v : ℕ) :
    Original54CrossedRank.Swapped weight (buyer (u (rim (book j i) v))) := by
  let r := book j i
  let t := r.time+r.timeStride*v
  let w := rim r v
  obtain ⟨a,b,c,d,hi,lo,pos,small,rate,dc,ds,footA,footM⟩ := checked j i
  have physical : value r.donor v = Row314Floor127PromotionAudit.caller t := by
    rw [Row314Floor127PromotionAudit.caller_chart]
    change r.donor.constant+r.donor.slope*v = _
    rw [dc,ds]
    unfold t
    ring
  have foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer t) := by
    refine ⟨selectedBook i,selected_book i,gate i,selected_gate 0 i,?_⟩
    rw [Row314Floor127PromotionAudit.buyer_chart]
    let form : Form := ⟨65170+147456*r.time,147456*r.timeStride⟩
    have eq : 65170+147456*t = value form v := by unfold t form; change _ = 65170+147456*r.time+147456*r.timeStride*v; ring
    rw [eq]
    exact mod_val form v _ _ footA footM
  have dcost : weight (value r.donor v) ≤ Row314CostedPointed.K*value r.donor v := by
    by_cases mark : Discounted (value r.donor v)
    · rw [marked_price mark]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · rw [ordinary_price mark,physical,physical_stock foot]
  have bphase : buyer (u w)%576=82 := by
    change (1069882424722+5566277615616*(2897+2916*w))%576=82
    omega
  have costB : weight (buyer (u w)) = Row314CostedPointed.K*(2^30*buyer (u w)) := by
    rw [ordinary_price (Row314WideBatchFrontier.unmarked _),shield_stock bphase (caller_shield w)]
  have room : value r.donor v < 2^30*buyer (u w) := by
    rw [←source_eq r v]
    change r.donor.constant+r.donor.slope*v < 2^30*(r.source.constant+r.source.slope*v)
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right v rate)
  have strict : weight (value r.donor v) < weight (buyer (u w)) := by
    rw [costB]
    exact dcost.trans_lt (Nat.mul_lt_mul_of_pos_left room (Nat.succ_pos _))
  have sb : 0 < r.source.constant := by change 0 < 16126576134864274+16231265527136256*r.seed; omega
  have low := affine_contact c d lo v
  have high := affine_contact a b hi v
  rw [source_eq] at low
  rw [upper_value _ _ sb,source_eq] at high
  rw [upper_value _ _ pos] at low
  refine ⟨value r.donor v,r.high,r.lowMate,r.low,r.highMate,?_,?_,strict,high,low⟩
  · change 0 < r.donor.constant+r.donor.slope*v
    exact Nat.add_pos_left pos _
  · rw [physical,Row314Floor127PromotionAudit.caller_chart]
    omega

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : Fin 3) (i : Fin 5) (v : ℕ)
    (below : Below weight P (parent (index (u (rim (book j i) v))))) :
    Q P (parent (index (u (rim (book j i) v)))) := by
  rw [Row314CrossedFamilyPurchases.physical] at below ⊢
  exact Original54CrossedRank.buy inv (purchase j i v) below

def Covered (h : ℕ) : Prop := ∃ j : Fin 3, ∃ i : Fin 5, ∃ v : ℕ, h=index (u (rim (book j i) v))

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Paid weight h → ¬Row314BatchSeedCriterion.Covered h →
    ¬Row314WideBatchFrontier.Covered h → ¬Row314ExceptionalBatchFloor.Covered h →
    ¬Covered h → Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314ExceptionalBatchFloor.Remaining P ↔ Remaining P := by
  constructor
  · intro prev h guard cb unpaid seed wide first _ below
    exact prev h guard cb unpaid seed wide first below
  · intro rest h guard cb unpaid seed wide first below
    by_cases hit : Covered h
    · obtain ⟨j,i,v,rfl⟩ := hit
      exact paid inv j i v below
    · exact rest h guard cb unpaid seed wide first hit below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314ExceptionalBatchFloor.open_steps_iff.trans (remaining_iff invariant)

#print axioms purchase
#print axioms open_steps_iff
end CollatzConjecture.Row314ExceptionalBatchRefined
