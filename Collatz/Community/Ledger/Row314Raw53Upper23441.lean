import Collatz.Community.Ledger.Row314Raw53Original6696
import Collatz.Community.Ledger.Row314Raw53OrdinaryBuyerCharts

namespace CollatzConjecture.Row314Raw53Upper23441
open Function
open Row314Raw53NativePhases (Row rows raw)
open Row314DirectAffineCoupons (Form val cut valid val_cut)
open Row314RegisteredCarryCharts (Chart FootEntry UsedEntry buyer source donor)
open Row314SignedCarryBuyer (Crest)
open Row314RegisteredCarryWallet (registrationFits original_price)
open Row314RunOneSourceOriginalClient (Witness)
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 50000

/-- The two last numbers are the least mixed native lift in i=23441+65536k
and the original Carry donor's native index at that first lift. -/
structure Slice where
  row : Row
  first : ℕ
  donorFirst : ℕ
  deriving DecidableEq
def slices : List Slice := [
  ⟨(13,1,2),51706,114773⟩,
  ⟨(14,2,4),17256,76608⟩,
  ⟨(15,4,8),31,278⟩,
  ⟨(16,0,16),47054,835578⟩,
  ⟨(17,24,32),47868,1700066⟩,
  ⟨(18,8,64),41448,2944114⟩,
  ⟨(19,40,128),12127,1722834⟩,
  ⟨(20,232,256),880,250130⟩,
  ⟨(21,104,512),17954,10202514⟩,
  ⟨(22,872,1024),33318,37866130⟩,
  ⟨(23,360,2048),34173,77675666⟩,
  ⟨(24,1384,4096),38014,172812434⟩,
  ⟨(25,3432,8192),10410,94650514⟩,
  ⟨(26,15720,16384),29546,537268370⟩,
  ⟨(27,23912,32768),6176,224620690⟩,
  ⟨(28,7528,65536),20602,1498525842⟩,
  ⟨(29,40296,131072),1704,247935122⟩,
  ⟨(30,236904,262144),25193,7329820818⟩,
  ⟨(31,367976,524288),33524,19507327122⟩,
  ⟨(32,105832,1048576),34276,39889809554⟩,
  ⟨(33,1678696,2097152),41479,96544895122⟩,
  ⟨(34,630120,4194304),8729,40635871378⟩,
  ⟨(35,2727272,8388608),25292,235475972242⟩,
  ⟨(36,6921576,16777216),4049,75400360082⟩,
  ⟨(37,32087400,33554432),55890,2081393356946⟩,
  ⟨(38,48864616,67108864),19348,1441090908306⟩,
  ⟨(39,15310184,134217728),27188,4050048659602⟩,
  ⟨(40,82419048,268435456),4997,1488838865042⟩,
  ⟨(41,485072232,536870912),56364,33584726814866⟩,
  ⟨(42,216636776,1073741824),45696,54456388825234⟩,
  ⟨(43,753507688,2147483648),14251,33966710468754⟩,
  ⟨(44,1827249512,4294967296),28053,133724842111122⟩,
  ⟨(45,3974733160,8589934592),34954,333241105395858⟩,
  ⟨(46,16859635048,17179869184),41818,797359566368914⟩,
  ⟨(47,8269700456,34359738368),38423,1465252750700690⟩,
  ⟨(48,25449569640,68719476736),40139,3061382856978578⟩,
  ⟨(49,128528784744,137438953472),14886,2270730917392530⟩,
  ⟨(50,197248261480,274877906944),57895,17662450597245074⟩,
  ⟨(51,334687214952,549755813888),49875,30431491447468178⟩,
  ⟨(52,59809308008,1099511627776),12927,15775276327121042⟩,
  ⟨(53,1709076749672,2199023255552),1280,3124845293744274⟩,
  ⟨(54,2808588377448,4398046511104),51092,249392360171384978⟩,
  ⟨(55,609565121896,8796093022208),43060,420373015360319634⟩,
  ⟨(56,5007611633000,17592186044416),12933,252521570264035474⟩,
  ⟨(57,31395890699624,35184372088832),1283,50114673730007186⟩,
  ⟨(58,13803704655208,70368744177664),47680,3723802924455178386⟩,
  ⟨(59,48988076744040,140737488355328),15243,2380991363684905106⟩,
  ⟨(60,260094309277032,281474976710656),2438,761736191412678802⟩,
  ⟨(61,400831797632360,562949953421312),51671,32283978095750688914⟩,
  ⟨(62,682306774343016,1125899906842624),46763,58434973757007605906⟩,
  ⟨(63,1245256727764328,2251799813685248),44309,110736965079521439890⟩,
  ⟨(64,2371156634606952,4503599627370496),43082,215340947724549107858⟩,
  ⟨(65,119356820921704,9007199254740992),39055,390425138638018195602⟩]

abbrev native (p : Slice) (j : ℕ) := 23441+65536*(p.first+59049*j)
def firstRaw (p : Slice) := raw p.row (native p 0)
def plusPhase (s : ℕ) : Prop := s%4=3 ∨ s%16=6 ∨ s%8=0
private def authentic (p : Slice) : Bool :=
  decide (p.first<59049 ∧ firstRaw p = 24838+59049*p.donorFirst ∧
    (p.row.1≠15 ∨ p=⟨(15,4,8),31,278⟩)) &&
    (decide (p.row.1=15) || decide (firstRaw p%4=3 ∨ firstRaw p%16=6 ∨ firstRaw p%8=0))
theorem roster : slices.map Slice.row = rows := by rfl
theorem checked_roster : slices.all authentic = true := by decide +kernel

private def foot_b2187_2109_0 : FootEntry :=
  ⟨⟨19796914,10077696⟩, Row314FootRank.b2187_2109[0]'(by decide +kernel),
    ⟨Row314FootRank.b2187_2109, .b2187_2109, .of2187_2109, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_507_18 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_507[18]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_507, .breplace729_507, List.getElem_mem (by decide +kernel)⟩⟩

private def baseChart : Chart := ⟨foot_b2187_2109_0,unit_replace729_507_18,(7577547592760234,18014398509481984),(2081235605919,4947802324992),24838,59049,78,false⟩
private def extended : Chart := ⟨foot_b2187_2109_0,unit_replace729_507_18,(5015580333228751786,18889465931478580854784),(1377570281953695,5188146770730811392),16440460,61917364224,98,false⟩

theorem original_chart : Row314SignedCarryBuyer.check baseChart .zero .plus = true := by decide +kernel
theorem late_wallet : registrationFits extended.foot extended.used extended.index extended.unitIndex = true := by decide +kernel
theorem late_meeting : valid (cut source 16440460 61917364224) (donor extended) 44 98 (2^30) false = true := by decide +kernel
private theorem late (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (16440460+61917364224*k))) :
    ThreeLowPairRank.Q P (buyer (16440460+61917364224*k)) := by
  have w : Witness (val source (16440460+61917364224*k)) := by
    rw [← val_cut]
    apply Row314DirectAffineCoupons.grant _ late_meeting
    intro v
    exact le_of_eq (original_price extended.foot extended.used extended.index extended.unitIndex late_wallet v)
  apply Row314RunOneSourceOriginalClient.consume (321148848+1162261467*(16440460+61917364224*k)) _ inv prior
  intro h t ha hp
  have same : t=16440460+61917364224*k := by omega
  subst t
  exact Row314RunOneSourceOriginalClient.funded_of_witness ha (Row314RunOneSourceOriginalClient.selected_stock _) w


private theorem upper_crest (s : ℕ) (p : plusPhase s) :
    Crest (shortcutStep^[24] (9*val source s-1)) 3 := by
  have w : 9*val source s-1=2463641338049+8916100448256*s := by unfold val source; omega
  rw [w,Row314AffineWordReplay.sound 24 2463641338049 8916100448256 234117510857 847288609443 (by decide +kernel)]
  rcases p with h|h|h
  · refine ⟨0,234117510857+847288609443*s+1,by simp,by omega,?_⟩; simp only [pow_zero,one_mul]; omega
  · refine ⟨2,(234117510857+847288609443*s+1)/4,?_,by omega,?_⟩ <;> norm_num <;> omega
  · refine ⟨1,(234117510857+847288609443*s+1)/2,?_,by omega,?_⟩ <;> norm_num <;> omega

/-- The literal raw buyer of every lift of the mixed class on each signed row,
using one actual registered Carry chart and the true original Below price. -/
theorem original (p : Slice) (hp : p ∈ slices) (j : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (raw p.row (native p j)))) :
    ThreeLowPairRank.Q P (buyer (raw p.row (native p j))) := by
  have acc := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked_roster p hp)
  have base := of_decide_eq_true acc.1
  by_cases h : p.row.1=15
  · have ap : p=⟨(15,4,8),31,278⟩ := base.2.2.resolve_left (fun hn => hn h)
    subst p
    by_cases even : j%2=0
    · have addr : raw (15,4,8) (native ⟨(15,4,8),31,278⟩ j) = 16440460+61917364224*(j/2) := by
        change 4+8*(23441+65536*(31+59049*j)) = _
        omega
      rw [addr] at prior ⊢
      exact late _ inv prior
    · have addr : raw (15,4,8) (native ⟨(15,4,8),31,278⟩ j) = 187532+1048576*(29540+59049*(j/2)) := by
        change 4+8*(23441+65536*(31+59049*j)) = _
        omega
      rw [addr]
      exact Row314Raw53OrdinaryBuyerCharts.original (r:=187532) (m:=1048576) (h:=40) (by decide +kernel) _ inv
  have phase : plusPhase (firstRaw p) := by
    have b := acc.2
    simpa [h,plusPhase] using b
  have translate : raw p.row (native p j) = firstRaw p + 65536*(59049*(p.row.2.2*j)) := by
    unfold firstRaw raw native val; ring
  have use : plusPhase (raw p.row (native p j)) := by rw [translate]; unfold plusPhase at phase ⊢; omega
  have addr : raw p.row (native p j)=24838+59049*(p.donorFirst+65536*(p.row.2.2*j)) := by
    rw [translate,base.2.1]; ring
  have upper := upper_crest _ use
  rw [addr] at prior upper ⊢
  exact Row314SignedCarryBuyer.original baseChart .zero .plus original_chart _ trivial upper inv prior

/-- Every signed row is represented, with its least cofactor among this raw trit
and binary class. Any subsequent mixed lift adds 65536*59049 to native i. -/
theorem all53 (q : Row) (hq : q ∈ rows) : ∃ d : ℕ, d<59049 ∧
    (raw q (23441+65536*d))%59049=24838 ∧
    ∀ j : ℕ, ∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
    Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (raw q (23441+65536*(d+59049*j)))) →
    ThreeLowPairRank.Q P (buyer (raw q (23441+65536*(d+59049*j)))) := by
  rw [← roster] at hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  have b := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked_roster p hp)).1
  refine ⟨p.first,b.1,?_,fun j {_} inv prior => original p hp j inv prior⟩
  have addr := b.2.1
  simp [firstRaw,native] at addr
  omega

private theorem units : slices.all (fun p => decide (Nat.Coprime 59049 (p.row.2.2*65536))) = true := by decide +kernel

/-- A reader may give the original native cofactor itself, including its first
natural lift. Only its two stated congruences are required. -/
theorem original_at (q : Row) (hq : q ∈ rows) (i : ℕ)
    (binary : i%65536=23441) (trit : raw q i%59049=24838)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (raw q i))) :
    ThreeLowPairRank.Q P (buyer (raw q i)) := by
  rw [← roster] at hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  have b := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked_roster p hp)).1
  have cop := of_decide_eq_true (List.all_eq_true.mp units p hp)
  have first : raw p.row (23441+65536*p.first)=24838+59049*p.donorFirst := by simpa [firstRaw,native] using b.2.1
  have spread (t : ℕ) : raw p.row (23441+65536*t) =
      (p.row.2.1+p.row.2.2*23441)+(p.row.2.2*65536)*t := by unfold raw val; ring
  have iEq : i=23441+65536*(i/65536) := by omega
  have congr : Nat.ModEq 59049 (raw p.row i) (raw p.row (23441+65536*p.first)) := by
    change raw p.row i % 59049 = raw p.row (23441+65536*p.first) % 59049
    rw [first]; omega
  rw [iEq,spread,spread] at congr
  have matching := (Nat.ModEq.add_left_cancel' _ congr).cancel_left_of_coprime cop
  change (i/65536)%59049=p.first%59049 at matching
  rw [Nat.mod_eq_of_lt b.1] at matching
  have address : i=native p ((i/65536)/59049) := by unfold native; omega
  rw [address] at prior ⊢
  exact original p hp _ inv prior

open Row314Raw53Original6696 (Guard guards signedBuyer same_buyer)

/-- The buyer in the original signed-row parameter, for all its actual native lifts. -/
theorem signed_original (g : Guard) (hg : g ∈ guards) (i : ℕ)
    (binary : i%65536=23441) (trit : raw g.nativeRow i%59049=24838)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer g i)) :
    ThreeLowPairRank.Q P (signedBuyer g i) := by
  have row : g.nativeRow ∈ rows := by
    have names : guards.map Guard.nativeRow = rows := rfl
    rw [← names]
    exact List.mem_map_of_mem hg
  rw [same_buyer g hg i] at prior ⊢
  exact original_at _ row i binary trit inv prior

#print axioms signed_original
#print axioms original_at
#print axioms original_chart
#print axioms late_meeting
#print axioms original
#print axioms all53
end CollatzConjecture.Row314Raw53Upper23441
