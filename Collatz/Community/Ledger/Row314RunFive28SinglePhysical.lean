import Collatz.Community.Ledger.Row314RunFiveNoTerminal
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFive28SinglePhysical

open ThreeHeightSixGateCertificates (Form value upper)
open Row314CriticalOriginal (old L)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (Ticket cheap)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeLowPairRank (Q)
open private Extra Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private unmarked_unshielded from Collatz.Community.Ledger.Row314CrossBranch3247Payment
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 90000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 8192

private theorem transfer {b : ℕ} {P : ℕ → Prop} (inv : Inv P) (low : Below old P b)
    (own : Row314OwnTwoLift.OwnOne b) (phase : b%95551488=69597586)
    (fund : L*b ≤ old b → Q P b) : Q P b := by
  have nd : ¬Discounted b := by
    rintro ⟨_,h,_,_,_,terminal,_⟩
    exact Row314RunFiveNoTerminal.no_terminal phase h terminal
  by_cases held : Shield b
  · exact fund (Row314CriticalOriginal.at_shield own.1 held nd).ge
  · exact unmarked_unshielded (extra:=Extra) inv own held nd low


abbrev buyer28 (n : ℕ) : ℕ := 200344429907802514+292162779488452608*n
private def b28 : Form := ⟨200344429907802514,292162779488452608⟩
private def g28_0 : Form := ⟨196724456879235527381554,286883763834330946732032⟩
private theorem g28_0_ticket (n : ℕ) : Ticket (value g28_0 n) := by
  let r := Row314JointInterior.b41472_2404[0]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_0) (r:=r) .b41472_2404Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_1 : Form := ⟨7460957179419895559305522,10880332376531662572355584⟩
private theorem g28_1_ticket (n : ℕ) : Ticket (value g28_1 n) := by
  let donor := Row314JointCheap.book729_90[0]'(by decide +kernel)
  let origin := Row314FootRank.b6561_5850[15]'(by decide +kernel)
  exact Row314FloorTable.paired (x:=g28_1) (g:=donor) (e:=origin)
    .of729_90 (List.getElem_mem (by decide +kernel))
    .of6561_5850 (List.getElem_mem (by decide +kernel))
    ⟨197647867717210333,288230376151711744⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) n

private def g28_2 : Form := ⟨11191435769129843339716402,16320498564797493858533376⟩
private theorem g28_2_ticket (n : ℕ) : Ticket (value g28_2 n) := by
  let r := Row314JointInterior.b13824_10930[1]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_2) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_3 : Form := ⟨28328321790609915953656882,41311261992143656329412608⟩
private theorem g28_3_ticket (n : ℕ) : Ticket (value g28_3 n) := by
  let r := Row314JointInterior.b13824_10930[2]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_3) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

private def g28_4 : Form := ⟨5595717884564921669858098,8160249282398746929266688⟩
private theorem g28_4_ticket (n : ℕ) : Ticket (value g28_4 n) := by
  let r := Row314JointInterior.b13824_10930[5]'(by decide +kernel)
  exact Row314FloorTable.interior (x:=g28_4) (r:=r) .b13824_10930Path
    (List.getElem_mem (by decide +kernel)) (by decide +kernel) (by decide +kernel) n

/-- A possibly different original-price pool suffices if its reserve is at least one seventh
of the focal Shield chart's tariff. The same pool pays all five physical comparisons. -/
theorem pay_at {P : ℕ → Prop} {M : ℕ} (inv : Inv P) (n : ℕ)
    (pool : Row314PositiveFloor.Pool P M) (funds : L*buyer28 n ≤ 7*M) : Q P (buyer28 n) := by
  have scaled : 7*(L*(buyer28 n/7)) ≤ 7*M := calc
    7*(L*(buyer28 n/7)) = L*((buyer28 n/7)*7) := by ring
    _ ≤ L*buyer28 n := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ ≤ 7*M := funds
  have budget : L*(buyer28 n/7) ≤ M := by omega
  have paid0 : Q P (value g28_0 n) :=
    cheap (x:=buyer28 n/7) pool (g28_0_ticket n)
      (by unfold buyer28 g28_0 value; norm_num <;> omega) budget
  have edge0 := Row314DyadicAnchor.align inv g28_0 ⟨308772638938958323,450283905890997363⟩ ⟨25010583754055624567,36472996377170786403⟩
    70 70 0 0 n (by decide +kernel) paid0
  have paid1 : Q P (value g28_1 n) :=
    cheap (x:=buyer28 n/7) pool (g28_1_ticket n)
      (by unfold buyer28 g28_1 value; norm_num <;> omega) budget
  have edge1 := Row314DyadicAnchor.align inv g28_1 ⟨308772638938958323,450283905890997363⟩ ⟨2778953750450624903,4052555153018976267⟩
    80 80 0 0 n (by decide +kernel) paid1
  have paid2 : Q P (value g28_2 n) :=
    cheap (x:=buyer28 n/7) pool (g28_2_ticket n)
      (by unfold buyer28 g28_2 value; norm_num <;> omega) budget
  have edge2 := Row314DyadicAnchor.align inv g28_2 ⟨2778953750450624903,4052555153018976267⟩ ⟨6077571852235516662095,8862938119652501095929⟩
    79 79 0 0 n (by decide +kernel) paid2
  have paid3 : Q P (value g28_3 n) :=
    cheap (x:=buyer28 n/7) pool (g28_3_ticket n)
      (by unfold buyer28 g28_3 value; norm_num <;> omega) budget
  have edge3 := Row314DyadicAnchor.align inv g28_3 ⟨6077571852235516662095,8862938119652501095929⟩ ⟨18232715556706549986281,26588814358957503287787⟩
    74 74 0 0 n (by decide +kernel) paid3
  have paid4 : Q P (value g28_4 n) :=
    cheap (x:=buyer28 n/7) pool (g28_4_ticket n)
      (by unfold buyer28 g28_4 value; norm_num <;> omega) budget
  have edge4 := Row314DyadicAnchor.align inv g28_4 ⟨675285761359501863335,984770902183611232881⟩ ⟨18232715556706549986281,26588814358957503287787⟩
    78 78 0 0 n (by decide +kernel) paid4
  have lo := Row314DyadicAnchor.contact inv b28 ⟨675285761359501863335,984770902183611232881⟩
    39 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv (upper b28) ⟨25010583754055624567,36472996377170786403⟩
    39 0 n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_value b28 n (by decide +kernel)] at hi
  exact lo.trans ((edge0.symm.trans (edge1.trans (edge2.trans (edge3.trans (edge4.symm))))).symm.trans hi.symm)

/-- Original-wallet payments for every natural parameter on the complete residual Shield chart of 28-divisible:0:0. -/
theorem pay28 {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer28 n)) : Q P (buyer28 n) := by
  apply transfer inv low (by constructor <;> unfold buyer28 <;> omega) (by unfold buyer28; omega)
  intro budget
  exact pay_at inv n low (by omega)

#print axioms pay_at
#print axioms pay28
end CollatzConjecture.Row314RunFive28SinglePhysical
