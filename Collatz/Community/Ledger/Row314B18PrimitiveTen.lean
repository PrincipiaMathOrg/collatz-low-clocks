import Collatz.Community.Ledger.Row314NestedPhysicalSupport
import Collatz.Community.Ledger.Row314OwnOneTwinVariableClock
import Collatz.Community.Ledger.Row314BoardB18MarkedWitness
import Collatz.Community.Ledger.Row314B18Adjacent

/-! ChristianKudeba / Chat 4, n-8b85a347a5, using ryansandford's catalogue.
The last-target congruence proof follows the original B16 Shield argument.
The bound is for the same selected owner and the original crossed weight. -/
namespace CollatzConjecture.Row314B18PrimitiveTen
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314CarrySix (Book Edge)
open Row314ConditionalInterior (Registered Transition)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314FootInterior (Receipt)

private def donor : Form := ⟨42038874514,86973087744⟩

private def apart (f : Form) : Bool :=
  let d := Nat.gcd donor.slope f.slope
  decide (donor.constant % d ≠ f.constant % d)

private theorem miss {f : Form} (ok : apart f = true) (j t : ℕ) :
    value donor j ≠ value f t := by
  intro e
  have h := congrArg (fun n => n % Nat.gcd donor.slope f.slope) e
  change (donor.constant+donor.slope*j) % _ = (f.constant+f.slope*t) % _ at h
  have hl := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left donor.slope f.slope)
  have hr := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right donor.slope f.slope)
  exact (of_decide_eq_true ok) (by simpa [Nat.add_mod,Nat.mul_mod,hl,hr] using h)

private theorem direct {x} (path : Row314RepriceLower.DirectImages x) (j : ℕ) :
    value donor j ≠ x := by
  cases path with
    | ray0 t => exact miss (f:=⟨169400530,143327232⟩) (by decide +kernel) j t
    | ray1 t => exact miss (f:=⟨217176274,143327232⟩) (by decide +kernel) j t
    | ray2 t => exact miss (f:=⟨301156498,254803968⟩) (by decide +kernel) j t
    | ray3 t => exact miss (f:=⟨386091154,254803968⟩) (by decide +kernel) j t
    | ray4 t => exact miss (f:=⟨5086988434,4831838208⟩) (by decide +kernel) j t
    | ray5 t => exact miss (f:=⟨5144340754,2579890176⟩) (by decide +kernel) j t
    | ray6 t => exact miss (f:=⟨23149533394,11609505792⟩) (by decide +kernel) j t
    | ray7 t => exact miss (f:=⟨41154726034,20639121408⟩) (by decide +kernel) j t
    | ray8 t => exact miss (f:=⟨94931992018,77309411328⟩) (by decide +kernel) j t
    | ray9 t => exact miss (f:=⟨136744552594,77309411328⟩) (by decide +kernel) j t
    | ray10 t => exact miss (f:=⟨154156157074,77309411328⟩) (by decide +kernel) j t
    | ray11 t => exact miss (f:=⟨161728380370,154618822656⟩) (by decide +kernel) j t
    | ray12 t => exact miss (f:=⟨173067324562,97844723712⟩) (by decide +kernel) j t
    | ray13 t => exact miss (f:=⟨200822465746,173946175488⟩) (by decide +kernel) j t
    | ray14 t => exact miss (f:=⟨280554874066,173946175488⟩) (by decide +kernel) j t
    | ray15 t => exact miss (f:=⟨357017716882,309237645312⟩) (by decide +kernel) j t
    | ray16 t => exact miss (f:=⟨498764220562,309237645312⟩) (by decide +kernel) j t
    | ray17 t => exact miss (f:=⟨1112012375698,660451885056⟩) (by decide +kernel) j t
    | ray18 t => exact miss (f:=⟨1387729143442,1174136684544⟩) (by decide +kernel) j t
    | ray19 t => exact miss (f:=⟨1451960903314,1391569403904⟩) (by decide +kernel) j t
    | ray20 t => exact miss (f:=⟨1471344879250,1391569403904⟩) (by decide +kernel) j t
    | ray21 t => exact miss (f:=⟨1625963701906,1391569403904⟩) (by decide +kernel) j t
    | ray22 t => exact miss (f:=⟨1761198548626,1391569403904⟩) (by decide +kernel) j t
    | ray23 t => exact miss (f:=⟨1779108038290,1174136684544⟩) (by decide +kernel) j t
    | ray24 t => exact miss (f:=⟨1779342873490,1391569403904⟩) (by decide +kernel) j t
    | ray25 t => exact miss (f:=⟨2089820169874,1391569403904⟩) (by decide +kernel) j t
    | ray26 t => exact miss (f:=⟨2225055016594,1391569403904⟩) (by decide +kernel) j t
    | ray27 t => exact miss (f:=⟨2379673839250,1391569403904⟩) (by decide +kernel) j t
    | ray28 t => exact miss (f:=⟨2399057815186,1391569403904⟩) (by decide +kernel) j t
    | ray29 t => exact miss (f:=⟨5004055690642,2972033482752⟩) (by decide +kernel) j t
    | ray30 t => exact miss (f:=⟨6005282197906,4696546738176⟩) (by decide +kernel) j t
    | ray31 t => exact miss (f:=⟨6244781145490,5283615080448⟩) (by decide +kernel) j t
    | ray32 t => exact miss (f:=⟨6728384849554,4174708211712⟩) (by decide +kernel) j t
    | ray33 t => exact miss (f:=⟨7346860140178,4174708211712⟩) (by decide +kernel) j t
    | ray34 t => exact miss (f:=⟨7482094986898,4174708211712⟩) (by decide +kernel) j t
    | ray35 t => exact miss (f:=⟨8005986172306,5283615080448⟩) (by decide +kernel) j t
    | ray36 t => exact miss (f:=⟨8100570277522,4174708211712⟩) (by decide +kernel) j t
    | ray37 t => exact miss (f:=⟨8896099005586,5283615080448⟩) (by decide +kernel) j t
    | ray38 t => exact miss (f:=⟨11101833147538,9393093476352⟩) (by decide +kernel) j t
    | ray39 t => exact miss (f:=⟨14232864306322,9393093476352⟩) (by decide +kernel) j t
    | ray40 t => exact miss (f:=⟨27023769890578,21134460321792⟩) (by decide +kernel) j t
    | ray41 t => exact miss (f:=⟨189640977565330,95105071448064⟩) (by decide +kernel) j t
    | ray42 t => exact miss (f:=⟨853384399043986,427972821516288⟩) (by decide +kernel) j t
    | ray43 t => exact miss (f:=⟨1517127820522642,760840571584512⟩) (by decide +kernel) j t


set_option maxHeartbeats 50000000 in
private theorem inside {f : Form} {rs : List Receipt} (book : Registered f rs) :
    rs.all (fun r => apart r.gate.form) = true := by
  cases book <;> decide +kernel


set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem carry {f : Form} {gs : List Gate} (book : Book f gs) :
    gs.all (fun g => apart g.form) = true := by
  cases book <;> decide +kernel

/-- None of the 44 direct, 11,155 Carry, or 576 Interior last targets can contain this ray. -/
theorem outside (q : ℕ) : ¬Shield (Row314B18Adjacent.other q) := by
  change ¬Shield (value donor q)
  intro path
  generalize eq : value donor q = c at path
  cases path with
  | seed _ license =>
    rcases license with start | ⟨_,_,f,gs,book,g,mem,t,_,dest⟩
    · exact direct start q eq
    · exact miss (List.all_eq_true.mp (carry book) g mem) q t (eq.trans dest)
  | next _ step =>
    obtain ⟨_,f,rs,book,r,mem,t,_,dest⟩ := step
    exact miss (List.all_eq_true.mp (inside book) r mem) q t (eq.trans dest)

open Row314B18Adjacent (other buyer)
open Row314BatchSiblingCircuits (stock)
open Row314NestedSiblingRule (Base Mark)
open Row314CommonRank (Guard Below parent)
open Row314CompFiveLocate (pick)
open Row314TwoFamilyIndependentPointed (fee)
open Row314CrossedFloorBatchCriterion (weight)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Literal bare primitive 10 in the original node. -/
theorem used (q : ℕ) : Row314CompFiveGraph.Used 2143 q (other q) :=
  Row314RecursiveTerminalRays.used (f:=donor) (.leaf (by decide +kernel)) q

private theorem stock_at {b : ℕ} (one : b%576=82) : stock b=fee b*b := by
  have live : ThreeRow224Price.Live b := by
    obtain ⟨h,eq,ev⟩ : ∃ h, b=parent h ∧ h%2=0 :=
      ⟨b/288,by unfold parent; omega,by omega⟩
    rw [eq]
    exact Row314OwnOneTwinVariableClock.own1_live ev
  exact ThreeRow314Price.at_open314 live (by omega)

theorem grade_floor (q : ℕ) : 2^96*other q ≤ stock (other q) := by
  have one : other q%576=82 := by unfold other; omega
  rw [stock_at one]
  change 2^96 * other q ≤ Row314TwoFamilyPrice.price
    Row314TwoFamilyIndependentFootprints.CheapSix Shield Row314LocalizedFootprints.LowDonors
    Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade (other q) * other q
  rw [Row314TwoFamilyPrice.off_six _ (by omega),
    Row314FlexiblePrice.at_grade _ one (outside q)]
  apply Nat.mul_le_mul_right
  unfold Row314FootRank.factor
  apply Nat.pow_le_pow_right (by decide)
  omega

private theorem buyer_floor (q : ℕ) : buyer q ≤ weight (buyer q) := by
  classical
  by_cases m : Mark Extra (buyer q)
  · exact (Row314CostlyTerminalLift.at_discount (L:=ThreeRow224Closed.scale)
      (C:=Row314TariffBottom.ceiling Row314FootRank.high) (K:=Row314CostedPointed.K)
      (fee:=fee) m).ge
  have ret : weight (buyer q)=Row314CostedPointed.K*stock (buyer q) :=
    Row314CostlyTerminalLift.at_retained m
  have pos : 0<fee (buyer q) := Row314TwoFamilyPrice.positive _ _ _ _ _ _
  rw [ret]
  calc
    buyer q ≤ fee (buyer q)*buyer q := Nat.le_mul_of_pos_left _ pos
    _ = stock (buyer q) := (stock_at (by unfold buyer; omega)).symm
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

/-- The terminal witness itself supplies the cap; both primitives use its parameter. -/
theorem selected {h q : ℕ} {d : Row314EnvelopePaths.Claim}
    (guard : Guard h) (base : Base Extra h) (five : h%8=7)
    (selected : pick (h/8)=some ⟨2143,d,q⟩)
    (term : Row314CostedPointed.terminal h (buyer q)) :
    Mark Extra (other q) ∧ weight (other q)=other q ∧ weight (other q)<weight (buyer q) := by
  classical
  obtain ⟨contact,chosen,hdr,place,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [selected] at chosen
  cases Option.some.inj chosen
  change Row314CompFiveData.header 2143 = some d at hdr
  have source : (Row314CompFiveData.header 2143).map (fun c => c.form)
      = some (⟨541234,1119744⟩ : Form) := by decide +kernel
  rw [hdr] at source
  have form : d.form=⟨541234,1119744⟩ := Option.some.inj source
  change value d.form q=2098+2304*(h/8) at place
  rw [form] at place
  change 541234+1119744*q=2098+2304*(h/8) at place
  have earlier : parent h < other q := by unfold parent other; omega
  have less : other q < buyer q := by unfold other buyer; omega
  obtain ⟨z,sel,_,cap⟩ := term
  rw [selected] at sel
  cases Option.some.inj sel
  have terminal : Row314CostedPointed.terminal h (other q) :=
    ⟨⟨2143,d,q⟩,selected,used q,less.le.trans cap⟩
  have prior : Row314BatchPointed.Residual h :=
    ⟨base.1,base.2.1,base.2.2.1,base.2.2.2.1,fun p => base.2.2.2.2 (Or.inl p)⟩
  have stock_le : stock (parent h) ≤ stock (other q) := calc
    _ ≤ 2^65 * parent h := Row314BatchSiblingCircuits.fiveUpper guard prior five
    _ ≤ 2^96 * other q := Nat.mul_le_mul (by decide) earlier.le
    _ ≤ _ := grade_floor q
  have own : Row314OwnTwoLift.OwnOne (other q) := by
    constructor <;> unfold other <;> omega
  have mark : Mark Extra (other q) := ⟨own,h,guard,base,five,terminal,stock_le⟩
  have unit : weight (other q)=other q := Row314CostlyTerminalLift.at_discount mark
  exact ⟨mark,unit,unit.trans_lt (less.trans_le (buyer_floor q))⟩

/-- At the literal B18 mark interface, the original Below now pays primitive 10. -/
theorem original {P : ℕ → Prop} {h j q : ℕ} {z : Row314EnvelopeLocate.Contact}
    (guard : Guard h) (base : Base Extra h) (five : h%8=7)
    (sel : pick (h/8)=some z) (node : z.index=2143) (param : z.parameter=q)
    (term : Row314CostedPointed.terminal h (Row314BoardB18MarkedWitness.buyer j))
    (atBuyer : Row314BoardB18MarkedWitness.buyer j=buyer q)
    (below : Below weight P (Row314BoardB18MarkedWitness.buyer j)) :
    weight (other q)<weight (Row314BoardB18MarkedWitness.buyer j) ∧ Q P (other q) := by
  rcases z with ⟨i,d,u⟩
  change i=2143 at node
  change u=q at param
  subst i
  subst u
  rw [atBuyer] at term below ⊢
  have low := (selected guard base five sel term).2.2
  exact ⟨low,below _ (by unfold other; omega) (by unfold other; omega) low⟩

#print axioms outside
#print axioms used
#print axioms grade_floor
#print axioms selected
#print axioms original
end CollatzConjecture.Row314B18PrimitiveTen
