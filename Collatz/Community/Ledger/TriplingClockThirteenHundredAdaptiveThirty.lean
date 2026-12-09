import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingEarlySignedCutoff
import Collatz.Ledger.GapTwoDyadicAdaptive

/-! Three fixed affine heads on the depth-thirty charge have the form
A−1, 3A−1 and 9A−1. The middle one meets a neighbor at every point. -/
namespace CollatzConjecture.TriplingClockThirteenHundredAdaptiveThirty
open Function TriplingAffineRoute

private theorem label {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {k a b : ℕ} (h : shortcutStep^[k] a=b) : P a ↔ P b := by
  subst b
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply'];exact ih.trans (hp _)

/-- The odd part determines which of two neighbors the middle label meets. -/
theorem signedThreeChoice {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {A k w : ℕ} (shape : A=2^k*w) (odd : Odd w) :
    let y := 3^k*w
    (y%4=3 → (P (3*A-1) ↔ P (A-1))) ∧
      (y%4≠3 → (P (3*A-1) ↔ P (9*A-1))) := by
  let y := 3^k*w
  have run (c : ℕ) (cp : 0<c) : P (c*A-1) ↔ P (c*y-1) := by
    rw [shape,show c*(2^k*w)=2^k*(c*w) by ring,show c*y=3^k*(c*w) by dsimp [y];ring]
    exact label hp (adaptive_odd_shift k (c*w) (Nat.mul_pos cp odd.pos))
  have yodd := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow).mul odd : Odd y)
  change (y%4=3 → _) ∧ (y%4≠3 → _)
  constructor
  · intro hy
    have aa : P (A-1) ↔ P (y-1) := by simpa using run 1 (by decide)
    exact (run 3 (by decide)).trans ((adaptive_free_phase hp hy).symm.trans aa.symm)
  · intro hy
    have eq := adaptive_free_phase hp (by omega : (3*y)%4=3)
    rw [show 3*(3*y)=9*y by ring] at eq
    exact (run 3 (by decide)).trans (eq.trans (run 9 (by decide)).symm)
private def par : EarlySignedAffine := ⟨1208721165976009179136,2271857773302207479808⟩
private def upperParent : EarlySignedAffine := ⟨10878490493784082612223,20446719959719867318272⟩
private def site : EarlySignedAffine := ⟨151090145747001147391,283982221662775934976⟩
private def low : EarlySignedAffine := ⟨1125709308289,2115832430592⟩
private def firstHead : EarlySignedAffine := ⟨523938358771670766122,984770902183611232881⟩
private def middleHead : EarlySignedAffine := ⟨1571815076315012298368,2954312706550833698643⟩
private def lastHead : EarlySignedAffine := ⟨4715445228945036895106,8862938119652501095929⟩
private def other : EarlySignedAffine := ⟨523938358771670766125,984770902183611232881⟩
private def otherEight : EarlySignedAffine := ⟨523938358771670766131,984770902183611232881⟩
private def otherForty : EarlySignedAffine := ⟨4715445228945036895147,8862938119652501095929⟩
private def smallFirst : EarlySignedAffine := ⟨50088017929,94143178827⟩
private def smallForty : EarlySignedAffine := ⟨6468374799650256376,12157665459056928801⟩

private def up (c : EarlySignedAffine) : EarlySignedAffine := ⟨9*c.seed-1,9*c.stride⟩
private structure Fork where
  gate : EarlySignedAffine
  lower : EarlySignedAffine
  upper : EarlySignedAffine
  leftClock : ℕ×ℕ
  rightClock : ℕ×ℕ

private def Fork.Valid (q : Fork) : Prop :=
  0<q.gate.seed ∧ q.gate.seed%9=1 ∧ q.gate.stride%9=0 ∧ q.gate.seed<par.seed ∧
  q.gate.stride≤par.stride ∧ light (q.gate.seed,q.gate.stride)=true ∧
  earlySignedCheck par q.lower 0 q.leftClock q.gate []=true ∧
  earlySignedCheck par q.upper 0 q.rightClock (up q.gate) []=true
private instance (q : Fork) : Decidable q.Valid := by unfold Fork.Valid;infer_instance
private theorem forkJoin {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {q : Fork} (pass : q.Valid) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (par.value j)) :
    P (q.lower.value j) ↔ P (q.upper.value j) := by
  obtain ⟨pos,adm,period,small,le,cheap,one,two⟩ := pass
  have first := earlySignedCheck_sound hp hw one j le_rfl below
  have last := earlySignedCheck_sound hp hw two j le_rfl below
  have rank := (extendedTriplingWeight_ge (par.value j)).trans (hw.1 _)
  have inc : W (q.gate.value j)≤q.gate.value j := light_sound hw cheap j
  have priced := inc.trans_lt ((Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right j le)).trans_le rank)
  have res : q.gate.value j%9=1 := by
    unfold EarlySignedAffine.value;rw [Nat.add_mod,Nat.mul_mod,period,zero_mul,Nat.zero_mod,add_zero,adm]
  have paid := below _ (pos.trans_le (Nat.le_add_right _ _)) res priced
  have val : (up q.gate).value j=9*q.gate.value j-1 := by
    simp only [up,EarlySignedAffine.value,Nat.mul_add,←Nat.mul_assoc];clear * - pos;omega
  change P (q.gate.value j) ↔ P (9*q.gate.value j-1) at paid
  rw [←val] at paid
  exact first.symm.trans (paid.trans last)

private def f0 : Fork := ⟨⟨906540874482006884350,1703893329976655609856⟩,site,middleHead,(30,29),(42,0)⟩
private def f1 : Fork := ⟨⟨251532891116076492280,472769874482845188096⟩,smallFirst,firstHead,(56,0),(56,0)⟩
private def f2 : Fork := ⟨⟨275983991451744271867,518727059586428962176⟩,other,lastHead,(7,0),(7,0)⟩
private def f3 : Fork := ⟨⟨137991995725872135934,259363529793214481088⟩,otherEight,other,(6,0),(6,0)⟩
private def f4 : Fork := ⟨⟨906540874482006884359,1703893329976655609856⟩,smallForty,otherForty,(42,0),(42,0)⟩

private theorem checks : f0.Valid ∧ f1.Valid ∧ f2.Valid ∧ f3.Valid ∧ f4.Valid ∧
    earlySignedCheck par site 0 (44,41) upperParent []=true ∧
    earlySignedCheck par low 0 (30,0) par []=true := by decide +kernel

def parent (j : ℕ) := par.value j
def head (j : ℕ) := 523938358771670766123+984770902183611232881*j

private theorem heads (j : ℕ) : upperParent.value j=9*parent j-1 ∧ firstHead.value j=head j-1 ∧
    middleHead.value j=3*head j-1 ∧ lastHead.value j=9*head j-1 ∧
    other.value j=head j+2 ∧ otherEight.value j=head j+8 ∧ otherForty.value j=9*head j+40 := by
  dsimp only [upperParent,parent,par,firstHead,head,middleHead,lastHead,other,otherEight,otherForty,EarlySignedAffine.value]
  repeat' first | constructor | omega

/-- Every displayed equivalence uses the original physical budget. -/
theorem adaptiveEndpoints {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (parent j)) :
    (P (parent j) ↔ P 1) ∧ (P (9*parent j-1) ↔ P (3*head j-1)) ∧
    (P (head j-1) ↔ P 1) ∧ (P (9*head j-1) ↔ P (head j+2)) ∧
    (P (head j+2) ↔ P (head j+8)) ∧ (P (9*head j+40) ↔ P 1) := by
  obtain ⟨v0,v1,v2,v3,v4,top,bot⟩ := checks
  have r0 := forkJoin hp hw v0 j below
  have r1 := forkJoin hp hw v1 j below
  have r2 := forkJoin hp hw v2 j below
  have r3 := forkJoin hp hw v3 j below
  have r4 := forkJoin hp hw v4 j below
  have upper := earlySignedCheck_sound hp hw top j le_rfl below
  have lower := earlySignedCheck_sound hp hw bot j le_rfl below
  have rank := (extendedTriplingWeight_ge (parent j)).trans (hw.1 _)
  have pay (x : EarlySignedAffine) (hpos : 0<x.seed) (bs : 38*x.seed<par.seed) (bt : 38*x.stride≤par.stride) :
      P (x.value j) ↔ P 1 := by
    apply TriplingInitialInterval38.initial_interval hp hw below (hpos.trans_le (Nat.le_add_right _ _))
    apply LT.lt.trans_le _ rank
    change 38*(x.seed+x.stride*j)<par.seed+par.stride*j
    rw [Nat.mul_add,←Nat.mul_assoc];exact Nat.add_lt_add_of_lt_of_le bs (Nat.mul_le_mul_right j bt)
  have b0 := pay low (by decide) (by decide) (by decide)
  have b1 := pay smallFirst (by decide) (by decide) (by decide)
  have b4 := pay smallForty (by decide) (by decide) (by decide)
  obtain ⟨a,b,c,d,e,f,g⟩ := heads j
  change P (upperParent.value j) ↔ P (site.value j) at upper
  change P (site.value j) ↔ P (middleHead.value j) at r0
  change P (smallFirst.value j) ↔ P (firstHead.value j) at r1
  change P (other.value j) ↔ P (lastHead.value j) at r2
  change P (otherEight.value j) ↔ P (other.value j) at r3
  change P (smallForty.value j) ↔ P (otherForty.value j) at r4
  rw [←a,←b,←c,←d,←e,←f,←g]
  exact ⟨lower.trans b0,upper.trans r0,r1.symm.trans b1,r2.symm,r3.symm,r4.symm.trans b4⟩

/-- The complete comparison holds whenever the phase selects the paid left head. -/
theorem adaptiveLeftPhase {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (parent j)) {k w : ℕ}
    (shape : head j=2^k*w) (odd : Odd w) (phase : (3^k*w)%4=3) :
    P (parent j) ↔ P (9*parent j-1) := by
  obtain ⟨low,top,left,_⟩ := adaptiveEndpoints hp hw j below
  exact low.trans (left.symm.trans (((signedThreeChoice hp shape odd).1 phase).symm.trans top.symm))

/-- Paying the other head closes the parent progression. -/
theorem adaptiveOfOtherHead {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (parent j)) (otherPaid : P (head j+2) ↔ P 1) :
    P (parent j) ↔ P (9*parent j-1) := by
  obtain ⟨k,w,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd (by unfold head;omega : head j≠0)
  obtain ⟨low,top,left,right,_⟩ := adaptiveEndpoints hp hw j below
  by_cases phase : (3^k*w)%4=3
  · exact adaptiveLeftPhase hp hw j below shape odd phase
  · exact low.trans (otherPaid.symm.trans (right.symm.trans
      (((signedThreeChoice hp shape odd).2 phase).symm.trans top.symm)))

#print axioms adaptiveEndpoints
#print axioms adaptiveLeftPhase
#print axioms adaptiveOfOtherHead
end CollatzConjecture.TriplingClockThirteenHundredAdaptiveThirty
