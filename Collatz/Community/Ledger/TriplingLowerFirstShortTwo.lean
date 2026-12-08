import Collatz.Community.Ledger.TriplingLowerFirstShortCrest
import Collatz.Community.Ledger.TriplingLowerFirstOddE4

namespace CollatzConjecture.TriplingLowerFirstShortTwo
open TriplingAffineRoute
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private useGate rawAffine outside exFree from Collatz.Community.Ledger.TriplingLowerFirstOddE4
open private buy terminal from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor

open private follow walk_label from Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute

private def ordinary (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | t+1 => if a%2=0 then 1::ordinary (a/2) t else 2::ordinary ((3*a+1)/2) t

private def joinedWord (x y : Form) (i j : ℕ) : List ℕ :=
  ordinary x.1 i ++ ((ordinary y.1 j).reverse.map (fun op => if op=1 then 0 else 3))

private theorem join {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (x y : Form) (i j : ℕ) (check : follow (fun _ => false) x (joinedWord x y i j)=some y)
    (n : ℕ) : P (value x n) ↔ P (value y n) :=
  walk_label hp (k:=n) (fun _ _ _ h => by contradiction) _ x y check

set_option maxRecDepth 4000
private theorem firstGate {P : ℕ→Prop} (n : ℕ)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (value (566500120798276434121095187,705841640443892003065823232) n)) :
    P (value (524448564988895051635503181,653446701685739600800653312) n) ↔ P (value (4720037084900055464719528628,5881020315171656407205879808) n) := by
  change P (524448564988895051635503181+653446701685739600800653312*n) ↔ P (4720037084900055464719528628+5881020315171656407205879808*n)
  rw [show 4720037084900055464719528628+5881020315171656407205879808*n=9*(524448564988895051635503181+653446701685739600800653312*n)-1 by clear * -n;omega]
  apply useGate below (by clear * -n;omega) (by clear * -n;omega) _ (by change _<566500120798276434121095187+705841640443892003065823232*n;clear * -n;omega)
  apply rawAffine 524448564988895051635503181 653446701685739600800653312 n (by decide)
  · exact exFree (e:=1) (Z:=196668211870835644363313693+245042513132152350300244992*n)
      (by clear * -n;omega) (Nat.odd_iff.mpr (by clear * -n;omega)) (by clear * -n;norm_num;omega)
  · intro ⟨q,hq⟩;clear * -n q hq;omega
  · exact outside _ _ _ (by decide)
  · exact outside _ _ _ (by decide)

set_option maxHeartbeats 1400000 in
/-- On the second short cofactor, divisibility of the shared gap parameter by
eight suffices for agreement at the original parent for the shallow adaptive weight of the ranked induction.
At C=2^40*v the inexpensive gates (64*c−25)/3 and 24*C−5 have upper arms
meeting after thirteen and fifty-nine shortcuts. -/
theorem paid_of_eight {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {k v B m w r c Z : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w) (hard : w+1=6*(1+4*r))
    (last : r%4=1) (cofactor : 4*c=3*r+1) (gap : 81*c=16*Z+4)
    (div : 8∣Z) (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P B) : P B ↔ P (9*B-1) := by
  have hw:=shallowAdaptiveTriplingWeight_compatible
  obtain ⟨j,hj⟩:=div
  have cv : 512*c=3^31*v+35 := by linarith only [inner,second,hard,cofactor]
  have eqn : 19383245667680019896796723*k+11705300278413471874438777=16384*j := by
    linarith only [cv,physical,gap,hj]
  have kr : k%16384=13149 := residue (r:=13149) (by decide) eqn (by decide)
  let n:=k/16384
  have kk : k=13149+16384*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have bound : B=value (566500120798276434121095187,705841640443892003065823232) n := by unfold value;linarith only [physical,parent,kk]
  have we : w=value (786672847483342577453254781,980170052528609401200979968) n := by unfold value;linarith only [inner,second,physical,kk]
  have ce : 4*c-1=value (98334105935417822181656847,122521256566076175150122496) n := by
    have plus : 4*c=value (98334105935417822181656847,122521256566076175150122496) n+1 := by unfold value;linarith only [cv,physical,kk]
    rw [plus,Nat.add_sub_cancel]
  have loan:=TriplingLowerFirstShortCofactor.residual hp hw physical parent inner second hard below
  have cf : (3*r+1)/4=c := by rw [←cofactor];exact Nat.mul_div_cancel_left _ (by decide)
  dsimp only at loan
  rw [cf] at loan
  have donor:=(loan.2 last).2.2.1
  apply (TriplingLowerFirstPhysicalAgreement.parent_iff hp hw physical parent inner second below).mpr
  rw [ce] at donor
  rw [bound] at below
  rw [we]
  have left:=join hp (524448564988895051635503181,653446701685739600800653312) (98334105935417822181656847,122521256566076175150122496) 10 6 (by decide) n
  have first:=firstGate n below
  have middle:=join hp (4720037084900055464719528628,5881020315171656407205879808) (4839592828850900630557949906,6029983076760905510566232064) 13 59 (by decide) n
  have secondGate:=buy hw (566500120798276434121095187,705841640443892003065823232) (537732536538988958950883323,669998119640100612285136896) (by decide) n below
  have right:=join hp (537732536538988958950883323,669998119640100612285136896) (786672847483342577453254781,980170052528609401200979968) 47 0 (by decide) n
  exact right.symm.trans (secondGate.trans (middle.symm.trans (first.symm.trans (left.trans donor))))

/-- When 256 divides the normalized gap
the rank comparison holds for every compatible weight by two orbit meetings. -/
theorem paid_of_256 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c Z : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cofactor : 512*c=3^31*v+35) (gap : 81*c=16*Z+4)
    (div : 256∣Z) (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  obtain ⟨j,hj⟩:=div
  have eqn : 19383245667680019896796723*k+11705300278413471874438777=524288*j := by linarith only [cofactor,physical,gap,hj]
  have kr : k%524288=193373 := residue (r:=193373) (by decide) eqn (by decide)
  let n:=k/524288
  have kk : k=193373+524288*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have bound : B=value (8330758165681088467845150739,22586932494204544098106343424) n := by unfold value;linarith only [physical,parent,kk]
  have up : 9*B-1=value (74976823491129796210606356650,203282392447840896882957090816) n := by rw [bound];clear * -n;dsimp only [value];omega
  rw [up,bound]
  rw [bound] at below
  have l:=join hp (8330758165681088467845150739,22586932494204544098106343424) (164743996928751993626820607,446665413093400408190091264) 72 60 (by decide) n
  have r:=join hp (74976823491129796210606356650,203282392447840896882957090816) (299667584711191,812479653347328) 51 0 (by decide) n
  exact (l.trans (terminal hp hw (8330758165681088467845150739,22586932494204544098106343424) (164743996928751993626820607,446665413093400408190091264) (by decide) n below)).trans
    (r.trans (terminal hp hw (8330758165681088467845150739,22586932494204544098106343424) (299667584711191,812479653347328) (by decide) n below)).symm

#print axioms paid_of_256

#print axioms paid_of_eight
end CollatzConjecture.TriplingLowerFirstShortTwo
