import Collatz.Community.Ledger.TriplingLowerFirstShortCrest
import Collatz.Community.Ledger.TriplingLowerFirstTwoHeightOneExit
import Collatz.Community.Ledger.TriplingLowerFirstHeightOneSandwich

/-! The complete physical height-forty-five hard phase has two representatives
on opposite sides of a paid native grade. -/

namespace CollatzConjecture.TriplingLowerFirstHeightFortyFive

open Function TriplingAffineRoute
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour
open private geometry from Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 3000 in
/-- Original weighted agreement at height forty-five for every hard-phase cofactor. -/
theorem agreement {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B Y u : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (coord : 65536*Y=3^36*v+18745) (shape : Y=2^45*u)
    (phase : (3^45*u)%4=3) (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  have ur : u%4=1 := by rw [Nat.mul_mod] at phase;norm_num at phase;clear * -phase;omega
  have rep : u=1+4*(u/4) := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  have line : 3^54*k+35115900258779663319896939=2305843009213693952*(u/4) := by linarith only [coord,shape,physical,rep]
  have km : k%2305843009213693952=1352726647569146717 := residue (r:=1352726647569146717) (by decide) line (by decide)
  let n:=k/2305843009213693952
  have kk : k=1352726647569146717+2305843009213693952*n := by rw [←km];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have vv : v=2096296077138277930587372055+3573323304747203265520730112*n := by rw [physical,kk];ring
  have uu : u=136454560833217699953574325+232598948012160238761560676*n := by linarith only [coord,shape,vv]
  let c : ℕ := 2528957651528740377329955030241877564260+4310833479812074990096744535768193564672*n
  let q : ℕ := 6401424055432124080116448670299752584533+10911797245774314818682384606163239960576*n
  let z : ℕ := 63213264021216022141907221432406451645581+107752636643058178097424660240453423951129*n
  have cv : 512*c=3^31*v+35 := by dsimp only [c];rw [vv];ring
  have gap : 81*c=32*q+4 := by dsimp only [c,q];ring
  have ys : 3*q+1=4*Y := by dsimp only [q];linarith only [shape,uu]
  have odd : Odd q := by apply Nat.odd_iff.mpr;dsimp only [q];clear * -n;omega
  have ou : Odd u := by apply Nat.odd_iff.mpr;clear * -ur;omega
  have fac : Y=8^(14+1)*(2^0*u) := by simpa using shape
  obtain ⟨fund,_,_,upper⟩:=TriplingLowerFirstTwoHeightOneExit.transfer hp hw physical parent cv gap odd ys fac ou (by decide) (by decide) below
  change P ((3^33*u-1)/2)↔P 1 at fund
  change (P B↔P (9*B-1)) ↔ (P ((3^33*u-1)/2)↔P ((3^33*u-1)/2-2)) at upper
  have tr : (2^40*v)%729=1 := by rw [vv];clear * -n;omega
  have low:=geometry hp hw tr (show 16∣2^40*v from ⟨2^36*v,by ring⟩) parent (le_refl _) below
  have lw:=link hp (186697054878054849411107073226637920174063,318241752393173566823155496839085002063872) (63213264021216022141907221432406451645580,107752636643058178097424660240453423951129) 103 0 (by decide +kernel) n
  have mw:=link hp (11653436858244435658736432779354571816109764,19864320674974041554365798820819835946008576) (189639792063648066425721664297219354936742,323257909929174534292273980721360271853387) 63 0 (by decide +kernel) n
  have uw:=link hp (379279584127296132851443328594438709873485,646515819858349068584547961442720543706774) (568919376190944199277164992891658064810228,969773729787523602876821942164080815560161) 1 0 (by decide +kernel) n
  have l0 : value (186697054878054849411107073226637920174063,318241752393173566823155496839085002063872) n=81*(2^40*v)-17 := by dsimp only [value];rw [vv];clear * -n;omega
  have m0 : value (11653436858244435658736432779354571816109764,19864320674974041554365798820819835946008576) n=3^33*v-1 := by dsimp only [value];rw [vv];clear * -n;omega
  have h0 : value (379279584127296132851443328594438709873485,646515819858349068584547961442720543706774) n=(3^33*u-1)/2-2 := by dsimp only [value];rw [uu];clear * -n;omega
  have z1 : value (63213264021216022141907221432406451645580,107752636643058178097424660240453423951129) n=z-1 := by dsimp only [value,z];clear * -n;omega
  have z3 : value (189639792063648066425721664297219354936742,323257909929174534292273980721360271853387) n=3*z-1 := by dsimp only [value,z];clear * -n;omega
  have z9 : value (568919376190944199277164992891658064810228,969773729787523602876821942164080815560161) n=9*z-1 := by dsimp only [value,z];clear * -n;omega
  rw [l0,z1] at lw
  rw [m0,z3] at mw
  rw [h0,z9] at uw
  have vp : 0<v := by rw [vv];positivity
  have ordinary:=TriplingInitialInterval38.initial_interval hp hw below (n:=2^33*v-1)
    (by clear * -vp;omega) ((show 38*(2^33*v-1)<B by clear * -parent vp;omega).trans_le
      ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have middle:=mw.symm.trans ((label hp (adaptive_odd_shift 33 v vp)).symm.trans ordinary)
  rcases TriplingLowerFirstHeightOneSandwich.neighbors hp (z:=z) (by dsimp only [z];positivity) with left|right
  · exact low.mpr (lw.trans (left.trans middle))
  · exact upper.mpr (fund.trans (uw.trans (right.trans middle)).symm)

#print axioms agreement
end CollatzConjecture.TriplingLowerFirstHeightFortyFive
