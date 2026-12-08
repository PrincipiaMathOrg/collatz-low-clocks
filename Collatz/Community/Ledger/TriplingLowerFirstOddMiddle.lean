import Collatz.Community.Ledger.TriplingLowerFirstHeightOneSandwich

namespace CollatzConjecture.TriplingLowerFirstOddMiddle
open TriplingAffineRoute
open private join from Collatz.Community.Ledger.TriplingLowerFirstShortTwo
open private buy terminal from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private geometry from Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn
private abbrev f_b : Form := (2055384831109611128088066067, 2823366561775568012263292928)
private abbrev f_q : Form := (42332472512495017214728514, 58149737003040059690390169)
private abbrev f_g : Form := (301030915644409011304736098, 413509240910507091131663424)
private abbrev f_qgo : Form := (2709278240799681101742624881, 3721583168194563820184970816)
private abbrev f_gate : Form := (475703175339313005518595316, 653446701685739600800653312)
private abbrev f_upper : Form := (4281328578053817049667357843, 5881020315171656407205879808)
private abbrev f_vgrade : Form := (39693396406144738525183, 54524586559252979515392)
private abbrev f_N : Form := (3428930273512096394393009624, 4710128697246244834921603689)
private abbrev f_zD : Form := (380992252612455154932556625, 523347633027360537213511521)
private abbrev f_lowD : Form := (380992252612455154932556624, 523347633027360537213511521)
private abbrev f_mid : Form := (1142976757837365464797669874, 1570042899082081611640534563)
private abbrev f_big : Form := (6584658143022538384465723375, 9044974615141358265849348096)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- The two smaller comparisons prove the centered odd middle chart in both binary phases. -/
theorem agreement {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B q : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (center : 262144*q=3^36*v+19769)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  have eqn : 58149737003040059690390169*k+35115900835240415623320683=65536*q := by linarith only [physical,center]
  have kr : k%65536=47709 := residue (r:=47709) (by decide) eqn (by decide)
  let i:=k/65536
  have kk : k=47709+65536*i := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value i
  have bb : B=value f_b i := by dsimp [f_b,value];linarith only [physical,parent,kk]
  have pr : TriplingAgreementBelowWith W P (value f_b i) := bb ▸ below
  have buy_g:=buy hw f_b f_g (by decide) i pr
  have fund_lowD : P (value f_lowD i)↔P 1 :=
    (join hp f_qgo f_lowD 6 0 (by decide) i).symm.trans (buy_g.symm.trans
      ((join hp f_g f_q 6 0 (by decide) i).trans (terminal hp hw f_b f_q (by decide) i pr)))
  have buy_gate:=buy hw f_b f_gate (by decide) i pr
  have fund_N : P (value f_N i)↔P 1 :=
    (join hp f_upper f_N 13 0 (by decide) i).symm.trans (buy_gate.symm.trans
      ((join hp f_gate f_vgrade 3 37 (by decide) i).trans (terminal hp hw f_b f_vgrade (by decide) i pr)))

  have pos : 0<value f_zD i := by dsimp [f_zD,value];clear * -i;omega
  have nb:=TriplingLowerFirstHeightOneSandwich.neighbors hp pos
  have lo : value f_zD i-1=value f_lowD i := by dsimp [f_zD,f_lowD,value];clear * -i;omega
  have mi : 3*value f_zD i-1=value f_mid i := by dsimp [f_zD,f_mid,value];clear * -i;omega
  have hi : 9*value f_zD i-1=value f_N i := by dsimp [f_zD,f_N,value];clear * -i;omega
  rw [lo,mi,hi] at nb
  have mid : P (value f_mid i)↔P 1 := nb.elim (fun e=>e.symm.trans fund_lowD) (fun e=>e.symm.trans fund_N)
  have tern : (2^40*v)%729=1 := by rw [physical,Nat.mul_add,←Nat.mul_assoc,Nat.add_mod,Nat.mul_mod (2^40*1549681956)];norm_num
  apply (geometry hp hw tern (show 16∣2^40*v from ⟨2^36*v,by ring⟩) parent (le_refl B) below).mpr
  have big : 81*(2^40*v)-17=value f_big i := by
    dsimp [f_big,value];have vp : 0<v := by rw [physical];positivity
    clear * -physical kk vp;omega
  rw [big]
  exact (join hp f_big f_mid 58 0 (by decide) i).trans mid

#print axioms agreement
end CollatzConjecture.TriplingLowerFirstOddMiddle
