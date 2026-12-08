import Collatz.Community.Ledger.TriplingLowerFirstSmallGap
import Collatz.Community.Ledger.TriplingLowerFirstShortTwo

namespace CollatzConjecture.TriplingLowerFirstShortTwoAxis
open TriplingAffineRoute
open private join from Collatz.Community.Ledger.TriplingLowerFirstShortTwo
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private buy terminal from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour

private theorem payGrades {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {X : ℕ}
    (pos : 0<X) (div : 8∣X) (low : P (X/2-1)↔P 1) (high : P (9*X-1)↔P 1)
    (bridge : P (2*X-1)↔P (3*(X/8)-1)) : P (2*X-1)↔P 1 := by
  let y:=X/8
  have yf : X=8*y := (Nat.mul_div_cancel' div).symm
  have hy : 0<y := by clear * -yf pos;omega
  obtain ⟨i,u,fac,odd⟩:=adaptive_exists_odd_part y hy
  let z:=3^i*u
  have oz : Odd z := ((by decide : Odd (3:ℕ)).pow).mul odd
  have grade (a b : ℕ) : P (2^a*3^b*y-1) ↔ P (3^(a+b)*z-1) := by
    have eq : 2^a*3^b*y=2^(i+a)*(3^b*u) := by rw [fac,pow_add];ring
    have et : 3^(i+a)*(3^b*u)=3^(a+b)*z := by dsimp only [z];rw [pow_add,pow_add];ring
    rw [eq,←et]
    exact label hp (adaptive_odd_shift (i+a) (3^b*u) (Nat.mul_pos (by positivity) odd.pos))
  have l := grade 2 0
  have l' := grade 0 1
  have h := grade 4 0
  have h' := grade 3 2
  norm_num at l l' h h'
  have xx : X/2=4*y := by clear * -yf;omega
  rw [xx] at low
  change P (2*X-1)↔P (3*y-1) at bridge
  by_cases one : z%4=1
  · have phase : (3*z)%4=3 := by clear * -one;omega
    have pair := adaptive_free_phase hp phase
    rw [show 3*(3*z)=9*z by ring] at pair
    exact bridge.trans (l'.trans (pair.trans (l.symm.trans low)))
  · have phase : (81*z)%4=3 := by have o:=Nat.odd_iff.mp oz;clear * -one o;omega
    have pair:=adaptive_free_phase hp phase
    rw [show 3*(81*z)=243*z by ring] at pair
    rw [show 2*X=16*y by rw [yf];ring]
    rw [show 9*X=72*y by rw [yf];ring] at high
    exact h.trans (pair.trans (h'.symm.trans high))

private theorem light {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W)
    {X : ℕ} (div : 32∣X) (tr : X%4782969=1073863) (short : ¬2^36∣X) : W X≤X := by
  obtain ⟨n,hn⟩:=div
  have ev : X%16=0 := by rw [hn];omega
  have nz : X%1099511627776≠0 := fun h=>short
    ((by decide : 2^36∣1099511627776).trans (Nat.dvd_of_mod_eq_zero h))
  apply hw.2.2 _ _ (Or.inl (by omega)) (by omega)
  simp [extendedTriplingWeight,ev,tr,nz,show X%8192≠2031 by omega,
    show X%1099511627776≠1099511627759 by omega,
    show X%1099511627776≠1099511627768 by omega,show X%1099511627776≠1099511627775 by omega]

private theorem veryDeep {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c X : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cofactor : 512*c=3^31*v+35) (scale : 64*X=729*c+28)
    (div : 68719476736∣X) (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  obtain ⟨j,hj⟩:=div
  have eqn : 174449211009120179071170507*k+105347702505721246869957185=562949953421312*j := by linarith only [physical,cofactor,scale,hj]
  have kr : k%562949953421312=61262976160605 := residue (r:=61262976160605) (by decide) eqn (by decide)
  let n:=k/562949953421312
  have kk : k=61262976160605+562949953421312*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have bound : B=value (2639279760234186281913266319761504275,24252534094892056608989140134056165376) n := by unfold value;linarith only [physical,parent,kk]
  have up : 9*B-1=value (23753517842107676537219396877853538474,218272806854028509480902261206505488384) n := by rw [bound];clear * -n;dsimp only [value];omega
  rw [up,bound]
  rw [bound] at below
  have l:=join hp (2639279760234186281913266319761504275,24252534094892056608989140134056165376) (52192788227287375203851213842939903,479603335372621236652373132533825536) 102 90 (by decide) n
  have r:=join hp (23753517842107676537219396877853538474,218272806854028509480902261206505488384) (94938128726948662376983,872393384948047672246272) 51 0 (by decide) n
  exact (l.trans (terminal hp hw (2639279760234186281913266319761504275,24252534094892056608989140134056165376) (52192788227287375203851213842939903,479603335372621236652373132533825536) (by decide) n below)).trans
    (r.trans (terminal hp hw (2639279760234186281913266319761504275,24252534094892056608989140134056165376) (94938128726948662376983,872393384948047672246272) (by decide) n below)).symm

/-- For the second short cofactor with Z=4q and X=9q+1,
every X divisible by 32 satisfies the original comparison. -/
theorem paid {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c X : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cofactor : 512*c=3^31*v+35) (scale : 64*X=729*c+28)
    (div : 32∣X) (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  by_cases deep : 2^36∣X
  · exact veryDeep hp hw physical parent cofactor scale deep below
  have d32:=div
  obtain ⟨j,hj⟩:=div
  have eqn : 174449211009120179071170507*k+105347702505721246869957185=262144*j := by linarith only [physical,cofactor,scale,hj]
  have kr : k%262144=168797 := residue (r:=168797) (by decide) eqn (by decide)
  let n:=k/262144
  have kk : k=168797+262144*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have bound : B=value (7271995705015250463246415891,11293466247102272049053171712) n := by unfold value;linarith only [physical,parent,kk]
  have cv : c=315571510828285371526955140+490085026264304700600489984*n := by linarith only [physical,cofactor,kk]
  have xv : X=3594556740528438060049223392+5582374752291845730277456224*n := by linarith only [cv,scale]
  have xl : X/2-1=value (1797278370264219030024611695,2791187376145922865138728112) n := by rw [xv];clear * -n;dsimp only [value];omega
  have xm : 2*X-1=value (7189113481056876120098446783,11164749504583691460554912448) n := by rw [xv];clear * -n;dsimp only [value];omega
  have xt : 3*(X/8)-1=value (1347958777698164272518458771,2093390532109442148854046084) n := by rw [xv];clear * -n;dsimp only [value];omega
  have cl : 18*c-5=value (5680287194909136687485192515,8821530472757484610808819712) n := by rw [cv];clear * -n;dsimp only [value];omega
  have ch : 18*c-1=value (5680287194909136687485192519,8821530472757484610808819712) n := by rw [cv];clear * -n;dsimp only [value];omega
  have compact:=TriplingLowerFirstSmallGap.transfer hp hw physical parent cofactor below
  dsimp only at compact
  have lp:=compact.2.2.1
  apply compact.2.2.2.2.2.mpr
  refine lp.trans (Iff.symm ?_)
  have lo:=join hp (5680287194909136687485192515,8821530472757484610808819712) (1797278370264219030024611695,2791187376145922865138728112) 8 0 (by decide) n
  have hi:=join hp (5680287194909136687485192519,8821530472757484610808819712) (7189113481056876120098446783,11164749504583691460554912448) 6 0 (by decide) n
  rw [←cl,←xl] at lo
  rw [←ch,←xm] at hi
  apply hi.trans
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 _)
  have xp : 0<X/32 := by clear * -xv;omega
  have small : 38*(X/32)<B := by rw [bound];dsimp only [value];clear * -xv;omega
  have paid:=TriplingInitialInterval38.initial_interval hp hw below xp (small.trans_le rank)
  have hx:=label hp (shortcutFork_halvings 5 (X/32))
  rw [show 2^5*(X/32)=X from Nat.mul_div_cancel' d32] at hx
  have tr : X%4782969=1073863 := by rw [xv,Nat.add_mod,Nat.mul_mod];norm_num
  have gx:=below X (by clear * -xv;omega) (by rw [xv,Nat.add_mod,Nat.mul_mod];norm_num)
    ((light hw d32 tr deep).trans_lt ((show X<B by rw [bound];dsimp only [value];clear * -xv;omega).trans_le rank))
  apply payGrades hp (by clear * -xv;omega) ((by decide : 8∣32).trans d32)
    (lo.symm.trans lp) (gx.symm.trans (hx.trans paid))
  rw [bound] at below
  rw [xm,xt]
  have fa:=join hp (6902714673119944775659683835,10719969914241609796562190336) (7189113481056876120098446783,11164749504583691460554912448) 57 0 (by decide) n
  have fb:=join hp (62124432058079502980937154514,96479729228174488169059713024) (1347958777698164272518458771,2093390532109442148854046084) 61 0 (by decide) n
  have gate:=buy hw (7271995705015250463246415891,11293466247102272049053171712) (6902714673119944775659683835,10719969914241609796562190336) (by decide) n below
  exact fa.symm.trans (gate.trans fb)

#print axioms paid
end CollatzConjecture.TriplingLowerFirstShortTwoAxis
