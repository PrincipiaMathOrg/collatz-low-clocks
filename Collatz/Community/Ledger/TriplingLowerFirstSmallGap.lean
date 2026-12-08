import Collatz.Community.Ledger.TriplingLowerFirstCommonGap
import Collatz.Community.Ledger.TriplingLowerFirstPhysicalAgreement
import Collatz.Community.Ledger.TriplingLowerFirstShortCofactor

namespace CollatzConjecture.TriplingLowerFirstSmallGap
open Function TriplingAffineRoute
open private link buy terminal from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour

private theorem sites {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c : ℕ} (physical : v=935833603+1549681956*k)
    (parent : 2048*(2^40*v)=81*B+509) (shape : 512*c=3^31*v+35)
    (below : TriplingAgreementBelowWith W P B) :
    (P (18*c-5)↔P 1) ∧ (P (18*c-1)↔P (32*c-3)) := by
  have eqn : 144509879980413233017769+239299329230617529590083*k=128*c := by
    linarith only [physical,shape]
  have zero : 144509879980413233017769+239299329230617529590083*k ≡ 0 [MOD 128] :=
    eqn ▸ Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have km:=Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 128 239299329230617529590083=1)
    (Nat.ModEq.add_left_cancel' 144509879980413233017769 (zero.trans
      (show 0 ≡ 144509879980413233017769+239299329230617529590083*93 [MOD 128] by decide)))
  change k%128=93 at km
  let n:=k/128
  have kr : k=93+128*n := by rw [←km];exact (Nat.mod_add_div _ _).symm
  have bb : B=value (4032563569549994178017299,5514387815967906273951744) n := by
    unfold value;linarith only [parent,physical,kr]
  have cc : c=174994902331467527225746+239299329230617529590083*n := by linarith only [shape,physical,kr]
  rw [bb] at below
  have cost:=terminal hp hw _ (84011741032291545375359,114883079499331380707328) (by decide) n below
  have donor:=link hp (933306145767826811870644,1276263089229960157813776)
    (84011741032291545375359,114883079499331380707328) 0 52 (by decide +kernel) n
  have gate:=buy hw _ (933306145767826811870644,1276263089229960157813776) (by decide) n below
  have near:=link hp (3149908241966415490063423,4307387926151115532621494)
    (8399755311910441306835795,11486367803069641420323984) 1 4 (by decide +kernel) n
  have high:=link hp (3149908241966415490063427,4307387926151115532621494)
    (1399959218651740217805967,1914394633844940236720664) 1 3 (by decide +kernel) n
  have endpt:=link hp (5599836874606960871223869,7657578535379760946882656)
    (1399959218651740217805967,1914394633844940236720664) 3 1 (by decide +kernel) n
  have low:=near.trans (gate.symm.trans (donor.trans cost))
  have hi:=high.trans endpt.symm
  have sl : 18*c-5=value (3149908241966415490063423,4307387926151115532621494) n := by
    unfold value;clear * -cc;omega
  have sh : 18*c-1=value (3149908241966415490063427,4307387926151115532621494) n := by
    unfold value;clear * -cc;omega
  have sw : 32*c-3=value (5599836874606960871223869,7657578535379760946882656) n := by
    unfold value;clear * -cc;omega
  rw [sl,sh,sw]
  exact ⟨low,hi⟩

private theorem compare_sides {p one first second right upper low : Prop}
    (pw : p ↔ (first↔one)) (pq : p ↔ (right↔upper)) (prior : upper↔one)
    (fund : low↔one) (target : second↔first) :
    (low↔upper) ∧ (second↔right) ∧ (p↔(low↔second)) := by
  tauto

set_option maxHeartbeats 1200000 in
/-- The undivided cofactor progression has two gap-four representatives on
opposite sides of its original parent. Their paid endpoints are exchanged. -/
theorem transfer {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c : ℕ} (physical : v=935833603+1549681956*k)
    (parent : 2048*(2^40*v)=81*B+509) (shape : 512*c=3^31*v+35)
    (below : TriplingAgreementBelowWith W P B) :
    let S:=18*c
    let Z:=3^11*(2^28*v)
    S<B ∧ B<Z ∧ (P (S-5)↔P 1) ∧ (P (S-5)↔P (Z-1)) ∧ (P (S-1)↔P (Z-5)) ∧
      ((P B↔P (9*B-1)) ↔ (P (S-5)↔P (S-1))) := by
  let C:=2^40*v
  let s:=1411467665517159063+2337302235907620864*k
  let m:=16056653331157025890862+26588814358957503287787*k
  let w:=32*c-3
  have fac : C=1+729*s := by dsimp only [C,s];rw [physical];ring
  have bb : B=19+18432*s := by dsimp only [s];rw [physical] at parent;linarith only [parent]
  have pos : 0<v := by rw [physical];positivity
  have cp : 0<c := by linarith only [shape,Nat.succ_le_of_lt pos]
  have inner : 3^29*v=1+4*m := by dsimp only [m];rw [physical];ring
  have wshape : w+3=32*c := by dsimp only [w];clear * -cp;omega
  have second : 9*m=1+4*w := by linarith only [inner,shape,wshape]
  have pq:=TriplingLowerFirstPhysicalAgreement.parent_iff hp hw physical parent inner second below
  have large:=TriplingLowerFirstCommonGap.transfer hp hw (C:=C) (i:=3) (a:=2^28*v)
    (by rw [fac];clear * -s;omega) parent (by dsimp only [C];ring) (by decide) (by positivity) below
  dsimp only at large ⊢
  have lb : shortcutStep^[11] B=9*C-1 := by
    rw [show B=19+2^11*(9*s) by rw [bb];ring,shortcutIterate_add_pow,
      show shortcutStep^[11] 19=8 by decide,show shortcutSlope 11 19=729 by decide,fac]
    clear * -s;omega
  have rb : shortcutStep^[11] (9*B-1)=C := by
    rw [show 9*B-1=170+2^11*(81*s) by rw [bb];clear * -s;omega,shortcutIterate_add_pow,
      show shortcutStep^[11] 170=1 by decide,show shortcutSlope 11 170=9 by decide,fac];ring
  have cv : shortcutStep^[40] C=v := shortcutFork_halvings _ _
  have vpaid:=TriplingInitialInterval38.initial_interval hp hw below pos
    ((show 38*v<B by linarith only [parent,Nat.succ_le_of_lt pos]).trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have eq:=((iff_congr (label hp lb) ((label hp rb).trans ((label hp cv).trans vpaid))).trans large.2)
  obtain ⟨fund,target⟩:=sites hp hw physical parent shape below
  change P (18*c-1)↔P w at target
  have e:=compare_sides pq eq large.1 fund target
  exact ⟨by linarith only [parent,shape,Nat.succ_le_of_lt pos],by linarith only [parent,Nat.succ_le_of_lt pos],fund,e⟩

end CollatzConjecture.TriplingLowerFirstSmallGap
#print axioms CollatzConjecture.TriplingLowerFirstSmallGap.transfer
