import Collatz.Community.Ledger.TriplingLowerFirstPhysicalAgreement
import Collatz.Community.Ledger.TriplingLowerFirstShortCofactor

namespace CollatzConjecture.TriplingLowerFirstShortCrest
open Function
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour

private theorem residue {M a h n r z : ℕ} (co : M.gcd a=1)
    (eqn : a*n+h=M*z) (test : (a*r+h)%M=0) : n%M=r%M := by
  have l : a*n+h ≡ 0 [MOD M] := eqn ▸ Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have g : a*r+h ≡ 0 [MOD M] := by simpa only [Nat.ModEq,Nat.zero_mod] using test
  exact Nat.ModEq.cancel_left_of_coprime co (Nat.ModEq.add_right_cancel' h (l.trans g.symm))

private theorem aligned {d v r a b : ℕ} (rpos : 0<r) (res : v%2^d=r) (ap : 0<a) (bp : 0<b)
    (base : shortcutStep^[d] (a*r-1)=shortcutStep^[d] (b*r-1))
    (slope : shortcutSlope d (a*r-1)*a=shortcutSlope d (b*r-1)*b) :
    shortcutStep^[d] (a*v-1)=shortcutStep^[d] (b*v-1) := by
  let n:=v/2^d
  have rep : v=r+2^d*n := by rw [←res];exact (Nat.mod_add_div _ _).symm
  have shift (e : ℕ) (ep : 0<e) : e*v-1=(e*r-1)+2^d*(e*n) := by
    rw [rep,mul_add,show e*(2^d*n)=2^d*(e*n) by ring]
    have pos:=Nat.mul_pos ep rpos
    clear * -pos;omega
  rw [shift a ap,shift b bp,shortcutIterate_add_pow,shortcutIterate_add_pow,base,
    ←Nat.mul_assoc,←Nat.mul_assoc,slope]

set_option maxHeartbeats 1000000 in
/-- At the first depth the thirty-ninth and forty-second native grades meet. -/
private theorem deep_paid {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {v k B m w c b Y : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w) (shape : 512*c=3^31*v+35)
    (grade : c=2*b ∧ 4*Y+1=243*b)
    (deep : 2048∣Y+1) (below : TriplingAgreementBelowWith W P B) : P w↔P 1 := by
  obtain ⟨z,hz⟩:=deep
  let C:=2^40*v
  let s:=1411467665517159063+2337302235907620864*k
  have fac : C=1+729*s := by dsimp only [C,s];rw [physical];ring
  have bb : B=19+18432*s := by dsimp only [s];rw [physical] at parent;linarith only [parent]
  have vp : 0<v := by rw [physical];positivity
  have limits := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have upper : P (9*C-1)↔P 1 := by
    obtain ⟨c1,y1⟩ := grade
    have eqn : 150094635296999121*v+11577=8388608*z := by linarith only [shape,c1,y1,hz]
    have res : v%2^23=71191 := residue (r:=71191) (by decide) eqn (by decide)
    have eq:=aligned (a:=3^42) (b:=3^39) (by decide) res (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
    have hi := adaptive_odd_shift 40 (9*v) (by positivity)
    have lo := adaptive_odd_shift 39 v vp
    have hl : shortcutStep^[40] (9*C-1)=3^42*v-1 := by
      simpa only [show 9*C=2^40*(9*v) by dsimp only [C];ring,show 3^40*(9*v)=3^42*v by ring] using hi
    have fee : 38*(2^39*v-1)<B := by clear * -parent vp;omega
    have term:=TriplingInitialInterval38.initial_interval hp hw below
      (show 0<2^39*v-1 by clear * -vp;omega) (fee.trans_le limits)
    have u:=label hp (rfl : shortcutStep^[23] (3^42*v-1)=_)
    have l:=label hp (rfl : shortcutStep^[23] (3^39*v-1)=_)
    rw [eq] at u
    exact (label hp hl).trans (u.trans (l.symm.trans ((label hp lo).symm.trans term)))
  have lb : shortcutStep^[11] B=9*C-1 := by
    rw [show B=19+2^11*(9*s) by rw [bb];ring,shortcutIterate_add_pow,
      show shortcutStep^[11] 19=8 by decide,show shortcutSlope 11 19=729 by decide,fac]
    clear * -s;omega
  have rb : shortcutStep^[11] (9*B-1)=C := by
    rw [show 9*B-1=170+2^11*(81*s) by rw [bb];clear * -s;omega,shortcutIterate_add_pow,
      show shortcutStep^[11] 170=1 by decide,show shortcutSlope 11 170=9 by decide,fac];ring
  have cv : shortcutStep^[40] C=v := shortcutFork_halvings _ _
  have pv:=TriplingInitialInterval38.initial_interval hp hw below vp
    ((show 38*v<B by clear * -parent vp;omega).trans_le limits)
  apply (TriplingLowerFirstPhysicalAgreement.parent_iff hp hw physical parent inner second below).mp
  exact ((label hp lb).trans upper).trans (((label hp rb).trans ((label hp cv).trans pv)).symm)

open TriplingAffineRoute
open private link buy terminal from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor

private theorem low_paid {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {v k B w c b Y : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (shape : 512*c=3^31*v+35) (endpt : w+3=32*c)
    (grade : (c=2*b ∧ 4*Y+1=243*b ∧ Even Y) ∨ (c=4*b ∧ 4*Y+1=729*b ∧ 32∣Y+1))
    (below : TriplingAgreementBelowWith W P B) : P w↔P 1 := by
  rcases grade with ⟨cc,yy,⟨j,hj⟩⟩ | ⟨cc,yy,⟨j,hj⟩⟩
  · have eqn : 58149737003040059690390169*k+35115900835240415623317611=2048*j := by linarith only [shape,physical,cc,yy,hj]
    have kr : k%2048=1629 := residue (r:=1629) (by decide) eqn (by decide)
    let n:=k/2048
    have rep : k=1629+2048*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
    have lim : B=value (70205217361164869465438227,88230205055486500383227904) n := by unfold value;linarith only [parent,physical,rep]
    have wv : w=value (97490779299164092233815741,122521256566076175150122496) n := by unfold value;linarith only [endpt,shape,physical,rep]
    rw [lim] at below
    have wd:=link hp (97490779299164092233815741,122521256566076175150122496) (66640108667043215937896443,83749764955012576535642112) 0 47 (by decide +kernel) n
    have dg:=buy hw _ (66640108667043215937896443,83749764955012576535642112) (by decide) n below
    have ua:=link hp (599760978003388943441067986,753747884595113188820779008) (146236168948746138350723603,183781884849114262725183744) 56 8 (by decide +kernel) n
    have ag:=buy hw _ (16248463216527348705635956,20420209427679362525020416) (by decide) n below
    have az:=link hp (16248463216527348705635956,20420209427679362525020416) (1462608695024268113863295,1838129271989302091317248) 0 52 (by decide +kernel) n
    have endp:=terminal hp hw _ (1462608695024268113863295,1838129271989302091317248) (by decide) n below
    rw [wv]
    exact wd.trans (dg.trans (ua.trans (ag.symm.trans (az.trans endp))))
  · have eqn : 174449211009120179071170507*k+105347702505721246869955137=65536*j := by linarith only [shape,physical,cc,yy,hj]
    have kr : k%65536=43869 := residue (r:=43869) (by decide) eqn (by decide)
    let n:=k/65536
    have rep : k=43869+65536*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
    have lim : B=value (1889953196630573939869513747,2823366561775568012263292928) n := by unfold value;linarith only [parent,physical,rep]
    have wv : w=value (2624491695974485204705092221,3920680210114437604803919872) n := by unfold value;linarith only [endpt,shape,physical,rep]
    rw [lim] at below
    have wd:=link hp (2624491695974485204705092221,3920680210114437604803919872) (1793979010864177606985515003,2679992478560402449140547584) 0 47 (by decide +kernel) n
    have dg:=buy hw _ (1793979010864177606985515003,2679992478560402449140547584) (by decide) n below
    have di:=link hp (16145811097777598462869635026,24119932307043622042264928256) (589944238180066366232702950,881306922499064668360802304) 61 80 (by decide +kernel) n
    have gi:=buy hw _ (589944238180066366232702950,881306922499064668360802304) (by decide) n below
    have go:=link hp (5309498143620597296094326549,7931762302491582015247220736) (46665511027915405922704042,69712754611742420055883776) 10 0 (by decide +kernel) n
    have endp:=terminal hp hw _ (46665511027915405922704042,69712754611742420055883776) (by decide) n below
    rw [wv]
    exact wd.trans (dg.trans (di.trans (gi.trans (go.trans endp))))

/-- The first cofactor depth admits an even upper site or an eleven-bit return.
At the second depth five binary digits suffice for the two-gate comparison. -/
theorem paid {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {v k B m w c b Y : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w) (shape : 512*c=3^31*v+35)
    (grade : (c=2*b ∧ 4*Y+1=243*b ∧ (Even Y ∨ 2048∣Y+1)) ∨
      (c=4*b ∧ 4*Y+1=729*b ∧ 32∣Y+1))
    (below : TriplingAgreementBelowWith W P B) : P w↔P 1 := by
  have endpt : w+3=32*c := by linarith only [shape,inner,second]
  rcases grade with ⟨cc,yy,even | deep⟩ | other
  · exact low_paid hp hw physical parent shape endpt (Or.inl ⟨cc,yy,even⟩) below
  · exact deep_paid hp hw physical parent inner second shape ⟨cc,yy⟩ deep below
  · exact low_paid hp hw physical parent shape endpt (Or.inr other) below

end CollatzConjecture.TriplingLowerFirstShortCrest
#print axioms CollatzConjecture.TriplingLowerFirstShortCrest.paid
