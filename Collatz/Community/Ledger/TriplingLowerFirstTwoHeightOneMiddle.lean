import Collatz.Community.Ledger.TriplingLowerFirstShortCrest

/-! Physical height-one rows whose native grades thirty-nine and forty-two merge. -/

namespace CollatzConjecture.TriplingLowerFirstTwoHeightOneMiddle

open Function
open private aligned residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour

set_option maxHeartbeats 1200000 in
private theorem agreement_of_join {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (join : shortcutStep^[d] (3^42*v-1)=shortcutStep^[d] (3^39*v-1))
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  let C:=2^40*v
  let s:=1411467665517159063+2337302235907620864*k
  have fac : C=1+729*s := by dsimp only [C,s];rw [physical];ring
  have bb : B=19+18432*s := by dsimp only [s];rw [physical] at parent;linarith only [parent]
  have vp : 0<v := by rw [physical];positivity
  have limits := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have upper : P (9*C-1)↔P 1 := by
    have hi := adaptive_odd_shift 40 (9*v) (by positivity)
    have hl : shortcutStep^[40] (9*C-1)=3^42*v-1 := by
      simpa only [show 9*C=2^40*(9*v) by dsimp only [C];ring,show 3^40*(9*v)=3^42*v by ring] using hi
    have fee : 38*(2^39*v-1)<B := by clear * -parent vp;omega
    have term:=TriplingInitialInterval38.initial_interval hp hw below
      (show 0<2^39*v-1 by clear * -vp;omega) (fee.trans_le limits)
    have u:=label hp (rfl : shortcutStep^[d] (3^42*v-1)=_)
    have l:=label hp (rfl : shortcutStep^[d] (3^39*v-1)=_)
    rw [join] at u
    exact (label hp hl).trans (u.trans (l.symm.trans ((label hp (adaptive_odd_shift 39 v vp)).symm.trans term)))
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
  exact ((label hp lb).trans upper).trans (((label hp rb).trans ((label hp cv).trans pv)).symm)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
/-- Original agreement for either of the two heights in the hard phase. -/
theorem agreement {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B Y J u : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (coord : 65536*Y=3^36*v+18745) (shape : Y=2^J*u)
    (phase : (3^J*u)%4=3) (height : J=44 ∨ J=46)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  rcases height with rfl|rfl
  · have up : u%4=3 := by simpa only [Nat.mul_mod,show 3^44%4=1 by decide,one_mul,Nat.mod_mod] using phase
    have rep : u=3+4*(u/4) := by rw [←up];exact (Nat.mod_add_div _ _).symm
    have eqn : 3^36*v+(18745+2^60)=2^62*(1+u/4) := by linarith only [coord,shape,rep]
    have res : v%2^62=2080941704768371223 := residue (r:=2080941704768371223) (by decide) eqn (by decide)
    apply agreement_of_join hp hw physical parent (d:=62) _ below
    exact aligned (a:=3^42) (b:=3^39) (by decide) res (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · have up : u%4=3 := by simpa only [Nat.mul_mod,show 3^46%4=1 by decide,one_mul,Nat.mod_mod] using phase
    have rep : u=3+4*(u/4) := by rw [←up];exact (Nat.mod_add_div _ _).symm
    have eqn : 3^36*v+(18745+2^62)=2^64*(1+u/4) := by linarith only [coord,shape,rep]
    have res : v%2^64=3233863209375218199 := residue (r:=3233863209375218199) (by decide) eqn (by decide)
    apply agreement_of_join hp hw physical parent (d:=64) _ below
    exact aligned (a:=3^42) (b:=3^39) (by decide) res (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

#print axioms agreement
end CollatzConjecture.TriplingLowerFirstTwoHeightOneMiddle
