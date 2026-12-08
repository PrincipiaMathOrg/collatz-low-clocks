import Collatz.Community.Ledger.TriplingLowerFirstFourSignedCoordinates

/-! Both signed sites are defined on four explicit physical coordinates. On each
coordinate the smaller signed site is paid under the original induction budget. -/
namespace CollatzConjecture.TriplingLowerFirstFourSignedPairs
open TriplingAffineRoute
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private join from Collatz.Community.Ledger.TriplingLowerFirstShortTwo

set_option maxHeartbeats 1200000 in
/-- A positive interval site reaches the other arm of the admitted donor for
the fourth lower label, regardless of its binary height or cofactor phase. -/
theorem fourth_lower {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v B d : ℕ}
    (parent : 2048*(2^40*v)=81*B+509) (axis : 262144*d=3^36*v+18745)
    (below : TriplingAgreementBelowWith W P B) : P (16*d-5)↔P 1 := by
  have line : 262144*d+387401744=387420489*(387420489*v+1) := by linarith only [axis]
  have dr : d%387420489=8913166 := residue (r:=8913166) (by decide) line (by decide)
  let i:=d/387420489
  have de : d=8913166+387420489*i := by rw [←dr];exact (Nat.mod_add_div _ _).symm
  clear_value i
  let g:=value (112680019,4897760256) i
  let small:=value (10563751,459165024) i
  have ge : 81*g+445=1024*d := by dsimp only [g,value];linarith only [de]
  have se : 27*small+35=32*d := by dsimp only [small,value];linarith only [de]
  have rank:=(extendedTriplingWeight_ge B).trans (hw.1 B)
  have smallPaid:=TriplingInitialInterval38.initial_interval hp hw below
    (show 0<small by dsimp only [small,value];clear * -i;omega)
    ((show 38*small<B by linarith only [se,axis,parent]).trans_le rank)
  have light : W g≤g := light_sound hw (c:=(112680019,4897760256)) (by decide) i
  have agree:=below g (by dsimp only [g,value];clear * -i;omega) (by dsimp only [g,value];clear * -i;omega)
    (light.trans_lt ((show g<B by linarith only [ge,axis,parent]).trans_le rank))
  have left:=join hp (112680019,4897760256) (142610651,6198727824) 6 0 (by decide) i
  have right:=join hp (1014120170,44079842304) (26739497,1162261467) 10 0 (by decide) i
  have last:=join hp (10563751,459165024) (26739497,1162261467) 5 0 (by decide) i
  have gq : 9*g-1=value (1014120170,44079842304) i := by dsimp only [g,value];clear * -i;omega
  have dl : 16*d-5=value (142610651,6198727824) i := by dsimp only [value];clear * -de;omega
  change P g↔_ at left
  change P small↔_ at last
  rw [dl];rw [gq] at agree
  exact left.symm.trans (agree.trans (right.trans (last.symm.trans smallPaid)))

/-- At every applicable linear coordinate the lower signed site is paid and
the comparison of the two signed sites is equivalent to the original one. -/
theorem pair {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35)
    (coord : 8*d=3*c+1 ∨ 16*d=9*c+2 ∨ 32*d=27*c+4 ∨ 512*d=243*c+20)
    (below : TriplingAgreementBelowWith W P B) :
    (P (16*d-5)↔P 1) ∧ ((P B↔P (9*B-1))↔(P (16*d-5)↔P (32*d-5))) := by
  rcases coord with h|h|h|h
  · exact TriplingLowerFirstThreeOddGaps.transfer hp hw physical parent cv (Or.inl h) below
  · exact TriplingLowerFirstThreeOddGaps.transfer hp hw physical parent cv (Or.inr (Or.inl h)) below
  · exact TriplingLowerFirstThreeOddGaps.transfer hp hw physical parent cv (Or.inr (Or.inr h)) below
  · have axis : 262144*d=3^36*v+18745 := by linarith only [h,cv]
    have low:=fourth_lower hp hw parent axis below
    have orig:=TriplingLowerFirstFourSignedCoordinates.upper hp hw physical parent axis below
    exact ⟨low,orig.trans ⟨fun p=>low.trans p.symm,fun p=>p.symm.trans low⟩⟩

/-- The undivided physical family reduces to agreement of a single signed
doubling pair wherever one of four linear coordinates is integral. -/
theorem criterion {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {k v B c : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P B) :
    (P B↔P (9*B-1)) ↔ ∀ d : ℕ,
      (8*d=3*c+1 ∨ 16*d=9*c+2 ∨ 32*d=27*c+4 ∨ 512*d=243*c+20) →
        (P (16*d-5)↔P (32*d-5)) := by
  constructor
  · intro original d coord
    exact ((pair hp shallowAdaptiveTriplingWeight_compatible physical parent cv coord below).2).mp original
  · intro signed
    apply (TriplingLowerFirstFourSignedCoordinates.criterion hp physical parent cv below).mpr
    intro d coord
    exact (signed d coord).symm.trans
      (pair hp shallowAdaptiveTriplingWeight_compatible physical parent cv coord below).1

#print axioms fourth_lower
#print axioms pair
#print axioms criterion
end CollatzConjecture.TriplingLowerFirstFourSignedPairs
