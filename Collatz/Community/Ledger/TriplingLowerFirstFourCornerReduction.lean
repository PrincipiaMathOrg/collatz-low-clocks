import Collatz.Community.Ledger.TriplingLowerFirstFourSignedPairs
import Collatz.Community.Ledger.TriplingLowerFirstSynchronizedGapFive

namespace CollatzConjecture.TriplingLowerFirstFourCornerReduction
open TriplingAffineRoute TriplingLowerFirstSynchronizedGapFive
open TriplingOriginalBudgetIntervalRoute

private abbrev offset := 31916032
private abbrev stride := 143327232

private theorem pay {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {B a s n : ℕ} (word : List ℕ)
    (path : checkBudgetRoute a s 12 38 word=true) (budget : 12*(a+s*n)≤W B)
    (below : TriplingAgreementBelowWith W P B) : P (a+s*n)↔P 1 := by
  obtain ⟨y,pos,price,path⟩:=interval_route_sound_of_budget hp hw path n budget below
  exact path.trans (TriplingInitialInterval38.initial_interval hp hw below pos (price.trans_le budget))

/-- On the fourth physical coordinate, original-budget gates pay the two
lower sites as soon as sixteen factors of two divide the coordinate. -/
theorem fourth {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {v B d : ℕ}
    (parent : 2048*(2^40*v)=81*B+509) (axis : 262144*d=3^36*v+18745)
    (deep : 65536∣d) (below : TriplingAgreementBelowWith W P B) :
    (P (4*d-5)↔P 1) ∧ (P (4*d-10)↔P 1) := by
  have tern : d ≡ offset [MOD 2187] := by
    apply Nat.ModEq.cancel_left_of_coprime (c:=262144) (by decide)
    change (262144*d)%2187=_
    rw [axis,show 3^36*v=2187*(3^29*v) by ring,Nat.add_mod,Nat.mul_mod]
    norm_num
  have bin : d ≡ offset [MOD 65536] := by
    change d%65536=0
    exact Nat.mod_eq_zero_of_dvd deep
  have both:= (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 65536 2187)).mp ⟨bin,tern⟩
  change d%stride=offset at both
  let n:=d/stride
  have ray : d=offset+stride*n := by rw [←both];exact (Nat.mod_add_div _ _).symm
  have pos : 0<v := by clear * -parent;by_contra! hz;rw [show v=0 by omega] at parent;omega
  have price : 48*d<B := by linarith only [parent,axis,Nat.succ_le_of_lt pos]
  have cap : 48*d≤W B := price.le.trans ((extendedTriplingWeight_ge _).trans (hw.1 _))
  dsimp only [offset,stride] at ray
  have ha : 4*d-5=127664123+573308928*n := by clear * -ray;omega
  have hb : 4*d-10=127664118+573308928*n := by clear * -ray;omega
  rw [ha,hb]
  exact ⟨pay hp hw [2,2,1,2,0,0,3,3,3,3,0,5] (by decide +kernel)
    (by clear * -ray cap;omega) below,
    pay hp hw [1,2,0,4,2,1,2,1,2,1,2,2,1,2,1,1,1,2,1,1,1] (by decide +kernel)
    (by clear * -ray cap;omega) below⟩

/-- On all four physical charts and at every sufficiently large height, three
of the four sites share the label of one. Paying the fourth is equivalent to
the original parent comparison. -/
theorem reduction {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d h w : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35)
    (row : 8*d=3*c+1 ∨ 16*d=9*c+2 ∨ 32*d=27*c+4 ∨ 512*d=243*c+20)
    (fac : d=2^h*w) (odd : Odd w) (deep : 65536∣d)
    (below : TriplingAgreementBelowWith W P B) :
    (P (base h w-5)↔P 1) ∧ (P (base h w-10)↔P 1) ∧ (P (9*base h w-10)↔P 1) ∧
    ((P B↔P (9*B-1))↔(P (9*base h w-5)↔P 1)) := by
  rcases or_assoc.symm.mp (or_assoc.symm.mp row) with prior|four
  · exact paidLowerPair hp hw physical parent cv (or_assoc.mp prior) fac odd deep below
  · have axis : 262144*d=3^36*v+18745 := by linarith only [cv,four]
    obtain ⟨lo,hi⟩:=fourth hp hw parent axis deep below
    obtain ⟨a,b,s,t⟩:=transport hp fac odd.pos
    obtain ⟨low,orig⟩:=TriplingLowerFirstFourSignedPairs.pair hp hw physical parent cv
      (Or.inr (Or.inr (Or.inr four))) below
    refine ⟨a.symm.trans lo,b.symm.trans hi,s.symm.trans low,?_⟩
    exact orig.trans ⟨fun p=>t.symm.trans (p.symm.trans low),fun p=>low.trans (t.trans p).symm⟩

#print axioms fourth
#print axioms reduction
end CollatzConjecture.TriplingLowerFirstFourCornerReduction
