import Collatz.Community.Ledger.GapSixMixedReturns

/-! The ordered return has an admitted light gate whose two six-step
iterates are the two terminal labels in opposite order. -/
namespace CollatzConjecture.GapSixMixedReturns
open Function

theorem itinerarySite {k y x : ℕ} (it : Itinerary k y x) :
    x≤y ∧ (y%9=2 → x%9=2) := by
  induction it with
  | stop => simp
  | step h _ ih =>
    refine ⟨ih.1.trans (returnDecreases h).2.1.le,?_⟩
    intro _
    apply ih.2
    cases h <;> omega

private theorem atSix {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (n : ℕ) : P n ↔ P (shortcutStep^[6] n) := by
  suffices ∀ k,P n ↔ P (shortcutStep^[k] n) from this 6
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply'];exact ih.trans (hp _)

theorem orderedGate {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {B : ℕ} (t : ℕ)
    (trit : (897+8192*t)%9=2) (cheap : 190+1728*t<B)
    (below : TriplingAgreementBelowWith W P B) :
    P (722+6561*t) ↔ P (722+6561*t+6) := by
  let c:=190+1728*t
  have mod81 : c%81=55 := by dsimp [c];omega
  have even : c%4=2 := by dsimp [c];omega
  have plain : extendedTriplingWeight c=c := by
    simp only [extendedTriplingWeight];split_ifs <;> omega
  have raw:=hw.2.2 c plain (Or.inl (by omega)) (by omega)
  have rank: B≤W B := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have g:=below c (by dsimp [c];omega) (by omega) (lt_of_le_of_lt raw (lt_of_lt_of_le cheap rank))
  have a:=atSix hp c
  have b:=atSix hp (9*c-1)
  have ca : c=190+2^6*(27*t) := by dsimp [c];omega
  have cb : 9*c-1=1709+2^6*(243*t) := by dsimp [c];omega
  rw [ca,shortcutIterate_add_pow,show shortcutStep^[6] 190=728 by decide,
    show shortcutSlope 6 190=243 by decide] at a
  rw [cb,shortcutIterate_add_pow,show shortcutStep^[6] 1709=722 by decide,
    show shortcutSlope 6 1709=27 by decide] at b
  rw [←ca] at a
  rw [←cb] at b
  rw [show 728+243*(27*t)=722+6561*t+6 by omega] at a
  rw [show 722+27*(243*t)=722+6561*t by omega] at b
  exact b.symm.trans (g.symm.trans a)

private theorem threeSteps {k y z : ℕ} (it : Itinerary k y z) (hk : 3≤k) :
    17576*(z+6)≤9261*(y+6) := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le hk
  have v:=(itineraryEstimate it).1
  rw [pow_add,pow_add] at v
  have rel : 21^n*(17576*(z+6))≤21^n*(9261*(y+6)) := calc
    _ ≤ 26^n*(17576*(z+6)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 21≤26) _)
    _ = 26^3*26^n*(z+6) := by ring
    _ ≤ 21^3*21^n*(y+6) := v
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left rel (by positivity)

/-- All ordered terminal cofactors are covered at once when the initial
parent has the stated slack. Under the weaker common bound, three
previous returns suffice, regardless of their order. -/
theorem fundedOrderedTerminal {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {B y k : ℕ} (t : ℕ)
    (it : Itinerary k y (897+8192*t)) (orig : y%9=2) (budget : y<8*B)
    (margin : 4*y<9*B ∨ 3≤k) (below : TriplingAgreementBelowWith W P B) : P y ↔ P (y+6) := by
  obtain ⟨small,transTrit⟩:=itinerarySite it
  have price : 190+1728*t<B := by
    rcases margin with h|h
    · omega
    · have :=threeSteps it h
      omega
  apply (itineraryComparison hp it).mpr
  exact (returnComparison hp (.three t)).mpr (orderedGate hp hw t (transTrit orig) price below)

#print axioms orderedGate
#print axioms fundedOrderedTerminal
end CollatzConjecture.GapSixMixedReturns
