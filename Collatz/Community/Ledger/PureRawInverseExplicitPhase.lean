import Collatz.Community.Ledger.PureRawInversePhase

namespace CollatzConjecture.PureRawInverseExplicitPhase
open Function TriplingNineStackedThree
open PureRawInverseComposition PureRawInversePhase PureTernaryGradePhase PurePumpPhaseGeneral
open private callerShape from Collatz.Community.Ledger.PureDyadicBetweenGrades24
open private rowPriceOne rowPriceSix from Collatz.Community.Ledger.PureRawInversePhase

set_option maxHeartbeats 13000000
set_option maxRecDepth 16000

/-- Pin the canonical start of a raw inverse progression by its full
ternary phase, rather than only by a coarse grade residue. -/
theorem wordsOnPhase (bs : List Block) (t₀ : ℕ)
    (firstBound : t₀ < scale bs) (enough : 2 ≤ weightPower bs)
    (dyadic : 64 ∣ deficit bs+244*scale bs)
    (phase : Nat.ModEq (9*scale bs) ((2:ℕ)^(812+totalClock bs+66*t₀)) (deficit bs+244*scale bs))
    (bound : deficit bs+244*scale bs ≤ 2^(812+totalClock bs)) :
    ∀ v : ℕ, ∃ C : ℕ, C%576=244 ∧
      scale bs*C+deficit bs=2^(812+66*(t₀+scale bs*v)+totalClock bs) := by
  let base := 812+totalClock bs
  have div : 9 ∣ scale bs := by
    change (3:ℕ)^2 ∣ 3^weightPower bs
    exact Nat.pow_dvd_pow 3 enough
  have phaseNine := phase.of_dvd (dvd_mul_right 9 (scale bs))
  have removeRow : Nat.ModEq 9 (deficit bs+244*scale bs) (deficit bs) := by
    change (deficit bs+244*scale bs)%9=deficit bs%9
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (div.mul_left 244),Nat.add_zero,Nat.mod_mod]
  have coarsePhase : Nat.ModEq (9*3^0) ((2:ℕ)^(base+66*t₀)) (deficit bs) := by
    simpa only [pow_zero,Nat.mul_one] using phaseNine.trans removeRow
  have fits (t : ℕ) (_ : 0≤t) : deficit bs+244*scale bs≤2^(base+66*t) :=
    bound.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  obtain ⟨first,small,all⟩ := rowAlongCoarse base (weightPower bs) (deficit bs) 0 t₀ 0
    (by dsimp [base]; omega) (by simpa only [Nat.zero_add] using enough) dyadic coarsePhase fits
  have start := all 0
  simp only [Nat.add_zero,Nat.mul_zero] at start
  obtain ⟨C,_,row,raw⟩ := start
  have exactPhase : Nat.ModEq (9*scale bs) ((2:ℕ)^(base+66*first)) (deficit bs+244*scale bs) := by
    let q := C/576
    have split : 244+576*q=C := by
      have h := Nat.mod_add_div C 576
      rw [row] at h
      exact h
    change ((2:ℕ)^(base+66*first))%(9*scale bs)=(deficit bs+244*scale bs)%(9*scale bs)
    rw [←raw,show scale bs*C+deficit bs=(deficit bs+244*scale bs)+(9*scale bs)*(64*q) by rw [←split]; ring]
    rw [Nat.add_mul_mod_self_left]
  have same := preserves base (weightPower bs) first t₀ (exactPhase.trans phase.symm)
  change first%scale bs=t₀%scale bs at same
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt firstBound] at same
  subst first
  intro v
  have atV := all v
  simp only [Nat.zero_add] at atV
  obtain ⟨D,_,rowD,eqD⟩ := atV
  refine ⟨D,rowD,?_⟩
  simpa only [show base+66*(t₀+scale bs*v)=812+66*(t₀+scale bs*v)+totalClock bs by dsimp [base]; omega]
    using eqD

theorem purchases (bs : List Block) (cert : ∀ b ∈ bs, Valid b) (t₀ K : ℕ)
    (firstBound : t₀ < scale bs) (enough : 2 ≤ weightPower bs)
    (dyadic : 64 ∣ deficit bs+244*scale bs)
    (phase : Nat.ModEq (9*scale bs) ((2:ℕ)^(812+totalClock bs+66*t₀)) (deficit bs+244*scale bs))
    (bound : deficit bs+244*scale bs ≤ 2^(812+totalClock bs))
    (positive : 1≤K) (slope : K * 2 ^ totalClock bs ≤ scale bs)
    (offset : 12*2^totalClock bs<deficit bs) :
    ∀ v : ℕ, ∃ C : ℕ,
      let t := t₀+scale bs*v
      let B := 2^(812+66*t)-12
      C%576=244 ∧ K*C<B ∧ Paired (totalClock bs) C B ∧
        ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
          (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
          (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  intro v
  obtain ⟨C,row,normalized⟩ := wordsOnPhase bs t₀ firstBound enough dyadic phase bound v
  let t := t₀+scale bs*v
  let B : ℕ := 2^(812+66*t)-12
  change scale bs*C+deficit bs=2^(812+66*t+totalClock bs) at normalized
  have contacts := wordContact bs cert t C normalized
  have large : (12:ℕ)≤2^(812+66*t) :=
    (show (12:ℕ)≤2^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have base : B+12=2^(812+66*t) := Nat.sub_add_cancel large
  let A : ℕ := 2^totalClock bs
  have scaled : A*(K*C)+12*A < A*B+12*A := calc
    _ = (K*A)*C+12*A := by ring
    _ ≤ scale bs*C+12*A := Nat.add_le_add_right (Nat.mul_le_mul_right C slope) _
    _ < scale bs*C+deficit bs := Nat.add_lt_add_left offset _
    _ = _ := by rw [normalized,pow_add,←base]; unfold A; ring
  have size : K*C<B := by
    have less : A*(K*C)<A*B := by omega
    by_contra! lower
    exact (not_le_of_gt less) (Nat.mul_le_mul_left A lower)
  refine ⟨C,row,size,contacts,?_⟩
  intro P inv
  have smaller : C<B :=
    (show C≤K*C from by simpa using Nat.mul_le_mul_right C positive).trans_lt size
  have donorPos : 0<C := by omega
  have unit : C%9=1 := by
    have rem := Nat.mod_mod_of_dvd C (by decide : 9∣576)
    rw [row] at rem
    simpa using rem.symm
  have parentRow : B%576=244 := by
    have parent := MixedBundleHeight.row t 0
    rw [callerShape t 0] at parent
    simpa [B] using parent
  constructor
  · intro below
    apply transport inv contacts
    apply below C donorPos unit
    rw [rowPriceOne C row,rowPriceOne B parentRow]
    exact Nat.mul_lt_mul_of_pos_left smaller (by decide)
  · intro below
    apply transport inv contacts
    apply below C donorPos unit
    rw [rowPriceSix C row,rowPriceSix B parentRow]
    exact Nat.mul_lt_mul_of_pos_left smaller (by decide)

#print axioms wordsOnPhase
#print axioms purchases
end CollatzConjecture.PureRawInverseExplicitPhase
