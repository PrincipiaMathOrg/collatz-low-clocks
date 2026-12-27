import Collatz.Community.Ledger.MixedBundleHeight
import Collatz.Community.Ledger.SeparateWalletStrict

namespace CollatzConjecture.HeightThreeSurvivors
open Function Finset TriplingNineStackedThree EvenCoverActualParent CommonRankParentTail
open SeparateWalletCriterion (passes arm_iff)
open MixedBundleHeight (grade parent limitV upperX)
open private reject from Collatz.Community.Ledger.SeparateWalletStrict

/-- A specified necessary helper in the full bounded even-index interval
is too expensive at every lower-arm clock in the finite search. -/
def blocked (B : ℕ) : Bool :=
  (List.range (max 768 B.log2+1)).all fun j =>
    let x:=shortcutStep^[j] B
    decide (10+288*x < 196609*x ∧ W B < W (10+288*x))

def exceptional (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun B => B%576=244 ∧ passes B=false ∧ blocked B=true

theorem wall (t i j : ℕ) (ok : 1+9*i ≤ limitV t) (clock : j ≤ max 768 (parent t i).log2) :
    let b:=parent t i
    let x:=shortcutStep^[j] b
    10+288*x < 196609*x ∧ W b < W (10+288*x) := by
  have row:=MixedBundleHeight.row t i
  have bot : Bottom (parent t i) := Or.inl (by omega)
  obtain ⟨floor,above,_⟩:=MixedBundleHeight.stubborn t i j ok clock
  have room:=floor.trans (Nat.mul_le_mul_right _ (by decide : (32:ℕ) ≤ 2^28))
  exact (EvenCoverStrictPrice.blocked_helper bot (by omega) room).2.2

theorem fails (t i : ℕ) (ok : 1+9*i ≤ limitV t) : passes (parent t i)=false ∧ blocked (parent t i)=true := by
  let b:=parent t i
  constructor
  · apply Bool.eq_false_iff.mpr
    intro hit
    rcases Bool.or_eq_true_iff.mp hit with old|both
    · have fail : EvenCoverParentDensity.Accepted b=false := by
        apply reject
        intro j bound
        obtain ⟨floor,above,noeq⟩:=MixedBundleHeight.stubborn t i j ok bound
        exact ⟨floor.trans (Nat.mul_le_mul_right _ (by decide +kernel : 32≤budget)),above,noeq⟩
      change EvenCoverParentDensity.Accepted b=true at old
      rw [fail] at old;contradiction
    obtain ⟨l,_⟩:=Bool.and_eq_true_iff.mp both
    obtain ⟨j,hj,px,pay⟩:=(arm_iff _ _).mp l
    obtain ⟨inside,wallPrice⟩:=wall t i j ok hj
    let x:=shortcutStep^[j] b
    have paid : W (10+288*x) < W b := by
      calc
        _ ≤ multiplier*(10+288*x) := EvenCoverActualParent.cap _
        _ < multiplier*(196609*x) := Nat.mul_lt_mul_of_pos_left inside (by decide)
        _ = cost*x := (Nat.mul_assoc multiplier 196609 x).symm
        _ ≤ _ := pay
    exact (Nat.not_lt_of_ge wallPrice.le) paid
  · apply List.all_eq_true.mpr
    intro j mem
    have bound:=List.mem_range.mp mem
    change j < max 768 (parent t i).log2+1 at bound
    exact decide_eq_true (wall t i j ok (by omega))

/-- At scale 2^(15k+7), at least ceil(2^(4k-2)/9) distinct actual
height-three parents survive their individual logarithmic scans. -/
theorem count (t : ℕ) : limitV t ≤ 9*(exceptional (upperX t)).card := by
  let n:=(limitV t+8)/9
  have inc : (range n).card ≤ (exceptional (upperX t)).card := by
    apply card_le_card_of_injOn (parent t) _ (MixedBundleHeight.injective t).injOn
    intro i mem
    have lim:=mem_range.mp mem
    have ok : 1+9*i ≤ limitV t := by dsimp [n] at lim;omega
    have pos:=MixedBundleHeight.positive t i
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,(MixedBundleHeight.within t i ok).1⟩,
      MixedBundleHeight.row t i,fails t i ok⟩
  rw [card_range] at inc
  dsimp [n] at inc
  omega

/-- An entire opposite progression in this very height is already paid
by the common clock 768 and therefore by the new independent test. -/
theorem paid (t : ℕ) (pos : 0<t) :
    let b:=244+288*(2^768*t)
    b%576=244 ∧ passes b=true := by
  dsimp only
  have eq : 288*((2:ℕ)^768*t)=576*(2^767*t) := by rw [show (768:ℕ)=767+1 by decide,pow_succ];ring
  refine ⟨by rw [eq];omega,?_⟩
  exact SeparateWalletCriterion.before (EvenCoverParentDensity.accepts_of (EvenCoverParentDensity.low224_progression t pos).2)

#print axioms wall
#print axioms fails
#print axioms count
#print axioms paid
end CollatzConjecture.HeightThreeSurvivors
