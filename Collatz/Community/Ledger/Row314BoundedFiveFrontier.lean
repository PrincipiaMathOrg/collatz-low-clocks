import Collatz.Community.Ledger.Row314Whole60ReplayCriterion

namespace CollatzConjecture.Row314BoundedFiveFrontier

open Row314CommonRank (parent Below)
open Row314BatchPointed (weight Discounted)
open Row314OwnTwoLift (OwnOne)
open Row314Whole60ReplayCriterion (Active FiveExit OwnReturn)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeLowPairRank (Q)
open private root_price from Collatz.Community.Ledger.Row314Whole60ReplayCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

private theorem six_source_bound {b g : ℕ} (one : b%576=82)
    (first : Row314OwnGradeReplay.Boundary b g) (six : g%4608=946) :
    g<2^157*b := by
  rcases Row314OwnGradeBoundaryFacts.boundary_spec one first with small | small
  · have phase := small.1
    omega
  · exact small.2

private theorem five_source_bound {b g : ℕ} (one : b%576=82) (hit : FiveExit b g) :
    g<2^186*b := by
  obtain ⟨phase,direct | ⟨s,first,six,last⟩⟩ := hit
  · rcases Row314OwnGradeBoundaryFacts.boundary_spec one direct with small | impossible
    · exact small.2.trans_le (Nat.mul_le_mul_right b
        (by decide +kernel : (2:ℕ)^147 ≤ 2^186))
    · have other := impossible.1
      omega
  · calc
      g < 2^29*s := (Row314SixGradeReplay.boundary_spec six last).2
      _ ≤ 2^29*(2^157*b) :=
        Nat.mul_le_mul_left _ (six_source_bound one first six).le
      _ = 2^186*b := by rw [←Nat.mul_assoc,←pow_add]

/-- A sufficient proof for each actual companion-five address, retaining the
original terminals and the source parameter in every terminal certificate. -/
def BoundedFive (D : ℕ) : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
    ∀ j : ℕ, j%8=7 →
      (∀ d : ℕ, Row314CostedPointed.terminal j d → OwnOne d →
        d ≤ D*parent j → Q P d) → Q P (parent j)

/-- At the unmarked original buyer, any marked helper on these paths fits
the buyer's induction hypothesis, including when the five source is expensive. -/
theorem marked_affordable {h g d : ℕ} (active : Active h)
    (unmarked : ¬Discounted (parent h)) (exit : FiveExit (parent h) g)
    (size : d ≤ 2^172*g) (marked : Discounted d) : weight d < weight (parent h) := by
  classical
  have source := five_source_bound (Row314BatchPointed.only_height_one active.callback).1 exit
  have pos : 0 < parent h := by unfold parent; omega
  calc
    weight d = d := Row314CostlyTerminalLift.at_discount marked
    _ ≤ 2^172*g := size
    _ < 2^172*(2^186*parent h) := Nat.mul_lt_mul_of_pos_left source (Nat.two_pow_pos 172)
    _ = (2^172*2^186)*parent h := (Nat.mul_assoc _ _ _).symm
    _ < (Row314CostedPointed.K*2^30)*parent h :=
      Nat.mul_lt_mul_of_pos_right
        (by decide +kernel : (2:ℕ)^172*2^186 < Row314CostedPointed.K*2^30) pos
    _ = weight (parent h) := by rw [Nat.mul_assoc,root_price active.guard active.callback unmarked]

/-- The remaining obligations at the same Whole60 caller and the original
Batch pointed rank. The physical bound applies to the sufficient path. -/
def Remaining (D : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h : ℕ, Active h → Below weight P (parent h) →
    (Discounted (parent h) → Q P (parent h)) ∧
    (¬Discounted (parent h) →
      (∀ j d : ℕ, FiveExit (parent h) (parent j) →
        weight (parent h) ≤ weight (parent j) →
        Row314CostedPointed.terminal j d → OwnOne d → d ≤ D*parent j →
        weight (parent h) ≤ weight d → ¬Discounted d → Q P d) ∧
      (∀ d : ℕ, OwnReturn (parent h) d → ¬Discounted d → Shield d →
        parent h ≤ d → Q P d))

theorem open_steps_iff {D : ℕ} (replay : BoundedFive D) (fits : D ≤ 2^172) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining D ReachesOne := by
  constructor
  · intro solved h _ _
    have all := collatz_of_open_steps solved.1 solved.2
    have label (d : ℕ) (pos : 0 < d) : Q ReachesOne d :=
      iff_of_true (all d pos) (all (9*d-1) (by omega))
    constructor
    · intro _
      exact label (parent h) (by unfold parent; omega)
    · intro _
      constructor
      · intro j d exit high term one size price notMarked
        exact label d (by have phase := one.1; omega)
      · intro d returned notMarked inside growth
        exact label d (by have phase := returned.1; omega)
  · intro remainder
    apply Row314Whole60ReplayCriterion.open_steps_iff.mpr
    intro h active below
    obtain ⟨markedRoot,unmarkedRoot⟩ := remainder h active below
    refine ⟨markedRoot,?_⟩
    intro unmarked
    obtain ⟨unmarkedLeaf,returned⟩ := unmarkedRoot unmarked
    refine ⟨?_,?_⟩
    · intro g exit expensive
      have phase := exit.1
      have address : parent (g/288)=g := by unfold parent; omega
      have branch : (g/288)%8=7 := by omega
      have atFive : FiveExit (parent h) (parent (g/288)) := by simpa only [address] using exit
      have expensiveFive : weight (parent h) ≤ weight (parent (g/288)) := by
        simpa only [address] using expensive
      have paid : Q ReachesOne (parent (g/288)) := by
        apply replay ReachesOne invariant (g/288) branch
        intro d terminal one size
        by_cases cheap : weight d < weight (parent h)
        · exact below d (by have row := one.1; omega) (by have row := one.1; omega) cheap
        · have notMarked : ¬Discounted d := fun marked =>
            cheap (marked_affordable active unmarked atFive
              (size.trans (Nat.mul_le_mul_right _ fits)) marked)
          exact unmarkedLeaf (g/288) d atFive expensiveFive terminal one size
            (Nat.le_of_not_gt cheap) notMarked
      simpa only [address] using paid
    · intro d hit notMarked shield size
      exact returned d hit notMarked shield
        (by simpa [Row314Whole60ReplayCriterion.ReturnSize] using size)

#print axioms marked_affordable
#print axioms open_steps_iff
end CollatzConjecture.Row314BoundedFiveFrontier
