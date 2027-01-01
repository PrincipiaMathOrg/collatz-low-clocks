import Collatz.Community.Ledger.OneFamilyThirdOrdinarySources
import Collatz.Community.Ledger.Row314Owner60WholePayment

namespace CollatzConjecture.Row314BinarySection

open Function
open private run transport from Collatz.Community.Ledger.OneFamilyThirdOrdinarySources
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

abbrev buyer (t : ℕ) : ℕ := 82+576*t

/-- Append the fourteen binary digits 00100100011101 to the cofactor. -/
abbrev suffix (t : ℕ) : ℕ := 16384*t+2333

/-- The whole upper-arm label can be read on another input of the lower arm. -/
theorem upper_meeting (t : ℕ) :
    shortcutStep^[6] (9*buyer t-1) = shortcutStep^[20] (buyer (suffix t)) := by
  have upper : 9*buyer t-1=737+5184*t := by unfold buyer; omega
  have other : buyer (suffix t)=1343890+9437184*t := by unfold buyer suffix; omega
  rw [upper,other]
  exact (run 6 737 5184 935 6561 t (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (run 20 1343890 9437184 935 6561 t (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm

/-- At every physical height-one buyer, the original comparison is one
fixed binary section of the lower-arm labels. -/
theorem comparison_iff {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {b : ℕ} (phase : b%576=82) :
    ThreeLowPairRank.Q P b ↔ (P b ↔ P (buyer (suffix (b/576)))) := by
  have address : buyer (b/576)=b := by unfold buyer; omega
  have meet := upper_meeting (b/576)
  rw [address] at meet
  have upper := transport inv 6 (9*b-1)
  rw [meet] at upper
  have moved := upper.trans (transport inv 20 (buyer (suffix (b/576)))).symm
  change (P b ↔ P (9*b-1)) ↔ (P b ↔ P (buyer (suffix (b/576))))
  exact ⟨fun old => old.trans moved, fun new => new.trans moved.symm⟩

/-- All original Batch caller guards and the induction hypothesis retain
their original arguments. Only the requested label is expressed on the one tile. -/
theorem open_steps_iff_suffix : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ h : ℕ, Row314CommonRank.Guard h → Row314BatchPointed.Callback h →
      ¬Row314CommonRank.Paid Row314BatchPointed.weight h →
      ¬Row314BatchSeedCriterion.Covered h →
      (¬∃ u : ℕ,Row314CommonRank.parent h=
        3897238274136643644007641497808658+4158527794048706551609934865235968*u) →
      (¬∃ t : ℕ,Row314CommonRank.parent h=
        2225797782693413404164454470034+2406555436370779254403897491456*t) →
      Row314CommonRank.Below Row314BatchPointed.weight ReachesOne (Row314CommonRank.parent h) →
      (ReachesOne (Row314CommonRank.parent h) ↔
       ReachesOne (buyer (suffix (Row314CommonRank.parent h/576)))) := by
  apply Row314Owner60WholePayment.open_steps_iff_remaining.trans
  constructor
  · intro old h guard callback unpaid uncovered cutA cutB below
    exact (comparison_iff invariant (Row314BatchPointed.only_height_one callback).1).mp
      (old h guard callback unpaid uncovered cutA cutB below)
  · intro sectionLaw h guard callback unpaid uncovered cutA cutB below
    exact (comparison_iff invariant (Row314BatchPointed.only_height_one callback).1).mpr
      (sectionLaw h guard callback unpaid uncovered cutA cutB below)

#print axioms upper_meeting
#print axioms comparison_iff
#print axioms open_steps_iff_suffix
end CollatzConjecture.Row314BinarySection
