import Collatz.Community.Ledger.Row314ShieldFloor
import Collatz.Community.Ledger.Original54Crossed

namespace CollatzConjecture.Row314ShieldFloorOutsideChart
open ThreeLowPairRank (Q)
open Row314CommonRank (Paid)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314ShieldFloor (Kept' joint Remaining')
open Row314TariffBottom (parent Tight Goal)

/-- Sources whose parent lies on the paid crossed chart, cells 13..35. -/
def OnChart (h : ℕ) : Prop :=
  ∃ (v : Fin 36) (q : ℕ), 13 ≤ v.val ∧ parent h = Original54Crossed.B v q

/-- `Remaining' L P` with only `¬OnChart h` inserted into its antecedents:
Tight, `h%32768≠20871`, `¬Six`, `¬Paid (joint L)` and `¬Checked` verbatim. -/
def Outside (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Tight Shield Kept' h → ¬OnChart h → h % 32768 ≠ 20871 →
    ¬Row314CompSixCuts.Six h → ¬Paid (joint L) h → ¬Checked h → Goal (joint L) P h

/-- The expanded chart premise, i.e. `Row314BinaryJoint.Ask P L (fun _ => True)`
before that name is public: every on-chart Kept' source pays at the joint price. -/
def ChartAsk (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ (v : Fin 36) (q : ℕ), 13 ≤ v.val → Kept' (Original54Crossed.B v q) →
    TriplingAgreementBelowWith (joint L) P (Original54Crossed.B v q) →
    Q P (Original54Crossed.B v q)

/-- Conditional on the chart premise, the ShieldFloor obligation is exactly its
restriction to sources outside the paid crossed chart, at the same joint price.
On-chart sources cannot take the even Shield Tight branch: cells 13..35 have
`B % 2304 = 2098` (`Original54Crossed.rows`), forcing `h % 8 = 7`, so only the
Kept' branch occurs and the premise applies verbatim. -/
theorem remaining'_iff_outside (L : ℕ) (P : ℕ → Prop) (ask : ChartAsk L P) :
    Remaining' L P ↔ Outside L P := by
  constructor
  · intro rem h tight _ sp six paid checked
    exact rem h tight sp six paid checked
  · intro out h tight sp six paid checked below
    by_cases on : OnChart h
    · obtain ⟨v, q, hv, eq⟩ := on
      have rows := (Original54Crossed.rows v q).1
      rcases rows with ⟨_, lo⟩ | ⟨mod, _⟩
      · omega
      · rcases tight with ⟨even, _⟩ | ⟨_, kept⟩
        · have hmod : (82 + 288 * h) % 2304 = 2098 := by
            have := congrArg (· % 2304) eq
            rwa [mod] at this
          omega
        · rw [eq] at kept below ⊢
          exact ask v q hv kept below
    · exact out h tight on sp six paid checked below

/-- The two open steps, on the ShieldFloor rank, conditional on the expanded
chart premise at `ReachesOne`, are exactly the outside-chart obligation. -/
theorem open_steps_iff_outside {L : ℕ} (big : 2 ^ 77 < L)
    (ask : ChartAsk L ReachesOne) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Outside L ReachesOne :=
  (Row314ShieldFloor.open_steps_iff_remaining' big).trans
    (remaining'_iff_outside L ReachesOne ask)

#print axioms remaining'_iff_outside
#print axioms open_steps_iff_outside
end CollatzConjecture.Row314ShieldFloorOutsideChart
