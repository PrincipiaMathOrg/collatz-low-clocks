import Collatz.Community.Ledger.HeightOneJacobiChargeSeries
import Collatz.Community.Ledger.Row314PhysicalDegreeFamilies
import Collatz.Community.Ledger.OneFamilyChainEndToEnd

namespace CollatzConjecture.Row314JacobiBuyerOriginal

open Row314PhysicalDegreeFamilies (buyer row first Reading)
open Row314BoardOriginalRemaining (Required Family Catalogued)
open Row314CrossedFloorBatchCriterion (Remaining weight)
open HeightOneJacobiChargeSeries (atCharge observed)

/-- At degree b read the actual coefficient at the charge belonging to row i.
The point has zero stride and singles out the vacuum coefficient. -/
def Detected (i : Fin 40) (b : ℕ) : Prop :=
  let z := PowerSeries.coeff b (atCharge (buyer (row i).start))
  if (row i).stride = 0 then z = 182
  else observed z (2^(row i).twos * 3^(row i).threes)

theorem vacuum (b r : ℕ) :
    PowerSeries.coeff b (atCharge r) = 182 ↔ b = r := by
  rw [HeightOneJacobiChargeSeries.actual_coeff, ← HeightOneBuyerCoefficient.selected_point b r]
  set pair := HeightOneBuyerCoefficient.readAt b r
  obtain ⟨A,C⟩ := pair
  constructor
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp at hr hi
    have a : A = 182 := by exact_mod_cast hr
    exact Prod.ext a hi
  · rintro h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    norm_num

theorem detected_iff_reading (i : Fin 40) (b : ℕ) : Detected i b ↔ Reading i b := by
  unfold Detected Reading
  dsimp only
  split
  · rw [vacuum, HeightOneBuyerCoefficient.selected_point]
  · exact HeightOneJacobiChargeSeries.observed_iff _ _ _

theorem address (i : Fin 40) (u : ℕ) :
    Detected i (82+576*u) ↔ ∃ t, u=(row i).start+(row i).stride*t :=
  (detected_iff_reading i _).trans (Row314PhysicalDegreeFamilies.reading_iff i u)

theorem unique (u : ℕ) : ∃! i : Fin 40, Detected i (82+576*u) := by
  obtain ⟨i,h,only⟩ := Row314PhysicalDegreeFamilies.unique_reading u
  exact ⟨i,(detected_iff_reading _ _).mpr h,fun j hj => only j ((detected_iff_reading _ _).mp hj)⟩

def Obligation (P : ℕ → Prop) (i : Fin 40) : Prop :=
  ∀ u : ℕ, Detected i (82+576*u) → Required P u

private theorem obligation_iff (P : ℕ → Prop) (i : Fin 40) :
    Obligation P i ↔ Row314PhysicalDegreeFamilies.Duty P i :=
  ⟨fun f u r => f u ((detected_iff_reading _ _).mpr r),fun f u r => f u ((detected_iff_reading _ _).mp r)⟩

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔ ∀ i : Fin 40, Obligation P i := by
  rw [Row314PhysicalDegreeFamilies.remaining_iff inv]
  exact ⟨fun f i => (obligation_iff _ _).mpr (f i),fun f i => (obligation_iff _ _).mp (f i)⟩

theorem nineteen_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (catalogue : ∀ i : Fin 34, Catalogued i → Family P i) :
    Remaining P ↔ ∀ i : Fin 34, ¬Catalogued i → Obligation P (first i) := by
  rw [Row314PhysicalDegreeFamilies.nineteen_iff inv catalogue]
  exact ⟨fun f i h => (obligation_iff _ _).mpr (f i h),
    fun f i h => (obligation_iff _ _).mp (f i h)⟩

theorem reachesOne_iff : Remaining ReachesOne ↔ ∀ i : Fin 40, Obligation ReachesOne i :=
  remaining_iff OneFamilyChainEndToEnd.reachesOne_shortcut_invariant

theorem reachesOne_nineteen (catalogue : ∀ i : Fin 34, Catalogued i → Family ReachesOne i) :
    Remaining ReachesOne ↔ ∀ i : Fin 34, ¬Catalogued i → Obligation ReachesOne (first i) :=
  nineteen_iff OneFamilyChainEndToEnd.reachesOne_shortcut_invariant catalogue

/-- The original second neighbour, with its original n=2+9j parameter. -/
def second (j : ℕ) := 10224495779+12230590464*(5+3*(2+9*j))

theorem second_buyer (j : ℕ) :
    buyer (second j) = Row314NeighbourSources.axis (5+3*(2+9*j)) := by
  change 82+576*(10224495779+12230590464*(5+3*(2+9*j))) =
    5889309568786+7044820107264*(5+3*(2+9*j))
  ring

/-- Board index 37 is T7.2. Its exact coefficient selects the whole named
family, and the incoming original wallet purchases the two original labels. -/
theorem second_two_mod_nine {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    Detected 37 (buyer (second j)) ∧
    (Row314CommonRank.Below weight P (buyer (second j)) →
      (P (buyer (second j)) ↔ P (9*buyer (second j)-1))) := by
  constructor
  · apply (address 37 _).mpr
    refine ⟨3+9*j,?_⟩
    change 10224495779+12230590464*(5+3*(2+9*j))=34685676707+36691771392*(3+9*j)
    ring
  · apply Row314Axis40OriginalSliceSupport.pay _ inv
    change (82+576*(10224495779+12230590464*(5+3*(2+9*j)))) % 2348273369088 = 1192762830610
    omega

end CollatzConjecture.Row314JacobiBuyerOriginal
