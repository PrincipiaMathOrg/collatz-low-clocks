import Collatz.Community.Ledger.Row314Raw53Original6696
import Collatz.Community.Ledger.Row314AffineWordReplay

/-!
# The two original heads of the odd runs 33 to 65 at the row clock

For every guard of `Row314Raw53Original6696.guards` with odd run number `ℓ ≥ 33` the stride is
`2 ^ (ℓ - 12)`, and after `ℓ + 12 = 24 + w` original shortcut steps the source `val source s` and its
companion `9 * val source s - 1` on `s = raw g.nativeRow j` are `X` and `81 * X - 283`, where
`X = x + m * j` with `(ℓ, x, m)` in the literal list `roots`.

With `Row314RawSourceUniversal.selected` this gives the returns below every such row from one table.
-/

namespace CollatzConjecture.Row314RawSourceOddRoots

open Row314AffineWordReplay (run sound)
open Row314DirectAffineCoupons (Form val)
open Row314RegisteredCarryCharts (source)
open Row314Raw53NativePhases (Row raw)
open Row314Raw53Original6696 (Guard guards)
set_option maxRecDepth 50000

/-- Run number, constant and slope of the lower head at the row clock. -/
def roots : List (ℕ × ℕ × ℕ) := [
  (33,494425788078284,617673396283947),
  (35,602446864665194,1853020188851841),
  (37,5316013144234979,5559060566555523),
  (39,1902362145717914,16677181699666569),
  (41,45204373570913180,50031545098999707),
  (43,52665109590309776,150094635296999121),
  (45,208355296901856344,450283905890997363),
  (47,325122937385516270,1350851717672992089),
  (49,3789827961930741437,4052555153018976267),
  (51,7401495518594404379,12157665459056928801),
  (53,28346744374677544787,36472996377170786403),
  (55,7582684639569113690,109418989131512359209),
  (57,292911859949896778192,328256967394537077627),
  (59,342780257735373987755,984770902183611232881),
  (61,2103530634895801552469,2954312706550833698643),
  (63,4901249771041539075326,8862938119652501095929),
  (65,352335533411466395522,26588814358957503287787)
]

/-- The finite conditions tying one guard to one root. -/
def Root (g : Guard) (x m : ℕ) : Prop :=
  g.nativeRow.2.2 = 2 ^ (g.nativeRow.1 - 12) ∧ 283 ≤ 81 * x ∧ 1 ≤ 9 * val source g.nativeRow.2.1 ∧
    run (g.nativeRow.1 + 12) (val source g.nativeRow.2.1) (source.2 * g.nativeRow.2.2) = some (x, m) ∧
    run (g.nativeRow.1 + 12) (9 * val source g.nativeRow.2.1 - 1) (9 * (source.2 * g.nativeRow.2.2)) =
      some (81 * x - 283, 81 * m)

instance (g : Guard) (x m : ℕ) : Decidable (Root g x m) := by unfold Root; infer_instance

/-- An odd run from 33 on has a listed root. -/
def Good (g : Guard) : Prop :=
  g.nativeRow.1 % 2 = 1 → 33 ≤ g.nativeRow.1 → ∃ q ∈ roots, q.1 = g.nativeRow.1 ∧ Root g q.2.1 q.2.2

instance (g : Guard) : Decidable (Good g) := by unfold Good; infer_instance

theorem roots_length : roots.length = 17 := rfl

theorem table : ∀ g ∈ guards, Good g := by decide +kernel

/-- Both original heads of every odd run from 33 to 65, at clock `24 + w = run + 12`. -/
theorem odd_roots (g : Guard) (hg : g ∈ guards) (odd : g.nativeRow.1 % 2 = 1)
    (large : 33 ≤ g.nativeRow.1) :
    ∃ x m, (g.nativeRow.1, x, m) ∈ roots ∧ g.nativeRow.2.2 = 2 ^ (g.nativeRow.1 - 12) ∧ ∀ j,
      shortcutStep^[g.nativeRow.1 + 12] (val source (raw g.nativeRow j)) = x + m * j ∧
      283 ≤ 81 * (x + m * j) ∧
      shortcutStep^[g.nativeRow.1 + 12] (9 * val source (raw g.nativeRow j) - 1) =
        81 * (x + m * j) - 283 := by
  obtain ⟨q, member, same, power, positive, sourcePositive, low, up⟩ := table g hg odd large
  refine ⟨q.2.1, q.2.2, ?_, power, ?_⟩
  · rw [← same]
    exact member
  · intro j
    have lowRun := sound _ _ _ _ _ low j
    have upRun := sound _ _ _ _ _ up j
    have point : val source (raw g.nativeRow j) =
        val source g.nativeRow.2.1 + source.2 * g.nativeRow.2.2 * j := by
      unfold raw val
      ring
    have upperPoint : 9 * val source (raw g.nativeRow j) - 1 =
        9 * val source g.nativeRow.2.1 - 1 + 9 * (source.2 * g.nativeRow.2.2) * j := by
      rw [point]
      have spread : 9 * (val source g.nativeRow.2.1 + source.2 * g.nativeRow.2.2 * j) =
          9 * val source g.nativeRow.2.1 + 9 * (source.2 * g.nativeRow.2.2) * j := by ring
      rw [spread]
      exact Nat.sub_add_comm sourcePositive
    have image : 81 * q.2.1 - 283 + 81 * q.2.2 * j = 81 * (q.2.1 + q.2.2 * j) - 283 := by
      have spread : 81 * (q.2.1 + q.2.2 * j) = 81 * q.2.1 + 81 * q.2.2 * j := by ring
      rw [spread]
      exact (Nat.sub_add_comm positive).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [point]
      exact lowRun
    · exact Nat.le_trans positive (Nat.mul_le_mul_left 81 (Nat.le_add_right _ _))
    · rw [upperPoint, upRun, image]

/-- Run 39 written out with literals: 51 steps, both heads. -/
theorem control39 (j : ℕ) :
    shortcutStep^[51] (273737926450 + 990677827584 * (15310184 + 134217728 * j)) =
      1902362145717914 + 16677181699666569 * j ∧
    shortcutStep^[51] (9 * (273737926450 + 990677827584 * (15310184 + 134217728 * j)) - 1) =
      81 * (1902362145717914 + 16677181699666569 * j) - 283 := by
  have first := sound 51 15167460098769241906 132966527198300209152 1902362145717914 16677181699666569
    (by decide +kernel) j
  have second := sound 51 136507140888923177153 1196698744784701882368 154091333803150751 1350851717672992089
    (by decide +kernel) j
  have lowPoint : 273737926450 + 990677827584 * (15310184 + 134217728 * j) =
      15167460098769241906 + 132966527198300209152 * j := by omega
  have upPoint : 9 * (273737926450 + 990677827584 * (15310184 + 134217728 * j)) - 1 =
      136507140888923177153 + 1196698744784701882368 * j := by omega
  have image : 81 * (1902362145717914 + 16677181699666569 * j) - 283 =
      154091333803150751 + 1350851717672992089 * j := by omega
  rw [upPoint, lowPoint, image]
  exact ⟨first, second⟩

/-- The same run with the upper head altered by one is rejected by the replay. -/
theorem control39_altered_fails :
    run 51 136507140888923177153 1196698744784701882368 ≠ some (154091333803150751 + 1, 1350851717672992089) := by decide +kernel

#print axioms odd_roots
#print axioms table
#print axioms control39
#print axioms control39_altered_fails
#print axioms roots_length

end CollatzConjecture.Row314RawSourceOddRoots
