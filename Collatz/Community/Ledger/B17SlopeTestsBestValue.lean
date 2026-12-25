import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsBestDepth

/-!
# B17 slope tests: the computed best value

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and the traversal definitions in n-7ec91daf1c (backward tree
depth `≤ 10`; candidate ratio
`max (393218 * u / B, 393218 * v / N)`; `c1 ≤ 3` iff
`best < 4`).

The previous slices packaged `best < 4` existentially
(`BestLtFour`: some visited node of depth `≤ 10` has ratio
`< 4`).  This slice defines the computed value itself:
`VisitedRatios` is the set of node ratios of visited nodes of
depth `≤ 10`, it is finite (the root is one node and every
positive-depth visited node satisfies both prune
inequalities, bounding both coordinates) and nonempty (the
root), and `bestValue` is its minimum.  The minimum is
attained at a visited node, is at most the root ratio, is
nonnegative, and `BestLtFour` holds exactly when
`bestValue < 4`.  Hence, under the arm hypotheses, slope
certification through `J ≤ min (48, 11 + S)` is exactly
`bestValue < 4` at some clock `≤ J`, for both arms, with an
earliest such clock.

Remaining open: identification of `bestValue` with the
traversal program's visit order / computed `best` value
(`c1 ≤ 3`) and the MarkedRows i=16 composition.
-/

namespace B17SlopeTests

/-- The set of node ratios of visited nodes of depth `≤ 10`
at clock `j`. -/
def VisitedRatios (e a r S j : ℕ) : Set ℚ :=
  {q | ∃ u v d, d ≤ 10 ∧ VisitedNode e a r S j u v d ∧
    q = NodeRatio r S u v}

/-- The root ratio is a visited ratio. -/
theorem root_mem_visitedRatios (e a r S j : ℕ) :
    NodeRatio r S (fwd a j) (pairWidth e a S j) ∈
      VisitedRatios e a r S j :=
  ⟨fwd a j, pairWidth e a S j, 0, by norm_num,
    root_visitedNode e a r S j, rfl⟩

/-- The visited ratios form a finite set: the root is a
single node, and every positive-depth visited node satisfies
both prune inequalities, bounding both coordinates. -/
theorem visitedRatios_finite (e a r S j : ℕ) :
    (VisitedRatios e a r S j).Finite := by
  refine Set.Finite.subset
    (s := ↑(((Finset.range (max (fwd a j) (4 * baseB r) + 1) ×ˢ
      Finset.range
        (max (pairWidth e a S j) (4 * widthN S) + 1)) ×ˢ
      Finset.range 11).image
        (fun p => NodeRatio r S p.1.1 p.1.2)))
    (Finset.finite_toSet _) ?_
  intro q hq
  obtain ⟨u, v, d, hd, hvisited, rfl⟩ := hq
  have hu : u ≤ max (fwd a j) (4 * baseB r) := by
    by_cases hd0 : d = 0
    · subst hd0
      obtain ⟨fs, hlen, hpath⟩ := hvisited
      cases fs with
      | nil =>
          cases hpath
          exact le_max_left _ _
      | cons f fs =>
          simp at hlen
    · have hprune := visitedNode_prune_of_pos hvisited
        (Nat.pos_of_ne_zero hd0)
      refine le_max_of_le_right ?_
      calc u ≤ 393218 * u :=
            Nat.le_mul_of_pos_left u (by norm_num)
        _ ≤ 4 * baseB r := hprune.1
  have hv : v ≤ max (pairWidth e a S j) (4 * widthN S) := by
    by_cases hd0 : d = 0
    · subst hd0
      obtain ⟨fs, hlen, hpath⟩ := hvisited
      cases fs with
      | nil =>
          cases hpath
          exact le_max_left _ _
      | cons f fs =>
          simp at hlen
    · have hprune := visitedNode_prune_of_pos hvisited
        (Nat.pos_of_ne_zero hd0)
      refine le_max_of_le_right ?_
      calc v ≤ 393218 * v :=
            Nat.le_mul_of_pos_left v (by norm_num)
        _ ≤ 4 * widthN S := hprune.2
  refine Finset.mem_coe.mpr ?_
  refine Finset.mem_image.mpr
    ⟨((u, v), d), ?_, rfl⟩
  simp only [Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- The visited ratios are nonempty (the root). -/
theorem visitedRatios_nonempty (e a r S j : ℕ) :
    (VisitedRatios e a r S j).Nonempty :=
  ⟨_, root_mem_visitedRatios e a r S j⟩

/-- The computed best value at clock `j`: the minimum node
ratio over visited nodes of depth `≤ 10`. -/
noncomputable def bestValue (e a r S j : ℕ) : ℚ :=
  (visitedRatios_finite e a r S j).toFinset.min'
    ⟨NodeRatio r S (fwd a j) (pairWidth e a S j),
      (visitedRatios_finite e a r S j).mem_toFinset.mpr
        (root_mem_visitedRatios e a r S j)⟩

/-- The best value is itself a visited ratio. -/
theorem bestValue_mem (e a r S j : ℕ) :
    bestValue e a r S j ∈ VisitedRatios e a r S j :=
  (visitedRatios_finite e a r S j).mem_toFinset.mp
    (Finset.min'_mem _ _)

/-- The best value is at most every visited ratio. -/
theorem bestValue_le {e a r S j : ℕ} {q : ℚ}
    (hq : q ∈ VisitedRatios e a r S j) :
    bestValue e a r S j ≤ q :=
  Finset.min'_le _ _
    ((visitedRatios_finite e a r S j).mem_toFinset.mpr hq)

/-- The best value is attained at a visited node of
depth `≤ 10`. -/
theorem exists_visitedNode_bestValue (e a r S j : ℕ) :
    ∃ u v d, d ≤ 10 ∧ VisitedNode e a r S j u v d ∧
      bestValue e a r S j = NodeRatio r S u v :=
  bestValue_mem e a r S j

/-- The best value is at most the root ratio. -/
theorem bestValue_le_root (e a r S j : ℕ) :
    bestValue e a r S j ≤
      NodeRatio r S (fwd a j) (pairWidth e a S j) :=
  bestValue_le (root_mem_visitedRatios e a r S j)

/-- Every node ratio is nonnegative. -/
theorem nodeRatio_nonneg (r S u v : ℕ) :
    0 ≤ NodeRatio r S u v := by
  unfold NodeRatio
  refine le_max_of_le_left ?_
  apply div_nonneg _ (by exact_mod_cast (baseB_pos r).le)
  positivity

/-- The best value is nonnegative. -/
theorem bestValue_nonneg (e a r S j : ℕ) :
    0 ≤ bestValue e a r S j := by
  obtain ⟨u, v, d, -, -, hbest⟩ :=
    exists_visitedNode_bestValue e a r S j
  rw [hbest]
  exact nodeRatio_nonneg r S u v

/-- The existential `best < 4` test is exactly
`bestValue < 4`. -/
theorem bestLtFour_iff_bestValue_lt_four {e a r S j : ℕ} :
    BestLtFour e a r S j ↔ bestValue e a r S j < 4 := by
  constructor
  · rintro ⟨u, v, d, hd, hvisited, hratio⟩
    exact lt_of_le_of_lt
      (bestValue_le ⟨u, v, d, hd, hvisited, rfl⟩) hratio
  · intro hbest
    obtain ⟨u, v, d, hd, hvisited, hEq⟩ :=
      exists_visitedNode_bestValue e a r S j
    exact ⟨u, v, d, hd, hvisited, hEq ▸ hbest⟩

/-- Failure of the `best < 4` test is exactly
`4 ≤ bestValue`. -/
theorem not_bestLtFour_iff_four_le_bestValue
    {e a r S j : ℕ} :
    ¬ BestLtFour e a r S j ↔ 4 ≤ bestValue e a r S j := by
  rw [bestLtFour_iff_bestValue_lt_four, not_lt]

/-- Slope certification through `J` is exactly
`bestValue < 4` at some clock `≤ J`, under the arm
hypotheses. -/
theorem certThrough_iff_exists_bestValue_lt_four
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000) :
    CertThrough (expOf e a) (fwd a) J ↔
      ∃ j ≤ J, bestValue e a r S j < 4 := by
  rw [certThrough_iff_bestLtFourThrough he hJ hJS hr ha h0]
  constructor
  · rintro ⟨j, hjJ, hj⟩
    exact ⟨j, hjJ,
      bestLtFour_iff_bestValue_lt_four.mp hj⟩
  · rintro ⟨j, hjJ, hj⟩
    exact ⟨j, hjJ,
      bestLtFour_iff_bestValue_lt_four.mpr hj⟩

/-- Arm 1 slope certification iff `bestValue < 4` at some
clock `≤ J`. -/
theorem certThrough_iff_exists_bestValue_lt_four_arm1
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 5 (arm1Start r))
        (fwd (arm1Start r)) J ↔
      ∃ j ≤ J, bestValue 5 (arm1Start r) r S j < 4 :=
  certThrough_iff_exists_bestValue_lt_four (Or.inl rfl)
    hJ hJS hr (by unfold arm1Start; omega)
    (repQ_zero_arm1 hr)

/-- Arm 2 slope certification iff `bestValue < 4` at some
clock `≤ J`. -/
theorem certThrough_iff_exists_bestValue_lt_four_arm2
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 7 (arm2Start r))
        (fwd (arm2Start r)) J ↔
      ∃ j ≤ J, bestValue 7 (arm2Start r) r S j < 4 :=
  certThrough_iff_exists_bestValue_lt_four (Or.inr rfl)
    hJ hJS hr (by unfold arm2Start arm1Start; omega)
    (repQ_zero_arm2 hr)

/-- If slope certification through `J` holds (under the arm
hypotheses), `bestValue < 4` first holds at some clock
`≤ J`. -/
theorem exists_earliest_bestValue_lt_four_of_certThrough
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000)
    (hcert : CertThrough (expOf e a) (fwd a) J) :
    ∃ j ≤ J, bestValue e a r S j < 4 ∧
      ∀ i < j, 4 ≤ bestValue e a r S i := by
  obtain ⟨j, hjJ, hj⟩ :=
    (certThrough_iff_exists_bestValue_lt_four
      he hJ hJS hr ha h0).mp hcert
  classical
  set T : Set ℕ := {j | bestValue e a r S j < 4} with hT
  have hne : T.Nonempty := ⟨j, hj⟩
  refine ⟨Nat.find hne, ?_, Nat.find_spec hne, ?_⟩
  · exact le_trans (Nat.find_min' hne hj) hjJ
  · intro i hi
    have hi_not : ¬ bestValue e a r S i < 4 :=
      Nat.find_min hne hi
    exact not_lt.mp hi_not

end B17SlopeTests

#print axioms B17SlopeTests.root_mem_visitedRatios
#print axioms B17SlopeTests.visitedRatios_finite
#print axioms B17SlopeTests.visitedRatios_nonempty
#print axioms B17SlopeTests.bestValue_mem
#print axioms B17SlopeTests.bestValue_le
#print axioms B17SlopeTests.exists_visitedNode_bestValue
#print axioms B17SlopeTests.bestValue_le_root
#print axioms B17SlopeTests.nodeRatio_nonneg
#print axioms B17SlopeTests.bestValue_nonneg
#print axioms B17SlopeTests.bestLtFour_iff_bestValue_lt_four
#print axioms B17SlopeTests.not_bestLtFour_iff_four_le_bestValue
#print axioms B17SlopeTests.certThrough_iff_exists_bestValue_lt_four
#print axioms B17SlopeTests.certThrough_iff_exists_bestValue_lt_four_arm1
#print axioms B17SlopeTests.certThrough_iff_exists_bestValue_lt_four_arm2
#print axioms B17SlopeTests.exists_earliest_bestValue_lt_four_of_certThrough
