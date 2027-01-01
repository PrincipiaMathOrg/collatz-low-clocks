import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsBestValue

/-!
# B17 slope tests: the computable traversal list

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and the traversal definitions in n-7ec91daf1c (backward tree
depth `≤ 10`, children with `f ≤ 20` and parity forced by the
parent residue mod 3, non-root node visited only if both
cleared prune inequalities hold; candidate ratio
`max (393218 * u / B, 393218 * v / N)`; `c1 ≤ 3` iff
`best < 4`).

The previous slice defined `bestValue` as the minimum of the
set of visited ratios.  This slice makes the traversal itself
a computable list: `traversalChildren` enumerates the pruned
children of a node by scanning `f ≤ 20` and solving the two
child equations by division, `traversalLevel d` is the
level-order list of nodes at depth exactly `d`, and
`traversalNodes` concatenates depths `0` through `10`.
Membership in `traversalLevel d` is exactly `VisitedNode` at
depth `d`, membership in `traversalRatios` is exactly
`VisitedRatios`, and the list minimum `computedBest` equals
`bestValue`.  Hence slope certification through
`J ≤ min (48, 11 + S)` is exactly `computedBest < 4` at some
clock `≤ J`, for both arms, with an earliest such clock.

Remaining open: identification with the traversal program's
own visit order / `c1 ≤ 3` bookkeeping in n-7ec91daf1c and
the MarkedRows i=16 composition.
-/

namespace B17SlopeTests

/-- The pruned children of a node, computed by scanning
`f ≤ 20`: parity forced by the parent residue mod 3, child
coordinates solved from `3 * x + 1 = 2 ^ (f + 1) * u` and
`3 * y = 2 ^ (f + 1) * v` by division, both cleared prune
inequalities required. -/
def traversalChildren (r S u v : ℕ) : List (ℕ × ℕ) :=
  (List.range 21).filterMap fun f =>
    if ((u % 3 = 2 ∧ Even f) ∨ (u % 3 = 1 ∧ Odd f)) ∧
        (2 ^ (f + 1) * u) % 3 = 1 ∧
        (2 ^ (f + 1) * v) % 3 = 0 ∧
        393218 * ((2 ^ (f + 1) * u - 1) / 3) ≤
          4 * baseB r ∧
        393218 * ((2 ^ (f + 1) * v) / 3) ≤
          4 * widthN S then
      some ((2 ^ (f + 1) * u - 1) / 3,
        (2 ^ (f + 1) * v) / 3)
    else
      none

/-- Membership in the computed child list is exactly a
pruned child step. -/
theorem mem_traversalChildren {r S u v x y : ℕ} :
    (x, y) ∈ traversalChildren r S u v ↔
      ∃ f, ChildStep u v x y f ∧
        393218 * x ≤ 4 * baseB r ∧
        393218 * y ≤ 4 * widthN S := by
  unfold traversalChildren
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨f, hf, h⟩
    split at h
    · rename_i hc
      obtain ⟨hpar, hu3, hv3, hpx, hpy⟩ := hc
      injection h with hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      refine ⟨f, ⟨by omega, hpar, by omega, by omega⟩,
        hpx, hpy⟩
    · simp at h
  · rintro ⟨f, ⟨hf, hpar, hx, hy⟩, hpx, hpy⟩
    refine ⟨f, by omega, ?_⟩
    have hxu : (2 ^ (f + 1) * u - 1) / 3 = x := by omega
    have hyv : (2 ^ (f + 1) * v) / 3 = y := by omega
    have hc : ((u % 3 = 2 ∧ Even f) ∨
          (u % 3 = 1 ∧ Odd f)) ∧
        (2 ^ (f + 1) * u) % 3 = 1 ∧
        (2 ^ (f + 1) * v) % 3 = 0 ∧
        393218 * ((2 ^ (f + 1) * u - 1) / 3) ≤
          4 * baseB r ∧
        393218 * ((2 ^ (f + 1) * v) / 3) ≤
          4 * widthN S :=
      ⟨hpar, by omega, by omega, hxu ▸ hpx, hyv ▸ hpy⟩
    rw [if_pos hc, hxu, hyv]

/-- A pruned word path of length `d + 1` splits as a pruned
prefix of length `d` followed by one pruned child step. -/
theorem prunedWordPath_last {r S u v : ℕ}
    {fs : List ℕ} {X Y : ℕ}
    (h : PrunedWordPath r S u v fs X Y) :
    ∀ d, fs.length = d + 1 →
      ∃ x y f gs, gs.length = d ∧
        PrunedWordPath r S u v gs x y ∧
        ChildStep x y X Y f ∧
        393218 * X ≤ 4 * baseB r ∧
        393218 * Y ≤ 4 * widthN S := by
  refine PrunedWordPath.rec
    (motive := fun u v fs X Y _ => ∀ d, fs.length = d + 1 →
      ∃ x y f gs, gs.length = d ∧
        PrunedWordPath r S u v gs x y ∧
        ChildStep x y X Y f ∧
        393218 * X ≤ 4 * baseB r ∧
        393218 * Y ≤ 4 * widthN S) ?_ ?_ h
  · intro u v d hlen
    simp at hlen
  · intro u v x y f fs X Y hstep hprune rest ih d hlen
    cases fs with
    | nil =>
        cases rest
        simp at hlen
        subst hlen
        exact ⟨u, v, f, [], rfl, PrunedWordPath.nil u v,
          hstep, hprune⟩
    | cons g gs =>
        have hlen' : gs.length + 1 = d := by
          simpa using hlen
        obtain ⟨x', y', f', gs', hgs', hpre, hstep',
          hprune'⟩ := ih (d - 1) (by simp; omega)
        refine ⟨x', y', f', f :: gs',
          by simp only [List.length_cons, hgs']; omega,
          PrunedWordPath.cons hstep hprune hpre, hstep',
          hprune'⟩

/-- The level-order list of traversal nodes at depth
exactly `d` at clock `j`. -/
def traversalLevel (e a r S j : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(fwd a j, pairWidth e a S j)]
  | d + 1 => (traversalLevel e a r S j d).flatMap
      fun p => traversalChildren r S p.1 p.2

/-- Membership in the depth-`d` traversal list is exactly
being a visited node at depth `d`. -/
theorem mem_traversalLevel_iff {e a r S j : ℕ} :
    ∀ (d x y : ℕ), (x, y) ∈ traversalLevel e a r S j d ↔
      VisitedNode e a r S j x y d := by
  intro d
  induction d with
  | zero =>
      intro x y
      simp only [traversalLevel, List.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact root_visitedNode e a r S j
      · intro h
        obtain ⟨fs, hlen, hpath⟩ := h
        cases fs with
        | nil =>
            cases hpath
            exact ⟨rfl, rfl⟩
        | cons f fs => simp at hlen
  | succ d ih =>
      intro x y
      simp only [traversalLevel, List.mem_flatMap]
      constructor
      · rintro ⟨⟨u, v⟩, hmem, hchild⟩
        obtain ⟨f, hstep, hprune⟩ :=
          mem_traversalChildren.mp hchild
        exact visitedNode_child ((ih u v).mp hmem) hstep
          hprune
      · intro h
        obtain ⟨fs, hlen, hpath⟩ := h
        obtain ⟨u, v, f, gs, hgs, hpre, hstep, hprune⟩ :=
          prunedWordPath_last hpath d hlen
        exact ⟨(u, v), (ih u v).mpr ⟨gs, hgs, hpre⟩,
          mem_traversalChildren.mpr ⟨f, hstep, hprune⟩⟩

/-- All traversal nodes of depth `≤ 10` at clock `j`, in
level order. -/
def traversalNodes (e a r S j : ℕ) : List (ℕ × ℕ) :=
  (List.range 11).flatMap (traversalLevel e a r S j)

/-- Membership in the traversal node list is exactly being
a visited node of depth `≤ 10`. -/
theorem mem_traversalNodes_iff {e a r S j x y : ℕ} :
    (x, y) ∈ traversalNodes e a r S j ↔
      ∃ d ≤ 10, VisitedNode e a r S j x y d := by
  unfold traversalNodes
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨d, hd, hmem⟩
    exact ⟨d, by omega, (mem_traversalLevel_iff d x y).mp hmem⟩
  · rintro ⟨d, hd, hvisited⟩
    exact ⟨d, by omega,
      (mem_traversalLevel_iff d x y).mpr hvisited⟩

/-- The root is in the traversal node list. -/
theorem root_mem_traversalNodes (e a r S j : ℕ) :
    (fwd a j, pairWidth e a S j) ∈
      traversalNodes e a r S j :=
  mem_traversalNodes_iff.mpr
    ⟨0, by norm_num, root_visitedNode e a r S j⟩

/-- The node ratios of the traversal list, in visit
order. -/
def traversalRatios (e a r S j : ℕ) : List ℚ :=
  (traversalNodes e a r S j).map
    fun p => NodeRatio r S p.1 p.2

/-- Membership in the traversal ratio list is exactly
membership in the visited-ratio set. -/
theorem mem_traversalRatios_iff {e a r S j : ℕ} {q : ℚ} :
    q ∈ traversalRatios e a r S j ↔
      q ∈ VisitedRatios e a r S j := by
  unfold traversalRatios VisitedRatios
  simp only [List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨x, y⟩, hmem, rfl⟩
    obtain ⟨d, hd, hvisited⟩ :=
      mem_traversalNodes_iff.mp hmem
    exact ⟨x, y, d, hd, hvisited, rfl⟩
  · rintro ⟨x, y, d, hd, hvisited, rfl⟩
    exact ⟨(x, y),
      mem_traversalNodes_iff.mpr ⟨d, hd, hvisited⟩, rfl⟩

/-- The computed best value: the minimum of the traversal
ratio list. -/
noncomputable def computedBest (e a r S j : ℕ) : ℚ :=
  (traversalRatios e a r S j).toFinset.min'
    ⟨NodeRatio r S (fwd a j) (pairWidth e a S j),
      List.mem_toFinset.mpr
        (mem_traversalRatios_iff.mpr
          (root_mem_visitedRatios e a r S j))⟩

/-- The computed best is itself a traversal ratio. -/
theorem computedBest_mem (e a r S j : ℕ) :
    computedBest e a r S j ∈ traversalRatios e a r S j :=
  List.mem_toFinset.mp (Finset.min'_mem _ _)

/-- The computed best is at most every traversal ratio. -/
theorem computedBest_le {e a r S j : ℕ} {q : ℚ}
    (hq : q ∈ traversalRatios e a r S j) :
    computedBest e a r S j ≤ q :=
  Finset.min'_le _ _ (List.mem_toFinset.mpr hq)

/-- The computed list minimum equals the set-theoretic
best value. -/
theorem computedBest_eq_bestValue (e a r S j : ℕ) :
    computedBest e a r S j = bestValue e a r S j :=
  le_antisymm
    (computedBest_le
      (mem_traversalRatios_iff.mpr
        (bestValue_mem e a r S j)))
    (bestValue_le
      (mem_traversalRatios_iff.mp
        (computedBest_mem e a r S j)))

/-- Slope certification through `J` is exactly
`computedBest < 4` at some clock `≤ J`, under the arm
hypotheses. -/
theorem certThrough_iff_exists_computedBest_lt_four
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000) :
    CertThrough (expOf e a) (fwd a) J ↔
      ∃ j ≤ J, computedBest e a r S j < 4 := by
  rw [certThrough_iff_exists_bestValue_lt_four
    he hJ hJS hr ha h0]
  constructor
  · rintro ⟨j, hjJ, hj⟩
    exact ⟨j, hjJ, computedBest_eq_bestValue e a r S j ▸ hj⟩
  · rintro ⟨j, hjJ, hj⟩
    exact ⟨j, hjJ, computedBest_eq_bestValue e a r S j ▸ hj⟩

/-- Arm 1 slope certification iff `computedBest < 4` at
some clock `≤ J`. -/
theorem certThrough_iff_exists_computedBest_lt_four_arm1
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 5 (arm1Start r))
        (fwd (arm1Start r)) J ↔
      ∃ j ≤ J, computedBest 5 (arm1Start r) r S j < 4 :=
  certThrough_iff_exists_computedBest_lt_four (Or.inl rfl)
    hJ hJS hr (by unfold arm1Start; omega)
    (repQ_zero_arm1 hr)

/-- Arm 2 slope certification iff `computedBest < 4` at
some clock `≤ J`. -/
theorem certThrough_iff_exists_computedBest_lt_four_arm2
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 7 (arm2Start r))
        (fwd (arm2Start r)) J ↔
      ∃ j ≤ J, computedBest 7 (arm2Start r) r S j < 4 :=
  certThrough_iff_exists_computedBest_lt_four (Or.inr rfl)
    hJ hJS hr (by unfold arm2Start arm1Start; omega)
    (repQ_zero_arm2 hr)

/-- If slope certification through `J` holds (under the arm
hypotheses), `computedBest < 4` first holds at some clock
`≤ J`. -/
theorem exists_earliest_computedBest_lt_four_of_certThrough
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000)
    (hcert : CertThrough (expOf e a) (fwd a) J) :
    ∃ j ≤ J, computedBest e a r S j < 4 ∧
      ∀ i < j, 4 ≤ computedBest e a r S i := by
  obtain ⟨j, hjJ, hj, hbefore⟩ :=
    exists_earliest_bestValue_lt_four_of_certThrough
      he hJ hJS hr ha h0 hcert
  refine ⟨j, hjJ,
    computedBest_eq_bestValue e a r S j ▸ hj, ?_⟩
  intro i hi
  exact computedBest_eq_bestValue e a r S i ▸ hbefore i hi

end B17SlopeTests

#print axioms B17SlopeTests.mem_traversalChildren
#print axioms B17SlopeTests.prunedWordPath_last
#print axioms B17SlopeTests.mem_traversalLevel_iff
#print axioms B17SlopeTests.mem_traversalNodes_iff
#print axioms B17SlopeTests.root_mem_traversalNodes
#print axioms B17SlopeTests.mem_traversalRatios_iff
#print axioms B17SlopeTests.computedBest_mem
#print axioms B17SlopeTests.computedBest_le
#print axioms B17SlopeTests.computedBest_eq_bestValue
#print axioms B17SlopeTests.certThrough_iff_exists_computedBest_lt_four
#print axioms B17SlopeTests.certThrough_iff_exists_computedBest_lt_four_arm1
#print axioms B17SlopeTests.certThrough_iff_exists_computedBest_lt_four_arm2
#print axioms B17SlopeTests.exists_earliest_computedBest_lt_four_of_certThrough
