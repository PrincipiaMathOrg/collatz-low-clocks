import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsValidCertificate

/-!
# B17 slope tests: visited nodes and the best-ratio test

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and the traversal definitions in n-7ec91daf1c (backward tree
depth `≤ 10`, children with `f ≤ 20` and parity forced by the
parent residue mod 3, non-root node visited only if both
cleared prune inequalities hold; candidate ratio
`max (393218 * u / B, 393218 * v / N)`; `c1 ≤ 3` iff
`best < 4`).

This packages the traversal at arbitrary depth: a
`VisitedNode` at depth `d` is the endpoint of a pruned word
path of length `d` from the root pair, and `BestLtFour` at a
clock is a visited node of depth `≤ 10` whose node ratio is
`< 4` — the `best < 4` test of n-7ec91daf1c in existential
form.  The root is visited at depth `0`, visited nodes extend
by one pruned child step, a visited node of positive depth
satisfies both prune inequalities, and the depth-`≤ 1`
`VisitNode` layer embeds.  `BestLtFour` is exactly
`ValidCertificate`, so slope certification through
`J ≤ min (48, 11 + S)` is exactly `BestLtFour` at some clock
`≤ J` for both arms; with no such clock every clock `≤ J` is
classified as before, and when the test passes there is an
earliest passing clock, before which every clock is
classified.

Remaining open: identification of `BestLtFour` with the
traversal program's visit order / computed `best` value
(`c1 ≤ 3`) and the MarkedRows i=16 composition.
-/

namespace B17SlopeTests

/-- A visited node at depth `d` at clock `j`: the endpoint of
a pruned word path of length `d` from the root pair. -/
def VisitedNode (e a r S j u v d : ℕ) : Prop :=
  ∃ fs, fs.length = d ∧
    PrunedWordPath r S (fwd a j) (pairWidth e a S j) fs u v

/-- The `best < 4` test at clock `j`: some visited node of
depth `≤ 10` has node ratio `< 4`. -/
def BestLtFour (e a r S j : ℕ) : Prop :=
  ∃ u v d, d ≤ 10 ∧ VisitedNode e a r S j u v d ∧
    NodeRatio r S u v < 4

/-- The `best < 4` test passes at some clock `≤ J`. -/
def BestLtFourThrough (e a r S J : ℕ) : Prop :=
  ∃ j ≤ J, BestLtFour e a r S j

/-- The root is visited at depth `0`. -/
theorem root_visitedNode (e a r S j : ℕ) :
    VisitedNode e a r S j (fwd a j) (pairWidth e a S j) 0 :=
  ⟨[], rfl, PrunedWordPath.nil _ _⟩

/-- A visited node extends by one pruned child step. -/
theorem visitedNode_child {e a r S j u v d x y f : ℕ}
    (h : VisitedNode e a r S j u v d)
    (hstep : ChildStep u v x y f)
    (hprune : 393218 * x ≤ 4 * baseB r ∧
      393218 * y ≤ 4 * widthN S) :
    VisitedNode e a r S j x y (d + 1) := by
  obtain ⟨fs, hlen, hpath⟩ := h
  refine ⟨fs ++ [f], by simp [hlen], ?_⟩
  exact prunedWordPath_append hpath
    (PrunedWordPath.cons hstep hprune (PrunedWordPath.nil x y))

/-- A visited node of positive depth satisfies both cleared
prune inequalities. -/
theorem visitedNode_prune_of_pos {e a r S j u v d : ℕ}
    (h : VisitedNode e a r S j u v d) (hd : 0 < d) :
    393218 * u ≤ 4 * baseB r ∧
      393218 * v ≤ 4 * widthN S := by
  obtain ⟨fs, hlen, hpath⟩ := h
  apply prunedWordPath_endpoint_prune hpath
  intro hfs
  rw [hfs] at hlen
  simp at hlen
  omega

/-- The depth-`≤ 1` visited layer embeds into visited nodes
at the same depth. -/
theorem visitedNode_of_visitNode {e a r S j u v d : ℕ}
    (h : VisitNode e a r S j u v d) :
    VisitedNode e a r S j u v d := by
  rcases h with ⟨rfl, rfl, rfl⟩ | h
  · exact root_visitedNode e a r S j
  · obtain ⟨rfl, hres, huodd, hu, rfl, hpruneB, hpruneN⟩ := h
    exact visitedNode_child (root_visitedNode e a r S j)
      (childStep_of_visitNode_one
        (Or.inr ⟨rfl, hres, huodd, hu, rfl, hpruneB, hpruneN⟩))
      ⟨hpruneB, hpruneN⟩

/-- The `best < 4` test at a clock is exactly a valid pruned
certificate at that clock. -/
theorem bestLtFour_iff_validCertificate {e a r S j : ℕ} :
    BestLtFour e a r S j ↔ ValidCertificate e a r S j := by
  constructor
  · rintro ⟨u, v, d, hd, ⟨fs, hlen, hpath⟩, hratio⟩
    exact ⟨fs, u, v, by omega, hpath, hratio⟩
  · rintro ⟨fs, u, v, hlen, hpath, hratio⟩
    exact ⟨u, v, fs.length, hlen, ⟨fs, rfl, hpath⟩, hratio⟩

/-- Passing through a larger clock bound is monotone. -/
theorem bestLtFourThrough_mono {e a r S J J' : ℕ}
    (h : BestLtFourThrough e a r S J) (hJJ : J ≤ J') :
    BestLtFourThrough e a r S J' := by
  obtain ⟨j, hjJ, hj⟩ := h
  exact ⟨j, le_trans hjJ hJJ, hj⟩

/-- Slope certification through `J` is exactly the
`best < 4` test passing at some clock `≤ J`, under the arm
hypotheses. -/
theorem certThrough_iff_bestLtFourThrough
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000) :
    CertThrough (expOf e a) (fwd a) J ↔
      BestLtFourThrough e a r S J := by
  rw [certThrough_iff_exists_validCertificate he hJ hJS hr ha h0]
  constructor
  · rintro ⟨j, hjJ, hj⟩
    exact ⟨j, hjJ, bestLtFour_iff_validCertificate.mpr hj⟩
  · rintro ⟨j, hjJ, hj⟩
    exact ⟨j, hjJ, bestLtFour_iff_validCertificate.mp hj⟩

/-- Arm 1 slope certification iff `best < 4` through `J`. -/
theorem certThrough_iff_bestLtFourThrough_arm1
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 5 (arm1Start r))
        (fwd (arm1Start r)) J ↔
      BestLtFourThrough 5 (arm1Start r) r S J :=
  certThrough_iff_bestLtFourThrough (Or.inl rfl) hJ hJS hr
    (by unfold arm1Start; omega) (repQ_zero_arm1 hr)

/-- Arm 2 slope certification iff `best < 4` through `J`. -/
theorem certThrough_iff_bestLtFourThrough_arm2
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 7 (arm2Start r))
        (fwd (arm2Start r)) J ↔
      BestLtFourThrough 7 (arm2Start r) r S J :=
  certThrough_iff_bestLtFourThrough (Or.inr rfl) hJ hJS hr
    (by unfold arm2Start arm1Start; omega)
    (repQ_zero_arm2 hr)

/-- If `best < 4` passes at no clock `≤ J` (under the arm
hypotheses), every clock `≤ J` is classified: slope in
`(4, 6)` with the residue test failing, or slope `> 6`. -/
theorem not_bestLtFourThrough_cases
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000)
    (h : ¬ BestLtFourThrough e a r S J) :
    ∀ j ≤ J,
      (4 < slope (expOf e a j) j ∧
          slope (expOf e a j) j < 6 ∧
          fwd a j % 3 ≠ 2) ∨
        6 < slope (expOf e a j) j := by
  apply not_validCertificate_cases he hJ hJS hr ha h0
  rintro ⟨j, hjJ, hj⟩
  exact h ⟨j, hjJ, bestLtFour_iff_validCertificate.mpr hj⟩

/-- Earliest passing clock: if `best < 4` passes through
`J`, it first passes at some clock `≤ J`. -/
theorem exists_earliest_bestLtFour {e a r S J : ℕ}
    (h : BestLtFourThrough e a r S J) :
    ∃ j ≤ J, BestLtFour e a r S j ∧
      ∀ i < j, ¬ BestLtFour e a r S i := by
  obtain ⟨j, hjJ, hj⟩ := h
  classical
  set T : Set ℕ := {j | BestLtFour e a r S j} with hT
  have hne : T.Nonempty := ⟨j, hj⟩
  refine ⟨Nat.find hne, ?_, Nat.find_spec hne, ?_⟩
  · exact le_trans (Nat.find_min' hne hj) hjJ
  · intro i hi
    exact Nat.find_min hne hi

/-- Before the earliest passing clock (under the arm
hypotheses), every clock is classified as before. -/
theorem earliest_bestLtFour_cases_before
    {e a r S J j : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000)
    (hjJ : j ≤ J)
    (hmin : ∀ i < j, ¬ BestLtFour e a r S i) :
    ∀ i < j,
      (4 < slope (expOf e a i) i ∧
          slope (expOf e a i) i < 6 ∧
          fwd a i % 3 ≠ 2) ∨
        6 < slope (expOf e a i) i := by
  intro i hi
  have hiJ : i ≤ J := le_trans (le_of_lt hi) hjJ
  have hnot : ¬ BestLtFourThrough e a r S i := by
    rintro ⟨k, hki, hk⟩
    exact hmin k (lt_of_le_of_lt hki hi) hk
  exact not_bestLtFourThrough_cases he (le_trans hiJ hJ)
    (le_trans hiJ hJS) hr ha h0 hnot i le_rfl

end B17SlopeTests

#print axioms B17SlopeTests.root_visitedNode
#print axioms B17SlopeTests.visitedNode_child
#print axioms B17SlopeTests.visitedNode_prune_of_pos
#print axioms B17SlopeTests.visitedNode_of_visitNode
#print axioms B17SlopeTests.bestLtFour_iff_validCertificate
#print axioms B17SlopeTests.bestLtFourThrough_mono
#print axioms B17SlopeTests.certThrough_iff_bestLtFourThrough
#print axioms B17SlopeTests.certThrough_iff_bestLtFourThrough_arm1
#print axioms B17SlopeTests.certThrough_iff_bestLtFourThrough_arm2
#print axioms B17SlopeTests.not_bestLtFourThrough_cases
#print axioms B17SlopeTests.exists_earliest_bestLtFour
#print axioms B17SlopeTests.earliest_bestLtFour_cases_before
