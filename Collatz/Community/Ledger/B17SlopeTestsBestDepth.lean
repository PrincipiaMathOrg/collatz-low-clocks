import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsBestLtFour

/-!
# B17 slope tests: depth stratification of the best-ratio test

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and the traversal definitions in n-7ec91daf1c (backward tree
depth `≤ 10`; candidate ratio
`max (393218 * u / B, 393218 * v / N)`; `c1 ≤ 3` iff
`best < 4`).

This stratifies the `best < 4` test of the previous slice by
traversal depth: `BestLtFourAtDepth d` is a visited node at
exact depth `d` with node ratio `< 4`, and
`BestLtFourWithinDepth D` is such a node at some depth `≤ D`.
The within-depth test is monotone in `D`, decomposes at
successor depths, at depth `0` is exactly the root ratio test,
and at `D = 10` is exactly `BestLtFour`.  When the test
passes there is an earliest passing depth `≤ 10`, before
which no depth passes; when it fails, every visited node of
depth `≤ 10` has ratio `≥ 4`.  An abstract candidate already
passes within depth `1`, so under the arm hypotheses slope
certification through `J ≤ min (48, 11 + S)` is exactly the
within-depth-`1` test at some clock `≤ J`, for both arms,
with an earliest such clock.

Remaining open: identification of `BestLtFour` with the
traversal program's visit order / computed `best` value
(`c1 ≤ 3`) and the MarkedRows i=16 composition.
-/

namespace B17SlopeTests

/-- The `best < 4` test passes at exact traversal depth `d`
at clock `j`. -/
def BestLtFourAtDepth (e a r S j d : ℕ) : Prop :=
  ∃ u v, VisitedNode e a r S j u v d ∧
    NodeRatio r S u v < 4

/-- The `best < 4` test passes at some traversal depth
`≤ D` at clock `j`. -/
def BestLtFourWithinDepth (e a r S j D : ℕ) : Prop :=
  ∃ d ≤ D, BestLtFourAtDepth e a r S j d

/-- Passing within a larger depth bound is monotone. -/
theorem bestLtFourWithinDepth_mono {e a r S j D D' : ℕ}
    (h : BestLtFourWithinDepth e a r S j D)
    (hDD : D ≤ D') :
    BestLtFourWithinDepth e a r S j D' := by
  obtain ⟨d, hdD, hd⟩ := h
  exact ⟨d, le_trans hdD hDD, hd⟩

/-- Passing within depth `D + 1` is passing within depth
`D` or at exact depth `D + 1`. -/
theorem bestLtFourWithinDepth_succ_iff {e a r S j D : ℕ} :
    BestLtFourWithinDepth e a r S j (D + 1) ↔
      BestLtFourWithinDepth e a r S j D ∨
        BestLtFourAtDepth e a r S j (D + 1) := by
  constructor
  · rintro ⟨d, hd, hpass⟩
    rcases Nat.lt_or_ge d (D + 1) with hlt | hge
    · exact Or.inl ⟨d, by omega, hpass⟩
    · have hd_eq : d = D + 1 := by omega
      subst hd_eq
      exact Or.inr hpass
  · rintro (⟨d, hd, hpass⟩ | hpass)
    · exact ⟨d, by omega, hpass⟩
    · exact ⟨D + 1, le_rfl, hpass⟩

/-- Passing at exact depth `0` is exactly the root ratio
test. -/
theorem bestLtFourAtDepth_zero_iff {e a r S j : ℕ} :
    BestLtFourAtDepth e a r S j 0 ↔
      NodeRatio r S (fwd a j) (pairWidth e a S j) < 4 := by
  constructor
  · rintro ⟨u, v, ⟨fs, hlen, hpath⟩, hratio⟩
    cases fs with
    | nil =>
        cases hpath
        exact hratio
    | cons f fs =>
        simp at hlen
  · intro hratio
    exact ⟨fwd a j, pairWidth e a S j,
      root_visitedNode e a r S j, hratio⟩

/-- Passing within depth `0` is exactly the root ratio
test. -/
theorem bestLtFourWithinDepth_zero_iff {e a r S j : ℕ} :
    BestLtFourWithinDepth e a r S j 0 ↔
      NodeRatio r S (fwd a j) (pairWidth e a S j) < 4 := by
  constructor
  · rintro ⟨d, hd, hpass⟩
    have hd0 : d = 0 := by omega
    subst hd0
    exact bestLtFourAtDepth_zero_iff.mp hpass
  · intro hratio
    exact ⟨0, le_rfl,
      bestLtFourAtDepth_zero_iff.mpr hratio⟩

/-- The `best < 4` test is exactly passing within the
traversal depth bound `10`. -/
theorem bestLtFour_iff_withinDepth_ten {e a r S j : ℕ} :
    BestLtFour e a r S j ↔
      BestLtFourWithinDepth e a r S j 10 := by
  constructor
  · rintro ⟨u, v, d, hd, hvisited, hratio⟩
    exact ⟨d, hd, u, v, hvisited, hratio⟩
  · rintro ⟨d, hd, u, v, hvisited, hratio⟩
    exact ⟨u, v, d, hd, hvisited, hratio⟩

/-- If the `best < 4` test passes, it first passes at some
depth `≤ 10`. -/
theorem exists_earliest_bestLtFourDepth {e a r S j : ℕ}
    (h : BestLtFour e a r S j) :
    ∃ d ≤ 10, BestLtFourAtDepth e a r S j d ∧
      ∀ d' < d, ¬ BestLtFourAtDepth e a r S j d' := by
  obtain ⟨d, hd, hpass⟩ :=
    bestLtFour_iff_withinDepth_ten.mp h
  classical
  set T : Set ℕ := {d | BestLtFourAtDepth e a r S j d}
    with hT
  have hne : T.Nonempty := ⟨d, hpass⟩
  refine ⟨Nat.find hne, ?_, Nat.find_spec hne, ?_⟩
  · exact le_trans (Nat.find_min' hne hpass) hd
  · intro d' hd'
    exact Nat.find_min hne hd'

/-- The `best < 4` test fails exactly when every visited
node of depth `≤ 10` has node ratio `≥ 4`. -/
theorem not_bestLtFour_iff {e a r S j : ℕ} :
    ¬ BestLtFour e a r S j ↔
      ∀ u v d, d ≤ 10 → VisitedNode e a r S j u v d →
        4 ≤ NodeRatio r S u v := by
  constructor
  · intro h u v d hd hvisited
    by_contra hlt
    push Not at hlt
    exact h ⟨u, v, d, hd, hvisited, hlt⟩
  · intro h hbest
    obtain ⟨u, v, d, hd, hvisited, hratio⟩ := hbest
    have hge := h u v d hd hvisited
    linarith [hratio, hge]

/-- An abstract candidate passes the `best < 4` test
within depth `1`. -/
theorem bestLtFourWithinDepth_one_of_candidate
    {e a r S j : ℕ} (h : Candidate e a r S j) :
    BestLtFourWithinDepth e a r S j 1 := by
  obtain ⟨fs, u, v, hlen, hpath, hratio, -⟩ :=
    candidate_exists_prunedWordPath h
  exact ⟨fs.length, hlen, u, v, ⟨fs, rfl, hpath⟩, hratio⟩

/-- Passing within depth `1` is a valid pruned
certificate. -/
theorem validCertificate_of_withinDepth_one
    {e a r S j : ℕ}
    (h : BestLtFourWithinDepth e a r S j 1) :
    ValidCertificate e a r S j := by
  obtain ⟨d, hd, u, v, ⟨fs, hlen, hpath⟩, hratio⟩ := h
  refine ⟨fs, u, v, ?_, hpath, hratio⟩
  omega

/-- Slope certification through `J` is exactly the
within-depth-`1` test at some clock `≤ J`, under the arm
hypotheses. -/
theorem certThrough_iff_exists_withinDepth_one
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000) :
    CertThrough (expOf e a) (fwd a) J ↔
      ∃ j ≤ J, BestLtFourWithinDepth e a r S j 1 := by
  constructor
  · intro hcert
    obtain ⟨j, hjJ, hj⟩ :=
      (certThrough_iff_exists_candidate
        he hJ hJS hr ha h0).mp hcert
    exact ⟨j, hjJ,
      bestLtFourWithinDepth_one_of_candidate hj⟩
  · rintro ⟨j, hjJ, hj⟩
    exact (certThrough_iff_exists_validCertificate
      he hJ hJS hr ha h0).mpr
      ⟨j, hjJ, validCertificate_of_withinDepth_one hj⟩

/-- Arm 1 slope certification iff the within-depth-`1`
test passes at some clock `≤ J`. -/
theorem certThrough_iff_exists_withinDepth_one_arm1
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 5 (arm1Start r))
        (fwd (arm1Start r)) J ↔
      ∃ j ≤ J,
        BestLtFourWithinDepth 5 (arm1Start r) r S j 1 :=
  certThrough_iff_exists_withinDepth_one (Or.inl rfl)
    hJ hJS hr (by unfold arm1Start; omega)
    (repQ_zero_arm1 hr)

/-- Arm 2 slope certification iff the within-depth-`1`
test passes at some clock `≤ J`. -/
theorem certThrough_iff_exists_withinDepth_one_arm2
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 7 (arm2Start r))
        (fwd (arm2Start r)) J ↔
      ∃ j ≤ J,
        BestLtFourWithinDepth 7 (arm2Start r) r S j 1 :=
  certThrough_iff_exists_withinDepth_one (Or.inr rfl)
    hJ hJS hr (by unfold arm2Start arm1Start; omega)
    (repQ_zero_arm2 hr)

/-- If slope certification through `J` holds (under the
arm hypotheses), the within-depth-`1` test first passes
at some clock `≤ J`. -/
theorem exists_earliest_withinDepth_one_of_certThrough
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000)
    (hcert : CertThrough (expOf e a) (fwd a) J) :
    ∃ j ≤ J, BestLtFourWithinDepth e a r S j 1 ∧
      ∀ i < j, ¬ BestLtFourWithinDepth e a r S i 1 := by
  obtain ⟨j, hjJ, hj⟩ :=
    (certThrough_iff_exists_withinDepth_one
      he hJ hJS hr ha h0).mp hcert
  classical
  set T : Set ℕ :=
    {j | BestLtFourWithinDepth e a r S j 1} with hT
  have hne : T.Nonempty := ⟨j, hj⟩
  refine ⟨Nat.find hne, ?_, Nat.find_spec hne, ?_⟩
  · exact le_trans (Nat.find_min' hne hj) hjJ
  · intro i hi
    exact Nat.find_min hne hi

end B17SlopeTests

#print axioms B17SlopeTests.bestLtFourWithinDepth_mono
#print axioms B17SlopeTests.bestLtFourWithinDepth_succ_iff
#print axioms B17SlopeTests.bestLtFourAtDepth_zero_iff
#print axioms B17SlopeTests.bestLtFourWithinDepth_zero_iff
#print axioms B17SlopeTests.bestLtFour_iff_withinDepth_ten
#print axioms B17SlopeTests.exists_earliest_bestLtFourDepth
#print axioms B17SlopeTests.not_bestLtFour_iff
#print axioms B17SlopeTests.bestLtFourWithinDepth_one_of_candidate
#print axioms B17SlopeTests.validCertificate_of_withinDepth_one
#print axioms B17SlopeTests.certThrough_iff_exists_withinDepth_one
#print axioms B17SlopeTests.certThrough_iff_exists_withinDepth_one_arm1
#print axioms B17SlopeTests.certThrough_iff_exists_withinDepth_one_arm2
#print axioms B17SlopeTests.exists_earliest_withinDepth_one_of_certThrough
