import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsWidthRatio

/-!
# B17 slope tests: abstract candidate iff

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and the definitions in n-7ec91daf1c.  Packages the forward
direction of `B17SlopeTestsWidthRatio` (earliest slope hit
gives a root or depth-one child candidate with both ratios
`< 4`) with its converse: a root candidate's width ratio is
exactly the slope, and a child candidate's width ratio is
exactly `2 * slope / 3`, so any such candidate at a clock
`j ≤ 11 + S` is a slope hit.  Hence, under the arm hypotheses
of the earlier staged slices, `CertThrough` through
`J ≤ min (48, 11 + S)` holds iff a both-ratios-`< 4`
candidate exists at some clock `≤ J`.

Remaining open: identification with the actual pruned
backward-tree traversal (visit order, depth/word validity
beyond depth one, `c1 ≤ 3` identification) and the full
concrete certificate iff.
-/

namespace B17SlopeTests

/-- Abstract both-ratios candidate at clock `j`: root form
(representative and width ratios `< 4`, representative
`< 3.902`), or depth-one child form (residue `2`, odd child
value `u` with `3 * u + 1 = 2 * a_j`, both child ratios
`< 4`, representative `< 3.902`). -/
def Candidate (e a r S j : ℕ) : Prop :=
  (repRatio (baseB r) a j < 3902 / 1000 ∧
      (393218 * pairWidth e a S j : ℚ) / widthN S < 4) ∨
    (fwd a j % 3 = 2 ∧
      ∃ u : ℕ, Odd u ∧ 3 * u + 1 = 2 * fwd a j ∧
        (393218 * u : ℚ) / baseB r < 3902 / 1000 ∧
        (393218 * childWidth e a S j : ℚ) / widthN S < 4)

/-- A candidate at clock `j ≤ 11 + S` is a slope hit:
root width ratio is the slope, child width ratio is
`2 * slope / 3`. -/
theorem hitAt_of_candidate {e a r S j : ℕ}
    (hjS : j ≤ 11 + S) (h : Candidate e a r S j) :
    HitAt (expOf e a) (fwd a) j := by
  rcases h with ⟨-, hwidth⟩ |
    ⟨hres, u, -, -, -, hwidth⟩
  · left
    rw [width_ratio_root hjS] at hwidth
    exact hwidth
  · right
    refine ⟨hres, ?_⟩
    rw [width_ratio_child hjS] at hwidth
    linarith [hwidth]

/-- Candidate existence through `J ≤ 11 + S` gives a slope
certificate through `J`. -/
theorem certThrough_of_exists_candidate {e a r S J : ℕ}
    (hJS : J ≤ 11 + S)
    (h : ∃ j ≤ J, Candidate e a r S j) :
    CertThrough (expOf e a) (fwd a) J := by
  obtain ⟨j, hjJ, hj⟩ := h
  exact ⟨j, hjJ,
    hitAt_of_candidate (le_trans hjJ hJS) hj⟩

/-- Abstract candidate iff: under the arm hypotheses,
`CertThrough` through `J ≤ min (48, 11 + S)` holds iff a
both-ratios-`< 4` candidate exists at some clock `≤ J`. -/
theorem certThrough_iff_exists_candidate
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000) :
    CertThrough (expOf e a) (fwd a) J ↔
      ∃ j ≤ J, Candidate e a r S j := by
  constructor
  · intro h
    obtain ⟨j, hjJ, hj⟩ :=
      exists_candidate_lt_four_of_certThrough
        he hJ hJS hr ha h0 h
    refine ⟨j, hjJ, ?_⟩
    rcases hj with ⟨-, hrep, hwidth, -, -, -⟩ |
      ⟨hres, -, u, huodd, hu, hrep, hwidth, -, -, -⟩
    · exact Or.inl ⟨hrep, hwidth⟩
    · exact Or.inr ⟨hres, u, huodd, hu, hrep, hwidth⟩
  · intro h
    exact certThrough_of_exists_candidate hJS h

/-- No candidate through `J` (under the arm hypotheses)
means no slope certificate through `J`, so at every clock
`≤ J` the slope is in `(4, 6)` with the residue test
failing, or exceeds `6`. -/
theorem not_candidate_cases
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000)
    (h : ¬ ∃ j ≤ J, Candidate e a r S j) :
    ∀ j ≤ J,
      (4 < slope (expOf e a j) j ∧
          slope (expOf e a j) j < 6 ∧
          fwd a j % 3 ≠ 2) ∨
        6 < slope (expOf e a j) j := by
  apply not_certThrough_cases
  intro hcert
  exact h ((certThrough_iff_exists_candidate
    he hJ hJS hr ha h0).mp hcert)

/-- Arm 1 candidate iff. -/
theorem certThrough_iff_exists_candidate_arm1
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 5 (arm1Start r))
        (fwd (arm1Start r)) J ↔
      ∃ j ≤ J, Candidate 5 (arm1Start r) r S j :=
  certThrough_iff_exists_candidate (Or.inl rfl) hJ hJS hr
    (by unfold arm1Start; omega) (repQ_zero_arm1 hr)

/-- Arm 2 candidate iff. -/
theorem certThrough_iff_exists_candidate_arm2
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 7 (arm2Start r))
        (fwd (arm2Start r)) J ↔
      ∃ j ≤ J, Candidate 7 (arm2Start r) r S j :=
  certThrough_iff_exists_candidate (Or.inr rfl) hJ hJS hr
    (by unfold arm2Start arm1Start; omega)
    (repQ_zero_arm2 hr)

end B17SlopeTests

#print axioms B17SlopeTests.hitAt_of_candidate
#print axioms B17SlopeTests.certThrough_of_exists_candidate
#print axioms B17SlopeTests.certThrough_iff_exists_candidate
#print axioms B17SlopeTests.not_candidate_cases
#print axioms B17SlopeTests.certThrough_iff_exists_candidate_arm1
#print axioms B17SlopeTests.certThrough_iff_exists_candidate_arm2
