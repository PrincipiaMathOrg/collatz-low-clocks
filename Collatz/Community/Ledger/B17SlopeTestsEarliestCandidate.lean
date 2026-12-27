import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsCandidateIff

/-!
# B17 slope tests: earliest candidate assembly

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and the definitions in n-7ec91daf1c.  Packages the abstract
candidate iff of `B17SlopeTestsCandidateIff` in the form a
traversal identification will consume: a candidate carries
cleared-denominator prune inequalities and a both-ratios
maximum `< 4`; candidate existence through `J` is monotone
in `J` and yields an earliest candidate clock, before which
every clock is classified (slope in `(4, 6)` with the residue
test failing, or slope `> 6`); and conversely a slope hit
with the representative bound is a candidate.  Hence, under
the arm hypotheses, `CertThrough` through
`J ≤ min (48, 11 + S)` holds iff an earliest candidate exists
at some clock `≤ J` with that before-classification.

Remaining open: identification with the actual pruned
backward-tree traversal (visit order, depth/word validity
beyond depth one, `c1 ≤ 3` identification) and the full
concrete certificate iff.
-/

namespace B17SlopeTests

/-- A candidate carries the cleared prune inequalities and
the both-ratios maximum bound, in root or child form. -/
theorem candidate_cleared {e a r S j : ℕ}
    (h : Candidate e a r S j) :
    (max (repRatio (baseB r) a j)
        ((393218 * pairWidth e a S j : ℚ) / widthN S) < 4 ∧
      393218 * fwd a j ≤ 4 * baseB r ∧
      393218 * pairWidth e a S j ≤ 4 * widthN S) ∨
    (fwd a j % 3 = 2 ∧
      ∃ u : ℕ, Odd u ∧ 3 * u + 1 = 2 * fwd a j ∧
        max ((393218 * u : ℚ) / baseB r)
          ((393218 * childWidth e a S j : ℚ) /
            widthN S) < 4 ∧
        393218 * u ≤ 4 * baseB r ∧
        393218 * childWidth e a S j ≤ 4 * widthN S) := by
  rcases h with ⟨hrep, hwidth⟩ |
    ⟨hres, u, huodd, hu, hrep, hwidth⟩
  · left
    have hrep4 : repRatio (baseB r) a j < 4 := by
      linarith [hrep]
    have hrep' :
        (393218 * fwd a j : ℚ) / baseB r < 4 := hrep4
    exact ⟨max_lt hrep4 hwidth,
      prune_of_ratio_lt (baseB_pos r) hrep',
      prune_of_ratio_lt (widthN_pos S) hwidth⟩
  · right
    have hrep4 : (393218 * u : ℚ) / baseB r < 4 := by
      linarith [hrep]
    exact ⟨hres, u, huodd, hu, max_lt hrep4 hwidth,
      prune_of_ratio_lt (baseB_pos r) hrep4,
      prune_of_ratio_lt (widthN_pos S) hwidth⟩

/-- A slope hit with the representative bound (root form, or
child form via the depth-one child) is a candidate. -/
theorem candidate_of_hitAt {e a r S j : ℕ}
    (hjS : j ≤ 11 + S)
    (hhit : HitAt (expOf e a) (fwd a) j)
    (hrep : repRatio (baseB r) a j < 3902 / 1000 ∨
      (fwd a j % 3 = 2 ∧
        ∃ u : ℕ, Odd u ∧ 3 * u + 1 = 2 * fwd a j ∧
          (393218 * u : ℚ) / baseB r < 3902 / 1000)) :
    Candidate e a r S j := by
  rcases hhit with hroot | ⟨hres, hchild⟩
  · rcases hrep with hrep | ⟨hres, u, huodd, hu, hrep⟩
    · left
      refine ⟨hrep, ?_⟩
      rw [width_ratio_root hjS]
      exact hroot
    · right
      refine ⟨hres, u, huodd, hu, hrep, ?_⟩
      rw [width_ratio_child hjS]
      linarith [hroot]
  · rcases hrep with hrep | ⟨-, u, huodd, hu, hrep⟩
    · by_cases hroot : slope (expOf e a j) j < 4
      · left
        refine ⟨hrep, ?_⟩
        rw [width_ratio_root hjS]
        exact hroot
      · right
        obtain ⟨u, huodd, hu, -⟩ :=
          child_of_mod_three_eq_two hres
        refine ⟨hres, u, huodd, hu, ?_, ?_⟩
        · have hrep' :
              (393218 * fwd a j : ℚ) / baseB r <
                3902 / 1000 := hrep
          have hB : (0 : ℚ) < baseB r := by
            exact_mod_cast baseB_pos r
          rw [div_lt_iff₀ hB] at hrep' ⊢
          have hu' : (3 : ℚ) * u + 1 = 2 * fwd a j := by
            exact_mod_cast hu
          nlinarith [hrep', hu', hB]
        · rw [width_ratio_child hjS]
          linarith [hchild]
    · right
      refine ⟨hres, u, huodd, hu, hrep, ?_⟩
      rw [width_ratio_child hjS]
      linarith [hchild]

/-- Candidate existence through `J` is monotone in `J`. -/
theorem exists_candidate_mono {e a r S J J' : ℕ}
    (hJJ : J ≤ J')
    (h : ∃ j ≤ J, Candidate e a r S j) :
    ∃ j ≤ J', Candidate e a r S j := by
  obtain ⟨j, hjJ, hj⟩ := h
  exact ⟨j, le_trans hjJ hJJ, hj⟩

/-- Candidate existence through `J` yields an earliest
candidate clock `≤ J`. -/
theorem exists_earliest_candidate {e a r S J : ℕ}
    (h : ∃ j ≤ J, Candidate e a r S j) :
    ∃ j ≤ J, Candidate e a r S j ∧
      ∀ i < j, ¬ Candidate e a r S i := by
  classical
  obtain ⟨j, hjJ, hj⟩ := h
  have hex : ∃ k, Candidate e a r S k := ⟨j, hj⟩
  exact ⟨Nat.find hex,
    le_trans (Nat.find_min' hex hj) hjJ,
    Nat.find_spec hex,
    fun i hi => Nat.find_min hex hi⟩

/-- Before an earliest candidate (under the arm hypotheses),
every clock is classified: slope in `(4, 6)` with the
residue test failing, or slope `> 6`. -/
theorem earliest_candidate_cases_before
    {e a r S J j : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000)
    (hjJ : j ≤ J)
    (hearly : ∀ i < j, ¬ Candidate e a r S i) :
    ∀ i < j,
      (4 < slope (expOf e a i) i ∧
          slope (expOf e a i) i < 6 ∧
          fwd a i % 3 ≠ 2) ∨
        6 < slope (expOf e a i) i := by
  intro i hi
  have hiJ : i ≤ J := le_trans (le_of_lt hi) hjJ
  have hnone : ¬ ∃ k ≤ i, Candidate e a r S k := by
    rintro ⟨k, hki, hk⟩
    exact hearly k (lt_of_le_of_lt hki hi) hk
  exact not_candidate_cases he (le_trans hiJ hJ)
    (le_trans hiJ hJS) hr ha h0 hnone i le_rfl

/-- Earliest-candidate form of the candidate iff, under the
arm hypotheses. -/
theorem certThrough_iff_earliest_candidate
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000) :
    CertThrough (expOf e a) (fwd a) J ↔
      ∃ j ≤ J, Candidate e a r S j ∧
        (∀ i < j, ¬ Candidate e a r S i) ∧
        ∀ i < j,
          (4 < slope (expOf e a i) i ∧
              slope (expOf e a i) i < 6 ∧
              fwd a i % 3 ≠ 2) ∨
            6 < slope (expOf e a i) i := by
  constructor
  · intro hcert
    have hex : ∃ j ≤ J, Candidate e a r S j :=
      (certThrough_iff_exists_candidate
        he hJ hJS hr ha h0).mp hcert
    obtain ⟨j, hjJ, hj, hearly⟩ :=
      exists_earliest_candidate hex
    exact ⟨j, hjJ, hj, hearly,
      earliest_candidate_cases_before he hJ hJS hr ha h0
        hjJ hearly⟩
  · rintro ⟨j, hjJ, hj, -, -⟩
    exact certThrough_of_exists_candidate hJS ⟨j, hjJ, hj⟩

/-- Arm 1 earliest-candidate iff. -/
theorem certThrough_iff_earliest_candidate_arm1
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 5 (arm1Start r))
        (fwd (arm1Start r)) J ↔
      ∃ j ≤ J, Candidate 5 (arm1Start r) r S j ∧
        (∀ i < j, ¬ Candidate 5 (arm1Start r) r S i) ∧
        ∀ i < j,
          (4 < slope (expOf 5 (arm1Start r) i) i ∧
              slope (expOf 5 (arm1Start r) i) i < 6 ∧
              fwd (arm1Start r) i % 3 ≠ 2) ∨
            6 < slope (expOf 5 (arm1Start r) i) i :=
  certThrough_iff_earliest_candidate (Or.inl rfl) hJ hJS hr
    (by unfold arm1Start; omega) (repQ_zero_arm1 hr)

/-- Arm 2 earliest-candidate iff. -/
theorem certThrough_iff_earliest_candidate_arm2
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 7 (arm2Start r))
        (fwd (arm2Start r)) J ↔
      ∃ j ≤ J, Candidate 7 (arm2Start r) r S j ∧
        (∀ i < j, ¬ Candidate 7 (arm2Start r) r S i) ∧
        ∀ i < j,
          (4 < slope (expOf 7 (arm2Start r) i) i ∧
              slope (expOf 7 (arm2Start r) i) i < 6 ∧
              fwd (arm2Start r) i % 3 ≠ 2) ∨
            6 < slope (expOf 7 (arm2Start r) i) i :=
  certThrough_iff_earliest_candidate (Or.inr rfl) hJ hJS hr
    (by unfold arm2Start arm1Start; omega)
    (repQ_zero_arm2 hr)

end B17SlopeTests

#print axioms B17SlopeTests.candidate_cleared
#print axioms B17SlopeTests.candidate_of_hitAt
#print axioms B17SlopeTests.exists_candidate_mono
#print axioms B17SlopeTests.exists_earliest_candidate
#print axioms B17SlopeTests.earliest_candidate_cases_before
#print axioms B17SlopeTests.certThrough_iff_earliest_candidate
#print axioms B17SlopeTests.certThrough_iff_earliest_candidate_arm1
#print axioms B17SlopeTests.certThrough_iff_earliest_candidate_arm2
