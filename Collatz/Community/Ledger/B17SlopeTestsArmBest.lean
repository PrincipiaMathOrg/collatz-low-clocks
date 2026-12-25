import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTraversalList

/-!
# B17 slope tests: the arm best through a clock

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  In the source program's bookkeeping
(`arm_category` in n-7ec91daf1c) the category is at most `3`
iff the best candidate ratio over all forward clocks in range
is `< 4`.  The previous slice made the per-clock best a
computable list minimum, `computedBest`.  This slice defines
`armBestThrough J`, the minimum of `computedBest` over clocks
`j ≤ J`, and proves its basic calculus: it is attained at
some clock `≤ J`, it is at most every per-clock best in
range, `armBestThrough J < 4` iff some clock `≤ J` has
`computedBest < 4`, `4 ≤ armBestThrough J` iff every clock
`≤ J` has `4 ≤ computedBest`, it is antitone in `J`, and
`armBestThrough (J + 1)` is the minimum of
`armBestThrough J` and the next clock's best.  Hence, under
the arm hypotheses, slope certification through
`J ≤ min (48, 11 + S)` is exactly `armBestThrough J < 4`
for both arms, with an earliest clock at which the
through-clock best first drops below `4`, and failure of
certification is exactly `4 ≤ armBestThrough J`.

`CategoryLeThreeThrough` below is only this
`armBestThrough J < 4` predicate.  Identification with the
source program's own `arm_category` / `c1 ≤ 3` bookkeeping
is NOT established here (see the audit warning in
n-ffe16efc06); nor is the MarkedRows i=16 composition.
-/

namespace B17SlopeTests

/-- The arm best through clock `J`: the minimum of the
per-clock computed best over clocks `j ≤ J`. -/
noncomputable def armBestThrough (e a r S J : ℕ) : ℚ :=
  ((List.range (J + 1)).map
    fun j => computedBest e a r S j).toFinset.min'
    ⟨computedBest e a r S 0,
      List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨0, by simp, rfl⟩)⟩

/-- The arm best through `J` is attained at some clock
`≤ J`. -/
theorem armBestThrough_mem (e a r S J : ℕ) :
    ∃ j ≤ J, armBestThrough e a r S J =
      computedBest e a r S j := by
  have h := List.mem_toFinset.mp
    (Finset.min'_mem
      (((List.range (J + 1)).map
        fun j => computedBest e a r S j).toFinset)
      ⟨computedBest e a r S 0,
        List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨0, by simp, rfl⟩)⟩)
  obtain ⟨j, hj, hEq⟩ := List.mem_map.mp h
  exact ⟨j, by simpa using List.mem_range.mp hj, hEq.symm⟩

/-- The arm best through `J` is at most the per-clock best
at every clock `≤ J`. -/
theorem armBestThrough_le {e a r S J j : ℕ} (hj : j ≤ J) :
    armBestThrough e a r S J ≤ computedBest e a r S j :=
  Finset.min'_le _ _
    (List.mem_toFinset.mpr
      (List.mem_map.mpr
        ⟨j, List.mem_range.mpr (by omega), rfl⟩))

/-- The arm best through `J` is `< 4` iff some clock
`≤ J` has per-clock best `< 4`. -/
theorem armBestThrough_lt_four_iff {e a r S J : ℕ} :
    armBestThrough e a r S J < 4 ↔
      ∃ j ≤ J, computedBest e a r S j < 4 := by
  constructor
  · intro h
    obtain ⟨j, hjJ, hj⟩ := armBestThrough_mem e a r S J
    exact ⟨j, hjJ, hj ▸ h⟩
  · rintro ⟨j, hjJ, hj⟩
    exact lt_of_le_of_lt (armBestThrough_le hjJ) hj

/-- `4 ≤` the arm best through `J` iff every clock `≤ J`
has `4 ≤` its per-clock best. -/
theorem four_le_armBestThrough_iff {e a r S J : ℕ} :
    4 ≤ armBestThrough e a r S J ↔
      ∀ j ≤ J, 4 ≤ computedBest e a r S j := by
  constructor
  · intro h j hjJ
    exact le_trans h (armBestThrough_le hjJ)
  · intro h
    obtain ⟨j, hjJ, hj⟩ := armBestThrough_mem e a r S J
    exact hj ▸ h j hjJ

/-- The arm best through a later clock is at most the arm
best through an earlier clock. -/
theorem armBestThrough_mono {e a r S J K : ℕ}
    (hJK : J ≤ K) :
    armBestThrough e a r S K ≤ armBestThrough e a r S J := by
  obtain ⟨j, hjJ, hj⟩ := armBestThrough_mem e a r S J
  exact hj ▸ armBestThrough_le (le_trans hjJ hJK)

/-- The arm best through clock `0` is the per-clock best
at clock `0`. -/
theorem armBestThrough_zero (e a r S : ℕ) :
    armBestThrough e a r S 0 = computedBest e a r S 0 :=
  le_antisymm (armBestThrough_le (le_refl 0))
    (by
      obtain ⟨j, hj, hjEq⟩ := armBestThrough_mem e a r S 0
      interval_cases j
      exact hjEq.ge)

/-- Extending the clock range by one takes the minimum
with the next clock's per-clock best. -/
theorem armBestThrough_succ (e a r S J : ℕ) :
    armBestThrough e a r S (J + 1) =
      min (armBestThrough e a r S J)
        (computedBest e a r S (J + 1)) := by
  apply le_antisymm
  · exact le_min (armBestThrough_mono (by omega))
      (armBestThrough_le (le_refl (J + 1)))
  · obtain ⟨j, hjJ, hj⟩ :=
      armBestThrough_mem e a r S (J + 1)
    rcases Nat.lt_or_ge j (J + 1) with hlt | hge
    · have hjJ' : j ≤ J := by omega
      calc min (armBestThrough e a r S J)
              (computedBest e a r S (J + 1))
          ≤ armBestThrough e a r S J := min_le_left _ _
        _ ≤ computedBest e a r S j :=
            armBestThrough_le hjJ'
        _ = armBestThrough e a r S (J + 1) := hj.symm
    · have hjEq : j = J + 1 := by omega
      calc min (armBestThrough e a r S J)
              (computedBest e a r S (J + 1))
          ≤ computedBest e a r S (J + 1) := min_le_right _ _
        _ = armBestThrough e a r S (J + 1) := by
            rw [hj, hjEq]

/-- The through-clock category predicate: the arm best
through `J` is `< 4`.  This is not yet identified with the
source program's `arm_category` value. -/
def CategoryLeThreeThrough (e a r S J : ℕ) : Prop :=
  armBestThrough e a r S J < 4

/-- Slope certification through `J` is exactly
`armBestThrough J < 4`, under the arm hypotheses. -/
theorem certThrough_iff_armBestThrough_lt_four
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000) :
    CertThrough (expOf e a) (fwd a) J ↔
      armBestThrough e a r S J < 4 := by
  rw [certThrough_iff_exists_computedBest_lt_four
    he hJ hJS hr ha h0, armBestThrough_lt_four_iff]

/-- Slope certification through `J` is exactly the
through-clock category predicate, under the arm
hypotheses. -/
theorem certThrough_iff_categoryLeThreeThrough
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000) :
    CertThrough (expOf e a) (fwd a) J ↔
      CategoryLeThreeThrough e a r S J :=
  certThrough_iff_armBestThrough_lt_four he hJ hJS hr ha h0

/-- Arm 1 slope certification iff the arm best through
`J` is `< 4`. -/
theorem certThrough_iff_armBestThrough_lt_four_arm1
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 5 (arm1Start r))
        (fwd (arm1Start r)) J ↔
      armBestThrough 5 (arm1Start r) r S J < 4 :=
  certThrough_iff_armBestThrough_lt_four (Or.inl rfl)
    hJ hJS hr (by unfold arm1Start; omega)
    (repQ_zero_arm1 hr)

/-- Arm 2 slope certification iff the arm best through
`J` is `< 4`. -/
theorem certThrough_iff_armBestThrough_lt_four_arm2
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 7 (arm2Start r))
        (fwd (arm2Start r)) J ↔
      armBestThrough 7 (arm2Start r) r S J < 4 :=
  certThrough_iff_armBestThrough_lt_four (Or.inr rfl)
    hJ hJS hr (by unfold arm2Start arm1Start; omega)
    (repQ_zero_arm2 hr)

/-- Failure of slope certification through `J` is exactly
`4 ≤ armBestThrough J`, under the arm hypotheses. -/
theorem not_certThrough_iff_four_le_armBestThrough
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000) :
    ¬ CertThrough (expOf e a) (fwd a) J ↔
      4 ≤ armBestThrough e a r S J := by
  rw [certThrough_iff_armBestThrough_lt_four
    he hJ hJS hr ha h0]
  exact not_lt

/-- If slope certification through `J` holds (under the
arm hypotheses), the arm best first drops below `4` at
some clock `≤ J`. -/
theorem exists_earliest_armBestThrough_lt_four_of_certThrough
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000)
    (hcert : CertThrough (expOf e a) (fwd a) J) :
    ∃ j ≤ J, armBestThrough e a r S j < 4 ∧
      ∀ i < j, 4 ≤ armBestThrough e a r S i := by
  obtain ⟨j, hjJ, hj, hbefore⟩ :=
    exists_earliest_computedBest_lt_four_of_certThrough
      he hJ hJS hr ha h0 hcert
  refine ⟨j, hjJ,
    lt_of_le_of_lt (armBestThrough_le (le_refl j)) hj, ?_⟩
  intro i hi
  rw [four_le_armBestThrough_iff]
  intro k hk
  exact hbefore k (lt_of_le_of_lt hk hi)

end B17SlopeTests

#print axioms B17SlopeTests.armBestThrough_mem
#print axioms B17SlopeTests.armBestThrough_le
#print axioms B17SlopeTests.armBestThrough_lt_four_iff
#print axioms B17SlopeTests.four_le_armBestThrough_iff
#print axioms B17SlopeTests.armBestThrough_mono
#print axioms B17SlopeTests.armBestThrough_zero
#print axioms B17SlopeTests.armBestThrough_succ
#print axioms B17SlopeTests.certThrough_iff_armBestThrough_lt_four
#print axioms B17SlopeTests.certThrough_iff_categoryLeThreeThrough
#print axioms B17SlopeTests.certThrough_iff_armBestThrough_lt_four_arm1
#print axioms B17SlopeTests.certThrough_iff_armBestThrough_lt_four_arm2
#print axioms B17SlopeTests.not_certThrough_iff_four_le_armBestThrough
#print axioms B17SlopeTests.exists_earliest_armBestThrough_lt_four_of_certThrough
