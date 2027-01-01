import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsArmBest

/-!
# B17 slope tests: the two arms combined

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slice gave, for each arm
separately, slope certification through `J ≤ min (48, 11 + S)`
iff that arm's through-clock best `armBestThrough` is `< 4`.
This slice combines the two arms: `twoArmBest r S J` is the
minimum of the two arms' through-clock bests, and
`twoArmWorst r S J` is their maximum.  Either-arm
certification through `J` is exactly `twoArmBest r S J < 4`;
both-arm certification is exactly `twoArmWorst r S J < 4`;
failure of either-arm certification is exactly
`4 ≤ twoArmBest r S J`, i.e. both arms' bests are `≥ 4`.
There is an earliest clock at which the two-arm best first
drops below `4`.  The source parameterization
`r = 230 + 256 * low + 65536 * t`, `low < 256`, `S ≥ 26`,
`r < 2 ^ S`, `J ≤ min 48 (11 + S)` is packaged as a
corollary.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- The two-arm best through clock `J`: the minimum of the
two arms' through-clock bests. -/
noncomputable def twoArmBest (r S J : ℕ) : ℚ :=
  min (armBestThrough 5 (arm1Start r) r S J)
    (armBestThrough 7 (arm2Start r) r S J)

/-- The two-arm worst through clock `J`: the maximum of the
two arms' through-clock bests. -/
noncomputable def twoArmWorst (r S J : ℕ) : ℚ :=
  max (armBestThrough 5 (arm1Start r) r S J)
    (armBestThrough 7 (arm2Start r) r S J)

/-- Either-arm slope certification through `J`. -/
def EitherCertThrough (r J : ℕ) : Prop :=
  CertThrough (expOf 5 (arm1Start r)) (fwd (arm1Start r)) J ∨
    CertThrough (expOf 7 (arm2Start r)) (fwd (arm2Start r)) J

/-- Both-arm slope certification through `J`. -/
def BothCertThrough (r J : ℕ) : Prop :=
  CertThrough (expOf 5 (arm1Start r)) (fwd (arm1Start r)) J ∧
    CertThrough (expOf 7 (arm2Start r)) (fwd (arm2Start r)) J

theorem twoArmBest_le_arm1 (r S J : ℕ) :
    twoArmBest r S J ≤
      armBestThrough 5 (arm1Start r) r S J :=
  min_le_left _ _

theorem twoArmBest_le_arm2 (r S J : ℕ) :
    twoArmBest r S J ≤
      armBestThrough 7 (arm2Start r) r S J :=
  min_le_right _ _

theorem arm1_le_twoArmWorst (r S J : ℕ) :
    armBestThrough 5 (arm1Start r) r S J ≤
      twoArmWorst r S J :=
  le_max_left _ _

theorem arm2_le_twoArmWorst (r S J : ℕ) :
    armBestThrough 7 (arm2Start r) r S J ≤
      twoArmWorst r S J :=
  le_max_right _ _

/-- The two-arm best is attained by one of the arms. -/
theorem twoArmBest_eq_arm1_or_arm2 (r S J : ℕ) :
    twoArmBest r S J =
        armBestThrough 5 (arm1Start r) r S J ∨
      twoArmBest r S J =
        armBestThrough 7 (arm2Start r) r S J :=
  min_choice _ _

/-- The two-arm best is `< 4` iff some arm's best is. -/
theorem twoArmBest_lt_four_iff {r S J : ℕ} :
    twoArmBest r S J < 4 ↔
      armBestThrough 5 (arm1Start r) r S J < 4 ∨
        armBestThrough 7 (arm2Start r) r S J < 4 :=
  min_lt_iff

/-- `4 ≤` the two-arm best iff both arms' bests are `≥ 4`. -/
theorem four_le_twoArmBest_iff {r S J : ℕ} :
    4 ≤ twoArmBest r S J ↔
      4 ≤ armBestThrough 5 (arm1Start r) r S J ∧
        4 ≤ armBestThrough 7 (arm2Start r) r S J :=
  le_min_iff

/-- The two-arm worst is `< 4` iff both arms' bests are. -/
theorem twoArmWorst_lt_four_iff {r S J : ℕ} :
    twoArmWorst r S J < 4 ↔
      armBestThrough 5 (arm1Start r) r S J < 4 ∧
        armBestThrough 7 (arm2Start r) r S J < 4 :=
  max_lt_iff

/-- The two-arm best through a later clock is at most the
two-arm best through an earlier clock. -/
theorem twoArmBest_mono {r S J K : ℕ} (hJK : J ≤ K) :
    twoArmBest r S K ≤ twoArmBest r S J :=
  min_le_min (armBestThrough_mono hJK)
    (armBestThrough_mono hJK)

/-- Either-arm certification through `J` is exactly
`twoArmBest r S J < 4`, under the arm hypotheses. -/
theorem eitherCertThrough_iff_twoArmBest_lt_four
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    EitherCertThrough r J ↔ twoArmBest r S J < 4 := by
  unfold EitherCertThrough
  rw [certThrough_iff_armBestThrough_lt_four_arm1 hr hJ hJS,
    certThrough_iff_armBestThrough_lt_four_arm2 hr hJ hJS,
    twoArmBest_lt_four_iff]

/-- Both-arm certification through `J` is exactly
`twoArmWorst r S J < 4`, under the arm hypotheses. -/
theorem bothCertThrough_iff_twoArmWorst_lt_four
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    BothCertThrough r J ↔ twoArmWorst r S J < 4 := by
  unfold BothCertThrough
  rw [certThrough_iff_armBestThrough_lt_four_arm1 hr hJ hJS,
    certThrough_iff_armBestThrough_lt_four_arm2 hr hJ hJS,
    twoArmWorst_lt_four_iff]

/-- Failure of either-arm certification through `J` is
exactly `4 ≤ twoArmBest r S J`, under the arm hypotheses. -/
theorem not_eitherCertThrough_iff_four_le_twoArmBest
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    ¬ EitherCertThrough r J ↔ 4 ≤ twoArmBest r S J := by
  rw [eitherCertThrough_iff_twoArmBest_lt_four hr hJ hJS]
  exact not_lt

/-- If either-arm certification through `J` holds, the
two-arm best first drops below `4` at some clock `≤ J`. -/
theorem exists_earliest_twoArmBest_lt_four_of_eitherCertThrough
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (h : EitherCertThrough r J) :
    ∃ j ≤ J, twoArmBest r S j < 4 ∧
      ∀ i < j, 4 ≤ twoArmBest r S i := by
  have hJ4 : twoArmBest r S J < 4 :=
    (eitherCertThrough_iff_twoArmBest_lt_four hr hJ hJS).mp h
  classical
  have hex : ∃ j, twoArmBest r S j < 4 := ⟨J, hJ4⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · by_contra hgt
    push Not at hgt
    exact absurd (Nat.find_min' hex hJ4) (by omega)
  · intro i hi
    exact not_lt.mp (Nat.find_min hex hi)

/-- Source parameterization: for
`r = 230 + 256 * low + 65536 * t` with `low < 256`,
`S ≥ 26`, `r < 2 ^ S` and `J ≤ min 48 (11 + S)`,
either-arm certification through `J` is exactly
`twoArmBest r S J < 4`. -/
theorem eitherCertThrough_iff_twoArmBest_lt_four_param
    {low t S J : ℕ} (_hlow : low < 256) (_hS : 26 ≤ S)
    (_hrS : 230 + 256 * low + 65536 * t < 2 ^ S)
    (hJ : J ≤ min 48 (11 + S)) :
    EitherCertThrough (230 + 256 * low + 65536 * t) J ↔
      twoArmBest (230 + 256 * low + 65536 * t) S J < 4 :=
  eitherCertThrough_iff_twoArmBest_lt_four (by omega)
    (le_trans hJ (min_le_left _ _))
    (le_trans hJ (min_le_right _ _))

/-- Source parameterization, failure form: under the same
hypotheses, failure of either-arm certification is exactly
both arms' through-clock bests being `≥ 4`. -/
theorem not_eitherCertThrough_iff_param
    {low t S J : ℕ} (_hlow : low < 256) (_hS : 26 ≤ S)
    (_hrS : 230 + 256 * low + 65536 * t < 2 ^ S)
    (hJ : J ≤ min 48 (11 + S)) :
    ¬ EitherCertThrough (230 + 256 * low + 65536 * t) J ↔
      4 ≤ armBestThrough 5
            (arm1Start (230 + 256 * low + 65536 * t))
            (230 + 256 * low + 65536 * t) S J ∧
        4 ≤ armBestThrough 7
            (arm2Start (230 + 256 * low + 65536 * t))
            (230 + 256 * low + 65536 * t) S J := by
  rw [not_eitherCertThrough_iff_four_le_twoArmBest (by omega)
    (le_trans hJ (min_le_left _ _))
    (le_trans hJ (min_le_right _ _)), four_le_twoArmBest_iff]

end B17SlopeTests

#print axioms B17SlopeTests.twoArmBest_le_arm1
#print axioms B17SlopeTests.twoArmBest_le_arm2
#print axioms B17SlopeTests.arm1_le_twoArmWorst
#print axioms B17SlopeTests.arm2_le_twoArmWorst
#print axioms B17SlopeTests.twoArmBest_eq_arm1_or_arm2
#print axioms B17SlopeTests.twoArmBest_lt_four_iff
#print axioms B17SlopeTests.four_le_twoArmBest_iff
#print axioms B17SlopeTests.twoArmWorst_lt_four_iff
#print axioms B17SlopeTests.twoArmBest_mono
#print axioms B17SlopeTests.eitherCertThrough_iff_twoArmBest_lt_four
#print axioms B17SlopeTests.bothCertThrough_iff_twoArmWorst_lt_four
#print axioms B17SlopeTests.not_eitherCertThrough_iff_four_le_twoArmBest
#print axioms B17SlopeTests.exists_earliest_twoArmBest_lt_four_of_eitherCertThrough
#print axioms B17SlopeTests.eitherCertThrough_iff_twoArmBest_lt_four_param
#print axioms B17SlopeTests.not_eitherCertThrough_iff_param
