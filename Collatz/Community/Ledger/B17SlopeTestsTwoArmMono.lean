import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArm

/-!
# B17 slope tests: two-arm monotonicity and category predicates

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slice combined the two arms
into `twoArmBest` (minimum) and `twoArmWorst` (maximum) of
the arms' through-clock bests, with either-arm certification
iff `twoArmBest < 4` and both-arm certification iff
`twoArmWorst < 4`.  This slice adds the order calculus:
`twoArmBest ≤ twoArmWorst`, both are antitone in the clock,
`4 ≤ twoArmWorst` iff some arm's best is `≥ 4`, either- and
both-arm certification are monotone in the clock, both-arm
implies either-arm, failure of both-arm certification is
exactly `4 ≤ twoArmWorst`, and there is an earliest clock
at which the two-arm worst first drops below `4`.  The
either/both category predicates below are only the
`twoArmBest < 4` / `twoArmWorst < 4` predicates.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- The either-arm category predicate through `J`: the
two-arm best is `< 4`.  This is not yet identified with the
source program's `arm_category` value. -/
def EitherCategoryLeThreeThrough (r S J : ℕ) : Prop :=
  twoArmBest r S J < 4

/-- The both-arm category predicate through `J`: the
two-arm worst is `< 4`.  This is not yet identified with
the source program's `arm_category` value. -/
def BothCategoryLeThreeThrough (r S J : ℕ) : Prop :=
  twoArmWorst r S J < 4

/-- The two-arm best is at most the two-arm worst. -/
theorem twoArmBest_le_twoArmWorst (r S J : ℕ) :
    twoArmBest r S J ≤ twoArmWorst r S J :=
  le_trans (twoArmBest_le_arm1 r S J)
    (arm1_le_twoArmWorst r S J)

/-- The two-arm worst is attained by one of the arms. -/
theorem twoArmWorst_eq_arm1_or_arm2 (r S J : ℕ) :
    twoArmWorst r S J =
        armBestThrough 5 (arm1Start r) r S J ∨
      twoArmWorst r S J =
        armBestThrough 7 (arm2Start r) r S J :=
  max_choice _ _

/-- The two-arm worst through a later clock is at most
the two-arm worst through an earlier clock. -/
theorem twoArmWorst_mono {r S J K : ℕ} (hJK : J ≤ K) :
    twoArmWorst r S K ≤ twoArmWorst r S J :=
  max_le_max (armBestThrough_mono hJK)
    (armBestThrough_mono hJK)

/-- `4 ≤` the two-arm worst iff some arm's best is
`≥ 4`. -/
theorem four_le_twoArmWorst_iff {r S J : ℕ} :
    4 ≤ twoArmWorst r S J ↔
      4 ≤ armBestThrough 5 (arm1Start r) r S J ∨
        4 ≤ armBestThrough 7 (arm2Start r) r S J :=
  le_max_iff

/-- If the two-arm worst is `< 4`, so is the two-arm
best. -/
theorem twoArmBest_lt_four_of_twoArmWorst_lt_four
    {r S J : ℕ} (h : twoArmWorst r S J < 4) :
    twoArmBest r S J < 4 :=
  lt_of_le_of_lt (twoArmBest_le_twoArmWorst r S J) h

/-- Either-arm certification is monotone in the clock. -/
theorem eitherCertThrough_mono {r J K : ℕ} (hJK : J ≤ K)
    (h : EitherCertThrough r J) : EitherCertThrough r K := by
  unfold EitherCertThrough at h ⊢
  rcases h with h | h
  · exact Or.inl (certThrough_mono _ _ hJK h)
  · exact Or.inr (certThrough_mono _ _ hJK h)

/-- Both-arm certification is monotone in the clock. -/
theorem bothCertThrough_mono {r J K : ℕ} (hJK : J ≤ K)
    (h : BothCertThrough r J) : BothCertThrough r K := by
  unfold BothCertThrough at h ⊢
  exact ⟨certThrough_mono _ _ hJK h.1,
    certThrough_mono _ _ hJK h.2⟩

/-- Both-arm certification implies either-arm
certification. -/
theorem eitherCertThrough_of_bothCertThrough {r J : ℕ}
    (h : BothCertThrough r J) : EitherCertThrough r J := by
  unfold BothCertThrough at h
  unfold EitherCertThrough
  exact Or.inl h.1

/-- Either-arm certification through `J` is exactly the
either-arm category predicate, under the arm
hypotheses. -/
theorem eitherCertThrough_iff_eitherCategoryLeThreeThrough
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    EitherCertThrough r J ↔
      EitherCategoryLeThreeThrough r S J :=
  eitherCertThrough_iff_twoArmBest_lt_four hr hJ hJS

/-- Both-arm certification through `J` is exactly the
both-arm category predicate, under the arm hypotheses. -/
theorem bothCertThrough_iff_bothCategoryLeThreeThrough
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    BothCertThrough r J ↔
      BothCategoryLeThreeThrough r S J :=
  bothCertThrough_iff_twoArmWorst_lt_four hr hJ hJS

/-- Failure of both-arm certification through `J` is
exactly `4 ≤ twoArmWorst r S J`, under the arm
hypotheses. -/
theorem not_bothCertThrough_iff_four_le_twoArmWorst
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    ¬ BothCertThrough r J ↔ 4 ≤ twoArmWorst r S J := by
  rw [bothCertThrough_iff_twoArmWorst_lt_four hr hJ hJS]
  exact not_lt

/-- Failure of both-arm certification through `J` is
exactly some arm's best being `≥ 4`, under the arm
hypotheses. -/
theorem not_bothCertThrough_iff_arm
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    ¬ BothCertThrough r J ↔
      4 ≤ armBestThrough 5 (arm1Start r) r S J ∨
        4 ≤ armBestThrough 7 (arm2Start r) r S J := by
  rw [not_bothCertThrough_iff_four_le_twoArmWorst
    hr hJ hJS, four_le_twoArmWorst_iff]

/-- If both-arm certification through `J` holds, the
two-arm worst first drops below `4` at some clock
`≤ J`. -/
theorem exists_earliest_twoArmWorst_lt_four_of_bothCertThrough
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (h : BothCertThrough r J) :
    ∃ j ≤ J, twoArmWorst r S j < 4 ∧
      ∀ i < j, 4 ≤ twoArmWorst r S i := by
  have hJ4 : twoArmWorst r S J < 4 :=
    (bothCertThrough_iff_twoArmWorst_lt_four hr hJ hJS).mp h
  classical
  have hex : ∃ j, twoArmWorst r S j < 4 := ⟨J, hJ4⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · by_contra hgt
    push Not at hgt
    exact absurd (Nat.find_min' hex hJ4) (by omega)
  · intro i hi
    exact not_lt.mp (Nat.find_min hex hi)

/-- Source parameterization: for
`r = 230 + 256 * low + 65536 * t` with `low < 256`,
`S ≥ 26`, `r < 2 ^ S` and `J ≤ min 48 (11 + S)`,
both-arm certification through `J` is exactly
`twoArmWorst r S J < 4`. -/
theorem bothCertThrough_iff_twoArmWorst_lt_four_param
    {low t S J : ℕ} (_hlow : low < 256) (_hS : 26 ≤ S)
    (_hrS : 230 + 256 * low + 65536 * t < 2 ^ S)
    (hJ : J ≤ min 48 (11 + S)) :
    BothCertThrough (230 + 256 * low + 65536 * t) J ↔
      twoArmWorst (230 + 256 * low + 65536 * t) S J < 4 :=
  bothCertThrough_iff_twoArmWorst_lt_four (by omega)
    (le_trans hJ (min_le_left _ _))
    (le_trans hJ (min_le_right _ _))

/-- Source parameterization, failure form: under the
same hypotheses, failure of both-arm certification is
exactly some arm's through-clock best being `≥ 4`. -/
theorem not_bothCertThrough_iff_param
    {low t S J : ℕ} (_hlow : low < 256) (_hS : 26 ≤ S)
    (_hrS : 230 + 256 * low + 65536 * t < 2 ^ S)
    (hJ : J ≤ min 48 (11 + S)) :
    ¬ BothCertThrough (230 + 256 * low + 65536 * t) J ↔
      4 ≤ armBestThrough 5
            (arm1Start (230 + 256 * low + 65536 * t))
            (230 + 256 * low + 65536 * t) S J ∨
        4 ≤ armBestThrough 7
            (arm2Start (230 + 256 * low + 65536 * t))
            (230 + 256 * low + 65536 * t) S J :=
  not_bothCertThrough_iff_arm (by omega)
    (le_trans hJ (min_le_left _ _))
    (le_trans hJ (min_le_right _ _))

end B17SlopeTests

#print axioms B17SlopeTests.twoArmBest_le_twoArmWorst
#print axioms B17SlopeTests.twoArmWorst_eq_arm1_or_arm2
#print axioms B17SlopeTests.twoArmWorst_mono
#print axioms B17SlopeTests.four_le_twoArmWorst_iff
#print axioms B17SlopeTests.twoArmBest_lt_four_of_twoArmWorst_lt_four
#print axioms B17SlopeTests.eitherCertThrough_mono
#print axioms B17SlopeTests.bothCertThrough_mono
#print axioms B17SlopeTests.eitherCertThrough_of_bothCertThrough
#print axioms B17SlopeTests.eitherCertThrough_iff_eitherCategoryLeThreeThrough
#print axioms B17SlopeTests.bothCertThrough_iff_bothCategoryLeThreeThrough
#print axioms B17SlopeTests.not_bothCertThrough_iff_four_le_twoArmWorst
#print axioms B17SlopeTests.not_bothCertThrough_iff_arm
#print axioms B17SlopeTests.exists_earliest_twoArmWorst_lt_four_of_bothCertThrough
#print axioms B17SlopeTests.bothCertThrough_iff_twoArmWorst_lt_four_param
#print axioms B17SlopeTests.not_bothCertThrough_iff_param
