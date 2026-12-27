import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmMono

/-!
# B17 slope tests: two-arm certification trichotomy

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slices combined the two arms
into `twoArmBest` (minimum) and `twoArmWorst` (maximum) of
the arms' through-clock bests, with either-arm certification
iff `twoArmBest < 4` and both-arm certification iff
`twoArmWorst < 4`.  This slice packages the resulting
trichotomy: through any clock, exactly one of neither arm,
exactly one arm, or both arms certify.  The count of
certifying arms is `0` iff `4 ≤ twoArmBest`, `1` iff
`twoArmBest < 4 ≤ twoArmWorst`, and `2` iff
`twoArmWorst < 4`; the count is monotone in the clock.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- Neither arm certifies through `J`. -/
def NeitherCertThrough (r J : ℕ) : Prop :=
  ¬ EitherCertThrough r J

/-- Exactly one arm certifies through `J`. -/
def ExactlyOneCertThrough (r J : ℕ) : Prop :=
  EitherCertThrough r J ∧ ¬ BothCertThrough r J

/-- The number of arms whose through-clock best is `< 4`. -/
noncomputable def twoArmCertCount (r S J : ℕ) : ℕ :=
  (if armBestThrough 5 (arm1Start r) r S J < 4 then 1 else 0) +
    (if armBestThrough 7 (arm2Start r) r S J < 4 then 1 else 0)

/-- At most two arms certify. -/
theorem twoArmCertCount_le_two (r S J : ℕ) :
    twoArmCertCount r S J ≤ 2 := by
  unfold twoArmCertCount
  split_ifs <;> omega

/-- The certifying-arm count is `0`, `1`, or `2`. -/
theorem twoArmCertCount_trichotomy (r S J : ℕ) :
    twoArmCertCount r S J = 0 ∨
      twoArmCertCount r S J = 1 ∨
        twoArmCertCount r S J = 2 := by
  have h := twoArmCertCount_le_two r S J
  omega

/-- The count is `0` iff `4 ≤ twoArmBest`. -/
theorem twoArmCertCount_eq_zero_iff {r S J : ℕ} :
    twoArmCertCount r S J = 0 ↔ 4 ≤ twoArmBest r S J := by
  by_cases h1 : armBestThrough 5 (arm1Start r) r S J < 4 <;>
    by_cases h2 : armBestThrough 7 (arm2Start r) r S J < 4 <;>
    simp_all [twoArmCertCount, four_le_twoArmBest_iff]

/-- The count is `2` iff `twoArmWorst < 4`. -/
theorem twoArmCertCount_eq_two_iff {r S J : ℕ} :
    twoArmCertCount r S J = 2 ↔ twoArmWorst r S J < 4 := by
  by_cases h1 : armBestThrough 5 (arm1Start r) r S J < 4 <;>
    by_cases h2 : armBestThrough 7 (arm2Start r) r S J < 4 <;>
    simp [twoArmCertCount, h1, h2, twoArmWorst_lt_four_iff]

/-- The count is `1` iff `twoArmBest < 4 ≤ twoArmWorst`. -/
theorem twoArmCertCount_eq_one_iff {r S J : ℕ} :
    twoArmCertCount r S J = 1 ↔
      twoArmBest r S J < 4 ∧ 4 ≤ twoArmWorst r S J := by
  by_cases h1 : armBestThrough 5 (arm1Start r) r S J < 4 <;>
    by_cases h2 : armBestThrough 7 (arm2Start r) r S J < 4 <;>
    simp [twoArmCertCount, h1, h2, twoArmBest_lt_four_iff, four_le_twoArmWorst_iff] <;>
    first
      | exact Or.inl (not_lt.mp h1)
      | exact Or.inr (not_lt.mp h2)

/-- The certifying-arm count is monotone in the clock. -/
theorem twoArmCertCount_mono {r S J K : ℕ} (hJK : J ≤ K) :
    twoArmCertCount r S J ≤ twoArmCertCount r S K := by
  have key : ∀ x y : ℚ, y ≤ x →
      (if x < 4 then 1 else 0) ≤ (if y < 4 then 1 else 0) := by
    intro x y hyx
    split_ifs with hx hy
    · omega
    · exact absurd (lt_of_le_of_lt hyx hx) hy
    · omega
    · omega
  unfold twoArmCertCount
  exact Nat.add_le_add
    (key _ _ (armBestThrough_mono hJK))
    (key _ _ (armBestThrough_mono hJK))

/-- Neither-arm certification is exactly count `0`, under
the arm hypotheses. -/
theorem neitherCertThrough_iff_count_eq_zero
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    NeitherCertThrough r J ↔ twoArmCertCount r S J = 0 := by
  unfold NeitherCertThrough
  rw [not_eitherCertThrough_iff_four_le_twoArmBest hr hJ hJS,
    ← twoArmCertCount_eq_zero_iff]

/-- Exactly-one-arm certification is exactly count `1`,
under the arm hypotheses. -/
theorem exactlyOneCertThrough_iff_count_eq_one
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    ExactlyOneCertThrough r J ↔ twoArmCertCount r S J = 1 := by
  unfold ExactlyOneCertThrough
  rw [eitherCertThrough_iff_twoArmBest_lt_four hr hJ hJS,
    not_bothCertThrough_iff_four_le_twoArmWorst hr hJ hJS,
    ← twoArmCertCount_eq_one_iff]

/-- Either-arm certification is exactly a positive count,
under the arm hypotheses. -/
theorem eitherCertThrough_iff_count_pos
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    EitherCertThrough r J ↔ 0 < twoArmCertCount r S J := by
  rw [eitherCertThrough_iff_twoArmBest_lt_four hr hJ hJS]
  constructor
  · intro h
    by_contra hpos
    push Not at hpos
    have h0 : twoArmCertCount r S J = 0 := by omega
    have h4 : 4 ≤ twoArmBest r S J :=
      twoArmCertCount_eq_zero_iff.mp h0
    linarith
  · intro hpos
    by_contra hlt
    push Not at hlt
    have h0 : twoArmCertCount r S J = 0 :=
      twoArmCertCount_eq_zero_iff.mpr hlt
    omega

/-- Both-arm certification is exactly count `2`, under the
arm hypotheses. -/
theorem bothCertThrough_iff_count_eq_two
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    BothCertThrough r J ↔ twoArmCertCount r S J = 2 := by
  rw [bothCertThrough_iff_twoArmWorst_lt_four hr hJ hJS,
    ← twoArmCertCount_eq_two_iff]

/-- Certification trichotomy: neither arm, exactly one
arm, or both arms certify through `J`. -/
theorem certThrough_trichotomy (r J : ℕ) :
    NeitherCertThrough r J ∨ ExactlyOneCertThrough r J ∨
      BothCertThrough r J := by
  by_cases hboth : BothCertThrough r J
  · exact Or.inr (Or.inr hboth)
  · by_cases heither : EitherCertThrough r J
    · exact Or.inr (Or.inl ⟨heither, hboth⟩)
    · exact Or.inl heither

/-- Exactly-one-arm certification excludes both-arm
certification. -/
theorem not_both_of_exactlyOneCertThrough {r J : ℕ}
    (h : ExactlyOneCertThrough r J) :
    ¬ BothCertThrough r J :=
  h.2

/-- Exactly-one-arm certification excludes neither-arm
certification. -/
theorem not_neither_of_exactlyOneCertThrough {r J : ℕ}
    (h : ExactlyOneCertThrough r J) :
    ¬ NeitherCertThrough r J :=
  fun hn => hn h.1

/-- Source parameterization: exactly-one-arm
certification is exactly count `1`. -/
theorem exactlyOneCertThrough_iff_count_eq_one_param
    {low t S J : ℕ} (_hlow : low < 256) (_hS : 26 ≤ S)
    (_hrS : 230 + 256 * low + 65536 * t < 2 ^ S)
    (hJ : J ≤ min 48 (11 + S)) :
    ExactlyOneCertThrough (230 + 256 * low + 65536 * t) J ↔
      twoArmCertCount (230 + 256 * low + 65536 * t) S J = 1 :=
  exactlyOneCertThrough_iff_count_eq_one (by omega)
    (le_trans hJ (min_le_left _ _))
    (le_trans hJ (min_le_right _ _))

end B17SlopeTests

#print axioms B17SlopeTests.twoArmCertCount_le_two
#print axioms B17SlopeTests.twoArmCertCount_trichotomy
#print axioms B17SlopeTests.twoArmCertCount_eq_zero_iff
#print axioms B17SlopeTests.twoArmCertCount_eq_two_iff
#print axioms B17SlopeTests.twoArmCertCount_eq_one_iff
#print axioms B17SlopeTests.twoArmCertCount_mono
#print axioms B17SlopeTests.neitherCertThrough_iff_count_eq_zero
#print axioms B17SlopeTests.exactlyOneCertThrough_iff_count_eq_one
#print axioms B17SlopeTests.eitherCertThrough_iff_count_pos
#print axioms B17SlopeTests.bothCertThrough_iff_count_eq_two
#print axioms B17SlopeTests.certThrough_trichotomy
#print axioms B17SlopeTests.not_both_of_exactlyOneCertThrough
#print axioms B17SlopeTests.not_neither_of_exactlyOneCertThrough
#print axioms B17SlopeTests.exactlyOneCertThrough_iff_count_eq_one_param
