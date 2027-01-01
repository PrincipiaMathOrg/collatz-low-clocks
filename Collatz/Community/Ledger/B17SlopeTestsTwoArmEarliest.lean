import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmTrichotomy

/-!
# B17 slope tests: earliest two-arm certification clocks

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slice packaged the two-arm
trichotomy via the certifying-arm count `twoArmCertCount`,
monotone in the clock.  This slice records persistence
(count `2`, and positivity, persist to later clocks;
neither-arm certification persists to earlier clocks) and
earliest clocks: if either arm certifies through `J` there
is a least such clock `K ≤ J`, before which neither arm
certifies; if both arms certify through `J` there is a
least such clock, before which the count is `< 2`.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- Count `2` persists to later clocks. -/
theorem twoArmCertCount_eq_two_of_le {r S J K : ℕ}
    (hJK : J ≤ K) (h : twoArmCertCount r S J = 2) :
    twoArmCertCount r S K = 2 := by
  have hmono := twoArmCertCount_mono (r := r) (S := S) hJK
  have hle := twoArmCertCount_le_two r S K
  omega

/-- A positive count persists to later clocks. -/
theorem twoArmCertCount_pos_of_le {r S J K : ℕ}
    (hJK : J ≤ K) (h : 0 < twoArmCertCount r S J) :
    0 < twoArmCertCount r S K :=
  lt_of_lt_of_le h (twoArmCertCount_mono hJK)

/-- Count `0` at a later clock forces count `0` earlier. -/
theorem twoArmCertCount_eq_zero_of_le {r S J K : ℕ}
    (hJK : J ≤ K) (h : twoArmCertCount r S K = 0) :
    twoArmCertCount r S J = 0 := by
  have hmono := twoArmCertCount_mono (r := r) (S := S) hJK
  omega

/-- Either-arm certification persists to later clocks,
under the arm hypotheses at both clocks. -/
theorem eitherCertThrough_of_le {r S J K : ℕ}
    (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (hK : K ≤ 48) (hKS : K ≤ 11 + S) (hJK : J ≤ K)
    (h : EitherCertThrough r J) :
    EitherCertThrough r K := by
  rw [eitherCertThrough_iff_count_pos hr hK hKS]
  exact twoArmCertCount_pos_of_le hJK
    ((eitherCertThrough_iff_count_pos hr hJ hJS).mp h)

/-- Both-arm certification persists to later clocks,
under the arm hypotheses at both clocks. -/
theorem bothCertThrough_of_le {r S J K : ℕ}
    (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (hK : K ≤ 48) (hKS : K ≤ 11 + S) (hJK : J ≤ K)
    (h : BothCertThrough r J) :
    BothCertThrough r K := by
  rw [bothCertThrough_iff_count_eq_two hr hK hKS]
  exact twoArmCertCount_eq_two_of_le hJK
    ((bothCertThrough_iff_count_eq_two hr hJ hJS).mp h)

/-- Neither-arm certification at a later clock persists
to earlier clocks, under the arm hypotheses. -/
theorem neitherCertThrough_of_le {r S J K : ℕ}
    (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (hK : K ≤ 48) (hKS : K ≤ 11 + S) (hJK : J ≤ K)
    (h : NeitherCertThrough r K) :
    NeitherCertThrough r J := by
  rw [neitherCertThrough_iff_count_eq_zero hr hJ hJS]
  exact twoArmCertCount_eq_zero_of_le hJK
    ((neitherCertThrough_iff_count_eq_zero hr hK hKS).mp h)

/-- Earliest positive-count clock: if the count is
positive at `J`, some least `K ≤ J` has positive count,
and the count is `0` at every earlier clock. -/
theorem exists_earliest_count_pos {r S J : ℕ}
    (h : 0 < twoArmCertCount r S J) :
    ∃ K, K ≤ J ∧ 0 < twoArmCertCount r S K ∧
      ∀ L, L < K → twoArmCertCount r S L = 0 := by
  classical
  set K := Nat.find (⟨J, h⟩ :
    ∃ K, 0 < twoArmCertCount r S K) with hK
  have hpos : 0 < twoArmCertCount r S K :=
    Nat.find_spec (⟨J, h⟩ : ∃ K, 0 < twoArmCertCount r S K)
  refine ⟨K, Nat.find_min' _ h, hpos, fun L hL => ?_⟩
  by_contra hne
  exact Nat.find_min _ hL (Nat.pos_of_ne_zero hne)

/-- Earliest count-`2` clock: if the count is `2` at `J`,
some least `K ≤ J` has count `2`, and the count is `< 2`
at every earlier clock. -/
theorem exists_earliest_count_eq_two {r S J : ℕ}
    (h : twoArmCertCount r S J = 2) :
    ∃ K, K ≤ J ∧ twoArmCertCount r S K = 2 ∧
      ∀ L, L < K → twoArmCertCount r S L < 2 := by
  classical
  set K := Nat.find (⟨J, h⟩ :
    ∃ K, twoArmCertCount r S K = 2) with hK
  have h2 : twoArmCertCount r S K = 2 :=
    Nat.find_spec (⟨J, h⟩ : ∃ K, twoArmCertCount r S K = 2)
  refine ⟨K, Nat.find_min' _ h, h2, fun L hL => ?_⟩
  by_contra hge
  push Not at hge
  have hle := twoArmCertCount_le_two r S L
  exact Nat.find_min _ hL (by omega)

/-- Earliest either-arm certification clock, under the
arm hypotheses: some least `K ≤ J` certifies either-arm,
and neither arm certifies at any earlier clock. -/
theorem exists_earliest_eitherCertThrough {r S J : ℕ}
    (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (h : EitherCertThrough r J) :
    ∃ K, K ≤ J ∧ EitherCertThrough r K ∧
      ∀ L, L < K → NeitherCertThrough r L := by
  obtain ⟨K, hKJ, hpos, hzero⟩ := exists_earliest_count_pos
    ((eitherCertThrough_iff_count_pos hr hJ hJS).mp h)
  refine ⟨K, hKJ, ?_, fun L hL => ?_⟩
  · exact (eitherCertThrough_iff_count_pos hr
      (le_trans hKJ hJ) (le_trans hKJ hJS)).mpr hpos
  · exact (neitherCertThrough_iff_count_eq_zero hr
      (le_trans (le_of_lt hL) (le_trans hKJ hJ))
      (le_trans (le_of_lt hL) (le_trans hKJ hJS))).mpr
      (hzero L hL)

/-- Earliest both-arm certification clock, under the arm
hypotheses: some least `K ≤ J` certifies both-arm, and
both-arm certification fails at every earlier clock. -/
theorem exists_earliest_bothCertThrough {r S J : ℕ}
    (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (h : BothCertThrough r J) :
    ∃ K, K ≤ J ∧ BothCertThrough r K ∧
      ∀ L, L < K → ¬ BothCertThrough r L := by
  obtain ⟨K, hKJ, h2, hlt⟩ := exists_earliest_count_eq_two
    ((bothCertThrough_iff_count_eq_two hr hJ hJS).mp h)
  refine ⟨K, hKJ, ?_, fun L hL hboth => ?_⟩
  · exact (bothCertThrough_iff_count_eq_two hr
      (le_trans hKJ hJ) (le_trans hKJ hJS)).mpr h2
  · have hL2 : twoArmCertCount r S L = 2 :=
      (bothCertThrough_iff_count_eq_two hr
        (le_trans (le_of_lt hL) (le_trans hKJ hJ))
        (le_trans (le_of_lt hL) (le_trans hKJ hJS))).mp hboth
    have := hlt L hL
    omega

/-- Source parameterization: earliest either-arm
certification clock. -/
theorem exists_earliest_eitherCertThrough_param
    {low t S J : ℕ} (_hlow : low < 256) (_hS : 26 ≤ S)
    (_hrS : 230 + 256 * low + 65536 * t < 2 ^ S)
    (hJ : J ≤ min 48 (11 + S))
    (h : EitherCertThrough (230 + 256 * low + 65536 * t) J) :
    ∃ K, K ≤ J ∧
      EitherCertThrough (230 + 256 * low + 65536 * t) K ∧
      ∀ L, L < K →
        NeitherCertThrough (230 + 256 * low + 65536 * t) L :=
  exists_earliest_eitherCertThrough (by omega)
    (le_trans hJ (min_le_left _ _))
    (le_trans hJ (min_le_right _ _)) h

end B17SlopeTests

#print axioms B17SlopeTests.twoArmCertCount_eq_two_of_le
#print axioms B17SlopeTests.twoArmCertCount_pos_of_le
#print axioms B17SlopeTests.twoArmCertCount_eq_zero_of_le
#print axioms B17SlopeTests.eitherCertThrough_of_le
#print axioms B17SlopeTests.bothCertThrough_of_le
#print axioms B17SlopeTests.neitherCertThrough_of_le
#print axioms B17SlopeTests.exists_earliest_count_pos
#print axioms B17SlopeTests.exists_earliest_count_eq_two
#print axioms B17SlopeTests.exists_earliest_eitherCertThrough
#print axioms B17SlopeTests.exists_earliest_bothCertThrough
#print axioms B17SlopeTests.exists_earliest_eitherCertThrough_param
