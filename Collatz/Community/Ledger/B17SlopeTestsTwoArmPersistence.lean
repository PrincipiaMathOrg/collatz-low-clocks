import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhase

/-!
# B17 slope tests: two-arm phase persistence and convexity

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slice gave the full phase
trichotomy and two-phase boundary uniqueness.  This slice
records the persistence consequences used when composing
clocks: the exactly-one phase is convex (exactly-one at both
endpoints forces exactly-one at every clock between), its
entry boundary is unique, and successive clocks admit only
the six monotone count transitions
`(0,0), (0,1), (0,2), (1,1), (1,2), (2,2)`.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- Convexity of the exactly-one phase at the count level:
count `1` at both endpoints forces count `1` between. -/
theorem count_eq_one_between {r S J K L : ℕ}
    (hJ : twoArmCertCount r S J = 1)
    (hK : twoArmCertCount r S K = 1)
    (hJL : J ≤ L) (hLK : L ≤ K) :
    twoArmCertCount r S L = 1 := by
  have h1 := twoArmCertCount_mono (r := r) (S := S) hJL
  have h2 := twoArmCertCount_mono (r := r) (S := S) hLK
  omega

/-- The entry boundary of the exactly-one phase is unique:
any two clocks exhibiting the zero-then-one structure up to
`J` coincide. -/
theorem count_one_boundary_unique {r S J a b : ℕ}
    (haJ : a ≤ J) (hbJ : b ≤ J)
    (h0a : ∀ L, L < a → twoArmCertCount r S L = 0)
    (h1a : ∀ L, a ≤ L → L ≤ J → twoArmCertCount r S L = 1)
    (h0b : ∀ L, L < b → twoArmCertCount r S L = 0)
    (h1b : ∀ L, b ≤ L → L ≤ J → twoArmCertCount r S L = 1) :
    a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have hz := h0b a h
    have ho := h1a a (le_refl a) haJ
    omega
  · exact h
  · have hz := h0a b h
    have ho := h1b b (le_refl b) hbJ
    omega

/-- Count `1` at `J` gives a unique entry boundary. -/
theorem exists_unique_count_one_boundary {r S J : ℕ}
    (h : twoArmCertCount r S J = 1) :
    ∃! K, K ≤ J ∧
      (∀ L, L < K → twoArmCertCount r S L = 0) ∧
      (∀ L, K ≤ L → L ≤ J → twoArmCertCount r S L = 1) := by
  obtain ⟨K, hKJ, h0, h1⟩ := exists_count_one_interval h
  refine ⟨K, ⟨hKJ, h0, h1⟩, ?_⟩
  rintro a ⟨haJ, h0a, h1a⟩
  exact count_one_boundary_unique haJ hKJ h0a h1a h0 h1

/-- Successive clocks admit only the six monotone count
transitions; in particular the count never decreases and a
direct `0 → 2` jump is the only way to skip the
exactly-one phase. -/
theorem count_succ_transition_cases {r S J : ℕ} :
    (twoArmCertCount r S J = 0 ∧ twoArmCertCount r S (J + 1) = 0) ∨
    (twoArmCertCount r S J = 0 ∧ twoArmCertCount r S (J + 1) = 1) ∨
    (twoArmCertCount r S J = 0 ∧ twoArmCertCount r S (J + 1) = 2) ∨
    (twoArmCertCount r S J = 1 ∧ twoArmCertCount r S (J + 1) = 1) ∨
    (twoArmCertCount r S J = 1 ∧ twoArmCertCount r S (J + 1) = 2) ∨
    (twoArmCertCount r S J = 2 ∧ twoArmCertCount r S (J + 1) = 2) := by
  have hmono := twoArmCertCount_mono (r := r) (S := S)
    (show J ≤ J + 1 by omega)
  have hle := twoArmCertCount_le_two r S (J + 1)
  rcases twoArmCertCount_trichotomy r S J with h | h | h <;>
    rcases twoArmCertCount_trichotomy r S (J + 1) with
      h' | h' | h' <;> omega

/-- Convexity of the exactly-one phase in certification
form, under the arm hypotheses at the later endpoint. -/
theorem exactlyOneCertThrough_between {r S J K L : ℕ}
    (hr : 230 ≤ r) (hK : K ≤ 48) (hKS : K ≤ 11 + S)
    (hJ : ExactlyOneCertThrough r J)
    (hK' : ExactlyOneCertThrough r K)
    (hJL : J ≤ L) (hLK : L ≤ K) :
    ExactlyOneCertThrough r L := by
  have hcJ := (exactlyOneCertThrough_iff_count_eq_one hr
    (le_trans (le_trans hJL hLK) hK)
    (le_trans (le_trans hJL hLK) hKS)).mp hJ
  have hcK := (exactlyOneCertThrough_iff_count_eq_one hr
    hK hKS).mp hK'
  exact (exactlyOneCertThrough_iff_count_eq_one hr
    (le_trans hLK hK) (le_trans hLK hKS)).mpr
    (count_eq_one_between hcJ hcK hJL hLK)

/-- Unique entry boundary in certification form. -/
theorem exists_unique_cert_one_boundary {r S J : ℕ}
    (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (h : ExactlyOneCertThrough r J) :
    ∃! K, K ≤ J ∧
      (∀ L, L < K → NeitherCertThrough r L) ∧
      (∀ L, K ≤ L → L ≤ J → ExactlyOneCertThrough r L) := by
  obtain ⟨K, ⟨hKJ, h0, h1⟩, huniq⟩ :=
    exists_unique_count_one_boundary
      ((exactlyOneCertThrough_iff_count_eq_one hr hJ hJS).mp h)
  have hneither : ∀ L, L < K → NeitherCertThrough r L := by
    intro L hL
    exact (neitherCertThrough_iff_count_eq_zero hr
      (le_trans (le_of_lt hL) (le_trans hKJ hJ))
      (le_trans (le_of_lt hL) (le_trans hKJ hJS))).mpr (h0 L hL)
  have hone : ∀ L, K ≤ L → L ≤ J → ExactlyOneCertThrough r L := by
    intro L hKL hLJ
    exact (exactlyOneCertThrough_iff_count_eq_one hr
      (le_trans hLJ hJ) (le_trans hLJ hJS)).mpr (h1 L hKL hLJ)
  refine ⟨K, ⟨hKJ, hneither, hone⟩, ?_⟩
  rintro a ⟨haJ, h0a, h1a⟩
  apply huniq
  refine ⟨haJ, ?_, ?_⟩
  · intro L hL
    exact (neitherCertThrough_iff_count_eq_zero hr
      (le_trans (le_of_lt hL) (le_trans haJ hJ))
      (le_trans (le_of_lt hL) (le_trans haJ hJS))).mp (h0a L hL)
  · intro L haL hLJ
    exact (exactlyOneCertThrough_iff_count_eq_one hr
      (le_trans hLJ hJ) (le_trans hLJ hJS)).mp (h1a L haL hLJ)

/-- Source parameterization of the unique entry boundary. -/
theorem exists_unique_cert_one_boundary_param {low t S J : ℕ}
    (_hlow : low < 256) (_hS : 26 ≤ S)
    (_hrS : 230 + 256 * low + 65536 * t < 2 ^ S)
    (hJ : J ≤ min 48 (11 + S))
    (h : ExactlyOneCertThrough (230 + 256 * low + 65536 * t) J) :
    ∃! K, K ≤ J ∧
      (∀ L, L < K →
        NeitherCertThrough (230 + 256 * low + 65536 * t) L) ∧
      (∀ L, K ≤ L → L ≤ J →
        ExactlyOneCertThrough (230 + 256 * low + 65536 * t) L) :=
  exists_unique_cert_one_boundary (by omega)
    (le_trans hJ (min_le_left _ _))
    (le_trans hJ (min_le_right _ _)) h

end B17SlopeTests

#print axioms B17SlopeTests.count_eq_one_between
#print axioms B17SlopeTests.count_one_boundary_unique
#print axioms B17SlopeTests.exists_unique_count_one_boundary
#print axioms B17SlopeTests.count_succ_transition_cases
#print axioms B17SlopeTests.exactlyOneCertThrough_between
#print axioms B17SlopeTests.exists_unique_cert_one_boundary
#print axioms B17SlopeTests.exists_unique_cert_one_boundary_param
