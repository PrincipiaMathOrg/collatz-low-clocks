import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmInterval

/-!
# B17 slope tests: full two-arm phase trichotomy and boundary uniqueness

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slice gave the two-phase
interval when both arms certify through `J`.  This slice
completes the phase picture at an arbitrary clock `J`: the
certifying-arm count is either `0` at every clock `≤ J`, or
`1` on a final interval `[K, J]` after a zero phase, or
follows the two-phase `0 / 1 / 2` interval.  The phase
boundaries in the two-phase case are unique, and the
exactly-one phase has duration `K₂ - K₁`, vanishing exactly
for a direct `0 → 2` jump.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- Count `0` at `J` means count `0` at every earlier clock. -/
theorem count_eq_zero_all_le {r S J : ℕ}
    (h : twoArmCertCount r S J = 0) :
    ∀ L, L ≤ J → twoArmCertCount r S L = 0 := by
  intro L hLJ
  have hmono := twoArmCertCount_mono (r := r) (S := S) hLJ
  omega

/-- Count `1` at `J`: there is a boundary clock `K ≤ J` with
count `0` before `K` and count `1` on all of `[K, J]`. -/
theorem exists_count_one_interval {r S J : ℕ}
    (h : twoArmCertCount r S J = 1) :
    ∃ K, K ≤ J ∧
      (∀ L, L < K → twoArmCertCount r S L = 0) ∧
      (∀ L, K ≤ L → L ≤ J → twoArmCertCount r S L = 1) := by
  obtain ⟨K, hKJ, hKpos, hK0⟩ :=
    exists_earliest_count_pos (r := r) (S := S) (J := J) (by omega)
  refine ⟨K, hKJ, hK0, ?_⟩
  intro L hKL hLJ
  have h1 := twoArmCertCount_mono (r := r) (S := S) hKL
  have h2 := twoArmCertCount_mono (r := r) (S := S) hLJ
  omega

/-- Full phase trichotomy at clock `J`: all-zero up to `J`,
a zero phase followed by an exactly-one phase ending at
`J`, or the two-phase `0 / 1 / 2` interval. -/
theorem count_phase_trichotomy {r S J : ℕ} :
    (∀ L, L ≤ J → twoArmCertCount r S L = 0) ∨
    (∃ K, K ≤ J ∧
      (∀ L, L < K → twoArmCertCount r S L = 0) ∧
      (∀ L, K ≤ L → L ≤ J → twoArmCertCount r S L = 1)) ∨
    (∃ K₁ K₂, K₁ ≤ K₂ ∧ K₂ ≤ J ∧
      (∀ L, L < K₁ → twoArmCertCount r S L = 0) ∧
      (∀ L, K₁ ≤ L → L < K₂ → twoArmCertCount r S L = 1) ∧
      (∀ L, K₂ ≤ L → twoArmCertCount r S L = 2)) := by
  rcases twoArmCertCount_trichotomy r S J with hc | hc | hc
  · exact Or.inl (count_eq_zero_all_le hc)
  · exact Or.inr (Or.inl (exists_count_one_interval hc))
  · exact Or.inr (Or.inr (exists_count_interval hc))

/-- The two phase boundaries are unique: any two pairs of
clocks exhibiting the `0 / 1 / 2` phase structure coincide. -/
theorem count_interval_unique {r S a b a' b' : ℕ}
    (hab : a ≤ b) (ha'b' : a' ≤ b')
    (h0 : ∀ L, L < a → twoArmCertCount r S L = 0)
    (h1 : ∀ L, a ≤ L → L < b → twoArmCertCount r S L = 1)
    (h2 : ∀ L, b ≤ L → twoArmCertCount r S L = 2)
    (h0' : ∀ L, L < a' → twoArmCertCount r S L = 0)
    (h1' : ∀ L, a' ≤ L → L < b' → twoArmCertCount r S L = 1)
    (h2' : ∀ L, b' ≤ L → twoArmCertCount r S L = 2) :
    a = a' ∧ b = b' := by
  have haa' : a = a' := by
    rcases lt_trichotomy a a' with h | h | h
    · have hz := h0' a h
      rcases lt_or_ge a b with hab' | hab'
      · have := h1 a (le_refl a) hab'
        omega
      · have hb : b = a := by omega
        have h2a := h2 b (le_refl b)
        rw [hb] at h2a
        omega
    · exact h
    · have hz := h0 a' h
      rcases lt_or_ge a' b' with ha'b'' | ha'b''
      · have := h1' a' (le_refl a') ha'b''
        omega
      · have hb' : b' = a' := by omega
        have h2a' := h2' b' (le_refl b')
        rw [hb'] at h2a'
        omega
  have hbb' : b = b' := by
    rcases lt_trichotomy b b' with h | h | h
    · have h2b := h2 b (le_refl b)
      have := h1' b (by omega) h
      omega
    · exact h
    · have h2b' := h2' b' (le_refl b')
      have := h1 b' (by omega) h
      omega
  exact ⟨haa', hbb'⟩

/-- Duration of the exactly-one phase: with interval clocks
`K₁ ≤ K₂`, the count is `1` at `K₁ + i` for every
`i < K₂ - K₁`, is `2` at `K₁ + (K₂ - K₁)`, and the
duration vanishes iff `K₁ = K₂` (a direct `0 → 2` jump). -/
theorem exactly_one_duration {r S K₁ K₂ : ℕ}
    (hK₁K₂ : K₁ ≤ K₂)
    (h1 : ∀ L, K₁ ≤ L → L < K₂ → twoArmCertCount r S L = 1)
    (h2 : ∀ L, K₂ ≤ L → twoArmCertCount r S L = 2) :
    (∀ i, i < K₂ - K₁ → twoArmCertCount r S (K₁ + i) = 1) ∧
    twoArmCertCount r S (K₁ + (K₂ - K₁)) = 2 ∧
    (K₂ - K₁ = 0 ↔ K₁ = K₂) := by
  refine ⟨?_, ?_, by omega⟩
  · intro i hi
    exact h1 (K₁ + i) (by omega) (by omega)
  · have heq : K₁ + (K₂ - K₁) = K₂ := by omega
    rw [heq]
    exact h2 K₂ (le_refl K₂)

/-- Certification form of the exactly-one phase: if exactly
one arm certifies through `J` (under the arm hypotheses),
there is a boundary clock `K ≤ J` with neither arm
certifying before `K` and exactly one arm certifying on
all of `[K, J]`. -/
theorem exists_cert_one_interval {r S J : ℕ}
    (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (h : ExactlyOneCertThrough r J) :
    ∃ K, K ≤ J ∧
      (∀ L, L < K → NeitherCertThrough r L) ∧
      (∀ L, K ≤ L → L ≤ J → ExactlyOneCertThrough r L) := by
  obtain ⟨K, hKJ, h0, h1⟩ := exists_count_one_interval
    ((exactlyOneCertThrough_iff_count_eq_one hr hJ hJS).mp h)
  refine ⟨K, hKJ, ?_, ?_⟩
  · intro L hL
    exact (neitherCertThrough_iff_count_eq_zero hr
      (le_trans (le_of_lt hL) (le_trans hKJ hJ))
      (le_trans (le_of_lt hL) (le_trans hKJ hJS))).mpr (h0 L hL)
  · intro L hKL hLJ
    exact (exactlyOneCertThrough_iff_count_eq_one hr
      (le_trans hLJ hJ) (le_trans hLJ hJS)).mpr (h1 L hKL hLJ)

/-- Source parameterization of the exactly-one phase. -/
theorem exists_cert_one_interval_param {low t S J : ℕ}
    (_hlow : low < 256) (_hS : 26 ≤ S)
    (_hrS : 230 + 256 * low + 65536 * t < 2 ^ S)
    (hJ : J ≤ min 48 (11 + S))
    (h : ExactlyOneCertThrough (230 + 256 * low + 65536 * t) J) :
    ∃ K, K ≤ J ∧
      (∀ L, L < K →
        NeitherCertThrough (230 + 256 * low + 65536 * t) L) ∧
      (∀ L, K ≤ L → L ≤ J →
        ExactlyOneCertThrough (230 + 256 * low + 65536 * t) L) :=
  exists_cert_one_interval (by omega)
    (le_trans hJ (min_le_left _ _))
    (le_trans hJ (min_le_right _ _)) h

end B17SlopeTests

#print axioms B17SlopeTests.count_eq_zero_all_le
#print axioms B17SlopeTests.exists_count_one_interval
#print axioms B17SlopeTests.count_phase_trichotomy
#print axioms B17SlopeTests.count_interval_unique
#print axioms B17SlopeTests.exactly_one_duration
#print axioms B17SlopeTests.exists_cert_one_interval
#print axioms B17SlopeTests.exists_cert_one_interval_param
