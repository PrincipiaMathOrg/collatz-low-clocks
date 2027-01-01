import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmEarliest

/-!
# B17 slope tests: the exactly-one interval between earliest clocks

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slice gave earliest either-arm
and both-arm certification clocks separately.  This slice
relates them: when both arms certify through `J`, there are
clocks `K₁ ≤ K₂ ≤ J` with count `0` before `K₁`, count `1`
(exactly one arm) on `[K₁, K₂)`, and count `2` from `K₂` on.
The earliest positive and earliest count-`2` clocks are
unique, and `K₁ = K₂` (a direct `0 → 2` jump) iff no clock
`≤ J` has exactly one certifying arm.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- The earliest positive-count clock is unique. -/
theorem earliest_count_pos_unique {r S K K' : ℕ}
    (hK : 0 < twoArmCertCount r S K)
    (hK0 : ∀ L, L < K → twoArmCertCount r S L = 0)
    (hK' : 0 < twoArmCertCount r S K')
    (hK'0 : ∀ L, L < K' → twoArmCertCount r S L = 0) :
    K = K' := by
  rcases lt_trichotomy K K' with h | h | h
  · have := hK'0 K h
    omega
  · exact h
  · have := hK0 K' h
    omega

/-- The earliest count-`2` clock is unique. -/
theorem earliest_count_eq_two_unique {r S K K' : ℕ}
    (hK : twoArmCertCount r S K = 2)
    (hKlt : ∀ L, L < K → twoArmCertCount r S L < 2)
    (hK' : twoArmCertCount r S K' = 2)
    (hK'lt : ∀ L, L < K' → twoArmCertCount r S L < 2) :
    K = K' := by
  rcases lt_trichotomy K K' with h | h | h
  · have := hK'lt K h
    omega
  · exact h
  · have := hKlt K' h
    omega

/-- Two-phase structure of the certifying-arm count: if the
count is `2` at `J`, there are clocks `K₁ ≤ K₂ ≤ J` with
count `0` before `K₁`, count `1` on `[K₁, K₂)`, and count
`2` at every clock from `K₂` on. -/
theorem exists_count_interval {r S J : ℕ}
    (h : twoArmCertCount r S J = 2) :
    ∃ K₁ K₂, K₁ ≤ K₂ ∧ K₂ ≤ J ∧
      (∀ L, L < K₁ → twoArmCertCount r S L = 0) ∧
      (∀ L, K₁ ≤ L → L < K₂ → twoArmCertCount r S L = 1) ∧
      (∀ L, K₂ ≤ L → twoArmCertCount r S L = 2) := by
  obtain ⟨K₁, _hK₁J, hK₁pos, hK₁0⟩ :=
    exists_earliest_count_pos (r := r) (S := S) (J := J) (by omega)
  obtain ⟨K₂, hK₂J, hK₂2, hK₂lt⟩ :=
    exists_earliest_count_eq_two h
  have hK₁K₂ : K₁ ≤ K₂ := by
    by_contra hlt
    push Not at hlt
    have := hK₁0 K₂ hlt
    omega
  refine ⟨K₁, K₂, hK₁K₂, hK₂J, hK₁0, ?_, ?_⟩
  · intro L hK₁L hLK₂
    have hpos : 0 < twoArmCertCount r S L :=
      twoArmCertCount_pos_of_le hK₁L hK₁pos
    have hlt : twoArmCertCount r S L < 2 := hK₂lt L hLK₂
    omega
  · intro L hK₂L
    exact twoArmCertCount_eq_two_of_le hK₂L hK₂2

/-- Direct-jump criterion at count level: with count `2` at
`J`, the earliest positive clock equals the earliest
count-`2` clock iff no clock `≤ J` has count `1`.  Stated
via the interval clocks of `exists_count_interval`. -/
theorem count_jump_iff_no_count_one {r S J K₁ K₂ : ℕ}
    (hK₁pos : 0 < twoArmCertCount r S K₁)
    (hK₁0 : ∀ L, L < K₁ → twoArmCertCount r S L = 0)
    (hK₂2 : twoArmCertCount r S K₂ = 2)
    (hK₂lt : ∀ L, L < K₂ → twoArmCertCount r S L < 2)
    (hK₂J : K₂ ≤ J) :
    K₁ = K₂ ↔ ∀ L, L ≤ J → twoArmCertCount r S L ≠ 1 := by
  have hK₁K₂ : K₁ ≤ K₂ := by
    by_contra hlt
    push Not at hlt
    have := hK₁0 K₂ hlt
    omega
  constructor
  · intro heq L hLJ hL1
    rcases lt_trichotomy L K₁ with h | h | h
    · have := hK₁0 L h
      omega
    · subst h
      rw [heq] at hL1
      omega
    · have h2 : twoArmCertCount r S L = 2 :=
        twoArmCertCount_eq_two_of_le (by omega : K₂ ≤ L) hK₂2
      omega
  · intro hno
    by_contra hne
    have hlt : K₁ < K₂ := lt_of_le_of_ne hK₁K₂ hne
    have h1 : twoArmCertCount r S K₁ = 1 := by
      have := hK₂lt K₁ hlt
      omega
    exact hno K₁ (le_trans hK₁K₂ hK₂J) h1

/-- Certification form: if both arms certify through `J`
(under the arm hypotheses), there are clocks `K₁ ≤ K₂ ≤ J`
with neither arm certifying before `K₁`, exactly one arm
certifying on `[K₁, K₂)`, and both arms certifying from
`K₂` on (within the arm-hypothesis clock range). -/
theorem exists_cert_interval {r S J : ℕ}
    (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (h : BothCertThrough r J) :
    ∃ K₁ K₂, K₁ ≤ K₂ ∧ K₂ ≤ J ∧
      (∀ L, L < K₁ → NeitherCertThrough r L) ∧
      (∀ L, K₁ ≤ L → L < K₂ → ExactlyOneCertThrough r L) ∧
      (∀ L, K₂ ≤ L → L ≤ 48 → L ≤ 11 + S →
        BothCertThrough r L) := by
  obtain ⟨K₁, K₂, hK₁K₂, hK₂J, h0, h1, h2⟩ :=
    exists_count_interval
      ((bothCertThrough_iff_count_eq_two hr hJ hJS).mp h)
  refine ⟨K₁, K₂, hK₁K₂, hK₂J, ?_, ?_, ?_⟩
  · intro L hL
    exact (neitherCertThrough_iff_count_eq_zero hr
      (le_trans (le_of_lt hL) (le_trans hK₁K₂ (le_trans hK₂J hJ)))
      (le_trans (le_of_lt hL)
        (le_trans hK₁K₂ (le_trans hK₂J hJS)))).mpr (h0 L hL)
  · intro L hK₁L hLK₂
    exact (exactlyOneCertThrough_iff_count_eq_one hr
      (le_trans (le_of_lt hLK₂) (le_trans hK₂J hJ))
      (le_trans (le_of_lt hLK₂) (le_trans hK₂J hJS))).mpr
      (h1 L hK₁L hLK₂)
  · intro L hK₂L hL48 hLS
    exact (bothCertThrough_iff_count_eq_two hr hL48 hLS).mpr
      (h2 L hK₂L)

/-- Source parameterization of the certification interval. -/
theorem exists_cert_interval_param {low t S J : ℕ}
    (_hlow : low < 256) (_hS : 26 ≤ S)
    (_hrS : 230 + 256 * low + 65536 * t < 2 ^ S)
    (hJ : J ≤ min 48 (11 + S))
    (h : BothCertThrough (230 + 256 * low + 65536 * t) J) :
    ∃ K₁ K₂, K₁ ≤ K₂ ∧ K₂ ≤ J ∧
      (∀ L, L < K₁ →
        NeitherCertThrough (230 + 256 * low + 65536 * t) L) ∧
      (∀ L, K₁ ≤ L → L < K₂ →
        ExactlyOneCertThrough (230 + 256 * low + 65536 * t) L) ∧
      (∀ L, K₂ ≤ L → L ≤ 48 → L ≤ 11 + S →
        BothCertThrough (230 + 256 * low + 65536 * t) L) :=
  exists_cert_interval (by omega)
    (le_trans hJ (min_le_left _ _))
    (le_trans hJ (min_le_right _ _)) h

end B17SlopeTests

#print axioms B17SlopeTests.earliest_count_pos_unique
#print axioms B17SlopeTests.earliest_count_eq_two_unique
#print axioms B17SlopeTests.exists_count_interval
#print axioms B17SlopeTests.count_jump_iff_no_count_one
#print axioms B17SlopeTests.exists_cert_interval
#print axioms B17SlopeTests.exists_cert_interval_param
