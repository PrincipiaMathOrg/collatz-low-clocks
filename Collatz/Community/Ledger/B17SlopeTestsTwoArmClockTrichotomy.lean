import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmEarliestArms

/-!
# B17 slope tests: trichotomy of the earliest arm clocks

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slice introduced the earliest
arm clocks `A` and `B`, with earliest either clock `min A B`
and earliest both clock `max A B`.  This slice packages their
order: exactly one of `A < B` with arm1-only at `A`, `B < A`
with arm2-only at `B`, or `A = B` with both-arm certification
there.  The earliest-clock gap is zero iff `A = B` and
positive iff `A ≠ B`, and in each order case the earliest
either/both clocks are identified explicitly.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- Order trichotomy for the earliest arm clocks, with the
corresponding certification phase at the first clock. -/
theorem arm_clock_order_trichotomy {r A B : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ L, L < A → ¬ Arm1CertThrough r L)
    (hB : Arm2CertThrough r B ∧
      ∀ L, L < B → ¬ Arm2CertThrough r L) :
    (A < B ∧ Arm1OnlyCertThrough r A) ∨
      (B < A ∧ Arm2OnlyCertThrough r B) ∨
      (A = B ∧ BothCertThrough r A) := by
  rcases lt_trichotomy A B with h | h | h
  · exact Or.inl ⟨h,
      (arm1_clock_lt_arm2_clock_iff hA hB).mp h⟩
  · exact Or.inr (Or.inr ⟨h,
      ((arm_clocks_eq_iff_both_at_each hA hB).mp h).1⟩)
  · exact Or.inr (Or.inl ⟨h,
      (arm2_clock_lt_arm1_clock_iff hA hB).mp h⟩)

/-- The three arm-clock order cases are pairwise exclusive. -/
theorem arm_clock_order_exclusive {r A B : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ L, L < A → ¬ Arm1CertThrough r L)
    (hB : Arm2CertThrough r B ∧
      ∀ L, L < B → ¬ Arm2CertThrough r L) :
    ¬ (A < B ∧ B < A) ∧ ¬ (A < B ∧ A = B) ∧
      ¬ (B < A ∧ A = B) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨h₁, h₂⟩ <;> omega

/-- If arm 1's earliest clock is first, the earliest either
clock is `A` and the earliest both clock is `B`. -/
theorem earliest_clocks_of_arm1_first {r K₁ K₂ A B : ℕ}
    (h₁ : EitherCertThrough r K₁ ∧
      ∀ L, L < K₁ → NeitherCertThrough r L)
    (h₂ : BothCertThrough r K₂ ∧
      ∀ L, L < K₂ → ¬ BothCertThrough r L)
    (hA : Arm1CertThrough r A ∧
      ∀ L, L < A → ¬ Arm1CertThrough r L)
    (hB : Arm2CertThrough r B ∧
      ∀ L, L < B → ¬ Arm2CertThrough r L)
    (hAB : A < B) :
    K₁ = A ∧ K₂ = B := by
  rw [earliest_either_eq_min_arm_clocks h₁ hA hB,
    earliest_both_eq_max_arm_clocks h₂ hA hB,
    min_eq_left (le_of_lt hAB), max_eq_right (le_of_lt hAB)]
  exact ⟨rfl, rfl⟩

/-- If arm 2's earliest clock is first, the earliest either
clock is `B` and the earliest both clock is `A`. -/
theorem earliest_clocks_of_arm2_first {r K₁ K₂ A B : ℕ}
    (h₁ : EitherCertThrough r K₁ ∧
      ∀ L, L < K₁ → NeitherCertThrough r L)
    (h₂ : BothCertThrough r K₂ ∧
      ∀ L, L < K₂ → ¬ BothCertThrough r L)
    (hA : Arm1CertThrough r A ∧
      ∀ L, L < A → ¬ Arm1CertThrough r L)
    (hB : Arm2CertThrough r B ∧
      ∀ L, L < B → ¬ Arm2CertThrough r L)
    (hBA : B < A) :
    K₁ = B ∧ K₂ = A := by
  rw [earliest_either_eq_min_arm_clocks h₁ hA hB,
    earliest_both_eq_max_arm_clocks h₂ hA hB,
    min_eq_right (le_of_lt hBA), max_eq_left (le_of_lt hBA)]
  exact ⟨rfl, rfl⟩

/-- If the earliest arm clocks coincide, both earliest
either and both clocks equal that common clock. -/
theorem earliest_clocks_of_arm_clocks_eq {r K₁ K₂ A B : ℕ}
    (h₁ : EitherCertThrough r K₁ ∧
      ∀ L, L < K₁ → NeitherCertThrough r L)
    (h₂ : BothCertThrough r K₂ ∧
      ∀ L, L < K₂ → ¬ BothCertThrough r L)
    (hA : Arm1CertThrough r A ∧
      ∀ L, L < A → ¬ Arm1CertThrough r L)
    (hB : Arm2CertThrough r B ∧
      ∀ L, L < B → ¬ Arm2CertThrough r L)
    (hAB : A = B) :
    K₁ = A ∧ K₂ = B := by
  rw [earliest_either_eq_min_arm_clocks h₁ hA hB,
    earliest_both_eq_max_arm_clocks h₂ hA hB, ← hAB]
  exact ⟨min_self A, max_self A⟩

/-- The earliest-clock gap is zero iff the earliest arm
clocks coincide. -/
theorem gap_eq_zero_iff_arm_clocks_eq {r K₁ K₂ A B : ℕ}
    (h₁ : EitherCertThrough r K₁ ∧
      ∀ L, L < K₁ → NeitherCertThrough r L)
    (h₂ : BothCertThrough r K₂ ∧
      ∀ L, L < K₂ → ¬ BothCertThrough r L)
    (hA : Arm1CertThrough r A ∧
      ∀ L, L < A → ¬ Arm1CertThrough r L)
    (hB : Arm2CertThrough r B ∧
      ∀ L, L < B → ¬ Arm2CertThrough r L) :
    K₂ - K₁ = 0 ↔ A = B := by
  have hgap := (earliest_gap_eq_arm_clock_spread
    h₁ h₂ hA hB).2
  constructor
  · intro h
    rw [hgap] at h
    omega
  · intro h
    rw [hgap, h]
    simp

/-- The earliest-clock gap is positive iff the earliest arm
clocks differ. -/
theorem gap_pos_iff_arm_clocks_ne {r K₁ K₂ A B : ℕ}
    (h₁ : EitherCertThrough r K₁ ∧
      ∀ L, L < K₁ → NeitherCertThrough r L)
    (h₂ : BothCertThrough r K₂ ∧
      ∀ L, L < K₂ → ¬ BothCertThrough r L)
    (hA : Arm1CertThrough r A ∧
      ∀ L, L < A → ¬ Arm1CertThrough r L)
    (hB : Arm2CertThrough r B ∧
      ∀ L, L < B → ¬ Arm2CertThrough r L) :
    0 < K₂ - K₁ ↔ A ≠ B := by
  have hgap := (earliest_gap_eq_arm_clock_spread
    h₁ h₂ hA hB).2
  constructor
  · intro h heq
    rw [hgap, heq] at h
    simp at h
  · intro h
    rw [hgap]
    omega

/-- Source parameterization: from a both clock, the two
earliest arm clocks satisfy the order trichotomy and the
gap is zero exactly in the coincident case. -/
theorem exists_arm_clock_trichotomy_param {low t J : ℕ}
    (h : BothCertThrough (230 + 256 * low + 65536 * t) J) :
    ∃ A B K₁ K₂, A ≤ J ∧ B ≤ J ∧
      ((A < B ∧
          Arm1OnlyCertThrough
            (230 + 256 * low + 65536 * t) A) ∨
        (B < A ∧
          Arm2OnlyCertThrough
            (230 + 256 * low + 65536 * t) B) ∨
        (A = B ∧
          BothCertThrough
            (230 + 256 * low + 65536 * t) A)) ∧
      (K₂ - K₁ = 0 ↔ A = B) ∧
      (0 < K₂ - K₁ ↔ A ≠ B) := by
  obtain ⟨A, ⟨hAJ, hA, hAbefore⟩, -⟩ :=
    exists_unique_earliest_arm1_clock h.1
  obtain ⟨B, ⟨hBJ, hB, hBbefore⟩, -⟩ :=
    exists_unique_earliest_arm2_clock h.2
  obtain ⟨K₁, ⟨-, hK₁either, hK₁before⟩, -⟩ :=
    exists_unique_earliest_either
      (eitherCertThrough_of_bothCertThrough h)
  obtain ⟨K₂, ⟨-, hK₂both, hK₂before⟩, -⟩ :=
    exists_unique_earliest_both h
  exact ⟨A, B, K₁, K₂, hAJ, hBJ,
    arm_clock_order_trichotomy
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩,
    gap_eq_zero_iff_arm_clocks_eq
      ⟨hK₁either, hK₁before⟩ ⟨hK₂both, hK₂before⟩
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩,
    gap_pos_iff_arm_clocks_ne
      ⟨hK₁either, hK₁before⟩ ⟨hK₂both, hK₂before⟩
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩⟩

end B17SlopeTests

#print axioms B17SlopeTests.arm_clock_order_trichotomy
#print axioms B17SlopeTests.arm_clock_order_exclusive
#print axioms B17SlopeTests.earliest_clocks_of_arm1_first
#print axioms B17SlopeTests.earliest_clocks_of_arm2_first
#print axioms B17SlopeTests.earliest_clocks_of_arm_clocks_eq
#print axioms B17SlopeTests.gap_eq_zero_iff_arm_clocks_eq
#print axioms B17SlopeTests.gap_pos_iff_arm_clocks_ne
#print axioms B17SlopeTests.exists_arm_clock_trichotomy_param
