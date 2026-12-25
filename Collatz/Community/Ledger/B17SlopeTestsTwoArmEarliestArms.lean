import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmGap

/-!
# B17 slope tests: earliest arm clocks are min and max

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slice compared the earliest
either-arm clock `K₁` with the earliest both-arm clock `K₂`.
This slice introduces the two arm-specific earliest clocks
`A` (arm 1) and `B` (arm 2): each is unique when it exists,
`K₁ = min A B`, `K₂ = max A B`, so the gap `K₂ - K₁` is
exactly `max A B - min A B = (A - B) + (B - A)`.  Moreover
`A < B` iff arm1-only holds at `A`, `B < A` iff arm2-only
holds at `B`, and `A = B` iff both-arm certification holds
at both `A` and `B`.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- Arm 1 slope certification through `J`. -/
def Arm1CertThrough (r J : ℕ) : Prop :=
  CertThrough (expOf 5 (arm1Start r)) (fwd (arm1Start r)) J

/-- Arm 2 slope certification through `J`. -/
def Arm2CertThrough (r J : ℕ) : Prop :=
  CertThrough (expOf 7 (arm2Start r)) (fwd (arm2Start r)) J

/-- Either-arm is arm 1 or arm 2. -/
theorem eitherCertThrough_iff_arm {r J : ℕ} :
    EitherCertThrough r J ↔
      Arm1CertThrough r J ∨ Arm2CertThrough r J :=
  Iff.rfl

/-- Both-arm is arm 1 and arm 2. -/
theorem bothCertThrough_iff_arm {r J : ℕ} :
    BothCertThrough r J ↔
      Arm1CertThrough r J ∧ Arm2CertThrough r J :=
  Iff.rfl

/-- Arm 1 certification persists to later clocks. -/
theorem arm1CertThrough_mono {r J K : ℕ} (hJK : J ≤ K)
    (h : Arm1CertThrough r J) : Arm1CertThrough r K :=
  certThrough_mono _ _ hJK h

/-- Arm 2 certification persists to later clocks. -/
theorem arm2CertThrough_mono {r J K : ℕ} (hJK : J ≤ K)
    (h : Arm2CertThrough r J) : Arm2CertThrough r K :=
  certThrough_mono _ _ hJK h

/-- The earliest arm 1 clock is unique. -/
theorem earliest_arm1_clock_unique {r A A' : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ L, L < A → ¬ Arm1CertThrough r L)
    (hA' : Arm1CertThrough r A' ∧
      ∀ L, L < A' → ¬ Arm1CertThrough r L) :
    A = A' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hA'.2 A hlt hA.1
  · exact hA.2 A' hlt hA'.1

/-- The earliest arm 2 clock is unique. -/
theorem earliest_arm2_clock_unique {r B B' : ℕ}
    (hB : Arm2CertThrough r B ∧
      ∀ L, L < B → ¬ Arm2CertThrough r L)
    (hB' : Arm2CertThrough r B' ∧
      ∀ L, L < B' → ¬ Arm2CertThrough r L) :
    B = B' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hB'.2 B hlt hB.1
  · exact hB.2 B' hlt hB'.1

/-- From an arm 1 clock there is a unique earliest one. -/
theorem exists_unique_earliest_arm1_clock {r J : ℕ}
    (h : Arm1CertThrough r J) :
    ∃! A, A ≤ J ∧ Arm1CertThrough r A ∧
      ∀ L, L < A → ¬ Arm1CertThrough r L := by
  classical
  set A := Nat.find (⟨J, h⟩ :
    ∃ A, Arm1CertThrough r A) with hA
  have hAspec : Arm1CertThrough r A :=
    Nat.find_spec (⟨J, h⟩ : ∃ A, Arm1CertThrough r A)
  have hbefore : ∀ L, L < A → ¬ Arm1CertThrough r L :=
    fun L hL => Nat.find_min _ hL
  refine ⟨A, ⟨Nat.find_min' _ h, hAspec, hbefore⟩, ?_⟩
  intro A' hA'
  exact earliest_arm1_clock_unique ⟨hA'.2.1, hA'.2.2⟩
    ⟨hAspec, hbefore⟩

/-- From an arm 2 clock there is a unique earliest one. -/
theorem exists_unique_earliest_arm2_clock {r J : ℕ}
    (h : Arm2CertThrough r J) :
    ∃! B, B ≤ J ∧ Arm2CertThrough r B ∧
      ∀ L, L < B → ¬ Arm2CertThrough r L := by
  classical
  set B := Nat.find (⟨J, h⟩ :
    ∃ B, Arm2CertThrough r B) with hB
  have hBspec : Arm2CertThrough r B :=
    Nat.find_spec (⟨J, h⟩ : ∃ B, Arm2CertThrough r B)
  have hbefore : ∀ L, L < B → ¬ Arm2CertThrough r L :=
    fun L hL => Nat.find_min _ hL
  refine ⟨B, ⟨Nat.find_min' _ h, hBspec, hbefore⟩, ?_⟩
  intro B' hB'
  exact earliest_arm2_clock_unique ⟨hB'.2.1, hB'.2.2⟩
    ⟨hBspec, hbefore⟩

/-- The earliest either clock is the minimum of the two
earliest arm clocks. -/
theorem earliest_either_eq_min_arm_clocks {r K₁ A B : ℕ}
    (h₁ : EitherCertThrough r K₁ ∧
      ∀ L, L < K₁ → NeitherCertThrough r L)
    (hA : Arm1CertThrough r A ∧
      ∀ L, L < A → ¬ Arm1CertThrough r L)
    (hB : Arm2CertThrough r B ∧
      ∀ L, L < B → ¬ Arm2CertThrough r L) :
    K₁ = min A B := by
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    rcases le_total A B with hAB | hBA
    · rw [min_eq_left hAB] at hlt
      exact h₁.2 A hlt (Or.inl hA.1)
    · rw [min_eq_right hBA] at hlt
      exact h₁.2 B hlt (Or.inr hB.1)
  · rcases h₁.1 with h | h
    · have hAK : A ≤ K₁ := by
        by_contra hlt
        push Not at hlt
        exact hA.2 K₁ hlt h
      exact le_trans (min_le_left A B) hAK
    · have hBK : B ≤ K₁ := by
        by_contra hlt
        push Not at hlt
        exact hB.2 K₁ hlt h
      exact le_trans (min_le_right A B) hBK

/-- The earliest both clock is the maximum of the two
earliest arm clocks. -/
theorem earliest_both_eq_max_arm_clocks {r K₂ A B : ℕ}
    (h₂ : BothCertThrough r K₂ ∧
      ∀ L, L < K₂ → ¬ BothCertThrough r L)
    (hA : Arm1CertThrough r A ∧
      ∀ L, L < A → ¬ Arm1CertThrough r L)
    (hB : Arm2CertThrough r B ∧
      ∀ L, L < B → ¬ Arm2CertThrough r L) :
    K₂ = max A B := by
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    exact h₂.2 (max A B) hlt
      ⟨arm1CertThrough_mono (le_max_left A B) hA.1,
        arm2CertThrough_mono (le_max_right A B) hB.1⟩
  · apply max_le
    · by_contra hlt
      push Not at hlt
      exact hA.2 K₂ hlt h₂.1.1
    · by_contra hlt
      push Not at hlt
      exact hB.2 K₂ hlt h₂.1.2

/-- The earliest-clock gap is the arm-clock spread. -/
theorem earliest_gap_eq_arm_clock_spread {r K₁ K₂ A B : ℕ}
    (h₁ : EitherCertThrough r K₁ ∧
      ∀ L, L < K₁ → NeitherCertThrough r L)
    (h₂ : BothCertThrough r K₂ ∧
      ∀ L, L < K₂ → ¬ BothCertThrough r L)
    (hA : Arm1CertThrough r A ∧
      ∀ L, L < A → ¬ Arm1CertThrough r L)
    (hB : Arm2CertThrough r B ∧
      ∀ L, L < B → ¬ Arm2CertThrough r L) :
    K₂ - K₁ = max A B - min A B ∧
      K₂ - K₁ = (A - B) + (B - A) := by
  rw [earliest_either_eq_min_arm_clocks h₁ hA hB,
    earliest_both_eq_max_arm_clocks h₂ hA hB]
  constructor
  · rfl
  · rcases le_total A B with h | h <;> omega

/-- Arm 1's earliest clock is strictly first iff arm1-only
holds at that clock. -/
theorem arm1_clock_lt_arm2_clock_iff {r A B : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ L, L < A → ¬ Arm1CertThrough r L)
    (hB : Arm2CertThrough r B ∧
      ∀ L, L < B → ¬ Arm2CertThrough r L) :
    A < B ↔ Arm1OnlyCertThrough r A := by
  constructor
  · intro hlt
    exact ⟨hA.1, hB.2 A hlt⟩
  · intro honly
    by_contra hle
    push Not at hle
    exact honly.2 (arm2CertThrough_mono hle hB.1)

/-- Arm 2's earliest clock is strictly first iff arm2-only
holds at that clock. -/
theorem arm2_clock_lt_arm1_clock_iff {r A B : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ L, L < A → ¬ Arm1CertThrough r L)
    (hB : Arm2CertThrough r B ∧
      ∀ L, L < B → ¬ Arm2CertThrough r L) :
    B < A ↔ Arm2OnlyCertThrough r B := by
  constructor
  · intro hlt
    exact ⟨hB.1, hA.2 B hlt⟩
  · intro honly
    by_contra hle
    push Not at hle
    exact honly.2 (arm1CertThrough_mono hle hA.1)

/-- The earliest arm clocks coincide iff both-arm
certification already holds at each of them. -/
theorem arm_clocks_eq_iff_both_at_each {r A B : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ L, L < A → ¬ Arm1CertThrough r L)
    (hB : Arm2CertThrough r B ∧
      ∀ L, L < B → ¬ Arm2CertThrough r L) :
    A = B ↔ BothCertThrough r A ∧ BothCertThrough r B := by
  constructor
  · intro heq
    subst heq
    exact ⟨⟨hA.1, hB.1⟩, ⟨hA.1, hB.1⟩⟩
  · rintro ⟨hbothA, hbothB⟩
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      exact hA.2 B hlt hbothB.1
    · by_contra hlt
      push Not at hlt
      exact hB.2 A hlt hbothA.2

/-- Source parameterization: from a both clock, the two
earliest arm clocks exist, are at most `J`, and the
earliest either/both clocks are their min/max. -/
theorem exists_earliest_arm_clocks_param {low t J : ℕ}
    (h : BothCertThrough (230 + 256 * low + 65536 * t) J) :
    ∃ A B K₁ K₂, A ≤ J ∧ B ≤ J ∧ K₁ = min A B ∧
      K₂ = max A B ∧ K₂ - K₁ = (A - B) + (B - A) ∧
      Arm1CertThrough (230 + 256 * low + 65536 * t) A ∧
      Arm2CertThrough (230 + 256 * low + 65536 * t) B := by
  obtain ⟨A, ⟨hAJ, hA, hAbefore⟩, -⟩ :=
    exists_unique_earliest_arm1_clock h.1
  obtain ⟨B, ⟨hBJ, hB, hBbefore⟩, -⟩ :=
    exists_unique_earliest_arm2_clock h.2
  obtain ⟨K₁, ⟨-, hK₁either, hK₁before⟩, -⟩ :=
    exists_unique_earliest_either
      (eitherCertThrough_of_bothCertThrough h)
  obtain ⟨K₂, ⟨-, hK₂both, hK₂before⟩, -⟩ :=
    exists_unique_earliest_both h
  have hgap := earliest_gap_eq_arm_clock_spread
    ⟨hK₁either, hK₁before⟩ ⟨hK₂both, hK₂before⟩
    ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩
  exact ⟨A, B, K₁, K₂, hAJ, hBJ,
    earliest_either_eq_min_arm_clocks
      ⟨hK₁either, hK₁before⟩ ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩,
    earliest_both_eq_max_arm_clocks
      ⟨hK₂both, hK₂before⟩ ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩,
    hgap.2, hA, hB⟩

end B17SlopeTests

#print axioms B17SlopeTests.eitherCertThrough_iff_arm
#print axioms B17SlopeTests.bothCertThrough_iff_arm
#print axioms B17SlopeTests.arm1CertThrough_mono
#print axioms B17SlopeTests.arm2CertThrough_mono
#print axioms B17SlopeTests.earliest_arm1_clock_unique
#print axioms B17SlopeTests.earliest_arm2_clock_unique
#print axioms B17SlopeTests.exists_unique_earliest_arm1_clock
#print axioms B17SlopeTests.exists_unique_earliest_arm2_clock
#print axioms B17SlopeTests.earliest_either_eq_min_arm_clocks
#print axioms B17SlopeTests.earliest_both_eq_max_arm_clocks
#print axioms B17SlopeTests.earliest_gap_eq_arm_clock_spread
#print axioms B17SlopeTests.arm1_clock_lt_arm2_clock_iff
#print axioms B17SlopeTests.arm2_clock_lt_arm1_clock_iff
#print axioms B17SlopeTests.arm_clocks_eq_iff_both_at_each
#print axioms B17SlopeTests.exists_earliest_arm_clocks_param
