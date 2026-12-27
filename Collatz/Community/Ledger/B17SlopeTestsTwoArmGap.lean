import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmOnlyInterval

/-!
# B17 slope tests: gap between earliest either and both clocks

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slice gave the arm-only
interval before the earliest both clock.  This slice compares
the earliest either-arm clock `K₁` with the earliest both-arm
clock `K₂`: both are unique when they exist, `K₁ ≤ K₂`,
equality holds iff neither arm certifies before `K₂` (a direct
jump to both), strict inequality holds iff some exactly-one
clock precedes `K₂`, and every clock in `[K₁, K₂)` is
exactly-one of the same arm type as at `K₁`.  Equivalently the
gap `K₂ - K₁` is zero, resp. positive, in those two cases.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- The earliest either clock, described by either plus
neither before, is unique. -/
theorem earliest_either_unique {r K K' : ℕ}
    (hK : EitherCertThrough r K ∧
      ∀ L, L < K → NeitherCertThrough r L)
    (hK' : EitherCertThrough r K' ∧
      ∀ L, L < K' → NeitherCertThrough r L) :
    K = K' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hK'.2 K hlt hK.1
  · exact hK.2 K' hlt hK'.1

/-- From an either clock there is a unique earliest either
clock, before which neither arm certifies. -/
theorem exists_unique_earliest_either {r J : ℕ}
    (h : EitherCertThrough r J) :
    ∃! K, K ≤ J ∧ EitherCertThrough r K ∧
      ∀ L, L < K → NeitherCertThrough r L := by
  classical
  set K := Nat.find (⟨J, h⟩ :
    ∃ K, EitherCertThrough r K) with hK
  have hKspec : EitherCertThrough r K :=
    Nat.find_spec (⟨J, h⟩ : ∃ K, EitherCertThrough r K)
  have hbefore : ∀ L, L < K → NeitherCertThrough r L :=
    fun L hL heither => Nat.find_min _ hL heither
  refine ⟨K, ⟨Nat.find_min' _ h, hKspec, hbefore⟩, ?_⟩
  intro K' hK'
  exact earliest_either_unique ⟨hK'.2.1, hK'.2.2⟩
    ⟨hKspec, hbefore⟩

/-- From a both clock there is a unique earliest both
clock, before which both-arm certification fails. -/
theorem exists_unique_earliest_both {r J : ℕ}
    (h : BothCertThrough r J) :
    ∃! K, K ≤ J ∧ BothCertThrough r K ∧
      ∀ L, L < K → ¬ BothCertThrough r L := by
  classical
  set K := Nat.find (⟨J, h⟩ :
    ∃ K, BothCertThrough r K) with hK
  have hKspec : BothCertThrough r K :=
    Nat.find_spec (⟨J, h⟩ : ∃ K, BothCertThrough r K)
  have hbefore : ∀ L, L < K → ¬ BothCertThrough r L :=
    fun L hL => Nat.find_min _ hL
  refine ⟨K, ⟨Nat.find_min' _ h, hKspec, hbefore⟩, ?_⟩
  intro K' hK'
  exact earliest_both_unique ⟨hK'.2.1, hK'.2.2⟩
    ⟨hKspec, hbefore⟩

/-- The earliest either clock is no later than the earliest
both clock. -/
theorem earliest_either_le_earliest_both {r K₁ K₂ : ℕ}
    (h₁ : EitherCertThrough r K₁ ∧
      ∀ L, L < K₁ → NeitherCertThrough r L)
    (h₂ : BothCertThrough r K₂ ∧
      ∀ L, L < K₂ → ¬ BothCertThrough r L) :
    K₁ ≤ K₂ := by
  by_contra hlt
  push Not at hlt
  exact h₁.2 K₂ hlt
    (eitherCertThrough_of_bothCertThrough h₂.1)

/-- Earliest either equals earliest both iff neither arm
certifies at any clock before the earliest both clock. -/
theorem earliest_eq_iff_neither_before_both {r K₁ K₂ : ℕ}
    (h₁ : EitherCertThrough r K₁ ∧
      ∀ L, L < K₁ → NeitherCertThrough r L)
    (h₂ : BothCertThrough r K₂ ∧
      ∀ L, L < K₂ → ¬ BothCertThrough r L) :
    K₁ = K₂ ↔ ∀ L, L < K₂ → NeitherCertThrough r L := by
  constructor
  · intro heq L hL
    exact h₁.2 L (heq ▸ hL)
  · intro hneither
    have hle := earliest_either_le_earliest_both h₁ h₂
    by_contra hne
    exact hneither K₁ (lt_of_le_of_ne hle hne) h₁.1

/-- Earliest either is strictly before earliest both iff
some exactly-one clock precedes the earliest both clock. -/
theorem earliest_lt_iff_exists_exactlyOne_before_both
    {r K₁ K₂ : ℕ}
    (h₁ : EitherCertThrough r K₁ ∧
      ∀ L, L < K₁ → NeitherCertThrough r L)
    (h₂ : BothCertThrough r K₂ ∧
      ∀ L, L < K₂ → ¬ BothCertThrough r L) :
    K₁ < K₂ ↔
      ∃ L, L < K₂ ∧ ExactlyOneCertThrough r L := by
  constructor
  · intro hlt
    exact ⟨K₁, hlt, h₁.1, h₂.2 K₁ hlt⟩
  · rintro ⟨L, hLK₂, hexact⟩
    have hK₁L : K₁ ≤ L := by
      by_contra hlt
      push Not at hlt
      exact h₁.2 L hlt hexact.1
    exact lt_of_le_of_lt hK₁L hLK₂

/-- Every clock from the earliest either clock up to (but
not including) the earliest both clock is exactly-one, of
the same arm type as at the earliest either clock. -/
theorem exactlyOne_between_earliest {r K₁ K₂ L : ℕ}
    (h₁ : EitherCertThrough r K₁ ∧
      ∀ L, L < K₁ → NeitherCertThrough r L)
    (h₂ : BothCertThrough r K₂ ∧
      ∀ L, L < K₂ → ¬ BothCertThrough r L)
    (hK₁L : K₁ ≤ L) (hLK₂ : L < K₂) :
    ExactlyOneCertThrough r L ∧
      ((Arm1OnlyCertThrough r K₁ ∧
          Arm1OnlyCertThrough r L) ∨
        (Arm2OnlyCertThrough r K₁ ∧
          Arm2OnlyCertThrough r L)) := by
  have hexactL : ExactlyOneCertThrough r L :=
    ⟨eitherCertThrough_mono hK₁L h₁.1, h₂.2 L hLK₂⟩
  have hexactK₁ : ExactlyOneCertThrough r K₁ :=
    ⟨h₁.1, h₂.2 K₁ (lt_of_le_of_lt hK₁L hLK₂)⟩
  exact ⟨hexactL, armOnly_type_unique hexactK₁ hexactL⟩

/-- The gap between earliest both and earliest either is
zero iff neither arm certifies before the earliest both
clock. -/
theorem earliest_gap_eq_zero_iff {r K₁ K₂ : ℕ}
    (h₁ : EitherCertThrough r K₁ ∧
      ∀ L, L < K₁ → NeitherCertThrough r L)
    (h₂ : BothCertThrough r K₂ ∧
      ∀ L, L < K₂ → ¬ BothCertThrough r L) :
    K₂ - K₁ = 0 ↔
      ∀ L, L < K₂ → NeitherCertThrough r L := by
  have hle := earliest_either_le_earliest_both h₁ h₂
  rw [← earliest_eq_iff_neither_before_both h₁ h₂]
  omega

/-- The gap between earliest both and earliest either is
positive iff some exactly-one clock precedes the earliest
both clock. -/
theorem earliest_gap_pos_iff {r K₁ K₂ : ℕ}
    (h₁ : EitherCertThrough r K₁ ∧
      ∀ L, L < K₁ → NeitherCertThrough r L)
    (h₂ : BothCertThrough r K₂ ∧
      ∀ L, L < K₂ → ¬ BothCertThrough r L) :
    0 < K₂ - K₁ ↔
      ∃ L, L < K₂ ∧ ExactlyOneCertThrough r L := by
  rw [← earliest_lt_iff_exists_exactlyOne_before_both h₁ h₂]
  omega

/-- Source parameterization: from a both clock, the
earliest either and both clocks exist with `K₁ ≤ K₂ ≤ J`,
and the interval `[K₁, K₂)` is exactly-one throughout. -/
theorem exists_earliest_gap_param {low t J : ℕ}
    (h : BothCertThrough (230 + 256 * low + 65536 * t) J) :
    ∃ K₁ K₂, K₁ ≤ K₂ ∧ K₂ ≤ J ∧
      EitherCertThrough (230 + 256 * low + 65536 * t) K₁ ∧
      (∀ L, L < K₁ →
        NeitherCertThrough (230 + 256 * low + 65536 * t) L) ∧
      BothCertThrough (230 + 256 * low + 65536 * t) K₂ ∧
      (∀ L, L < K₂ →
        ¬ BothCertThrough (230 + 256 * low + 65536 * t) L) ∧
      ∀ L, K₁ ≤ L → L < K₂ →
        ExactlyOneCertThrough
          (230 + 256 * low + 65536 * t) L := by
  obtain ⟨K₂, ⟨hK₂J, hK₂both, hK₂before⟩, -⟩ :=
    exists_unique_earliest_both h
  obtain ⟨K₁, ⟨-, hK₁either, hK₁before⟩, -⟩ :=
    exists_unique_earliest_either
      (eitherCertThrough_of_bothCertThrough h)
  refine ⟨K₁, K₂,
    earliest_either_le_earliest_both
      ⟨hK₁either, hK₁before⟩ ⟨hK₂both, hK₂before⟩,
    hK₂J, hK₁either, hK₁before, hK₂both, hK₂before, ?_⟩
  intro L hK₁L hLK₂
  exact (exactlyOne_between_earliest
    ⟨hK₁either, hK₁before⟩ ⟨hK₂both, hK₂before⟩
    hK₁L hLK₂).1

end B17SlopeTests

#print axioms B17SlopeTests.earliest_either_unique
#print axioms B17SlopeTests.exists_unique_earliest_either
#print axioms B17SlopeTests.exists_unique_earliest_both
#print axioms B17SlopeTests.earliest_either_le_earliest_both
#print axioms B17SlopeTests.earliest_eq_iff_neither_before_both
#print axioms B17SlopeTests.earliest_lt_iff_exists_exactlyOne_before_both
#print axioms B17SlopeTests.exactlyOne_between_earliest
#print axioms B17SlopeTests.earliest_gap_eq_zero_iff
#print axioms B17SlopeTests.earliest_gap_pos_iff
#print axioms B17SlopeTests.exists_earliest_gap_param
