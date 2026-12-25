import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmOnlyEarliest

/-!
# B17 slope tests: arm-only interval before the earliest both clock

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slice found the earliest
arm-only clock.  This slice adds: arm-only (and exactly-one)
clocks form a convex interval; the earliest arm-only /
exactly-one / both clock is unique when it exists; and at
the earliest both clock either certification jumps directly
from neither to both, or there is a nonempty arm-only
interval, of one fixed arm type, immediately before it.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- An arm-only clock is an either clock. -/
theorem either_of_armOnly {r J : ℕ}
    (h : Arm1OnlyCertThrough r J ∨ Arm2OnlyCertThrough r J) :
    EitherCertThrough r J := by
  rcases h with h1 | h2
  · exact Or.inl h1.1
  · exact Or.inr h2.1

/-- Arm1-only clocks are convex: between two of them every
clock is arm1-only. -/
theorem arm1Only_between {r J K L : ℕ}
    (hJ : Arm1OnlyCertThrough r J)
    (hK : Arm1OnlyCertThrough r K)
    (hJL : J ≤ L) (hLK : L ≤ K) :
    Arm1OnlyCertThrough r L :=
  ⟨certThrough_mono _ _ hJL hJ.1,
    fun h2 => hK.2 (certThrough_mono _ _ hLK h2)⟩

/-- Arm2-only clocks are convex. -/
theorem arm2Only_between {r J K L : ℕ}
    (hJ : Arm2OnlyCertThrough r J)
    (hK : Arm2OnlyCertThrough r K)
    (hJL : J ≤ L) (hLK : L ≤ K) :
    Arm2OnlyCertThrough r L :=
  ⟨certThrough_mono _ _ hJL hJ.1,
    fun h1 => hK.2 (certThrough_mono _ _ hLK h1)⟩

/-- Exactly-one clocks are convex, with the same arm type
throughout the interval. -/
theorem exactlyOne_between {r J K L : ℕ}
    (hJ : ExactlyOneCertThrough r J)
    (hK : ExactlyOneCertThrough r K)
    (hJL : J ≤ L) (hLK : L ≤ K) :
    ExactlyOneCertThrough r L ∧
      ((Arm1OnlyCertThrough r J ∧ Arm1OnlyCertThrough r L) ∨
        (Arm2OnlyCertThrough r J ∧ Arm2OnlyCertThrough r L)) := by
  rcases armOnly_type_unique hJ hK with ⟨h1, h1'⟩ | ⟨h2, h2'⟩
  · have hL : Arm1OnlyCertThrough r L :=
      arm1Only_between h1 h1' hJL hLK
    exact ⟨exactlyOne_iff_armOnly.mpr (Or.inl hL), Or.inl ⟨h1, hL⟩⟩
  · have hL : Arm2OnlyCertThrough r L :=
      arm2Only_between h2 h2' hJL hLK
    exact ⟨exactlyOne_iff_armOnly.mpr (Or.inr hL), Or.inr ⟨h2, hL⟩⟩

/-- The earliest arm-only clock, if described by arm-only
plus neither before, is unique. -/
theorem earliest_armOnly_unique {r K K' : ℕ}
    (hK : (Arm1OnlyCertThrough r K ∨ Arm2OnlyCertThrough r K) ∧
      ∀ L, L < K → NeitherCertThrough r L)
    (hK' : (Arm1OnlyCertThrough r K' ∨ Arm2OnlyCertThrough r K') ∧
      ∀ L, L < K' → NeitherCertThrough r L) :
    K = K' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hK'.2 K hlt (either_of_armOnly hK.1)
  · exact hK.2 K' hlt (either_of_armOnly hK'.1)

/-- The earliest exactly-one clock is unique. -/
theorem earliest_exactlyOne_unique {r K K' : ℕ}
    (hK : ExactlyOneCertThrough r K ∧
      ∀ L, L < K → NeitherCertThrough r L)
    (hK' : ExactlyOneCertThrough r K' ∧
      ∀ L, L < K' → NeitherCertThrough r L) :
    K = K' :=
  earliest_armOnly_unique
    ⟨exactlyOne_iff_armOnly.mp hK.1, hK.2⟩
    ⟨exactlyOne_iff_armOnly.mp hK'.1, hK'.2⟩

/-- From an exactly-one clock there is a unique earliest
exactly-one clock, before which neither arm certifies. -/
theorem exists_unique_earliest_exactlyOne {r J : ℕ}
    (h : ExactlyOneCertThrough r J) :
    ∃! K, ExactlyOneCertThrough r K ∧
      ∀ L, L < K → NeitherCertThrough r L := by
  obtain ⟨K, _hKJ, hK, hbefore⟩ :=
    exists_earliest_exactlyOne_armOnly h
  refine ⟨K, ⟨exactlyOne_iff_armOnly.mpr hK, hbefore⟩, ?_⟩
  intro K' hK'
  exact earliest_exactlyOne_unique hK'
    ⟨exactlyOne_iff_armOnly.mpr hK, hbefore⟩

/-- The earliest both clock, described by both plus not-both
before, is unique. -/
theorem earliest_both_unique {r K K' : ℕ}
    (hK : BothCertThrough r K ∧
      ∀ L, L < K → ¬ BothCertThrough r L)
    (hK' : BothCertThrough r K' ∧
      ∀ L, L < K' → ¬ BothCertThrough r L) :
    K = K' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hK'.2 K hlt hK.1
  · exact hK.2 K' hlt hK'.1

/-- Earliest both clock dichotomy: either neither arm
certifies at any earlier clock (a direct jump to both), or
there is an earliest arm-only clock `K` before it and every
clock in `[K, K₂)` is exactly-one of the same arm type as
at `K`. -/
theorem both_direct_or_armOnly_interval {r J : ℕ}
    (h : BothCertThrough r J) :
    ∃ K₂, K₂ ≤ J ∧ BothCertThrough r K₂ ∧
      (∀ L, L < K₂ → ¬ BothCertThrough r L) ∧
      ((∀ L, L < K₂ → NeitherCertThrough r L) ∨
        ∃ K, K < K₂ ∧
          (Arm1OnlyCertThrough r K ∨ Arm2OnlyCertThrough r K) ∧
          (∀ L, L < K → NeitherCertThrough r L) ∧
          ∀ L, K ≤ L → L < K₂ →
            ExactlyOneCertThrough r L ∧
              ((Arm1OnlyCertThrough r K ∧
                  Arm1OnlyCertThrough r L) ∨
                (Arm2OnlyCertThrough r K ∧
                  Arm2OnlyCertThrough r L))) := by
  classical
  set K₂ := Nat.find (⟨J, h⟩ :
    ∃ K, BothCertThrough r K) with hK₂
  have hK₂both : BothCertThrough r K₂ :=
    Nat.find_spec (⟨J, h⟩ : ∃ K, BothCertThrough r K)
  have hK₂J : K₂ ≤ J := Nat.find_min' _ h
  have hbefore : ∀ L, L < K₂ → ¬ BothCertThrough r L :=
    fun L hL => Nat.find_min _ hL
  refine ⟨K₂, hK₂J, hK₂both, hbefore, ?_⟩
  by_cases hpre : ∃ L, L < K₂ ∧ EitherCertThrough r L
  · obtain ⟨L, hLK₂, hL⟩ := hpre
    have hexact : ExactlyOneCertThrough r L :=
      ⟨hL, hbefore L hLK₂⟩
    obtain ⟨K, hKL, hK, hKbefore⟩ :=
      exists_earliest_exactlyOne_armOnly hexact
    refine Or.inr ⟨K, lt_of_le_of_lt hKL hLK₂, hK, hKbefore, ?_⟩
    intro L' hKL' hL'K₂
    have heither : EitherCertThrough r L' := by
      rcases hK with h1 | h2
      · exact Or.inl (certThrough_mono _ _ hKL' h1.1)
      · exact Or.inr (certThrough_mono _ _ hKL' h2.1)
    have hexact' : ExactlyOneCertThrough r L' :=
      ⟨heither, hbefore L' hL'K₂⟩
    refine ⟨hexact', ?_⟩
    rcases armOnly_type_unique
        (exactlyOne_iff_armOnly.mpr hK) hexact' with
      ⟨h1, h1'⟩ | ⟨h2, h2'⟩
    · exact Or.inl ⟨h1, h1'⟩
    · exact Or.inr ⟨h2, h2'⟩
  · refine Or.inl (fun L hLK₂ heither => ?_)
    exact hpre ⟨L, hLK₂, heither⟩

/-- Source parameterization of the earliest-both dichotomy. -/
theorem both_direct_or_armOnly_interval_param
    {low t J : ℕ}
    (h : BothCertThrough (230 + 256 * low + 65536 * t) J) :
    ∃ K₂, K₂ ≤ J ∧
      BothCertThrough (230 + 256 * low + 65536 * t) K₂ ∧
      (∀ L, L < K₂ →
        ¬ BothCertThrough (230 + 256 * low + 65536 * t) L) ∧
      ((∀ L, L < K₂ →
          NeitherCertThrough (230 + 256 * low + 65536 * t) L) ∨
        ∃ K, K < K₂ ∧
          (Arm1OnlyCertThrough (230 + 256 * low + 65536 * t) K ∨
            Arm2OnlyCertThrough (230 + 256 * low + 65536 * t) K) ∧
          (∀ L, L < K →
            NeitherCertThrough (230 + 256 * low + 65536 * t) L) ∧
          ∀ L, K ≤ L → L < K₂ →
            ExactlyOneCertThrough (230 + 256 * low + 65536 * t) L ∧
              ((Arm1OnlyCertThrough
                    (230 + 256 * low + 65536 * t) K ∧
                  Arm1OnlyCertThrough
                    (230 + 256 * low + 65536 * t) L) ∨
                (Arm2OnlyCertThrough
                    (230 + 256 * low + 65536 * t) K ∧
                  Arm2OnlyCertThrough
                    (230 + 256 * low + 65536 * t) L))) :=
  both_direct_or_armOnly_interval h

end B17SlopeTests

#print axioms B17SlopeTests.either_of_armOnly
#print axioms B17SlopeTests.arm1Only_between
#print axioms B17SlopeTests.arm2Only_between
#print axioms B17SlopeTests.exactlyOne_between
#print axioms B17SlopeTests.earliest_armOnly_unique
#print axioms B17SlopeTests.earliest_exactlyOne_unique
#print axioms B17SlopeTests.exists_unique_earliest_exactlyOne
#print axioms B17SlopeTests.earliest_both_unique
#print axioms B17SlopeTests.both_direct_or_armOnly_interval
#print axioms B17SlopeTests.both_direct_or_armOnly_interval_param
