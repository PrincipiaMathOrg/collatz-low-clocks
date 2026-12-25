import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmOnly

/-!
# B17 slope tests: earliest arm-only clock and phase order

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slice refined exactly-one by
which arm certifies.  This slice adds: the arm-only type is
the same at any two exactly-one clocks; backwards from an
arm-only clock every earlier clock is neither or the same
arm-only; an arm-only clock precedes every both clock and
follows every neither clock; and there is an earliest
arm-only (equivalently exactly-one) clock, before which
neither arm certifies.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- The arm-only type is the same at any two exactly-one
clocks for the same `r`. -/
theorem armOnly_type_unique {r J K : ℕ}
    (hJ : ExactlyOneCertThrough r J)
    (hK : ExactlyOneCertThrough r K) :
    (Arm1OnlyCertThrough r J ∧ Arm1OnlyCertThrough r K) ∨
      (Arm2OnlyCertThrough r J ∧ Arm2OnlyCertThrough r K) := by
  rcases exactlyOne_iff_armOnly.mp hJ with h1 | h2
  · rcases exactlyOne_iff_armOnly.mp hK with h1' | h2'
    · exact Or.inl ⟨h1, h1'⟩
    · exact absurd (not_arm1Only_arm2Only_any h1 h2') (by simp)
  · rcases exactlyOne_iff_armOnly.mp hK with h1' | h2'
    · exact absurd (not_arm1Only_arm2Only_any h1' h2) (by simp)
    · exact Or.inr ⟨h2, h2'⟩

/-- Backwards from an arm1-only clock: neither, or
arm1-only. -/
theorem neither_or_arm1Only_of_le {r J K : ℕ} (hJK : J ≤ K)
    (h : Arm1OnlyCertThrough r K) :
    NeitherCertThrough r J ∨ Arm1OnlyCertThrough r J := by
  by_cases h1 : CertThrough (expOf 5 (arm1Start r))
      (fwd (arm1Start r)) J
  · refine Or.inr ⟨h1, fun h2 => h.2 ?_⟩
    exact certThrough_mono _ _ hJK h2
  · refine Or.inl (fun heither => ?_)
    rcases heither with h1' | h2
    · exact h1 h1'
    · exact h.2 (certThrough_mono _ _ hJK h2)

/-- Backwards from an arm2-only clock: neither, or
arm2-only. -/
theorem neither_or_arm2Only_of_le {r J K : ℕ} (hJK : J ≤ K)
    (h : Arm2OnlyCertThrough r K) :
    NeitherCertThrough r J ∨ Arm2OnlyCertThrough r J := by
  by_cases h2 : CertThrough (expOf 7 (arm2Start r))
      (fwd (arm2Start r)) J
  · refine Or.inr ⟨h2, fun h1 => h.2 ?_⟩
    exact certThrough_mono _ _ hJK h1
  · refine Or.inl (fun heither => ?_)
    rcases heither with h1 | h2'
    · exact h.2 (certThrough_mono _ _ hJK h1)
    · exact h2 h2'

/-- An arm1-only clock precedes every both clock. -/
theorem lt_of_arm1Only_both {r J K : ℕ}
    (h : Arm1OnlyCertThrough r J) (hb : BothCertThrough r K) :
    J < K := by
  by_contra hlt
  push Not at hlt
  exact h.2 (certThrough_mono _ _ hlt hb.2)

/-- An arm2-only clock precedes every both clock. -/
theorem lt_of_arm2Only_both {r J K : ℕ}
    (h : Arm2OnlyCertThrough r J) (hb : BothCertThrough r K) :
    J < K := by
  by_contra hlt
  push Not at hlt
  exact h.2 (certThrough_mono _ _ hlt hb.1)

/-- A neither clock precedes every arm1-only clock. -/
theorem lt_of_neither_arm1Only {r J K : ℕ}
    (h : NeitherCertThrough r J)
    (h1 : Arm1OnlyCertThrough r K) : J < K := by
  by_contra hlt
  push Not at hlt
  exact h (Or.inl (certThrough_mono _ _ hlt h1.1))

/-- A neither clock precedes every arm2-only clock. -/
theorem lt_of_neither_arm2Only {r J K : ℕ}
    (h : NeitherCertThrough r J)
    (h2 : Arm2OnlyCertThrough r K) : J < K := by
  by_contra hlt
  push Not at hlt
  exact h (Or.inr (certThrough_mono _ _ hlt h2.1))

/-- Earliest arm1-only clock: some least `K ≤ J` is
arm1-only, and neither arm certifies earlier. -/
theorem exists_earliest_arm1Only {r J : ℕ}
    (h : Arm1OnlyCertThrough r J) :
    ∃ K, K ≤ J ∧ Arm1OnlyCertThrough r K ∧
      ∀ L, L < K → NeitherCertThrough r L := by
  classical
  set K := Nat.find (⟨J, h.1⟩ :
    ∃ K, CertThrough (expOf 5 (arm1Start r))
      (fwd (arm1Start r)) K) with hK
  have hK1 : CertThrough (expOf 5 (arm1Start r))
      (fwd (arm1Start r)) K :=
    Nat.find_spec (⟨J, h.1⟩ :
      ∃ K, CertThrough (expOf 5 (arm1Start r))
        (fwd (arm1Start r)) K)
  have hKJ : K ≤ J := Nat.find_min' _ h.1
  refine ⟨K, hKJ, ⟨hK1, fun h2 => h.2 ?_⟩, fun L hL heither => ?_⟩
  · exact certThrough_mono _ _ hKJ h2
  · rcases heither with h1 | h2
    · exact Nat.find_min _ hL h1
    · exact h.2 (certThrough_mono _ _ (le_trans (le_of_lt hL) hKJ) h2)

/-- Earliest arm2-only clock: some least `K ≤ J` is
arm2-only, and neither arm certifies earlier. -/
theorem exists_earliest_arm2Only {r J : ℕ}
    (h : Arm2OnlyCertThrough r J) :
    ∃ K, K ≤ J ∧ Arm2OnlyCertThrough r K ∧
      ∀ L, L < K → NeitherCertThrough r L := by
  classical
  set K := Nat.find (⟨J, h.1⟩ :
    ∃ K, CertThrough (expOf 7 (arm2Start r))
      (fwd (arm2Start r)) K) with hK
  have hK2 : CertThrough (expOf 7 (arm2Start r))
      (fwd (arm2Start r)) K :=
    Nat.find_spec (⟨J, h.1⟩ :
      ∃ K, CertThrough (expOf 7 (arm2Start r))
        (fwd (arm2Start r)) K)
  have hKJ : K ≤ J := Nat.find_min' _ h.1
  refine ⟨K, hKJ, ⟨hK2, fun h1 => h.2 ?_⟩, fun L hL heither => ?_⟩
  · exact certThrough_mono _ _ hKJ h1
  · rcases heither with h1 | h2
    · exact h.2 (certThrough_mono _ _ (le_trans (le_of_lt hL) hKJ) h1)
    · exact Nat.find_min _ hL h2

/-- Earliest exactly-one clock, with its arm identified:
some least `K ≤ J` is arm-only, and neither arm certifies
earlier. -/
theorem exists_earliest_exactlyOne_armOnly {r J : ℕ}
    (h : ExactlyOneCertThrough r J) :
    ∃ K, K ≤ J ∧
      (Arm1OnlyCertThrough r K ∨ Arm2OnlyCertThrough r K) ∧
      ∀ L, L < K → NeitherCertThrough r L := by
  rcases exactlyOne_iff_armOnly.mp h with h1 | h2
  · obtain ⟨K, hKJ, hK, hbefore⟩ := exists_earliest_arm1Only h1
    exact ⟨K, hKJ, Or.inl hK, hbefore⟩
  · obtain ⟨K, hKJ, hK, hbefore⟩ := exists_earliest_arm2Only h2
    exact ⟨K, hKJ, Or.inr hK, hbefore⟩

/-- Source parameterization: earliest exactly-one clock
with its arm identified. -/
theorem exists_earliest_exactlyOne_armOnly_param
    {low t J : ℕ}
    (h : ExactlyOneCertThrough (230 + 256 * low + 65536 * t) J) :
    ∃ K, K ≤ J ∧
      (Arm1OnlyCertThrough (230 + 256 * low + 65536 * t) K ∨
        Arm2OnlyCertThrough (230 + 256 * low + 65536 * t) K) ∧
      ∀ L, L < K →
        NeitherCertThrough (230 + 256 * low + 65536 * t) L :=
  exists_earliest_exactlyOne_armOnly h

end B17SlopeTests

#print axioms B17SlopeTests.armOnly_type_unique
#print axioms B17SlopeTests.neither_or_arm1Only_of_le
#print axioms B17SlopeTests.neither_or_arm2Only_of_le
#print axioms B17SlopeTests.lt_of_arm1Only_both
#print axioms B17SlopeTests.lt_of_arm2Only_both
#print axioms B17SlopeTests.lt_of_neither_arm1Only
#print axioms B17SlopeTests.lt_of_neither_arm2Only
#print axioms B17SlopeTests.exists_earliest_arm1Only
#print axioms B17SlopeTests.exists_earliest_arm2Only
#print axioms B17SlopeTests.exists_earliest_exactlyOne_armOnly
#print axioms B17SlopeTests.exists_earliest_exactlyOne_armOnly_param
