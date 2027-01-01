import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmOrder

/-!
# B17 slope tests: arm-only refinement of exactly-one

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slices gave the two-arm phase
trichotomy (neither / exactly-one / both), its interval and
persistence structure, and phase order constraints.  This
slice refines exactly-one by which arm certifies: arm1-only
and arm2-only are disjoint, together exhaust exactly-one,
give a four-phase classification, each persists or advances
to both, and the two arm-only phases cannot occur at any two
clocks for the same `r` (the earlier arm's certificate
persists to the later clock).

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- Arm 1 certifies through `J` and arm 2 does not. -/
def Arm1OnlyCertThrough (r J : ℕ) : Prop :=
  CertThrough (expOf 5 (arm1Start r)) (fwd (arm1Start r)) J ∧
    ¬ CertThrough (expOf 7 (arm2Start r)) (fwd (arm2Start r)) J

/-- Arm 2 certifies through `J` and arm 1 does not. -/
def Arm2OnlyCertThrough (r J : ℕ) : Prop :=
  CertThrough (expOf 7 (arm2Start r)) (fwd (arm2Start r)) J ∧
    ¬ CertThrough (expOf 5 (arm1Start r)) (fwd (arm1Start r)) J

/-- Exactly-one is arm1-only or arm2-only. -/
theorem exactlyOne_iff_armOnly {r J : ℕ} :
    ExactlyOneCertThrough r J ↔
      Arm1OnlyCertThrough r J ∨ Arm2OnlyCertThrough r J := by
  constructor
  · rintro ⟨h1 | h2, hboth⟩
    · exact Or.inl ⟨h1, fun h2 => hboth ⟨h1, h2⟩⟩
    · exact Or.inr ⟨h2, fun h1 => hboth ⟨h1, h2⟩⟩
  · rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
    · exact ⟨Or.inl h1, fun hboth => h2 hboth.2⟩
    · exact ⟨Or.inr h2, fun hboth => h1 hboth.1⟩

/-- The two arm-only phases are disjoint at one clock. -/
theorem not_arm1Only_and_arm2Only {r J : ℕ}
    (h1 : Arm1OnlyCertThrough r J)
    (h2 : Arm2OnlyCertThrough r J) : False :=
  h1.2 h2.1

/-- Four-phase classification: neither, arm1-only,
arm2-only, or both. -/
theorem certThrough_four_phase (r J : ℕ) :
    NeitherCertThrough r J ∨ Arm1OnlyCertThrough r J ∨
      Arm2OnlyCertThrough r J ∨ BothCertThrough r J := by
  rcases certThrough_trichotomy r J with h | h | h
  · exact Or.inl h
  · rcases exactlyOne_iff_armOnly.mp h with h1 | h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Arm1-only persists as arm1-only or advances to both. -/
theorem arm1Only_or_both_of_le {r J K : ℕ} (hJK : J ≤ K)
    (h : Arm1OnlyCertThrough r J) :
    Arm1OnlyCertThrough r K ∨ BothCertThrough r K := by
  have h1 : CertThrough (expOf 5 (arm1Start r))
      (fwd (arm1Start r)) K := certThrough_mono _ _ hJK h.1
  by_cases h2 : CertThrough (expOf 7 (arm2Start r))
      (fwd (arm2Start r)) K
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

/-- Arm2-only persists as arm2-only or advances to both. -/
theorem arm2Only_or_both_of_le {r J K : ℕ} (hJK : J ≤ K)
    (h : Arm2OnlyCertThrough r J) :
    Arm2OnlyCertThrough r K ∨ BothCertThrough r K := by
  have h2 : CertThrough (expOf 7 (arm2Start r))
      (fwd (arm2Start r)) K := certThrough_mono _ _ hJK h.1
  by_cases h1 : CertThrough (expOf 5 (arm1Start r))
      (fwd (arm1Start r)) K
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h2, h1⟩

/-- Arm1-only and arm2-only cannot occur at any two clocks
for the same `r`: whichever clock is earlier, its arm's
certificate persists to the later clock, contradicting the
other arm-only phase there. -/
theorem not_arm1Only_arm2Only_any {r J K : ℕ}
    (h1 : Arm1OnlyCertThrough r J)
    (h2 : Arm2OnlyCertThrough r K) : False := by
  rcases le_total J K with hJK | hKJ
  · exact h2.2 (certThrough_mono _ _ hJK h1.1)
  · exact h1.2 (certThrough_mono _ _ hKJ h2.1)

/-- In range, count one is arm1-only or arm2-only. -/
theorem count_eq_one_iff_armOnly {r S J : ℕ}
    (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S) :
    twoArmCertCount r S J = 1 ↔
      Arm1OnlyCertThrough r J ∨ Arm2OnlyCertThrough r J :=
  (exactlyOneCertThrough_iff_count_eq_one hr hJ hJS).symm.trans
    exactlyOne_iff_armOnly

/-- Source parameterization: exactly-one is arm-only. -/
theorem exactlyOne_iff_armOnly_param {low t J : ℕ} :
    ExactlyOneCertThrough (230 + 256 * low + 65536 * t) J ↔
      Arm1OnlyCertThrough (230 + 256 * low + 65536 * t) J ∨
        Arm2OnlyCertThrough (230 + 256 * low + 65536 * t) J :=
  exactlyOne_iff_armOnly

end B17SlopeTests

#print axioms B17SlopeTests.exactlyOne_iff_armOnly
#print axioms B17SlopeTests.not_arm1Only_and_arm2Only
#print axioms B17SlopeTests.certThrough_four_phase
#print axioms B17SlopeTests.arm1Only_or_both_of_le
#print axioms B17SlopeTests.arm2Only_or_both_of_le
#print axioms B17SlopeTests.not_arm1Only_arm2Only_any
#print axioms B17SlopeTests.count_eq_one_iff_armOnly
#print axioms B17SlopeTests.exactlyOne_iff_armOnly_param
