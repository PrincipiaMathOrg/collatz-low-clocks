/- q1=129 phase mergers/candidates: residue-class core.
   Part lean-e7727730753d.  Merger/candidate identification, clock,
   fee and Supports statements are explicit hypotheses; this file
   proves the stated residue-class arithmetic: the merger classes
   t=41 mod64, t=56,57 mod128, t in {129,152,153,231} mod256 are
   exactly 12 disjoint classes mod256, and the candidate-X family
   t=93+256z avoids them. -/

namespace Q129PhaseCore

/-- Merger residue condition from the part goal. -/
def MergerClass (t : Nat) : Prop :=
  t % 64 = 41 ∨ t % 128 = 56 ∨ t % 128 = 57 ∨
  t % 256 = 129 ∨ t % 256 = 152 ∨ t % 256 = 153 ∨ t % 256 = 231

/-- Exact mod-256 expansion: 12 classes. -/
theorem merger_iff (t : Nat) :
    MergerClass t ↔
    t % 256 = 41 ∨ t % 256 = 105 ∨ t % 256 = 169 ∨ t % 256 = 233 ∨
    t % 256 = 56 ∨ t % 256 = 184 ∨ t % 256 = 57 ∨ t % 256 = 185 ∨
    t % 256 = 129 ∨ t % 256 = 152 ∨ t % 256 = 153 ∨ t % 256 = 231 := by
  unfold MergerClass
  omega

/-- Candidate-X family t = 93 + 256z is disjoint from merger classes. -/
theorem candidate_not_merger (z : Nat) : ¬ MergerClass (93 + 256 * z) := by
  rw [merger_iff]
  omega

/-- q1 and candidate a formulas from the goal are strictly monotone. -/
theorem q1_strictMono {t₁ t₂ : Nat} (h : t₁ < t₂) :
    356481 + 497664 * t₁ < 356481 + 497664 * t₂ := by
  have : 497664 * t₁ < 497664 * t₂ := by
    obtain ⟨d, rfl⟩ : ∃ d, t₂ = t₁ + (d + 1) := ⟨t₂ - t₁ - 1, by omega⟩
    rw [Nat.mul_add]
    have hpos : 0 < 497664 * (d + 1) := Nat.mul_pos (by decide) (by omega)
    omega
  omega

theorem a_strictMono {z₁ z₂ : Nat} (h : z₁ < z₂) :
    691732 + 1889568 * z₁ < 691732 + 1889568 * z₂ := by
  have : 1889568 * z₁ < 1889568 * z₂ := by
    obtain ⟨d, rfl⟩ : ∃ d, z₂ = z₁ + (d + 1) := ⟨z₂ - z₁ - 1, by omega⟩
    rw [Nat.mul_add]
    have hpos : 0 < 1889568 * (d + 1) := Nat.mul_pos (by decide) (by omega)
    omega
  omega

/-- Assembly: explicit merger/candidate hypotheses give the package. -/
theorem package
    (merger candidate : Nat → Prop)
    (hmerger : ∀ t, MergerClass t → merger t)
    (hcand : ∀ z, z % 32 ≠ 16 → candidate (93 + 256 * z))
    (t z : Nat) (ht : MergerClass t) (hz : z % 32 ≠ 16) :
    merger t ∧ candidate (93 + 256 * z) ∧ ¬ MergerClass (93 + 256 * z) := by
  exact ⟨hmerger t ht, hcand z hz, candidate_not_merger z⟩

end Q129PhaseCore
