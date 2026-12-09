import Collatz.Ledger.AllOddExitSwitch

/-! # Returning to a smaller normalized adjacent pair -/

namespace CollatzConjecture

open Function

/-- Boundedness of the normalized adjacent pair disagrees in either order. -/
def AdjacentPairMismatch (z : ℕ) : Prop :=
  ¬(HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 2))

/-- An affine return to the same pair type, with the two branches exchanged. -/
structure AdjacentPairReturn where
  clock : ℕ
  residue : ℕ
  image : ℕ
  imageSlope : ℕ

def AdjacentPairReturn.Valid (c : AdjacentPairReturn) : Prop :=
  c.residue < 2 ^ c.clock ∧ c.image < c.residue ∧ c.imageSlope ≤ 2 ^ c.clock ∧
    c.image % 3 = 2 ∧ c.imageSlope % 3 = 0 ∧
    shortcutStep^[c.clock] c.residue = 9 * c.image + 2 ∧
    shortcutStep^[c.clock] (9 * c.residue + 2) = c.image ∧
    shortcutSlope c.clock c.residue = 9 * c.imageSlope ∧
    9 * shortcutSlope c.clock (9 * c.residue + 2) = c.imageSlope

instance (c : AdjacentPairReturn) : Decidable c.Valid := by
  unfold AdjacentPairReturn.Valid
  infer_instance

/-- A verified return preserves disagreement at every point of the congruence
class, and the returned parameter is smaller and congruent to two modulo three. -/
theorem AdjacentPairReturn.mismatch_iff {c : AdjacentPairReturn} (hc : c.Valid) (t : ℕ) :
    let src := c.residue + 2 ^ c.clock * t
    let dst := c.image + c.imageSlope * t
    dst < src ∧ dst % 3 = 2 ∧ (AdjacentPairMismatch src ↔ AdjacentPairMismatch dst) := by
  obtain ⟨_, hconst, hs, hmod, hmodSlope, hA, hB, hSlopeA, hSlopeB⟩ := hc
  let src := c.residue + 2 ^ c.clock * t
  let dst := c.image + c.imageSlope * t
  have ha : shortcutStep^[c.clock] src = shortcutStep^[0] (9 * dst + 2) := by
    dsimp only [src, dst]
    rw [shortcutIterate_add_pow, iterate_zero_apply, hA, hSlopeA]
    ring
  have hb : shortcutStep^[c.clock] (9 * src + 2) = shortcutStep^[0] dst := by
    dsimp only [src, dst]
    rw [show 9 * (c.residue + 2 ^ c.clock * t) + 2 =
      (9 * c.residue + 2) + 2 ^ c.clock * (9 * t) by ring,
      shortcutIterate_add_pow, iterate_zero_apply, hB]
    rw [show shortcutSlope c.clock (9 * c.residue + 2) * (9 * t) = c.imageSlope * t by
      rw [← hSlopeB]; ring]
  have ha' := propext (hasBoundedOrbit_iff_of_commonShortcutEndpoint ha)
  have hb' := propext (hasBoundedOrbit_iff_of_commonShortcutEndpoint hb)
  refine ⟨Nat.add_lt_add_of_lt_of_le hconst (Nat.mul_le_mul_right t hs), ?_, ?_⟩
  · rw [Nat.add_mod, Nat.mul_mod, hmod, hmodSlope]
    simp
  · change AdjacentPairMismatch src ↔ AdjacentPairMismatch dst
    unfold AdjacentPairMismatch
    rw [ha', hb']
    exact not_congr iff_comm

/-- Exact returns found before the tenth shortcut step. The columns are the
clock, input residue, returned residue, and returned stride. -/
def shortAdjacentPairReturns : List AdjacentPairReturn :=
  [⟨6, 14, 2, 9⟩,
   ⟨7, 94, 20, 27⟩, ⟨7, 123, 26, 27⟩,
   ⟨8, 62, 20, 81⟩, ⟨8, 91, 29, 81⟩, ⟨8, 246, 26, 27⟩,
   ⟨9, 107, 17, 81⟩, ⟨9, 155, 74, 243⟩, ⟨9, 182, 29, 81⟩,
   ⟨9, 183, 29, 81⟩, ⟨9, 322, 17, 27⟩, ⟨9, 382, 182, 243⟩]

theorem valid_of_mem_shortAdjacentPairReturns {c : AdjacentPairReturn}
    (hc : c ∈ shortAdjacentPairReturns) : c.Valid := by
  have hall : (shortAdjacentPairReturns.all fun d => decide d.Valid) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall c hc)

/-- Divergence would give a least normalized mismatch. Every verified
shrinking return is excluded for this least parameter. -/
theorem exists_adjacentMismatch_avoiding_shortReturns_of_divergence (h : ¬NoDivergentOrbit) :
    ∃ z : ℕ, z % 3 = 2 ∧ AdjacentPairMismatch z ∧
      ∀ c ∈ shortAdjacentPairReturns, z % 2 ^ c.clock ≠ c.residue := by
  classical
  have hex : ∃ z : ℕ, z % 3 = 2 ∧ AdjacentPairMismatch z := by
    obtain ⟨z, hz, hb, hu⟩ := exists_adjacent_failure_of_divergence h
    obtain ⟨hA, hB⟩ := allOddExitTwo_adjacent z
    refine ⟨z, hz, ?_⟩
    intro he
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hu
      ((hasBoundedOrbit_iff_of_commonShortcutEndpoint (u := 0) hB).2
        (he.1 ((hasBoundedOrbit_iff_of_commonShortcutEndpoint (u := 0) hA).1 hb)))
  let z := Nat.find hex
  have hz : z % 3 = 2 ∧ AdjacentPairMismatch z := Nat.find_spec hex
  refine ⟨z, hz.1, hz.2, ?_⟩
  intro c hc he
  let t := z / 2 ^ c.clock
  have hzshape : c.residue + 2 ^ c.clock * t = z := by
    rw [← he]
    exact Nat.mod_add_div z (2 ^ c.clock)
  have hreturn := AdjacentPairReturn.mismatch_iff (valid_of_mem_shortAdjacentPairReturns hc) t
  dsimp only at hreturn
  rw [hzshape] at hreturn
  obtain ⟨hlt, hmod, hm⟩ := hreturn
  exact (not_le_of_gt hlt) (Nat.find_min' hex ⟨hmod, hm.1 hz.2⟩)

end CollatzConjecture
