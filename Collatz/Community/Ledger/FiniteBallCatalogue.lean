import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite ternary-ball catalogues leave an uncovered cylinder

Counting core of tcejvan19's finite-catalogue obstruction
(lean-133e0738b7f0): a finite catalogue of ternary balls
`C(r_i, d_i) = {x | x % 3 ^ d_i = r_i % 3 ^ d_i}` of total weight
`∑ 3 ^ (-d_i) < 1` cannot cover every residue class modulo `3 ^ D`
(`D` at least every depth), because ball `i` meets exactly
`3 ^ (D - d_i)` of the `3 ^ D` residue classes.  Hence some residue
class modulo `3 ^ D` is disjoint from every ball.  The Scope-B
arithmetic instances from the part goal are recorded at the end.
This is an obstruction to finite address catalogues only; it does not
discharge either callback. -/

namespace CollatzConjecture.FiniteBallCatalogue

open Finset

/-- Residues mod `3 ^ D` lying in the ternary ball `C(r, d)`. -/
def ballResidues (D r d : ℕ) : Finset ℕ :=
  (Finset.range (3 ^ D)).filter (fun x => x % 3 ^ d = r % 3 ^ d)

/-- A depth-`d` ball meets exactly `3 ^ (D - d)` residues mod `3 ^ D`. -/
theorem card_ballResidues {D r d : ℕ} (hd : d ≤ D) :
    (ballResidues D r d).card = 3 ^ (D - d) := by
  have hsplit : 3 ^ D = 3 ^ d * 3 ^ (D - d) := by
    rw [← pow_add, Nat.add_sub_cancel' hd]
  have hpos : 0 < 3 ^ d := pow_pos (by norm_num) d
  have himage : ballResidues D r d =
      (Finset.range (3 ^ (D - d))).image
        (fun k => r % 3 ^ d + 3 ^ d * k) := by
    ext x
    simp only [ballResidues, Finset.mem_filter, Finset.mem_range,
      Finset.mem_image]
    constructor
    · rintro ⟨hx, hmod⟩
      refine ⟨x / 3 ^ d, ?_, ?_⟩
      · rw [hsplit] at hx
        exact Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm] at hx ⊢; exact hx)
      · rw [← hmod]
        exact Nat.mod_add_div x (3 ^ d)
    · rintro ⟨k, hk, rfl⟩
      constructor
      · rw [hsplit]
        have h1 : r % 3 ^ d < 3 ^ d := Nat.mod_lt _ hpos
        calc r % 3 ^ d + 3 ^ d * k < 3 ^ d + 3 ^ d * k :=
              Nat.add_lt_add_right h1 _
          _ = 3 ^ d * (k + 1) := by ring
          _ ≤ 3 ^ d * 3 ^ (D - d) :=
              Nat.mul_le_mul_left _ hk
      · rw [Nat.mul_comm (3 ^ d) k, Nat.add_mul_mod_self_right, Nat.mod_mod]
  rw [himage, Finset.card_image_of_injective _ (fun a b hab => by
    have := Nat.add_left_cancel hab
    exact Nat.eq_of_mul_eq_mul_left hpos this), Finset.card_range]

/-- Integer form: if the scaled weights sum below `3 ^ D`, some residue
class modulo `3 ^ D` misses every ball in the finite catalogue. -/
theorem exists_uncovered_residue {ι : Type*} (t : Finset ι)
    (r d : ι → ℕ) {D : ℕ} (hd : ∀ i ∈ t, d i ≤ D)
    (hweight : ∑ i ∈ t, 3 ^ (D - d i) < 3 ^ D) :
    ∃ x < 3 ^ D, ∀ i ∈ t, x % 3 ^ d i ≠ r i % 3 ^ d i := by
  by_contra hcon
  push Not at hcon
  have hcover : Finset.range (3 ^ D) ⊆
      t.biUnion (fun i => ballResidues D (r i) (d i)) := by
    intro x hx
    simp only [Finset.mem_range] at hx
    obtain ⟨i, hit, hi⟩ := hcon x hx
    exact Finset.mem_biUnion.mpr ⟨i, hit, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hx, hi⟩⟩
  have hcard := Finset.card_le_card hcover
  rw [Finset.card_range] at hcard
  have hunion := Finset.card_biUnion_le (s := t)
    (t := fun i => ballResidues D (r i) (d i))
  have hsum : ∑ i ∈ t, (ballResidues D (r i) (d i)).card =
      ∑ i ∈ t, 3 ^ (D - d i) :=
    Finset.sum_congr rfl (fun i hi => card_ballResidues (hd i hi))
  omega

/-- Rational form as stated in the part: total weight `∑ 3 ^ (-d_i) < 1`
leaves a residue class modulo `3 ^ D` disjoint from all balls. -/
theorem exists_uncovered_of_weight_lt_one {ι : Type*} (t : Finset ι)
    (r d : ι → ℕ) {D : ℕ} (hd : ∀ i ∈ t, d i ≤ D)
    (hweight : ∑ i ∈ t, (1 : ℚ) / 3 ^ d i < 1) :
    ∃ x < 3 ^ D, ∀ i ∈ t, x % 3 ^ d i ≠ r i % 3 ^ d i := by
  apply exists_uncovered_residue t r d hd
  have hcast : ((∑ i ∈ t, 3 ^ (D - d i) : ℕ) : ℚ) < 3 ^ D := by
    have hterm : ∀ i ∈ t,
        ((3 ^ (D - d i) : ℕ) : ℚ) = 3 ^ D * ((1 : ℚ) / 3 ^ d i) := by
      intro i hi
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_sub₀ (3 : ℚ) (by norm_num) (hd i hi)]
      field_simp
    have hsumcast : ((∑ i ∈ t, 3 ^ (D - d i) : ℕ) : ℚ) =
        ∑ i ∈ t, ((3 ^ (D - d i) : ℕ) : ℚ) := map_sum (Nat.castRingHom ℚ) _ t
    rw [hsumcast, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hpos : (0 : ℚ) < 3 ^ D := by positivity
    calc 3 ^ D * ∑ i ∈ t, (1 : ℚ) / 3 ^ d i
        < 3 ^ D * 1 := by exact mul_lt_mul_of_pos_left hweight hpos
      _ = 3 ^ D := mul_one _
  exact_mod_cast hcast

/-- Scope-B ball-measure instance from the part goal. -/
theorem scopeB_measure : (30007 : ℚ) / 177147 < 1 ∧
    (26741 : ℚ) / 177147 < 30007 / 177147 := by norm_num

/-- Scope-B modulus and `C(1, 11)` disjointness arithmetic. -/
theorem scopeB_arithmetic : 177147 = 3 ^ 11 ∧ 253013 % 177147 = 75866 := by
  norm_num

end CollatzConjecture.FiniteBallCatalogue
