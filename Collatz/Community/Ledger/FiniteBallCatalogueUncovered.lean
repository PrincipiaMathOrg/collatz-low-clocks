import Mathlib.Tactic

namespace FiniteBallCatalogueUncovered

open Finset

/-- Residues mod `3 ^ D` lying in the ternary ball `C(r, d)`, i.e.
congruent to `r` modulo `3 ^ d`. -/
def ball (D r d : ℕ) : Finset (Fin (3 ^ D)) :=
  Finset.univ.filter (fun x => x.val % 3 ^ d = r % 3 ^ d)

/-- A depth-`d` ternary ball contains at most `3 ^ (D - d)` residues
mod `3 ^ D`: the quotient `x / 3 ^ d` is injective on the ball. -/
theorem ball_card_le (D r d : ℕ) (hd : d ≤ D) :
    (ball D r d).card ≤ 3 ^ (D - d) := by
  have hpow : 3 ^ D = 3 ^ d * 3 ^ (D - d) := by
    rw [← pow_add, Nat.add_sub_cancel' hd]
  have h3 : 0 < 3 ^ d := pow_pos (by norm_num) d
  calc (ball D r d).card
      ≤ (Finset.univ : Finset (Fin (3 ^ (D - d)))).card := by
        apply Finset.card_le_card_of_injOn
          (fun x : Fin (3 ^ D) => (⟨x.val / 3 ^ d, by
            apply Nat.div_lt_of_lt_mul
            rw [← hpow]
            exact x.isLt⟩ : Fin (3 ^ (D - d))))
        · intro x _
          exact Finset.mem_univ _
        · intro x hx y hy hxy
          obtain ⟨-, hx⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
          obtain ⟨-, hy⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
          have hdiv : x.val / 3 ^ d = y.val / 3 ^ d := by
            have := congrArg Fin.val hxy
            simpa using this
          apply Fin.ext
          have hx' : x.val = 3 ^ d * (x.val / 3 ^ d) + x.val % 3 ^ d :=
            (Nat.div_add_mod x.val (3 ^ d)).symm.trans (by ring)
          have hy' : y.val = 3 ^ d * (y.val / 3 ^ d) + y.val % 3 ^ d :=
            (Nat.div_add_mod y.val (3 ^ d)).symm.trans (by ring)
          rw [hx', hy', hdiv, hx, hy]
    _ = 3 ^ (D - d) := by simp

/-- Counting core: if the total number of residues covered by a finite
catalogue is strictly below `3 ^ D`, some residue mod `3 ^ D` is
uncovered. -/
theorem exists_uncovered_of_card_sum_lt
    {ι : Type*} (D : ℕ) (s : Finset ι) (S : ι → Finset (Fin (3 ^ D)))
    (h : ∑ i ∈ s, (S i).card < 3 ^ D) :
    ∃ x : Fin (3 ^ D), ∀ i ∈ s, x ∉ S i := by
  by_contra hcon
  push_neg at hcon
  have hunion : (Finset.univ : Finset (Fin (3 ^ D))) ⊆ s.biUnion S := by
    intro x _
    obtain ⟨i, hi, hxi⟩ := hcon x
    exact Finset.mem_biUnion.mpr ⟨i, hi, hxi⟩
  have hcard : 3 ^ D ≤ ∑ i ∈ s, (S i).card := by
    calc 3 ^ D = (Finset.univ : Finset (Fin (3 ^ D))).card := by simp
    _ ≤ (s.biUnion S).card := Finset.card_le_card hunion
    _ ≤ ∑ i ∈ s, (S i).card := Finset.card_biUnion_le
  omega

/-- A finite catalogue of ternary balls `C(r i, d i)`, all of depth at
most `D`, whose measures sum to less than `1`, leaves a residue class
mod `3 ^ D` disjoint from every ball. -/
theorem exists_uncovered_ball
    {ι : Type*} (s : Finset ι) (r d : ι → ℕ) (D : ℕ)
    (hd : ∀ i ∈ s, d i ≤ D)
    (hsum : ∑ i ∈ s, (1 : ℚ) / 3 ^ (d i) < 1) :
    ∃ x : Fin (3 ^ D), ∀ i ∈ s, x ∉ ball D (r i) (d i) := by
  apply exists_uncovered_of_card_sum_lt D s (fun i => ball D (r i) (d i))
  have hcard : ∑ i ∈ s, (ball D (r i) (d i)).card
      ≤ ∑ i ∈ s, 3 ^ (D - d i) :=
    Finset.sum_le_sum (fun i hi => ball_card_le D (r i) (d i) (hd i hi))
  refine lt_of_le_of_lt hcard ?_
  -- Multiply the rational measure bound by `3 ^ D`.
  have h3D : (0 : ℚ) < 3 ^ D := by positivity
  have hmul : (∑ i ∈ s, (1 : ℚ) / 3 ^ (d i)) * 3 ^ D < 3 ^ D := by
    have := mul_lt_mul_of_pos_right hsum h3D
    simpa using this
  rw [Finset.sum_mul] at hmul
  have hterm : ∀ i ∈ s, ((3 ^ (D - d i) : ℕ) : ℚ)
      = (1 : ℚ) / 3 ^ (d i) * 3 ^ D := by
    intro i hi
    have hpow : (3 : ℚ) ^ D = 3 ^ (d i) * 3 ^ (D - d i) := by
      rw [← pow_add, Nat.add_sub_cancel' (hd i hi)]
    push_cast
    rw [hpow]
    field_simp
  have hcast : ((∑ i ∈ s, 3 ^ (D - d i) : ℕ) : ℚ) < 3 ^ D := by
    rw [Nat.cast_sum]
    rw [Finset.sum_congr rfl hterm]
    exact hmul
  exact_mod_cast hcast

/-- Scope-B instantiation arithmetic from the part statement. -/
theorem scopeB_measure_lt : (30007 : ℚ) / 177147 < 1 := by norm_num

theorem scopeB_covered_lt : (26741 : ℚ) / 177147 < 30007 / 177147 := by
  norm_num

theorem scopeB_pow : (3 : ℕ) ^ 11 = 177147 := by norm_num

theorem c1_11_disjointness_arith : 253013 % 177147 = 75866 := by norm_num

end FiniteBallCatalogueUncovered
