import Mathlib

/-!
# Two-block steering superblock (thinking-b n-ca0d5d9ab0)

Abstract two-block lemma: from the single-block classification (every odd `m` has a
returning block with `S ∈ [8,25]` and scaled score `25A - 6S ≤ 0`, `≤ -1` off the hard set
`H` mod `2^26`) and the hard-residue landing table (optimal `S = 25, A = 6` blocks with both
landings `L` and `L + 2`), every odd `m` has two consecutive blocks with total score `≤ -1`,
`S_tot ∈ [16,50]` and `A_tot / S_tot ≤ 11/46`. The finite classification certificate itself
is not reproduced here; it is the hypothesis `hcls`.
-/

namespace TwoBlockSuperblock

/-- The hard residues mod `2^26`. -/
def H : Finset ℤ := {4971049, 27340585, 39768279, 62137815}

/-- A returning block: length `S`, odd steps `A`, landing value. -/
structure Block where
  S : ℕ
  A : ℕ
  land : ℤ

/-- No two hard residues differ by `2` mod `2^26`. -/
theorem H_no_shift_two : ∀ x ∈ H, (x + 2) % 2 ^ 26 ∉ H := by decide +kernel

theorem not_both_hard (L : ℤ) (h : L % 2 ^ 26 ∈ H) : (L + 2) % 2 ^ 26 ∉ H := by
  have e : (L + 2) % 2 ^ 26 = (L % 2 ^ 26 + 2) % 2 ^ 26 := by
    rw [Int.add_emod L 2]; norm_num
  rw [e]; exact H_no_shift_two _ h

/-- Integer ratio bound: `25A - 6S ≤ -1` with `16 ≤ S ≤ 50` gives `A/S ≤ 11/46`. -/
theorem ratio_bound {A S : ℕ} (hS1 : 16 ≤ S) (hS2 : S ≤ 50) (h : 25 * A + 1 ≤ 6 * S) :
    46 * A ≤ 11 * S := by omega

/-- (a) The two-block theorem. `blocks m` is the set of returning blocks available at `m`. -/
theorem two_block (blocks : ℤ → Set Block)
    (hcls : ∀ m : ℤ, Odd m → ∃ b ∈ blocks m, 8 ≤ b.S ∧ b.S ≤ 25 ∧ Odd b.land ∧
      25 * b.A ≤ 6 * b.S ∧ (m % 2 ^ 26 ∉ H → 25 * b.A + 1 ≤ 6 * b.S))
    (hhard : ∀ m : ℤ, Odd m → m % 2 ^ 26 ∈ H → ∃ L : ℤ, Odd L ∧
      (∃ b ∈ blocks m, b.S = 25 ∧ b.A = 6 ∧ b.land = L) ∧
      (∃ b ∈ blocks m, b.S = 25 ∧ b.A = 6 ∧ b.land = L + 2))
    (m : ℤ) (hm : Odd m) :
    ∃ b₁ ∈ blocks m, ∃ b₂ ∈ blocks b₁.land,
      16 ≤ b₁.S + b₂.S ∧ b₁.S + b₂.S ≤ 50 ∧
      25 * (b₁.A + b₂.A) + 1 ≤ 6 * (b₁.S + b₂.S) ∧
      46 * (b₁.A + b₂.A) ≤ 11 * (b₁.S + b₂.S) := by
  by_cases hH : m % 2 ^ 26 ∈ H
  · obtain ⟨L, hL, ⟨b, hb, hbS, hbA, hbl⟩, ⟨b', hb', hbS', hbA', hbl'⟩⟩ := hhard m hm hH
    -- choose the landing whose residue is not hard
    have key : ∃ c ∈ blocks m, c.S = 25 ∧ c.A = 6 ∧ Odd c.land ∧ c.land % 2 ^ 26 ∉ H := by
      by_cases hLH : L % 2 ^ 26 ∈ H
      · exact ⟨b', hb', hbS', hbA', by rw [hbl']; exact hL.add_even even_two,
          by rw [hbl']; exact not_both_hard L hLH⟩
      · exact ⟨b, hb, hbS, hbA, by rw [hbl]; exact hL, by rw [hbl]; exact hLH⟩
    obtain ⟨c, hc, hcS, hcA, hco, hcH⟩ := key
    obtain ⟨d, hd, hd1, hd2, -, hd3, hd4⟩ := hcls c.land hco
    have := hd4 hcH
    refine ⟨c, hc, d, hd, by omega, by omega, by omega, ratio_bound (by omega) (by omega)
      (by omega)⟩
  · obtain ⟨c, hc, hc1, hc2, hco, hc3, hc4⟩ := hcls m hm
    have := hc4 hH
    obtain ⟨d, hd, hd1, hd2, -, hd3, -⟩ := hcls c.land hco
    refine ⟨c, hc, d, hd, by omega, by omega, by omega, ratio_bound (by omega) (by omega)
      (by omega)⟩

end TwoBlockSuperblock
