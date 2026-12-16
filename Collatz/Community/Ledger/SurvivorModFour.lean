import Collatz.Community.Ledger.PhiReachBound

/-!
# Surviving residues lie in `3 mod 4`; `J_H(τ) = 0` unless `4 ∣ τ` (n-0dbb45ad69, part 1)

`T = shortcutStep`; `o_j(a) = odd j a` is the odd count in the first `j` steps.
`A H` = residues `a < 2^H` with partial heights `3^{o_j(a)} > 2^j` for `1 ≤ j ≤ H`,
`W H = |A H|`, `J H τ = #{a ∈ A H : a + τ ∈ A H}`.

* `mem_A_mod_four`: for `H ≥ 2`, every `a ∈ A H` has `a % 4 = 3`.
* `four_dvd_of_pair`: if `a, a + τ ∈ A H` and `H ≥ 2` then `4 ∣ τ`.
* `J_eq_zero`: `J H τ = 0` when `H ≥ 2` and `¬ 4 ∣ τ`.

The first-merge decomposition `M_H = Σ_{t ≤ H} Σ_o F_{t,o} E_{H-t}(t,o)` (part 2) is not proved here.
-/

namespace CollatzConjecture.SurvivorModFour

open ShadowClockFArithmetic (odd)

/-- Surviving residues mod `2^H`. -/
def A (H : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ H)).filter (fun a => ∀ j, 1 ≤ j → j ≤ H → 2 ^ j < 3 ^ odd j a)

/-- `W_H = |A_H|`. -/
def W (H : ℕ) : ℕ := (A H).card

/-- `J_H(τ) = #{a ∈ A_H : a + τ ∈ A_H}`. -/
def J (H τ : ℕ) : ℕ := ((A H).filter (fun a => a + τ ∈ A H)).card

theorem odd_one (a : ℕ) : odd 1 a = a % 2 := by
  show odd (0 + 1) a = a % 2
  rw [odd.eq_2, odd.eq_1] <;> omega

theorem odd_two (a : ℕ) : odd 2 a = a % 2 + shortcutStep a % 2 := by
  show odd (0 + 1 + 1) a = a % 2 + shortcutStep a % 2
  rw [odd.eq_2, odd.eq_2, odd.eq_1] <;> omega

theorem mem_A_mod_four {H a : ℕ} (hH : 2 ≤ H) (ha : a ∈ A H) : a % 4 = 3 := by
  have hs := (Finset.mem_filter.mp ha).2
  have h1 := hs 1 le_rfl (by omega)
  have h2 := hs 2 (by omega) hH
  rw [odd_one] at h1
  rw [odd_two] at h2
  have hodd : a % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · rw [h] at h1; norm_num at h1
    · exact h
  rw [PhiReachBound.step_odd hodd, hodd] at h2
  rcases Nat.mod_two_eq_zero_or_one ((3 * a + 1) / 2) with h | h
  · rw [h] at h2; norm_num at h2
  · omega

theorem four_dvd_of_pair {H a τ : ℕ} (hH : 2 ≤ H) (ha : a ∈ A H) (hb : a + τ ∈ A H) :
    4 ∣ τ := by
  have h1 := mem_A_mod_four hH ha
  have h2 := mem_A_mod_four hH hb
  omega

theorem J_eq_zero {H τ : ℕ} (hH : 2 ≤ H) (hτ : ¬ 4 ∣ τ) : J H τ = 0 := by
  unfold J
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a ha hb
  exact hτ (four_dvd_of_pair hH ha hb)

end CollatzConjecture.SurvivorModFour
