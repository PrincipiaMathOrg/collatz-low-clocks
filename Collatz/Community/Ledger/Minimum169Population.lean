import Mathlib

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-
Independent numeric/population consumer for the uniform 169-minimum argument.
The cycle, low-chain and published Pade/run-growth interfaces are written and
audited separately. This file does not assert those external results as axioms.
Discovery/production: the Principia individual-norms agent, GPT-6.1-Sol.
Independent consumer and audit: the N12--N16 agent, GPT-6.1-Sol.
-/
namespace CollatzConjecture.Minimum169Population

open Finset

noncomputable def budget (t : ℕ) : ℝ :=
  (t : ℝ) * 50000000000 +
    225000000000 * (((13 : ℝ) / 9) ^ (169 - t) - 1)

theorem population_budget (h : ℕ → ℝ) (t : ℕ) (ht : t ≤ 169)
    (hlow : ∀ j < t, h j ≤ 50000000000)
    (hhigh : ∀ k < 169 - t,
      h (t + k) ≤ 100000000000 * ((13 : ℝ) / 9) ^ k) :
    (∑ j ∈ range 169, h j) ≤ budget t := by
  have hsplit : 169 = t + (169 - t) := by omega
  have hl : (∑ j ∈ range t, h j) ≤ (t : ℝ) * 50000000000 := by
    calc
      _ ≤ ∑ j ∈ range t, (50000000000 : ℝ) :=
        sum_le_sum (fun j hj => hlow j (mem_range.mp hj))
      _ = _ := by simp
  have hh : (∑ k ∈ range (169 - t), h (t + k)) ≤
      100000000000 * ∑ k ∈ range (169 - t), ((13 : ℝ) / 9) ^ k := by
    rw [mul_sum]
    exact sum_le_sum (fun k hk => hhigh k (mem_range.mp hk))
  have hg := geom_sum_mul ((13 : ℝ) / 9) (169 - t)
  calc
    (∑ j ∈ range 169, h j) =
        (∑ j ∈ range t, h j) + ∑ k ∈ range (169 - t), h (t + k) := by
      conv_lhs => rw [hsplit]
      exact sum_range_add h t (169 - t)
    _ ≤ (t : ℝ) * 50000000000 +
        100000000000 * ∑ k ∈ range (169 - t), ((13 : ℝ) / 9) ^ k :=
      add_le_add hl hh
    _ = budget t := by
      unfold budget
      nlinarith [hg]

theorem budget_116_lt : budget 116 < (65512960742464477842 : ℝ) := by
  norm_num [budget]

theorem budget_114_lt : budget 114 < (136687529219462922904 : ℝ) := by
  norm_num [budget]

theorem budget_111_lt : budget 111 < (411937576884101566008 : ℝ) := by
  norm_num [budget]

theorem q43_excluded (d : ℕ) (hd : 1 ≤ d) (h : ℕ → ℝ)
    (hpopulation : (d * 205632218873398596256 : ℕ) ≤
      ∑ j ∈ range 169, h j)
    (hlow : ∀ j < 114, h j ≤ 50000000000)
    (hhigh : ∀ k < 55,
      h (114 + k) ≤ 100000000000 * ((13 : ℝ) / 9) ^ k) : False := by
  have hs := population_budget h 114 (by omega) hlow hhigh
  have hc := budget_114_lt
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  push_cast at hpopulation
  nlinarith

theorem q41_excluded (h : ℕ → ℝ)
    (hpopulation : (77692117359936589403 : ℝ) ≤ ∑ j ∈ range 169, h j)
    (hlow : ∀ j < 116, h j ≤ 50000000000)
    (hhigh : ∀ k < 53,
      h (116 + k) ≤ 100000000000 * ((13 : ℝ) / 9) ^ k) : False := by
  have hs := population_budget h 116 (by omega) hlow hhigh
  have hc := budget_116_lt
  linarith

theorem q45_excluded (h : ℕ → ℝ)
    (hpopulation : (31150961018190238869556 : ℝ) ≤ ∑ j ∈ range 169, h j)
    (hlow : ∀ j < 111, h j ≤ 50000000000)
    (hhigh : ∀ k < 58,
      h (111 + k) ≤ 100000000000 * ((13 : ℝ) / 9) ^ k) : False := by
  have hs := population_budget h 111 (by omega) hlow hhigh
  have hc := budget_111_lt
  linarith

theorem n12_multiplier_three_excluded (h : ℕ → ℝ)
    (hpopulation : (3 * 205632218873398596256 : ℕ) ≤ ∑ j ∈ range 169, h j)
    (hlow : ∀ j < 114, h j ≤ 50000000000)
    (hhigh : ∀ k < 55,
      h (114 + k) ≤ 100000000000 * ((13 : ℝ) / 9) ^ k) : False :=
  q43_excluded 3 (by norm_num) h hpopulation hlow hhigh

theorem n13_multiplier_four_excluded (h : ℕ → ℝ)
    (hpopulation : (4 * 205632218873398596256 : ℕ) ≤ ∑ j ∈ range 169, h j)
    (hlow : ∀ j < 114, h j ≤ 50000000000)
    (hhigh : ∀ k < 55,
      h (114 + k) ≤ 100000000000 * ((13 : ℝ) / 9) ^ k) : False :=
  q43_excluded 4 (by norm_num) h hpopulation hlow hhigh

theorem n14_multiplier_two_excluded (h : ℕ → ℝ)
    (hpopulation : (2 * 205632218873398596256 : ℕ) ≤ ∑ j ∈ range 169, h j)
    (hlow : ∀ j < 114, h j ≤ 50000000000)
    (hhigh : ∀ k < 55,
      h (114 + k) ≤ 100000000000 * ((13 : ℝ) / 9) ^ k) : False :=
  q43_excluded 2 (by norm_num) h hpopulation hlow hhigh

theorem n15_multiplier_one_excluded (h : ℕ → ℝ)
    (hpopulation : (205632218873398596256 : ℝ) ≤ ∑ j ∈ range 169, h j)
    (hlow : ∀ j < 114, h j ≤ 50000000000)
    (hhigh : ∀ k < 55,
      h (114 + k) ≤ 100000000000 * ((13 : ℝ) / 9) ^ k) : False := by
  apply q43_excluded 1 (by norm_num) h _ hlow hhigh
  simpa using hpopulation

#print axioms population_budget
#print axioms budget_116_lt
#print axioms budget_114_lt
#print axioms budget_111_lt
#print axioms q43_excluded
#print axioms q41_excluded
#print axioms q45_excluded
#print axioms n12_multiplier_three_excluded
#print axioms n13_multiplier_four_excluded
#print axioms n14_multiplier_two_excluded
#print axioms n15_multiplier_one_excluded

end CollatzConjecture.Minimum169Population
