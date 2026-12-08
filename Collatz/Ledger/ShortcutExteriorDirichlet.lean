import Mathlib.Analysis.PSeries

/-! # Dirichlet mass controlled by finite predecessor counts -/

namespace CollatzConjecture

open Finset Filter

/-- A finite set with at most `A * n` labels through every height `n` has
Dirichlet mass at most `A ^ s` times the full positive p-series. -/
theorem finiteDirichletMass_le_of_prefix_count {A B s : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 1 < s) {F : Finset ℕ} {w : ℕ → ℝ}
    (hpos : ∀ n ∈ F, 0 < n)
    (hweight : ∀ n ∈ F, w n ≤ B / (n : ℝ)^s)
    (hcount : ∀ n ∈ F, ((F.filter (· ≤ n)).card : ℝ) ≤ A * n) :
    (∑ n ∈ F, w n) ≤ (B * A^s) * ∑' k : ℕ, 1 / (k : ℝ)^s := by
  classical
  let r (n : ℕ) := (F.filter (· ≤ n)).card
  have hrpos {n : ℕ} (hn : n ∈ F) : 0 < r n :=
    card_pos.mpr ⟨n, mem_filter.mpr ⟨hn, le_rfl⟩⟩
  have hrlt {m n : ℕ} (hn : n ∈ F) (hmn : m < n) : r m < r n := by
    apply card_lt_card
    apply ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro k hk
      exact mem_filter.mpr ⟨(mem_filter.mp hk).1, (mem_filter.mp hk).2.trans hmn.le⟩
    · intro heq
      have hn' : n ∈ F.filter (· ≤ n) := mem_filter.mpr ⟨hn, le_rfl⟩
      rw [← heq] at hn'
      exact hmn.not_ge (mem_filter.mp hn').2
  have hrinj : Set.InjOn r (↑F : Set ℕ) := by
    intro m hm n hn heq
    rcases lt_trichotomy m n with h | h | h
    · exact ((hrlt hn h).ne heq).elim
    · exact h
    · exact ((hrlt hm h).ne heq.symm).elim
  have hw (n : ℕ) (hn : n ∈ F) : w n ≤ (B * A^s) * (1 / (r n : ℝ)^s) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos n hn
    have hr' : (0 : ℝ) < r n := by exact_mod_cast hrpos hn
    have hdiv : (1 : ℝ) / n ≤ A / r n := by
      apply (div_le_div_iff₀ hn' hr').2
      simpa only [one_mul, r] using hcount n hn
    have hpow := Real.rpow_le_rpow (by positivity) hdiv (by linarith : 0 ≤ s)
    rw [Real.div_rpow zero_le_one hn'.le, Real.one_rpow, Real.div_rpow hA hr'.le] at hpow
    calc
      w n ≤ B / (n : ℝ)^s := hweight n hn
      _ = B * (1 / (n : ℝ)^s) := by ring
      _ ≤ B * (A^s / (r n : ℝ)^s) := mul_le_mul_of_nonneg_left hpow hB
      _ = (B * A^s) * (1 / (r n : ℝ)^s) := by ring
  calc
    (∑ n ∈ F, w n) ≤ ∑ n ∈ F, (B * A^s) * (1 / (r n : ℝ)^s) := sum_le_sum hw
    _ = (B * A^s) * ∑ k ∈ F.image r, 1 / (k : ℝ)^s := by
      rw [mul_sum, sum_image hrinj]
    _ ≤ (B * A^s) * ∑' k : ℕ, 1 / (k : ℝ)^s := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Real.summable_one_div_nat_rpow.mpr hs).sum_le_tsum (F.image r) (fun _ _ => by positivity)

/-- The same count controls the full countable mass, independently of the
depth of the predecessor histories represented by the selected labels. -/
theorem dirichletMass_le_of_prefix_count {A B s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : 1 < s) {P : ℕ → Prop} [DecidablePred P] {w : ℕ → ℝ}
    (hpos : ∀ n, P n → 0 < n)
    (hweight : ∀ n, P n → 0 ≤ w n ∧ w n ≤ B / (n : ℝ)^s)
    (hcount : ∀ n : ℕ, (((range (n+1)).filter P).card : ℝ) ≤ A * n) :
    (∑' n : ℕ, if P n then w n else 0) ≤ (B * A^s) * ∑' k : ℕ, 1 / (k : ℝ)^s := by
  classical
  let g (n : ℕ) := if P n then w n else 0
  have hg : Summable g := by
    apply Summable.of_nonneg_of_le _ _ ((Real.summable_one_div_nat_rpow.mpr hs).mul_left B)
    · intro n
      by_cases hn : P n
      · simpa only [g, ite_eq_left hn] using (hweight n hn).1
      · simp [g, hn]
    · intro n
      by_cases hn : P n
      · simpa only [g, ite_eq_left hn, mul_one_div] using (hweight n hn).2
      · simp only [g, ite_eq_right hn]
        positivity
  apply le_of_tendsto hg.hasSum.tendsto_sum_nat
  filter_upwards with N
  change (∑ n ∈ range N, g n) ≤ _
  rw [← sum_filter]
  apply finiteDirichletMass_le_of_prefix_count hA hB hs
  · exact fun n hn => hpos n (mem_filter.mp hn).2
  · exact fun n hn => (hweight n (mem_filter.mp hn).2).2
  · intro n _
    refine le_trans ?_ (hcount n)
    exact_mod_cast card_le_card (show ((range N).filter P).filter (· ≤ n) ⊆
      (range (n+1)).filter P from fun m hm => by
        obtain ⟨hm', hmn⟩ := mem_filter.mp hm
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hmn), (mem_filter.mp hm').2⟩)

/-- Bounding the mass of each branch separately retains the sum of powers
of their individual count constants. -/
theorem sum_dirichletMass_le_of_branch_prefix_counts {ι : Type*} {I : Finset ι}
    {B s : ℝ} (hB : 0 ≤ B) (hs : 1 < s)
    (d : ι → ℝ) (hd : ∀ i ∈ I, 0 ≤ d i)
    (P : ι → ℕ → Prop) [∀ i, DecidablePred (P i)] {w : ℕ → ℝ}
    (hpos : ∀ i ∈ I, ∀ n, P i n → 0 < n)
    (hweight : ∀ i ∈ I, ∀ n, P i n → 0 ≤ w n ∧ w n ≤ B / (n : ℝ)^s)
    (hcount : ∀ i ∈ I, ∀ n : ℕ, (((range (n+1)).filter (P i)).card : ℝ) ≤ d i * n) :
    (∑ i ∈ I, ∑' n : ℕ, if P i n then w n else 0) ≤
      B * (∑ i ∈ I, (d i)^s) * ∑' k : ℕ, 1 / (k : ℝ)^s := by
  calc
    _ ≤ ∑ i ∈ I, (B * (d i)^s) * ∑' k : ℕ, 1 / (k : ℝ)^s :=
      sum_le_sum (fun i hi => dirichletMass_le_of_prefix_count (hd i hi) hB hs
        (hpos i hi) (hweight i hi) (hcount i hi))
    _ = _ := by rw [← sum_mul, ← mul_sum]

#print axioms finiteDirichletMass_le_of_prefix_count
#print axioms dirichletMass_le_of_prefix_count
#print axioms sum_dirichletMass_le_of_branch_prefix_counts

end CollatzConjecture
