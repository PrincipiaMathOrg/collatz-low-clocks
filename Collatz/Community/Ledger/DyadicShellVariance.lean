import Collatz.Ledger.MazurPredecessorDensity

/-!
# Dyadic shell variance from finite predecessor mass

Finite counts and exact doubling invariance transport an eventual positive
prefix fraction to every sufficiently large dyadic shell. Applied to both actual
basin labels, this turns a cofinal small-shell-variance estimate into Collatz.
No natural-density limit or compactness theorem is assumed in this bridge.
-/

namespace CollatzConjecture.DyadicShellVariance

open Filter
open scoped BigOperators Topology

noncomputable def label (P : ℕ → Prop) (n : ℕ) : ℝ := by
  classical
  exact if P n then 1 else 0

noncomputable def prefixMass (P : ℕ → Prop) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, label P (j + 1)

noncomputable def shellMass (P : ℕ → Prop) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, label P (N + j + 1)

noncomputable def shellFraction (P : ℕ → Prop) (k : ℕ) : ℝ :=
  shellMass P (2 ^ k) / (2 : ℝ) ^ k

theorem label_nonneg (P : ℕ → Prop) (n : ℕ) : 0 ≤ label P n := by
  classical
  simp only [label]
  split_ifs <;> norm_num

theorem label_le_one (P : ℕ → Prop) (n : ℕ) : label P n ≤ 1 := by
  classical
  simp only [label]
  split_ifs <;> norm_num

theorem prefixMass_le (P : ℕ → Prop) (N : ℕ) : prefixMass P N ≤ N := by
  calc
    _ ≤ ∑ _j ∈ Finset.range N, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ => label_le_one P (j + 1)
    _ = _ := by simp

theorem prefixMass_fraction (P : ℕ → Prop) (N : ℕ) :
    prefixMass P N / N = positiveStartsFraction P N := by
  classical
  simp [prefixMass, label, positiveStartsFraction]

theorem prefixMass_split (P : ℕ → Prop) (N : ℕ) :
    prefixMass P (2 * N) = prefixMass P N + shellMass P N := by
  unfold prefixMass shellMass
  rw [two_mul, Finset.sum_range_add]

theorem label_double {P : ℕ → Prop} (hP : ∀ n, P (2 * n) ↔ P n) (n : ℕ) :
    label P (2 * n) = label P n := by
  classical
  simp only [label, hP n]

theorem shellMass_double_mono {P : ℕ → Prop} (hP : ∀ n, P (2 * n) ↔ P n)
    (N : ℕ) : shellMass P N ≤ shellMass P (2 * N) := by
  classical
  let f : ℕ → ℕ := fun j => 2 * j + 1
  have hf : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    omega
  have hsub : (Finset.range N).image f ⊆ Finset.range (2 * N) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    simp only [Finset.mem_range] at hi ⊢
    dsimp [f]
    omega
  have heq : shellMass P N =
      ∑ j ∈ (Finset.range N).image f, label P (2 * N + j + 1) := by
    rw [Finset.sum_image (fun i _ j _ he => hf he)]
    apply Finset.sum_congr rfl
    intro j _
    have he : 2 * N + f j + 1 = 2 * (N + j + 1) := by dsimp [f]; ring
    rw [he, label_double hP]
  rw [heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _ => label_nonneg P (2 * N + j + 1))

theorem prefixMass_dyadic_bound {P : ℕ → Prop}
    (hP : ∀ n, P (2 * n) ↔ P n) (L N : ℕ) :
    prefixMass P (2 ^ L * N) ≤ N + (L : ℝ) * shellMass P (2 ^ L * N) := by
  induction L with
  | zero => simpa using prefixMass_le P N
  | succ L ih =>
    have he : 2 ^ (L + 1) * N = 2 * (2 ^ L * N) := by rw [pow_succ]; ring
    rw [he, prefixMass_split]
    have hm := shellMass_double_mono hP (2 ^ L * N)
    have hmul := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
    push_cast
    linarith

theorem shellFraction_lower {P : ℕ → Prop} (hP : ∀ n, P (2 * n) ↔ P n)
    {δ : ℝ} (L k : ℕ) (hL : 0 < L) (hLk : L ≤ k)
    (hscale : 2 ≤ δ * (2 : ℝ) ^ L)
    (hprefix : δ ≤ positiveStartsFraction P (2 ^ k)) :
    δ / (2 * L) ≤ shellFraction P k := by
  have hpow : (2 : ℕ) ^ L * 2 ^ (k - L) = 2 ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hLk]
  have hpowR : (2 : ℝ) ^ L * 2 ^ (k - L) = 2 ^ k := by exact_mod_cast hpow
  have hb := prefixMass_dyadic_bound hP L (2 ^ (k - L))
  rw [hpow] at hb
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hb
  have hp : δ * (2 : ℝ) ^ k ≤ prefixMass P (2 ^ k) := by
    rw [← prefixMass_fraction] at hprefix
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hprefix
    exact (le_div_iff₀ (by positivity)).mp hprefix
  have hy : (2 : ℝ) ^ (k - L) ≤ δ * (2 : ℝ) ^ k / 2 := by
    have ht := mul_le_mul_of_nonneg_right hscale
      (show (0 : ℝ) ≤ 2 ^ (k - L) by positivity)
    rw [mul_assoc, hpowR] at ht
    linarith
  unfold shellFraction
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)
    (by positivity : (0 : ℝ) < 2 ^ k)).mpr
  nlinarith

theorem shellFraction_eventually_lower {P : ℕ → Prop}
    (hP : ∀ n, P (2 * n) ↔ P n) {δ : ℝ} (hδ : 0 < δ)
    (N₀ : ℕ) (hmass : ∀ N ≥ N₀, δ ≤ positiveStartsFraction P N) :
    ∃ η : ℝ, 0 < η ∧ ∃ K : ℕ, ∀ k ≥ K, η ≤ shellFraction P k := by
  obtain ⟨L, hlarge⟩ := exists_nat_gt (2 / δ)
  have hL : 0 < L := by
    have hpos : (0 : ℝ) < (L : ℝ) := (div_pos (by norm_num) hδ).trans hlarge
    exact_mod_cast hpos
  have hpow : (L : ℝ) ≤ (2 : ℝ) ^ L := by
    exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have hscale : 2 ≤ δ * (2 : ℝ) ^ L := by
    have ht : 2 / δ ≤ (2 : ℝ) ^ L := hlarge.le.trans hpow
    have := (div_le_iff₀ hδ).mp ht
    linarith
  refine ⟨δ / (2 * L), div_pos hδ (by positivity), max L N₀, ?_⟩
  intro k hk
  have hN : N₀ ≤ 2 ^ k := by
    have hpk := Nat.lt_two_pow_self (n := k)
    omega
  exact shellFraction_lower hP L k hL (by omega) hscale (hmass _ hN)

#print axioms shellMass_double_mono
#print axioms prefixMass_dyadic_bound
#print axioms shellFraction_lower
#print axioms shellFraction_eventually_lower


theorem reachesOne_double (n : ℕ) : ReachesOne (2 * n) ↔ ReachesOne n := by
  have heven : Even (2 * n) := ⟨n, by ring⟩
  have hstep : collatzStep (2 * n) = n := by simp [collatzStep, heven]
  simpa only [Function.iterate_one, hstep] using
    (reachesOne_iff_iterate 1 (2 * n)).symm

theorem shellMass_add_compl (P : ℕ → Prop) (N : ℕ) :
    shellMass P N + shellMass (fun n => ¬P n) N = N := by
  classical
  have hi (n : ℕ) : label P n + label (fun n => ¬P n) n = 1 := by
    by_cases h : P n <;> simp [label, h]
  unfold shellMass
  rw [← Finset.sum_add_distrib]
  simp_rw [hi]
  simp

theorem shellFraction_add_compl (P : ℕ → Prop) (k : ℕ) :
    shellFraction P k + shellFraction (fun n => ¬P n) k = 1 := by
  unfold shellFraction
  rw [← add_div, shellMass_add_compl]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity)

noncomputable def basinShellFraction (k : ℕ) : ℝ := shellFraction ReachesOne k

noncomputable def basinShellVariance (k : ℕ) : ℝ :=
  basinShellFraction k * (1 - basinShellFraction k)

theorem basinShellVariance_eventually_lower (hpred : PositiveUnitPredecessorMass)
    {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℕ, ∀ k ≥ K, δ ≤ basinShellVariance k := by
  obtain ⟨a, ha, A, hA⟩ := hpred 1 (by decide) (by decide)
  obtain ⟨b, hb, B, hB⟩ := badStartFraction_eventually_lower_bound hpred hn hbad
  obtain ⟨c, hc, C, hC⟩ :=
    shellFraction_eventually_lower reachesOne_double ha A hA
  obtain ⟨d, hd, D, hD⟩ :=
    shellFraction_eventually_lower (fun n => not_congr (reachesOne_double n)) hb B hB
  refine ⟨c * d, mul_pos hc hd, max C D, ?_⟩
  intro k hk
  have hq : c ≤ basinShellFraction k := hC k (by omega)
  have hr : d ≤ shellFraction (fun n => ¬ReachesOne n) k := hD k (by omega)
  have he : 1 - basinShellFraction k = shellFraction (fun n => ¬ReachesOne n) k := by
    have ht := shellFraction_add_compl ReachesOne k
    dsimp [basinShellFraction]
    linarith
  unfold basinShellVariance
  rw [he]
  exact mul_le_mul hq hr hd.le (hc.le.trans hq)

/-- The unproved actual cross-scale input, with both cofinal quantifiers explicit. -/
def CofinalSmallVariance : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ K : ℕ, ∃ k ≥ K, basinShellVariance k < δ

theorem collatz_of_cofinal_small_variance (hpred : PositiveUnitPredecessorMass)
    (hsmall : CofinalSmallVariance) (n : ℕ) (hn : 0 < n) :
    ∃ i, collatzStep^[i] n = 1 := by
  by_contra hbad
  obtain ⟨δ, hδ, K, hmass⟩ := basinShellVariance_eventually_lower hpred hn hbad
  obtain ⟨k, hk, hlow⟩ := hsmall δ hδ K
  exact (not_lt_of_ge (hmass k hk)) hlow

theorem collatz_of_cofinal_small_variance_fromMazur
    (hsmall : CofinalSmallVariance) (n : ℕ) (hn : 0 < n) :
    ∃ i, collatzStep^[i] n = 1 :=
  collatz_of_cofinal_small_variance positiveUnitPredecessorMass_fromMazur hsmall n hn

theorem shellFraction_eq_one_of_all {P : ℕ → Prop}
    (hall : ∀ n : ℕ, 0 < n → P n) (k : ℕ) : shellFraction P k = 1 := by
  classical
  have hi (j : ℕ) : label P (2 ^ k + j + 1) = 1 := by
    simp only [label, ite_eq_left (hall (2 ^ k + j + 1) (Nat.succ_pos _))]
  unfold shellFraction shellMass
  simp_rw [hi]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity)

theorem cofinal_small_variance_iff_collatz :
    CofinalSmallVariance ↔ ∀ n : ℕ, 0 < n → ∃ i, collatzStep^[i] n = 1 := by
  constructor
  · exact collatz_of_cofinal_small_variance_fromMazur
  · intro hall δ hδ K
    have hq : basinShellFraction K = 1 := shellFraction_eq_one_of_all hall K
    refine ⟨K, le_rfl, ?_⟩
    simp only [basinShellVariance, hq]
    linarith

#print axioms reachesOne_double
#print axioms basinShellVariance_eventually_lower
#print axioms collatz_of_cofinal_small_variance_fromMazur
#print axioms cofinal_small_variance_iff_collatz

end CollatzConjecture.DyadicShellVariance
