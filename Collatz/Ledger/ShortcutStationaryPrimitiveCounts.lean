import Collatz.Ledger.MinimumScorePhaseArithmetic
import Collatz.Ledger.ShortcutStationarySiblings

/-! # Finite harmonic counts on the first odd return -/

namespace CollatzConjecture

open Finset Function Erdos1135.Tao

private theorem stationary_profile_at_iterate {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (t n : ℕ) :
    p n = shortcutSurvival t n * p (shortcutStep^[t] n) := by
  induction t generalizing n with
  | zero => simp [shortcutSurvival, shortcutPrefixCorrection]
  | succ t ih =>
      rw [shortcutSurvival_succ_start, iterate_succ_apply, mul_assoc, ← ih (shortcutStep n)]
      exact hp n

/-- A full odd return has one odd input and its actual number of halvings. -/
theorem stationary_harmonicWeight_syracuse {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) {n : ℕ} (hn : Odd n) :
    p n / (n : ℝ) = (3 / (2 : ℝ) ^ syracuseExponent n) *
      (p (syracuse n) / (syracuse n : ℝ)) := by
  obtain ⟨hfinish, hcount⟩ := shortcut_syracuse_return hn
  have h := shortcutSurvival_div_eq_endpoint (syracuseExponent n) hn.pos
  rw [hfinish, hcount, pow_one] at h
  calc
    _ = (shortcutSurvival (syracuseExponent n) n / (n : ℝ)) * p (syracuse n) := by
      rw [stationary_profile_at_iterate hp (syracuseExponent n) n, hfinish]
      ring
    _ = _ := by rw [h]; ring

private theorem syracuse_eq_of_affine {n e y : ℕ} (hy : Odd y)
    (h : (2 : ℕ) ^ e * y = 3 * n + 1) :
    syracuse n = y ∧ syracuseExponent n = e := by
  obtain ⟨he, hy'⟩ := two_pow_mul_odd_cancel (syracuse_odd n) hy
    ((two_pow_syracuseExponent_mul_syracuse n).trans h.symm)
  exact ⟨hy', he⟩

private theorem syracuse_mul_two_of_exponent_one {n : ℕ} (h : syracuseExponent n = 1) :
    2 * syracuse n = 3 * n + 1 := by
  simpa only [h, pow_one] using two_pow_syracuseExponent_mul_syracuse n

private theorem syracuse_mul_four_of_exponent_two {n : ℕ} (h : syracuseExponent n = 2) :
    4 * syracuse n = 3 * n + 1 := by
  simpa only [h, show (2 : ℕ) ^ 2 = 4 from rfl] using two_pow_syracuseExponent_mul_syracuse n

/-- The first odd branch maps bijectively to the odd residue-two labels up
to its exact affine image cutoff. -/
theorem stationary_oddWeight_exponent_one_eq {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (X : ℕ) :
    (∑ n ∈ (Icc 1 X).filter (fun n => Odd n ∧ syracuseExponent n = 1), p n / (n : ℝ)) =
      (3 / 2 : ℝ) * ∑ y ∈ (Icc 1 ((3 * X + 1) / 2)).filter (fun y => Odd y ∧ y % 3 = 2),
        p y / (y : ℝ) := by
  rw [mul_sum]
  apply sum_bij (fun n _ => syracuse n)
  · intro n hn
    have ⟨hnI, _, he⟩ := mem_filter.mp hn
    have h := syracuse_mul_two_of_exponent_one he
    have hNX := (mem_Icc.mp hnI).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(syracuse_odd n).pos, by omega⟩,
      syracuse_odd n, by omega⟩
  · intro n hn v hv heq
    have h1 := syracuse_mul_two_of_exponent_one (mem_filter.mp hn).2.2
    have h2 := syracuse_mul_two_of_exponent_one (mem_filter.mp hv).2.2
    omega
  · intro y hy
    have ⟨hyI, hyo, hyr⟩ := mem_filter.mp hy
    have hyX := (mem_Icc.mp hyI).2
    let n := (2 * y - 1) / 3
    have h : (2 : ℕ) ^ 1 * y = 3 * n + 1 := by simp only [n, pow_one]; omega
    obtain ⟨hy', he⟩ := syracuse_eq_of_affine hyo h
    have hnum : 2 * y = 3 * n + 1 := by simpa only [pow_one] using h
    exact ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      Nat.odd_iff.mpr (by omega), he⟩, hy'⟩
  · intro n hn
    obtain ⟨_, hno, he⟩ := mem_filter.mp hn
    simpa only [he, pow_one] using stationary_harmonicWeight_syracuse hp hno

/-- The second odd branch maps bijectively to the odd residue-one labels up
to its exact affine image cutoff. -/
theorem stationary_oddWeight_exponent_two_eq {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (X : ℕ) :
    (∑ n ∈ (Icc 1 X).filter (fun n => Odd n ∧ syracuseExponent n = 2), p n / (n : ℝ)) =
      (3 / 4 : ℝ) * ∑ y ∈ (Icc 1 ((3 * X + 1) / 4)).filter (fun y => Odd y ∧ y % 3 = 1),
        p y / (y : ℝ) := by
  rw [mul_sum]
  apply sum_bij (fun n _ => syracuse n)
  · intro n hn
    have ⟨hnI, _, he⟩ := mem_filter.mp hn
    have h := syracuse_mul_four_of_exponent_two he
    have hNX := (mem_Icc.mp hnI).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(syracuse_odd n).pos, by omega⟩,
      syracuse_odd n, by omega⟩
  · intro n hn v hv heq
    have h1 := syracuse_mul_four_of_exponent_two (mem_filter.mp hn).2.2
    have h2 := syracuse_mul_four_of_exponent_two (mem_filter.mp hv).2.2
    omega
  · intro y hy
    have ⟨hyI, hyo, hyr⟩ := mem_filter.mp hy
    have hyX := (mem_Icc.mp hyI).2
    let n := (4 * y - 1) / 3
    have h : (2 : ℕ) ^ 2 * y = 3 * n + 1 := by
      simp only [n, show (2 : ℕ) ^ 2 = 4 from rfl]
      omega
    obtain ⟨hy', he⟩ := syracuse_eq_of_affine hyo h
    have hnum : 4 * y = 3 * n + 1 := h
    exact ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      Nat.odd_iff.mpr (by omega), he⟩, hy'⟩
  · intro n hn
    obtain ⟨_, hno, he⟩ := mem_filter.mp hn
    simpa only [he, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
      stationary_harmonicWeight_syracuse hp hno

/-- The larger valuations are exactly the odd sibling image. -/
theorem syracuseExponent_ge_three_iff_mod_eight_five {n : ℕ} :
    3 ≤ syracuseExponent n ↔ n % 8 = 5 := by
  constructor
  · intro he
    have hd : (8 : ℕ) ∣ 3 * n + 1 := by
      rw [← two_pow_syracuseExponent_mul_syracuse n]
      exact (Nat.pow_dvd_pow 2 he).trans (dvd_mul_right _ _)
    have hmod := Nat.mod_eq_zero_of_dvd hd
    omega
  · intro h
    obtain ⟨u, hu, hs⟩ := exists_odd_shortcutOddSibling_iff.mpr h
    have he : syracuseExponent (shortcutOddSibling u) = syracuseExponent u + 2 :=
      (syracuse_four_mul_add_one_eq u).2
    rw [hs] at he
    have := syracuseExponent_pos_of_odd hu
    omega

/-- Every odd label with at least three halvings has a unique shorter sibling
in range, and carries exactly one fourth of its weight. -/
theorem stationary_oddWeight_exponent_ge_three_eq {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (X : ℕ) :
    (∑ n ∈ (Icc 1 X).filter (fun n => Odd n ∧ 3 ≤ syracuseExponent n), p n / (n : ℝ)) =
      (1 / 4 : ℝ) * ∑ u ∈ (Icc 1 ((X - 1) / 4)).filter Odd, p u / (u : ℝ) := by
  symm
  rw [mul_sum]
  apply sum_bij (fun u _ => shortcutOddSibling u)
  · intro u hu
    obtain ⟨huI, huo⟩ := mem_filter.mp hu
    have huX := (mem_Icc.mp huI).2
    have hu1 := (mem_Icc.mp huI).1
    have he := syracuseExponent_ge_three_iff_mod_eight_five.mpr
      (exists_odd_shortcutOddSibling_iff.mp ⟨u, huo, rfl⟩)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by unfold shortcutOddSibling; omega,
      by unfold shortcutOddSibling; omega⟩, shortcutOddSibling_odd u, he⟩
  · intro u _ v _ heq
    unfold shortcutOddSibling at heq
    omega
  · intro n hn
    obtain ⟨hnI, _, he⟩ := mem_filter.mp hn
    obtain ⟨u, hu, hs⟩ := exists_odd_shortcutOddSibling_iff.mpr
      (syracuseExponent_ge_three_iff_mod_eight_five.mp he)
    have hnX := (mem_Icc.mp hnI).2
    have hs' : 4 * u + 1 = n := hs
    exact ⟨u, mem_filter.mpr ⟨mem_Icc.mpr ⟨hu.pos, by omega⟩, hu⟩, hs⟩
  · intro u hu
    exact (stationary_harmonicWeight_four_mul_add_one hp (mem_filter.mp hu).2).symm

#print axioms stationary_harmonicWeight_syracuse
#print axioms stationary_oddWeight_exponent_one_eq
#print axioms stationary_oddWeight_exponent_two_eq
#print axioms syracuseExponent_ge_three_iff_mod_eight_five
#print axioms stationary_oddWeight_exponent_ge_three_eq

end CollatzConjecture
