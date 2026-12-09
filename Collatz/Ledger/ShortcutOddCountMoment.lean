import Collatz.Ledger.OddMergerObstruction

/-! # Weighted odd counts on complete dyadic blocks -/

namespace CollatzConjecture

open Finset

/-- The odd-input count depends only on the initial dyadic residue. -/
theorem shortcutOddCount_add_pow (h n q : ℕ) :
    shortcutOddCount h (n + 2 ^ h * q) = shortcutOddCount h n := by
  apply Nat.pow_right_injective (by decide : 2 ≤ (3 : ℕ))
  simpa only [shortcutSlope_eq_three_pow] using shortcutSlope_add_pow h n q

theorem shortcutOddCount_mod_pow (h n : ℕ) :
    shortcutOddCount h (n % 2 ^ h) = shortcutOddCount h n := by
  have he := shortcutOddCount_add_pow h (n % 2 ^ h) (n / 2 ^ h)
  rw [Nat.mod_add_div] at he
  exact he.symm

private theorem sum_range_twice {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    (∑ i ∈ range (2 * n), f i) = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, ih]
    ac_rfl

private theorem sum_range_odd_affine {R : Type*} [AddCommMonoid R] (f : ℕ → R) (h : ℕ) :
    (∑ i ∈ range (2 ^ h), f ((3 * i + 2) % 2 ^ h)) = ∑ i ∈ range (2 ^ h), f i := by
  let e (i : Fin (2 ^ h)) : Fin (2 ^ h) :=
    ⟨(3 * (i : ℕ) + 2) % 2 ^ h, Nat.mod_lt _ (by positivity)⟩
  have hi : Function.Injective e := by
    intro x y hxy
    have hmod : Nat.ModEq (2 ^ h) (3 * (x : ℕ) + 2) (3 * (y : ℕ) + 2) :=
      congrArg Fin.val hxy
    have hcop : Nat.Coprime (2 ^ h) 3 := (show Nat.Coprime 2 3 by decide).pow_left _
    have heq := (Nat.ModEq.add_right_cancel' 2 hmod).cancel_left_of_coprime hcop
    exact Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]
      using heq)
  let E := Equiv.ofBijective e ((Finite.injective_iff_bijective).1 hi)
  let g (i : ℕ) := f ((3 * i + 2) % 2 ^ h)
  have hsum : (∑ i : Fin (2 ^ h), g (i : ℕ)) =
      ∑ i : Fin (2 ^ h), f (i : ℕ) :=
    Equiv.sum_comp E (fun i : Fin (2 ^ h) => f i)
  simpa only [Fin.sum_univ_eq_sum_range] using hsum

private theorem sum_shortcutOddCount_pow_range {R : Type*} [CommSemiring R] (a : R) (h : ℕ) :
    (∑ n ∈ range (2 ^ h), a ^ shortcutOddCount h n) = (1 + a) ^ h := by
  induction h with
  | zero => simp [shortcutOddCount]
  | succ h ih =>
    have he (n : ℕ) : shortcutOddCount (h + 1) (2 * n) = shortcutOddCount h n := by
      have hen : Even (2 * n) := ⟨n, by omega⟩
      have ht : shortcutStep (2 * n) = n := by rw [shortcutStep, ite_eq_left hen]; omega
      simp [shortcutOddCount, hen, ht]
    have ho (n : ℕ) : shortcutOddCount (h + 1) (2 * n + 1) =
        shortcutOddCount h ((3 * n + 2) % 2 ^ h) + 1 := by
      have hon : ¬Even (2 * n + 1) := by rw [Nat.even_iff]; omega
      have ht : shortcutStep (2 * n + 1) = 3 * n + 2 := by
        rw [shortcutStep, ite_eq_right hon]; omega
      simp [shortcutOddCount, hon, ht, shortcutOddCount_mod_pow]
    rw [show (2 : ℕ) ^ (h + 1) = 2 * 2 ^ h by ring, sum_range_twice,
      sum_add_distrib]
    have hsum := sum_range_odd_affine (fun n => a ^ shortcutOddCount h n) h
    simp only [he, ho, pow_succ, ← sum_mul, ih]
    rw [hsum, ih]
    ring

/-- A complete collection of dyadic blocks has the fair binary generating moment. -/
theorem sum_shortcutOddCount_pow_dyadic {R : Type*} [CommSemiring R] (a : R)
    (h blocks : ℕ) :
    (∑ n ∈ range (2 ^ h * blocks), a ^ shortcutOddCount h n) = blocks • (1 + a) ^ h := by
  induction blocks with
  | zero => simp
  | succ blocks ih =>
    rw [Nat.mul_succ, sum_range_add, ih, succ_nsmul, ← sum_shortcutOddCount_pow_range a h]
    congr 1
    apply sum_congr rfl
    intro n _
    rw [Nat.add_comm, shortcutOddCount_add_pow]

/-- A rational exponential moment bounds the exceptional large odd-count words. -/
theorem shortcutOddCount_high_card_le (m : ℕ) :
    (((range (2 ^ (10 * m))).filter (fun n => 3 * m < shortcutOddCount (5 * m) n)).card : ℝ)
      ≤ (2 : ℝ) ^ (10 * m) * (3125 / 3456 : ℝ) ^ m := by
  let all := range ((2 : ℕ) ^ (10 * m))
  let rare := all.filter (fun n => 3 * m < shortcutOddCount (5 * m) n)
  let a : ℝ := 3 / 2
  have ha : 1 ≤ a := by norm_num [a]
  have hp : 0 < a ^ (3 * m) := by dsimp [a]; positivity
  change (rare.card : ℝ) ≤ (2 : ℝ) ^ (10 * m) * (3125 / 3456 : ℝ) ^ m
  apply le_of_mul_le_mul_right _ hp
  calc
    (rare.card : ℝ) * a ^ (3 * m) = ∑ n ∈ rare, a ^ (3 * m) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ rare, a ^ shortcutOddCount (5 * m) n := by
      apply sum_le_sum
      intro n hn
      exact pow_le_pow_right₀ ha (mem_filter.mp hn).2.le
    _ ≤ ∑ n ∈ all, a ^ shortcutOddCount (5 * m) n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (2 : ℝ) ^ (5 * m) * (1 + a) ^ (5 * m) := by
      unfold all
      rw [show 10 * m = 5 * m + 5 * m by omega, pow_add,
        sum_shortcutOddCount_pow_dyadic, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = (2 : ℝ) ^ (10 * m) * (3125 / 3456 : ℝ) ^ m * a ^ (3 * m) := by
      simp only [a, pow_mul, ← mul_pow]
      norm_num

#print axioms shortcutOddCount_add_pow
#print axioms shortcutOddCount_mod_pow
#print axioms sum_shortcutOddCount_pow_dyadic
#print axioms shortcutOddCount_high_card_le

end CollatzConjecture
