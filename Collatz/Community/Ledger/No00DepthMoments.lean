import Mathlib
import Collatz.Community.Ledger.No00BackwardTrees

/-!
# Exact joint law of (K, #ones) and the depth moments of no-`00` trees

Building on `No00BackwardTrees`: for the caterpillar map `g`, the pair
(`K(y)` = first hitting time of `0 (mod 3)`, `#{j < K : gʲ y ≡ 1 (mod 3)}`) has the exact law
`#{y mod 3^r : K = k, #ones = b} = C(k,b) · 3^(r-1-k)` (`count_KB`), i.e. Haar probability
`C(k,b) (1/3)^(k+1)` (`haar_joint_law`): `K ~ Geom(1/3)` and `#ones | K ~ Bin(K, 1/2)`.
Since the tree depth is `K + 1 + #ones` (`no00_caterpillar`), this gives
`E[depth] = 4`, `E[depth²] = 30`, `Var(depth) = 14` (`haar_depth_mean`, `haar_depth_variance`),
alongside `Var(size) = 24` (`haar_size_variance_centered`).

Connection to Collatz: these are the exact 3-adic statistics of no-`00` Collatz predecessor
trees (finite caterpillars), the critical-case baseline for pattern-restricted backward trees.
-/

namespace CollatzConjecture.No00BackwardTrees

open Finset

theorem ones_zero (y : ℕ) : ones y 0 = 0 := by simp [ones]

/-- `#ones` up to step `k` depends only on `y mod 3^k` along surviving orbits. -/
theorem ones_modEq (k : ℕ) : ∀ {y y' : ℕ}, y ≡ y' [MOD 3 ^ k] → Surv k y → ones y k = ones y' k := by
  induction k with
  | zero => intro y y' _ _; simp [ones_zero]
  | succ k ih =>
    intro y y' h hs
    have h3 : y % 3 = y' % 3 := Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) h
    obtain ⟨hy, hs'⟩ := (Surv_succ k y).mp hs
    rw [ones_succ, ones_succ, ih (g_modEq hy h) hs', h3]

theorem KB_periodic (k m : ℕ) (hk : k + 1 ≤ m) (F : ℕ → Prop) {y y' : ℕ}
    (h : y ≡ y' [MOD 3 ^ m]) : (Kc k y ∧ F (ones y k)) ↔ (Kc k y' ∧ F (ones y' k)) := by
  have h' : y ≡ y' [MOD 3 ^ (k + 1)] := Nat.ModEq.of_dvd (pow_dvd_pow 3 hk) h
  have h'' : y ≡ y' [MOD 3 ^ k] := Nat.ModEq.of_dvd (pow_dvd_pow 3 (by omega)) h
  have hK := Kc_modEq k h'
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hK.mp h1, by rw [← ones_modEq k h'' h1.1]; exact h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hK.mpr h1, by rw [ones_modEq k h'' (hK.mpr h1).1]; exact h2⟩

theorem KB_succ (k y c : ℕ) : (Kc (k + 1) y ∧ ones y (k + 1) = c) ↔
    (y % 3 = 1 ∧ (Kc k (g y) ∧ ones (g y) k + 1 = c)) ∨
      (y % 3 = 2 ∧ (Kc k (g y) ∧ ones (g y) k = c)) := by
  rw [Kc_succ, ones_succ]
  by_cases h1 : y % 3 = 1
  · rw [ite_eq_left h1]
    constructor
    · rintro ⟨⟨-, hk⟩, ho⟩; exact Or.inl ⟨h1, hk, by omega⟩
    · rintro (⟨-, hk, ho⟩ | ⟨h2, -⟩)
      · exact ⟨⟨by omega, hk⟩, by omega⟩
      · omega
  · rw [ite_eq_right h1]
    constructor
    · rintro ⟨⟨h0, hk⟩, ho⟩; exact Or.inr ⟨by omega, hk, by omega⟩
    · rintro (⟨h, -⟩ | ⟨h2, hk, ho⟩)
      · omega
      · exact ⟨⟨by omega, hk⟩, by omega⟩

/-- **Split two-to-one lifting**: the `y ≡ 1` and `y ≡ 2` lifts each biject onto residues
mod `3^m`. -/
theorem count_lift12 (m : ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ {y y'}, y ≡ y' [MOD 3 ^ m] → (P y ↔ P y'))
    (hQ : ∀ {y y'}, y ≡ y' [MOD 3 ^ m] → (Q y ↔ Q y')) :
    ((range (3 ^ (m + 1))).filter (fun y => (y % 3 = 1 ∧ P (g y)) ∨ (y % 3 = 2 ∧ Q (g y)))).card =
      ((range (3 ^ m)).filter P).card + ((range (3 ^ m)).filter Q).card := by
  rw [pow_succ, mul_comm, card_filter_range_three_mul]
  have e0 : ((range (3 ^ m)).filter (fun t => (3 * t % 3 = 1 ∧ P (g (3 * t))) ∨
      (3 * t % 3 = 2 ∧ Q (g (3 * t))))) = ∅ :=
    filter_false_of_mem (fun t _ => by rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega)
  have e1 : ((range (3 ^ m)).filter (fun t => ((3 * t + 1) % 3 = 1 ∧ P (g (3 * t + 1))) ∨
      ((3 * t + 1) % 3 = 2 ∧ Q (g (3 * t + 1))))) =
      ((range (3 ^ m)).filter (fun t => P (4 * t + 1))) := by
    apply filter_congr; intro t _; rw [g_three_mul_add_one]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · omega
    · intro h; exact Or.inl ⟨by omega, h⟩
  have e2 : ((range (3 ^ m)).filter (fun t => ((3 * t + 2) % 3 = 1 ∧ P (g (3 * t + 2))) ∨
      ((3 * t + 2) % 3 = 2 ∧ Q (g (3 * t + 2))))) =
      ((range (3 ^ m)).filter (fun t => Q (2 * t + 1))) := by
    apply filter_congr; intro t _; rw [g_three_mul_add_two]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · omega
      · exact h
    · intro h; exact Or.inr ⟨by omega, h⟩
  rw [e0, e1, e2, card_empty, card_filter_affine _ 4 1 (gcd_three_pow_four m) P hP,
    card_filter_affine _ 2 1 (gcd_three_pow_two m) Q hQ]
  ring

/-- **`count_KB` (exact joint law)**: for `k < r`,
`#{y mod 3^r : K(y) = k, #{j < k : gʲ y ≡ 1} = b} = C(k, b) · 3^(r-1-k)`. -/
theorem count_KB (k : ℕ) : ∀ r b, k < r →
    ((range (3 ^ r)).filter (fun y => Kc k y ∧ ones y k = b)).card =
      k.choose b * 3 ^ (r - 1 - k) := by
  induction k with
  | zero =>
    intro r b hr
    rcases b with _ | b
    · have e : ((range (3 ^ r)).filter (fun y => Kc 0 y ∧ ones y 0 = 0)) =
          (range (3 ^ r)).filter (Kc 0) := filter_congr (fun y _ => by simp [ones_zero])
      rw [e, count_K 0 r hr]; simp
    · rw [filter_false_of_mem (fun y _ => by simp [ones_zero])]; simp
  | succ k ih =>
    intro r b hr
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have e : ((range (3 ^ (r' + 1))).filter (fun y => Kc (k + 1) y ∧ ones y (k + 1) = b)) =
        (range (3 ^ (r' + 1))).filter (fun y => (y % 3 = 1 ∧ (Kc k (g y) ∧ ones (g y) k + 1 = b)) ∨
          (y % 3 = 2 ∧ (Kc k (g y) ∧ ones (g y) k = b))) :=
      filter_congr (fun y _ => KB_succ k y b)
    rw [e, count_lift12 r' (fun z => Kc k z ∧ ones z k + 1 = b) (fun z => Kc k z ∧ ones z k = b)
      (fun h => KB_periodic k r' (by omega) (fun n => n + 1 = b) h)
      (fun h => KB_periodic k r' (by omega) (fun n => n = b) h), ih r' b (by omega),
      show r' + 1 - 1 - (k + 1) = r' - 1 - k by omega]
    rcases b with _ | b
    · rw [filter_false_of_mem (fun y _ => by rintro ⟨-, h⟩; omega)]
      simp
    · have e' : ((range (3 ^ r')).filter (fun z => Kc k z ∧ ones z k + 1 = b + 1)) =
          (range (3 ^ r')).filter (fun z => Kc k z ∧ ones z k = b) :=
        filter_congr (fun z _ => ⟨fun ⟨a, h⟩ => ⟨a, by omega⟩, fun ⟨a, h⟩ => ⟨a, by omega⟩⟩)
      rw [e', ih r' b (by omega), Nat.choose_succ_succ]
      ring

/-- **Haar joint law**: `P(K = k, #ones = b) = C(k,b) (1/3)^(k+1)`. -/
theorem haar_joint_law (k b r : ℕ) (hk : k < r) :
    (((range (3 ^ r)).filter (fun y => Kc k y ∧ ones y k = b)).card : ℝ) / 3 ^ r =
      k.choose b * (1 / 3) ^ (k + 1) := by
  rw [count_KB k r b hk]
  have h3 : (3 : ℝ) ^ r = 3 ^ (r - 1 - k) * 3 ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  push_cast
  rw [h3, one_div_pow]
  field_simp

/-- `P(K = k) = (1/3)(2/3)^k`. -/
theorem haar_K_law (k r : ℕ) (hk : k < r) :
    (((range (3 ^ r)).filter (Kc k)).card : ℝ) / 3 ^ r = (1 / 3) * (2 / 3) ^ k := by
  rw [count_K k r hk]
  have h3 : (3 : ℝ) ^ r = 3 ^ (r - 1 - k) * 3 ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  push_cast
  rw [h3, div_pow]
  field_simp
  ring

/-! ## Binomial moments -/

theorem binom_sum (k : ℕ) : ∑ b ∈ range (k + 1), (k.choose b : ℝ) = 2 ^ k := by
  exact_mod_cast Nat.sum_range_choose k

theorem choose_succ_mul (n c : ℕ) :
    ((n + 1).choose (c + 1) : ℝ) * ((c : ℝ) + 1) = ((n : ℝ) + 1) * n.choose c := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq n c)
  push_cast at h
  linarith

theorem binom_mean (k : ℕ) : ∑ b ∈ range (k + 1), (k.choose b : ℝ) * b = k * 2 ^ k / 2 := by
  rcases k with _ | n
  · simp
  · rw [sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero]
    rw [sum_congr rfl (fun c _ => choose_succ_mul n c), ← mul_sum, binom_sum]
    ring

theorem binom_second (k : ℕ) :
    ∑ b ∈ range (k + 1), (k.choose b : ℝ) * b ^ 2 = k * (k + 1) * 2 ^ k / 4 := by
  rcases k with _ | n
  · simp
  · rw [sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have key : ∀ c ∈ range (n + 1), ((n + 1).choose (c + 1) : ℝ) * ((c : ℝ) + 1) ^ 2 =
        ((n : ℝ) + 1) * ((n.choose c : ℝ) * c + n.choose c) := by
      intro c _
      rw [sq, ← mul_assoc, choose_succ_mul n c]; ring
    rw [sum_congr rfl key, ← mul_sum, sum_add_distrib, binom_mean, binom_sum]
    ring

theorem norm_two_thirds : ‖(2 / 3 : ℝ)‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num

theorem two_thirds_pow (k : ℕ) : (1 / 3 : ℝ) ^ (k + 1) * 2 ^ k = 1 / 3 * (2 / 3) ^ k := by
  rw [div_pow, div_pow, one_pow, pow_succ]; field_simp

/-! ## Depth moments under the Haar law (`depth = K + 1 + #ones`) -/

theorem haar_total_mass :
    HasSum (fun k : ℕ => ∑ b ∈ range (k + 1), (k.choose b : ℝ) * (1 / 3) ^ (k + 1)) 1 := by
  have h0 := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 0 norm_two_thirds).mul_left
    (1 / 3)
  convert h0 using 1
  · funext k
    rw [← sum_mul, binom_sum, mul_comm, two_thirds_pow]; simp
  · norm_num

theorem haar_depth_mean :
    HasSum (fun k : ℕ => ∑ b ∈ range (k + 1),
      (k.choose b : ℝ) * (1 / 3) ^ (k + 1) * (k + b + 1)) 4 := by
  have h0 := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 0 norm_two_thirds).mul_left
    (-1 / 6)
  have h1 := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 norm_two_thirds).mul_left
    (1 / 2)
  convert h0.add h1 using 1
  · funext k
    have e : ∑ b ∈ range (k + 1), (k.choose b : ℝ) * (1 / 3) ^ (k + 1) * (k + b + 1) =
        (1 / 3) ^ (k + 1) * (((k : ℝ) + 1) * ∑ b ∈ range (k + 1), (k.choose b : ℝ)) +
          (1 / 3) ^ (k + 1) * ∑ b ∈ range (k + 1), (k.choose b : ℝ) * b := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro b _; ring
    rw [e, binom_sum, binom_mean]
    simp only [add_zero, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
    push_cast
    have := two_thirds_pow k
    linear_combination ((k : ℝ) + 1 + k / 2) * this
  · norm_num

theorem haar_depth_second_moment :
    HasSum (fun k : ℕ => ∑ b ∈ range (k + 1),
      (k.choose b : ℝ) * (1 / 3) ^ (k + 1) * (k + b + 1) ^ 2) 30 := by
  have h1 := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 norm_two_thirds).mul_left
    (-7 / 6)
  have h2 := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 norm_two_thirds).mul_left
    (3 / 2)
  convert h2.add h1 using 1
  · funext k
    have e : ∑ b ∈ range (k + 1), (k.choose b : ℝ) * (1 / 3) ^ (k + 1) * (k + b + 1) ^ 2 =
        (1 / 3) ^ (k + 1) * (((k : ℝ) + 1) ^ 2 * ∑ b ∈ range (k + 1), (k.choose b : ℝ)) +
          (1 / 3) ^ (k + 1) * (2 * ((k : ℝ) + 1) * ∑ b ∈ range (k + 1), (k.choose b : ℝ) * b) +
          (1 / 3) ^ (k + 1) * ∑ b ∈ range (k + 1), (k.choose b : ℝ) * b ^ 2 := by
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro b _; ring
    rw [e, binom_sum, binom_mean, binom_second]
    simp only [Nat.choose_one_right, Nat.cast_choose_two]
    push_cast
    have := two_thirds_pow k
    linear_combination (((k : ℝ) + 1) ^ 2 + (k + 1) * k + k * (k + 1) / 4) * this
  · norm_num

/-- **`Var(depth) = 14`**: `E[(depth - 4)²] = 14` under the Haar law. -/
theorem haar_depth_variance :
    HasSum (fun k : ℕ => ∑ b ∈ range (k + 1),
      (k.choose b : ℝ) * (1 / 3) ^ (k + 1) * ((k + b + 1) - 4) ^ 2) 14 := by
  have h := (haar_depth_second_moment.add (haar_depth_mean.mul_left (-8))).add
    (haar_total_mass.mul_left 16)
  convert h using 1
  · funext k
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro b _; ring
  · norm_num

/-- **`Var(size) = 24`**: `E[(size - 6)²] = 24` with `size = 2(K+1)`, `K ~ Geom(1/3)`. -/
theorem haar_size_variance_centered :
    HasSum (fun k : ℕ => (1 / 3 : ℝ) * (2 / 3) ^ k * (2 * (k + 1) - 6) ^ 2) 24 := by
  have hg := (hasSum_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 3)
  have h := (haar_size_second_moment.add (haar_size_mean.mul_left (-12))).add (hg.mul_left 36)
  convert h using 1
  · funext k; ring
  · norm_num

end CollatzConjecture.No00BackwardTrees
