import Mathlib

/-!
# Integrality of rational `3x + c` loops from residues modulo `3^n`

Let `K ≥ 1`, `c ∈ ℤ`, `e : ℕ → ℕ` and let `y : ℕ → ℚ` be `K`-periodic with
`2 ^ e i * y (i + 1) = 3 * y i + c` for every `i`.

* `loop_closed_form` : `y i * (2 ^ (e i + … + e (i + K - 1)) - 3 ^ K) = c * loopNum e i K` with
  `loopNum e i K = ∑ j < K, 3 ^ (K - 1 - j) * 2 ^ (e i + … + e (i + j - 1))` (`loopNum_eq_sum`);
  `loop_eq_div` solves for `y i`, and `loop_pos_iff` : for `c > 0`, `0 < y i ↔ 3 ^ K < 2 ^ S`.
* `den_dvd_window` : the denominator of `y i` divides `2 ^ (e i + … + e (i + K - 1)) - 3 ^ K`;
  `den_dvd_sum` : with `e` also `K`-periodic it divides `2 ^ (e 0 + … + e (K - 1)) - 3 ^ K`;
  `den_coprime_three` : so it is prime to `3` (no periodicity of `e` is needed for this).
* `res3 n q` is the residue of `q` modulo `3 ^ n`: the unique `r < 3 ^ n` with
  `3 ^ n ∣ q.num - r * q.den` (`res3_lt`, `res3_spec`, `res3_unique`).
* `eq_of_defect_lt` (main criterion, any residues): if `ρ : ℕ → ℤ` has `ρ K = ρ 0`,
  `y i ≡ ρ i (mod 3 ^ n)` and `|2 ^ e i * ρ (i + 1) - 3 * ρ i - c| < 3 ^ n` for `i < K`,
  then `y i = ρ (i % K)` for every `i`. The strict inequality cannot be relaxed
  (`defect_bound_sharp`: `y = 1/5`, `e = 3`, `c = 1`, `n = 2`, `ρ = 2`, defect exactly `9`).
* `eq_res3_of_bound` : for `c : ℕ`, if `4 * c < 3 ^ n` and
  `max 4 (2 ^ E) * res3 n (y i) < 3 ^ n` for `i < K` (where `e i ≤ E` for `i < K`),
  then `y i = res3 n (y i)` for every `i`.
* `natCast_iff_exists_res3_bound` : `(∀ i, ∃ z : ℕ, y i = z) ↔
  ∃ n, 4 * c < 3 ^ n ∧ ∀ i < K, max 4 (2 ^ E) * res3 n (y i) < 3 ^ n`.
* `res3_bound_of_natCast` : the quantitative converse, at every depth `n` with
  `4 * c < 3 ^ n` and `max 4 (2 ^ E) * z i < 3 ^ n`.
* `natCast_iff_exists_bound` : the same iff for any residue function `ρ n i < 3 ^ n` with
  `3 ^ n ∣ (y i).num - ρ n i * (y i).den`.
* `exists_nat_loop_of_bound` : integer typing, a periodic `x : ℕ → ℕ` with `y i = x i` and
  `2 ^ e i * x (i + 1) = 3 * x i + c` in `ℕ`.
* `not_bound_of_not_natCast` : a loop with a non-natural value fails the bound at every depth.
* `odd_of_nat_loop` : for odd `c` and `e i ≥ 1` the natural loop has odd states.
* `rec_of_rec_lt` : the recurrence for `i < K` and periodic `e`, `y` give it for all `i`.

No positivity of `y`, no lower bound on `e` and no sign of `c` is assumed in the core
statements. The proof: `E_i = 2 ^ e i * ρ (i + 1) - 3 * ρ i - c` is a multiple of `3 ^ n`
(`defect_dvd`), the bounds force `E_i = 0`, and the homogeneous loop
`2 ^ e i * d (i + 1) = 3 * d i`, `d K = d 0` vanishes because `2 ^ S ≠ 3 ^ K`
(`hom_loop_eq_zero`).
-/

namespace RationalCycleIntegrality

open Finset

/-! ### Basic facts -/

/-- `2 ^ S ≠ 3 ^ K` for `K ≥ 1`. -/
theorem two_pow_ne_three_pow {K : ℕ} (hK : 0 < K) (S : ℕ) : (2 : ℕ) ^ S ≠ 3 ^ K := by
  intro h
  have h3 : 3 ∣ 2 ^ S := h ▸ dvd_pow_self 3 hK.ne'
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  omega

/-- `3 ∤ 2 ^ S - 3 ^ K` in `ℤ`, for `K ≥ 1`. -/
theorem three_not_dvd_two_pow_sub {K : ℕ} (hK : 0 < K) (S : ℕ) :
    ¬ (3 : ℤ) ∣ 2 ^ S - 3 ^ K := by
  intro h
  have h1 : (3 : ℤ) ∣ 3 ^ K := dvd_pow_self 3 hK.ne'
  have h2 : (3 : ℤ) ∣ 2 ^ S := by
    have := dvd_add h h1
    simpa using this
  have := Prime.dvd_of_dvd_pow Int.prime_three h2
  revert this
  decide

/-- The recurrence for `i < K` extends to every `i` when `e` and `y` are `K`-periodic. -/
theorem rec_of_rec_lt {K : ℕ} (hK : 0 < K) {e : ℕ → ℕ} {y : ℕ → ℚ} {c : ℚ}
    (he : ∀ i, e (i + K) = e i) (hy : ∀ i, y (i + K) = y i)
    (hrec : ∀ i < K, (2 : ℚ) ^ e i * y (i + 1) = 3 * y i + c) :
    ∀ i, (2 : ℚ) ^ e i * y (i + 1) = 3 * y i + c := by
  have he' : Function.Periodic e K := he
  have hy' : Function.Periodic y K := hy
  intro i
  have h := hrec (i % K) (Nat.mod_lt _ hK)
  rw [he'.map_mod_nat, hy'.map_mod_nat] at h
  have h1 : y (i % K + 1) = y (i + 1) := by
    rw [← hy'.map_mod_nat (i % K + 1), ← hy'.map_mod_nat (i + 1), Nat.add_mod, Nat.mod_mod,
      ← Nat.add_mod]
  rw [h1] at h
  exact h

/-! ### Denominators of rational loops -/

/-- The numerator of the composed affine map of `k` steps from `i`:
`loopNum e i 0 = 0` and `loopNum e i (k + 1) = 3 * loopNum e i k + 2 ^ (e i + … + e (i + k - 1))`;
explicitly `∑ j < k, 3 ^ (k - 1 - j) * 2 ^ (e i + … + e (i + j - 1))` (`loopNum_eq_sum`). -/
def loopNum (e : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 3 * loopNum e i k + 2 ^ (∑ j ∈ range k, e (i + j))

theorem loopNum_eq_sum (e : ℕ → ℕ) (i k : ℕ) :
    loopNum e i k = ∑ j ∈ range k, 3 ^ (k - 1 - j) * 2 ^ (∑ l ∈ range j, e (i + l)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [loopNum, ih, sum_range_succ, mul_sum]
    congr 1
    · refine sum_congr rfl (fun j hj => ?_)
      have hj' := mem_range.mp hj
      rw [← mul_assoc, ← pow_succ']
      congr 2
      omega
    · simp

theorem loopNum_pos (e : ℕ → ℕ) (i : ℕ) {k : ℕ} (hk : 0 < k) : 0 < loopNum e i k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [zero_add, loopNum]
  positivity

/-- Going `k` steps along the recurrence from `i`:
`2 ^ (e i + … + e (i + k - 1)) * y (i + k) = 3 ^ k * y i + c * loopNum e i k`. -/
theorem window_closed_form {e : ℕ → ℕ} {y : ℕ → ℚ} {c : ℤ}
    (hrec : ∀ i, (2 : ℚ) ^ e i * y (i + 1) = 3 * y i + c) (i k : ℕ) :
    (2 : ℚ) ^ (∑ j ∈ range k, e (i + j)) * y (i + k) = 3 ^ k * y i + c * loopNum e i k := by
  induction k with
  | zero => simp [loopNum]
  | succ k ih =>
    have h := hrec (i + k)
    rw [sum_range_succ, pow_add, show i + (k + 1) = i + k + 1 by omega, loopNum]
    push_cast
    calc (2 : ℚ) ^ (∑ j ∈ range k, e (i + j)) * 2 ^ e (i + k) * y (i + k + 1)
        = 2 ^ (∑ j ∈ range k, e (i + j)) * (2 ^ e (i + k) * y (i + k + 1)) := by ring
      _ = 2 ^ (∑ j ∈ range k, e (i + j)) * (3 * y (i + k) + c) := by rw [h]
      _ = 3 * (2 ^ (∑ j ∈ range k, e (i + j)) * y (i + k)) +
            c * 2 ^ (∑ j ∈ range k, e (i + j)) := by ring
      _ = 3 ^ (k + 1) * y i + c * (3 * (loopNum e i k : ℚ) +
            2 ^ (∑ j ∈ range k, e (i + j))) := by rw [ih]; ring

/-- **Closed form of a rational loop** (Böhm–Sontacchi form):
`y i * (2 ^ (e i + … + e (i + K - 1)) - 3 ^ K) = c * loopNum e i K`. -/
theorem loop_closed_form {K : ℕ} {e : ℕ → ℕ} {y : ℕ → ℚ} {c : ℤ}
    (hy : ∀ i, y (i + K) = y i) (hrec : ∀ i, (2 : ℚ) ^ e i * y (i + 1) = 3 * y i + c)
    (i : ℕ) :
    y i * ((2 : ℚ) ^ (∑ j ∈ range K, e (i + j)) - 3 ^ K) = c * loopNum e i K := by
  have h := window_closed_form hrec i K
  rw [hy i] at h
  linear_combination h

/-- The loop is determined by the word: `y i = c * loopNum e i K / (2 ^ (…) - 3 ^ K)`. -/
theorem loop_eq_div {K : ℕ} (hK : 0 < K) {e : ℕ → ℕ} {y : ℕ → ℚ} {c : ℤ}
    (hy : ∀ i, y (i + K) = y i) (hrec : ∀ i, (2 : ℚ) ^ e i * y (i + 1) = 3 * y i + c)
    (i : ℕ) :
    y i = c * loopNum e i K / ((2 : ℚ) ^ (∑ j ∈ range K, e (i + j)) - 3 ^ K) := by
  have hne : ((2 : ℚ) ^ (∑ j ∈ range K, e (i + j)) - 3 ^ K) ≠ 0 := by
    intro h
    apply two_pow_ne_three_pow hK (∑ j ∈ range K, e (i + j))
    exact_mod_cast sub_eq_zero.mp h
  rw [eq_div_iff hne]
  exact loop_closed_form hy hrec i

/-- For `c > 0` the sign of the loop is the sign of `2 ^ S - 3 ^ K`:
`0 < y i ↔ 3 ^ K < 2 ^ (e i + … + e (i + K - 1))`. -/
theorem loop_pos_iff {K : ℕ} (hK : 0 < K) {e : ℕ → ℕ} {y : ℕ → ℚ} {c : ℤ} (hc : 0 < c)
    (hy : ∀ i, y (i + K) = y i) (hrec : ∀ i, (2 : ℚ) ^ e i * y (i + 1) = 3 * y i + c)
    (i : ℕ) : 0 < y i ↔ (3 : ℚ) ^ K < 2 ^ (∑ j ∈ range K, e (i + j)) := by
  have h := loop_closed_form hy hrec i
  have hN : (0 : ℚ) < (loopNum e i K : ℚ) := by exact_mod_cast loopNum_pos e i hK
  have hc' : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
  have hP : 0 < y i * ((2 : ℚ) ^ (∑ j ∈ range K, e (i + j)) - 3 ^ K) := by
    rw [h]; positivity
  rw [pos_iff_pos_of_mul_pos hP, sub_pos]

/-- The denominator of `y i` divides `2 ^ (e i + … + e (i + K - 1)) - 3 ^ K`. -/
theorem den_dvd_window {K : ℕ} {e : ℕ → ℕ} {y : ℕ → ℚ} {c : ℤ}
    (hy : ∀ i, y (i + K) = y i) (hrec : ∀ i, (2 : ℚ) ^ e i * y (i + 1) = 3 * y i + c)
    (i : ℕ) : ((y i).den : ℤ) ∣ 2 ^ (∑ j ∈ range K, e (i + j)) - 3 ^ K := by
  have hN := loop_closed_form hy hrec i
  set D : ℤ := 2 ^ (∑ j ∈ range K, e (i + j)) - 3 ^ K with hD
  by_cases h0 : D = 0
  · rw [h0]; exact dvd_zero _
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast h0
  have hyi : y i = ((c * loopNum e i K : ℤ) : ℚ) / (D : ℚ) := by
    rw [eq_div_iff hDq, hD]
    push_cast
    linear_combination hN
  rw [hyi, Rat.intCast_div_eq_divInt]
  exact Rat.den_dvd _ _

/-- The window sum of a `K`-periodic sequence does not depend on where the window starts. -/
theorem window_sum_eq {K : ℕ} {e : ℕ → ℕ} (he : ∀ i, e (i + K) = e i) (i : ℕ) :
    ∑ j ∈ range K, e (i + j) = ∑ j ∈ range K, e j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih]
    have h1 := sum_range_succ (fun j => e (i + j)) K
    have h2 := sum_range_succ' (fun j => e (i + j)) K
    rw [he i] at h1
    have h3 : ∑ j ∈ range K, e (i + (j + 1)) = ∑ j ∈ range K, e (i + 1 + j) := by
      refine sum_congr rfl (fun j _ => ?_)
      rw [show i + (j + 1) = i + 1 + j by omega]
    rw [h3, add_zero] at h2
    have h4 : ∑ j ∈ range K, e (i + 1 + j) + e i = ∑ j ∈ range K, e (i + j) + e i := by
      rw [← h2, h1]
    exact Nat.add_right_cancel h4

/-- With `e` also `K`-periodic: the denominator of every `y i` divides
`2 ^ (e 0 + … + e (K - 1)) - 3 ^ K`. -/
theorem den_dvd_sum {K : ℕ} {e : ℕ → ℕ} {y : ℕ → ℚ} {c : ℤ}
    (he : ∀ i, e (i + K) = e i) (hy : ∀ i, y (i + K) = y i)
    (hrec : ∀ i, (2 : ℚ) ^ e i * y (i + 1) = 3 * y i + c) (i : ℕ) :
    ((y i).den : ℤ) ∣ 2 ^ (∑ j ∈ range K, e j) - 3 ^ K := by
  rw [← window_sum_eq he i]
  exact den_dvd_window hy hrec i

/-- Every denominator of a rational loop is prime to `3`. -/
theorem den_coprime_three {K : ℕ} (hK : 0 < K) {e : ℕ → ℕ} {y : ℕ → ℚ} {c : ℤ}
    (hy : ∀ i, y (i + K) = y i) (hrec : ∀ i, (2 : ℚ) ^ e i * y (i + 1) = 3 * y i + c)
    (i : ℕ) : Nat.Coprime (y i).den 3 := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro h3
  have h3' : ((3 : ℕ) : ℤ) ∣ ((y i).den : ℤ) := Int.natCast_dvd_natCast.mpr h3
  exact three_not_dvd_two_pow_sub hK _ (dvd_trans (by exact_mod_cast h3')
    (den_dvd_window hy hrec i))

/-! ### Residues modulo `3 ^ n` -/

/-- The residue of `q` modulo `3 ^ n`: `q.num * q.den⁻¹` in `ZMod (3 ^ n)`, read as a natural
number below `3 ^ n`. When `3 ∤ q.den` it is the unique `r < 3 ^ n` with
`3 ^ n ∣ q.num - r * q.den` (`res3_spec`, `res3_unique`). -/
def res3 (n : ℕ) (q : ℚ) : ℕ :=
  ((q.num : ZMod (3 ^ n)) * ((q.den : ZMod (3 ^ n)))⁻¹).val

theorem res3_lt (n : ℕ) (q : ℚ) : res3 n q < 3 ^ n := by
  have : NeZero (3 ^ n) := ⟨by positivity⟩
  exact ZMod.val_lt _

theorem res3_spec {n : ℕ} {q : ℚ} (hq : Nat.Coprime q.den 3) :
    (3 ^ n : ℤ) ∣ q.num - (res3 n q : ℤ) * q.den := by
  have : NeZero (3 ^ n) := ⟨by positivity⟩
  have hu : (q.den : ZMod (3 ^ n)) * (q.den : ZMod (3 ^ n))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one _ (Nat.Coprime.pow_right n hq)
  have hr : ((res3 n q : ℕ) : ZMod (3 ^ n)) =
      (q.num : ZMod (3 ^ n)) * ((q.den : ZMod (3 ^ n)))⁻¹ := by
    rw [res3, ZMod.natCast_zmod_val]
  have key : (((q.num - (res3 n q : ℤ) * q.den : ℤ)) : ZMod (3 ^ n)) = 0 := by
    push_cast
    rw [hr, mul_assoc, mul_comm _ (q.den : ZMod (3 ^ n)), hu, mul_one, sub_self]
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ n)).mp key
  exact_mod_cast this

theorem res3_unique {n : ℕ} {q : ℚ} (hq : Nat.Coprime q.den 3) {r : ℕ} (hr : r < 3 ^ n)
    (h : (3 ^ n : ℤ) ∣ q.num - (r : ℤ) * q.den) : res3 n q = r := by
  have : NeZero (3 ^ n) := ⟨by positivity⟩
  have hu : (q.den : ZMod (3 ^ n)) * (q.den : ZMod (3 ^ n))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one _ (Nat.Coprime.pow_right n hq)
  have h' : (((q.num - (r : ℤ) * q.den : ℤ)) : ZMod (3 ^ n)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ n)).mpr (by exact_mod_cast h)
  push_cast at h'
  have hnum : (q.num : ZMod (3 ^ n)) = (r : ZMod (3 ^ n)) * (q.den : ZMod (3 ^ n)) :=
    sub_eq_zero.mp h'
  have : (q.num : ZMod (3 ^ n)) * ((q.den : ZMod (3 ^ n)))⁻¹ = (r : ZMod (3 ^ n)) := by
    rw [hnum, mul_assoc, hu, mul_one]
  rw [res3, this, ZMod.val_natCast, Nat.mod_eq_of_lt hr]

/-- The residue of a natural number. -/
theorem res3_natCast (n z : ℕ) : res3 n (z : ℚ) = z % 3 ^ n := by
  apply res3_unique (by rw [Rat.den_natCast]; exact Nat.coprime_one_left 3)
    (Nat.mod_lt _ (by positivity))
  rw [Rat.num_natCast, Rat.den_natCast]
  have h := (Int.mod_modEq (z : ℤ) ((3 : ℤ) ^ n)).dvd
  push_cast
  simpa using h

theorem res3_natCast_of_lt {n z : ℕ} (hz : z < 3 ^ n) : res3 n (z : ℚ) = z := by
  rw [res3_natCast, Nat.mod_eq_of_lt hz]

/-! ### The main criterion -/

/-- The defect `2 ^ e i * ρ (i + 1) - 3 * ρ i - c` of residues is a multiple of `3 ^ n`. -/
theorem defect_dvd {n a : ℕ} {c : ℤ} {y₀ y₁ : ℚ} {ρ₀ ρ₁ : ℤ}
    (hrec : (2 : ℚ) ^ a * y₁ = 3 * y₀ + c)
    (h₀ : Nat.Coprime y₀.den 3) (h₁ : Nat.Coprime y₁.den 3)
    (c₀ : (3 ^ n : ℤ) ∣ y₀.num - ρ₀ * y₀.den) (c₁ : (3 ^ n : ℤ) ∣ y₁.num - ρ₁ * y₁.den) :
    (3 ^ n : ℤ) ∣ 2 ^ a * ρ₁ - 3 * ρ₀ - c := by
  obtain ⟨a₀, ha₀⟩ := c₀
  obtain ⟨a₁, ha₁⟩ := c₁
  have hcop : IsCoprime ((3 : ℤ) ^ n) ((y₀.den : ℤ) * y₁.den) := by
    have g₀ : IsCoprime ((3 : ℕ) : ℤ) (y₀.den : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.coprime_comm.mp h₀)
    have g₁ : IsCoprime ((3 : ℕ) : ℤ) (y₁.den : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.coprime_comm.mp h₁)
    push_cast at g₀ g₁
    exact (g₀.mul_right g₁).pow_left
  apply hcop.dvd_of_dvd_mul_right
  refine ⟨3 * y₁.den * a₀ - 2 ^ a * y₀.den * a₁, ?_⟩
  have hN₀ := Rat.mul_den_eq_num y₀
  have hN₁ := Rat.mul_den_eq_num y₁
  have key : (((2 ^ a * ρ₁ - 3 * ρ₀ - c) * (y₀.den * y₁.den) : ℤ) : ℚ) =
      ((3 ^ n * (3 * y₁.den * a₀ - 2 ^ a * y₀.den * a₁) : ℤ) : ℚ) := by
    have ha₀' : ((y₀.num : ℤ) : ℚ) - (ρ₀ : ℚ) * (y₀.den : ℚ) = 3 ^ n * (a₀ : ℚ) := by
      exact_mod_cast ha₀
    have ha₁' : ((y₁.num : ℤ) : ℚ) - (ρ₁ : ℚ) * (y₁.den : ℚ) = 3 ^ n * (a₁ : ℚ) := by
      exact_mod_cast ha₁
    push_cast
    linear_combination (3 * (y₁.den : ℚ)) * ha₀' + (-(2 : ℚ) ^ a * (y₀.den : ℚ)) * ha₁' +
      (3 * (y₁.den : ℚ)) * hN₀ + (-(2 : ℚ) ^ a * (y₀.den : ℚ)) * hN₁ +
      ((y₀.den : ℚ) * (y₁.den : ℚ)) * hrec
  exact_mod_cast key

/-- A homogeneous loop `2 ^ e i * d (i + 1) = 3 * d i` (`i < K`) with `d K = d 0` vanishes on
`0, …, K`. -/
theorem hom_loop_eq_zero {K : ℕ} (hK : 0 < K) {e : ℕ → ℕ} {d : ℕ → ℚ}
    (hrec : ∀ i < K, (2 : ℚ) ^ e i * d (i + 1) = 3 * d i) (hper : d K = d 0) :
    ∀ i ≤ K, d i = 0 := by
  have closed : ∀ k ≤ K, (2 : ℚ) ^ (∑ j ∈ range k, e j) * d k = 3 ^ k * d 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h := hrec k (by omega)
      rw [sum_range_succ, pow_add, pow_succ]
      calc (2 : ℚ) ^ (∑ j ∈ range k, e j) * 2 ^ e k * d (k + 1)
          = 2 ^ (∑ j ∈ range k, e j) * (2 ^ e k * d (k + 1)) := by ring
        _ = 3 * (2 ^ (∑ j ∈ range k, e j) * d k) := by rw [h]; ring
        _ = 3 ^ k * 3 * d 0 := by rw [ih (by omega)]; ring
  have h0 : d 0 = 0 := by
    have hK' := closed K le_rfl
    rw [hper] at hK'
    have hne : ((2 : ℚ) ^ (∑ j ∈ range K, e j) - 3 ^ K) ≠ 0 := by
      intro h
      apply two_pow_ne_three_pow hK (∑ j ∈ range K, e j)
      exact_mod_cast sub_eq_zero.mp h
    have : ((2 : ℚ) ^ (∑ j ∈ range K, e j) - 3 ^ K) * d 0 = 0 := by
      linear_combination hK'
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hne
    · exact h
  intro i hi
  have h := closed i hi
  rw [h0, mul_zero] at h
  rcases mul_eq_zero.mp h with h' | h'
  · exact absurd h' (pow_ne_zero _ (by norm_num))
  · exact h'

/-- **Main criterion (any residues).** Let `y` be a `K`-periodic rational solution of
`2 ^ e i * y (i + 1) = 3 * y i + c`, and let `ρ : ℕ → ℤ` with `ρ K = ρ 0` be congruent to `y`
modulo `3 ^ n` on `0, …, K - 1`. If every defect `2 ^ e i * ρ (i + 1) - 3 * ρ i - c` (`i < K`)
has absolute value `< 3 ^ n`, then `y i = ρ (i % K)` for every `i`; in particular every
`y i` is an integer. The strict inequality is sharp (`defect_bound_sharp`). -/
theorem eq_of_defect_lt {K : ℕ} (hK : 0 < K) {e : ℕ → ℕ} {y : ℕ → ℚ} {c : ℤ}
    (hy : ∀ i, y (i + K) = y i) (hrec : ∀ i, (2 : ℚ) ^ e i * y (i + 1) = 3 * y i + c)
    {n : ℕ} {ρ : ℕ → ℤ} (hρK : ρ K = ρ 0)
    (hcong : ∀ i < K, (3 ^ n : ℤ) ∣ (y i).num - ρ i * (y i).den)
    (hdef : ∀ i < K, |2 ^ e i * ρ (i + 1) - 3 * ρ i - c| < 3 ^ n) :
    ∀ i, y i = ρ (i % K) := by
  have hyK : y K = y 0 := by simpa using hy 0
  have hcong' : ∀ i ≤ K, (3 ^ n : ℤ) ∣ (y i).num - ρ i * (y i).den := by
    intro i hi
    rcases Nat.lt_or_ge i K with h | h
    · exact hcong i h
    · have hiK : i = K := le_antisymm hi h
      subst hiK
      rw [hyK, hρK]
      exact hcong 0 hK
  have hρrec : ∀ i < K, (2 : ℤ) ^ e i * ρ (i + 1) = 3 * ρ i + c := by
    intro i hi
    have hd := defect_dvd (hrec i) (den_coprime_three hK hy hrec i)
      (den_coprime_three hK hy hrec (i + 1)) (hcong' i hi.le) (hcong' (i + 1) hi)
    have h0 := Int.eq_zero_of_abs_lt_dvd hd (hdef i hi)
    linear_combination h0
  have hd := hom_loop_eq_zero hK (d := fun i => y i - ρ i) (e := e)
    (by
      intro i hi
      have h1 := hrec i
      have h2 : (2 : ℚ) ^ e i * (ρ (i + 1) : ℚ) = 3 * (ρ i : ℚ) + c := by
        exact_mod_cast hρrec i hi
      linear_combination h1 - h2)
    (by rw [hyK, hρK])
  intro i
  have hyi : y i = y (i % K) := ((Function.Periodic.map_mod_nat (f := y) hy) i).symm
  rw [hyi]
  have := hd (i % K) (Nat.mod_lt _ hK).le
  linear_combination this

/-- **Sharpness of the strict inequality in `eq_of_defect_lt`.** For `K = 1`, `e = 3`, `c = 1`
the loop `y = 1/5` (`8 y = 3 y + 1`) is not an integer, `ρ = 2` is congruent to `1/5`
modulo `3 ^ 2`, and the defect `8 * 2 - 3 * 2 - 1` is exactly `3 ^ 2`. -/
theorem defect_bound_sharp :
    (2 : ℚ) ^ 3 * (1 / 5) = 3 * (1 / 5) + (1 : ℤ) ∧
    ((3 : ℤ) ^ 2 ∣ ((1 / 5 : ℚ)).num - 2 * ((1 / 5 : ℚ)).den) ∧
    |(2 : ℤ) ^ 3 * 2 - 3 * 2 - 1| = 3 ^ 2 ∧
    ¬ ∃ z : ℤ, (1 / 5 : ℚ) = z := by
  have h15 : (1 / 5 : ℚ) = (((1 : ℤ) : ℚ) / ((5 : ℤ) : ℚ)) := by norm_num
  have hnum : ((1 / 5 : ℚ)).num = 1 := by
    rw [h15]
    exact Rat.num_div_eq_of_coprime (a := 1) (b := 5) (by norm_num) (by norm_num)
  have hden : ((1 / 5 : ℚ)).den = 5 := by
    have := Rat.den_div_eq_of_coprime (a := 1) (b := 5) (by norm_num) (by norm_num)
    rw [h15]
    exact_mod_cast this
  refine ⟨by norm_num, ?_, by norm_num, ?_⟩
  · rw [hnum, hden]; norm_num
  · rintro ⟨z, hz⟩
    have h := congrArg Rat.den hz
    rw [hden, Rat.den_intCast] at h
    omega

/-! ### The criterion with `res3` and the bound `max 4 (2 ^ E)` -/

/-- **Integrality from one depth.** Let `c : ℕ`, `e i ≤ E` for `i < K`. If at depth `n`
we have `4 * c < 3 ^ n` and `max 4 (2 ^ E) * res3 n (y i) < 3 ^ n` for every `i < K`, then
`y i = res3 n (y i)` for every `i`: the loop is the natural-number loop of its residues. -/
theorem eq_res3_of_bound {K c E : ℕ} (hK : 0 < K) {e : ℕ → ℕ} {y : ℕ → ℚ}
    (hy : ∀ i, y (i + K) = y i) (hrec : ∀ i, (2 : ℚ) ^ e i * y (i + 1) = 3 * y i + c)
    (heE : ∀ i < K, e i ≤ E) {n : ℕ} (hc : 4 * c < 3 ^ n)
    (hb : ∀ i < K, max 4 (2 ^ E) * res3 n (y i) < 3 ^ n) :
    ∀ i, y i = res3 n (y i) := by
  have hrec' : ∀ i, (2 : ℚ) ^ e i * y (i + 1) = 3 * y i + ((c : ℤ) : ℚ) := by
    intro i; push_cast; exact hrec i
  have hyK : y K = y 0 := by simpa using hy 0
  have hb' : ∀ i ≤ K, max 4 (2 ^ E) * res3 n (y i) < 3 ^ n := by
    intro i hi
    rcases Nat.lt_or_ge i K with h | h
    · exact hb i h
    · have hiK : i = K := le_antisymm hi h
      subst hiK
      rw [hyK]
      exact hb 0 hK
  have main := eq_of_defect_lt hK hy hrec' (n := n) (ρ := fun i => (res3 n (y i) : ℤ))
    (by rw [hyK])
    (fun i _ => res3_spec (den_coprime_three hK hy hrec' i))
    (by
      intro i hi
      have h1 := hb' (i + 1) hi
      have h0 := hb' i hi.le
      have hA : 2 ^ e i * res3 n (y (i + 1)) < 3 ^ n := by
        calc 2 ^ e i * res3 n (y (i + 1)) ≤ max 4 (2 ^ E) * res3 n (y (i + 1)) := by
              apply Nat.mul_le_mul_right
              exact le_trans (Nat.pow_le_pow_right (by norm_num) (heE i hi)) (le_max_right _ _)
          _ < 3 ^ n := h1
      have hB : 4 * res3 n (y i) < 3 ^ n :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_left _ _)) h0
      have hA' : ((2 : ℤ) ^ e i * (res3 n (y (i + 1)) : ℤ)) < (3 : ℤ) ^ n := by
        exact_mod_cast hA
      have hB' : 4 * (res3 n (y i) : ℤ) < (3 : ℤ) ^ n := by exact_mod_cast hB
      have hc' : 4 * (c : ℤ) < (3 : ℤ) ^ n := by exact_mod_cast hc
      have hA0 : (0 : ℤ) ≤ (2 : ℤ) ^ e i * (res3 n (y (i + 1)) : ℤ) := by positivity
      have hB0 : (0 : ℤ) ≤ (res3 n (y i) : ℤ) := by positivity
      have hc0 : (0 : ℤ) ≤ (c : ℤ) := by positivity
      rw [abs_lt]
      constructor <;> linarith)
  intro i
  have h := main i
  have hmod : y i = y (i % K) := ((Function.Periodic.map_mod_nat (f := y) hy) i).symm
  rw [hmod] at h ⊢
  rw [h]
  have hr : res3 n ((res3 n (y (i % K)) : ℤ) : ℚ) = res3 n (y (i % K)) := by
    rw [Int.cast_natCast]
    exact res3_natCast_of_lt (res3_lt _ _)
  rw [hr]
  push_cast
  rfl

/-- **The quantitative converse.** If `y i = z i` with `z i : ℕ` for `i < K`, then at every depth
`n` with `max 4 (2 ^ E) * z i < 3 ^ n` the residues are the values, so the bound holds. -/
theorem res3_bound_of_natCast {K E n : ℕ} {y : ℕ → ℚ} {z : ℕ → ℕ}
    (hz : ∀ i < K, y i = z i) (hn : ∀ i < K, max 4 (2 ^ E) * z i < 3 ^ n) :
    ∀ i < K, res3 n (y i) = z i ∧ max 4 (2 ^ E) * res3 n (y i) < 3 ^ n := by
  intro i hi
  have hlt : z i < 3 ^ n := by
    have h4 : 1 ≤ max 4 (2 ^ E) := le_trans (by norm_num) (le_max_left 4 (2 ^ E))
    calc z i = 1 * z i := (one_mul _).symm
      _ ≤ max 4 (2 ^ E) * z i := Nat.mul_le_mul_right _ h4
      _ < 3 ^ n := hn i hi
  have hr : res3 n (y i) = z i := by rw [hz i hi]; exact res3_natCast_of_lt hlt
  exact ⟨hr, hr ▸ hn i hi⟩

/-- **Integrality criterion.** Let `K ≥ 1`, `c, E : ℕ`, `e i ≤ E` for `i < K`, and let `y` be
a `K`-periodic rational solution of `2 ^ e i * y (i + 1) = 3 * y i + c`. Then every `y i`
is a natural number iff at some depth `n` with `4 * c < 3 ^ n`, every residue satisfies
`max 4 (2 ^ E) * res3 n (y i) < 3 ^ n` (`i < K`). -/
theorem natCast_iff_exists_res3_bound {K c E : ℕ} (hK : 0 < K) {e : ℕ → ℕ} {y : ℕ → ℚ}
    (hy : ∀ i, y (i + K) = y i) (hrec : ∀ i, (2 : ℚ) ^ e i * y (i + 1) = 3 * y i + c)
    (heE : ∀ i < K, e i ≤ E) :
    (∀ i, ∃ z : ℕ, y i = z) ↔
      ∃ n, 4 * c < 3 ^ n ∧ ∀ i < K, max 4 (2 ^ E) * res3 n (y i) < 3 ^ n := by
  constructor
  · intro hz
    set Z : ℕ → ℕ := fun i => (y i).num.toNat with hZ
    have hZ' : ∀ i, y i = Z i := by
      intro i
      obtain ⟨z, hz⟩ := hz i
      simp only [hZ, hz, Rat.num_natCast, Int.toNat_natCast]
    set B : ℕ := 4 * c + ∑ i ∈ range K, max 4 (2 ^ E) * Z i with hB
    have hB3 : B < 3 ^ B := Nat.lt_pow_self (by norm_num)
    refine ⟨B, lt_of_le_of_lt (Nat.le_add_right _ _) hB3, ?_⟩
    have hle : ∀ i < K, max 4 (2 ^ E) * Z i < 3 ^ B := by
      intro i hi
      refine lt_of_le_of_lt ?_ hB3
      calc max 4 (2 ^ E) * Z i ≤ ∑ j ∈ range K, max 4 (2 ^ E) * Z j :=
            single_le_sum (f := fun j => max 4 (2 ^ E) * Z j) (fun _ _ => Nat.zero_le _)
              (mem_range.mpr hi)
        _ ≤ B := Nat.le_add_left _ _
    intro i hi
    exact (res3_bound_of_natCast (fun j _ => hZ' j) hle i hi).2
  · rintro ⟨n, hc, hb⟩ i
    exact ⟨res3 n (y i), eq_res3_of_bound hK hy hrec heE hc hb i⟩

/-- Contrapositive form: a loop with a non-natural value fails the bound at every depth. -/
theorem not_bound_of_not_natCast {K c E : ℕ} (hK : 0 < K) {e : ℕ → ℕ} {y : ℕ → ℚ}
    (hy : ∀ i, y (i + K) = y i) (hrec : ∀ i, (2 : ℚ) ^ e i * y (i + 1) = 3 * y i + c)
    (heE : ∀ i < K, e i ≤ E) {j : ℕ} (hj : ¬ ∃ z : ℕ, y j = z) (n : ℕ) (hc : 4 * c < 3 ^ n) :
    ∃ i < K, 3 ^ n ≤ max 4 (2 ^ E) * res3 n (y i) := by
  by_contra h
  refine hj ⟨res3 n (y j), eq_res3_of_bound hK hy hrec heE hc (fun i hi => ?_) j⟩
  exact lt_of_not_ge (fun h' => h ⟨i, hi, h'⟩)

/-- **The criterion for any residue function**, in the form "the unique `r < 3 ^ n` with
`3 ^ n ∣ (y i).num - r * (y i).den`": every such `ρ` equals `res3` (`res3_unique`). -/
theorem natCast_iff_exists_bound {K c E : ℕ} (hK : 0 < K) {e : ℕ → ℕ} {y : ℕ → ℚ}
    (hy : ∀ i, y (i + K) = y i) (hrec : ∀ i, (2 : ℚ) ^ e i * y (i + 1) = 3 * y i + c)
    (heE : ∀ i < K, e i ≤ E) {ρ : ℕ → ℕ → ℕ} (hρlt : ∀ n i, ρ n i < 3 ^ n)
    (hρ : ∀ n i, (3 ^ n : ℤ) ∣ (y i).num - (ρ n i : ℤ) * (y i).den) :
    (∀ i, ∃ z : ℕ, y i = z) ↔
      ∃ n, 4 * c < 3 ^ n ∧ ∀ i < K, max 4 (2 ^ E) * ρ n i < 3 ^ n := by
  have hrec' : ∀ i, (2 : ℚ) ^ e i * y (i + 1) = 3 * y i + ((c : ℤ) : ℚ) := by
    intro i; push_cast; exact hrec i
  have heq : ∀ n i, ρ n i = res3 n (y i) := fun n i =>
    (res3_unique (den_coprime_three hK hy hrec' i) (hρlt n i) (hρ n i)).symm
  simp only [heq]
  exact natCast_iff_exists_res3_bound hK hy hrec heE

/-- **Integer typing.** Under the bound at one depth `n`, `x i = res3 n (y i)` is a `K`-periodic
natural-number solution of `2 ^ e i * x (i + 1) = 3 * x i + c` with `y i = x i`. -/
theorem exists_nat_loop_of_bound {K c E : ℕ} (hK : 0 < K) {e : ℕ → ℕ} {y : ℕ → ℚ}
    (hy : ∀ i, y (i + K) = y i) (hrec : ∀ i, (2 : ℚ) ^ e i * y (i + 1) = 3 * y i + c)
    (heE : ∀ i < K, e i ≤ E) {n : ℕ} (hc : 4 * c < 3 ^ n)
    (hb : ∀ i < K, max 4 (2 ^ E) * res3 n (y i) < 3 ^ n) :
    ∃ x : ℕ → ℕ, (∀ i, y i = x i) ∧ (∀ i, x (i + K) = x i) ∧
      ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + c := by
  have h := eq_res3_of_bound hK hy hrec heE hc hb
  refine ⟨fun i => res3 n (y i), h, fun i => ?_, fun i => ?_⟩
  · show res3 n (y (i + K)) = res3 n (y i)
    rw [hy i]
  · show 2 ^ e i * res3 n (y (i + 1)) = 3 * res3 n (y i) + c
    have h1 := hrec i
    rw [h i, h (i + 1)] at h1
    exact_mod_cast h1

/-- **Odd states.** A natural-number loop `2 ^ e i * x (i + 1) = 3 * x i + c` with `c` odd and every
`e i ≥ 1` has only odd states (so for `c = 1` it is a loop of the odd Collatz map). -/
theorem odd_of_nat_loop {e x : ℕ → ℕ} {c : ℕ} (hc : c % 2 = 1) (he1 : ∀ i, 1 ≤ e i)
    (hrec : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + c) (i : ℕ) : x i % 2 = 1 := by
  have h2 : 2 ∣ 2 ^ e i * x (i + 1) :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (by have := he1 i; omega)) _
  rw [hrec i] at h2
  omega

end RationalCycleIntegrality
