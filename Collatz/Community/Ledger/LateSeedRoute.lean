import Mathlib
import Collatz.Community.Ledger.TrivialCycleLadder

/-!
# Route-level pieces of the late upper inverse seed bound (n-35b14befd4)

Companion to `LateSeedSums.lean` (part lean-5eed9ff20a4a). Generic statements about the
project's shortcut map `shortcutStep` (`T n = n/2` for even `n`, `(3n+1)/2` for odd `n`).

* `oddCount y i`: the number of odd states among `T^k y`, `k < i`.
* `lower_ratio`: `y · 3^o ≤ 2^i · T^i y` (no hypothesis).
* `upper_ratio`: if every state `T^k y`, `k < i`, is `≥ y`, `0 < y` and `2i ≤ 3y`, then
  `2^i · T^i y ≤ 2 · y · 3^o`. This is the "factor-two affine ratio bound" of the note
  (the note uses `J ≤ B/(2K) < y`; `2i ≤ 3y` is weaker and suffices).
* `bernoulli_nat`: `(m+1)^n (m-n) ≤ m^(n+1)` for `n ≤ m`, the binomial estimate behind it.
* `unique_class`: if `u` is prime to `3`, then `3^a ∣ A + u v` fixes `v` modulo `3^a`
  (one ternary class per fixed seed and word); `coprime_two_pow` gives `u = 16·2^k`.
* `card_le_of_modEq`: a subset of `[1, V]` inside one class mod `N` has at most `V/N + 1` members.
* `crt_count`: the members of `[1, V]` in one class mod `2^h` and one class mod `3^a` number at
  most `V/(2^h 3^a) + 1`.
* `crt_count_scaled`: if moreover `3^a < 72 K V`, the count is at most
  `(1 + 72 K 2^h) · V / (2^h 3^a)`, the rounding step of the note's finite-interval count.

The "last affordable point" step and the wallet cost are not formalized here: they use the
original wallet definitions of the source route, not the shortcut map alone.
-/

namespace CollatzConjecture.LateSeedRoute
open Finset

/-- Number of odd states among the first `i` states `T^k y`, `k < i`. -/
def oddCount (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => oddCount y i + (if Even (shortcutStep^[i] y) then 0 else 1)

theorem oddCount_le (y i : ℕ) : oddCount y i ≤ i := by
  induction i with
  | zero => simp [oddCount]
  | succ i ih => simp only [oddCount]; split_ifs <;> omega

theorem step_even {z : ℕ} (h : Even z) : 2 * shortcutStep z = z := by
  unfold shortcutStep; rw [if_pos h]; exact Nat.two_mul_div_two_of_even h

theorem step_odd {z : ℕ} (h : ¬ Even z) : 2 * shortcutStep z = 3 * z + 1 := by
  unfold shortcutStep; rw [if_neg h]
  have : Even (3 * z + 1) := by
    rw [Nat.not_even_iff_odd] at h
    exact (Nat.odd_mul.mpr ⟨by decide, h⟩).add_one
  exact Nat.two_mul_div_two_of_even this

theorem iter_succ (y i : ℕ) : shortcutStep^[i + 1] y = shortcutStep (shortcutStep^[i] y) :=
  Function.iterate_succ_apply' _ _ _

/-- Lower affine ratio bound: `y · 3^o ≤ 2^i · T^i y`. -/
theorem lower_ratio (y i : ℕ) : y * 3 ^ oddCount y i ≤ 2 ^ i * shortcutStep^[i] y := by
  induction i with
  | zero => simp [oddCount]
  | succ i ih =>
    simp only [oddCount, iter_succ, pow_succ]
    set z := shortcutStep^[i] y
    by_cases h : Even z
    · rw [if_pos h, add_zero]
      calc y * 3 ^ oddCount y i ≤ 2 ^ i * z := ih
        _ = 2 ^ i * (2 * shortcutStep z) := by rw [step_even h]
        _ = 2 ^ i * 2 * shortcutStep z := by ring
    · rw [if_neg h]
      have e := step_odd h
      calc y * 3 ^ (oddCount y i + 1) = 3 * (y * 3 ^ oddCount y i) := by ring
        _ ≤ 3 * (2 ^ i * z) := Nat.mul_le_mul_left 3 ih
        _ ≤ 2 ^ i * (3 * z + 1) := by nlinarith [Nat.zero_le (2 ^ i)]
        _ = 2 ^ i * 2 * shortcutStep z := by rw [← e]; ring

/-- Invariant for the upper bound. -/
theorem upper_inv (y i : ℕ) (hy : ∀ k < i, y ≤ shortcutStep^[k] y) :
    2 ^ i * shortcutStep^[i] y * (3 * y) ^ oddCount y i ≤
      y * 3 ^ oddCount y i * (3 * y + 1) ^ oddCount y i := by
  induction i with
  | zero => simp [oddCount]
  | succ i ih =>
    have ih' := ih (fun k hk => hy k (by omega))
    have hz : y ≤ shortcutStep^[i] y := hy i (by omega)
    simp only [oddCount, iter_succ]
    set z := shortcutStep^[i] y
    set o := oddCount y i
    by_cases h : Even z
    · rw [if_pos h, add_zero]
      calc 2 ^ (i + 1) * shortcutStep z * (3 * y) ^ o
          = 2 ^ i * (2 * shortcutStep z) * (3 * y) ^ o := by ring
        _ = 2 ^ i * z * (3 * y) ^ o := by rw [step_even h]
        _ ≤ _ := ih'
    · rw [if_neg h]
      have e := step_odd h
      have key : (3 * z + 1) * (3 * y) ≤ 3 * z * (3 * y + 1) := by nlinarith
      calc 2 ^ (i + 1) * shortcutStep z * (3 * y) ^ (o + 1)
          = 2 ^ i * (2 * shortcutStep z) * (3 * y) ^ o * (3 * y) := by ring
        _ = 2 ^ i * (3 * z + 1) * (3 * y) ^ o * (3 * y) := by rw [e]
        _ = 2 ^ i * (3 * y) ^ o * ((3 * z + 1) * (3 * y)) := by ring
        _ ≤ 2 ^ i * (3 * y) ^ o * (3 * z * (3 * y + 1)) := Nat.mul_le_mul_left _ key
        _ = 3 * (3 * y + 1) * (2 ^ i * z * (3 * y) ^ o) := by ring
        _ ≤ 3 * (3 * y + 1) * (y * 3 ^ o * (3 * y + 1) ^ o) := Nat.mul_le_mul_left _ ih'
        _ = y * 3 ^ (o + 1) * (3 * y + 1) ^ (o + 1) := by ring

/-- The binomial estimate `(1 + 1/m)^n (1 - n/m) ≤ 1`, cleared of denominators. -/
theorem bernoulli_nat (m n : ℕ) (hn : n ≤ m) : (m + 1) ^ n * (m - n) ≤ m ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (by omega)
    have h1 : (m + 1) * (m - (n + 1)) ≤ m * (m - n) := by
      have e : m - n = (m - (n + 1)) + 1 := by omega
      have hk : m - (n + 1) ≤ m := Nat.sub_le _ _
      rw [e]
      generalize m - (n + 1) = k at hk ⊢
      calc (m + 1) * k = m * k + k := by ring
        _ ≤ m * k + m := by omega
        _ = m * (k + 1) := by ring
    calc (m + 1) ^ (n + 1) * (m - (n + 1)) = (m + 1) ^ n * ((m + 1) * (m - (n + 1))) := by ring
      _ ≤ (m + 1) ^ n * (m * (m - n)) := Nat.mul_le_mul_left _ h1
      _ = m * ((m + 1) ^ n * (m - n)) := by ring
      _ ≤ m * m ^ (n + 1) := Nat.mul_le_mul_left _ ih'
      _ = m ^ (n + 1 + 1) := by ring

theorem pow_succ_le_two (m n : ℕ) (hn : 2 * n ≤ m) : (m + 1) ^ n ≤ 2 * m ^ n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : n = 0 := by omega
    subst this; simp
  have hb := bernoulli_nat m n (by omega)
  have h2 : m ≤ 2 * (m - n) := by omega
  have : (m + 1) ^ n * m ≤ 2 * m ^ n * m := by
    calc (m + 1) ^ n * m ≤ (m + 1) ^ n * (2 * (m - n)) := Nat.mul_le_mul_left _ h2
      _ = 2 * ((m + 1) ^ n * (m - n)) := by ring
      _ ≤ 2 * m ^ (n + 1) := Nat.mul_le_mul_left _ hb
      _ = 2 * m ^ n * m := by ring
  exact Nat.le_of_mul_le_mul_right this hm

/-- Upper affine ratio bound: if all states before time `i` stay `≥ y`, `0 < y` and `2i ≤ 3y`,
then `2^i · T^i y ≤ 2 · y · 3^o`. -/
theorem upper_ratio (y i : ℕ) (hy0 : 0 < y) (hi : 2 * i ≤ 3 * y)
    (hy : ∀ k < i, y ≤ shortcutStep^[k] y) :
    2 ^ i * shortcutStep^[i] y ≤ 2 * y * 3 ^ oddCount y i := by
  have hinv := upper_inv y i hy
  set o := oddCount y i
  have ho : 2 * o ≤ 3 * y := le_trans (by have := oddCount_le y i; omega) hi
  have hp := pow_succ_le_two (3 * y) o ho
  have hpos : 0 < (3 * y) ^ o := by positivity
  have : 2 ^ i * shortcutStep^[i] y * (3 * y) ^ o ≤ 2 * y * 3 ^ o * (3 * y) ^ o := by
    calc _ ≤ y * 3 ^ o * (3 * y + 1) ^ o := hinv
      _ ≤ y * 3 ^ o * (2 * (3 * y) ^ o) := Nat.mul_le_mul_left _ hp
      _ = 2 * y * 3 ^ o * (3 * y) ^ o := by ring
  exact Nat.le_of_mul_le_mul_right this hpos

/-- One ternary class: if `u` is prime to `3`, the solutions `v` of `3^a ∣ A + u v` form a single
class modulo `3^a`. -/
theorem unique_class (a : ℕ) (A u v v' : ℤ) (hu : IsCoprime u 3)
    (h : (3 : ℤ) ^ a ∣ A + u * v) (h' : (3 : ℤ) ^ a ∣ A + u * v') :
    v ≡ v' [ZMOD 3 ^ a] := by
  have hd : (3 : ℤ) ^ a ∣ u * (v' - v) := by
    have := dvd_sub h' h
    have e : A + u * v' - (A + u * v) = u * (v' - v) := by ring
    rwa [e] at this
  have hc : IsCoprime ((3 : ℤ) ^ a) u := (hu.pow_right (n := a)).symm
  exact (Int.modEq_iff_dvd).mpr (hc.dvd_of_dvd_mul_left hd)

/-- The coefficient `16 · 2^k` is prime to `3`. -/
theorem coprime_two_pow (k : ℕ) : IsCoprime ((16 : ℤ) * 2 ^ k) 3 := by
  have h2 : IsCoprime (2 : ℤ) 3 := by
    rw [Int.isCoprime_iff_gcd_eq_one]; rfl
  have h16 : IsCoprime (16 : ℤ) 3 := by
    rw [Int.isCoprime_iff_gcd_eq_one]; rfl
  exact h16.mul_left (h2.pow_left)

/-- A subset of `[1, V]` inside one class modulo `N` has at most `V/N + 1` members. -/
theorem card_le_of_modEq (N V : ℕ) (_hN : 0 < N) (X : Finset ℕ) (hX : X ⊆ Icc 1 V)
    (hc : ∀ x ∈ X, ∀ x' ∈ X, x ≡ x' [MOD N]) : X.card ≤ V / N + 1 := by
  have hmap : ∀ x ∈ X, x / N ∈ range (V / N + 1) := by
    intro x hx
    have := (mem_Icc.mp (hX hx)).2
    rw [mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right this)
  have hinj : Set.InjOn (fun x => x / N) (X : Set ℕ) := by
    intro x hx x' hx' he
    have hm := hc x hx x' hx'
    simp only at he
    rw [← Nat.div_add_mod x N, ← Nat.div_add_mod x' N, he, hm]
  calc X.card ≤ (range (V / N + 1)).card := card_le_card_of_injOn _ hmap hinj
    _ = V / N + 1 := card_range _

/-- Members of `[1, V]` in one class mod `2^h` and one class mod `3^a` number at most
`V / (2^h 3^a) + 1`. -/
theorem crt_count (h a V r t : ℕ) :
    ((Icc 1 V).filter (fun v => v % 2 ^ h = r ∧ v % 3 ^ a = t)).card ≤ V / (2 ^ h * 3 ^ a) + 1 := by
  apply card_le_of_modEq _ _ (by positivity) _ (filter_subset _ _)
  intro x hx x' hx'
  rw [mem_filter] at hx hx'
  have hcop : Nat.Coprime (2 ^ h) (3 ^ a) := Nat.Coprime.pow _ _ (by norm_num)
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    ⟨hx.2.1.trans hx'.2.1.symm, hx.2.2.trans hx'.2.2.symm⟩

/-- The rounding step: with `3^a < 72 K V`, the count is at most `(1 + 72 K 2^h) · V/(2^h 3^a)`. -/
theorem crt_count_scaled (h a V r t K : ℕ) (hK : 3 ^ a < 72 * K * V) :
    (((Icc 1 V).filter (fun v => v % 2 ^ h = r ∧ v % 3 ^ a = t)).card : ℝ) ≤
      (1 + 72 * K * 2 ^ h) * V / (2 ^ h * 3 ^ a) := by
  have hc := crt_count h a V r t
  have hQ : (0 : ℝ) < 2 ^ h * 3 ^ a := by positivity
  have h1 : (((Icc 1 V).filter (fun v => v % 2 ^ h = r ∧ v % 3 ^ a = t)).card : ℝ) ≤
      (V : ℝ) / (2 ^ h * 3 ^ a) + 1 := by
    have : ((V / (2 ^ h * 3 ^ a) : ℕ) : ℝ) ≤ (V : ℝ) / (2 ^ h * 3 ^ a) := by
      have := Nat.cast_div_le (m := V) (n := 2 ^ h * 3 ^ a) (α := ℝ)
      simpa using this
    calc _ ≤ (((V / (2 ^ h * 3 ^ a) + 1 : ℕ)) : ℝ) := by exact_mod_cast hc
      _ ≤ _ := by push_cast; linarith
  have hK' : (3 : ℝ) ^ a < 72 * K * V := by exact_mod_cast hK
  have h2 : (1 : ℝ) ≤ 72 * K * 2 ^ h * V / (2 ^ h * 3 ^ a) := by
    rw [le_div_iff₀ hQ]
    have : (0 : ℝ) < 2 ^ h := by positivity
    nlinarith
  calc _ ≤ (V : ℝ) / (2 ^ h * 3 ^ a) + 1 := h1
    _ ≤ (V : ℝ) / (2 ^ h * 3 ^ a) + 72 * K * 2 ^ h * V / (2 ^ h * 3 ^ a) := by linarith
    _ = (1 + 72 * K * 2 ^ h) * V / (2 ^ h * 3 ^ a) := by ring

#print axioms lower_ratio
#print axioms upper_ratio
#print axioms unique_class
#print axioms crt_count_scaled

end CollatzConjecture.LateSeedRoute
