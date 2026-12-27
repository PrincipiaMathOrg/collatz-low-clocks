import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.StoppingTimeDensity

/-! # Modulo an odd number the iterates form a Markov chain with fair coin flips

`T = shortcutStep`, `M` odd. `T^k n mod M` has period `2^k M` in `n`; `cnt M k y` is the number of
`n < 2^k M` with `T^k n ≡ y (mod M)`, so `cnt M k y / (2^k M)` is the natural density of these
starts (`tendsto_fraction`).

* `card_parity`: over the double period `2^(k+1) M`, the class `T^k n ≡ y (mod M)` splits evenly
  between even and odd values of `T^k n` (adding `2^k M` to `n` adds the odd number `3^e M` to
  `T^k n`). So the parity of `T^k n` is independent of its residue modulo `M`.
* `step_indicator`: the residue of `T x` modulo `M` is `x / 2` or `(3 x + 1) / 2` modulo `M`,
  according to the parity of `x` (division by `2` modulo the odd number `M`).
* `cnt_succ`: the transfer equation
  `cnt M (k+1) y = cnt M k (2y mod M) + ∑ cnt M k r` over the residues `r` with
  `3 r + 1 ≡ 2 y (mod M)`.

In terms of densities `d_k(y) = cnt M k y / (2^k M)`: `d_(k+1) = (d_k ∘ h₀⁻¹ + d_k ∘ h₁⁻¹) / 2`
with `h₀ x = x / 2`, `h₁ x = (3 x + 1) / 2` on `ℤ / M`. The residues modulo `M` of a random start
follow the Markov chain that applies `h₀` or `h₁` with probability `1/2` each, started from the
uniform distribution (`cnt_zero`). For `M = 3` the chain is solved in `IterateModThreeCount`. -/

namespace CollatzConjecture.IterateOddModulusChain

open CollatzConjecture Finset

/-- The number of `n < 2^k * M` with `T^k n ≡ y (mod M)`. -/
def cnt (M k y : ℕ) : ℕ :=
  ((range (2 ^ k * M)).filter fun n => shortcutStep^[k] n % M = y).card

/-- Adding the period `2^k M` adds `3^e M`. -/
theorem iterate_add_period (M k n : ℕ) :
    shortcutStep^[k] (2 ^ k * M + n) = shortcutStep^[k] n + 3 ^ shortcutOddCount k n * M := by
  rw [Nat.add_comm (2 ^ k * M) n, shortcutIterate_add_two_pow_mul]

/-- `T^k n mod M` has period `2^k M`. -/
theorem iterate_add_period_mod (M k n : ℕ) :
    shortcutStep^[k] (n + 2 ^ k * M) % M = shortcutStep^[k] n % M := by
  rw [shortcutIterate_add_two_pow_mul, Nat.add_mul_mod_self_right]

/-- **Parity is independent of the residue.** Over the double period, each parity takes
`cnt M k y` values in the class `y`. -/
theorem card_parity {M : ℕ} (hM : M % 2 = 1) (k y : ℕ) {p : ℕ} (hp : p < 2) :
    ((range (2 ^ k * M + 2 ^ k * M)).filter fun n =>
      shortcutStep^[k] n % M = y ∧ shortcutStep^[k] n % 2 = p).card = cnt M k y := by
  unfold cnt
  rw [card_filter, card_filter, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  have h := iterate_add_period M k n
  have ho : 3 ^ shortcutOddCount k n * M % 2 = 1 := by
    have h1 : Odd (3 ^ shortcutOddCount k n * M) :=
      (Odd.pow (by decide)).mul (Nat.odd_iff.2 hM)
    exact Nat.odd_iff.1 h1
  have h3 : shortcutStep^[k] (2 ^ k * M + n) % M = shortcutStep^[k] n % M := by
    rw [h, Nat.add_mul_mod_self_right]
  have h2 : shortcutStep^[k] (2 ^ k * M + n) % 2 = (shortcutStep^[k] n + 1) % 2 := by
    rw [h]
    omega
  rw [h3, h2]
  split_ifs <;> omega

/-- Halving modulo an odd number: `z ≡ y` iff `2 z ≡ 2 y`. -/
theorem mod_eq_iff_two_mul {M : ℕ} (hM : M % 2 = 1) {y : ℕ} (hy : y < M) (z : ℕ) :
    z % M = y ↔ 2 * z % M = 2 * y % M := by
  constructor
  · intro h
    have h1 : Nat.ModEq M z y := by
      unfold Nat.ModEq
      rw [h, Nat.mod_eq_of_lt hy]
    exact h1.mul_left 2
  · intro h
    have hco : Nat.Coprime M 2 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
    have h' : Nat.ModEq M (2 * z) (2 * y) := h
    have h1 : Nat.ModEq M z y := Nat.ModEq.cancel_left_of_coprime hco h'
    have h2 : z % M = y % M := h1
    rw [h2, Nat.mod_eq_of_lt hy]

/-- One step on residues: `T x ≡ y` iff `x` is even with `x ≡ 2 y`, or `x` is odd with
`3 x + 1 ≡ 2 y` (all modulo `M`). -/
theorem step_indicator {M : ℕ} (hM : M % 2 = 1) {y : ℕ} (hy : y < M) (x : ℕ) :
    (if shortcutStep x % M = y then 1 else 0) =
      (if x % M = 2 * y % M ∧ x % 2 = 0 then 1 else 0) +
        ∑ r ∈ (range M).filter (fun r => (3 * r + 1) % M = 2 * y % M),
          (if x % M = r ∧ x % 2 = 1 then 1 else 0) := by
  have hMpos : 0 < M := by omega
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have e := two_mul_shortcutStep_of_mod_two_eq_zero h
    have hx1 : ¬x % 2 = 1 := by omega
    have hs : ∑ r ∈ (range M).filter (fun r => (3 * r + 1) % M = 2 * y % M),
        (if x % M = r ∧ x % 2 = 1 then 1 else 0) = 0 :=
      sum_eq_zero fun r _ => if_neg fun h' => hx1 h'.2
    rw [hs, add_zero]
    have hiff : shortcutStep x % M = y ↔ x % M = 2 * y % M ∧ x % 2 = 0 := by
      rw [mod_eq_iff_two_mul hM hy, e]
      exact ⟨fun h' => ⟨h', h⟩, fun h' => h'.1⟩
    exact if_congr hiff rfl rfl
  · have e := two_mul_shortcutStep_of_mod_two_eq_one h
    have hx0 : ¬x % 2 = 0 := by omega
    have h0 : ¬(x % M = 2 * y % M ∧ x % 2 = 0) := fun h' => hx0 h'.2
    rw [if_neg h0, zero_add]
    have hs : ∑ r ∈ (range M).filter (fun r => (3 * r + 1) % M = 2 * y % M),
        (if x % M = r ∧ x % 2 = 1 then 1 else 0) =
        ∑ r ∈ (range M).filter (fun r => (3 * r + 1) % M = 2 * y % M),
          (if x % M = r then 1 else 0) :=
      sum_congr rfl fun r _ => if_congr (and_iff_left h) rfl rfl
    rw [hs, sum_ite_eq]
    have hmod : (3 * (x % M) + 1) % M = (3 * x + 1) % M :=
      ((Nat.mod_modEq x M).mul_left 3).add_right 1
    have hiff : shortcutStep x % M = y ↔
        x % M ∈ (range M).filter (fun r => (3 * r + 1) % M = 2 * y % M) := by
      rw [mod_eq_iff_two_mul hM hy, e, mem_filter, mem_range, hmod]
      exact ⟨fun h' => ⟨Nat.mod_lt x hMpos, h'⟩, fun h' => h'.2⟩
    exact if_congr hiff rfl rfl

/-- **The transfer equation.** The class `y` at time `k + 1` is fed by the class `2 y` (through
even values) and by the classes `r` with `3 r + 1 ≡ 2 y` (through odd values), each with half of
its mass. -/
theorem cnt_succ {M : ℕ} (hM : M % 2 = 1) (k : ℕ) {y : ℕ} (hy : y < M) :
    cnt M (k + 1) y = cnt M k (2 * y % M) +
      ∑ r ∈ (range M).filter (fun r => (3 * r + 1) % M = 2 * y % M), cnt M k r := by
  have h0 := card_parity hM k (2 * y % M) (show 0 < 2 by norm_num)
  have h1 : ∀ r, ((range (2 ^ k * M + 2 ^ k * M)).filter fun n =>
      shortcutStep^[k] n % M = r ∧ shortcutStep^[k] n % 2 = 1).card = cnt M k r :=
    fun r => card_parity hM k r (show 1 < 2 by norm_num)
  have hP : 2 ^ (k + 1) * M = 2 ^ k * M + 2 ^ k * M := by ring
  have hL : cnt M (k + 1) y = ∑ n ∈ range (2 ^ k * M + 2 ^ k * M),
      (if shortcutStep (shortcutStep^[k] n) % M = y then 1 else 0) := by
    unfold cnt
    rw [hP, card_filter]
    refine sum_congr rfl fun n _ => ?_
    rw [Function.iterate_succ_apply' shortcutStep k n]
  have hR : ∑ r ∈ (range M).filter (fun r => (3 * r + 1) % M = 2 * y % M), cnt M k r =
      ∑ n ∈ range (2 ^ k * M + 2 ^ k * M),
        ∑ r ∈ (range M).filter (fun r => (3 * r + 1) % M = 2 * y % M),
          (if shortcutStep^[k] n % M = r ∧ shortcutStep^[k] n % 2 = 1 then 1 else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [← h1 r, card_filter]
  rw [hL, hR, ← h0, card_filter, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => step_indicator hM hy (shortcutStep^[k] n)

/-- At time `0` every class has one representative in a period. -/
theorem cnt_zero {M y : ℕ} (hy : y < M) : cnt M 0 y = 1 := by
  unfold cnt
  have h : ((range (2 ^ 0 * M)).filter fun n => shortcutStep^[0] n % M = y) = {y} := by
    ext n
    rw [mem_filter, mem_range, mem_singleton]
    show n < 2 ^ 0 * M ∧ n % M = y ↔ n = y
    rw [pow_zero, one_mul]
    constructor
    · rintro ⟨h1, h2⟩
      rw [Nat.mod_eq_of_lt h1] at h2
      exact h2
    · intro h'
      rw [h']
      exact ⟨hy, Nat.mod_eq_of_lt hy⟩
  rw [h, card_singleton]

/-- The classes fill the period. -/
theorem sum_cnt {M : ℕ} (hM : 0 < M) (k : ℕ) : ∑ y ∈ range M, cnt M k y = 2 ^ k * M := by
  have h := card_eq_sum_card_fiberwise (s := range (2 ^ k * M)) (t := range M)
    (f := fun n => shortcutStep^[k] n % M) (fun n _ => mem_range.2 (Nat.mod_lt _ hM))
  rw [card_range] at h
  exact h.symm

open Filter Topology in
/-- The starts with `T^k n ≡ y (mod M)` have natural density `cnt M k y / (2^k M)`. -/
theorem tendsto_fraction {M : ℕ} (hM : 0 < M) (k y : ℕ) :
    Tendsto (positiveStartsFraction fun n => shortcutStep^[k] n % M = y) atTop
      (𝓝 ((cnt M k y : ℝ) / ((2 ^ k * M : ℕ) : ℝ))) := by
  have hm : 0 < 2 ^ k * M := Nat.mul_pos (by positivity) hM
  exact StoppingTimeDensity.tendsto_of_periodic_range
    (fun n => shortcutStep^[k] n % M = y) (2 ^ k * M) hm
    (fun n => by
      show shortcutStep^[k] (n + 2 ^ k * M) % M = y ↔ shortcutStep^[k] n % M = y
      rw [iterate_add_period_mod M k n])

end CollatzConjecture.IterateOddModulusChain
