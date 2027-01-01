import Mathlib

/-!
# Theorem W: the weight sieve for delayed-jump families

digit-residue §0.5 (critic-37, CONFIRMED; n-69ce851bcf). At slope `1/k` a delayed-jump member
`b ∈ {0,1}^n` is a cycle iff `R_b ≡ τ (mod Δ)`, where (0-indexed)
`R_b = Σ_{i<n} b_i · 2^{(k+1)i} · 3^{k(n-1-i)}`.

* `R_cast_of_theta_one` (Theorem W): in any commutative semiring where `2^{k+1} = 3^k`
  (i.e. `θ = 2^{k+1}3^{-k} = 1`), `R_b = 3^{k(n-1)} · Σ b_i`.
* `R_cast_of_theta_pow` (order-`o` version): if `(2^{k+1})^o = (3^k)^o`, then `R_b` depends only
  on the class weights `W_r = Σ_{i<n, i ≡ r (o)} b_i`.
* `weight_eq_of_R_eq`, `R_ne_of_lt_val`, `not_modEq_of_lt_val` (corollary): at a prime `p ≠ 3`
  with `2^{k+1} ≡ 3^k (mod p)`, every 0/1 solution of `R_b ≡ τ (mod p)` has weight
  `w* = (τ·3^{-k(n-1)} mod p)` when `p > n`; and if `w* > n` there is no 0/1 solution at all
  (this needs no `p > n`).
* `prime_16879`, `three_pow_twelve_modEq`: the instance `p = 16879 ∣ 3^{12} - 2^{13}`.
-/

namespace CollatzConjecture.Ledger.DelayedJumpWeightSieve

open Finset

/-- `R_b = Σ_{i<n} b_i · 2^{(k+1)i} · 3^{k(n-1-i)}` (0-indexed form of digit-residue's `R_b`). -/
def R (k n : ℕ) (b : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, b i * 2 ^ ((k + 1) * i) * 3 ^ (k * (n - 1 - i))

/-- Class weight `W_r = Σ_{i<n, i % o = r} b_i`. -/
def W (o n : ℕ) (b : ℕ → ℕ) (r : ℕ) : ℕ :=
  ∑ i ∈ (range n).filter (fun i => i % o = r), b i

lemma coeff_of_theta_one {A : Type*} [CommSemiring A] {k n i : ℕ}
    (h : (2 : A) ^ (k + 1) = 3 ^ k) (hi : i < n) :
    (2 : A) ^ ((k + 1) * i) * 3 ^ (k * (n - 1 - i)) = 3 ^ (k * (n - 1)) := by
  rw [pow_mul, h, ← pow_mul, ← pow_add, ← mul_add]
  congr 2
  omega

/-- **Theorem W** (`θ = 1`): if `2^{k+1} = 3^k` then `R_b = 3^{k(n-1)} · Σ_{i<n} b_i`. -/
theorem R_cast_of_theta_one {A : Type*} [CommSemiring A] {k : ℕ}
    (h : (2 : A) ^ (k + 1) = 3 ^ k) (n : ℕ) (b : ℕ → ℕ) :
    ((R k n b : ℕ) : A) = 3 ^ (k * (n - 1)) * ((∑ i ∈ range n, b i : ℕ) : A) := by
  unfold R
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_assoc, coeff_of_theta_one h (mem_range.mp hi)]
  ring

lemma coeff_of_theta_pow {A : Type*} [CommSemiring A] {k o n i : ℕ}
    (h : (2 : A) ^ ((k + 1) * o) = 3 ^ (k * o)) (hi : i < n) :
    (2 : A) ^ ((k + 1) * i) * 3 ^ (k * (n - 1 - i)) =
      (2 : A) ^ ((k + 1) * (i % o)) * 3 ^ (k * (n - 1 - i % o)) := by
  have hdiv := Nat.mod_add_div i o
  generalize i % o = r at hdiv ⊢
  generalize i / o = q at hdiv
  generalize hm : o * q = m at hdiv
  have e1 : (k + 1) * i = (k + 1) * r + (k + 1) * o * q := by
    rw [mul_assoc, hm, ← mul_add, hdiv]
  have e2 : k * (n - 1 - r) = k * (n - 1 - i) + k * o * q := by
    rw [mul_assoc, hm, ← mul_add]
    congr 1
    omega
  have h2 : (2 : A) ^ ((k + 1) * o * q) = 3 ^ (k * o * q) := by
    rw [pow_mul, h, ← pow_mul]
  rw [e1, e2, pow_add, pow_add, h2]
  ring

/-- **Theorem W, order `o`**: if `(2^{k+1})^o = (3^k)^o` (`θ^o = 1`), then `R_b` depends only on
the class weights: `R_b = Σ_{r<o} W_r · 2^{(k+1)r} · 3^{k(n-1-r)}`. -/
theorem R_cast_of_theta_pow {A : Type*} [CommSemiring A] {k o : ℕ} (ho : 0 < o)
    (h : (2 : A) ^ ((k + 1) * o) = 3 ^ (k * o)) (n : ℕ) (b : ℕ → ℕ) :
    ((R k n b : ℕ) : A) =
      ∑ r ∈ range o, ((W o n b r : ℕ) : A) * (2 ^ ((k + 1) * r) * 3 ^ (k * (n - 1 - r))) := by
  unfold R W
  push_cast
  rw [← sum_fiberwise_of_maps_to (s := range n) (t := range o) (g := fun i => i % o)
    (fun i _ => mem_range.mpr (Nat.mod_lt i ho))]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hi, hr⟩ := mem_filter.mp hi
  rw [mul_assoc, coeff_of_theta_pow h (mem_range.mp hi), hr]

lemma three_ne_zero_zmod {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  have : ((3 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp hd)
  simpa using this

lemma weight_le {n : ℕ} {b : ℕ → ℕ} (hb : ∀ i < n, b i ≤ 1) : ∑ i ∈ range n, b i ≤ n := by
  calc ∑ i ∈ range n, b i ≤ ∑ _i ∈ range n, 1 :=
        sum_le_sum fun i hi => hb i (mem_range.mp hi)
    _ = n := by simp

/-- At a prime `p ≠ 3` with `2^{k+1} ≡ 3^k`, a solution of `R_b ≡ τ` has
`Σ b_i ≡ τ · 3^{-k(n-1)} (mod p)`. -/
theorem weight_cast_of_R_eq {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) {k : ℕ}
    (h : (2 : ZMod p) ^ (k + 1) = 3 ^ k) (n : ℕ) (b : ℕ → ℕ) (τ : ZMod p)
    (hR : ((R k n b : ℕ) : ZMod p) = τ) :
    ((∑ i ∈ range n, b i : ℕ) : ZMod p) = τ * ((3 : ZMod p) ^ (k * (n - 1)))⁻¹ := by
  have h3 : (3 : ZMod p) ^ (k * (n - 1)) ≠ 0 := pow_ne_zero _ (three_ne_zero_zmod hp3)
  rw [eq_mul_inv_iff_mul_eq₀ h3, ← hR, R_cast_of_theta_one h, mul_comm]

/-- **Corollary (weight forced)**: if moreover `p > n` and `b` is 0/1, the weight of every
solution is exactly `w* = val(τ · 3^{-k(n-1)})`. -/
theorem weight_eq_of_R_eq {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) {k : ℕ}
    (h : (2 : ZMod p) ^ (k + 1) = 3 ^ k) {n : ℕ} (hn : n < p) {b : ℕ → ℕ}
    (hb : ∀ i < n, b i ≤ 1) (τ : ZMod p) (hR : ((R k n b : ℕ) : ZMod p) = τ) :
    ∑ i ∈ range n, b i = (τ * ((3 : ZMod p) ^ (k * (n - 1)))⁻¹).val := by
  rw [← weight_cast_of_R_eq hp3 h n b τ hR, ZMod.val_natCast,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (weight_le hb) hn)]

/-- **Corollary (empty family)**: at a prime `p ≠ 3` with `2^{k+1} ≡ 3^k (mod p)`, if
`w* = val(τ · 3^{-k(n-1)}) > n`, no 0/1 vector `b` has `R_b ≡ τ (mod p)`. -/
theorem R_ne_of_lt_val {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) {k : ℕ}
    (h : (2 : ZMod p) ^ (k + 1) = 3 ^ k) {n : ℕ} (τ : ZMod p)
    (hw : n < (τ * ((3 : ZMod p) ^ (k * (n - 1)))⁻¹).val) {b : ℕ → ℕ}
    (hb : ∀ i < n, b i ≤ 1) : ((R k n b : ℕ) : ZMod p) ≠ τ := by
  intro hR
  rw [← weight_cast_of_R_eq hp3 h n b τ hR, ZMod.val_natCast] at hw
  exact absurd (lt_of_lt_of_le hw ((Nat.mod_le _ _).trans (weight_le hb))) (lt_irrefl n)

/-- `Nat.ModEq` form of the empty-family corollary, target `t : ℕ`. -/
theorem not_modEq_of_lt_val {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) {k : ℕ}
    (h : 2 ^ (k + 1) ≡ 3 ^ k [MOD p]) {n t : ℕ}
    (hw : n < ((t : ZMod p) * ((3 : ZMod p) ^ (k * (n - 1)))⁻¹).val) {b : ℕ → ℕ}
    (hb : ∀ i < n, b i ≤ 1) : ¬ R k n b ≡ t [MOD p] := by
  intro hR
  have h' : (2 : ZMod p) ^ (k + 1) = 3 ^ k := by
    have := (ZMod.natCast_eq_natCast_iff _ _ p).mpr h
    push_cast at this
    exact this
  exact R_ne_of_lt_val hp3 h' (t : ZMod p) hw hb ((ZMod.natCast_eq_natCast_iff _ _ p).mpr hR)

/-- The instance of digit-residue §0.5: `16879` is prime. -/
theorem prime_16879 : Nat.Prime 16879 := by norm_num

/-- `3^{12} ≡ 2^{13} (mod 16879)`, i.e. `θ = 1` at `p = 16879`, `k = 12`. -/
theorem three_pow_twelve_modEq : 2 ^ (12 + 1) ≡ 3 ^ 12 [MOD 16879] := by decide

end CollatzConjecture.Ledger.DelayedJumpWeightSieve
