import Mathlib

/-!
# The d = 54 (and d = 55) swap0 merge witness at L = 100

Certifies the merge half of note `n-5706627257`: for
`y0 = 67557864262561643743962328018` and `x0 = 3^54 * (y0 + 1) - 1`,
the shortcut orbits of `x0` and `y0` first meet at step 100, with
`x0` even and `y0` odd at step 99 (swap0), and the same holds on the
whole residue class `y ≡ y0 (mod 2^100)`.  The same statements are
proved for `d = 55`.  The companion exhaustive fact `Lmin(54) = 97`
is not part of this file.

The class form follows from a generic affine-difference lemma:
if `2^k ∣ n - m` then the first `k` parities of `n` and `m` agree and
`2^k * (T^[k] n - T^[k] m) = 3^(oddCount k n) * (n - m)` in `ℤ`.
-/

namespace Swap0MergeWitness54

/-- The shortcut Collatz map. -/
def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd departures among the first `k` steps from `n`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => oddCount k n + (step^[k] n) % 2

lemma two_mul_step (n : ℕ) :
    2 * (step n : ℤ) = n + ((n % 2 : ℕ) : ℤ) * (2 * n + 1) := by
  have hp : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hp with hp | hp
  · have h2 := Nat.div_add_mod n 2
    rw [hp] at h2
    unfold step
    simp [hp]
    omega
  · have h2 := Nat.div_add_mod (3 * n + 1) 2
    have h3 : (3 * n + 1) % 2 = 0 := by omega
    rw [h3] at h2
    unfold step
    simp [hp]
    omega

/-- Affine-difference lemma: congruence mod `2^k` forces the same
parity word of length `k` and the stated affine difference. -/
lemma diff_eq (k n m : ℕ) (hdiv : (2 : ℤ) ^ k ∣ (n : ℤ) - m) :
    oddCount k n = oddCount k m ∧
      (2 : ℤ) ^ k * ((step^[k] n : ℤ) - step^[k] m) =
        3 ^ (oddCount k n) * ((n : ℤ) - m) := by
  induction k generalizing n m with
  | zero => simp [oddCount]
  | succ k ih =>
    have hdivk : (2 : ℤ) ^ k ∣ (n : ℤ) - m :=
      dvd_trans (by exact pow_dvd_pow 2 (Nat.le_succ k)) hdiv
    obtain ⟨hcount, heq⟩ := ih n m hdivk
    obtain ⟨q, hq⟩ := hdiv
    -- the k-th iterates have the same parity
    have hdiff : (step^[k] n : ℤ) - step^[k] m =
        2 * (3 ^ (oddCount k n) * q) := by
      apply mul_left_cancel₀ (a := (2 : ℤ) ^ k) (by positivity)
      rw [heq, hq]
      ring
    have hpar : (step^[k] n) % 2 = (step^[k] m) % 2 := by omega
    refine ⟨by simp [oddCount, hcount, hpar], ?_⟩
    have hstep : 2 * ((step (step^[k] n) : ℤ) - step (step^[k] m)) =
        (1 + 2 * (((step^[k] n) % 2 : ℕ) : ℤ)) *
          ((step^[k] n : ℤ) - step^[k] m) := by
      have ha := two_mul_step (step^[k] n)
      have hb := two_mul_step (step^[k] m)
      rw [← hpar] at hb
      linear_combination ha - hb
    have hiter : ∀ a : ℕ, step^[k + 1] a = step (step^[k] a) :=
      fun a => Function.iterate_succ_apply' step k a
    rw [hiter n, hiter m]
    have hp : (step^[k] n) % 2 = 0 ∨ (step^[k] n) % 2 = 1 := by omega
    rcases hp with hp | hp
    · have hoc : oddCount (k + 1) n = oddCount k n := by
        simp [oddCount, hp]
      rw [hoc]
      have : (2 : ℤ) ^ (k + 1) *
            ((step (step^[k] n) : ℤ) - step (step^[k] m)) =
          (2 : ℤ) ^ k * ((step^[k] n : ℤ) - step^[k] m) := by
        rw [pow_succ]
        have h1 : (1 + 2 * (((step^[k] n) % 2 : ℕ) : ℤ)) = 1 := by
          rw [hp]; norm_num
        rw [h1] at hstep
        linear_combination (2 : ℤ) ^ k * hstep
      rw [this, heq]
    · have hoc : oddCount (k + 1) n = oddCount k n + 1 := by
        simp [oddCount, hp]
      rw [hoc, pow_succ (3 : ℤ) (oddCount k n)]
      have : (2 : ℤ) ^ (k + 1) *
            ((step (step^[k] n) : ℤ) - step (step^[k] m)) =
          3 * ((2 : ℤ) ^ k * ((step^[k] n : ℤ) - step^[k] m)) := by
        rw [pow_succ]
        have h1 : (1 + 2 * (((step^[k] n) % 2 : ℕ) : ℤ)) = 3 := by
          rw [hp]; norm_num
        rw [h1] at hstep
        linear_combination (2 : ℤ) ^ k * hstep
      rw [this, heq]
      ring

/-- The witness residue. -/
def y0 : ℕ := 67557864262561643743962328018

set_option maxRecDepth 100000 in
theorem merge54 : step^[100] (3 ^ 54 * (y0 + 1) - 1) = step^[100] y0 := by
  decide

set_option maxRecDepth 100000 in
theorem first54 : ∀ t < 100,
    step^[t] (3 ^ 54 * (y0 + 1) - 1) ≠ step^[t] y0 := by
  decide

set_option maxRecDepth 100000 in
theorem swap54 : (step^[99] (3 ^ 54 * (y0 + 1) - 1)) % 2 = 0 ∧
    (step^[99] y0) % 2 = 1 := by
  decide

set_option maxRecDepth 100000 in
theorem counts54 : oddCount 100 (3 ^ 54 * (y0 + 1) - 1) = 7 ∧
    oddCount 100 y0 = 61 := by
  decide

set_option maxRecDepth 100000 in
theorem merge55 : step^[100] (3 ^ 55 * (y0 + 1) - 1) = step^[100] y0 := by
  decide

set_option maxRecDepth 100000 in
theorem first55 : ∀ t < 100,
    step^[t] (3 ^ 55 * (y0 + 1) - 1) ≠ step^[t] y0 := by
  decide

set_option maxRecDepth 100000 in
theorem swap55 : (step^[99] (3 ^ 55 * (y0 + 1) - 1)) % 2 = 0 ∧
    (step^[99] y0) % 2 = 1 := by
  decide

set_option maxRecDepth 100000 in
theorem counts55 : oddCount 100 (3 ^ 55 * (y0 + 1) - 1) = 6 ∧
    oddCount 100 y0 = 61 := by
  decide

/-- Class form, parametrised by the exponent `d`, given the witness
merge and the odd-count identity `oddCount 100 x0 + d = 61`. -/
theorem class_merge (d : ℕ) (y : ℕ) (hy : y % 2 ^ 100 = y0)
    (hmerge : step^[100] (3 ^ d * (y0 + 1) - 1) = step^[100] y0)
    (hcount : oddCount 100 (3 ^ d * (y0 + 1) - 1) + d = 61) :
    step^[100] (3 ^ d * (y + 1) - 1) = step^[100] y := by
  have hy0lt : y0 < 2 ^ 100 := by decide +kernel
  have hdvd : (2 : ℤ) ^ 100 ∣ (y : ℤ) - y0 := by
    have h : (y : ℤ) % 2 ^ 100 = y0 := by
      have h1 : ((y % 2 ^ 100 : ℕ) : ℤ) = y0 := by exact_mod_cast hy
      rwa [Int.natCast_mod] at h1
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (y : ℤ) - y0 = 2 ^ 100 * q := by
      refine ⟨(y : ℤ) / 2 ^ 100, ?_⟩
      have hpos : (0 : ℤ) < 2 ^ 100 := by positivity
      have hy0' : (y0 : ℤ) < 2 ^ 100 := by exact_mod_cast hy0lt
      omega
    exact ⟨q, hq⟩
  -- difference equations for the y-arm and the x-arm
  obtain ⟨hcy, hey⟩ := diff_eq 100 y y0 hdvd
  have hsub : ((3 ^ d * (y + 1) - 1 : ℕ) : ℤ) -
      (3 ^ d * (y0 + 1) - 1 : ℕ) = 3 ^ d * ((y : ℤ) - y0) := by
    have hpos : 1 ≤ 3 ^ d * (y + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hpos0 : 1 ≤ 3 ^ d * (y0 + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    push_cast [Nat.cast_sub hpos, Nat.cast_sub hpos0]
    ring
  have hdx : (2 : ℤ) ^ 100 ∣
      ((3 ^ d * (y + 1) - 1 : ℕ) : ℤ) - (3 ^ d * (y0 + 1) - 1 : ℕ) := by
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨3 ^ d * q, by rw [hsub, hq]; ring⟩
  obtain ⟨hcx, hex⟩ := diff_eq 100 (3 ^ d * (y + 1) - 1)
    (3 ^ d * (y0 + 1) - 1) hdx
  have hocx : oddCount 100 (3 ^ d * (y + 1) - 1) + d = 61 := by
    rw [hcx]; exact hcount
  have hocy : oddCount 100 y = 61 := by
    rw [hcy]
    have := counts54.2
    exact this
  -- both arms move by the same amount from the witness
  have hmove : (2 : ℤ) ^ 100 *
        ((step^[100] (3 ^ d * (y + 1) - 1) : ℤ) -
          step^[100] (3 ^ d * (y0 + 1) - 1)) =
      (2 : ℤ) ^ 100 * ((step^[100] y : ℤ) - step^[100] y0) := by
    rw [hex, hey, hocy]
    rw [hsub]
    have hpow : (3 : ℤ) ^ (oddCount 100 (3 ^ d * (y + 1) - 1)) * 3 ^ d =
        3 ^ 61 := by
      rw [← pow_add, hocx]
    calc (3 : ℤ) ^ (oddCount 100 (3 ^ d * (y + 1) - 1)) *
          (3 ^ d * ((y : ℤ) - y0))
        = ((3 : ℤ) ^ (oddCount 100 (3 ^ d * (y + 1) - 1)) * 3 ^ d) *
            ((y : ℤ) - y0) := by ring
      _ = 3 ^ 61 * ((y : ℤ) - y0) := by rw [hpow]
  have hcancel := mul_left_cancel₀ (a := (2 : ℤ) ^ 100)
    (by positivity) hmove
  have hmerge' : (step^[100] (3 ^ d * (y0 + 1) - 1) : ℤ) =
      step^[100] y0 := by exact_mod_cast hmerge
  have : (step^[100] (3 ^ d * (y + 1) - 1) : ℤ) = step^[100] y := by
    linarith [hcancel, hmerge']
  exact_mod_cast this

theorem class54 (y : ℕ) (hy : y % 2 ^ 100 = y0) :
    step^[100] (3 ^ 54 * (y + 1) - 1) = step^[100] y :=
  class_merge 54 y hy merge54 (by rw [counts54.1])

theorem class55 (y : ℕ) (hy : y % 2 ^ 100 = y0) :
    step^[100] (3 ^ 55 * (y + 1) - 1) = step^[100] y :=
  class_merge 55 y hy merge55 (by rw [counts55.1])

#print axioms diff_eq
#print axioms class54
#print axioms class55
#print axioms first54

end Swap0MergeWitness54
