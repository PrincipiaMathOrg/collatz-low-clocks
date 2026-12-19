import Collatz.Community.Ledger.StripWidthBound

/-!
# Root constraints on the width-`w` strip

Source: part lean-8f24675d2d05 (asked by tcejvan19). Author runchaohan (Opus 5.5). Scratch check abaffbb5.

With `N = ∑_{i<k} 3^(k-1-i) 2^(p i)` and `D = 2^(2k-w) - 3^k`, on the
width-`w` strip with `4^w 3^k < 4^k` and gaps `≥ 1`, an integer root of
`x D = N` satisfies `2 ≤ x ≤ 2^w`, `x` odd and `3 ∤ x`. Hence parity and
mod 3 exclude every root for `w = 1` (`k ≥ 5`) and `w = 2` (`k ≥ 10`).
For `w ≥ 3`, `x = 5` passes both tests (no root is claimed).
-/

namespace CollatzConjecture.StripWidthRoot

/-- **Root constraints** on the width-`w` strip. -/
theorem root_constraints (w k : ℕ) (hw : 1 ≤ w) (hsize : (4 : ℤ) ^ w * 3 ^ k < 4 ^ k)
    (p : ℕ → ℕ) (hstrip : ∀ i < k, 2 * i ≤ p i + w ∧ p i ≤ 2 * i)
    (hpos : ∀ i < k, 0 < i → 1 ≤ p i) (x : ℤ)
    (hEq : x * ((2 : ℤ) ^ (2 * k - w) - 3 ^ k) =
      ∑ i ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i)) :
    2 ≤ x ∧ x ≤ 2 ^ w ∧ x % 2 = 1 ∧ x % 3 ≠ 0 := by
  obtain ⟨hD, hDN, hND⟩ := StripWidthBound.strip_bounds w k hw hsize p hstrip
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst hk0
    have : (1 : ℤ) ≤ 4 ^ w := one_le_pow₀ (by norm_num)
    simp at hsize
    linarith
  have hp0 : p 0 = 0 := by have := (hstrip 0 (by omega)).2; omega
  set f : ℕ → ℤ := fun i => (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) with hf
  set N : ℤ := ∑ i ∈ Finset.range k, f i with hN
  set D : ℤ := (2 : ℤ) ^ (2 * k - w) - 3 ^ k with hDdef
  set P : ℤ := (2 : ℤ) ^ w with hP
  -- Size.
  have hx1 : 1 < x := by
    by_contra h; push Not at h; nlinarith
  have hxw : x < P + 1 := by
    by_contra h; push Not at h; nlinarith
  -- `N` is odd.
  have hfront : N = (∑ i ∈ Finset.range (k - 1), f (i + 1)) + f 0 := by
    rw [hN]
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [Finset.sum_range_succ']
  obtain ⟨R, hR⟩ : (2 : ℤ) ∣ ∑ i ∈ Finset.range (k - 1), f (i + 1) := by
    apply Finset.dvd_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hp1 : 1 ≤ p (i + 1) := hpos (i + 1) (by omega) (by omega)
    refine ⟨(3 : ℤ) ^ (k - 1 - (i + 1)) * 2 ^ (p (i + 1) - 1), ?_⟩
    simp only [hf]
    rw [show p (i + 1) = (p (i + 1) - 1) + 1 by omega, pow_succ]
    rw [show p (i + 1) - 1 + 1 - 1 = p (i + 1) - 1 by omega]
    ring
  have hodd3 : ∀ m : ℕ, (3 : ℤ) ^ m % 2 = 1 := by
    intro m; induction m with
    | zero => norm_num
    | succ m ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
  have hf0 : f 0 = 3 ^ (k - 1 - 0) := by simp only [hf, hp0, pow_zero, mul_one]
  have hNodd : N % 2 = 1 := by
    have h3 := hodd3 (k - 1 - 0)
    rw [hfront, hR, hf0]; omega
  -- `N ≢ 0 (mod 3)`.
  have hback : N = (∑ i ∈ Finset.range (k - 1), f i) + f (k - 1) := by
    rw [hN]
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [Finset.sum_range_succ]
  obtain ⟨Q, hQ⟩ : (3 : ℤ) ∣ ∑ i ∈ Finset.range (k - 1), f i := by
    apply Finset.dvd_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    refine ⟨(3 : ℤ) ^ (k - 2 - i) * 2 ^ (p i), ?_⟩
    simp only [hf]
    rw [show k - 1 - i = (k - 2 - i) + 1 by omega, pow_succ]; ring
  have hfk : f (k - 1) = 2 ^ (p (k - 1)) := by
    simp only [hf]; rw [show k - 1 - (k - 1) = 0 by omega]; simp
  have h2q : (2 : ℤ) ^ (p (k - 1)) % 3 = 1 ∨ (2 : ℤ) ^ (p (k - 1)) % 3 = 2 := by
    generalize p (k - 1) = m
    induction m with
    | zero => left; norm_num
    | succ n ih => rw [pow_succ, Int.mul_emod]; rcases ih with h | h <;> rw [h] <;> norm_num
  have hN3 : N % 3 = 1 ∨ N % 3 = 2 := by
    rw [hback, hQ, hfk]; omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · by_contra h
    have h0 : x % 2 = 0 := by omega
    have : (x * D) % 2 = 0 := by rw [Int.mul_emod, h0]; simp
    rw [hEq] at this; omega
  · intro h0
    have : (x * D) % 3 = 0 := by rw [Int.mul_emod, h0]; simp
    rw [hEq] at this; omega

private theorem size10 (k : ℕ) (hk : 10 ≤ k) : (4 : ℤ) ^ 2 * 3 ^ k < 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    have h4 : (0 : ℤ) < 4 ^ n := by positivity
    calc (4 : ℤ) ^ 2 * 3 ^ (n + 1) = (4 ^ 2 * 3 ^ n) * 3 := by ring
      _ < 4 ^ n * 3 := by linarith
      _ ≤ 4 ^ n * 4 := by linarith
      _ = 4 ^ (n + 1) := by ring

/-- **Width 2 is excluded by parity and mod 3** (`k ≥ 10`). -/
theorem width2_no_root (k : ℕ) (hk : 10 ≤ k) (p : ℕ → ℕ)
    (hstrip : ∀ i < k, 2 * i ≤ p i + 2 ∧ p i ≤ 2 * i)
    (hpos : ∀ i < k, 0 < i → 1 ≤ p i) (x : ℤ) :
    x * ((2 : ℤ) ^ (2 * k - 2) - 3 ^ k) ≠
      ∑ i ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) := by
  intro hEq
  obtain ⟨h1, h2, h3, h4⟩ :=
    root_constraints 2 k (by norm_num) (size10 k hk) p hstrip hpos x hEq
  norm_num at h2
  omega

#print axioms root_constraints
#print axioms width2_no_root

end CollatzConjecture.StripWidthRoot
