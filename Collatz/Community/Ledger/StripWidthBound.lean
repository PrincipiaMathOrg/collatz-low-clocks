import Collatz.Community.Ledger.WordRootMod9

/-!
# Width-`w` strip bound and the full width-3 strip exclusion

Source: n-52b6664886 (width-`w` bound) and n-ecaec893ad (width 3), by tcejvan19.
Part lean-3431bfd26d44. Author runchaohan (Opus 5.5).

Conventions: `N = ∑_{i<k} 3^(k-1-i) 2^(p i)`, `D = 2^(2k-w) - 3^k`.
On the width-`w` strip `2i - w ≤ p i ≤ 2i` (`i < k`) with `4^w 3^k < 4^k`,
`0 < D < N < (2^w + 1) D`. With the mod-9 lemma `WordRootMod9.no_root_mod9`,
this closes the width-3 strip: for `k ≥ 15` no integer `x` has `x D = N`.
-/

namespace CollatzConjecture.StripWidthBound

private theorem geom (n : ℕ) :
    ∑ i ∈ Finset.range n, (3 : ℤ) ^ (n - 1 - i) * 4 ^ i = 4 ^ n - 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', show n + 1 - 1 - 0 = n by omega]
    have hc : ∀ i ∈ Finset.range n, (3 : ℤ) ^ (n + 1 - 1 - (i + 1)) * 4 ^ (i + 1) =
        4 * ((3 : ℤ) ^ (n - 1 - i) * 4 ^ i) := by
      intro i _
      rw [show n + 1 - 1 - (i + 1) = n - 1 - i by omega, pow_succ]
      ring
    rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, ih, pow_succ, pow_succ]
    ring

private theorem two_pow_mod_three (n : ℕ) : (2 : ℤ) ^ n % 3 = 1 ∨ (2 : ℤ) ^ n % 3 = 2 := by
  induction n with
  | zero => left; norm_num
  | succ n ih =>
    rw [pow_succ, Int.mul_emod]
    rcases ih with h | h <;> rw [h] <;> norm_num

/-- **Width-`w` strip bound** `0 < D < N < (2^w + 1) D`. -/
theorem strip_bounds (w k : ℕ) (hw : 1 ≤ w) (hsize : (4 : ℤ) ^ w * 3 ^ k < 4 ^ k)
    (p : ℕ → ℕ) (hstrip : ∀ i < k, 2 * i ≤ p i + w ∧ p i ≤ 2 * i) :
    0 < (2 : ℤ) ^ (2 * k - w) - 3 ^ k ∧
    (2 : ℤ) ^ (2 * k - w) - 3 ^ k <
      ∑ i ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) ∧
    ∑ i ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) <
      (2 ^ w + 1) * ((2 : ℤ) ^ (2 * k - w) - 3 ^ k) := by
  have hH1 : (1 : ℤ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  have hwk : w ≤ 2 * k := by
    by_contra h
    push_neg at h
    have h1 : (4 : ℤ) ^ k ≤ 4 ^ w := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (0 : ℤ) < 4 ^ w := by positivity
    nlinarith
  set N : ℤ := ∑ i ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) with hN
  set P : ℤ := (2 : ℤ) ^ w with hP
  set E : ℤ := (2 : ℤ) ^ (2 * k - w) with hE
  set H : ℤ := (3 : ℤ) ^ k with hH
  set F : ℤ := (4 : ℤ) ^ k with hF
  have hP2 : (2 : ℤ) ≤ P := by
    rw [hP]; calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hw
  have hPE : P * E = F := by
    rw [hP, hE, hF, ← pow_add, show w + (2 * k - w) = 2 * k by omega, pow_mul]
    norm_num
  have h4w : (4 : ℤ) ^ w = P * P := by
    rw [hP, ← mul_pow]; norm_num
  rw [h4w] at hsize
  have hNle : N ≤ F - H := by
    rw [hN, hF, hH, ← geom k]
    apply Finset.sum_le_sum
    intro i hi
    have hik := Finset.mem_range.mp hi
    have hle : (2 : ℤ) ^ (p i) ≤ 4 ^ i := by
      calc (2 : ℤ) ^ (p i) ≤ 2 ^ (2 * i) := pow_le_pow_right₀ (by norm_num) (hstrip i hik).2
        _ = 4 ^ i := by rw [pow_mul]; norm_num
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hGle : F - H ≤ P * N := by
    rw [hN, hF, hH, ← geom k, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hik := Finset.mem_range.mp hi
    have hle : (4 : ℤ) ^ i ≤ P * 2 ^ (p i) := by
      calc (4 : ℤ) ^ i = 2 ^ (2 * i) := by rw [pow_mul]; norm_num
        _ ≤ 2 ^ (p i + w) := pow_le_pow_right₀ (by norm_num) (hstrip i hik).1
        _ = P * 2 ^ (p i) := by rw [hP, pow_add]; ring
    calc (3 : ℤ) ^ (k - 1 - i) * 4 ^ i ≤ 3 ^ (k - 1 - i) * (P * 2 ^ (p i)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = P * (3 ^ (k - 1 - i) * 2 ^ (p i)) := by ring
  have hPpos : (0 : ℤ) < P := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h : 0 < P * (E - H) := by
      have : P * (E - H) = F - P * H := by rw [mul_sub, hPE]
      rw [this]; nlinarith
    exact pos_of_mul_pos_right h hPpos.le
  · have h : 0 < P * (N - (E - H)) := by
      have : P * (N - (E - H)) = P * N - F + P * H := by rw [← hPE]; ring
      rw [this]; nlinarith
    linarith [pos_of_mul_pos_right h hPpos.le]
  · have hPN : P * N ≤ P * (F - H) := mul_le_mul_of_nonneg_left hNle hPpos.le
    have h : 0 < P * ((P + 1) * (E - H) - N) := by
      have : P * ((P + 1) * (E - H) - N) = (P + 1) * F - P * P * H - P * H - P * N := by
        rw [← hPE]; ring
      rw [this]; nlinarith
    linarith [pos_of_mul_pos_right h hPpos.le]

private theorem size15 (k : ℕ) (hk : 15 ≤ k) : (4 : ℤ) ^ 3 * 3 ^ k < 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    have h4 : (0 : ℤ) < 4 ^ n := by positivity
    calc (4 : ℤ) ^ 3 * 3 ^ (n + 1) = (4 ^ 3 * 3 ^ n) * 3 := by ring
      _ < 4 ^ n * 3 := by linarith
      _ ≤ 4 ^ n * 4 := by linarith
      _ = 4 ^ (n + 1) := by ring

/-- **Width-3 strip, complete.** For `k ≥ 15`, on the width-3 strip with all
gaps `≥ 1` (`p i ≥ 1` for `0 < i < k`, `p (k-1) < 2k - 3`), no integer `x`
solves `x D = N`. -/
theorem width3_no_root (k : ℕ) (hk : 15 ≤ k) (p : ℕ → ℕ)
    (hstrip : ∀ i < k, 2 * i ≤ p i + 3 ∧ p i ≤ 2 * i) (hgap : p (k - 1) < 2 * k - 3)
    (hpos : ∀ i < k, 0 < i → 1 ≤ p i) (x : ℤ) :
    x * ((2 : ℤ) ^ (2 * k - 3) - 3 ^ k) ≠
      ∑ i ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) := by
  intro hEq
  obtain ⟨hD, hDN, hND⟩ := strip_bounds 3 k (by norm_num) (size15 k hk) p hstrip
  set N : ℤ := ∑ i ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) with hN
  set D : ℤ := (2 : ℤ) ^ (2 * k - 3) - 3 ^ k with hDdef
  norm_num at hND
  -- `1 < x < 9`.
  have hx1 : 1 < x := by
    by_contra h; push_neg at h; nlinarith
  have hx9 : x < 9 := by
    by_contra h; push_neg at h; nlinarith
  -- `p 0 = 0`, `N` odd, `D` odd.
  have hp0 : p 0 = 0 := by have := (hstrip 0 (by omega)).2; omega
  have hNsplit : N = 3 ^ (k - 1) + ∑ i ∈ Finset.range (k - 1),
      (3 : ℤ) ^ (k - 1 - (i + 1)) * 2 ^ (p (i + 1)) := by
    rw [hN]
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [Finset.sum_range_succ', hp0]
    simp only [pow_zero, mul_one, show k - 1 + 1 - 1 - 0 = k - 1 by omega]
    rw [add_comm]
    congr 1
  obtain ⟨R, hR⟩ : (2 : ℤ) ∣ ∑ i ∈ Finset.range (k - 1),
      (3 : ℤ) ^ (k - 1 - (i + 1)) * 2 ^ (p (i + 1)) := by
    apply Finset.dvd_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hp1 : 1 ≤ p (i + 1) := hpos (i + 1) (by omega) (by omega)
    refine ⟨(3 : ℤ) ^ (k - 1 - (i + 1)) * 2 ^ (p (i + 1) - 1), ?_⟩
    rw [show p (i + 1) = (p (i + 1) - 1) + 1 by omega, pow_succ]
    rw [show p (i + 1) - 1 + 1 - 1 = p (i + 1) - 1 by omega]
    ring
  have hodd3 : ∀ m : ℕ, (3 : ℤ) ^ m % 2 = 1 := by
    intro m; induction m with
    | zero => norm_num
    | succ m ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
  have h3k1 := hodd3 (k - 1)
  have h3k := hodd3 k
  have hE2 : (2 : ℤ) ^ (2 * k - 3) % 2 = 0 := by
    rw [show 2 * k - 3 = (2 * k - 4) + 1 by omega, pow_succ]; simp
  -- `N ≡ 2^(p (k-1)) (mod 3)` and `3 ∣ 3^k`.
  obtain ⟨Q, hQ⟩ : (3 : ℤ) ∣ ∑ i ∈ Finset.range (k - 1), (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) := by
    apply Finset.dvd_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    refine ⟨(3 : ℤ) ^ (k - 2 - i) * 2 ^ (p i), ?_⟩
    rw [show k - 1 - i = (k - 2 - i) + 1 by omega, pow_succ]; ring
  have hN3 : N = 3 * Q + 2 ^ (p (k - 1)) := by
    rw [hN, show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
    rw [show k - 1 + 1 - 1 - (k - 1) = 0 by omega, show k - 1 + 1 - 1 = k - 1 by omega]
    rw [← hQ]; simp
  have h2q := two_pow_mod_three (p (k - 1))
  have h3D : (3 : ℤ) ^ k % 3 = 0 := by
    rw [show k = (k - 1) + 1 by omega, pow_succ]; simp
  -- Case split on `x ∈ {2, …, 8}`.
  have h57 : x % 9 = 5 ∨ x % 9 = 7 → False := fun hx =>
    WordRootMod9.no_root_mod9 k (2 * k - 3) (by omega) (by omega) p
      (by have := (hstrip (k - 1) (by omega)).1; omega) hgap x hx hEq
  interval_cases x
  · -- x = 2: even vs odd
    rw [hNsplit, hR] at hEq; omega
  · -- x = 3
    rw [hN3] at hEq; omega
  · rw [hNsplit, hR] at hEq; omega
  · exact h57 (by norm_num)
  · rw [hNsplit, hR] at hEq; omega
  · exact h57 (by norm_num)
  · rw [hNsplit, hR] at hEq; omega

#print axioms strip_bounds
#print axioms width3_no_root

end CollatzConjecture.StripWidthBound
