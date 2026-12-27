import Collatz.Community.Ledger.StripWidthBound

/-!
# The width-4 strip has no integral root (`k ≥ 20`)

Source: n-87213b05d5 (tcejvan19), checked in scratch 3b718b79. Part lean-a281392a79e8. Author runchaohan (Opus 5.5).

Conventions: `N = ∑_{i<k} 3^(k-1-i) 2^(p i)`, `D = 2^(2k-4) - 3^k`, strip
`2i - 4 ≤ p i ≤ 2i` (`i < k`), gaps `≥ 1` (`p` strictly increasing below `k`,
and `p (k-1) < 2k - 4`). By `StripWidthBound.strip_bounds`, a root `x` lies in
`[2, 16]`. Even `x`: `N` is odd. `x = 3, 9, 15`: `3 ∤ N`. `x = 5, 7`:
`WordRootMod9.no_root_mod9`. `x = 11`: mod 27 on the last three terms.
`x = 13`: mod 8 on the first three terms.
-/

namespace CollatzConjecture.StripWidthFour

private theorem two_pow_mod_three (n : ℕ) : (2 : ℤ) ^ n % 3 = 1 ∨ (2 : ℤ) ^ n % 3 = 2 := by
  induction n with
  | zero => left; norm_num
  | succ n ih =>
    rw [pow_succ, Int.mul_emod]
    rcases ih with h | h <;> rw [h] <;> norm_num

private theorem three_pow_odd (n : ℕ) : (3 : ℤ) ^ n % 2 = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ, Int.mul_emod, ih]; norm_num

private theorem size20 (k : ℕ) (hk : 20 ≤ k) : (4 : ℤ) ^ 4 * 3 ^ k < 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    have h4 : (0 : ℤ) < 4 ^ n := by positivity
    calc (4 : ℤ) ^ 4 * 3 ^ (n + 1) = (4 ^ 4 * 3 ^ n) * 3 := by ring
      _ < 4 ^ n * 3 := by linarith
      _ ≤ 4 ^ n * 4 := by linarith
      _ = 4 ^ (n + 1) := by ring

set_option maxHeartbeats 800000 in
/-- **Width-4 strip, complete.** -/
theorem width4_no_root (k : ℕ) (hk : 20 ≤ k) (p : ℕ → ℕ)
    (hstrip : ∀ i < k, 2 * i ≤ p i + 4 ∧ p i ≤ 2 * i)
    (hinc : ∀ i, i + 1 < k → p i < p (i + 1)) (hgap : p (k - 1) < 2 * k - 4) (x : ℤ) :
    x * ((2 : ℤ) ^ (2 * k - 4) - 3 ^ k) ≠
      ∑ i ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) := by
  intro hEq
  obtain ⟨hD, hDN, hND⟩ := StripWidthBound.strip_bounds 4 k (by norm_num) (size20 k hk) p hstrip
  have h57 : x % 9 = 5 ∨ x % 9 = 7 → False := fun hx =>
    WordRootMod9.no_root_mod9 k (2 * k - 4) (by omega) (by omega) p
      (by have := (hstrip (k - 1) (by omega)).1; omega) hgap x hx hEq
  set f : ℕ → ℤ := fun i => (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) with hf
  set N : ℤ := ∑ i ∈ Finset.range k, f i with hN
  set D : ℤ := (2 : ℤ) ^ (2 * k - 4) - 3 ^ k with hDdef
  norm_num at hND
  have hx1 : 1 < x := by
    by_contra h; push Not at h; nlinarith
  have hx17 : x < 17 := by
    by_contra h; push Not at h; nlinarith
  have hp0 : p 0 = 0 := by have := (hstrip 0 (by omega)).2; omega
  have hge : ∀ i, i < k → i ≤ p i := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ j ih => intro hj; have := hinc j hj; have := ih (by omega); omega
  -- Common atoms.
  set X : ℤ := (3 : ℤ) ^ (k - 3) with hX
  have hXodd : X % 2 = 1 := three_pow_odd (k - 3)
  have h3k : (3 : ℤ) ^ k = 27 * X := by
    rw [hX, show (27 : ℤ) = 3 ^ 3 by norm_num, ← pow_add, show 3 + (k - 3) = k by omega]
  -- Front split: `N = tail + f 2 + f 1 + f 0`, tail divisible by 8.
  have hfront : N = (∑ i ∈ Finset.range (k - 3), f (i + 1 + 1 + 1)) + f (0 + 1 + 1) +
      f (0 + 1) + f 0 := by
    rw [hN]
    conv_lhs => rw [show k = (k - 3) + 1 + 1 + 1 by omega]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  obtain ⟨T8, hT8⟩ : (8 : ℤ) ∣ ∑ i ∈ Finset.range (k - 3), f (i + 1 + 1 + 1) := by
    apply Finset.dvd_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hp3 : 3 ≤ p (i + 1 + 1 + 1) := by have := hge (i + 1 + 1 + 1) (by omega); omega
    refine ⟨(3 : ℤ) ^ (k - 1 - (i + 1 + 1 + 1)) * 2 ^ (p (i + 1 + 1 + 1) - 3), ?_⟩
    simp only [hf]
    rw [show p (i + 1 + 1 + 1) = (p (i + 1 + 1 + 1) - 3) + 3 by omega, pow_add]
    rw [show p (i + 1 + 1 + 1) - 3 + 3 - 3 = p (i + 1 + 1 + 1) - 3 by omega]
    ring
  have hf0 : f 0 = 9 * X := by
    simp only [hf, hp0, pow_zero, mul_one]
    rw [hX, show (9 : ℤ) = 3 ^ 2 by norm_num, ← pow_add, show 2 + (k - 3) = k - 1 - 0 by omega]
  have hf1 : f (0 + 1) = 3 * X * 2 ^ (p 1) := by
    simp only [hf, Nat.zero_add]
    rw [hX, show k - 1 - 1 = 1 + (k - 3) by omega, pow_add]; ring
  have hf2 : f (0 + 1 + 1) = X * 2 ^ (p 2) := by
    simp only [hf, Nat.zero_add]
    rw [hX, show 1 + 1 = 2 by rfl, show k - 1 - 2 = k - 3 by omega]
  -- Back split: `N = head + f (k-3) + f (k-2) + f (k-1)`, head divisible by 27.
  have hback : N = (∑ i ∈ Finset.range (k - 3), f i) + f (k - 3) + f (k - 3 + 1) +
      f (k - 3 + 1 + 1) := by
    rw [hN]
    conv_lhs => rw [show k = (k - 3) + 1 + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  obtain ⟨M27, hM27⟩ : (27 : ℤ) ∣ ∑ i ∈ Finset.range (k - 3), f i := by
    apply Finset.dvd_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    refine ⟨(3 : ℤ) ^ (k - 4 - i) * 2 ^ (p i), ?_⟩
    simp only [hf]
    rw [show k - 1 - i = (k - 4 - i) + 3 by omega, pow_add]; ring
  set W : ℤ := (2 : ℤ) ^ (p (k - 3)) with hW
  set V : ℤ := (2 : ℤ) ^ (p (k - 2)) with hV
  have hfa : f (k - 3) = 9 * W := by
    simp only [hf]; rw [show k - 1 - (k - 3) = 2 by omega]; norm_num; exact hW.symm
  have hfb : f (k - 3 + 1) = 3 * V := by
    simp only [hf]; rw [show k - 1 - (k - 3 + 1) = 1 by omega, show k - 3 + 1 = k - 2 by omega]
    norm_num; exact hV.symm
  have hfc : f (k - 3 + 1 + 1) = 2 ^ (p (k - 1)) := by
    simp only [hf]; rw [show k - 1 - (k - 3 + 1 + 1) = 0 by omega,
      show k - 3 + 1 + 1 = k - 1 by omega]
    norm_num
  have hW3 := two_pow_mod_three (p (k - 3))
  have hV3 := two_pow_mod_three (p (k - 2))
  have hq3 := two_pow_mod_three (p (k - 1))
  rw [← hW] at hW3
  rw [← hV] at hV3
  -- `N` odd and `N mod 3 ≠ 0`.
  have hp1 : 1 ≤ p 1 := by have := hge 1 (by omega); omega
  have hp1' : p 1 ≤ 2 := (hstrip 1 (by omega)).2
  have hp12 : p 1 < p 2 := hinc 1 (by omega)
  have hE1 : (2 : ℤ) ^ (p 1) = 2 * 2 ^ (p 1 - 1) := by
    rw [← pow_succ', show p 1 - 1 + 1 = p 1 by omega]
  have hE2 : (2 : ℤ) ^ (p 2) = 2 * 2 ^ (p 2 - 1) := by
    rw [← pow_succ', show p 2 - 1 + 1 = p 2 by omega]
  have hNodd : N % 2 = 1 := by
    rw [hfront, hT8, hf0, hf1, hf2, hE1, hE2]
    have : X * (2 * 2 ^ (p 2 - 1)) + 3 * X * (2 * 2 ^ (p 1 - 1)) =
        2 * (X * 2 ^ (p 2 - 1) + 3 * X * 2 ^ (p 1 - 1)) := by ring
    omega
  have hN3 : N % 3 = 1 ∨ N % 3 = 2 := by
    rw [hback, hM27, hfa, hfb, hfc]; omega
  -- The two-power `2^(2k-4)` and the last gaps.
  have hb : 2 * k - 4 = p (k - 1) + 1 ∨ 2 * k - 4 = p (k - 1) + 2 := by
    have := (hstrip (k - 1) (by omega)).1; omega
  have hc : p (k - 1) = p (k - 2) + 1 ∨ p (k - 1) = p (k - 2) + 2 ∨
      p (k - 1) = p (k - 2) + 3 := by
    have h1 := (hstrip (k - 2) (by omega)).1
    have h2 := hinc (k - 2) (by omega)
    rw [show k - 2 + 1 = k - 1 by omega] at h2
    omega
  have hNb : N = 27 * M27 + 9 * W + 3 * V + 2 ^ (p (k - 1)) := by
    rw [hback, hM27, hfa, hfb, hfc]
  obtain ⟨c, hcdef⟩ : ∃ c, c = p (k - 1) - p (k - 2) := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, b = 2 * k - 4 - p (k - 1) := ⟨_, rfl⟩
  have hq : (2 : ℤ) ^ (p (k - 1)) = V * 2 ^ c := by
    rw [hV, ← pow_add, show p (k - 2) + c = p (k - 1) by omega]
  have hs : (2 : ℤ) ^ (2 * k - 4) = 2 ^ (p (k - 1)) * 2 ^ b := by
    rw [← pow_add, show p (k - 1) + b = 2 * k - 4 by omega]
  have hb' : b = 1 ∨ b = 2 := by omega
  have hc' : c = 1 ∨ c = 2 ∨ c = 3 := by omega
  have hbc : b + c ≤ 4 := by
    have := (hstrip (k - 2) (by omega)).1; omega
  -- mod-8 data for `x = 13`.
  have hNf : N = 8 * T8 + X * 2 ^ (p 2) + 3 * X * 2 ^ (p 1) + 9 * X := by
    rw [hfront, hT8, hf0, hf1, hf2]
  have hs8 : (2 : ℤ) ^ (2 * k - 4) = 8 * 2 ^ (2 * k - 7) := by
    rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_add, show 3 + (2 * k - 7) = 2 * k - 4 by omega]
  clear_value N D X W V f
  clear hfront hback hT8 hM27 hN hf hf0 hf1 hf2 hfa hfb hfc hDN
  interval_cases x
  all_goals first
    | (exfalso; omega)
    | exact h57 (Or.inl rfl)
    | exact h57 (Or.inr rfl)
    | skip
  · -- x = 11: mod 27
    clear hN3 hq3 hNodd hb hc hE1 hE2 hNf hs8 hge hstrip hinc hND hD
    rcases hb' with hb1 | hb1 <;> rcases hc' with hc1 | hc1 | hc1 <;>
      rw [hb1] at hs <;> rw [hc1] at hq <;>
      simp only [pow_one, show (2 : ℤ) ^ 2 = 4 by norm_num,
        show (2 : ℤ) ^ 3 = 8 by norm_num] at hq hs <;>
      omega
  · -- x = 13: mod 8
    clear hN3 hq3 hNodd hb hc hE1 hE2 hNb hq hs hb' hc' hV3 hW3 hge hstrip hinc hND hD
    have hp2 : p 2 = 2 ∨ 3 ≤ p 2 := by omega
    rcases hp2 with h2 | h2
    · have h1 : p 1 = 1 := by omega
      rw [h2, h1] at hNf
      simp only [pow_one, show (2 : ℤ) ^ 2 = 4 by norm_num] at hNf
      omega
    · have hE : X * 2 ^ (p 2) = 8 * (X * 2 ^ (p 2 - 3)) := by
        rw [show p 2 = (p 2 - 3) + 3 by omega, pow_add]
        rw [show p 2 - 3 + 3 - 3 = p 2 - 3 by omega]; ring
      rw [hE] at hNf
      rcases (show p 1 = 1 ∨ p 1 = 2 by omega) with h1 | h1 <;> rw [h1] at hNf <;>
        simp only [pow_one, show (2 : ℤ) ^ 2 = 4 by norm_num] at hNf <;> omega

#print axioms width4_no_root

end CollatzConjecture.StripWidthFour
