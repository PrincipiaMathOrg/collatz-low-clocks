import Mathlib

namespace CollatzConjecture.StripWordNoRoot

/-- A 1-strip exponent sequence (`2 * i - 1 ≤ p i ≤ 2 * i` for `i ≤ k`,
`p k = 2 * k - 1`, `k ≥ 5`) has no integral root: for no integer `x` does
`x * (2 ^ (2 * k - 1) - 3 ^ k)` equal the word numerator sum. -/
theorem strip_no_root (k : ℕ) (hk : 5 ≤ k) (p : ℕ → ℕ)
    (hstrip : ∀ i ≤ k, 2 * i ≤ p i + 1 ∧ p i ≤ 2 * i)
    (hkp : p k = 2 * k - 1) (x : ℤ) :
    x * ((2 : ℤ) ^ (2 * k - 1) - 3 ^ k)
      ≠ ∑ i ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) := by
  set D : ℤ := (2 : ℤ) ^ (2 * k - 1) - 3 ^ k with hDdef
  set N : ℤ := ∑ i ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) with hNdef
  -- Key size fact: `4 * 3 ^ n < 4 ^ n` for `n ≥ 5`, by induction from `n = 5`.
  have h34 : ∀ n : ℕ, 5 ≤ n → (3 : ℤ) ^ n * 4 < 4 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
        have hpos : (0 : ℤ) ≤ 4 ^ n := pow_nonneg (by norm_num) n
        calc (3 : ℤ) ^ (n + 1) * 4 = ((3 : ℤ) ^ n * 4) * 3 := by ring
          _ < 4 ^ n * 3 := mul_lt_mul_of_pos_right ih (by norm_num)
          _ ≤ 4 ^ n * 4 := mul_le_mul_of_nonneg_left (by norm_num) hpos
          _ = (4 : ℤ) ^ (n + 1) := by ring
  have h34k : (3 : ℤ) ^ k * 4 < 4 ^ k := h34 k hk
  -- `2 ^ (2 * k - 1) * 2 = 4 ^ k`.
  have hA : (2 : ℤ) ^ (2 * k - 1) * 2 = 4 ^ k := by
    rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega, pow_mul]
    norm_num
  have h2D : 2 * D = 4 ^ k - 2 * 3 ^ k := by rw [hDdef]; linarith [hA]
  have h3pos : (0 : ℤ) < 3 ^ k := pow_pos (by norm_num) k
  have hDpos : (0 : ℤ) < D := by linarith [h2D, h34k, h3pos]
  -- Geometric identity: `∑ i < n, 3 ^ (n - 1 - i) * 4 ^ i = 4 ^ n - 3 ^ n`.
  have hG : ∀ n : ℕ, ∑ i ∈ Finset.range n, (3 : ℤ) ^ (n - 1 - i) * 4 ^ i
      = 4 ^ n - 3 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        calc ∑ i ∈ Finset.range (n + 1), (3 : ℤ) ^ (n + 1 - 1 - i) * 4 ^ i
            = (∑ i ∈ Finset.range n, (3 : ℤ) ^ (n + 1 - 1 - (i + 1)) * 4 ^ (i + 1))
              + (3 : ℤ) ^ (n + 1 - 1 - 0) * 4 ^ 0 := Finset.sum_range_succ' (fun i => (3 : ℤ) ^ (n + 1 - 1 - i) * 4 ^ i) n
          _ = (∑ i ∈ Finset.range n, 4 * ((3 : ℤ) ^ (n - 1 - i) * 4 ^ i))
              + (3 : ℤ) ^ n := by
              congr 1
              · apply Finset.sum_congr rfl
                intro i hi
                have hi' : i < n := Finset.mem_range.mp hi
                rw [show n + 1 - 1 - (i + 1) = n - 1 - i by omega, pow_succ']
                ring
              · rw [show n + 1 - 1 - 0 = n by omega]; simp
          _ = 4 * (∑ i ∈ Finset.range n, (3 : ℤ) ^ (n - 1 - i) * 4 ^ i) + (3 : ℤ) ^ n := by
              rw [Finset.mul_sum]
          _ = 4 * (4 ^ n - 3 ^ n) + (3 : ℤ) ^ n := by rw [ih]
          _ = (4 : ℤ) ^ (n + 1) - 3 ^ (n + 1) := by
              rw [pow_succ (4 : ℤ) n, pow_succ (3 : ℤ) n]; ring
  -- The strip forces `p 0 = 0`.
  have hp0 : p 0 = 0 := by
    have h := (hstrip 0 (by omega)).2
    omega
  -- Upper bound: `N ≤ ∑ 3 ^ (k - 1 - i) * 4 ^ i`, termwise from `p i ≤ 2 * i`.
  have hNle : N ≤ ∑ i ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - i) * 4 ^ i := by
    rw [hNdef]
    apply Finset.sum_le_sum
    intro i hi
    have hik : i ≤ k := le_of_lt (Finset.mem_range.mp hi)
    have hpi : p i ≤ 2 * i := (hstrip i hik).2
    have hle : (2 : ℤ) ^ (p i) ≤ 4 ^ i := by
      calc (2 : ℤ) ^ (p i) ≤ 2 ^ (2 * i) := pow_le_pow_right₀ (by norm_num) hpi
        _ = 4 ^ i := by rw [pow_mul]; norm_num
    exact mul_le_mul_of_nonneg_left hle (pow_nonneg (by norm_num) _)
  -- Lower bound: `∑ 3 ^ (k - 1 - i) * 4 ^ i ≤ 2 * N`, termwise from `4 ^ i ≤ 2 * 2 ^ (p i)`.
  have hGlow : (∑ i ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - i) * 4 ^ i) ≤ 2 * N := by
    rw [hNdef, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hik : i ≤ k := le_of_lt (Finset.mem_range.mp hi)
    have hnn : (0 : ℤ) ≤ 3 ^ (k - 1 - i) := pow_nonneg (by norm_num) _
    have h4le : (4 : ℤ) ^ i ≤ 2 * 2 ^ (p i) := by
      rcases Nat.eq_zero_or_pos i with rfl | hposi
      · rw [hp0]; norm_num
      · have hpge : 2 * i - 1 ≤ p i := by
          have h := (hstrip i hik).1
          omega
        have heq : (4 : ℤ) ^ i = 2 ^ (2 * i - 1) * 2 := by
          rw [← pow_succ, show 2 * i - 1 + 1 = 2 * i by omega, pow_mul]
          norm_num
        calc (4 : ℤ) ^ i = 2 ^ (2 * i - 1) * 2 := heq
          _ ≤ 2 ^ (p i) * 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hpge) (by norm_num)
          _ = 2 * 2 ^ (p i) := by ring
    calc (3 : ℤ) ^ (k - 1 - i) * 4 ^ i ≤ 3 ^ (k - 1 - i) * (2 * 2 ^ (p i)) :=
          mul_le_mul_of_nonneg_left h4le hnn
      _ = 2 * ((3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i)) := by ring
  -- Hence `D < N < 3 * D`.
  have hDN : D < N := by linarith [hGlow, hG k, h2D, h3pos]
  have hN3D : N < 3 * D := by linarith [hNle, hG k, h2D, h34k]
  -- Split off the `i = 0` term of `N` for parity.
  have hNsplit : N = (3 : ℤ) ^ (k - 1)
      + ∑ i ∈ Finset.range (k - 1), (3 : ℤ) ^ (k - 1 - (i + 1)) * 2 ^ (p (i + 1)) := by
    rw [hNdef]
    have h := Finset.sum_range_succ'
      (f := fun i => (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i)) (n := k - 1)
    rw [show k - 1 + 1 = k by omega] at h
    rw [h]
    rw [show (3 : ℤ) ^ (k - 1 - 0) * 2 ^ (p 0) = (3 : ℤ) ^ (k - 1) by simp [hp0]]
    exact add_comm _ _
  -- Every remaining summand of `N` is even.
  have htermEven : ∀ i : ℕ, i < k - 1
      → Even ((3 : ℤ) ^ (k - 1 - (i + 1)) * 2 ^ (p (i + 1))) := by
    intro i hi
    have hp1 : 1 ≤ p (i + 1) := by
      have h := (hstrip (i + 1) (by omega)).1
      omega
    obtain ⟨t, ht⟩ : ∃ t : ℕ, p (i + 1) = t + 1 := ⟨p (i + 1) - 1, by omega⟩
    rw [ht, pow_succ']
    exact ⟨(3 : ℤ) ^ (k - 1 - (i + 1)) * 2 ^ t, by ring⟩
  have hev : Even (∑ i ∈ Finset.range (k - 1),
      (3 : ℤ) ^ (k - 1 - (i + 1)) * 2 ^ (p (i + 1))) := by
    have haux : ∀ m : ℕ, m ≤ k - 1
        → Even (∑ i ∈ Finset.range m, (3 : ℤ) ^ (k - 1 - (i + 1)) * 2 ^ (p (i + 1))) := by
      intro m
      induction m with
      | zero =>
          intro _
          simp only [Finset.sum_range_zero]
          exact ⟨0, by ring⟩
      | succ m ih =>
          intro hm
          rw [Finset.sum_range_succ]
          exact (ih (by omega)).add (htermEven m (by omega))
    exact haux (k - 1) le_rfl
  -- So `N` is odd.
  have hodd3pow : ∀ m : ℕ, Odd ((3 : ℤ) ^ m) := by
    intro m
    induction m with
    | zero => exact ⟨0, by norm_num⟩
    | succ m ih =>
        obtain ⟨a, ha⟩ := ih
        exact ⟨3 * a + 1, by rw [pow_succ', ha]; ring⟩
  have hNodd : Odd N := by
    have h3odd : Odd ((3 : ℤ) ^ (k - 1)) := hodd3pow (k - 1)
    obtain ⟨a, ha⟩ := h3odd
    obtain ⟨b, hb⟩ := hev
    exact ⟨a + b, by rw [hNsplit, ha, hb]; ring⟩
  -- And `D` is odd.
  have hDodd : Odd D := by
    have hEven2 : Even ((2 : ℤ) ^ (2 * k - 1)) := by
      refine ⟨(2 : ℤ) ^ (2 * k - 2), ?_⟩
      rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, pow_succ']
      ring
    have h3odd : Odd ((3 : ℤ) ^ k) := hodd3pow k
    obtain ⟨w, hw⟩ := hEven2
    obtain ⟨v, hv⟩ := h3odd
    exact ⟨w - v - 1, by rw [hDdef, hw, hv]; ring⟩
  -- A root equation would force `1 < x < 3`, hence `x = 2`, contradicting parity.
  intro hEq
  have hx1 : (1 : ℤ) < x := by
    by_contra hcon
    push_neg at hcon
    have hle : x * D ≤ 1 * D := mul_le_mul_of_nonneg_right hcon (le_of_lt hDpos)
    rw [hEq] at hle
    linarith [hDN, hle]
  have hx3 : x < 3 := by
    by_contra hcon
    push_neg at hcon
    have hle : (3 : ℤ) * D ≤ x * D := mul_le_mul_of_nonneg_right hcon (le_of_lt hDpos)
    rw [hEq] at hle
    linarith [hN3D, hle]
  have hx2 : x = 2 := by omega
  rw [hx2] at hEq
  obtain ⟨a, ha⟩ := hNodd
  obtain ⟨b, hb⟩ := hDodd
  omega

end CollatzConjecture.StripWordNoRoot
