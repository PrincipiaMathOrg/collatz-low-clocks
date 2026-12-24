import Mathlib

namespace SiblingSmallP

/-- Gap bound: for `a ≥ 3`, `|3^a - 2^t| ≥ 5`. The difference is odd
(for `t ≥ 1`), is not `±3` (mod `3`), and is not `±1` (mod `4` forces
`a` even, then `(3^k-1)(3^k+1)` is a power of two with both factors
divisible by `4`, impossible since they differ by `2`). -/
theorem gap_ge_five {a t : ℕ} (ha : 3 ≤ a) :
    5 ≤ |(3 : ℤ) ^ a - 2 ^ t| := by
  have h3a : (27 : ℤ) ≤ 3 ^ a := by
    calc (27 : ℤ) = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ a := by
          apply pow_le_pow_right₀ (by norm_num) ha
  by_contra hlt
  push_neg at hlt
  have hD : (3 : ℤ) ^ a - 2 ^ t = -4 ∨ (3 : ℤ) ^ a - 2 ^ t = -3 ∨
      (3 : ℤ) ^ a - 2 ^ t = -2 ∨ (3 : ℤ) ^ a - 2 ^ t = -1 ∨
      (3 : ℤ) ^ a - 2 ^ t = 0 ∨ (3 : ℤ) ^ a - 2 ^ t = 1 ∨
      (3 : ℤ) ^ a - 2 ^ t = 2 ∨ (3 : ℤ) ^ a - 2 ^ t = 3 ∨
      (3 : ℤ) ^ a - 2 ^ t = 4 := by
    have := abs_lt.mp hlt
    omega
  -- `2^t` is never divisible by `3`.
  have hndvd : ¬ (3 : ℤ) ∣ 2 ^ t := by
    intro hdvd
    have h3 : (3 : ℕ) ∣ 2 ^ t := by
      have := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd)
      exact this
    have := (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 3) h3)
    norm_num at this
  -- Factor step for `±1` with `a` even, `a ≥ 4`.
  have hfactor : ∀ k : ℕ, 2 ≤ k → (3 : ℕ) ^ (2 * k) - 1 ≠ 2 ^ t ∧
      (3 : ℕ) ^ (2 * k) + 1 ≠ 2 ^ t := by
    intro k hk
    constructor <;> intro heq
    · -- (3^k - 1)(3^k + 1) = 2^t
      have hprod : (3 ^ k - 1) * (3 ^ k + 1) = 2 ^ t := by
        have h1 : (3 : ℕ) ^ (2 * k) = (3 ^ k) ^ 2 := by
          rw [mul_comm 2 k, pow_mul]
        obtain ⟨y, hy⟩ : ∃ y, 3 ^ k = y + 1 :=
          ⟨3 ^ k - 1, by have := Nat.one_le_pow k 3 (show 0 < 3 by norm_num); omega⟩
        have hy8 : 8 ≤ y := by
          have h9 : (9 : ℕ) ≤ 3 ^ k := by
            calc (9 : ℕ) = 3 ^ 2 := by norm_num
              _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
          omega
        obtain ⟨z, rfl⟩ : ∃ z, y = z + 8 := ⟨y - 8, by omega⟩
        rw [hy] at h1 ⊢
        rw [h1] at heq
        have hge : 1 ≤ (z + 8 + 1) ^ 2 := Nat.one_le_pow _ _ (by norm_num)
        zify [hge] at heq ⊢
        push_cast at heq ⊢
        nlinarith [heq]
      have hdvd : (3 ^ k - 1) ∣ 2 ^ t := ⟨3 ^ k + 1, hprod.symm⟩
      obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 2)).mp hdvd
      have hu8 : 8 ≤ 3 ^ k - 1 := by
        have : (9 : ℕ) ≤ 3 ^ k := by
          calc (9 : ℕ) = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        omega
      have hi3 : 3 ≤ i := by
        by_contra hi'
        push_neg at hi'
        interval_cases i <;> norm_num at hi <;> omega
      have hdvd2 : (3 ^ k + 1) ∣ 2 ^ t := ⟨3 ^ k - 1, by rw [mul_comm]; exact hprod.symm⟩
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 2)).mp hdvd2
      have hj3 : 3 ≤ j := by
        by_contra hj'
        push_neg at hj'
        have h9 : (9 : ℕ) ≤ 3 ^ k := by
          calc (9 : ℕ) = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        interval_cases j <;> norm_num at hj <;> omega
      have h4u : (4 : ℕ) ∣ 3 ^ k - 1 := by
        rw [hi]; exact ⟨2 ^ (i - 2), by
          show 2 ^ i = 4 * 2 ^ (i - 2)
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega⟩
      have h4v : (4 : ℕ) ∣ 3 ^ k + 1 := by
        rw [hj]; exact ⟨2 ^ (j - 2), by
          show 2 ^ j = 4 * 2 ^ (j - 2)
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega⟩
      obtain ⟨u, hu⟩ := h4u
      obtain ⟨v, hv⟩ := h4v
      have h9 : (9 : ℕ) ≤ 3 ^ k := by
        calc (9 : ℕ) = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    · -- 3^(2k) + 1 = 2^t, but LHS ≡ 2 [MOD 4] for k ≥ 1? 3^(2k)=9^k≡1, +1 ≡2;
      -- a power of two ≡ 2 mod 4 must be exactly 2, but LHS ≥ 82.
      have h9 : (81 : ℕ) ≤ 3 ^ (2 * k) := by
        calc (81 : ℕ) = 3 ^ 4 := by norm_num
          _ ≤ 3 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmod : (3 : ℕ) ^ (2 * k) % 4 = 1 := by
        have : (3 : ℕ) ^ (2 * k) = 9 ^ k := by rw [pow_mul]; norm_num
        rw [this]
        have h91 : (9 : ℕ) ≡ 1 [MOD 4] := by decide
        have := h91.pow k
        simpa [Nat.ModEq] using this
      have ht : 2 ≤ t := by
        by_contra ht'
        push_neg at ht'
        interval_cases t <;> norm_num at heq <;> omega
      have hmod2 : (2 : ℕ) ^ t % 4 = 0 := by
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
        rw [pow_add]
        simp [Nat.mul_mod]
      omega
  rcases hD with h | h | h | h | h | h | h | h | h
  · -- D = -4: parity / size
    by_cases ht : t = 0
    · subst ht; simp at h; linarith
    · have hodd : Odd ((3 : ℤ) ^ a - 2 ^ t) := by
        apply Odd.sub_even
        · exact Odd.pow (by norm_num)
        · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
          rw [pow_succ]
          exact even_two.mul_left _
      rw [h] at hodd; norm_num at hodd
  · -- D = -3: 2^t = 3^a + 3 divisible by 3
    apply hndvd
    use 3 ^ (a - 1) + 1
    have ha1 : (3 : ℤ) ^ a = 3 * 3 ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      ring
    linarith [h, ha1]
  · by_cases ht : t = 0
    · subst ht; simp at h; linarith
    · have hodd : Odd ((3 : ℤ) ^ a - 2 ^ t) := by
        apply Odd.sub_even
        · exact Odd.pow (by norm_num)
        · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
          rw [pow_succ]; exact even_two.mul_left _
      rw [h] at hodd; norm_num at hodd
  · -- D = -1: 2^t = 3^a + 1
    by_cases hae : Even a
    · obtain ⟨k, hk⟩ := hae
      have hk2 : 2 ≤ k := by omega
      have heq : (3 : ℕ) ^ (2 * k) + 1 = 2 ^ t := by
        have h' : (3 : ℤ) ^ a + 1 = 2 ^ t := by linear_combination h
        have hcast : ((3 : ℕ) ^ a + 1 : ℕ) = 2 ^ t := by
          zify
          push_cast
          linarith [h']
        rwa [hk, show k + k = 2 * k by ring] at hcast
      exact (hfactor k hk2).2 heq
    · -- a odd: 3^a ≡ 3 [MOD 8], so 2^t = 3^a + 1 ≡ 4 [MOD 8], t = 2, 3^a = 3
      have hmod : (3 : ℤ) ^ a % 8 = 3 := by
        obtain ⟨k, hk⟩ : ∃ k, a = 2 * k + 1 := by
          have hodd : Odd a := Nat.not_even_iff_odd.mp hae
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k, by omega⟩
        have h9 : (9 : ℤ) ≡ 1 [ZMOD 8] := by decide
        have h9k := h9.pow k
        have hform : (3 : ℤ) ^ a = 9 ^ k * 3 := by
          rw [hk, pow_succ, pow_mul]
          norm_num
        rw [hform]
        have hmul := h9k.mul_right 3
        simpa [Int.ModEq] using hmul
      have ht2 : t = 2 := by
        by_contra ht'
        have h2t : (2 : ℤ) ^ t % 8 = 0 ∨ (2 : ℤ) ^ t % 8 = 1 ∨
            (2 : ℤ) ^ t % 8 = 2 := by
          by_cases ht0 : t = 0
          · subst ht0; right; left; norm_num
          · by_cases ht1 : t = 1
            · subst ht1; right; right; norm_num
            · left
              obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
              rw [pow_add]
              simp
        have h4 : (2 : ℤ) ^ t % 8 = 4 := by
          have h' : (2 : ℤ) ^ t = 3 ^ a + 1 := by linear_combination -h
          rw [h']
          omega
        rcases h2t with h2 | h2 | h2 <;> omega
      subst ht2
      simp at h
      linarith [h, h3a]
  · by_cases ht : t = 0
    · subst ht; simp at h; linarith
    · have hodd : Odd ((3 : ℤ) ^ a - 2 ^ t) := by
        apply Odd.sub_even
        · exact Odd.pow (by norm_num)
        · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
          rw [pow_succ]; exact even_two.mul_left _
      rw [h] at hodd; norm_num at hodd
  · -- D = 1: 3^a = 2^t + 1
    by_cases hae : Even a
    · obtain ⟨k, hk⟩ := hae
      have hk2 : 2 ≤ k := by omega
      have heq : (3 : ℕ) ^ (2 * k) - 1 = 2 ^ t := by
        have h' : (3 : ℤ) ^ a - 1 = 2 ^ t := by linear_combination h
        have hcast : ((3 : ℕ) ^ a - 1 : ℕ) = 2 ^ t := by
          have h1 : (1 : ℕ) ≤ 3 ^ a := Nat.one_le_pow a 3 (by norm_num)
          zify [h1]
          push_cast
          linarith [h']
        rwa [hk, show k + k = 2 * k by ring] at hcast
      exact (hfactor k hk2).1 heq
    · -- a odd ≥ 3: 3^a ≡ 3 [MOD 4], 2^t + 1 ≡ 3 => 2^t ≡ 2, t = 1, 3^a = 3
      have ht1 : t = 1 := by
        by_contra ht'
        have hmod3 : (3 : ℤ) ^ a % 4 = 3 := by
          have h1 : (3 : ℤ) ≡ -1 [ZMOD 4] := by decide
          have h2 := h1.pow a
          have hodd : Odd a := Nat.not_even_iff_odd.mp hae
          rw [hodd.neg_one_pow] at h2
          simpa [Int.ModEq] using h2
        have h2t : (2 : ℤ) ^ t % 4 = 0 ∨ (2 : ℤ) ^ t % 4 = 1 := by
          by_cases ht0 : t = 0
          · subst ht0; right; norm_num
          · left
            obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
            rw [pow_add]; simp [Int.mul_emod]
        have h' : (3 : ℤ) ^ a = 2 ^ t + 1 := by linarith [h]
        rcases h2t with h2 | h2 <;> omega
      subst ht1
      simp at h
      linarith [h, h3a]
  · by_cases ht : t = 0
    · subst ht; simp at h; linarith
    · have hodd : Odd ((3 : ℤ) ^ a - 2 ^ t) := by
        apply Odd.sub_even
        · exact Odd.pow (by norm_num)
        · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
          rw [pow_succ]; exact even_two.mul_left _
      rw [h] at hodd; norm_num at hodd
  · -- D = 3: 2^t = 3^a - 3 divisible by 3
    apply hndvd
    use 3 ^ (a - 1) - 1
    have ha1 : (3 : ℤ) ^ a = 3 * 3 ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      ring
    linarith [h, ha1]
  · by_cases ht : t = 0
    · subst ht; simp at h; linarith
    · have hodd : Odd ((3 : ℤ) ^ a - 2 ^ t) := by
        apply Odd.sub_even
        · exact Odd.pow (by norm_num)
        · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
          rw [pow_succ]; exact even_two.mul_left _
      rw [h] at hodd; norm_num at hodd

/-- Abstract sibling `e = 0` exact small-clock table. Hypotheses are the
same as the landed `SiblingSharpClockFive` statement; no Step/S-membership
or actual-intercept assumption. -/
theorem sibling_small_p
    (h m d p q : ℕ) (B w : ℤ) (hdp : d ≤ p)
    (hB1 : -((2 : ℤ) ^ d) ≤ B)
    (hB2 : B + 2 ^ p ≤ 3 ^ d * (2 ^ (p - d) - 1))
    (heq : (3 ^ (h + 2 + d) * w + B) * 2 ^ q = (2 ^ m * w - 1) * 2 ^ p)
    (hne : (3 : ℤ) ^ (h + 2 + d) * 2 ^ q ≠ 2 ^ (p + m))
    (hP : max p q ≤ 2) :
    (max p q = 0 → w = 0) ∧
    (max p q = 1 → w = -1 ∨ w = 0) ∧
    (max p q = 2 → w = -3 ∨ w = -1 ∨ w = 0) := by
  have hp2 : p ≤ 2 := le_trans (le_max_left p q) hP
  have hq2 : q ≤ 2 := le_trans (le_max_right p q) hP
  set a := h + 2 + d with ha_def
  have ha2 : 2 ≤ a := by omega
  -- Cleared equation w * F = R.
  have hclear : w * (3 ^ a * 2 ^ q - 2 ^ (p + m)) =
      2 ^ p * (2 ^ q - 1) - 2 ^ q * (B + 2 ^ p) := by
    rw [pow_add]
    linear_combination heq
  -- S := B + 2^p ∈ [0, 3].
  have hS0 : 0 ≤ B + 2 ^ p := by
    have h2d : (2 : ℤ) ^ d ≤ 2 ^ p :=
      pow_le_pow_right₀ (by norm_num) hdp
    linarith
  have hS3 : B + 2 ^ p ≤ 3 := by
    interval_cases p <;> interval_cases d <;>
      norm_num at hB2 ⊢ <;> linarith
  -- Main trichotomy.
  have hmain : w = 0 ∨ w = -1 ∨ w = -3 := by
    by_cases ha3 : 3 ≤ a
    · -- a ≥ 3: |F| > |R|, so w = 0.
      left
      have hR : |2 ^ p * (2 ^ q - 1) - 2 ^ q * (B + 2 ^ p)| ≤ 12 := by
        interval_cases p <;> interval_cases q <;> norm_num <;>
          rw [abs_le] <;> constructor <;> linarith [hS0, hS3]
      have hF : 13 ≤ |(3 : ℤ) ^ a * 2 ^ q - 2 ^ (p + m)| ∨
          (q = 0 ∧ 5 ≤ |(3 : ℤ) ^ a * 2 ^ q - 2 ^ (p + m)|) ∨
          (q = 1 ∧ 10 ≤ |(3 : ℤ) ^ a * 2 ^ q - 2 ^ (p + m)|) := by
        interval_cases q
        · right; left
          constructor
          · rfl
          · simp only [pow_zero, mul_one]
            exact gap_ge_five ha3
        · right; right
          constructor
          · rfl
          · by_cases hpm : p + m = 0
            · have hp0 : p = 0 := by omega
              have hm0 : m = 0 := by omega
              subst hp0; subst hm0
              norm_num
              have h3a : (27 : ℤ) ≤ 3 ^ a := by
                calc (27 : ℤ) = 3 ^ 3 := by norm_num
                  _ ≤ 3 ^ a := pow_le_pow_right₀ (by norm_num) ha3
              rw [abs_of_pos (by linarith : (0 : ℤ) < 3 ^ a * 2 - 1)]
              linarith
            · have hfact : (3 : ℤ) ^ a * 2 ^ 1 - 2 ^ (p + m) =
                  2 * (3 ^ a - 2 ^ (p + m - 1)) := by
                rw [pow_one]
                have h2 : (2 : ℤ) ^ (p + m) = 2 * 2 ^ (p + m - 1) := by
                  nth_rewrite 1 [show p + m = (p + m - 1) + 1 by omega]
                  rw [pow_succ']
                rw [h2]; ring
              rw [hfact, abs_mul]
              have := gap_ge_five (a := a) (t := p + m - 1) ha3
              norm_num
              linarith [this]
        · left
          by_cases hpm : p + m < 2
          · have h3a : (27 : ℤ) ≤ 3 ^ a := by
              calc (27 : ℤ) = 3 ^ 3 := by norm_num
                _ ≤ 3 ^ a := pow_le_pow_right₀ (by norm_num) ha3
            have h2pm : (2 : ℤ) ^ (p + m) ≤ 2 := by
              rcases (by omega : p + m = 0 ∨ p + m = 1) with hh | hh <;> rw [hh] <;> norm_num
            norm_num
            rw [abs_of_pos (by linarith : (0 : ℤ) < 3 ^ a * 4 - 2 ^ (p + m))]
            linarith
          · have hfact : (3 : ℤ) ^ a * 2 ^ 2 - 2 ^ (p + m) =
                4 * (3 ^ a - 2 ^ (p + m - 2)) := by
              have h2 : (2 : ℤ) ^ (p + m) = 4 * 2 ^ (p + m - 2) := by
                nth_rewrite 1 [show p + m = (p + m - 2) + 2 by omega]
                rw [pow_add]; norm_num; ring
              rw [h2]; norm_num; ring
            rw [hfact, abs_mul]
            have := gap_ge_five (a := a) (t := p + m - 2) ha3
            norm_num
            linarith [this]
      -- In each case |F| > |R| (using sharper R bounds for q = 0, 1).
      by_contra hw
      have hw1 : 1 ≤ |w| := by have hpos := abs_pos.mpr hw; omega
      have hR' : |2 ^ p * (2 ^ q - 1) - 2 ^ q * (B + 2 ^ p)| <
          |(3 : ℤ) ^ a * 2 ^ q - 2 ^ (p + m)| := by
        rcases hF with hF | ⟨hq0, hF⟩ | ⟨hq1, hF⟩
        · linarith [hR, hF]
        · subst hq0
          have : |2 ^ p * (2 ^ (0 : ℕ) - 1) - 2 ^ (0 : ℕ) * (B + 2 ^ p)| ≤ 3 := by
            norm_num
            rw [abs_le]; constructor <;> linarith [hS0, hS3]
          linarith [this, hF]
        · subst hq1
          have : |2 ^ p * (2 ^ (1 : ℕ) - 1) - 2 ^ (1 : ℕ) * (B + 2 ^ p)| ≤ 6 := by
            interval_cases p <;> norm_num <;> rw [abs_le] <;> constructor <;> linarith [hS0, hS3]
          linarith [this, hF]
      have hprod : |w * (3 ^ a * 2 ^ q - 2 ^ (p + m))| =
          |w| * |(3 : ℤ) ^ a * 2 ^ q - 2 ^ (p + m)| := abs_mul w _
      rw [hclear] at hprod
      have hFpos : 0 < |(3 : ℤ) ^ a * 2 ^ q - 2 ^ (p + m)| := by
        rcases hF with hF | ⟨-, hF⟩ | ⟨-, hF⟩ <;> linarith
      have hmul := mul_le_mul hw1 (le_refl |(3:ℤ) ^ a * 2 ^ q - 2 ^ (p + m)|)
        (abs_nonneg _) (abs_nonneg w)
      linarith [hprod, hR', hmul]
    · -- a = 2: h = d = 0, B = -1, finite check (m ≥ 6 forces w = 0).
      have ha_eq : a = 2 := by omega
      have hh0 : h = 0 := by omega
      have hd0 : d = 0 := by omega
      subst hh0; subst hd0
      have hB : B = -1 := by
        norm_num at hB1 hB2
        linarith
      subst hB
      have hclear2 : w * (9 * 2 ^ q - 2 ^ (p + m)) = 2 ^ q - 2 ^ p := by
        have := hclear
        norm_num at this ⊢
        linarith [this]
      by_cases hm6 : 6 ≤ m
      · left
        by_contra hw
        have hw1 : 1 ≤ |w| := by have hpos := abs_pos.mpr hw; omega
        have hF : 28 ≤ |9 * (2 : ℤ) ^ q - 2 ^ (p + m)| := by
          have h2q : (2 : ℤ) ^ q ≤ 4 := by
            calc (2 : ℤ) ^ q ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hq2
              _ = 4 := by norm_num
          have h2pm : (64 : ℤ) ≤ 2 ^ (p + m) := by
            calc (64 : ℤ) = 2 ^ 6 := by norm_num
              _ ≤ 2 ^ (p + m) := pow_le_pow_right₀ (by norm_num) (by omega)
          rw [abs_of_neg (by linarith : 9 * (2 : ℤ) ^ q - 2 ^ (p + m) < 0)]
          linarith
        have hR : |(2:ℤ) ^ q - (2:ℤ) ^ p| ≤ 3 := by
          have hq' : (1:ℤ) ≤ (2:ℤ) ^ q ∧ (2:ℤ) ^ q ≤ 4 :=
            ⟨one_le_pow₀ (show (1:ℤ) ≤ 2 by norm_num), by
              calc (2 : ℤ) ^ q ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hq2
                _ = 4 := by norm_num⟩
          have hp' : (1:ℤ) ≤ (2:ℤ) ^ p ∧ (2:ℤ) ^ p ≤ 4 :=
            ⟨one_le_pow₀ (show (1:ℤ) ≤ 2 by norm_num), by
              calc (2 : ℤ) ^ p ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hp2
                _ = 4 := by norm_num⟩
          rw [abs_le]; constructor <;> linarith [hq'.1, hq'.2, hp'.1, hp'.2]
        have hprod : |w * (9 * (2 : ℤ) ^ q - 2 ^ (p + m))| =
            |w| * |9 * (2 : ℤ) ^ q - 2 ^ (p + m)| := abs_mul w _
        rw [hclear2] at hprod
        have hmul := mul_le_mul hw1 hF (by norm_num : (0:ℤ) ≤ 28) (abs_nonneg w)
        linarith [hprod, hR, hmul]
      · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl <;>
          rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;>
          rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with
            rfl | rfl | rfl | rfl | rfl | rfl <;>
          norm_num at hclear2 <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro hmax
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0; subst hq0
    have hd0 : d = 0 := by omega
    subst hd0
    norm_num at hB1 hB2
    have hB : B = -1 := by linarith
    subst hB
    rcases hmain with rfl | rfl | rfl
    · rfl
    · exfalso
      norm_num at heq
      have h2m : (2 : ℤ) ^ m = 3 ^ a := by linarith [heq]
      by_cases hm : m = 0
      · subst hm; norm_num at h2m
        have h3a : (9 : ℤ) ≤ 3 ^ a :=
          calc (9 : ℤ) = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ a := pow_le_pow_right₀ (by norm_num) ha2
        linarith
      · have heven : Even ((2 : ℤ) ^ m) := by
          obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
          rw [pow_succ]; exact even_two.mul_left _
        have hodd : Odd ((3 : ℤ) ^ a) := Odd.pow (by norm_num)
        rw [h2m] at heven
        exact Int.not_even_iff_odd.mpr hodd heven
    · exfalso
      norm_num at heq
      have h2m : (2 : ℤ) ^ m = 3 ^ a := by linarith [heq]
      by_cases hm : m = 0
      · subst hm; norm_num at h2m
        have h3a : (9 : ℤ) ≤ 3 ^ a :=
          calc (9 : ℤ) = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ a := pow_le_pow_right₀ (by norm_num) ha2
        linarith
      · have heven : Even ((2 : ℤ) ^ m) := by
          obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
          rw [pow_succ]; exact even_two.mul_left _
        have hodd : Odd ((3 : ℤ) ^ a) := Odd.pow (by norm_num)
        rw [h2m] at heven
        exact Int.not_even_iff_odd.mpr hodd heven
  · intro hmax
    rcases hmain with rfl | rfl | rfl
    · right; rfl
    · left; rfl
    · -- w = -3 impossible at P = 1: a ≥ 3 gives w = 0 above; redo a = 2 finite.
      exfalso
      have hp1 : p ≤ 1 := by omega
      have hq1 : q ≤ 1 := by omega
      by_cases ha3 : 3 ≤ a
      · -- Same |F| > |R| argument with q ≤ 1.
        have hR : |2 ^ p * (2 ^ q - 1) - 2 ^ q * (B + 2 ^ p)| ≤ 6 := by
          interval_cases p <;> interval_cases q <;> norm_num <;>
            rw [abs_le] <;> constructor <;> linarith [hS0, hS3]
        have hF : 10 ≤ |(3 : ℤ) ^ a * 2 ^ q - 2 ^ (p + m)| ∨
            (q = 0 ∧ 5 ≤ |(3 : ℤ) ^ a * 2 ^ q - 2 ^ (p + m)|) := by
          interval_cases q
          · right
            constructor
            · rfl
            · simp only [pow_zero, mul_one]
              exact gap_ge_five ha3
          · left
            by_cases hpm : p + m = 0
            · have hp0 : p = 0 := by omega
              have hm0 : m = 0 := by omega
              subst hp0; subst hm0
              norm_num
              have h3a : (27 : ℤ) ≤ 3 ^ a := by
                calc (27 : ℤ) = 3 ^ 3 := by norm_num
                  _ ≤ 3 ^ a := pow_le_pow_right₀ (by norm_num) ha3
              rw [abs_of_pos (by linarith : (0 : ℤ) < 3 ^ a * 2 - 1)]
              linarith
            · have hfact : (3 : ℤ) ^ a * 2 ^ 1 - 2 ^ (p + m) =
                  2 * (3 ^ a - 2 ^ (p + m - 1)) := by
                rw [pow_one]
                have h2 : (2 : ℤ) ^ (p + m) = 2 * 2 ^ (p + m - 1) := by
                  nth_rewrite 1 [show p + m = (p + m - 1) + 1 by omega]
                  rw [pow_succ']
                rw [h2]; ring
              rw [hfact, abs_mul]
              have := gap_ge_five (a := a) (t := p + m - 1) ha3
              norm_num
              linarith [this]
        have hR' : |2 ^ p * (2 ^ q - 1) - 2 ^ q * (B + 2 ^ p)| <
            |(3 : ℤ) ^ a * 2 ^ q - 2 ^ (p + m)| := by
          rcases hF with hF | ⟨hq0, hF⟩
          · linarith [hR, hF]
          · subst hq0
            have : |2 ^ p * (2 ^ (0 : ℕ) - 1) - 2 ^ (0 : ℕ) * (B + 2 ^ p)| ≤ 3 := by
              norm_num
              rw [abs_le]; constructor <;> linarith [hS0, hS3]
            linarith [this, hF]
        have hprod : |(-3 : ℤ) * (3 ^ a * 2 ^ q - 2 ^ (p + m))| =
            3 * |(3 : ℤ) ^ a * 2 ^ q - 2 ^ (p + m)| := by
          rw [abs_mul]; norm_num
        rw [hclear] at hprod
        have hFpos : 0 < |(3 : ℤ) ^ a * 2 ^ q - 2 ^ (p + m)| := by
          rcases hF with hF | ⟨-, hF⟩ <;> linarith
        have hmul : 3 * |(3:ℤ) ^ a * 2 ^ q - 2 ^ (p + m)| ≥
            3 * |2 ^ p * (2 ^ q - 1) - 2 ^ q * (B + 2 ^ p)| :=
          mul_le_mul_of_nonneg_left (le_of_lt hR') (by norm_num)
        nlinarith [hprod, hR', hFpos, hmul, abs_nonneg (2 ^ p * (2 ^ q - 1) - 2 ^ q * (B + 2 ^ p) : ℤ)]
      · have ha_eq : a = 2 := by omega
        have hh0 : h = 0 := by omega
        have hd0 : d = 0 := by omega
        subst hh0; subst hd0
        have hB : B = -1 := by
          norm_num at hB1 hB2
          linarith
        subst hB
        have hclear2 : (-3 : ℤ) * (9 * 2 ^ q - 2 ^ (p + m)) = 2 ^ q - 2 ^ p := by
          have := hclear
          norm_num at this ⊢
          linarith [this]
        by_cases hm6 : 6 ≤ m
        · have hF : 28 ≤ |9 * (2 : ℤ) ^ q - 2 ^ (p + m)| := by
            have h2q : (2 : ℤ) ^ q ≤ 2 := by
              calc (2 : ℤ) ^ q ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) hq1
                _ = 2 := by norm_num
            have h2pm : (64 : ℤ) ≤ 2 ^ (p + m) := by
              calc (64 : ℤ) = 2 ^ 6 := by norm_num
                _ ≤ 2 ^ (p + m) := pow_le_pow_right₀ (by norm_num) (by omega)
            rw [abs_of_neg (by linarith : 9 * (2 : ℤ) ^ q - 2 ^ (p + m) < 0)]
            linarith
          have hR : |(2:ℤ) ^ q - (2:ℤ) ^ p| ≤ 1 := by
            have hq' : (1:ℤ) ≤ (2:ℤ) ^ q ∧ (2:ℤ) ^ q ≤ 2 :=
              ⟨one_le_pow₀ (show (1:ℤ) ≤ 2 by norm_num), by
                calc (2 : ℤ) ^ q ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) hq1
                  _ = 2 := by norm_num⟩
            have hp' : (1:ℤ) ≤ (2:ℤ) ^ p ∧ (2:ℤ) ^ p ≤ 2 :=
              ⟨one_le_pow₀ (show (1:ℤ) ≤ 2 by norm_num), by
                calc (2 : ℤ) ^ p ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) hp1
                  _ = 2 := by norm_num⟩
            rw [abs_le]; constructor <;> linarith [hq'.1, hq'.2, hp'.1, hp'.2]
          have hprod : |(-3 : ℤ) * (9 * (2 : ℤ) ^ q - 2 ^ (p + m))| =
              3 * |9 * (2 : ℤ) ^ q - 2 ^ (p + m)| := by
            rw [abs_mul]; norm_num
          rw [hclear2] at hprod
          linarith [hprod, hF, hR]
        · rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;>
            rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;>
            rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with
              rfl | rfl | rfl | rfl | rfl | rfl <;>
            norm_num at hclear2
  · intro _
    rcases hmain with rfl | rfl | rfl
    · right; right; rfl
    · right; left; rfl
    · left; rfl

end SiblingSmallP
