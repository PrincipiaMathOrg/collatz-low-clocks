import Mathlib.Tactic

namespace CollatzConjecture.SiblingSharpClock

/-- Elementary exponential bound used for the intercept range:
`3 * (2^s - 1) ≤ 3^s`. -/
lemma three_mul_two_pow_sub_one_le (s : ℕ) :
    3 * ((2 : ℤ) ^ s - 1) ≤ (3 : ℤ) ^ s := by
  match s with
  | 0 => norm_num
  | 1 => norm_num
  | s + 2 =>
      have ih := three_mul_two_pow_sub_one_le (s + 1)
      have h3 : (3 : ℤ) ≤ (3 : ℤ) ^ (s + 1) := by
        calc (3 : ℤ) = (3 : ℤ) ^ 1 := by norm_num
          _ ≤ (3 : ℤ) ^ (s + 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
      have e2 : (2 : ℤ) ^ (s + 2) = 2 * (2 : ℤ) ^ (s + 1) := by
        show (2 : ℤ) ^ ((s + 1) + 1) = 2 * (2 : ℤ) ^ (s + 1)
        rw [pow_succ']
      have e3 : (3 : ℤ) ^ (s + 2) = 3 * (3 : ℤ) ^ (s + 1) := by
        show (3 : ℤ) ^ ((s + 1) + 1) = 3 * (3 : ℤ) ^ (s + 1)
        rw [pow_succ']
      rw [e2, e3]
      linarith

lemma pow_two_mod_eight_zero {t : ℕ} (ht : 3 ≤ t) : (2 : ℤ) ^ t % 8 = 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, t = 3 + u := ⟨t - 3, by omega⟩
  rw [pow_add, Int.mul_emod]
  norm_num

lemma pow_three_mod_eight (a : ℕ) :
    (3 : ℤ) ^ a % 8 = 1 ∨ (3 : ℤ) ^ a % 8 = 3 := by
  induction a with
  | zero => left; norm_num
  | succ a ih =>
      rw [pow_succ]
      rcases ih with h | h <;> rw [Int.mul_emod, h] <;> norm_num

lemma pow_three_mod_three {a : ℕ} (ha : 1 ≤ a) : (3 : ℤ) ^ a % 3 = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [pow_succ, Int.mul_emod]
  simp

lemma pow_two_mod_three (t : ℕ) :
    (2 : ℤ) ^ t % 3 = 1 ∨ (2 : ℤ) ^ t % 3 = 2 := by
  induction t with
  | zero => left; norm_num
  | succ t ih =>
      rw [pow_succ]
      rcases ih with h | h <;> rw [Int.mul_emod, h] <;> norm_num

lemma diff_ne_three {a t : ℕ} (ha : 2 ≤ a) :
    (3 : ℤ) ^ a - (2 : ℤ) ^ t ≠ 3 := by
  intro h
  have hmod := congrArg (· % 3) h
  rcases pow_two_mod_three t with h2 | h2 <;>
    simp [Int.sub_emod, pow_three_mod_three (show 1 ≤ a by omega), h2] at hmod

lemma pow_three_ge {a : ℕ} (ha : 2 ≤ a) : (9 : ℤ) ≤ (3 : ℤ) ^ a := by
  calc (9 : ℤ) = (3 : ℤ) ^ 2 := by norm_num
    _ ≤ (3 : ℤ) ^ a := pow_le_pow_right₀ (by norm_num) ha

lemma diff_pos_cases {a t : ℕ} (ha : 2 ≤ a)
    (h : 0 < (3 : ℤ) ^ a - (2 : ℤ) ^ t) :
    (3 : ℤ) ^ a - (2 : ℤ) ^ t = 1 ∨ 4 ≤ (3 : ℤ) ^ a - (2 : ℤ) ^ t := by
  rcases le_or_gt 4 ((3 : ℤ) ^ a - (2 : ℤ) ^ t) with h4 | h4
  · right; exact h4
  · left
    have ht : 3 ≤ t := by
      by_contra ht
      push_neg at ht
      have h2 : (2 : ℤ) ^ t ≤ 4 := by
        calc (2 : ℤ) ^ t ≤ (2 : ℤ) ^ 2 :=
              pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 4 := by norm_num
      have h3 := pow_three_ge ha
      linarith
    have hmod : ((3 : ℤ) ^ a - (2 : ℤ) ^ t) % 8 = 1 ∨
        ((3 : ℤ) ^ a - (2 : ℤ) ^ t) % 8 = 3 := by
      rw [Int.sub_emod, pow_two_mod_eight_zero ht]
      rcases pow_three_mod_eight a with h8 | h8 <;> simp [h8]
    have hne3 : (3 : ℤ) ^ a - (2 : ℤ) ^ t ≠ 3 := diff_ne_three ha
    omega

lemma diff_neg_ge_four {a t : ℕ} (ha : 2 ≤ a)
    (h : 0 < (2 : ℤ) ^ t - (3 : ℤ) ^ a) :
    4 ≤ (2 : ℤ) ^ t - (3 : ℤ) ^ a := by
  have ht : 3 ≤ t := by
    by_contra ht
    push_neg at ht
    have h2 : (2 : ℤ) ^ t ≤ 4 := by
      calc (2 : ℤ) ^ t ≤ (2 : ℤ) ^ 2 :=
            pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 := by norm_num
    have h3 := pow_three_ge ha
    linarith
  have hmod : ((2 : ℤ) ^ t - (3 : ℤ) ^ a) % 8 = 5 ∨
      ((2 : ℤ) ^ t - (3 : ℤ) ^ a) % 8 = 7 := by
    rw [Int.sub_emod, pow_two_mod_eight_zero ht]
    rcases pow_three_mod_eight a with h8 | h8 <;> simp [h8]
  omega

lemma pow_nine_mod_four (b : ℕ) : (9 : ℕ) ^ b % 4 = 1 := by
  induction b with
  | zero => norm_num
  | succ b ih => rw [pow_succ, Nat.mul_mod, ih]

lemma pow_two_mod_four_zero {t : ℕ} (ht : 2 ≤ t) : (2 : ℕ) ^ t % 4 = 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, t = 2 + u := ⟨t - 2, by omega⟩
  rw [pow_add, Nat.mul_mod]
  norm_num

/-- The elementary Catalan case needed here: `3^a - 2^t = 1` with
`a ≥ 2` forces `a = 2` (and `t = 3`). -/
lemma catalan_three_two {a t : ℕ} (ha : 2 ≤ a)
    (h : (3 : ℤ) ^ a - (2 : ℤ) ^ t = 1) : a = 2 := by
  have hint : (3 : ℤ) ^ a = (2 : ℤ) ^ t + 1 := by linarith
  have hnat : (3 : ℕ) ^ a = (2 : ℕ) ^ t + 1 := by exact_mod_cast hint
  have ht : 3 ≤ t := by
    by_contra ht
    push_neg at ht
    have h2 : (2 : ℕ) ^ t ≤ 4 := by
      calc (2 : ℕ) ^ t ≤ (2 : ℕ) ^ 2 :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 := by norm_num
    have h3 : 9 ≤ (3 : ℕ) ^ a := by
      calc 9 = (3 : ℕ) ^ 2 := by norm_num
        _ ≤ (3 : ℕ) ^ a := Nat.pow_le_pow_right (by norm_num) ha
    omega
  rcases Nat.even_or_odd a with heven | hodd
  · obtain ⟨b, hb⟩ := heven
    have hb1 : 1 ≤ b := by omega
    have h3b : 3 ≤ (3 : ℕ) ^ b := by
      calc 3 = (3 : ℕ) ^ 1 := by norm_num
        _ ≤ (3 : ℕ) ^ b := Nat.pow_le_pow_right (by norm_num) hb1
    have hfactor : ((3 : ℕ) ^ b - 1) * ((3 : ℕ) ^ b + 1) = (2 : ℕ) ^ t := by
      have hsq_int : (3 : ℤ) ^ a = (3 : ℤ) ^ b * (3 : ℤ) ^ b := by
        rw [hb, pow_add]
      have hfactor_int :
          (((3 : ℕ) ^ b - 1 : ℕ) : ℤ) * (((3 : ℕ) ^ b + 1 : ℕ) : ℤ)
            = (2 : ℤ) ^ t := by
        push_cast [Nat.cast_sub (show 1 ≤ (3 : ℕ) ^ b by omega)]
        linear_combination hint - hsq_int
      exact_mod_cast hfactor_int
    obtain ⟨i, -, hi⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp
        (⟨(3 : ℕ) ^ b + 1, hfactor.symm⟩ :
          (3 : ℕ) ^ b - 1 ∣ (2 : ℕ) ^ t)
    obtain ⟨j, -, hj⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp
        (⟨(3 : ℕ) ^ b - 1, by rw [mul_comm]; exact hfactor.symm⟩ :
          (3 : ℕ) ^ b + 1 ∣ (2 : ℕ) ^ t)
    have hji : i < j := by
      by_contra hji
      push_neg at hji
      have : (2 : ℕ) ^ j ≤ (2 : ℕ) ^ i :=
        Nat.pow_le_pow_right (by norm_num) hji
      omega
    have hi1 : i = 1 := by
      have hi0 : i ≠ 0 := by
        intro hi0
        rw [hi0] at hi
        simp at hi
        omega
      have hi2 : i < 2 := by
        by_contra hi2
        push_neg at hi2
        have hmodi : ((3 : ℕ) ^ b - 1) % 4 = 0 := by
          rw [hi]; exact pow_two_mod_four_zero hi2
        have hmodj : ((3 : ℕ) ^ b + 1) % 4 = 0 := by
          rw [hj]; exact pow_two_mod_four_zero (by omega)
        omega
      omega
    rw [hi1] at hi
    simp at hi
    have hb_eq : b = 1 := by
      by_contra hbne
      have hb2 : 2 ≤ b := by omega
      have : 9 ≤ (3 : ℕ) ^ b := by
        calc 9 = (3 : ℕ) ^ 2 := by norm_num
          _ ≤ (3 : ℕ) ^ b := Nat.pow_le_pow_right (by norm_num) hb2
      omega
    omega
  · obtain ⟨b, hb⟩ := hodd
    have hmod := congrArg (· % 4) hnat
    have hleft : (3 : ℕ) ^ a % 4 = 3 := by
      have heq : (3 : ℕ) ^ a = (9 : ℕ) ^ b * 3 := by
        rw [hb, pow_succ, pow_mul]
        norm_num
      rw [heq, Nat.mul_mod, pow_nine_mod_four]
    have hright : ((2 : ℕ) ^ t + 1) % 4 = 1 := by
      rw [Nat.add_mod, pow_two_mod_four_zero (by omega)]
    omega

lemma diff_small {a t : ℕ} (ha : 2 ≤ a)
    (hpos : 0 < (3 : ℤ) ^ a - (2 : ℤ) ^ t)
    (hle : (3 : ℤ) ^ a - (2 : ℤ) ^ t ≤ 8) : a = 2 := by
  by_contra hne
  have ha3 : 3 ≤ a := by omega
  have ht : 3 ≤ t := by
    by_contra ht
    push_neg at ht
    have h2 : (2 : ℤ) ^ t ≤ 4 := by
      calc (2 : ℤ) ^ t ≤ (2 : ℤ) ^ 2 :=
            pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 := by norm_num
    have h3 : (27 : ℤ) ≤ (3 : ℤ) ^ a := by
      calc (27 : ℤ) = (3 : ℤ) ^ 3 := by norm_num
        _ ≤ (3 : ℤ) ^ a := pow_le_pow_right₀ (by norm_num) ha3
    linarith
  have hmod : ((3 : ℤ) ^ a - (2 : ℤ) ^ t) % 8 = 1 ∨
      ((3 : ℤ) ^ a - (2 : ℤ) ^ t) % 8 = 3 := by
    rw [Int.sub_emod, pow_two_mod_eight_zero ht]
    rcases pow_three_mod_eight a with h8 | h8 <;> simp [h8]
  have hne3 : (3 : ℤ) ^ a - (2 : ℤ) ^ t ≠ 3 := diff_ne_three ha
  have hdiff1 : (3 : ℤ) ^ a - (2 : ℤ) ^ t = 1 := by omega
  exact hne (catalan_three_two ha hdiff1)

/-- Abstract sibling `e = 0` sharp clock bounds.  The identification of
these quantities with Step-on-S / sibling-join data is a caller hypothesis
and is not asserted here. -/
theorem sibling_sharp_clock
    {h m d p q : ℕ} {B w : ℤ} (hd : d ≤ p)
    (hB1 : -((2 : ℤ) ^ d) ≤ B)
    (hB2 : B + (2 : ℤ) ^ p ≤ (3 : ℤ) ^ d * ((2 : ℤ) ^ (p - d) - 1))
    (heq : ((3 : ℤ) ^ (h + 2 + d) * w + B) * (2 : ℤ) ^ q
      = ((2 : ℤ) ^ m * w - 1) * (2 : ℤ) ^ p)
    (hne : (3 : ℤ) ^ (h + 2 + d) * (2 : ℤ) ^ q ≠ (2 : ℤ) ^ (p + m)) :
    (1 ≤ max p q → 3 * |w| ≤ (3 : ℤ) ^ (max p q)) ∧
      (0 < w → 2 ≤ max p q → 9 * w ≤ (3 : ℤ) ^ (max p q)) := by
  set a := h + 2 + d with ha_def
  have ha2 : 2 ≤ a := by omega
  set D := B + (2 : ℤ) ^ p with hD_def
  set K := (3 : ℤ) ^ a * (2 : ℤ) ^ q - (2 : ℤ) ^ (p + m) with hK_def
  have hKne : K ≠ 0 := by
    rw [hK_def]
    exact sub_ne_zero.mpr hne
  have hDlow : (2 : ℤ) ^ p - (2 : ℤ) ^ d ≤ D := by
    rw [hD_def]; linarith
  have hDhigh : D ≤ (3 : ℤ) ^ d * ((2 : ℤ) ^ (p - d) - 1) := hB2
  have hD0 : 0 ≤ D := by
    have hpow : (2 : ℤ) ^ d ≤ (2 : ℤ) ^ p :=
      pow_le_pow_right₀ (by norm_num) hd
    linarith
  have hD3 : 3 * D ≤ (3 : ℤ) ^ p := by
    have hs : p = d + (p - d) := (Nat.add_sub_cancel' hd).symm
    calc 3 * D ≤ 3 * ((3 : ℤ) ^ d * ((2 : ℤ) ^ (p - d) - 1)) := by
          linarith [hDhigh]
      _ = (3 : ℤ) ^ d * (3 * ((2 : ℤ) ^ (p - d) - 1)) := by ring
      _ ≤ (3 : ℤ) ^ d * (3 : ℤ) ^ (p - d) :=
          mul_le_mul_of_nonneg_left
            (three_mul_two_pow_sub_one_le (p - d))
            (by positivity)
      _ = (3 : ℤ) ^ p := by rw [← pow_add, ← hs]
  have hstar : w * K = ((2 : ℤ) ^ q - 1) * (2 : ℤ) ^ p - D * (2 : ℤ) ^ q := by
    rw [hK_def, hD_def, pow_add (2 : ℤ) p m]
    linear_combination heq
  have hsame : w * K < (2 : ℤ) ^ (q + d) := by
    have h2q : (0 : ℤ) < (2 : ℤ) ^ q := by positivity
    have hbound : w * K ≤ (2 : ℤ) ^ (q + d) - (2 : ℤ) ^ p := by
      rw [hstar, pow_add (2 : ℤ) q d]
      nlinarith [hDlow, h2q]
    have h2p : (0 : ℤ) < (2 : ℤ) ^ p := by positivity
    linarith
  have hopp : -(w * K) ≤ D * (2 : ℤ) ^ q := by
    rw [hstar]
    have h1 : (0 : ℤ) ≤ ((2 : ℤ) ^ q - 1) * (2 : ℤ) ^ p := by
      apply mul_nonneg _ (by positivity)
      have : (1 : ℤ) ≤ (2 : ℤ) ^ q := by
        calc (1 : ℤ) = (2 : ℤ) ^ 0 := by norm_num
          _ ≤ (2 : ℤ) ^ q := pow_le_pow_right₀ (by norm_num) (Nat.zero_le q)
      linarith
    linarith
  have hPp : p ≤ max p q := le_max_left p q
  have hPq : q ≤ max p q := le_max_right p q
  have hPd : d ≤ max p q := le_trans hd hPp
  have h3P_pos : (0 : ℤ) < (3 : ℤ) ^ (max p q) := by positivity
  have h3pP : (3 : ℤ) ^ p ≤ (3 : ℤ) ^ (max p q) :=
    pow_le_pow_right₀ (by norm_num) hPp
  have h3qP : (3 : ℤ) ^ q ≤ (3 : ℤ) ^ (max p q) :=
    pow_le_pow_right₀ (by norm_num) hPq
  have h2dP : (2 : ℤ) ^ d ≤ (3 : ℤ) ^ (max p q) :=
    le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
      (pow_le_pow_right₀ (by norm_num) hPd)
  -- The two conclusions are proved together by sign cases.  In each
  -- nontrivial case we establish both bounds (the second being vacuous
  -- or stronger when applicable).
  suffices hmain : 3 * |w| ≤ (3 : ℤ) ^ (max p q) ∧
      (0 < w → 9 * w ≤ (3 : ℤ) ^ (max p q)) by
    exact ⟨fun _ => hmain.1, fun hw _ => hmain.2 hw⟩
  rcases lt_trichotomy w 0 with hw | hw | hw
  · -- w < 0: second conclusion vacuous.
    refine ⟨?_, fun hwpos => absurd hwpos (not_lt.mpr hw.le)⟩
    have hwabs : |w| = -w := abs_of_neg hw
    rcases le_or_gt q (p + m) with hq | hq
    · -- q ≤ p + m: K = 2^q * (3^a - 2^t)
      set t := p + m - q with ht_def
      have hKfac : K = (2 : ℤ) ^ q * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) := by
        rw [hK_def, ht_def]
        have hsum : q + (p + m - q) = p + m := by omega
        conv_lhs => rw [← hsum, pow_add]
        ring
      have hdiff_ne : (3 : ℤ) ^ a - (2 : ℤ) ^ t ≠ 0 := by
        intro hdiff
        apply hKne
        rw [hKfac, hdiff, mul_zero]
      rcases lt_or_gt_of_ne hdiff_ne with hdiff | hdiff
      · -- diff < 0, K < 0, same sign: |w| * diff' < 2^d
        have hdiff' : 4 ≤ (2 : ℤ) ^ t - (3 : ℤ) ^ a :=
          diff_neg_ge_four ha2 (by linarith)
        have hKneg : K < 0 := by
          rw [hKfac]
          exact mul_neg_of_pos_of_neg (by positivity) hdiff
        have hprod : |w| * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) < (2 : ℤ) ^ d := by
          have h1 : |w| * |K| < (2 : ℤ) ^ (q + d) := by
            have he : |w| * |K| = w * K := by
              rw [hwabs, abs_of_neg hKneg]; ring
            rw [he]; exact hsame
          have h2 : |K| = (2 : ℤ) ^ q * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) := by
            rw [hKfac, abs_mul, abs_of_pos (by positivity : (0:ℤ) < (2:ℤ)^q),
              abs_of_neg hdiff]
            ring
          rw [h2, pow_add (2 : ℤ) q d] at h1
          have h3 : (|w| * ((2 : ℤ) ^ t - (3 : ℤ) ^ a)) * (2 : ℤ) ^ q
              < (2 : ℤ) ^ d * (2 : ℤ) ^ q := by
            have he : |w| * ((2 : ℤ) ^ q * ((2 : ℤ) ^ t - (3 : ℤ) ^ a))
                = (|w| * ((2 : ℤ) ^ t - (3 : ℤ) ^ a)) * (2 : ℤ) ^ q := by ring
            rw [he] at h1
            have he2 : (2 : ℤ) ^ q * (2 : ℤ) ^ d = (2 : ℤ) ^ d * (2 : ℤ) ^ q := by ring
            rw [he2] at h1
            exact h1
          exact lt_of_mul_lt_mul_right h3 (by positivity)
        have h4 : 4 * |w| ≤ |w| * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) := by
          have := mul_le_mul_of_nonneg_left hdiff' (abs_nonneg w)
          linarith [this]
        linarith [hprod, h4, h2dP, abs_nonneg w]
      · -- diff > 0, K > 0, opposite sign: |w| * diff ≤ D
        have hKpos : 0 < K := by
          rw [hKfac]
          exact mul_pos (by positivity) hdiff
        have hprod : |w| * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) ≤ D := by
          have h1 : |w| * |K| ≤ D * (2 : ℤ) ^ q := by
            have he : |w| * |K| = -(w * K) := by
              rw [hwabs, abs_of_pos hKpos]; ring
            rw [he]; exact hopp
          have h2 : |K| = (2 : ℤ) ^ q * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) := by
            rw [hKfac, abs_mul, abs_of_pos (by positivity : (0:ℤ) < (2:ℤ)^q),
              abs_of_pos hdiff]
          rw [h2] at h1
          have h3 : (|w| * ((3 : ℤ) ^ a - (2 : ℤ) ^ t)) * (2 : ℤ) ^ q
              ≤ D * (2 : ℤ) ^ q := by
            have he : |w| * ((2 : ℤ) ^ q * ((3 : ℤ) ^ a - (2 : ℤ) ^ t))
                = (|w| * ((3 : ℤ) ^ a - (2 : ℤ) ^ t)) * (2 : ℤ) ^ q := by ring
            rw [he] at h1; exact h1
          exact le_of_mul_le_mul_right h3 (by positivity)
        rcases diff_pos_cases ha2 hdiff with hdiff1 | hdiff4
        · have ha_eq : a = 2 := catalan_three_two ha2 hdiff1
          have hd0 : d = 0 := by omega
          have hDle : D ≤ (2 : ℤ) ^ p - 1 := by
            have := hDhigh
            rw [hd0] at this
            simpa using this
          have hu : |w| ≤ (2 : ℤ) ^ p - 1 := by
            rw [hdiff1, mul_one] at hprod
            linarith
          have haux := three_mul_two_pow_sub_one_le p
          linarith [hu, haux, h3pP]
        · have h4 : 4 * |w| ≤ D := by
            have := mul_le_mul_of_nonneg_left hdiff4 (abs_nonneg w)
            linarith [this, hprod]
          linarith [h4, hD3, h3pP, h3P_pos, abs_nonneg w]
    · -- q > p + m: K > 0 with large factor, opposite sign.
      set u := q - (p + m) with hu_def
      have hu1 : 1 ≤ u := by omega
      set F := (3 : ℤ) ^ a * (2 : ℤ) ^ u - 1 with hF_def
      have hF17 : 17 ≤ F := by
        have h3a : (9 : ℤ) ≤ (3 : ℤ) ^ a := pow_three_ge ha2
        have h2u : (2 : ℤ) ≤ (2 : ℤ) ^ u := by
          calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
            _ ≤ (2 : ℤ) ^ u := pow_le_pow_right₀ (by norm_num) hu1
        rw [hF_def]
        nlinarith [h3a, h2u, pow_pos (show (0:ℤ) < 3 by norm_num) a,
          pow_pos (show (0:ℤ) < 2 by norm_num) u]
      have hKfac : K = (2 : ℤ) ^ (p + m) * F := by
        rw [hK_def, hF_def, hu_def]
        have hsum : p + m + (q - (p + m)) = q := by omega
        conv_lhs => rw [← hsum, pow_add]
        ring
      have hKpos : 0 < K := by
        rw [hKfac]
        exact mul_pos (by positivity) (by linarith)
      have h17 : 17 * |w| ≤ D * (2 : ℤ) ^ u := by
        have h1 : |w| * |K| ≤ D * (2 : ℤ) ^ q := by
          have he : |w| * |K| = -(w * K) := by
            rw [hwabs, abs_of_pos hKpos]; ring
          rw [he]; exact hopp
        rw [abs_of_pos hKpos, hKfac] at h1
        have hq_eq : (2 : ℤ) ^ q = (2 : ℤ) ^ (p + m) * (2 : ℤ) ^ u := by
          rw [hu_def, ← pow_add]
          congr 1
          omega
        rw [hq_eq] at h1
        have h2 : (|w| * F) * (2 : ℤ) ^ (p + m)
            ≤ (D * (2 : ℤ) ^ u) * (2 : ℤ) ^ (p + m) := by
          have e1 : |w| * ((2 : ℤ) ^ (p + m) * F)
              = (|w| * F) * (2 : ℤ) ^ (p + m) := by ring
          have e2 : D * ((2 : ℤ) ^ (p + m) * (2 : ℤ) ^ u)
              = (D * (2 : ℤ) ^ u) * (2 : ℤ) ^ (p + m) := by ring
          rw [e1, e2] at h1; exact h1
        have h3 : |w| * F ≤ D * (2 : ℤ) ^ u :=
          le_of_mul_le_mul_right h2 (by positivity)
        have h4 : 17 * |w| ≤ |w| * F := by
          have := mul_le_mul_of_nonneg_left hF17 (abs_nonneg w)
          linarith [this]
        linarith
      have h51 : 51 * |w| ≤ (3 : ℤ) ^ (max p q) := by
        have hstep1 : 3 * (D * (2 : ℤ) ^ u) ≤ (3 : ℤ) ^ p * (2 : ℤ) ^ u := by
          have := mul_le_mul_of_nonneg_right hD3
            (pow_pos (show (0:ℤ) < 2 by norm_num) u).le
          linarith [this]
        have hstep2 : (3 : ℤ) ^ p * (2 : ℤ) ^ u ≤ (3 : ℤ) ^ (max p q) := by
          calc (3 : ℤ) ^ p * (2 : ℤ) ^ u
              ≤ (3 : ℤ) ^ p * (3 : ℤ) ^ u :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by norm_num) (by norm_num) u)
                  (by positivity)
            _ = (3 : ℤ) ^ (p + u) := by rw [← pow_add]
            _ ≤ (3 : ℤ) ^ (max p q) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
        linarith [h17, hstep1, hstep2]
      linarith [h51, abs_nonneg w]
  · -- w = 0
    subst hw
    simp
  · -- w > 0
    have hwabs : |w| = w := abs_of_pos hw
    rcases le_or_gt q (p + m) with hq | hq
    · set t := p + m - q with ht_def
      have hKfac : K = (2 : ℤ) ^ q * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) := by
        rw [hK_def, ht_def]
        have hsum : q + (p + m - q) = p + m := by omega
        conv_lhs => rw [← hsum, pow_add]
        ring
      have hdiff_ne : (3 : ℤ) ^ a - (2 : ℤ) ^ t ≠ 0 := by
        intro hdiff
        apply hKne
        rw [hKfac, hdiff, mul_zero]
      rcases lt_or_gt_of_ne hdiff_ne with hdiff | hdiff
      · -- diff < 0, opposite sign: w * diff' ≤ D
        have hdiff' : 4 ≤ (2 : ℤ) ^ t - (3 : ℤ) ^ a :=
          diff_neg_ge_four ha2 (by linarith)
        have hKneg : K < 0 := by
          rw [hKfac]
          exact mul_neg_of_pos_of_neg (by positivity) hdiff
        have hprod : w * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) ≤ D := by
          have h1 : |w| * |K| ≤ D * (2 : ℤ) ^ q := by
            have he : |w| * |K| = -(w * K) := by
              rw [hwabs, abs_of_neg hKneg]; ring
            rw [he]; exact hopp
          have h2 : |K| = (2 : ℤ) ^ q * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) := by
            rw [hKfac, abs_mul, abs_of_pos (by positivity : (0:ℤ) < (2:ℤ)^q),
              abs_of_neg hdiff]
            ring
          rw [hwabs, h2] at h1
          have h3 : (w * ((2 : ℤ) ^ t - (3 : ℤ) ^ a)) * (2 : ℤ) ^ q
              ≤ D * (2 : ℤ) ^ q := by
            have he : w * ((2 : ℤ) ^ q * ((2 : ℤ) ^ t - (3 : ℤ) ^ a))
                = (w * ((2 : ℤ) ^ t - (3 : ℤ) ^ a)) * (2 : ℤ) ^ q := by ring
            rw [he] at h1; exact h1
          exact le_of_mul_le_mul_right h3 (by positivity)
        have h4 : 4 * w ≤ D := by
          have := mul_le_mul_of_nonneg_left hdiff' hw.le
          linarith [this, hprod]
        constructor
        · rw [hwabs]; linarith [h4, hD3, h3pP, h3P_pos]
        · intro _; linarith [h4, hD3, h3pP, h3P_pos]
      · -- diff > 0, same sign: w * diff < 2^d, forcing diff ≥ 9
        have hprod : w * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) < (2 : ℤ) ^ d := by
          have h1 : w * K < (2 : ℤ) ^ (q + d) := hsame
          rw [hKfac, pow_add (2 : ℤ) q d] at h1
          have h3 : (w * ((3 : ℤ) ^ a - (2 : ℤ) ^ t)) * (2 : ℤ) ^ q
              < (2 : ℤ) ^ d * (2 : ℤ) ^ q := by
            have he : w * ((2 : ℤ) ^ q * ((3 : ℤ) ^ a - (2 : ℤ) ^ t))
                = (w * ((3 : ℤ) ^ a - (2 : ℤ) ^ t)) * (2 : ℤ) ^ q := by ring
            rw [he] at h1
            have he2 : (2 : ℤ) ^ q * (2 : ℤ) ^ d
                = (2 : ℤ) ^ d * (2 : ℤ) ^ q := by ring
            rw [he2] at h1
            exact h1
          exact lt_of_mul_lt_mul_right h3 (by positivity)
        have hdiff9 : 9 ≤ (3 : ℤ) ^ a - (2 : ℤ) ^ t := by
          by_contra hlt
          push_neg at hlt
          have ha_eq : a = 2 := diff_small ha2 hdiff (by linarith)
          have hd0 : d = 0 := by omega
          rw [hd0] at hprod
          simp at hprod
          have h1 : (1 : ℤ) ≤ w * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) := by
            calc (1 : ℤ) = 1 * 1 := by norm_num
              _ ≤ w * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) :=
                  mul_le_mul hw hdiff (by norm_num) (by linarith)
          linarith
        have h9 : 9 * w ≤ (3 : ℤ) ^ (max p q) := by
          have hle : 9 * w ≤ w * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) := by
            have := mul_le_mul_of_nonneg_left hdiff9 hw.le
            linarith [this]
          linarith [hle, hprod, h2dP]
        constructor
        · rw [hwabs]; linarith [h9, hw]
        · intro _; exact h9
    · -- q > p + m: K > 0 large factor, same sign: 17w < 2^q
      set u := q - (p + m) with hu_def
      have hu1 : 1 ≤ u := by omega
      set F := (3 : ℤ) ^ a * (2 : ℤ) ^ u - 1 with hF_def
      have hF17 : 17 ≤ F := by
        have h3a : (9 : ℤ) ≤ (3 : ℤ) ^ a := pow_three_ge ha2
        have h2u : (2 : ℤ) ≤ (2 : ℤ) ^ u := by
          calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
            _ ≤ (2 : ℤ) ^ u := pow_le_pow_right₀ (by norm_num) hu1
        rw [hF_def]
        nlinarith [h3a, h2u, pow_pos (show (0:ℤ) < 3 by norm_num) a,
          pow_pos (show (0:ℤ) < 2 by norm_num) u]
      have hKfac : K = (2 : ℤ) ^ (p + m) * F := by
        rw [hK_def, hF_def, hu_def]
        have hsum : p + m + (q - (p + m)) = q := by omega
        conv_lhs => rw [← hsum, pow_add]
        ring
      have h17 : 17 * w < (2 : ℤ) ^ q := by
        have h1 : (17 * w) * (2 : ℤ) ^ (p + m)
            < (2 : ℤ) ^ q * (2 : ℤ) ^ (p + m) := by
          have hle : (17 * w) * (2 : ℤ) ^ (p + m) ≤ w * K := by
            rw [hKfac]
            have hmul : w * (2 : ℤ) ^ (p + m) * 17
                ≤ w * (2 : ℤ) ^ (p + m) * F :=
              mul_le_mul_of_nonneg_left hF17
                (mul_nonneg hw.le (by positivity))
            have e1 : (17 * w) * (2 : ℤ) ^ (p + m)
                = w * (2 : ℤ) ^ (p + m) * 17 := by ring
            have e2 : w * ((2 : ℤ) ^ (p + m) * F)
                = w * (2 : ℤ) ^ (p + m) * F := by ring
            rw [e1, e2]
            exact hmul
          have hlt : w * K < (2 : ℤ) ^ q * (2 : ℤ) ^ (p + m) := by
            calc w * K < (2 : ℤ) ^ (q + d) := hsame
              _ ≤ (2 : ℤ) ^ (q + (p + m)) :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
              _ = (2 : ℤ) ^ q * (2 : ℤ) ^ (p + m) := by rw [pow_add]
          linarith
        exact lt_of_mul_lt_mul_right h1 (by positivity)
      have h2q3q : (2 : ℤ) ^ q ≤ (3 : ℤ) ^ q :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) q
      constructor
      · rw [hwabs]; linarith [h17, h2q3q, h3qP, hw]
      · intro _; linarith [h17, h2q3q, h3qP, hw]

end CollatzConjecture.SiblingSharpClock
