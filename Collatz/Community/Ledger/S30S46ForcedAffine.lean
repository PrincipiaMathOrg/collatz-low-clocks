import Mathlib

/-!
S30/S46 forced shortcut steps, affine word form, exchange/max-c0, and the
c = 1 mod 4 criterion with cycle sign.  Corrected scope: the threshold
monotonicity and S30/S46 threshold-ratio claims in n-89fc35bee6 are false as
stated (n-ad91ad2a90, n-8c2e02f33d) and are NOT formalized here.  No S cover,
Gamma, or first-descent characterisation is claimed.
-/

namespace S30S46ForcedAffine

/-- Shortcut Collatz map on naturals. -/
def T (m : ℕ) : ℕ := if Even m then m / 2 else (3 * m + 1) / 2

/-- Parity word of the first `L` shortcut steps from `m`. -/
def word : ℕ → ℕ → List Bool
  | 0, _ => []
  | L + 1, m => decide (Odd m) :: word L (T m)

/-- Constant term `c0` of a parity word: an odd step at position `i`, the
`j`-th odd step, contributes `3^(o-1-j) * 2^i`.  Recursive form: the head
odd step contributes `3^(number of later odd steps)`, the tail is doubled. -/
def c0 : List Bool → ℕ
  | [] => 0
  | true :: w => 3 ^ (w.count true) + 2 * c0 w
  | false :: w => 2 * c0 w

theorem c0_cons_true (w : List Bool) :
    c0 (true :: w) = 3 ^ (w.count true) + 2 * c0 w := rfl

theorem c0_cons_false (w : List Bool) : c0 (false :: w) = 2 * c0 w := rfl

theorem c0_replicate_true (o : ℕ) :
    c0 (List.replicate o true) = 3 ^ o - 2 ^ o := by
  induction o with
  | zero => rfl
  | succ o ih =>
      have hcount : (List.replicate o true).count true = o := by simp
      have hle : 2 ^ o ≤ 3 ^ o := Nat.pow_le_pow_left (by norm_num) o
      simp only [List.replicate_succ, c0_cons_true, hcount, ih, pow_succ]
      omega

theorem c0_replicate_false_append (z : ℕ) (w : List Bool) :
    c0 (List.replicate z false ++ w) = 2 ^ z * c0 w := by
  induction z with
  | zero => simp
  | succ z ih => simp [List.replicate_succ, c0_cons_false, ih, pow_succ]; ring

theorem c0_append (u v : List Bool) :
    c0 (u ++ v) = 3 ^ (v.count true) * c0 u + 2 ^ u.length * c0 v := by
  induction u with
  | nil => simp [c0]
  | cons a u ih =>
      cases a with
      | false =>
          simp only [List.cons_append, c0_cons_false, ih, List.length_cons,
            pow_succ]
          ring
      | true =>
          have hcount : ((u ++ v).count true) = u.count true + v.count true := by
            simp [List.count_append]
          simp only [List.cons_append, c0_cons_true, hcount, ih,
            List.length_cons, pow_succ, pow_add]
          ring

/-- Exchange: swapping an adjacent `10` to `01` doubles the moved term;
`c0` increases by exactly `3^(count w)`. -/
theorem c0_exchange (w : List Bool) :
    c0 (false :: true :: w) = c0 (true :: false :: w) + 3 ^ (w.count true) := by
  simp only [c0_cons_false, c0_cons_true]
  have h : (false :: w).count true = w.count true := by simp
  rw [h]; ring

theorem c0_pos_of_count_pos {w : List Bool} (h : 0 < w.count true) :
    0 < c0 w := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
      cases a with
      | false =>
          simp only [c0_cons_false]
          have : 0 < w.count true := by simpa using h
          omega
      | true =>
          simp only [c0_cons_true]
          positivity

/-- Max-c0: for fixed length and odd count, `c0` is maximised by all the
even steps first and all the odd steps at the end (exchange argument). -/
theorem c0_le_max (w : List Bool) :
    c0 w ≤ c0 (List.replicate (w.length - w.count true) false ++
      List.replicate (w.count true) true) := by
  induction w with
  | nil => simp [c0]
  | cons a w ih =>
      have hcount_le : w.count true ≤ w.length := List.count_le_length
      cases a with
      | false =>
          have hcount : (false :: w).count true = w.count true := by simp
          have hlen : (false :: w).length - (false :: w).count true
              = (w.length - w.count true) + 1 := by
            simp only [List.length_cons, hcount]
            omega
          rw [hlen, hcount]
          simp only [List.replicate_succ, List.cons_append, c0_cons_false]
          omega
      | true =>
          have hlen : (true :: w).length - (true :: w).count true
              = w.length - w.count true := by simp
          have hcount : (true :: w).count true = w.count true + 1 := by simp
          rw [hlen, hcount, c0_replicate_false_append, c0_replicate_true,
            c0_cons_true]
          have hle : 2 ^ (w.count true) ≤ 3 ^ (w.count true) :=
            Nat.pow_le_pow_left (by norm_num) _
          have hmax : c0 w ≤ 2 ^ (w.length - w.count true) *
              (3 ^ (w.count true) - 2 ^ (w.count true)) := by
            have := ih
            rwa [c0_replicate_false_append, c0_replicate_true] at this
          have hA : 1 ≤ 2 ^ (w.length - w.count true) :=
            Nat.one_le_pow _ _ (by norm_num)
          simp only [pow_succ]
          have hAB : 3 ^ (w.count true) ≤
              2 ^ (w.length - w.count true) * 3 ^ (w.count true) :=
            Nat.le_mul_of_pos_left _ (by positivity)
          have hle2 : 2 ^ (w.count true) * 2 ≤ 3 ^ (w.count true) * 3 :=
            Nat.mul_le_mul hle (by norm_num)
          have hexp : (2 : ℤ) ^ (w.length - w.count true) *
                ((3 : ℤ) ^ (w.count true) * 3 - (2 : ℤ) ^ (w.count true) * 2)
              = 2 * ((2 : ℤ) ^ (w.length - w.count true) *
                  ((3 : ℤ) ^ (w.count true) - (2 : ℤ) ^ (w.count true)))
                + (2 : ℤ) ^ (w.length - w.count true) * (3 : ℤ) ^ (w.count true) := by
            ring
          zify [hle, hle2] at hmax ⊢
          have hABz : (3 : ℤ) ^ (w.count true) ≤
              (2 : ℤ) ^ (w.length - w.count true) * (3 : ℤ) ^ (w.count true) := by
            exact_mod_cast hAB
          nlinarith [hmax, hABz, hexp]

/-- Max-c0 with a forced odd prefix of length `f`: forced `1`s, then `0`s,
then the remaining `1`s at the end maximise `c0`. -/
theorem c0_le_max_forced (f : ℕ) (v : List Bool) :
    c0 (List.replicate f true ++ v) ≤
      c0 (List.replicate f true ++
        (List.replicate (v.length - v.count true) false ++
          List.replicate (v.count true) true)) := by
  have hmaxcount :
      (List.replicate (v.length - v.count true) false ++
        List.replicate (v.count true) true).count true = v.count true := by
    simp [List.count_append, List.count_replicate]
  rw [c0_append, c0_append, hmaxcount]
  have h := c0_le_max v
  have hlen : (List.replicate f true).length = f := by simp
  rw [hlen]
  have := Nat.mul_le_mul_left (2 ^ f) h
  omega

theorem word_length (L m : ℕ) : (word L m).length = L := by
  induction L generalizing m with
  | zero => rfl
  | succ L ih => simp [word, ih]

/-- Affine form: `2^L * T^[L] m = 3^o * m + c0 (word L m)`, where `o` is
the number of odd steps. -/
theorem affine (L m : ℕ) :
    2 ^ L * T^[L] m = 3 ^ ((word L m).count true) * m + c0 (word L m) := by
  induction L generalizing m with
  | zero => simp [word, c0]
  | succ L ih =>
      have hiter : T^[L + 1] m = T^[L] (T m) := by rw [Function.iterate_add_apply]; simp
      rw [hiter, pow_succ]
      have h := ih (T m)
      show 2 ^ L * 2 * T^[L] (T m) = _
      have h2 : 2 ^ L * 2 * T^[L] (T m)
          = 2 * (3 ^ ((word L (T m)).count true) * T m + c0 (word L (T m))) := by
        rw [← h]; ring
      rw [h2]
      by_cases hm : Even m
      · have hbit : decide (Odd m) = false := by
          simp [Nat.not_odd_iff_even.mpr hm]
        have hT : 2 * T m = m := by
          have hm2 := hm
          obtain ⟨k, hk⟩ := hm2
          unfold T; rw [if_pos hm]; omega
        simp only [word, hbit, c0_cons_false]
        have hcount : (false :: word L (T m)).count true
            = (word L (T m)).count true := by simp
        rw [hcount]
        linear_combination (3 ^ ((word L (T m)).count true)) * hT
      · have hodd : Odd m := Nat.not_even_iff_odd.mp hm
        have hbit : decide (Odd m) = true := by simp [hodd]
        have hT : 2 * T m = 3 * m + 1 := by
          obtain ⟨k, hk⟩ := hodd
          unfold T; rw [if_neg hm]; omega
        simp only [word, hbit, c0_cons_true]
        have hcount : (true :: word L (T m)).count true
            = (word L (T m)).count true + 1 := by simp
        rw [hcount, pow_succ]
        linear_combination (3 ^ ((word L (T m)).count true)) * hT

/-- S30: `m = 7 mod 12` forces two odd shortcut steps. -/
theorem s30_forced {m : ℕ} (hm : m % 12 = 7) : Odd m ∧ Odd (T m) := by
  obtain ⟨k, hk⟩ : ∃ k, m = 12 * k + 7 := ⟨m / 12, by omega⟩
  subst hk
  clear hm
  have hT : T (12 * k + 7) = 18 * k + 11 := by
    unfold T
    rw [if_neg (by rintro ⟨a, ha⟩; omega)]
    omega
  rw [hT]
  exact ⟨⟨6 * k + 3, by ring⟩, ⟨9 * k + 5, by ring⟩⟩

/-- S46: `m = 15 mod 24` forces three odd shortcut steps. -/
theorem s46_forced {m : ℕ} (hm : m % 24 = 15) :
    Odd m ∧ Odd (T m) ∧ Odd (T (T m)) := by
  obtain ⟨k, hk⟩ : ∃ k, m = 24 * k + 15 := ⟨m / 24, by omega⟩
  subst hk
  clear hm
  have hT : T (24 * k + 15) = 36 * k + 23 := by
    unfold T
    rw [if_neg (by rintro ⟨a, ha⟩; omega)]
    omega
  have hTT : T (T (24 * k + 15)) = 54 * k + 35 := by
    rw [hT]
    unfold T
    rw [if_neg (by rintro ⟨a, ha⟩; omega)]
    omega
  have hTT2 : T (36 * k + 23) = 54 * k + 35 := by rw [← hT]; exact hTT
  rw [hT, hTT2]
  exact ⟨⟨12 * k + 7, by ring⟩, ⟨18 * k + 11, by ring⟩, ⟨27 * k + 17, by ring⟩⟩

/-- Contrast: `m = 1 mod 4`, `m > 1`: `T m` is even and
`T (T m) = (3m+1)/4 < m`. -/
theorem one_mod_four_descent {m : ℕ} (hm : m % 4 = 1) (hm1 : 1 < m) :
    Even (T m) ∧ T (T m) = (3 * m + 1) / 4 ∧ T (T m) < m := by
  obtain ⟨k, hk⟩ : ∃ k, m = 4 * k + 1 := ⟨m / 4, by omega⟩
  subst hk
  clear hm
  have hk1 : 1 ≤ k := by omega
  have hT : T (4 * k + 1) = 6 * k + 2 := by
    unfold T
    rw [if_neg (by rintro ⟨a, ha⟩; omega)]
    omega
  have hTT : T (T (4 * k + 1)) = 3 * k + 1 := by
    rw [hT]
    unfold T
    rw [if_pos ⟨3 * k + 1, by ring⟩]
    omega
  have hTT2 : T (6 * k + 2) = 3 * k + 1 := by rw [← hT]; exact hTT
  rw [hT, hTT2]
  exact ⟨⟨3 * k + 1, by ring⟩, by omega, by omega⟩

/-- Odd-constant shortcut map `T_c` on integers. -/
def Tc (c n : ℤ) : ℤ := if Even n then n / 2 else (3 * n + c) / 2

def wordC (c : ℤ) : ℕ → ℤ → List Bool
  | 0, _ => []
  | L + 1, n => decide (Odd n) :: wordC c L (Tc c n)

/-- Affine form for `T_c` with `c` odd:
`2^L * T_c^[L] n = 3^o * n + c * c0`. -/
theorem affineC {c : ℤ} (hc : Odd c) (L : ℕ) (n : ℤ) :
    (2 : ℤ) ^ L * (Tc c)^[L] n
      = 3 ^ ((wordC c L n).count true) * n + c * (c0 (wordC c L n) : ℤ) := by
  induction L generalizing n with
  | zero => simp [wordC, c0]
  | succ L ih =>
      have hiter : (Tc c)^[L + 1] n = (Tc c)^[L] (Tc c n) :=
        by rw [Function.iterate_add_apply]; simp
      rw [hiter, pow_succ]
      have h := ih (Tc c n)
      have h2 : (2 : ℤ) ^ L * 2 * (Tc c)^[L] (Tc c n)
          = 2 * (3 ^ ((wordC c L (Tc c n)).count true) * Tc c n
              + c * (c0 (wordC c L (Tc c n)) : ℤ)) := by
        rw [← h]; ring
      rw [h2]
      by_cases hn : Even n
      · have hbit : decide (Odd n) = false := by
          simp [Int.not_odd_iff_even.mpr hn]
        have hT : 2 * Tc c n = n := by
          have hn2 := hn
          obtain ⟨k, hk⟩ := hn2
          unfold Tc; rw [if_pos hn]; omega
        simp only [wordC, hbit, c0_cons_false]
        have hcount : (false :: wordC c L (Tc c n)).count true
            = (wordC c L (Tc c n)).count true := by simp
        rw [hcount]
        push_cast
        linear_combination (3 ^ ((wordC c L (Tc c n)).count true) : ℤ) * hT
      · have hodd : Odd n := Int.not_even_iff_odd.mp hn
        have hbit : decide (Odd n) = true := by simp [hodd]
        have hT : 2 * Tc c n = 3 * n + c := by
          unfold Tc; rw [if_neg hn]
          obtain ⟨a, ha⟩ := hodd
          have hc2 := hc
          obtain ⟨b, hb⟩ := hc2
          omega
        simp only [wordC, hbit, c0_cons_true]
        have hcount : (true :: wordC c L (Tc c n)).count true
            = (wordC c L (Tc c n)).count true + 1 := by simp
        rw [hcount, pow_succ]
        push_cast
        linear_combination (3 ^ ((wordC c L (Tc c n)).count true) : ℤ) * hT

/-- Forced-step criterion: for `n = 3 mod 4` (covers S30 and S46) and odd
`c`, `T_c n` is odd iff `c = 1 mod 4`.  So `+1` and `+5` preserve the
forced step; `-1` and `+3` destroy it. -/
theorem tc_odd_iff {c n : ℤ} (hc : Odd c) (hn : n % 4 = 3) :
    Odd (Tc c n) ↔ c % 4 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
  obtain ⟨q, hq⟩ := hc
  subst hk
  clear hn
  subst hq
  have hT : Tc (2 * q + 1) (4 * k + 3) = 6 * k + q + 5 := by
    unfold Tc
    rw [if_neg (by rintro ⟨a, ha⟩; omega)]
    omega
  rw [hT]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h
    omega
  · intro h
    have hq2 : ∃ r : ℤ, q = 2 * r := ⟨q / 2, by omega⟩
    obtain ⟨r, hr⟩ := hq2
    exact ⟨3 * k + r + 2, by omega⟩

/-- Cycle sign: a positive cycle of `T_c` (`c` odd) with `o > 0` odd steps
forces `3^o < 2^L` if `c > 0` and `2^L < 3^o` if `c < 0`. -/
theorem cycle_sign {c : ℤ} (hc : Odd c) {L : ℕ} {m : ℤ}
    (hm : 0 < m) (hcycle : (Tc c)^[L] m = m)
    (ho : 0 < (wordC c L m).count true) :
    (0 < c → 3 ^ ((wordC c L m).count true) < 2 ^ L) ∧
    (c < 0 → 2 ^ L < 3 ^ ((wordC c L m).count true)) := by
  have h := affineC hc L m
  rw [hcycle] at h
  have hc0 : (0 : ℤ) < (c0 (wordC c L m) : ℤ) := by
    exact_mod_cast c0_pos_of_count_pos ho
  constructor
  · intro hcpos
    have hpos : (0 : ℤ) < ((2 : ℤ) ^ L - 3 ^ ((wordC c L m).count true)) * m := by
      nlinarith [h, mul_pos hcpos hc0]
    have : (3 : ℤ) ^ ((wordC c L m).count true) < (2 : ℤ) ^ L := by
      nlinarith [hpos, hm]
    exact_mod_cast this
  · intro hcneg
    have hneg : ((2 : ℤ) ^ L - 3 ^ ((wordC c L m).count true)) * m < 0 := by
      nlinarith [h, mul_neg_of_neg_of_pos hcneg hc0]
    have : (2 : ℤ) ^ L < (3 : ℤ) ^ ((wordC c L m).count true) := by
      nlinarith [hneg, hm]
    exact_mod_cast this

end S30S46ForcedAffine
