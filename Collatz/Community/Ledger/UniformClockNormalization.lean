/- Uniform clock normalization criterion and ray-40 stock-price
   exclusion (part lean-42366501cd3a, triage classification
   n-0b16f3c3b0, source n-1b05f60d09, extending
   RayFortyClockRigidity.rigidity).

   T is the shortcut Collatz step.  An affine form a + s*z with
   s > 0 has a first odd-slope clock d where s = 2^d * u with u
   odd: the parity pattern of the first d steps is independent of
   z, so iter d (a + s*z) is again affine, with odd slope.
   `strip d a s` is that normalized form, computed by stripping
   one factor of 2 from the slope per step.

   Main criterion: two positive-slope affine forms meet at some
   fixed pair of clocks for every z iff their normalized
   (first odd-slope) forms are identical.

   Corollary: a whole-class affiliate c with 288 | s(c) whose
   either arm meets a root of odd slope 3^J, J >= 30, at fixed
   clocks has s(c) >= 603979776, so an unmarked stock fee of at
   least 2^65 per unit slope cannot fit the ray-40 buyer slope
   346266997912240128 at the original 2^30 tariff (slope form).

   This removes one expensive-helper search branch only.  It pays
   no buyer, discharges neither callback, and does not prove
   Collatz.  Cheap helpers, variable clocks, and deeper
   subclasses remain open, as in the source note. -/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace UniformClockNormalization

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 2 + oddCount n (T x)

theorem T_even_form (q w : Nat) : T (2 * q + 2 * w) = q + w := by
  unfold T
  rw [ite_eq_left (by omega)]
  have : (2 * q + 2 * w) / 2 = q + w := by
    rw [show 2 * q + 2 * w = 2 * (q + w) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  exact this

theorem T_odd_form (q w : Nat) : T (2 * q + 1 + 2 * w) = 3 * q + 2 + 3 * w := by
  unfold T
  rw [ite_eq_right (by omega)]
  have : (3 * (2 * q + 1 + 2 * w) + 1) / 2 = 3 * q + 2 + 3 * w := by
    rw [show 3 * (2 * q + 1 + 2 * w) + 1 = 2 * (3 * q + 2 + 3 * w) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  exact this

/-- Strip `d` factors of 2 from the slope: one shortcut step of
    the affine form, valid while the slope is even so the parity
    is the constant parity of the intercept. -/
def strip : Nat → Nat → Nat → Nat × Nat
  | 0, a, s => (a, s)
  | d + 1, a, s =>
      if a % 2 = 0 then strip d (a / 2) (s / 2)
      else strip d ((3 * a + 1) / 2) (3 * s / 2)

theorem iter_add (m n x : Nat) : iter (m + n) x = iter n (iter m x) := by
  induction m generalizing x with
  | zero => simp [iter]
  | succ m ih =>
      have h : m + 1 + n = (m + n) + 1 := by omega
      rw [h]
      show iter (m + n) (T x) = iter n (iter m (T x))
      exact ih (T x)

/-- Shifting the input by a multiple of 2^m shifts the m-th
    iterate by 3^(odd count) times the quotient, and does not
    change the odd count. -/
theorem iter_shift (m x w : Nat) :
    iter m (x + 2 ^ m * w) = iter m x + 3 ^ oddCount m x * w ∧
    oddCount m (x + 2 ^ m * w) = oddCount m x := by
  induction m generalizing x w with
  | zero => simp [iter, oddCount]
  | succ m ih =>
      have hpar : (x + 2 ^ (m + 1) * w) % 2 = x % 2 := by
        have : 2 ^ (m + 1) * w % 2 = 0 := by
          rw [show 2 ^ (m + 1) * w = 2 * (2 ^ m * w) by rw [pow_succ]; ring]
          exact Nat.mul_mod_right 2 _
        omega
      by_cases hx : x % 2 = 0
      · obtain ⟨q, rfl⟩ : ∃ q, x = 2 * q := ⟨x / 2, by omega⟩
        have hT : T (2 * q + 2 ^ (m + 1) * w) = q + 2 ^ m * w := by
          rw [pow_succ, show 2 * q + 2 ^ m * 2 * w
              = 2 * q + 2 * (2 ^ m * w) by ring, T_even_form]
        have hT2 : T (2 * q) = q := by
          have h := T_even_form q 0
          simpa using h
        show iter m (T (2 * q + 2 ^ (m + 1) * w)) = _ ∧ _
        rw [hT]
        constructor
        · have h1 := (ih (x := q) (w := w)).1
          rw [h1]
          show iter m q + 3 ^ oddCount m q * w
              = iter m (T (2 * q)) + 3 ^ oddCount (m + 1) (2 * q) * w
          rw [hT2]
          have hodd : oddCount (m + 1) (2 * q) = oddCount m q := by
            simp [oddCount, hT2]
          rw [hodd]
        · have h1 := (ih (x := q) (w := w)).2
          simp [oddCount, hpar, hT, hT2, h1]
      · obtain ⟨q, rfl⟩ : ∃ q, x = 2 * q + 1 := ⟨x / 2, by omega⟩
        have hT : T (2 * q + 1 + 2 ^ (m + 1) * w)
            = (3 * q + 2) + 2 ^ m * (3 * w) := by
          rw [pow_succ, show 2 * q + 1 + 2 ^ m * 2 * w
              = 2 * q + 1 + 2 * (2 ^ m * w) by ring, T_odd_form]
          ring
        have hT2 : T (2 * q + 1) = 3 * q + 2 := by
          unfold T
          rw [ite_eq_right (by omega)]
          omega
        show iter m (T (2 * q + 1 + 2 ^ (m + 1) * w)) = _ ∧ _
        rw [hT]
        constructor
        · have := (ih (x := 3 * q + 2) (w := 3 * w)).1
          rw [hT2] at *
          have hodd : oddCount (m + 1) (2 * q + 1)
              = 1 + oddCount m (3 * q + 2) := by
            have hT3 : T (2 * q + 1) = 3 * q + 2 := by
              have h := T_odd_form q 0
              simpa using h
            show (2 * q + 1) % 2 + oddCount m (T (2 * q + 1))
                = 1 + oddCount m (3 * q + 2)
            rw [hT3]
            omega
          rw [hodd]
          have hpow : (3 : Nat) ^ (1 + oddCount m (3 * q + 2))
              = 3 * 3 ^ oddCount m (3 * q + 2) := by
            rw [pow_add]; simp
          rw [hpow, this]
          show iter m (3 * q + 2) + 3 ^ oddCount m (3 * q + 2) * (3 * w)
              = iter m (T (2 * q + 1)) + 3 * 3 ^ oddCount m (3 * q + 2) * w
          have hT3 : T (2 * q + 1) = 3 * q + 2 := T_odd_form q 0
          rw [hT3]
          ring
        · have := (ih (x := 3 * q + 2) (w := 3 * w)).2
          have hT3 : T (2 * q + 1) = 3 * q + 2 := by
            have h := T_odd_form q 0
            simpa using h
          simp [oddCount, hpar, hT, hT3, this]

theorem iter_of_dvd_pow {m x : Nat} (h : 2 ^ m ∣ x) :
    iter m x = x / 2 ^ m ∧ oddCount m x = 0 := by
  induction m generalizing x with
  | zero => simp [iter, oddCount]
  | succ m ih =>
      obtain ⟨k, hk⟩ := h
      have hTx : T x = 2 ^ m * k := by
        rw [hk, pow_succ, show 2 ^ m * 2 * k = 2 * (2 ^ m * k) + 2 * 0 by ring,
          T_even_form]
        simp
      obtain ⟨h1, h2⟩ := ih (x := T x) ⟨k, hTx⟩
      constructor
      · show iter m (T x) = x / 2 ^ (m + 1)
        rw [h1, hTx, hk, Nat.mul_div_cancel_left k (pow_pos (by norm_num : 0 < 2) m),
          Nat.mul_div_cancel_left k (pow_pos (by norm_num : 0 < 2) (m + 1))]
      · show x % 2 + oddCount m (T x) = 0
        rw [h2]
        have : x % 2 = 0 := by rw [hk, show 2 ^ (m + 1) * k = 2 * (2 ^ m * k) by rw [pow_succ]; ring]; omega
        omega

theorem iter_of_oddCount_zero {m x : Nat} (h : oddCount m x = 0) :
    iter m x = x / 2 ^ m ∧ 2 ^ m ∣ x := by
  induction m generalizing x with
  | zero => simp [iter]
  | succ m ih =>
      have hx : x % 2 = 0 := by
        have h1 : x % 2 + oddCount m (T x) = 0 := h
        omega
      have hrest : oddCount m (T x) = 0 := by
        have h1 : x % 2 + oddCount m (T x) = 0 := h
        omega
      have hTx : T x = x / 2 := by unfold T; rw [ite_eq_left hx]
      obtain ⟨h1, k, hk⟩ := ih hrest
      rw [hTx] at h1 hk
      have hxform : x = 2 ^ (m + 1) * k := by
        have h2 : x = 2 * (2 ^ m * k) := by omega
        rw [h2, pow_succ]
        ring
      constructor
      · show iter m (T x) = x / 2 ^ (m + 1)
        rw [hTx, h1, hk, hxform,
          Nat.mul_div_cancel_left k (pow_pos (by norm_num : 0 < 2) m),
          Nat.mul_div_cancel_left k (pow_pos (by norm_num : 0 < 2) (m + 1))]
      · exact ⟨k, hxform⟩

/-- An odd slope hits every residue mod 2^m, in particular the
    all-even residue: some R makes A + S*R divisible by 2^m. -/
theorem exists_dvd_pow_add_mul (m A S : Nat) (hS : S % 2 = 1) :
    ∃ R, 2 ^ m ∣ A + S * R := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
      obtain ⟨R, k, hk⟩ := ih
      by_cases hk2 : k % 2 = 0
      · obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
        refine ⟨R, t, ?_⟩
        rw [hk, pow_succ]
        ring
      · obtain ⟨t, ht⟩ : ∃ t, k + S = 2 * t := ⟨(k + S) / 2, by omega⟩
        refine ⟨R + 2 ^ m, t, ?_⟩
        have h1 : A + S * (R + 2 ^ m) = 2 ^ m * (k + S) := by
          have h2 : A + S * (R + 2 ^ m) = (A + S * R) + S * 2 ^ m := by ring
          rw [h2, hk]
          ring
        rw [h1, ht, pow_succ]
        ring

theorem strip_value {d a s : Nat} (h : 2 ^ d ∣ s) (z : Nat) :
    iter d (a + s * z) = (strip d a s).1 + (strip d a s).2 * z := by
  induction d generalizing a s with
  | zero => simp [iter, strip]
  | succ d ih =>
      obtain ⟨k, hk⟩ := h
      obtain ⟨s2, hs, hs2⟩ : ∃ s2, s = 2 * s2 ∧ s2 = 2 ^ d * k :=
        ⟨2 ^ d * k, by rw [hk, pow_succ]; ring, rfl⟩
      by_cases ha : a % 2 = 0
      · obtain ⟨q, rfl⟩ : ∃ q, a = 2 * q := ⟨a / 2, by omega⟩
        have hstep : T (2 * q + s * z) = q + s2 * z := by
          rw [hs, show 2 * q + 2 * s2 * z = 2 * q + 2 * (s2 * z) by ring,
            T_even_form]
        show iter d (T (2 * q + s * z)) = _
        rw [hstep, ih (s := s2) ⟨k, hs2⟩]
        have hstrip : strip (d + 1) (2 * q) s = strip d q s2 := by
          rw [hs]
          simp [strip]
        rw [hstrip]
      · obtain ⟨q, rfl⟩ : ∃ q, a = 2 * q + 1 := ⟨a / 2, by omega⟩
        have hstep : T (2 * q + 1 + s * z) = (3 * q + 2) + (3 * s2) * z := by
          rw [hs, show 2 * q + 1 + 2 * s2 * z = 2 * q + 1 + 2 * (s2 * z) by ring,
            T_odd_form]
          ring
        show iter d (T (2 * q + 1 + s * z)) = _
        rw [hstep, ih (s := 3 * s2) ⟨3 * k, by rw [hs2]; ring⟩]
        have hstrip : strip (d + 1) (2 * q + 1) s = strip d (3 * q + 2) (3 * s2) := by
          rw [hs]
          simp only [strip, show ¬ (2 * q + 1) % 2 = 0 by omega, ite_false]
          congr 1 <;> omega
        rw [hstrip]

theorem strip_slope {d a s : Nat} (h : 2 ^ d ∣ s) :
    ∃ o ≤ d, (strip d a s).2 * 2 ^ d = 3 ^ o * s := by
  induction d generalizing a s with
  | zero => exact ⟨0, le_refl 0, by simp [strip]⟩
  | succ d ih =>
      obtain ⟨k, hk⟩ := h
      obtain ⟨s2, hs, hs2⟩ : ∃ s2, s = 2 * s2 ∧ s2 = 2 ^ d * k :=
        ⟨2 ^ d * k, by rw [hk, pow_succ]; ring, rfl⟩
      by_cases ha : a % 2 = 0
      · obtain ⟨o, ho, h1⟩ := ih (a := a / 2) (s := s2) ⟨k, hs2⟩
        refine ⟨o, by omega, ?_⟩
        have hstrip : strip (d + 1) a s = strip d (a / 2) s2 := by
          rw [hs]
          simp [strip, ha]
        rw [hstrip, pow_succ, hs]
        have : (strip d (a / 2) s2).2 * (2 ^ d * 2)
            = ((strip d (a / 2) s2).2 * 2 ^ d) * 2 := by ring
        rw [this, h1]
        ring
      · obtain ⟨o, ho, h1⟩ := ih (a := (3 * a + 1) / 2) (s := 3 * s2)
          ⟨3 * k, by rw [hs2]; ring⟩
        refine ⟨o + 1, by omega, ?_⟩
        have hstrip : strip (d + 1) a s
            = strip d ((3 * a + 1) / 2) (3 * s2) := by
          rw [hs]
          simp only [strip, ha, ite_false]
          congr 1
          omega
        rw [hstrip, pow_succ, hs, pow_succ]
        have : (strip d ((3 * a + 1) / 2) (3 * s2)).2 * (2 ^ d * 2)
            = ((strip d ((3 * a + 1) / 2) (3 * s2)).2 * 2 ^ d) * 2 := by ring
        rw [this, h1]
        ring


theorem pow_three_odd (o : Nat) : (3 ^ o) % 2 = 1 := by
  induction o with
  | zero => simp
  | succ o ih => rw [pow_succ]; omega

theorem strip_slope_odd {d a s u : Nat} (hs : s = 2 ^ d * u) (hu : u % 2 = 1) :
    (strip d a s).2 % 2 = 1 ∧ ∃ o ≤ d, (strip d a s).2 = 3 ^ o * u := by
  obtain ⟨o, ho, h⟩ := strip_slope (a := a) (s := s) ⟨u, hs⟩
  have hslope : (strip d a s).2 = 3 ^ o * u := by
    apply Nat.mul_right_cancel (m := 2 ^ d) (pow_pos (by norm_num) d)
    rw [h, hs]
    ring
  refine ⟨?_, o, ho, hslope⟩
  rw [hslope]
  have h3 := pow_three_odd o
  obtain ⟨q, hq⟩ : ∃ q, 3 ^ o = 2 * q + 1 := ⟨3 ^ o / 2, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, u = 2 * r + 1 := ⟨u / 2, by omega⟩
  rw [hq, hr, show (2 * q + 1) * (2 * r + 1) = 2 * (2 * q * r + q + r) + 1 by ring]
  omega

theorem exists_odd_decomp : ∀ s : Nat, 0 < s →
    ∃ d u, s = 2 ^ d * u ∧ u % 2 = 1 := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
      intro hs
      by_cases hodd : s % 2 = 1
      · exact ⟨0, s, by simp, hodd⟩
      · obtain ⟨d, u, h1, h2⟩ := ih (s / 2) (by omega) (by omega)
        refine ⟨d + 1, u, ?_, h2⟩
        have hs2 : s = 2 * (s / 2) := by omega
        rw [hs2, h1, pow_succ]
        ring

theorem pow_two_mul_odd_eq {S T m n : Nat} (hS : S % 2 = 1) (hT : T % 2 = 1)
    (h : S * 2 ^ n = T * 2 ^ m) : m = n ∧ S = T := by
  rcases lt_trichotomy m n with hlt | heq | hgt
  · obtain ⟨k, hk⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
    rw [hk, pow_add] at h
    have h2 : S * 2 ^ (k + 1) = T := by
      apply Nat.mul_right_cancel (m := 2 ^ m) (pow_pos (by norm_num) m)
      calc (S * 2 ^ (k + 1)) * 2 ^ m = S * (2 ^ m * 2 ^ (k + 1)) := by ring
        _ = T * 2 ^ m := h
    have : (S * 2 ^ (k + 1)) % 2 = 0 := by
      rw [show S * 2 ^ (k + 1) = 2 * (S * 2 ^ k) by rw [pow_succ]; ring]
      exact Nat.mul_mod_right 2 _
    omega
  · refine ⟨heq, ?_⟩
    rw [← heq] at h
    exact Nat.mul_right_cancel (m := 2 ^ m) (pow_pos (by norm_num) m) h
  · obtain ⟨k, hk⟩ : ∃ k, m = n + (k + 1) := ⟨m - n - 1, by omega⟩
    rw [hk, pow_add] at h
    have h2 : S = T * 2 ^ (k + 1) := by
      apply Nat.mul_right_cancel (m := 2 ^ n) (pow_pos (by norm_num) n)
      calc S * 2 ^ n = T * (2 ^ n * 2 ^ (k + 1)) := h
        _ = (T * 2 ^ (k + 1)) * 2 ^ n := by ring
    have : (T * 2 ^ (k + 1)) % 2 = 0 := by
      rw [show T * 2 ^ (k + 1) = 2 * (T * 2 ^ k) by rw [pow_succ]; ring]
      exact Nat.mul_mod_right 2 _
    omega

/-- Odd-slope affine forms meeting at fixed clocks for every z
    have the same clock and are identical.  The all-even residue
    argument: on the cylinder where one form's prefix is all
    even, comparing the shift in z forces the odd counts on the
    other form to vanish; symmetrically both vanish. -/
theorem odd_slope_meeting_eq {A S B T m n : Nat}
    (hS : S % 2 = 1) (hT : T % 2 = 1)
    (hmeet : ∀ z, iter m (A + S * z) = iter n (B + T * z)) :
    m = n ∧ A = B ∧ S = T := by
  obtain ⟨R, hR⟩ := exists_dvd_pow_add_mul m A S hS
  have hdiff1 : S * 2 ^ n = 3 ^ oddCount n (B + T * R) * (T * 2 ^ m) := by
    have e1 := hmeet (R + 2 ^ (m + n))
    have e0 := hmeet R
    rw [show A + S * (R + 2 ^ (m + n)) = (A + S * R) + 2 ^ m * (S * 2 ^ n) by
          rw [pow_add]; ring,
        show B + T * (R + 2 ^ (m + n)) = (B + T * R) + 2 ^ n * (T * 2 ^ m) by
          rw [pow_add]; ring,
        (iter_shift m (A + S * R) (S * 2 ^ n)).1,
        (iter_shift n (B + T * R) (T * 2 ^ m)).1,
        (iter_of_dvd_pow hR).2] at e1
    simp at e1
    omega
  obtain ⟨R', hR'⟩ := exists_dvd_pow_add_mul n B T hT
  have hdiff2 : T * 2 ^ m = 3 ^ oddCount m (A + S * R') * (S * 2 ^ n) := by
    have e1 := hmeet (R' + 2 ^ (m + n))
    have e0 := hmeet R'
    rw [show A + S * (R' + 2 ^ (m + n)) = (A + S * R') + 2 ^ m * (S * 2 ^ n) by
          rw [pow_add]; ring,
        show B + T * (R' + 2 ^ (m + n)) = (B + T * R') + 2 ^ n * (T * 2 ^ m) by
          rw [pow_add]; ring,
        (iter_shift m (A + S * R') (S * 2 ^ n)).1,
        (iter_shift n (B + T * R') (T * 2 ^ m)).1,
        (iter_of_dvd_pow hR').2] at e1
    simp at e1
    omega
  have hodd0 : oddCount n (B + T * R) = 0 ∧ oddCount m (A + S * R') = 0 := by
    have hcomb : S * 2 ^ n
        = 3 ^ (oddCount n (B + T * R) + oddCount m (A + S * R')) * (S * 2 ^ n) := by
      calc S * 2 ^ n = 3 ^ oddCount n (B + T * R) * (T * 2 ^ m) := hdiff1
        _ = 3 ^ oddCount n (B + T * R)
            * (3 ^ oddCount m (A + S * R') * (S * 2 ^ n)) := by rw [hdiff2]
        _ = 3 ^ (oddCount n (B + T * R) + oddCount m (A + S * R'))
            * (S * 2 ^ n) := by rw [pow_add]; ring
    have hpos : 0 < S * 2 ^ n := by
      apply Nat.mul_pos (by omega) (pow_pos (by norm_num) n)
    have h1 : 3 ^ (oddCount n (B + T * R) + oddCount m (A + S * R')) = 1 := by
      apply Nat.mul_right_cancel (m := S * 2 ^ n) hpos
      rw [one_mul]
      exact hcomb.symm
    have h2 : oddCount n (B + T * R) + oddCount m (A + S * R') = 0 := by
      cases hsum : oddCount n (B + T * R) + oddCount m (A + S * R') with
      | zero => rfl
      | succ k =>
          rw [hsum, pow_succ] at h1
          have : 0 < 3 ^ k := pow_pos (by norm_num) k
          omega
    omega
  rw [hodd0.1] at hdiff1
  simp at hdiff1
  obtain ⟨hmn, hST⟩ := pow_two_mul_odd_eq hS hT hdiff1
  refine ⟨hmn, ?_, hST⟩
  subst hmn
  subst hST
  have e0 := hmeet R
  obtain ⟨hB, hdvdB⟩ := iter_of_oddCount_zero hodd0.1
  rw [(iter_of_dvd_pow hR).1, hB] at e0
  obtain ⟨k, hk⟩ := hR
  obtain ⟨l, hl⟩ := hdvdB
  rw [hk, hl, Nat.mul_div_cancel_left k (pow_pos (by norm_num) m),
    Nat.mul_div_cancel_left l (pow_pos (by norm_num) m)] at e0
  subst e0
  omega

theorem meeting_strip_eq {a s b t d e u v i j : Nat}
    (hs : s = 2 ^ d * u) (hu : u % 2 = 1)
    (ht : t = 2 ^ e * v) (hv : v % 2 = 1)
    (hmeet : ∀ z, iter i (a + s * z) = iter j (b + t * z)) :
    strip d a s = strip e b t := by
  have hS := (strip_slope_odd (a := a) hs hu).1
  have hT := (strip_slope_odd (a := b) ht hv).1
  have hmeetFG : ∀ z, iter (i + e) ((strip d a s).1 + (strip d a s).2 * z)
      = iter (j + d) ((strip e b t).1 + (strip e b t).2 * z) := by
    intro z
    rw [← strip_value ⟨u, hs⟩ z, ← strip_value ⟨v, ht⟩ z,
      ← iter_add, ← iter_add,
      show d + (i + e) = i + (d + e) by omega,
      show e + (j + d) = j + (d + e) by omega]
    have hshift := congrArg (iter (d + e)) (hmeet z)
    rwa [← iter_add, ← iter_add] at hshift
  obtain ⟨-, hA, hS'⟩ := odd_slope_meeting_eq hS hT hmeetFG
  exact Prod.ext hA hS'

/-- The uniform clock normalization criterion. -/
theorem criterion {a s b t : Nat} (hs : 0 < s) (ht : 0 < t) :
    (∃ i j, ∀ z, iter i (a + s * z) = iter j (b + t * z)) ↔
    ∃ d e, 2 ^ d ∣ s ∧ 2 ^ e ∣ t ∧ (strip d a s).2 % 2 = 1 ∧
      (strip e b t).2 % 2 = 1 ∧ strip d a s = strip e b t := by
  constructor
  · rintro ⟨i, j, hmeet⟩
    obtain ⟨d, u, hsu, hu⟩ := exists_odd_decomp s hs
    obtain ⟨e, v, htv, hv⟩ := exists_odd_decomp t ht
    exact ⟨d, e, ⟨u, hsu⟩, ⟨v, htv⟩, (strip_slope_odd (a := a) hsu hu).1,
      (strip_slope_odd (a := b) htv hv).1, meeting_strip_eq hsu hu htv hv hmeet⟩
  · rintro ⟨d, e, hd, he, -, -, hstrip⟩
    refine ⟨d, e, fun z => ?_⟩
    rw [strip_value hd z, strip_value he z, hstrip]

theorem pow_three_eq_of_mul_eq_pow {o u J : Nat} (h : 3 ^ o * u = 3 ^ J) :
    ∃ k, u = 3 ^ k ∧ o + k = J := by
  have hu : 0 < u := by
    by_contra hu
    simp at hu
    rw [hu] at h
    simp at h
    have : 0 < 3 ^ J := pow_pos (by norm_num) J
    omega
  have hoJ : o ≤ J := by
    by_contra hlt
    have hlt : J < o := by omega
    have h1 : 3 ^ J < 3 ^ o := pow_lt_pow_right₀ (by norm_num) hlt
    have h2 : 3 ^ o ≤ 3 ^ o * u := Nat.le_mul_of_pos_right _ hu
    omega
  refine ⟨J - o, ?_, by omega⟩
  apply Nat.mul_left_cancel (n := 3 ^ o) (pow_pos (by norm_num) o)
  rw [h, ← pow_add]
  congr 1
  omega

theorem three_not_dvd_pow_two (d : Nat) : ¬ 3 ∣ 2 ^ d := by
  induction d with
  | zero => decide
  | succ d ih =>
      intro h
      rw [pow_succ] at h
      obtain ⟨w, hw⟩ := h
      have hmod : (2 ^ d) % 3 ≠ 0 := by
        intro hm
        exact ih ⟨2 ^ d / 3, by omega⟩
      omega

theorem two_le_of_288_dvd {d k : Nat} (h : 288 ∣ 2 ^ d * 3 ^ k) : 2 ≤ k := by
  by_contra hk
  have hk : k < 2 := by omega
  have h9 : 9 ∣ 2 ^ d * 3 ^ k := dvd_trans (by norm_num) h
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · simp at h9
    exact three_not_dvd_pow_two d (dvd_trans (by norm_num) h9)
  · obtain ⟨w, hw⟩ := h9
    have h2 : 2 ^ d = 3 * w := by
      apply Nat.mul_right_cancel (m := 3) (by norm_num)
      calc 2 ^ d * 3 = 9 * w := hw
        _ = (3 * w) * 3 := by ring
    exact three_not_dvd_pow_two d ⟨w, h2⟩

theorem slope_ge_of_exp {d k : Nat} (hk : 2 ≤ k) (hdk : 28 ≤ d + k) :
    603979776 ≤ 2 ^ d * 3 ^ k := by
  by_cases hd : 26 ≤ d
  · obtain ⟨r, rfl⟩ : ∃ r, d = 26 + r := ⟨d - 26, by omega⟩
    have h1 : (9 : Nat) ≤ 2 ^ r * 3 ^ k := by
      have ha : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      have hb : 3 ^ 2 ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hk
      nlinarith
    calc (603979776 : Nat) = 2 ^ 26 * 9 := by norm_num
      _ ≤ 2 ^ 26 * (2 ^ r * 3 ^ k) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (26 + r) * 3 ^ k := by rw [pow_add]; ring
  · obtain ⟨r, hr⟩ : ∃ r, k = 28 - d + r := ⟨k - (28 - d), by omega⟩
    have h1 : 2 ^ (26 - d) ≤ 3 ^ (26 - d) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h2 : (1 : Nat) ≤ 3 ^ r := Nat.one_le_pow r 3 (by norm_num)
    calc (603979776 : Nat) = 9 * 2 ^ 26 := by norm_num
      _ = 9 * (2 ^ d * 2 ^ (26 - d)) := by
          rw [← pow_add]
          congr 2
          omega
      _ ≤ 9 * (2 ^ d * 3 ^ (26 - d) * 3 ^ r) := by
          apply Nat.mul_le_mul_left
          calc 2 ^ d * 2 ^ (26 - d) ≤ 2 ^ d * 3 ^ (26 - d) :=
                Nat.mul_le_mul_left _ h1
            _ ≤ 2 ^ d * 3 ^ (26 - d) * 3 ^ r :=
                Nat.le_mul_of_pos_right _ (by positivity)
      _ = 2 ^ d * 3 ^ k := by
          rw [hr, show 28 - d + r = 2 + (26 - d) + r by omega, pow_add, pow_add]
          ring

/-- Ray-40 stock-price exclusion, slope form: a whole-class
    affiliate with 288 | s whose either arm meets a root of odd
    slope 3^J, J >= 30, at fixed clocks has slope at least
    603979776. -/
theorem ray40_slope_ge {a s b J : Nat} (_ha : 0 < a) (hs : 0 < s)
    (h288 : 288 ∣ s) (hJ : 30 ≤ J)
    (hcontact :
      (∃ i j, ∀ z, iter i (a + s * z) = iter j (b + 3 ^ J * z)) ∨
      (∃ i j, ∀ z, iter i ((9 * a - 1) + 9 * s * z) = iter j (b + 3 ^ J * z))) :
    603979776 ≤ s := by
  obtain ⟨d, u, hsu, hu⟩ := exists_odd_decomp s hs
  have hroot_odd : (3 ^ J) % 2 = 1 := pow_three_odd J
  rcases hcontact with ⟨i, j, hmeet⟩ | ⟨i, j, hmeet⟩
  · have hstrip := meeting_strip_eq hsu hu (s := s) (t := 3 ^ J)
      (d := d) (e := 0) (u := u) (v := 3 ^ J) (by simp) hroot_odd hmeet
    have hslope : (strip d a s).2 = 3 ^ J := by
      have h := congrArg Prod.snd hstrip
      simpa [strip] using h
    obtain ⟨o, ho, hform⟩ := (strip_slope_odd (a := a) hsu hu).2
    rw [hform] at hslope
    obtain ⟨k, hk, hok⟩ := pow_three_eq_of_mul_eq_pow hslope
    have hk2 : 2 ≤ k := by
      apply two_le_of_288_dvd (d := d) (k := k)
      rw [← hk, ← hsu]
      exact h288
    have : s = 2 ^ d * 3 ^ k := by rw [hsu, hk]
    rw [this]
    exact slope_ge_of_exp hk2 (by omega)
  · have h9s : 9 * s = 2 ^ d * (9 * u) := by rw [hsu]; ring
    have h9u : (9 * u) % 2 = 1 := by
      obtain ⟨q, hq⟩ : ∃ q, u = 2 * q + 1 := ⟨u / 2, by omega⟩
      rw [hq]
      omega
    have hstrip := meeting_strip_eq h9s h9u (s := 9 * s) (t := 3 ^ J)
      (d := d) (e := 0) (u := 9 * u) (v := 3 ^ J) (by simp) hroot_odd hmeet
    have hslope : (strip d (9 * a - 1) (9 * s)).2 = 3 ^ J := by
      have h := congrArg Prod.snd hstrip
      simpa [strip] using h
    obtain ⟨o, ho, hform⟩ := (strip_slope_odd (a := 9 * a - 1) h9s h9u).2
    rw [hform] at hslope
    have hslope2 : 3 ^ (o + 2) * u = 3 ^ J := by
      have h : 3 ^ o * (9 * u) = 3 ^ (o + 2) * u := by
        rw [pow_add]
        ring
      rw [h] at hslope
      exact hslope
    obtain ⟨k, hk, hok⟩ := pow_three_eq_of_mul_eq_pow hslope2
    have hk2 : 2 ≤ k := by
      apply two_le_of_288_dvd (d := d) (k := k)
      rw [← hk, ← hsu]
      exact h288
    have : s = 2 ^ d * 3 ^ k := by rw [hsu, hk]
    rw [this]
    exact slope_ge_of_exp hk2 (by omega)

/-- An unmarked stock fee of at least 2^65 per unit slope cannot
    fit the ray-40 buyer slope 346266997912240128 at the original
    2^30 tariff, once the affiliate slope is at least 603979776. -/
theorem stock_fee_excluded {s : Nat} (hs : 603979776 ≤ s) :
    ¬ 2 ^ 65 * s ≤ 2 ^ 30 * 346266997912240128 := by
  intro h
  have h1 : 2 ^ 65 * 603979776 ≤ 2 ^ 65 * s := Nat.mul_le_mul_left _ hs
  norm_num at h1 h
  omega

#print axioms criterion
#print axioms ray40_slope_ge
#print axioms stock_fee_excluded

end UniformClockNormalization
