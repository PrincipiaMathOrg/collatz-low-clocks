import Mathlib

/-! # Comparing huge powers by verified floating-point squaring

`a ^ x < b ^ y` with exponents far beyond direct evaluation (say `2^103768467013 < 3^65470613321`)
is decided by square-and-multiply on a mantissa of about 129 bits and a binary exponent:
`lowPow b f n = (m, s)` with `m * 2^s ≤ b^n` (`lowPow_le`, rounding down) and
`highPow b f n = (m, s)` with `b^n ≤ m * 2^s` when `n < 2^f` (`le_highPow`, rounding up). The fuel
`f` bounds the bit length of the exponent. `check a x b y f` compares the two floating values and
`pow_lt_pow_of_check` turns `check … = true` (by `decide +kernel`, a few dozen multiplications of
260-bit numbers) into `a ^ x < b ^ y`. Take `x, y < 2^f`; the test is meant for powers of
comparable size. This packages the rounding chains written out by hand in
`Row314FirstDropHorizon`. -/

namespace CollatzConjecture.PowerCompare

/-- Bits dropped to keep about 129 leading bits. -/
def sh (t : ℕ) : ℕ := Nat.log2 t - 128

/-- Square, multiply by `b^d`, round down. -/
def lowStep (b d : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * x.1 * b ^ d) >>> sh (x.1 * x.1 * b ^ d), 2 * x.2 + sh (x.1 * x.1 * b ^ d))

/-- Square, multiply by `b^d`, round up. -/
def highStep (b d : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * x.1 * b ^ d + 2 ^ sh (x.1 * x.1 * b ^ d) - 1) >>> sh (x.1 * x.1 * b ^ d),
    2 * x.2 + sh (x.1 * x.1 * b ^ d))

/-- A floating lower bound `(m, s)`, `m * 2^s ≤ b^n`, by binary exponentiation with fuel `f`. -/
def lowPow (b : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | f + 1, n => if n = 0 then (1, 0) else lowStep b (n % 2) (lowPow b f (n / 2))

/-- A floating upper bound `(m, s)`, `b^n ≤ m * 2^s` for `n < 2^f`. -/
def highPow (b : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 0)
  | f + 1, n => if n = 0 then (1, 0) else highStep b (n % 2) (highPow b f (n / 2))

theorem low_core {b q m s d r : ℕ} (h : m * 2 ^ s ≤ b ^ q) :
    ((m * m * b ^ d) >>> r) * 2 ^ (2 * s + r) ≤ b ^ (2 * q + d) := by
  have h1 : ((m * m * b ^ d) >>> r) * 2 ^ r ≤ m * m * b ^ d := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_le_self _ _
  calc ((m * m * b ^ d) >>> r) * 2 ^ (2 * s + r)
      = ((m * m * b ^ d) >>> r) * 2 ^ r * (2 ^ s * 2 ^ s) := by ring
    _ ≤ m * m * b ^ d * (2 ^ s * 2 ^ s) := Nat.mul_le_mul_right _ h1
    _ = (m * 2 ^ s) * (m * 2 ^ s) * b ^ d := by ring
    _ ≤ b ^ q * b ^ q * b ^ d := Nat.mul_le_mul_right _ (Nat.mul_le_mul h h)
    _ = b ^ (2 * q + d) := by ring

theorem high_core {b q m s d r : ℕ} (h : b ^ q ≤ m * 2 ^ s) :
    b ^ (2 * q + d) ≤ ((m * m * b ^ d + 2 ^ r - 1) >>> r) * 2 ^ (2 * s + r) := by
  have h1 : m * m * b ^ d ≤ ((m * m * b ^ d + 2 ^ r - 1) >>> r) * 2 ^ r := by
    rw [Nat.shiftRight_eq_div_pow]
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    have h2 := (Nat.div_lt_iff_lt_mul hpos).1
      (Nat.lt_succ_self ((m * m * b ^ d + 2 ^ r - 1) / 2 ^ r))
    rw [Nat.succ_mul] at h2
    omega
  calc b ^ (2 * q + d) = b ^ q * b ^ q * b ^ d := by ring
    _ ≤ (m * 2 ^ s) * (m * 2 ^ s) * b ^ d := Nat.mul_le_mul_right _ (Nat.mul_le_mul h h)
    _ = m * m * b ^ d * (2 ^ s * 2 ^ s) := by ring
    _ ≤ ((m * m * b ^ d + 2 ^ r - 1) >>> r) * 2 ^ r * (2 ^ s * 2 ^ s) :=
        Nat.mul_le_mul_right _ h1
    _ = ((m * m * b ^ d + 2 ^ r - 1) >>> r) * 2 ^ (2 * s + r) := by ring

theorem lowPow_le (b : ℕ) : ∀ f n, (lowPow b f n).1 * 2 ^ (lowPow b f n).2 ≤ b ^ n
  | 0, n => by simp [lowPow]
  | f + 1, n => by
    by_cases hn : n = 0
    · subst hn
      simp [lowPow]
    · have h := low_core (d := n % 2)
        (r := sh ((lowPow b f (n / 2)).1 * (lowPow b f (n / 2)).1 * b ^ (n % 2)))
        (lowPow_le b f (n / 2))
      rw [Nat.div_add_mod] at h
      rw [lowPow, if_neg hn]
      exact h

theorem le_highPow (b : ℕ) :
    ∀ f n, n < 2 ^ f → b ^ n ≤ (highPow b f n).1 * 2 ^ (highPow b f n).2
  | 0, n, hn => by
    have h0 : n = 0 := by
      rw [pow_zero] at hn
      omega
    subst h0
    simp [highPow]
  | f + 1, n, hn => by
    by_cases h0 : n = 0
    · subst h0
      simp [highPow]
    · have h := high_core (d := n % 2)
        (r := sh ((highPow b f (n / 2)).1 * (highPow b f (n / 2)).1 * b ^ (n % 2)))
        (le_highPow b f (n / 2) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hn)))
      rw [Nat.div_add_mod] at h
      rw [highPow, if_neg h0]
      exact h

theorem lt_of_shift {A B s t : ℕ} (h : A * 2 ^ (s - t) < B * 2 ^ (t - s)) :
    A * 2 ^ s < B * 2 ^ t := by
  rcases le_total s t with hst | hst
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hst
    rw [Nat.sub_eq_zero_of_le hst, pow_zero, mul_one, Nat.add_sub_cancel_left] at h
    calc A * 2 ^ s < B * 2 ^ c * 2 ^ s := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos s)
      _ = B * 2 ^ (s + c) := by ring
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hst
    rw [Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le hst, pow_zero, mul_one] at h
    calc A * 2 ^ (t + c) = A * 2 ^ c * 2 ^ t := by ring
      _ < B * 2 ^ t := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos t)

/-- The floating comparison certifying `a ^ x < b ^ y`. -/
def check (a x b y f : ℕ) : Bool :=
  decide (x < 2 ^ f) && decide (y < 2 ^ f) &&
    decide ((highPow a f x).1 * 2 ^ ((highPow a f x).2 - (lowPow b f y).2) <
      (lowPow b f y).1 * 2 ^ ((lowPow b f y).2 - (highPow a f x).2))

theorem pow_lt_pow_of_check {a x b y f : ℕ} (h : check a x b y f = true) : a ^ x < b ^ y := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hx, -⟩, hlt⟩ := h
  exact lt_of_le_of_lt (le_highPow a f x hx) (lt_of_lt_of_le (lt_of_shift hlt) (lowPow_le b f y))

theorem two_pow_lt_three_pow : 2 ^ 103768467013 < 3 ^ 65470613321 :=
  pow_lt_pow_of_check (f := 40) (by decide +kernel)

end CollatzConjecture.PowerCompare
