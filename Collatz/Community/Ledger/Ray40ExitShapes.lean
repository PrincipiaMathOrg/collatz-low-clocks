import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
Normalized ray-40 exit shapes and exact phrase tables: arithmetic core
(part `lean-73516655f86a`, triage classification `n-0b16f3c3b0`,
findings `n-d3fbb53d1f` and `n-38cfb03646`, JulianJuan).

The normalized pair is `(s, 9s + 2)` under the shortcut step `T`.
This file proves uniformly in the parameters:

* `s = 6 + 8h`: three steps take the pair to the adjacent pair
  `(8 + 9h, 7 + 9h)`; with `z = 7 + 9h`, the refinement
  `z = 11 + 128t` gives the aligned contact parameter
  `d = 1 + 9t` with `128d = 9z + 29`, `d ≡ 1 (mod 9)` and
  `10d ≤ z`; if `z` is odd the adjacent pair takes one more step
  to `(r + 1, 3r + 2)`, `r = (z - 1)/2`.
* `s = 4^j * t`: at clock `2j` the pair is exactly
  `(t, 3^(j+2) * t + 2)`; the phase condition `3 ∣ 4^(j+1) * t + 1`
  forces `t ≡ 2 (mod 3)`.
* The full-row interval inequality
  `5 * K * A * 196609 * 3^(L+v) ≤ 32 * 4^L * 2^v` persists in `L`,
  and the uniform sufficient depth `L ≥ 5128 + ⌈3v/2⌉` follows from
  the exact test at `L = 5128, v = 0` (explicit hypothesis).
* The 17 exact phrase rows for `h = ν₂(s) = 2, …, 18`: with the
  word operations `D` (double), `I` (`n ↦ (2n-1)/3`), `F`
  (`n ↦ 4n+1`), `J` (`n ↦ (n-1)/4`), `H` (halve) and `O`
  (ordinary odd step) acting on affine forms `(a * d + b) / den` over the integers,
  the lower word sends `d` to `(P * d + Q) / R` and the upper word
  sends `9d - 1` to `3^(h/2+2) * ((P * d + Q) / R) + 2`, cross-multiplied
  coefficient by coefficient.  Every row phase is `1 (mod 9)`, below its ternary
  modulus, and the denominator divides the modulus; the binary unit
  condition `11 * d ≡ 2 (mod 2^64)` forces `d ≡ 2 (mod 4)`.

Explicit remaining inputs, not proved here: the identification of
the normalized pair with the actual ray-40 buyer/wallet at the
physical cutoff `n = 114 + ⌈v/4⌉` (resp. `116 + ⌈v/4⌉` for the
phrase rows), the aligned-contact and G-return/Interior-entry-0
fee-one receipts, the exact interval test at `L = 5128` for the
actual constants `K, A`, the word domain conditions at actual
CRT-affine `d` (replayed exactly in Python on CRT representatives,
not formalized here), and the lift to `Row314Ray40ThreeGates`
Source exclusion at actual rank.  Per the critic steer on this
part, a ray-40 payment in any case proves `¬Live` on its class and
does not by itself change `Remaining`.  This arithmetic core alone
discharges neither callback and does not prove Collatz.
-/
namespace Ray40ExitShapes

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iterated shortcut step. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (T n)

theorem T_even {n : Nat} (h : n % 2 = 0) : T n = n / 2 := by unfold T; rw [if_pos h]

theorem T_odd {n : Nat} (h : n % 2 ≠ 0) : T n = (3 * n + 1) / 2 := by unfold T; rw [if_neg h]

theorem iter_add (a b n : Nat) : iter (a + b) n = iter b (iter a n) := by
  induction a generalizing n with
  | zero => simp [iter]
  | succ a ih =>
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e]
    show iter (a + b) (T n) = iter b (iter a (T n))
    exact ih (T n)

/-- The `s = 6 + 8h` branch: three steps to the adjacent pair. -/
theorem exit_six_mod_eight (h : Nat) :
    iter 3 (6 + 8 * h) = 8 + 9 * h ∧
    iter 3 (9 * (6 + 8 * h) + 2) = 7 + 9 * h := by
  constructor
  · have s1 : T (6 + 8 * h) = 3 + 4 * h := by
      rw [T_even (by omega)]; omega
    have s2 : T (3 + 4 * h) = 5 + 6 * h := by
      rw [T_odd (by omega)]; omega
    have s3 : T (5 + 6 * h) = 8 + 9 * h := by
      rw [T_odd (by omega)]; omega
    show T (T (T (6 + 8 * h))) = 8 + 9 * h
    rw [s1, s2, s3]
  · have s1 : T (9 * (6 + 8 * h) + 2) = 28 + 36 * h := by
      rw [T_even (by omega)]; omega
    have s2 : T (28 + 36 * h) = 14 + 18 * h := by
      rw [T_even (by omega)]; omega
    have s3 : T (14 + 18 * h) = 7 + 9 * h := by
      rw [T_even (by omega)]; omega
    show T (T (T (9 * (6 + 8 * h) + 2))) = 7 + 9 * h
    rw [s1, s2, s3]

/-- The aligned refinement `z = 11 + 128t` of the adjacent pair. -/
theorem aligned_contact (t : Nat) :
    128 * (1 + 9 * t) = 9 * (11 + 128 * t) + 29 ∧
    (1 + 9 * t) % 9 = 1 ∧
    10 * (1 + 9 * t) ≤ 11 + 128 * t := by
  refine ⟨by ring, by omega, by omega⟩

/-- If `z = 7 + 9h` is odd, one more step of the adjacent pair. -/
theorem adjacent_step (z r : Nat) (hz : z = 2 * r + 1) :
    T (z + 1) = r + 1 ∧ T z = 3 * r + 2 := by
  subst hz
  constructor
  · rw [T_even (by omega)]; omega
  · rw [T_odd (by omega)]; omega

/-- Two steps of the pair `(4s, 9 * (4s) + 2)`. -/
theorem pair_step (s : Nat) :
    iter 2 (4 * s) = s ∧ iter 2 (9 * (4 * s) + 2) = 27 * s + 2 := by
  constructor
  · have s1 : T (4 * s) = 2 * s := by
      rw [T_even (by omega)]; omega
    have s2 : T (2 * s) = s := by
      rw [T_even (by omega)]; omega
    show T (T (4 * s)) = s
    rw [s1, s2]
  · have s1 : T (9 * (4 * s) + 2) = 18 * s + 1 := by
      rw [T_even (by omega)]; omega
    have s2 : T (18 * s + 1) = 27 * s + 2 := by
      rw [T_odd (by omega)]; omega
    show T (T (9 * (4 * s) + 2)) = 27 * s + 2
    rw [s1, s2]

/-- Generalized pair after `2m` steps, `m ≤ j`. -/
theorem pair_after (j m t : Nat) (hm : m ≤ j) :
    iter (2 * m) (4 ^ j * t) = 4 ^ (j - m) * t ∧
    iter (2 * m) (9 * (4 ^ j * t) + 2) = 3 ^ (m + 2) * (4 ^ (j - m) * t) + 2 := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
    have hm' : m ≤ j := Nat.le_of_succ_le hm
    obtain ⟨hlo, hup⟩ := ih hm'
    have hjm : j - m = (j - (m + 1)) + 1 := by omega
    have e1 : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [e1, iter_add, iter_add, hlo, hup]
    constructor
    · -- lower: T^2 (4^(j-m) * t) = 4^(j-m-1) * t
      conv_lhs => rw [hjm]
      have s1 : T (4 ^ ((j - (m + 1)) + 1) * t) = 2 * (4 ^ (j - (m + 1)) * t) := by
        rw [T_even (by rw [pow_succ, show 4 ^ (j - (m + 1)) * 4 * t = 2 * (2 * (4 ^ (j - (m + 1)) * t)) by ring]; omega), pow_succ,
          show 4 ^ (j - (m + 1)) * 4 * t = 2 * (2 * (4 ^ (j - (m + 1)) * t)) by ring,
          Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      have s2 : T (2 * (4 ^ (j - (m + 1)) * t)) = 4 ^ (j - (m + 1)) * t := by
        rw [T_even (by omega), Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      show T (T (4 ^ ((j - (m + 1)) + 1) * t)) = 4 ^ (j - (m + 1)) * t
      rw [s1, s2]
    · -- upper: T^2 (3^(m+2) * (4^(j-m) * t) + 2)
      conv_lhs => rw [hjm]
      have key : ∀ A B : Nat, T (A * (4 * B) + 2) = A * (2 * B) + 1 ∧
          T (A * (2 * B) + 1) = 3 * A * B + 2 := by
        intro A B
        constructor
        · rw [T_even (by rw [show A * (4 * B) + 2 = 2 * (A * (2 * B) + 1) by ring]; omega),
            show A * (4 * B) + 2 = 2 * (A * (2 * B) + 1) by ring,
            Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
        · rw [T_odd (by rw [show A * (2 * B) + 1 = 2 * (A * B) + 1 by ring]; omega),
            show 3 * (A * (2 * B) + 1) + 1 = 2 * (3 * A * B + 2) by ring,
            Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      obtain ⟨k1, k2⟩ := key (3 ^ (m + 2)) (4 ^ (j - (m + 1)) * t)
      have eB : 4 ^ ((j - (m + 1)) + 1) * t = 4 * (4 ^ (j - (m + 1)) * t) := by
        rw [pow_succ]; ring
      have eA : 3 ^ (m + 1 + 2) * (4 ^ (j - (m + 1)) * t)
          = 3 * 3 ^ (m + 2) * (4 ^ (j - (m + 1)) * t) := by
        have e : m + 1 + 2 = (m + 2) + 1 := by ring
        rw [e, pow_succ']
      show T (T (3 ^ (m + 2) * (4 ^ ((j - (m + 1)) + 1) * t) + 2)) = _
      rw [eB, k1, k2, eA]

/-- The `s = 4^j * t` branch at clock `2j`. -/
theorem exit_four_pow (j t : Nat) :
    iter (2 * j) (4 ^ j * t) = t ∧
    iter (2 * j) (9 * (4 ^ j * t) + 2) = 3 ^ (j + 2) * t + 2 := by
  obtain ⟨hlo, hup⟩ := pair_after j j t (Nat.le_refl j)
  simp only [Nat.sub_self, pow_zero, one_mul] at hlo hup
  exact ⟨hlo, hup⟩

theorem four_pow_mod_three (j : Nat) : 4 ^ (j + 1) % 3 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : (4 : Nat) ^ (j + 1 + 1) = 4 * 4 ^ (j + 1) := by
      rw [pow_succ']
    rw [e, Nat.mul_mod, ih]

/-- The phase condition forces `t ≡ 2 (mod 3)`. -/
theorem phase_two_mod_three (j t : Nat) (h : 3 ∣ 4 ^ (j + 1) * t + 1) :
    t % 3 = 2 := by
  obtain ⟨k, hk⟩ := h
  have hmul := Nat.mul_mod (4 ^ (j + 1)) t 3
  rw [four_pow_mod_three] at hmul
  have hzero : (4 ^ (j + 1) * t + 1) % 3 = 0 := by
    rw [hk]; exact Nat.mul_mod_right 3 k
  have ht : t % 3 < 3 := Nat.mod_lt t (by norm_num)
  omega

/-- The full-row interval inequality. -/
def IntervalIneq (K A L v : Nat) : Prop :=
  5 * K * A * 196609 * 3 ^ (L + v) ≤ 32 * 4 ^ L * 2 ^ v

/-- The interval inequality persists when `L` grows by one. -/
theorem interval_persist {K A L v : Nat} (h : IntervalIneq K A L v) :
    IntervalIneq K A (L + 1) v := by
  unfold IntervalIneq at *
  have e1 : L + 1 + v = (L + v) + 1 := by ring
  rw [e1, pow_succ, pow_succ]
  have h3 := Nat.mul_le_mul_left 3 h
  have eL : 5 * K * A * 196609 * (3 ^ (L + v) * 3)
      = 3 * (5 * K * A * 196609 * 3 ^ (L + v)) := by ring
  have eR : 32 * (4 ^ L * 4) * 2 ^ v = 4 * (32 * 4 ^ L * 2 ^ v) := by ring
  rw [eL, eR]
  exact le_trans h3 (Nat.mul_le_mul_right _ (by norm_num))

/-- Exponent core, `v = 1` case. -/
theorem exponent_core_one (d : Nat) (hd : 2 ≤ d) :
    3 ^ (d + 1) ≤ 2 ^ (2 * d + 1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd2 : d = 1
    · subst hd2; norm_num
    · have hd' : 2 ≤ d := by omega
      have ih' := ih hd'
      have e1 : d + 1 + 1 = (d + 1) + 1 := by ring
      have e2 : 2 * (d + 1) + 1 = (2 * d + 1) + 2 := by ring
      rw [e1, e2, pow_succ, pow_add]
      calc 3 ^ (d + 1) * 3 ≤ 2 ^ (2 * d + 1) * 3 :=
            Nat.mul_le_mul_right 3 ih'
        _ ≤ 2 ^ (2 * d + 1) * 2 ^ 2 := by
            apply Nat.mul_le_mul_left
            norm_num
        _ = 2 ^ (2 * d + 1 + 2) := (pow_add 2 (2 * d + 1) 2).symm

set_option maxRecDepth 8192

/-- Exponent core of the uniform depth bound: if `2d ≥ 3v` then
`3^(d+v) ≤ 2^(2d+v)`.  Induction step `(d, v) ↦ (d+3, v+2)`
multiplies the left side by `243` and the right by `256`. -/
theorem exponent_core_aux : ∀ N d v : Nat, d ≤ N → 3 * v ≤ 2 * d →
    3 ^ (d + v) ≤ 2 ^ (2 * d + v) := by
  intro N
  induction N with
  | zero =>
    intro d v hd h
    have : d = 0 ∧ v = 0 := by omega
    obtain ⟨rfl, rfl⟩ := this
    norm_num
  | succ N ih =>
    intro d v hd h
    by_cases hv : v ≤ 1
    · interval_cases v
      · simp only [Nat.add_zero]
        calc 3 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by norm_num) d
          _ = 2 ^ (2 * d) := by
              rw [show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_mul]
      · exact exponent_core_one d (by omega)
    · have hv2 : 2 ≤ v := by omega
      have hd3 : 3 ≤ d := by omega
      have ih' := ih (d - 3) (v - 2) (by omega) (by omega)
      have e1 : d + v = (d - 3 + (v - 2)) + 5 := by omega
      have e2 : 2 * d + v = (2 * (d - 3) + (v - 2)) + 8 := by omega
      rw [e1, e2, pow_add (3 : Nat) _ 5, pow_add (2 : Nat) _ 8]
      calc 3 ^ (d - 3 + (v - 2)) * 3 ^ 5
          ≤ 2 ^ (2 * (d - 3) + (v - 2)) * 3 ^ 5 :=
            Nat.mul_le_mul_right _ ih'
        _ ≤ 2 ^ (2 * (d - 3) + (v - 2)) * 2 ^ 8 := by
            apply Nat.mul_le_mul_left
            norm_num

theorem exponent_core (d v : Nat) (h : 3 * v ≤ 2 * d) :
    3 ^ (d + v) ≤ 2 ^ (2 * d + v) :=
  exponent_core_aux d d v (Nat.le_refl d) h

/-- Uniform sufficient depth: the exact test at `L = 5128, v = 0`
(explicit hypothesis) gives the interval inequality at every
`L ≥ 5128 + ⌈3v/2⌉`, stated as `3v ≤ 2 * (L - 5128)`. -/
theorem interval_uniform {K A L v : Nat}
    (htest : IntervalIneq K A 5128 0)
    (hL : 5128 ≤ L) (hdepth : 3 * v ≤ 2 * (L - 5128)) :
    IntervalIneq K A L v := by
  unfold IntervalIneq at *
  simp only [Nat.add_zero, pow_zero, mul_one] at htest
  obtain ⟨d, rfl⟩ : ∃ d, L = 5128 + d := ⟨L - 5128, by omega⟩
  simp only [Nat.add_sub_cancel_left] at hdepth
  have hexp := exponent_core d v hdepth
  -- 3^(5128+d+v) = 3^5128 * 3^(d+v); 4^(5128+d) * 2^v = 4^5128 * 2^(2d+v)
  have e1 : 5128 + d + v = 5128 + (d + v) := by ring
  have e2 : (4 : Nat) ^ (5128 + d) * 2 ^ v = 4 ^ 5128 * 2 ^ (2 * d + v) := by
    rw [pow_add]
    have : (4 : Nat) ^ d * 2 ^ v = 2 ^ (2 * d + v) := by
      rw [show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    calc 4 ^ 5128 * 4 ^ d * 2 ^ v = 4 ^ 5128 * (4 ^ d * 2 ^ v) := by ring
      _ = 4 ^ 5128 * 2 ^ (2 * d + v) := by rw [this]
  rw [e1, pow_add]
  calc 5 * K * A * 196609 * (3 ^ 5128 * 3 ^ (d + v))
      = (5 * K * A * 196609 * 3 ^ 5128) * 3 ^ (d + v) := by ring
    _ ≤ (32 * 4 ^ 5128) * 2 ^ (2 * d + v) :=
        Nat.mul_le_mul htest hexp
    _ = 32 * (4 ^ 5128 * 2 ^ (2 * d + v)) := by ring
    _ = 32 * 4 ^ (5128 + d) * 2 ^ v := by rw [← e2]; ring

/-- Affine form `(a * d + b) / den` with integer coefficients. -/
structure Affine where
  a : Int
  b : Int
  den : Nat
deriving DecidableEq, Repr

/-- Word operations on affine forms. -/
inductive Op where
  | D | I | F | J | H | O
deriving DecidableEq, Repr

/-- Apply one word operation to an affine form. -/
def applyOp : Op → Affine → Affine
  | Op.D, x => ⟨2 * x.a, 2 * x.b, x.den⟩
  | Op.I, x => ⟨2 * x.a, 2 * x.b - x.den, 3 * x.den⟩
  | Op.F, x => ⟨4 * x.a, 4 * x.b + x.den, x.den⟩
  | Op.J, x => ⟨x.a, x.b - x.den, 4 * x.den⟩
  | Op.H, x => ⟨x.a, x.b, 2 * x.den⟩
  | Op.O, x => ⟨3 * x.a, 3 * x.b + x.den, 2 * x.den⟩

/-- Apply a word, read left to right. -/
def applyWord : List Op → Affine → Affine
  | [], x => x
  | op :: rest, x => applyWord rest (applyOp op x)

/-- One exact phrase-table row. -/
structure Row where
  h : Nat
  P : Nat
  Q : Int
  R : Nat
  phase : Nat
  modulus : Nat
  wordL : List Op
  wordU : List Op
deriving DecidableEq, Repr

/-- The 17 exact rows for `h = 2, …, 18`
(`n-d3fbb53d1f`, `n-38cfb03646`). -/
def rows : List Row := [
  ⟨2, 256, -31, 27, 19, 27, [Op.D, Op.I, Op.F, Op.I, Op.F, Op.I], [Op.I, Op.F, Op.F, Op.F, Op.I]⟩,
  ⟨3, 8, -2, 3, 1, 9, [Op.D, Op.I, Op.D], [Op.J, Op.D, Op.D, Op.D, Op.D, Op.D]⟩,
  ⟨4, 1024, -79, 27, 1, 27, [Op.D, Op.I, Op.F, Op.I, Op.F, Op.F, Op.I], [Op.F, Op.F, Op.D, Op.I, Op.F, Op.F]⟩,
  ⟨5, 2048, -158, 27, 1, 27, [Op.D, Op.I, Op.F, Op.I, Op.F, Op.F, Op.I, Op.D], [Op.F, Op.F, Op.D, Op.I, Op.F, Op.D, Op.D, Op.D]⟩,
  ⟨6, 4096, -685, 243, 154, 243, [Op.D, Op.I, Op.F, Op.I, Op.F, Op.I, Op.D, Op.I, Op.D, Op.I], [Op.I, Op.I, Op.F, Op.F, Op.F, Op.F, Op.F]⟩,
  ⟨7, 8192, -1370, 243, 154, 243, [Op.D, Op.I, Op.F, Op.I, Op.F, Op.I, Op.D, Op.I, Op.D, Op.I, Op.D], [Op.I, Op.I, Op.F, Op.F, Op.F, Op.F, Op.D, Op.D, Op.D]⟩,
  ⟨8, 8192, -911, 243, 46, 243, [Op.D, Op.I, Op.F, Op.I, Op.F, Op.I, Op.F, Op.D, Op.I, Op.I], [Op.I, Op.F, Op.F, Op.F, Op.F, Op.F, Op.F]⟩,
  ⟨9, 16384, -1822, 243, 46, 243, [Op.D, Op.I, Op.F, Op.I, Op.F, Op.I, Op.F, Op.D, Op.I, Op.I, Op.D], [Op.I, Op.F, Op.F, Op.F, Op.F, Op.F, Op.D, Op.D, Op.D]⟩,
  ⟨10, 4096, 1313, 729, 343, 729, [Op.H, Op.F, Op.F, Op.D, Op.I, Op.I, Op.D, Op.I, Op.I, Op.I, Op.D, Op.I], [Op.J, Op.J, Op.O, Op.F, Op.F, Op.F, Op.F, Op.F, Op.F, Op.I, Op.D, Op.I, Op.F]⟩,
  ⟨11, 16384, -1858, 2187, 136, 2187, [Op.H, Op.F, Op.F, Op.D, Op.I, Op.I, Op.I, Op.I, Op.I, Op.I, Op.I, Op.F, Op.D], [Op.I, Op.F, Op.F, Op.F, Op.I, Op.I, Op.F, Op.F, Op.F, Op.O]⟩,
  ⟨12, 262144, -58285, 6561, 4879, 6561, [Op.D, Op.I, Op.F, Op.I, Op.F, Op.I, Op.I, Op.I, Op.F, Op.D, Op.I, Op.I, Op.F, Op.I], [Op.J, Op.D, Op.I, Op.F, Op.F, Op.F, Op.F, Op.F, Op.D, Op.I, Op.F, Op.F, Op.F]⟩,
  ⟨13, 16384, -1858, 6561, 4510, 6561, [Op.H, Op.F, Op.F, Op.F, Op.I, Op.I, Op.I, Op.I, Op.I, Op.I, Op.I, Op.I, Op.D], [Op.I, Op.F, Op.F, Op.F, Op.I, Op.I, Op.F, Op.F, Op.F, Op.O]⟩,
  ⟨14, 2097152, -699173, 177147, 50788, 177147, [Op.D, Op.I, Op.F, Op.I, Op.F, Op.F, Op.I, Op.I, Op.I, Op.I, Op.I, Op.D, Op.I, Op.I, Op.D, Op.I, Op.D, Op.I], [Op.J, Op.D, Op.I, Op.I, Op.F, Op.F, Op.F, Op.F, Op.F, Op.F, Op.D, Op.I, Op.F, Op.D, Op.I, Op.F]⟩,
  ⟨15, 2097152, -233018, 6561, 5914, 6561, [Op.D, Op.I, Op.F, Op.I, Op.F, Op.F, Op.I, Op.I, Op.D, Op.I, Op.D, Op.I, Op.D, Op.I, Op.F, Op.I, Op.D], [Op.I, Op.F, Op.F, Op.F, Op.F, Op.F, Op.F, Op.F, Op.F, Op.F, Op.D, Op.D]⟩,
  ⟨16, 524288, -116525, 59049, 50662, 59049, [Op.D, Op.I, Op.F, Op.I, Op.F, Op.F, Op.D, Op.I, Op.I, Op.I, Op.I, Op.I, Op.I, Op.D, Op.I, Op.I], [Op.J, Op.D, Op.I, Op.F, Op.F, Op.F, Op.F, Op.F, Op.F, Op.I, Op.F, Op.F, Op.F]⟩,
  ⟨17, 262144, -87382, 19683, 8704, 19683, [Op.D, Op.I, Op.F, Op.I, Op.I, Op.F, Op.F, Op.I, Op.I, Op.I, Op.D, Op.I, Op.I, Op.I, Op.D], [Op.J, Op.D, Op.I, Op.I, Op.F, Op.F, Op.F, Op.F, Op.F, Op.F, Op.F, Op.F, Op.F, Op.O]⟩,
  ⟨18, 524288, -60077, 177147, 156088, 177147, [Op.H, Op.F, Op.F, Op.D, Op.I, Op.I, Op.I, Op.F, Op.I, Op.I, Op.I, Op.I, Op.D, Op.I, Op.I, Op.I, Op.D, Op.I], [Op.I, Op.F, Op.F, Op.D, Op.I, Op.F, Op.F, Op.F, Op.F, Op.F, Op.F]⟩

]

/-- The table has exactly the rows `h = 2, …, 18`. -/
theorem rows_h : rows.map Row.h = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] := by
  decide +kernel

/-- Every row phase is `1 (mod 9)`, below its modulus, and the
denominator divides the modulus. -/
theorem rows_phase : ∀ r ∈ rows,
    r.phase % 9 = 1 ∧ r.phase < r.modulus ∧ r.R ∣ r.modulus ∧ 9 ∣ r.modulus := by
  decide +kernel

/-- Endpoint affine identities for every phrase row, cross-multiplied:
the lower word sends `d` to `(P * d + Q) / R` and the upper word sends
`9d - 1` to `3^(h/2+2) * ((P * d + Q) / R) + 2`. -/
theorem rows_endpoints : ∀ r ∈ rows,
    (applyWord r.wordL ⟨1, 0, 1⟩).a * r.R = r.P * (applyWord r.wordL ⟨1, 0, 1⟩).den ∧
    (applyWord r.wordL ⟨1, 0, 1⟩).b * r.R = r.Q * (applyWord r.wordL ⟨1, 0, 1⟩).den ∧
    (applyWord r.wordU ⟨9, -1, 1⟩).a * r.R =
      3 ^ (r.h / 2 + 2) * r.P * (applyWord r.wordU ⟨9, -1, 1⟩).den ∧
    (applyWord r.wordU ⟨9, -1, 1⟩).b * r.R =
      (3 ^ (r.h / 2 + 2) * r.Q + 2 * r.R) * (applyWord r.wordU ⟨9, -1, 1⟩).den := by
  decide +kernel

/-- The binary unit condition forces `d ≡ 2 (mod 4)`. -/
theorem unit_two_mod_four_of_dvd {d M : Nat} (hM : 4 ∣ M)
    (h : (11 * d) % M = 2) : d % 4 = 2 := by
  obtain ⟨u, hu⟩ := hM
  obtain ⟨q, hq⟩ : ∃ q, 11 * d = M * q + 2 := by
    refine ⟨11 * d / M, ?_⟩
    have hdiv := Nat.div_add_mod (11 * d) M
    rw [h] at hdiv
    omega
  rw [hu, mul_assoc] at hq
  obtain ⟨X, hX⟩ : ∃ X, 11 * d = 4 * X + 2 := ⟨u * q, hq⟩
  omega

theorem unit_two_mod_four (d : Nat) (h : (11 * d) % 2 ^ 64 = 2) :
    d % 4 = 2 := by
  apply unit_two_mod_four_of_dvd _ h
  refine ⟨2 ^ 62, ?_⟩
  calc (2 : Nat) ^ 64 = 2 ^ (2 + 62) := rfl
    _ = 2 ^ 2 * 2 ^ 62 := pow_add 2 2 62
    _ = 4 * 2 ^ 62 := by norm_num

/-- A row phase congruence gives `d ≡ 1 (mod 9)`. -/
theorem phase_one_mod_nine {d : Nat} {r : Row} (hr : r ∈ rows)
    (hd : d % r.modulus = r.phase) : d % 9 = 1 := by
  obtain ⟨hphase, -, -, h9⟩ := rows_phase r hr
  have hmod : d % 9 = r.phase % 9 := by
    rw [← hd]
    exact (Nat.mod_mod_of_dvd d h9).symm
  rw [hmod, hphase]


end Ray40ExitShapes
