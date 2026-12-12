/-
Merge chain of note n-6a3b0c0d30: step function, size inequality, 23 absorbing words.
Part lean-028c2cd9f070 (asked for by @mali).  Self-contained: no Principia import.

The chain of the note lives on pairs `(e, r)` with `e : ℤ` and `r : ℚ`, subject to the
integrality invariant that `3 ^ max e 0 * r` is an integer `p`.  We carry the state as the
integer pair `(e, p)` and read `r` back off it with `val e p = p / 3 ^ e.toNat`.  The note's
four rational formulas are then theorems about `val` (`step_even_zero`, `step_even_one`,
`step_odd_zero`, `step_odd_one`), and each of them exhibits the integer witness for the
successor state, which is exactly the integrality claim.
-/
import Mathlib.Tactic

namespace CollatzConjecture
namespace MergeChain

set_option maxRecDepth 10000

/-! ### Powers of three -/

/-- `3 ^ k` as an integer. -/
def p3 (k : ℕ) : ℤ := 3 ^ k

theorem p3_zero : p3 0 = 1 := rfl

theorem p3_succ (k : ℕ) : p3 (k + 1) = 3 * p3 k := by
  unfold p3; rw [pow_succ]; ring

theorem p3_ge_one (k : ℕ) : 1 ≤ p3 k := by
  induction k with
  | zero => decide
  | succ n ih => rw [p3_succ]; omega

theorem p3_pos (k : ℕ) : 0 < p3 k := lt_of_lt_of_le one_pos (p3_ge_one k)

theorem p3_odd (k : ℕ) : p3 k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ n ih => rw [p3_succ]; omega

theorem p3_q_pos (k : ℕ) : (0:ℚ) < (p3 k : ℚ) := by exact_mod_cast p3_pos k

theorem p3_q_ge_one (k : ℕ) : (1:ℚ) ≤ (p3 k : ℚ) := by exact_mod_cast p3_ge_one k

/-- `(3:ℚ) ^ k` for an integer exponent `k`, as a quotient of two integer powers of three. -/
theorem zpow_three (k : ℤ) : (3:ℚ) ^ k = (p3 k.toNat : ℚ) / (p3 (-k).toNat : ℚ) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) := ⟨k.toNat, (Int.toNat_of_nonneg hk).symm⟩
    have h1 : ((n:ℤ)).toNat = n := by omega
    have h2 : (-(n:ℤ)).toNat = 0 := by omega
    rw [h1, h2, p3_zero, zpow_natCast]
    unfold p3; push_cast; ring
  · push_neg at hk
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -((n : ℤ) + 1) := by
      refine ⟨(-k - 1).toNat, ?_⟩
      have h : (0:ℤ) ≤ -k - 1 := by omega
      rw [Int.toNat_of_nonneg h]; ring
    have h1 : (-((n:ℤ) + 1)).toNat = 0 := by omega
    have h2 : (-(-((n:ℤ) + 1))).toNat = n + 1 := by omega
    rw [h1, h2, p3_zero, zpow_neg]
    have h3 : (3:ℚ) ^ ((n:ℤ) + 1) = (p3 (n + 1) : ℚ) := by
      rw [show ((n:ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      unfold p3; push_cast; ring
    rw [h3]
    have h4 := p3_q_pos (n + 1)
    field_simp
    norm_num

/-! ### States -/

/-- `val e p` is the rational `r` of the note: `r = p / 3 ^ max e 0`. -/
def val (e p : ℤ) : ℚ := (p : ℚ) / (p3 e.toNat : ℚ)

/-- `rho (e, r) = |r| * 3 ^ min e 0`, computed on the integer carrier as `|p| / 3 ^ |e|`. -/
def rho (e p : ℤ) : ℚ := |(p : ℚ)| / (p3 e.natAbs : ℚ)

/-- `rho` on the integer carrier is the note's `|r| * 3 ^ min e 0`. -/
theorem rho_eq (e p : ℤ) : |val e p| * (3:ℚ) ^ (min e 0) = rho e p := by
  unfold val rho
  rw [abs_div, zpow_three]
  by_cases he : 0 ≤ e
  · have h1 : min e 0 = 0 := min_eq_right he
    have h2 : e.natAbs = e.toNat := by omega
    have hA := p3_q_pos e.toNat
    rw [h1, h2, abs_of_pos hA]
    simp only [Int.toNat_zero, Int.neg_zero, p3_zero, Int.cast_one, div_one, mul_one]
  · push_neg at he
    have h1 : min e 0 = e := min_eq_left (le_of_lt he)
    have h2 : e.natAbs = (-e).toNat := by omega
    have h3 : e.toNat = 0 := by omega
    have hB := p3_q_pos (-e).toNat
    rw [h1, h2, h3, p3_zero]
    norm_num [div_eq_mul_inv]

/-! ### The 2-adic parity predicate -/

/-- `r` is 2-adically even: `r = 2 a / b` with `b` odd.  For a rational whose denominator is
a power of three this is exactly "the reduced numerator is even". -/
def TwoEven (r : ℚ) : Prop := ∃ a b : ℤ, b % 2 = 1 ∧ r * (b : ℚ) = 2 * (a : ℚ)

/-- The integer parity test used by `stepZ` is the 2-adic parity of the note's `r`. -/
theorem twoEven_val_iff (e p : ℤ) : TwoEven (val e p) ↔ p % 2 = 0 := by
  unfold TwoEven val
  have hA := p3_q_pos e.toNat
  have hAne : ((p3 e.toNat : ℚ)) ≠ 0 := ne_of_gt hA
  constructor
  · rintro ⟨a, b, hb, hab⟩
    rw [div_mul_eq_mul_div, div_eq_iff hAne] at hab
    have hz : p * b = 2 * a * p3 e.toNat := by exact_mod_cast hab
    have h0 : (p * b) % 2 = 0 := by
      rw [hz, show 2 * a * p3 e.toNat = 2 * (a * p3 e.toNat) by ring]
      exact Int.mul_emod_right 2 _
    rw [Int.mul_emod, hb] at h0
    omega
  · intro hp
    refine ⟨p / 2, p3 e.toNat, p3_odd e.toNat, ?_⟩
    have h2 : p = 2 * (p / 2) := by omega
    have hc : (p:ℚ) = 2 * ((p / 2 : ℤ) : ℚ) := by exact_mod_cast h2
    rw [div_mul_eq_mul_div, div_eq_iff hAne, ← hc]

/-! ### The step on the integer carrier -/

private def half (x : ℤ) : ℤ := x / 2

private theorem half_spec (x : ℤ) (hx : x % 2 = 0) : 2 * half x = x := by
  unfold half; omega

/-- One merge step of n-6a3b0c0d30 on the integer carrier `(e, p)`.
`b = false` is the bit `0` of the note and `b = true` is the bit `1`. -/
def stepZ (e p : ℤ) (b : Bool) : ℤ × ℤ :=
  if p % 2 = 0 then
    if b then (e, half (p + p3 e.toNat - p3 (-e).toNat))
         else (e, 3 * half p)
  else
    if b then (e - 1, if 1 ≤ e then half (p - 1) else 3 * half (p - p3 (-e).toNat))
         else (e + 1, if 0 ≤ e then 3 * half (p + p3 e.toNat) else half (p + 1))

theorem stepZ_fst_even (e p : ℤ) (h : p % 2 = 0) (b : Bool) : (stepZ e p b).1 = e := by
  unfold stepZ; rw [if_pos h]; cases b <;> rfl

theorem stepZ_fst_odd_false (e p : ℤ) (h : p % 2 ≠ 0) : (stepZ e p false).1 = e + 1 := by
  unfold stepZ; rw [if_neg h]; rfl

theorem stepZ_fst_odd_true (e p : ℤ) (h : p % 2 ≠ 0) : (stepZ e p true).1 = e - 1 := by
  unfold stepZ; rw [if_neg h]; rfl

private theorem snd_even_false (e p : ℤ) (h : p % 2 = 0) :
    (stepZ e p false).2 = 3 * half p := by unfold stepZ; rw [if_pos h]; rfl

private theorem snd_even_true (e p : ℤ) (h : p % 2 = 0) :
    (stepZ e p true).2 = half (p + p3 e.toNat - p3 (-e).toNat) := by
  unfold stepZ; rw [if_pos h]; rfl

private theorem snd_odd_false_nonneg (e p : ℤ) (h : p % 2 ≠ 0) (he : 0 ≤ e) :
    (stepZ e p false).2 = 3 * half (p + p3 e.toNat) := by
  unfold stepZ; rw [if_neg h]; simp only [if_pos he]; rfl

private theorem snd_odd_false_neg (e p : ℤ) (h : p % 2 ≠ 0) (he : ¬ (0 ≤ e)) :
    (stepZ e p false).2 = half (p + 1) := by
  unfold stepZ; rw [if_neg h]; simp only [if_neg he]; rfl

private theorem snd_odd_true_pos (e p : ℤ) (h : p % 2 ≠ 0) (he : 1 ≤ e) :
    (stepZ e p true).2 = half (p - 1) := by
  unfold stepZ; rw [if_neg h]; simp only [if_pos he]; rfl

private theorem snd_odd_true_nonpos (e p : ℤ) (h : p % 2 ≠ 0) (he : ¬ (1 ≤ e)) :
    (stepZ e p true).2 = 3 * half (p - p3 (-e).toNat) := by
  unfold stepZ; rw [if_neg h]; simp only [if_neg he]; rfl

/-! ### (1) Integrality: the note's four formulas land on `val` of the integer successor -/

theorem step_even_zero (e p : ℤ) (h : p % 2 = 0) :
    3 * val e p / 2 = val (stepZ e p false).1 (stepZ e p false).2 := by
  rw [stepZ_fst_even e p h false, snd_even_false e p h]
  unfold val
  have hA := p3_q_pos e.toNat
  have hAne : ((p3 e.toNat : ℚ)) ≠ 0 := ne_of_gt hA
  have hp : (p:ℚ) = 2 * ((half p : ℤ) : ℚ) := by exact_mod_cast (half_spec p h).symm
  rw [hp, show ((3 * half p : ℤ) : ℚ) = 3 * ((half p : ℤ) : ℚ) by push_cast; ring]
  field_simp

theorem step_even_one (e p : ℤ) (h : p % 2 = 0) :
    (val e p + 1 - (3:ℚ) ^ (-e)) / 2 = val (stepZ e p true).1 (stepZ e p true).2 := by
  have hoA := p3_odd e.toNat
  have hoB := p3_odd (-e).toNat
  have hev : (p + p3 e.toNat - p3 (-e).toNat) % 2 = 0 := by omega
  have hh := half_spec _ hev
  rw [stepZ_fst_even e p h true, snd_even_true e p h]
  unfold val
  have hA := p3_q_pos e.toNat
  have hB := p3_q_pos (-e).toNat
  have hAne : ((p3 e.toNat : ℚ)) ≠ 0 := ne_of_gt hA
  have hnn : (-(-e)).toNat = e.toNat := by omega
  rw [zpow_three, hnn]
  have key : 2 * ((half (p + p3 e.toNat - p3 (-e).toNat) : ℤ) : ℚ)
      = (p : ℚ) + (p3 e.toNat : ℚ) - (p3 (-e).toNat : ℚ) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) hh
  field_simp
  linarith [key]

theorem step_odd_zero (e p : ℤ) (h : p % 2 ≠ 0) :
    (val e p + 1) / 2 = val (stepZ e p false).1 (stepZ e p false).2 := by
  have ho := p3_odd e.toNat
  rw [stepZ_fst_odd_false e p h]
  by_cases he : 0 ≤ e
  · rw [snd_odd_false_nonneg e p h he]
    have hev : (p + p3 e.toNat) % 2 = 0 := by omega
    have hh := half_spec _ hev
    have hT : (e + 1).toNat = e.toNat + 1 := by omega
    unfold val
    rw [hT, p3_succ]
    have hA := p3_q_pos e.toNat
    have hAne : ((p3 e.toNat : ℚ)) ≠ 0 := ne_of_gt hA
    have key : 2 * ((half (p + p3 e.toNat) : ℤ) : ℚ) = (p : ℚ) + (p3 e.toNat : ℚ) := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) hh
    rw [show ((3 * half (p + p3 e.toNat) : ℤ) : ℚ)
        = 3 * ((half (p + p3 e.toNat) : ℤ) : ℚ) by push_cast; ring]
    push_cast
    field_simp
    linarith [key]
  · rw [snd_odd_false_neg e p h he]
    have hev : (p + 1) % 2 = 0 := by omega
    have hh := half_spec _ hev
    have hT : (e + 1).toNat = 0 := by omega
    have hT0 : e.toNat = 0 := by omega
    unfold val
    rw [hT, hT0, p3_zero]
    have key : 2 * ((half (p + 1) : ℤ) : ℚ) = (p : ℚ) + 1 := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) hh
    simp only [Int.cast_one, div_one]
    linarith [key]

theorem step_odd_one (e p : ℤ) (h : p % 2 ≠ 0) :
    (3/2 : ℚ) * (val e p - (3:ℚ) ^ (-e)) = val (stepZ e p true).1 (stepZ e p true).2 := by
  rw [stepZ_fst_odd_true e p h]
  have hnn : (-(-e)).toNat = e.toNat := by omega
  by_cases he : 1 ≤ e
  · rw [snd_odd_true_pos e p h he]
    have hev : (p - 1) % 2 = 0 := by omega
    have hh := half_spec _ hev
    have hT : e.toNat = (e - 1).toNat + 1 := by omega
    have hz : (-e).toNat = 0 := by omega
    unfold val
    rw [zpow_three, hz, hnn, p3_zero, hT, p3_succ]
    have hA := p3_q_pos (e - 1).toNat
    have hAne : ((p3 (e - 1).toNat : ℚ)) ≠ 0 := ne_of_gt hA
    have key : 2 * ((half (p - 1) : ℤ) : ℚ) = (p : ℚ) - 1 := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) hh
    push_cast
    field_simp
    linarith [key]
  · rw [snd_odd_true_nonpos e p h he]
    have hoB := p3_odd (-e).toNat
    have hev : (p - p3 (-e).toNat) % 2 = 0 := by omega
    have hh := half_spec _ hev
    have hT0 : e.toNat = 0 := by omega
    have hT1 : (e - 1).toNat = 0 := by omega
    unfold val
    rw [zpow_three, hnn, hT0, hT1, p3_zero]
    have key : 2 * ((half (p - p3 (-e).toNat) : ℤ) : ℚ) = (p : ℚ) - (p3 (-e).toNat : ℚ) := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) hh
    simp only [Int.cast_one, div_one]
    push_cast
    linarith [key]

/-! ### The odd branch never ties `|e'| = |e|` -/

/-- The note's size inequality splits the odd branch by `|e'| > |e|` against `|e'| < |e|`.
For an integer exponent there is no third case, so the split is exhaustive. -/
theorem natAbs_fst_ne (e p : ℤ) (b : Bool) (h : p % 2 ≠ 0) :
    (stepZ e p b).1.natAbs ≠ e.natAbs := by
  cases b
  · rw [stepZ_fst_odd_false e p h]; omega
  · rw [stepZ_fst_odd_true e p h]; omega

/-! ### (2) The size inequality -/

/-- The multiplier `M` of the note: `3/2` for a 2-adically even state with bit `0`, `1/2` for
an even state with bit `1`, `1/2` for an odd step that increases `|e|` and `3/2` for one that
decreases it (by `natAbs_fst_ne` there is no other odd case). -/
def mulM (e p : ℤ) (b : Bool) : ℚ :=
  if p % 2 = 0 then (if b then 1/2 else 3/2)
  else if e.natAbs < (stepZ e p b).1.natAbs then 1/2 else 3/2

/-- The single estimate behind all six cases.  `L = 3 ^ |e|`, `L' = 3 ^ |e'|`,
`2 y = C (x + D)`, `M` the note's multiplier. -/
private theorem size_core {x y L L' : ℚ} (C D M : ℚ)
    (hL : 0 < L) (hL' : 0 < L') (hC : 0 ≤ C)
    (hy : 2 * y = C * (x + D))
    (h1 : C * L ≤ 2 * M * L') (h2 : C * |D| ≤ L') :
    |y| / L' ≤ M * (|x| / L) + 1/2 := by
  have hLne : L ≠ 0 := ne_of_gt hL
  have hL'ne : L' ≠ 0 := ne_of_gt hL'
  have hpn : (0:ℚ) ≤ |x| := abs_nonneg x
  have htri : |x + D| ≤ |x| + |D| := by
    rcases abs_cases (x + D) with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
      rcases abs_cases x with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
        rcases abs_cases D with ⟨hc, hc'⟩ | ⟨hc, hc'⟩ <;> linarith
  have habs : 2 * |y| = C * |x + D| := by
    rw [show (2:ℚ) * |y| = |2 * y| by rw [abs_mul]; norm_num, hy, abs_mul, abs_of_nonneg hC]
  have hmt := mul_le_mul_of_nonneg_left htri hC
  have hstep : 2 * |y| ≤ C * |x| + L' := by nlinarith [habs, hmt, h2]
  have hmul : C * L * |x| ≤ 2 * M * L' * |x| := mul_le_mul_of_nonneg_right h1 hpn
  have hLs : L * (2 * |y|) ≤ L * (C * |x| + L') := mul_le_mul_of_nonneg_left hstep (le_of_lt hL)
  have main : 2 * L * |y| ≤ 2 * M * |x| * L' + L * L' := by nlinarith [hLs, hmul]
  rw [← sub_nonneg]
  have e1 : M * (|x| / L) + 1/2 - |y| / L'
      = (2 * M * |x| * L' + L * L' - 2 * L * |y|) / (2 * L * L') := by
    field_simp
  rw [e1]
  apply div_nonneg (by linarith [main])
  positivity

theorem size (e p : ℤ) (b : Bool) :
    rho (stepZ e p b).1 (stepZ e p b).2 ≤ mulM e p b * rho e p + 1/2 := by
  unfold mulM rho
  by_cases h : p % 2 = 0
  · rw [if_pos h, stepZ_fst_even e p h b]
    have hL := p3_q_pos e.natAbs
    have hL1 := p3_q_ge_one e.natAbs
    cases b
    · -- 2-adically even, bit 0 : C = 3, D = 0, L' = L, M = 3/2 (equality)
      rw [snd_even_false e p h]
      simp only [Bool.false_eq_true, if_false]
      have hh := half_spec p h
      refine size_core 3 0 (3/2) hL hL (by norm_num) ?_ (by linarith) (by rw [abs_zero]; linarith)
      have hz : (2 * (3 * half p) : ℤ) = 3 * (p + 0) := by linear_combination 3 * hh
      have : 2 * ((3 * half p : ℤ) : ℚ) = ((3 * (p + 0) : ℤ) : ℚ) := by exact_mod_cast hz
      rw [this]; push_cast; ring
    · -- 2-adically even, bit 1 : C = 1, D = 3^(e.toNat) - 3^((-e).toNat), |D| = L - 1, M = 1/2
      rw [snd_even_true e p h]
      simp only [if_true]
      have hoA := p3_odd e.toNat
      have hoB := p3_odd (-e).toNat
      have hev : (p + p3 e.toNat - p3 (-e).toNat) % 2 = 0 := by omega
      have hh := half_spec _ hev
      have hDabs : |(p3 e.toNat : ℚ) - (p3 (-e).toNat : ℚ)| = (p3 e.natAbs : ℚ) - 1 := by
        by_cases he : 0 ≤ e
        · have ha : e.natAbs = e.toNat := by omega
          have hb : (-e).toNat = 0 := by omega
          have h1' := p3_q_ge_one e.toNat
          rw [ha, hb, p3_zero]
          rw [abs_of_nonneg (by push_cast; linarith)]
          push_cast; ring
        · have ha : e.natAbs = (-e).toNat := by omega
          have hb : e.toNat = 0 := by omega
          have h1' := p3_q_ge_one (-e).toNat
          rw [ha, hb, p3_zero]
          rw [abs_of_nonpos (by push_cast; linarith)]
          push_cast; ring
      refine size_core 1 ((p3 e.toNat : ℚ) - (p3 (-e).toNat : ℚ)) (1/2) hL hL (by norm_num) ?_
        (by linarith) (by rw [one_mul, hDabs]; linarith)
      have hz : (2 * half (p + p3 e.toNat - p3 (-e).toNat) : ℤ)
          = 1 * (p + (p3 e.toNat - p3 (-e).toNat)) := by linear_combination hh
      have hq : 2 * ((half (p + p3 e.toNat - p3 (-e).toNat) : ℤ) : ℚ)
          = ((1 * (p + (p3 e.toNat - p3 (-e).toNat)) : ℤ) : ℚ) := by exact_mod_cast hz
      rw [hq]; push_cast; ring
  · rw [if_neg h]
    cases b
    · rw [stepZ_fst_odd_false e p h]
      have ho := p3_odd e.toNat
      by_cases he : 0 ≤ e
      · -- e ≥ 0 : |e'| = |e| + 1, M = 1/2, C = 3, D = 3^|e|, L' = 3 L
        have hlt : e.natAbs < (e + 1).natAbs := by omega
        rw [if_pos hlt, snd_odd_false_nonneg e p h he]
        have hev : (p + p3 e.toNat) % 2 = 0 := by omega
        have hh := half_spec _ hev
        have hNa : e.natAbs = e.toNat := by omega
        have hNs : (e + 1).natAbs = e.natAbs + 1 := by omega
        have hrel : (p3 (e + 1).natAbs : ℚ) = 3 * (p3 e.natAbs : ℚ) := by
          rw [hNs, p3_succ]; push_cast; ring
        have hL := p3_q_pos e.natAbs
        have hL' := p3_q_pos (e + 1).natAbs
        have hTa : (p3 e.toNat : ℚ) = (p3 e.natAbs : ℚ) := by rw [hNa]
        refine size_core 3 (p3 e.toNat : ℚ) (1/2) hL hL' (by norm_num) ?_
          (by rw [hrel]; linarith) ?_
        · have hz : (2 * (3 * half (p + p3 e.toNat)) : ℤ) = 3 * (p + p3 e.toNat) := by
            linear_combination 3 * hh
          have hq : 2 * ((3 * half (p + p3 e.toNat) : ℤ) : ℚ)
              = ((3 * (p + p3 e.toNat) : ℤ) : ℚ) := by exact_mod_cast hz
          rw [hq]; push_cast; ring
        · rw [abs_of_nonneg (le_of_lt (p3_q_pos e.toNat)), hTa, hrel]
      · -- e ≤ -1 : |e'| = |e| - 1, M = 3/2, C = 1, D = 1, L = 3 L'
        have hgt : ¬ (e.natAbs < (e + 1).natAbs) := by omega
        rw [if_neg hgt, snd_odd_false_neg e p h he]
        have hev : (p + 1) % 2 = 0 := by omega
        have hh := half_spec _ hev
        have hNs : e.natAbs = (e + 1).natAbs + 1 := by omega
        have hrel : (p3 e.natAbs : ℚ) = 3 * (p3 (e + 1).natAbs : ℚ) := by
          rw [hNs, p3_succ]; push_cast; ring
        have hL := p3_q_pos e.natAbs
        have hL' := p3_q_pos (e + 1).natAbs
        have hL'1 := p3_q_ge_one (e + 1).natAbs
        refine size_core 1 1 (3/2) hL hL' (by norm_num) ?_ (by rw [hrel]; linarith)
          (by rw [abs_one]; linarith)
        have hz : (2 * half (p + 1) : ℤ) = 1 * (p + 1) := by linear_combination hh
        have hq : 2 * ((half (p + 1) : ℤ) : ℚ) = ((1 * (p + 1) : ℤ) : ℚ) := by exact_mod_cast hz
        rw [hq]; push_cast; ring
    · rw [stepZ_fst_odd_true e p h]
      by_cases he : 1 ≤ e
      · -- e ≥ 1 : |e'| = |e| - 1, M = 3/2, C = 1, D = -1, L = 3 L'
        have hgt : ¬ (e.natAbs < (e - 1).natAbs) := by omega
        rw [if_neg hgt, snd_odd_true_pos e p h he]
        have hev : (p - 1) % 2 = 0 := by omega
        have hh := half_spec _ hev
        have hNs : e.natAbs = (e - 1).natAbs + 1 := by omega
        have hrel : (p3 e.natAbs : ℚ) = 3 * (p3 (e - 1).natAbs : ℚ) := by
          rw [hNs, p3_succ]; push_cast; ring
        have hL := p3_q_pos e.natAbs
        have hL' := p3_q_pos (e - 1).natAbs
        have hL'1 := p3_q_ge_one (e - 1).natAbs
        refine size_core 1 (-1) (3/2) hL hL' (by norm_num) ?_ (by rw [hrel]; linarith)
          (by rw [abs_neg, abs_one]; linarith)
        have hz : (2 * half (p - 1) : ℤ) = 1 * (p + -1) := by linear_combination hh
        have hq : 2 * ((half (p - 1) : ℤ) : ℚ) = ((1 * (p + -1) : ℤ) : ℚ) := by exact_mod_cast hz
        rw [hq]; push_cast; ring
      · -- e ≤ 0 : |e'| = |e| + 1, M = 1/2, C = 3, D = -3^|e|, L' = 3 L
        have hlt : e.natAbs < (e - 1).natAbs := by omega
        rw [if_pos hlt, snd_odd_true_nonpos e p h he]
        have hoB := p3_odd (-e).toNat
        have hev : (p - p3 (-e).toNat) % 2 = 0 := by omega
        have hh := half_spec _ hev
        have hNa : e.natAbs = (-e).toNat := by omega
        have hNs : (e - 1).natAbs = e.natAbs + 1 := by omega
        have hrel : (p3 (e - 1).natAbs : ℚ) = 3 * (p3 e.natAbs : ℚ) := by
          rw [hNs, p3_succ]; push_cast; ring
        have hL := p3_q_pos e.natAbs
        have hL' := p3_q_pos (e - 1).natAbs
        have hTa : (p3 (-e).toNat : ℚ) = (p3 e.natAbs : ℚ) := by rw [hNa]
        refine size_core 3 (-(p3 (-e).toNat : ℚ)) (1/2) hL hL' (by norm_num) ?_
          (by rw [hrel]; linarith) ?_
        · have hz : (2 * (3 * half (p - p3 (-e).toNat)) : ℤ)
              = 3 * (p + -(p3 (-e).toNat)) := by linear_combination 3 * hh
          have hq : 2 * ((3 * half (p - p3 (-e).toNat) : ℤ) : ℚ)
              = ((3 * (p + -(p3 (-e).toNat)) : ℤ) : ℚ) := by exact_mod_cast hz
          rw [hq]; push_cast; ring
        · rw [abs_neg, abs_of_nonneg (le_of_lt (p3_q_pos (-e).toNat)), hTa, hrel]

/-! ### (3) The 23 absorbing words -/

/-- Apply a bit word left to right. -/
def runZ (s : ℤ × ℤ) : List Bool → ℤ × ℤ
  | [] => s
  | b :: w => runZ (stepZ s.1 s.2 b) w

/-- The word of the note for the entry state `(1, p)`, `-11 ≤ p ≤ 11`. -/
def word : ℤ → List Bool
  | -11 => [false,true,true,true,true]
  | -10 => [true,true,false,true,true]
  | -9  => [true,false,true,true,true,true]
  | -8  => [true,true,true,false,true,true]
  | -7  => [false,true,true,true,true]
  | -6  => [true,true,true,true]
  | -5  => [false,true,true,true,true]
  | -4  => [true,false,true,true]
  | -3  => [true,true,false,true,true]
  | -2  => [true,true,true]
  | -1  => [false,true,true]
  | 0   => [true,true]
  | 1   => [true]
  | 2   => [false,true,true,true,false]
  | 3   => [true,true,true,false]
  | 4   => [true,true,true,true,false]
  | 5   => [true,true,true,true,false]
  | 6   => [true,true,true,true,true,false]
  | 7   => [true,true,false,true,true,true,false]
  | 8   => [true,true,true,true,true,false]
  | 9   => [true,true,true,true,true,false]
  | 10  => [true,true,true,true,true,true,false]
  | 11  => [true,true,true,true,true,false]
  | _   => []

theorem absorb_neg11 : runZ (1, -11) [false,true,true,true,true] = (0,0) := by decide
theorem absorb_neg10 : runZ (1, -10) [true,true,false,true,true] = (0,0) := by decide
theorem absorb_neg9  : runZ (1, -9)  [true,false,true,true,true,true] = (0,0) := by decide
theorem absorb_neg8  : runZ (1, -8)  [true,true,true,false,true,true] = (0,0) := by decide
theorem absorb_neg7  : runZ (1, -7)  [false,true,true,true,true] = (0,0) := by decide
theorem absorb_neg6  : runZ (1, -6)  [true,true,true,true] = (0,0) := by decide
theorem absorb_neg5  : runZ (1, -5)  [false,true,true,true,true] = (0,0) := by decide
theorem absorb_neg4  : runZ (1, -4)  [true,false,true,true] = (0,0) := by decide
theorem absorb_neg3  : runZ (1, -3)  [true,true,false,true,true] = (0,0) := by decide
theorem absorb_neg2  : runZ (1, -2)  [true,true,true] = (0,0) := by decide
theorem absorb_neg1  : runZ (1, -1)  [false,true,true] = (0,0) := by decide
theorem absorb_zero  : runZ (1, 0)   [true,true] = (0,0) := by decide
theorem absorb_one   : runZ (1, 1)   [true] = (0,0) := by decide
theorem absorb_two   : runZ (1, 2)   [false,true,true,true,false] = (0,0) := by decide
theorem absorb_three : runZ (1, 3)   [true,true,true,false] = (0,0) := by decide
theorem absorb_four  : runZ (1, 4)   [true,true,true,true,false] = (0,0) := by decide
theorem absorb_five  : runZ (1, 5)   [true,true,true,true,false] = (0,0) := by decide
theorem absorb_six   : runZ (1, 6)   [true,true,true,true,true,false] = (0,0) := by decide
theorem absorb_seven : runZ (1, 7)   [true,true,false,true,true,true,false] = (0,0) := by decide
theorem absorb_eight : runZ (1, 8)   [true,true,true,true,true,false] = (0,0) := by decide
theorem absorb_nine  : runZ (1, 9)   [true,true,true,true,true,false] = (0,0) := by decide
theorem absorb_ten   : runZ (1, 10)  [true,true,true,true,true,true,false] = (0,0) := by decide
theorem absorb_eleven : runZ (1, 11) [true,true,true,true,true,false] = (0,0) := by decide

/-- Every entry state `(1, p)` with `|p| ≤ 11` is absorbed at `(0, 0)` by the note's word. -/
theorem absorb_all (p : ℤ) (hl : -11 ≤ p) (hu : p ≤ 11) : runZ (1, p) (word p) = (0, 0) := by
  interval_cases p <;> decide

/-- `(0, 0)` is fixed under both bits, so absorption is permanent. -/
theorem zero_fixed (b : Bool) : stepZ 0 0 b = (0, 0) := by cases b <;> decide

#print axioms twoEven_val_iff
#print axioms rho_eq
#print axioms step_even_zero
#print axioms step_even_one
#print axioms step_odd_zero
#print axioms step_odd_one
#print axioms natAbs_fst_ne
#print axioms size
#print axioms absorb_all
#print axioms zero_fixed

end MergeChain
end CollatzConjecture
