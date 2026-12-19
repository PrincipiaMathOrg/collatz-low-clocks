import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.Parity

/-!
Guarded gap absorption, deterministic core (part `lean-3ea4635f5d40`,
jackrichardson `n-1b967c5a34`).

Plain statement.  A gap state `(d, g)` records that two contact arms
have slope ratio `3^d` and intercept gap `g`; the scaled gap is
`r = g / 3^d`.  Choosing the next binary digit gives two children
`A` (EE/OE) and `B` (OO/EO, with the `d = 0` swap).  This file proves
the deterministic inputs to the measure-zero absorption argument:

* `child_r_bounds`: `|r A| ≤ |r|/2 + 1/6` and
  `|r B| ≤ (3|r| + 1)/2` in every case;
* `drift`: for `V = sqrt |r|`, the average child `V` is at most
  `0.966 V + 0.558`;
* `ratio_bounds`: if `V > 20` then `(2 + V_A)/(2 + V) ≤ 0.74` and
  `(2 + V_B)/(2 + V) ≤ 1.225`, hence the average of `2 + V_child`
  is at most `0.9825 (2 + V)`;
* `parity_congruence`: equal shortcut parities for `n` steps force
  `X ≡ Y [ZMOD 2^n]` (here `S` is defined in-file, as the spec
  allows, rather than imported);
* `even_run_coset` / `even_run_count`: solutions of
  `c + 3^b (3^d - 1) z ≡ 0 [ZMOD 2^n]` (`d ≥ 1`) form either the
  empty set or one residue class modulo `2^(n-v)`, where
  `v = multiplicity 2 (3^d - 1)` is the 2-adic valuation, when
  `v < n`; in particular there are at most `2^v` solutions
  `z < 2^n`.

This is verification/formalization of jackrichardson's deterministic
core, not a new mechanism.  The probability theory (martingales,
cycles, almost-sure absorption) is explicitly not formalized here
and stays in `n-1b967c5a34`.  Neither row-314 callback is discharged:
a marked Source parameter could still lie in the merger-free null
set, and composition toward `Remaining`, `noDivergentOrbit`, or
`noNontrivialCycle` remains explicit.
-/

namespace Row314GuardedGapAbsorptionCore

/-- A gap state: slope-ratio exponent `d` and intercept gap `g`. -/
abbrev Gap := ℕ × ℤ

/-- The A-child (EE when `g` is even, OE when `g` is odd). -/
def childA (s : Gap) : Gap :=
  if Even s.2 then (s.1, s.2 / 2) else (s.1 + 1, (3 * s.2 + 1) / 2)

/-- The B-child (OO when `g` is even, EO when `g` is odd, with the
`d = 0` swap). -/
def childB (s : Gap) : Gap :=
  if Even s.2 then (s.1, (3 * s.2 + 1 - 3 ^ s.1) / 2)
  else if s.1 = 0 then (1, (1 - 3 * s.2) / 2)
  else (s.1 - 1, (s.2 - 3 ^ (s.1 - 1)) / 2)

/-- Scaled gap `r = g / 3^d`, as a rational. -/
def r (s : Gap) : ℚ := s.2 / 3 ^ s.1

/-- `V = sqrt |r|`, as a real. -/
noncomputable def V (s : Gap) : ℝ := Real.sqrt |(r s : ℝ)|

/-- Shortcut step on integers, defined in-file per the spec. -/
def S (x : ℤ) : ℤ := if Even x then x / 2 else (3 * x + 1) / 2

private lemma cast_half_of_even {a : ℤ} (ha : Even a) :
    ((a / 2 : ℤ) : ℚ) = a / 2 := by
  obtain ⟨k, rfl⟩ := ha
  simp only [show k + k = 2 * k by ring]
  simp

/-- Child scaled-gap bounds in every case (EE/OE/OO/EO/swap). -/
theorem child_r_bounds (s : Gap) :
    |r (childA s)| ≤ |r s| / 2 + 1 / 6 ∧
      |r (childB s)| ≤ (3 * |r s| + 1) / 2 := by
  obtain ⟨d, g⟩ := s
  have hpow : (0 : ℚ) < 3 ^ d := by positivity
  have hpow1 : (1 : ℚ) ≤ 3 ^ d := by
    calc (1 : ℚ) = 3 ^ 0 := by norm_num
      _ ≤ 3 ^ d := by
          apply pow_le_pow_right₀ (by norm_num) (Nat.zero_le d)
  by_cases hg : Even g
  · -- EE / OO
    have hA : r (childA (d, g)) = r (d, g) / 2 := by
      simp [childA, hg, r, cast_half_of_even hg]
      ring
    have hBnum : Even (3 * g + 1 - 3 ^ d) := by
      have hodd : Odd ((3 : ℤ) ^ d) := Odd.pow (by decide)
      obtain ⟨k, hk⟩ := hg
      obtain ⟨m, hm⟩ := hodd
      exact ⟨3 * k - m, by rw [hk, hm]; ring⟩
    have hB : r (childB (d, g)) =
        (3 * r (d, g) + (1 / 3 ^ d - 1)) / 2 := by
      simp [childB, hg, r, cast_half_of_even hBnum]
      field_simp
      ring
    constructor
    · rw [hA, abs_div]
      have : |(2 : ℚ)| = 2 := by norm_num
      rw [this]
      linarith [abs_nonneg (r (d, g))]
    · rw [hB]
      have h1 : |(1 : ℚ) / 3 ^ d - 1| ≤ 1 := by
        rw [abs_le]
        constructor
        · have : (0 : ℚ) < 1 / 3 ^ d := by positivity
          linarith
        · have : (1 : ℚ) / 3 ^ d ≤ 1 := by
            rw [div_le_one hpow]; exact hpow1
          linarith
      calc |(3 * r (d, g) + (1 / 3 ^ d - 1)) / 2|
          ≤ (|3 * r (d, g)| + |(1 : ℚ) / 3 ^ d - 1|) / 2 := by
            rw [abs_div]
            have h2 : |(2 : ℚ)| = 2 := by norm_num
            rw [h2]
            gcongr
            exact abs_add_le _ _
        _ ≤ (3 * |r (d, g)| + 1) / 2 := by
            gcongr
            · rw [abs_mul]; norm_num
  · -- OE / EO (including the d = 0 swap)
    have hgodd : Odd g := (Int.even_or_odd g).resolve_left hg
    have hAnum : Even (3 * g + 1) := by
      obtain ⟨k, hk⟩ := hgodd
      exact ⟨3 * k + 2, by rw [hk]; ring⟩
    have hA : r (childA (d, g)) =
        r (d, g) / 2 + 1 / (2 * 3 ^ (d + 1)) := by
      simp [childA, hg, r, cast_half_of_even hAnum, pow_succ]
      field_simp
    have hA_bound : |r (childA (d, g))| ≤ |r (d, g)| / 2 + 1 / 6 := by
      rw [hA]
      calc |r (d, g) / 2 + 1 / (2 * 3 ^ (d + 1))|
          ≤ |r (d, g) / 2| + |1 / (2 * 3 ^ (d + 1))| := abs_add_le _ _
        _ ≤ |r (d, g)| / 2 + 1 / 6 := by
            have hpos : (0 : ℚ) < 1 / (2 * 3 ^ (d + 1)) := by positivity
            have hle : (1 : ℚ) / (2 * 3 ^ (d + 1)) ≤ 1 / 6 := by
              apply one_div_le_one_div_of_le (by norm_num)
              have : (3 : ℚ) ≤ 3 ^ (d + 1) := by
                calc (3 : ℚ) = 3 ^ 1 := by norm_num
                  _ ≤ 3 ^ (d + 1) :=
                      pow_le_pow_right₀ (by norm_num) (by omega)
              linarith
            rw [abs_of_pos hpos, abs_div]
            have h2 : |(2 : ℚ)| = 2 := by norm_num
            rw [h2]
            linarith
    refine ⟨hA_bound, ?_⟩
    by_cases hd : d = 0
    · subst hd
      have hBnum : Even (1 - 3 * g) := by
        obtain ⟨k, hk⟩ := hgodd
        exact ⟨-3 * k - 1, by rw [hk]; ring⟩
      have hB : r (childB (0, g)) = (1 - 3 * r (0, g)) / 6 := by
        simp [childB, hg, r, cast_half_of_even hBnum]
        ring
      rw [hB]
      calc |(1 - 3 * r (0, g)) / 6|
          ≤ (1 + 3 * |r (0, g)|) / 6 := by
            rw [abs_div]
            have h6 : |(6 : ℚ)| = 6 := by norm_num
            rw [h6]
            gcongr
            calc |1 - 3 * r (0, g)| ≤ |(1 : ℚ)| + |3 * r (0, g)| :=
                  abs_sub _ _
              _ = 1 + 3 * |r (0, g)| := by
                  rw [abs_mul]; norm_num
        _ ≤ (3 * |r (0, g)| + 1) / 2 := by
            linarith [abs_nonneg (r (0, g))]
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      have hBnum : Even (g - 3 ^ e) := by
        have hodd : Odd ((3 : ℤ) ^ e) := Odd.pow (by decide)
        obtain ⟨k, hk⟩ := hgodd
        obtain ⟨m, hm⟩ := hodd
        exact ⟨k - m, by rw [hk, hm]; ring⟩
      have hB : r (childB (e + 1, g)) = (3 * r (e + 1, g) - 1) / 2 := by
        simp [childB, hg, r, cast_half_of_even hBnum, pow_succ]
        field_simp
      rw [hB]
      calc |(3 * r (e + 1, g) - 1) / 2|
          ≤ (3 * |r (e + 1, g)| + 1) / 2 := by
            rw [abs_div]
            have h2 : |(2 : ℚ)| = 2 := by norm_num
            rw [h2]
            gcongr
            calc |3 * r (e + 1, g) - 1|
                ≤ |3 * r (e + 1, g)| + |(1 : ℚ)| := abs_sub _ _
              _ = 3 * |r (e + 1, g)| + 1 := by
                  rw [abs_mul]; norm_num

private lemma sqrt_le_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) :
    Real.sqrt x ≤ y := (Real.sqrt_le_left hy).mpr h

private lemma V_sq (s : Gap) : V s ^ 2 = |(r s : ℝ)| := by
  unfold V
  rw [Real.sq_sqrt (abs_nonneg _)]

private lemma V_nonneg (s : Gap) : 0 ≤ V s := Real.sqrt_nonneg _

/-- Square-root upper bounds for the two children, in terms of `V s`. -/
private lemma child_V_sq_bounds (s : Gap) :
    V (childA s) ≤ Real.sqrt (V s ^ 2 / 2 + 1 / 6) ∧
      V (childB s) ≤ Real.sqrt (3 * V s ^ 2 / 2 + 1 / 2) := by
  obtain ⟨hA, hB⟩ := child_r_bounds s
  have hA' : |(r (childA s) : ℝ)| ≤ V s ^ 2 / 2 + 1 / 6 := by
    rw [V_sq]
    have h := hA
    have hcast : ((|r (childA s)| : ℚ) : ℝ) ≤
        ((|r s| / 2 + 1 / 6 : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at hcast
    convert hcast using 2
  have hB' : |(r (childB s) : ℝ)| ≤ 3 * V s ^ 2 / 2 + 1 / 2 := by
    rw [V_sq]
    have hcast : ((|r (childB s)| : ℚ) : ℝ) ≤
        (((3 * |r s| + 1) / 2 : ℚ) : ℝ) := by exact_mod_cast hB
    push_cast at hcast
    linarith [hcast]
  constructor
  · unfold V
    exact Real.sqrt_le_sqrt hA'
  · unfold V
    exact Real.sqrt_le_sqrt hB'

private lemma sqrt_half_le : Real.sqrt (1 / 2 : ℝ) ≤ 70711 / 100000 := by
  apply sqrt_le_of_sq_le (by norm_num)
  norm_num

private lemma sqrt_three_half_le :
    Real.sqrt (3 / 2 : ℝ) ≤ 122475 / 100000 := by
  apply sqrt_le_of_sq_le (by norm_num)
  norm_num

private lemma sqrt_sixth_le : Real.sqrt (1 / 6 : ℝ) ≤ 40825 / 100000 := by
  apply sqrt_le_of_sq_le (by norm_num)
  norm_num

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  apply sqrt_le_of_sq_le (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have h : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
  linarith

/-- Drift: the average child `V` contracts with slope `0.966` and
additive constant `0.558`. -/
theorem drift (s : Gap) :
    (V (childA s) + V (childB s)) / 2 ≤
      966 / 1000 * V s + 558 / 1000 := by
  obtain ⟨hA, hB⟩ := child_V_sq_bounds s
  have hV : 0 ≤ V s := V_nonneg s
  have hA2 : Real.sqrt (V s ^ 2 / 2 + 1 / 6) ≤
      70711 / 100000 * V s + 40825 / 100000 := by
    calc Real.sqrt (V s ^ 2 / 2 + 1 / 6)
        ≤ Real.sqrt (V s ^ 2 / 2) + Real.sqrt (1 / 6) :=
          sqrt_add_le (by positivity) (by norm_num)
      _ = V s * Real.sqrt (1 / 2) + Real.sqrt (1 / 6) := by
          rw [show V s ^ 2 / 2 = V s ^ 2 * (1 / 2) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq hV]
      _ ≤ 70711 / 100000 * V s + 40825 / 100000 := by
          have h1 : V s * Real.sqrt (1 / 2 : ℝ) ≤
              V s * (70711 / 100000) :=
            mul_le_mul_of_nonneg_left sqrt_half_le hV
          linarith [sqrt_sixth_le]
  have hB2 : Real.sqrt (3 * V s ^ 2 / 2 + 1 / 2) ≤
      122475 / 100000 * V s + 70711 / 100000 := by
    calc Real.sqrt (3 * V s ^ 2 / 2 + 1 / 2)
        ≤ Real.sqrt (3 * V s ^ 2 / 2) + Real.sqrt (1 / 2) :=
          sqrt_add_le (by positivity) (by norm_num)
      _ = V s * Real.sqrt (3 / 2) + Real.sqrt (1 / 2) := by
          rw [show 3 * V s ^ 2 / 2 = V s ^ 2 * (3 / 2) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq hV]
      _ ≤ 122475 / 100000 * V s + 70711 / 100000 := by
          have h1 : V s * Real.sqrt (3 / 2 : ℝ) ≤
              V s * (122475 / 100000) :=
            mul_le_mul_of_nonneg_left sqrt_three_half_le hV
          linarith [sqrt_half_le]
  linarith [hA, hB, hA2, hB2, hV]

/-- Ratio bounds above `V > 20`: the A-child shrinks `2 + V` by a
factor `0.74`, the B-child grows it by at most `1.225`, so the
average contracts by `0.9825`. -/
theorem ratio_bounds (s : Gap) (hV : 20 < V s) :
    (2 + V (childA s)) / (2 + V s) ≤ 74 / 100 ∧
      (2 + V (childB s)) / (2 + V s) ≤ 1225 / 1000 ∧
      ((2 + V (childA s)) + (2 + V (childB s))) / 2 ≤
        9825 / 10000 * (2 + V s) := by
  obtain ⟨hA, hB⟩ := child_V_sq_bounds s
  have hV0 : (0 : ℝ) < V s := by linarith
  have hA' : V (childA s) ≤ 74 / 100 * V s - 52 / 100 := by
    refine le_trans hA ?_
    apply sqrt_le_of_sq_le (by linarith)
    nlinarith [sq_nonneg (V s - 20), hV]
  have hB' : V (childB s) ≤ 1225 / 1000 * V s + 2 / 100 := by
    refine le_trans hB ?_
    apply sqrt_le_of_sq_le (by linarith)
    nlinarith [sq_nonneg (V s - 20), hV]
  have hden : (0 : ℝ) < 2 + V s := by linarith
  refine ⟨?_, ?_, by linarith [hA', hB']⟩
  · rw [div_le_iff₀ hden]
    linarith [hA']
  · rw [div_le_iff₀ hden]
    linarith [hB']

/-- Equal shortcut parities for `n` steps force congruence modulo
`2^n`.  Parity is `x % 2`; `S` is the in-file shortcut step. -/
theorem parity_congruence :
    ∀ (n : ℕ) (X Y : ℤ),
      (∀ j < n, (S^[j] X) % 2 = (S^[j] Y) % 2) →
      X ≡ Y [ZMOD 2 ^ n] := by
  intro n
  induction n with
  | zero =>
      intro X Y _
      simp [Int.ModEq]
  | succ n ih =>
      intro X Y h
      have h0 : X % 2 = Y % 2 := by
        have := h 0 (by omega)
        simpa using this
      have hstep : S X ≡ S Y [ZMOD 2 ^ n] := by
        apply ih
        intro j hj
        have := h (j + 1) (by omega)
        rwa [Function.iterate_succ_apply, Function.iterate_succ_apply]
          at this
      rw [Int.modEq_iff_dvd] at hstep ⊢
      by_cases hX : Even X
      · have hY : Even Y := by
          rw [Int.even_iff] at hX ⊢
          rw [← h0]; exact hX
        have eX : X = 2 * S X := by
          unfold S
          rw [ite_eq_left hX]
          obtain ⟨k, hk⟩ := hX
          rw [hk]; omega
        have eY : Y = 2 * S Y := by
          unfold S
          rw [ite_eq_left hY]
          obtain ⟨k, hk⟩ := hY
          rw [hk]; omega
        obtain ⟨k, hk⟩ := hstep
        refine ⟨k, ?_⟩
        rw [eX, eY, pow_succ]
        have : S Y - S X = 2 ^ n * k := hk
        calc 2 * S Y - 2 * S X = 2 * (S Y - S X) := by ring
          _ = 2 ^ n * 2 * k := by rw [this]; ring
      · have hY : ¬ Even Y := by
          rw [Int.even_iff] at hX ⊢
          rw [← h0]; exact hX
        have eX : 2 * S X = 3 * X + 1 := by
          unfold S
          rw [ite_eq_right hX]
          have hodd : Odd X := (Int.even_or_odd X).resolve_left hX
          obtain ⟨k, hk⟩ := hodd
          rw [hk]
          have : (3 * (2 * k + 1) + 1) / 2 = 3 * k + 2 := by
            rw [Int.ediv_eq_of_eq_mul_left (by norm_num : (2 : ℤ) ≠ 0)]
            ring
          rw [this]; ring
        have eY : 2 * S Y = 3 * Y + 1 := by
          unfold S
          rw [ite_eq_right hY]
          have hodd : Odd Y := (Int.even_or_odd Y).resolve_left hY
          obtain ⟨k, hk⟩ := hodd
          rw [hk]
          have : (3 * (2 * k + 1) + 1) / 2 = 3 * k + 2 := by
            rw [Int.ediv_eq_of_eq_mul_left (by norm_num : (2 : ℤ) ≠ 0)]
            ring
          rw [this]; ring
        -- 3 * (Y - X) is divisible by 2^(n+1), and 3 is coprime to it.
        have hdvd : (2 : ℤ) ^ (n + 1) ∣ 3 * (Y - X) := by
          obtain ⟨k, hk⟩ := hstep
          refine ⟨k, ?_⟩
          have h1 : 2 * (S Y - S X) = 3 * (Y - X) := by
            linear_combination eY - eX
          rw [← h1, hk, pow_succ]
          ring
        have hcop : IsCoprime ((2 : ℤ) ^ (n + 1)) 3 := by
          apply IsCoprime.pow_left
          decide
        exact hcop.dvd_of_dvd_mul_left hdvd

/-- The 2-adic valuation used in the even-run bound. -/
noncomputable def v2 (d : ℕ) : ℕ := multiplicity 2 (3 ^ d - 1)

/-- Factorisation of the even-run coefficient: `3^b (3^d - 1)` is
`2^(v2 d)` times an odd number. -/
private lemma coeff_factor (b d : ℕ) (hd : 1 ≤ d) :
    ∃ w : ℕ, Odd w ∧ 3 ^ b * (3 ^ d - 1) = 2 ^ v2 d * w := by
  have hne : 3 ^ d - 1 ≠ 0 := by
    have : 1 < 3 ^ d := by
      calc 1 < 3 ^ 1 := by norm_num
        _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  have hfin : FiniteMultiplicity 2 (3 ^ d - 1) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, Nat.pos_of_ne_zero hne⟩
  obtain ⟨u, hu, huodd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have huodd' : Odd u := by
    rcases Nat.even_or_odd u with he | ho
    · exact absurd he.two_dvd huodd
    · exact ho
  refine ⟨3 ^ b * u, Odd.mul (Odd.pow (by decide)) huodd', ?_⟩
  rw [hu]
  unfold v2
  ring

/-- Even-run coset: given one solution `z₀`, the solutions of
`c + 3^b (3^d - 1) z ≡ 0 [ZMOD 2^n]` are exactly the class of `z₀`
modulo `2^(n - v2 d)`, when `v2 d < n`. -/
theorem even_run_coset {b d n : ℕ} {c : ℤ} (hd : 1 ≤ d) (hv : v2 d < n)
    {z₀ : ℤ} (hz₀ : c + 3 ^ b * (3 ^ d - 1) * z₀ ≡ 0 [ZMOD 2 ^ n]) :
    ∀ z : ℤ,
      (c + 3 ^ b * (3 ^ d - 1) * z ≡ 0 [ZMOD 2 ^ n]) ↔
        z ≡ z₀ [ZMOD 2 ^ (n - v2 d)] := by
  obtain ⟨w, hwodd, hw⟩ := coeff_factor b d hd
  intro z
  have hdiff : ((c : ℤ) + 3 ^ b * (3 ^ d - 1) * z) -
        ((c : ℤ) + 3 ^ b * (3 ^ d - 1) * z₀) =
      (2 ^ v2 d * w : ℕ) * (z - z₀) := by
    have hw' : ((3 ^ b * (3 ^ d - 1) : ℕ) : ℤ) =
        ((2 ^ v2 d * w : ℕ) : ℤ) := by exact_mod_cast hw
    calc ((c : ℤ) + 3 ^ b * (3 ^ d - 1) * z) -
          ((c : ℤ) + 3 ^ b * (3 ^ d - 1) * z₀)
        = ((3 ^ b * (3 ^ d - 1) : ℕ) : ℤ) * (z - z₀) := by
          have h3d : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by norm_num)
          push_cast [Nat.cast_sub h3d]
          ring
      _ = (2 ^ v2 d * w : ℕ) * (z - z₀) := by rw [hw']
  constructor
  · intro hz
    rw [Int.modEq_iff_dvd] at hz hz₀ ⊢
    have hdvd : (2 : ℤ) ^ n ∣ (2 ^ v2 d * w : ℕ) * (z - z₀) := by
      have h := dvd_sub hz₀ hz
      convert h using 1
      linear_combination -hdiff
    -- Cancel 2^(v2 d), then the odd factor w.
    have hn : n = v2 d + (n - v2 d) := by omega
    rw [hn, pow_add] at hdvd
    have hcancel : (2 : ℤ) ^ (n - v2 d) ∣ (w : ℤ) * (z - z₀) := by
      have hpos : ((2 : ℤ) ^ v2 d) ≠ 0 := by positivity
      apply (mul_dvd_mul_iff_left hpos).mp
      convert hdvd using 1
      push_cast
      ring
    have hcop : IsCoprime ((2 : ℤ) ^ (n - v2 d)) (w : ℤ) := by
      apply IsCoprime.pow_left
      obtain ⟨k, hk⟩ := hwodd
      rw [hk]
      push_cast
      exact ⟨-(k : ℤ), 1, by ring⟩
    have := hcop.dvd_of_dvd_mul_left hcancel
    -- Goal is `2^(n-v) ∣ z₀ - z`; adjust sign.
    obtain ⟨k, hk⟩ := this
    exact ⟨-k, by linear_combination -hk⟩
  · intro hz
    rw [Int.modEq_iff_dvd] at hz hz₀ ⊢
    have hdvd : (2 : ℤ) ^ n ∣ (2 ^ v2 d * w : ℕ) * (z - z₀) := by
      obtain ⟨k, hk⟩ := hz
      refine ⟨(w : ℤ) * (-k), ?_⟩
      have hn : n = v2 d + (n - v2 d) := by omega
      have hdiff' : z - z₀ = -((2 : ℤ) ^ (n - v2 d) * k) := by
        have : z₀ - z = (2 : ℤ) ^ (n - v2 d) * k := hk
        linarith
      have hpow : (2 : ℤ) ^ n = 2 ^ v2 d * 2 ^ (n - v2 d) := by
        rw [← pow_add]
        congr 1
      rw [hdiff', hpow]
      push_cast
      ring
    have h := dvd_neg.mpr (dvd_sub hdvd hz₀)
    convert h using 1
    linear_combination -hdiff

/-- Even-run count: at most `2^(v2 d)` solutions `z < 2^n`. -/
theorem even_run_count {b d n : ℕ} {c : ℤ} (hd : 1 ≤ d) :
    ((Finset.range (2 ^ n)).filter
        (fun z : ℕ => c + 3 ^ b * (3 ^ d - 1) * (z : ℤ) ≡ 0 [ZMOD 2 ^ n])).card
      ≤ 2 ^ v2 d := by
  by_cases hv : v2 d < n
  · by_cases hempty :
        ((Finset.range (2 ^ n)).filter
          (fun z : ℕ => c + 3 ^ b * (3 ^ d - 1) * (z : ℤ) ≡ 0 [ZMOD 2 ^ n])).Nonempty
    · obtain ⟨z₀, hz₀mem⟩ := hempty
      rw [Finset.mem_filter, Finset.mem_range] at hz₀mem
      obtain ⟨hz₀lt, hz₀sol⟩ := hz₀mem
      -- Inject solutions into `range (2^(v2 d))` via `z / 2^(n-v)`.
      refine le_trans (Finset.card_le_card_of_injOn
        (t := Finset.range (2 ^ v2 d)) (fun z => z / 2 ^ (n - v2 d)) ?_ ?_) ?_
      · intro z hz
        simp only [Finset.coe_filter, Finset.mem_range] at hz
        simp only [Finset.mem_coe, Finset.mem_range]
        have hpos : 0 < 2 ^ (n - v2 d) := by positivity
        rw [Nat.div_lt_iff_lt_mul hpos]
        calc z < 2 ^ n := hz.1
          _ = 2 ^ v2 d * 2 ^ (n - v2 d) := by
              rw [← pow_add]
              congr 1
              omega
      · intro z hz z' hz' hzz'
        simp only [Finset.coe_filter, Finset.mem_range] at hz hz'
        have hcoset := even_run_coset hd hv (z₀ := (z₀ : ℤ)) hz₀sol
        have hmod : (z : ℤ) ≡ z₀ [ZMOD 2 ^ (n - v2 d)] :=
          (hcoset z).mp hz.2
        have hmod' : (z' : ℤ) ≡ z₀ [ZMOD 2 ^ (n - v2 d)] :=
          (hcoset z').mp hz'.2
        have hmodeq : z % 2 ^ (n - v2 d) = z' % 2 ^ (n - v2 d) := by
          have h1 : (z : ℤ) % 2 ^ (n - v2 d) =
              (z' : ℤ) % 2 ^ (n - v2 d) :=
            Int.ModEq.trans hmod (Int.ModEq.symm hmod')
          have hpos : (0 : ℤ) < 2 ^ (n - v2 d) := by positivity
          have e1 : ((z % 2 ^ (n - v2 d) : ℕ) : ℤ) =
              (z : ℤ) % 2 ^ (n - v2 d) := by
            rw [Int.natCast_mod]
            push_cast
            ring_nf
          have e2 : ((z' % 2 ^ (n - v2 d) : ℕ) : ℤ) =
              (z' : ℤ) % 2 ^ (n - v2 d) := by
            rw [Int.natCast_mod]
            push_cast
            ring_nf
          have h2 : ((z % 2 ^ (n - v2 d) : ℕ) : ℤ) =
              ((z' % 2 ^ (n - v2 d) : ℕ) : ℤ) :=
            e1.trans (h1.trans e2.symm)
          exact_mod_cast h2
        have hdiv : z / 2 ^ (n - v2 d) = z' / 2 ^ (n - v2 d) := hzz'
        calc z = 2 ^ (n - v2 d) * (z / 2 ^ (n - v2 d)) +
                z % 2 ^ (n - v2 d) := (Nat.div_add_mod z _).symm
          _ = 2 ^ (n - v2 d) * (z' / 2 ^ (n - v2 d)) +
                z' % 2 ^ (n - v2 d) := by rw [hdiv, hmodeq]
          _ = z' := Nat.div_add_mod z' _
      · simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty]
      simp
  · calc ((Finset.range (2 ^ n)).filter
          (fun z : ℕ => c + 3 ^ b * (3 ^ d - 1) * (z : ℤ) ≡ 0 [ZMOD 2 ^ n])).card
        ≤ (Finset.range (2 ^ n)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ n := Finset.card_range _
      _ ≤ 2 ^ v2 d :=
          Nat.pow_le_pow_right (by norm_num) (by omega)

end Row314GuardedGapAbsorptionCore

#print axioms Row314GuardedGapAbsorptionCore.child_r_bounds
#print axioms Row314GuardedGapAbsorptionCore.drift
#print axioms Row314GuardedGapAbsorptionCore.ratio_bounds
#print axioms Row314GuardedGapAbsorptionCore.parity_congruence
#print axioms Row314GuardedGapAbsorptionCore.even_run_coset
#print axioms Row314GuardedGapAbsorptionCore.even_run_count
