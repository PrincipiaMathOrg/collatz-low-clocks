import Mathlib

/-!
# The fair-bit affine chain of findings n-c1d3deb826 (deterministic core)

State `(d, z) : ℕ × ℤ` encodes the pair of arms `L = 3^d R + z` (free parameter `R`).
One fair bit `e` (the next bit of `R`) moves the state by `step`, which is exactly the
transition of the note (and of its Python replay `edges`): with `f = (e + z) mod 2`,
`j' = d + f - e`,
* `j' ≥ 0`: new state `(j', (3^f z + f - 3^{j'} e)/2)`, with `|·|` taken when `j' = 0`;
* `j' = -1` (only `d = 0`, `e = 1`, `z` odd): the arms swap, new state `(1, (1 - 3z)/2)`.

Spelled out case by case this is the definition `step` below.

Proved here (all deterministic, no probability):
* `step_zero_zero` : `(0,0)` (equality of the two affine forms) is absorbing;
* `step_bound_int` / `step_bound` : `|z'|/3^{d'} ≤ 3^e |z| / (2·3^d) + 1/2`;
* `mean_U_le` : with `U(d,z) = √(|z|/3^d)` and `ρ = (1+√3)·√(1/2)/2 = (1+√3)/(2√2)`,
  `(U(step s 0) + U(step s 1))/2 ≤ ρ·U s + √(1/2) ≤ ρ·U s + 1`;
* `rho_lt` : `ρ < 0.97`;
* `fst_step_*` : for `d ≥ 1`, `d` changes exactly when `z` is odd, and then by `+1` (bit 0)
  or `-1` (bit 1): the fair ±1 mismatch step;
* `reach_one`, `reach_neg_one` : explicit bit strings to `(0,0)`; global accessibility
  `reach_all` is in `MersenneFairBitChainReach`.

Not proved here: the Lyapunov drift of `V`, recurrence, almost-sure absorption and the
density-one limit of the note.
-/

namespace CollatzConjecture
namespace MersenneFairBitChain

/-- Normalization: at `d = 0` the arms may be exchanged, so the offset is taken nonnegative. -/
def norm (d : ℕ) (v : ℤ) : ℕ × ℤ := if d = 0 then (0, |v|) else (d, v)

/-- One fair-bit transition of the chain of n-c1d3deb826. -/
def step : ℕ × ℤ → Bool → ℕ × ℤ
  | (d, z), false => if z % 2 = 0 then norm d (z / 2) else (d + 1, (3 * z + 1) / 2)
  | (d, z), true =>
      if z % 2 = 0 then norm d ((3 * z + 1 - 3 ^ d) / 2)
      else match d with
        | 0 => (1, (1 - 3 * z) / 2)
        | d + 1 => norm d ((z - 3 ^ d) / 2)

/-- Run a finite bit string. -/
def run : ℕ × ℤ → List Bool → ℕ × ℤ
  | s, [] => s
  | s, b :: bs => run (step s b) bs

@[simp] lemma norm_fst (d : ℕ) (v : ℤ) : (norm d v).1 = d := by
  unfold norm; split_ifs with h <;> simp [h]

@[simp] lemma abs_norm_snd (d : ℕ) (v : ℤ) : |(norm d v).2| = |v| := by
  unfold norm; split_ifs <;> simp

lemma norm_eq (d : ℕ) (v : ℤ) : norm d v = (d, (norm d v).2) := by
  ext <;> simp

lemma norm_succ (d : ℕ) (v : ℤ) : norm (d + 1) v = (d + 1, v) := by
  simp [norm]

lemma norm_zero (v : ℤ) : norm 0 v = (0, |v|) := by
  simp [norm]

/-- Equality of the affine forms is absorbing. -/
theorem step_zero_zero (e : Bool) : step (0, 0) e = (0, 0) := by
  cases e <;> simp [step, norm]

lemma odd_pow_three (d : ℕ) : ∃ t : ℤ, (3 : ℤ) ^ d = 2 * t + 1 := by
  obtain ⟨t, ht⟩ : Odd ((3 : ℤ) ^ d) := Odd.pow (by decide)
  exact ⟨t, ht⟩

lemma pow_three_pos (d : ℕ) : (0 : ℤ) < 3 ^ d := by positivity

/-- The one-step bound, multiplied out in `ℤ`:
`2·|z'|·3^d ≤ (3^e·|z| + 3^d)·3^{d'}`. -/
theorem step_bound_int (s : ℕ × ℤ) (e : Bool) :
    2 * |(step s e).2| * 3 ^ s.1 ≤
      ((if e then 3 else 1) * |s.2| + 3 ^ s.1) * 3 ^ (step s e).1 := by
  obtain ⟨d, z⟩ := s
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' z
  · -- z even
    subst hk
    have h0 : (2 * k) % 2 = 0 := by omega
    have hP := pow_three_pos d
    cases e
    · have hq : (2 * k) / 2 = k := by omega
      simp only [step, h0, ite_true, hq, norm_fst, abs_norm_snd]
      simp only [Bool.false_eq_true, ite_false, one_mul]
      have : |2 * k| = 2 * |k| := by rw [abs_mul]; norm_num
      rw [this]; nlinarith [abs_nonneg k]
    · obtain ⟨t, ht⟩ := odd_pow_three d
      have hq : (3 * (2 * k) + 1 - 3 ^ d) / 2 = 3 * k - t := by rw [ht]; omega
      simp only [step, h0, ite_true, hq, norm_fst, abs_norm_snd]
      have h1 : 2 * |3 * k - t| ≤ 3 * |2 * k| + 3 ^ d := by
        rw [ht]; rcases abs_cases (3 * k - t) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rcases abs_cases (2 * k) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> omega
      calc 2 * |3 * k - t| * 3 ^ d ≤ (3 * |2 * k| + 3 ^ d) * 3 ^ d :=
            mul_le_mul_of_nonneg_right h1 hP.le
        _ = _ := by simp
  · -- z odd
    subst hk
    have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
    have hP := pow_three_pos d
    cases e
    · have hq : (3 * (2 * k + 1) + 1) / 2 = 3 * k + 2 := by omega
      simp only [step, h1, ite_false, hq]
      simp only [Bool.false_eq_true, ite_false, one_mul]
      have h2 : 2 * |3 * k + 2| ≤ 3 * (|2 * k + 1| + 3 ^ d) := by
        have : (1 : ℤ) ≤ 3 ^ d := by omega
        rcases abs_cases (3 * k + 2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rcases abs_cases (2 * k + 1) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> omega
      rw [pow_succ]
      calc 2 * |3 * k + 2| * 3 ^ d ≤ 3 * (|2 * k + 1| + 3 ^ d) * 3 ^ d :=
            mul_le_mul_of_nonneg_right h2 hP.le
        _ = _ := by ring
    · cases d with
      | zero =>
        have hq : (1 - 3 * (2 * k + 1)) / 2 = -1 - 3 * k := by omega
        simp only [step, h1, ite_false, hq, ite_true, pow_zero, pow_one]
        rcases abs_cases (-1 - 3 * k) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rcases abs_cases (2 * k + 1) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> omega
      | succ d =>
        obtain ⟨t, ht⟩ := odd_pow_three d
        have hP' := pow_three_pos d
        have hq : (2 * k + 1 - 3 ^ d) / 2 = k - t := by rw [ht]; omega
        simp only [step, h1, ite_false, hq, ite_true, norm_fst, abs_norm_snd]
        have h2 : 2 * |k - t| ≤ |2 * k + 1| + 3 ^ d := by
          rw [ht]; rcases abs_cases (k - t) with ⟨h, _⟩ | ⟨h, _⟩ <;>
            rcases abs_cases (2 * k + 1) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> omega
        rw [pow_succ]
        calc 2 * |k - t| * (3 ^ d * 3) = (3 * 3 ^ d) * (2 * |k - t|) := by ring
          _ ≤ (3 * 3 ^ d) * (|2 * k + 1| + 3 ^ d) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring

/-- The normalized size `|z|/3^d`. -/
noncomputable def A (s : ℕ × ℤ) : ℝ := |(s.2 : ℝ)| / (3 : ℝ) ^ s.1

lemma A_nonneg (s : ℕ × ℤ) : 0 ≤ A s := by unfold A; positivity

/-- The one-step bound of the note: `|z'|/3^{d'} ≤ 3^e |z| /(2·3^d) + 1/2`. -/
theorem step_bound (s : ℕ × ℤ) (e : Bool) :
    A (step s e) ≤ (if e then 3 else 1) * A s / 2 + 1 / 2 := by
  have h := step_bound_int s e
  have hR : ((2 * |(step s e).2| * 3 ^ s.1 : ℤ) : ℝ) ≤
      (((if e then 3 else 1) * |s.2| + 3 ^ s.1) * 3 ^ (step s e).1 : ℤ) := by
    exact_mod_cast h
  have hP : (0 : ℝ) < 3 ^ s.1 := by positivity
  have hQ : (0 : ℝ) < 3 ^ (step s e).1 := by positivity
  unfold A
  have key : (if e then (3 : ℝ) else 1) * (|(s.2 : ℝ)| / 3 ^ s.1) / 2 + 1 / 2
      = ((if e then (3 : ℝ) else 1) * |(s.2 : ℝ)| + 3 ^ s.1) / (2 * 3 ^ s.1) := by
    field_simp
  rw [key, div_le_div_iff₀ hQ (by positivity)]
  cases e <;> push_cast at hR <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hR ⊢ <;>
    linarith

/-- `U(d,z) = √(|z|/3^d)`. -/
noncomputable def U (s : ℕ × ℤ) : ℝ := Real.sqrt (A s)

/-- The contraction constant `ρ = (1+√3)/(2√2)`, written `(1+√3)·√(1/2)/2`. -/
noncomputable def ρ : ℝ := (1 + Real.sqrt 3) * Real.sqrt (1 / 2) / 2

lemma sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)] <;> try positivity
  · nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- The averaged one-step drift: `E[U'] ≤ ρ U + √(1/2)`. -/
theorem mean_U_le' (s : ℕ × ℤ) :
    (U (step s false) + U (step s true)) / 2 ≤ ρ * U s + Real.sqrt (1 / 2) := by
  have hA := A_nonneg s
  have h0 := step_bound s false
  have h1 := step_bound s true
  simp only [Bool.false_eq_true, ite_false, ite_true, one_mul] at h0 h1
  have hs : 0 ≤ Real.sqrt (1 / 2) := Real.sqrt_nonneg _
  have u0 : U (step s false) ≤ Real.sqrt (A s) * Real.sqrt (1 / 2) + Real.sqrt (1 / 2) := by
    unfold U
    calc Real.sqrt (A (step s false)) ≤ Real.sqrt (A s * (1 / 2) + 1 / 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ ≤ Real.sqrt (A s * (1 / 2)) + Real.sqrt (1 / 2) := sqrt_add_le' (by positivity) (by norm_num)
      _ = _ := by rw [Real.sqrt_mul hA]
  have u1 : U (step s true) ≤
      Real.sqrt 3 * Real.sqrt (A s) * Real.sqrt (1 / 2) + Real.sqrt (1 / 2) := by
    unfold U
    calc Real.sqrt (A (step s true)) ≤ Real.sqrt (3 * A s * (1 / 2) + 1 / 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ ≤ Real.sqrt (3 * A s * (1 / 2)) + Real.sqrt (1 / 2) :=
          sqrt_add_le' (by positivity) (by norm_num)
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
  have : ρ * U s = (Real.sqrt (A s) * Real.sqrt (1 / 2) +
      Real.sqrt 3 * Real.sqrt (A s) * Real.sqrt (1 / 2)) / 2 := by
    unfold ρ U; ring
  rw [this]; linarith

lemma sqrt_half_le_one : Real.sqrt (1 / 2) ≤ 1 := by
  rw [Real.sqrt_le_one]; norm_num

/-- The note's form: `E[U'] ≤ ρ U + 1`. -/
theorem mean_U_le (s : ℕ × ℤ) :
    (U (step s false) + U (step s true)) / 2 ≤ ρ * U s + 1 := by
  have := mean_U_le' s; have := sqrt_half_le_one; linarith

theorem rho_nonneg : 0 ≤ ρ := by unfold ρ; positivity

/-- `ρ < 0.97`. -/
theorem rho_lt : ρ < 97 / 100 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have h3n := Real.sqrt_nonneg 3
  have h2n := Real.sqrt_nonneg (1 / 2)
  have hs3 : Real.sqrt 3 < 1.7321 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq : ρ ^ 2 = (2 + Real.sqrt 3) / 4 := by
    unfold ρ
    have : ((1 + Real.sqrt 3) * Real.sqrt (1 / 2) / 2) ^ 2
        = (1 + 2 * Real.sqrt 3 + Real.sqrt 3 ^ 2) * Real.sqrt (1 / 2) ^ 2 / 4 := by ring
    rw [this, h3, h2]; ring
  have hr := rho_nonneg
  nlinarith

/-- `ρ < 1`. -/
theorem rho_lt_one : ρ < 1 := by have := rho_lt; linarith

/-! ### The mismatch clock: `d` moves exactly at odd offsets -/

theorem fst_step_even (d : ℕ) (z : ℤ) (hz : z % 2 = 0) (e : Bool) :
    (step (d, z) e).1 = d := by
  cases e <;> simp [step, hz]

theorem fst_step_odd_false (d : ℕ) (z : ℤ) (hz : z % 2 ≠ 0) :
    (step (d, z) false).1 = d + 1 := by
  simp [step, hz]

theorem fst_step_odd_true (d : ℕ) (z : ℤ) (hz : z % 2 ≠ 0) :
    (step (d + 1, z) true).1 = d := by
  simp [step, hz]

/-! ### Accessibility helpers -/

/-- `s` can reach equality `(0,0)` by some finite bit string. -/
def Reach (s : ℕ × ℤ) : Prop := ∃ bs : List Bool, run s bs = (0, 0)

lemma reach_zero : Reach (0, 0) := ⟨[], rfl⟩

lemma reach_of_step {s : ℕ × ℤ} (b : Bool) (h : Reach (step s b)) : Reach s := by
  obtain ⟨bs, hbs⟩ := h
  exact ⟨b :: bs, hbs⟩

lemma reach_one : Reach (0, 1) := ⟨[false, false, true], by decide⟩

lemma reach_neg_one : Reach (0, -1) := ⟨[false, true, false, false, true], by decide⟩

end MersenneFairBitChain
end CollatzConjecture
