import Mathlib

/-!
# Signed zero / minus-one normal form for fixed affine Shield helpers

A helper `c = α C + β` whose two arms follow *fixed* parity words is treated
symbolically: the words act on `ℚ` by signed shortcut steps.  Everything here is
a statement about fixed-contact-word hypotheses (identities in the symbol `C`),
not about all possible actual contacts.
-/

namespace CollatzConjecture.ShieldSignedNormalForm

/-- One signed shortcut step with a prescribed parity bit. -/
def sstep (b : Bool) (x : ℚ) : ℚ := if b then (3*x+1)/2 else x/2

/-- Run a fixed parity word. -/
def run : List Bool → ℚ → ℚ
  | [], x => x
  | b :: w, x => run w (sstep b x)

def odds (w : List Bool) : ℕ := w.count true
def evens (w : List Bool) : ℕ := w.count false

theorem odds_add_evens (w : List Bool) : odds w + evens w = w.length :=
  List.count_true_add_count_false w

/-- A fixed word acts affinely with slope `3^odds / 2^length`. -/
theorem run_affine (w : List Bool) (x : ℚ) :
    run w x = (3:ℚ)^(odds w) / 2^(w.length) * x + run w 0 := by
  induction w generalizing x with
  | nil => simp [run, odds]
  | cons b w ih =>
    simp only [run]
    rw [ih (sstep b x), ih (sstep b 0)]
    cases b <;> simp [sstep, odds, pow_succ] <;> ring

theorem sstep_gt (b : Bool) {x : ℚ} (h : -1 < x) : -1 < sstep b x := by
  cases b <;> simp [sstep] <;> linarith

theorem run_gt (w : List Bool) {x : ℚ} (h : -1 < x) : -1 < run w x := by
  induction w generalizing x with
  | nil => exact h
  | cons b w ih => exact ih (sstep_gt b h)

theorem sstep_pos (b : Bool) {x : ℚ} (h : 0 < x) : 0 < sstep b x := by
  cases b <;> simp [sstep] <;> linarith

theorem run_pos (w : List Bool) {x : ℚ} (h : 0 < x) : 0 < run w x := by
  induction w generalizing x with
  | nil => exact h
  | cons b w ih => exact ih (sstep_pos b h)

/-- A signed trajectory reaching `-1` starts in `[-2^r, -1]`, `r` its even count. -/
theorem minus_one_bound (w : List Bool) {β : ℚ} (h : run w β = -1) :
    -(2:ℚ)^(evens w) ≤ β ∧ β ≤ -1 := by
  induction w generalizing β with
  | nil => simp only [run] at h; simp [h, evens]
  | cons b w ih =>
    simp only [run] at h
    obtain ⟨h1, -⟩ := ih h
    have hb : β ≤ -1 := by
      by_contra hc
      have := run_gt w (sstep_gt b (lt_of_not_ge hc))
      linarith
    refine ⟨?_, hb⟩
    have hp : (1:ℚ) ≤ 2^(evens w) := one_le_pow₀ (by norm_num)
    cases b
    · have he : evens (false :: w) = evens w + 1 := by simp [evens]
      rw [he, pow_succ]; simp only [sstep] at h1; simp at h1; linarith
    · have he : evens (true :: w) = evens w := by simp [evens]
      rw [he]; simp only [sstep] at h1; simp at h1; linarith

/-- A signed trajectory reaching `0` starts at a nonpositive value. -/
theorem zero_bound (w : List Bool) {β : ℚ} (h : run w β = 0) : β ≤ 0 := by
  by_contra hc
  have := run_pos w (lt_of_not_ge hc)
  linarith

/-- Lower bound for the helper: `α C + β ≥ α (C - (3/2)^e)` whenever
`α = 2^(r+e+δ)/3^e` and `β ≥ -2^r`. -/
theorem helper_lower {r e δ : ℕ} {β C : ℚ} (hβ : -(2:ℚ)^r ≤ β) :
    (2:ℚ)^(r+e+δ)/3^e * (C - (3/2)^e) ≤ (2:ℚ)^(r+e+δ)/3^e * C + β := by
  have h : (2:ℚ)^(r+e+δ)/3^e * (3/2)^e = 2^r * 2^δ := by
    rw [div_pow, pow_add, pow_add]; field_simp
  have hd : (1:ℚ) ≤ 2^δ := one_le_pow₀ (by norm_num)
  have hr : (0:ℚ) ≤ 2^r := by positivity
  nlinarith [h]

/-- Separate matching of the exponents of `2` and `3`. -/
theorem two_three_inj {a b c d : ℕ} (h : 2^a * 3^b = 2^c * 3^d) : a = c ∧ b = d := by
  have h2 := congrArg (fun n => n.factorization 2) h
  have h3 := congrArg (fun n => n.factorization 3) h
  simp [Nat.factorization_mul, Nat.factorization_pow, Nat.prime_two.factorization,
    Nat.prime_three.factorization] at h2 h3
  exact ⟨h2, h3⟩

/-- Slope extraction from an affine identity in the symbol `C`. -/
theorem slope_of {w : List Bool} {a β γ δ : ℚ}
    (h : ∀ C : ℚ, run w (a*C+β) = γ*C+δ) :
    (3:ℚ)^(odds w) / 2^(w.length) * a = γ ∧ run w β = δ := by
  have h1 := h 1
  have h0 := h 0
  rw [run_affine] at h1 h0
  constructor
  · linear_combination h1 - h0
  · rw [run_affine]; simpa using h0

/-- **Crossed orientation.** The helper lower arm reaches `0` along the buyer
lower arm `C/2^p`, and the helper upper arm reaches `-1` along the buyer upper arm
`9(3/2)^t C - 1`.  Then `α = 2^(r+e)/3^e` with `e = o₀`, `r = j₁ - o₁`, and
`(1-2^r)/9 ≤ β ≤ 0`. -/
theorem crossed_normal_form (w0 w1 : List Bool) (p t : ℕ) (α β : ℚ)
    (h0 : ∀ C : ℚ, run w0 (α*C+β) = (1/2^p)*C + 0)
    (h1 : ∀ C : ℚ, run w1 ((9*α)*C+(9*β-1)) = (9*3^t/2^t)*C + (-1)) :
    run w0 β = 0 ∧ run w1 (9*β-1) = -1 ∧
      α = 2^(evens w1 + odds w0) / 3^(odds w0) ∧ (1 - 2^(evens w1))/9 ≤ β ∧ β ≤ 0 := by
  obtain ⟨s0, r0⟩ := slope_of h0
  obtain ⟨s1, r1⟩ := slope_of h1
  have a0 : α * 3^(odds w0) * 2^p = 2^(w0.length) := by
    field_simp at s0; linear_combination s0
  have a1 : α * 3^(odds w1) * 2^t = 3^t * 2^(w1.length) := by
    field_simp at s1; linear_combination s1
  have key : (2:ℚ)^(w0.length + t) * 3^(odds w1) = 2^(w1.length + p) * 3^(t + odds w0) := by
    rw [pow_add, pow_add, pow_add]
    linear_combination (-(3^(odds w1) * 2^t)) * a0 + (3^(odds w0) * 2^p) * a1
  obtain ⟨e2, e3⟩ := two_three_inj (by exact_mod_cast key)
  have hl := odds_add_evens w1
  have hj : w0.length = evens w1 + odds w0 + p := by omega
  refine ⟨r0, r1, ?_, ?_, zero_bound w0 r0⟩
  · rw [hj, pow_add] at a0
    field_simp
    have : (0:ℚ) < 2^p := by positivity
    nlinarith [a0]
  · have := (minus_one_bound w1 r1).1
    linarith

/-- **Straight orientation.** The helper upper arm reaches `0` along the buyer
lower arm and the helper lower arm reaches `-1` along the buyer upper arm.  Then
`α = 2^(r+e+2)/3^e` with `e = o₀ + 2`, and `-2^r ≤ β ≤ -1`, `9β - 1 ≤ 0`. -/
theorem straight_normal_form (w0 w1 : List Bool) (p t : ℕ) (α β : ℚ)
    (h0 : ∀ C : ℚ, run w0 ((9*α)*C+(9*β-1)) = (1/2^p)*C + 0)
    (h1 : ∀ C : ℚ, run w1 (α*C+β) = (9*3^t/2^t)*C + (-1)) :
    run w0 (9*β-1) = 0 ∧ run w1 β = -1 ∧
      α = 2^(evens w1 + (odds w0 + 2) + 2) / 3^(odds w0 + 2) ∧
      -(2:ℚ)^(evens w1) ≤ β ∧ β ≤ -1 := by
  obtain ⟨s0, r0⟩ := slope_of h0
  obtain ⟨s1, r1⟩ := slope_of h1
  have a0 : α * 3^(odds w0 + 2) * 2^p = 2^(w0.length) := by
    field_simp at s0; rw [pow_add]; linear_combination s0
  have a1 : α * 3^(odds w1) * 2^t = 3^(t+2) * 2^(w1.length) := by
    field_simp at s1; rw [pow_add]; linear_combination s1
  have key : (2:ℚ)^(w0.length + t) * 3^(odds w1) =
      2^(w1.length + p) * 3^(t + 2 + (odds w0 + 2)) := by
    rw [pow_add, pow_add, pow_add (3:ℚ) (t+2)]
    linear_combination (-(3^(odds w1) * 2^t)) * a0 + (3^(odds w0 + 2) * 2^p) * a1
  obtain ⟨e2, e3⟩ := two_three_inj (by exact_mod_cast key)
  have hl := odds_add_evens w1
  have hj : w0.length = evens w1 + (odds w0 + 2) + 2 + p := by omega
  refine ⟨r0, r1, ?_, minus_one_bound w1 r1⟩
  rw [hj, pow_add (2:ℚ) _ p] at a0
  field_simp
  have : (0:ℚ) < 2^p := by positivity
  nlinarith [a0]

end CollatzConjecture.ShieldSignedNormalForm
