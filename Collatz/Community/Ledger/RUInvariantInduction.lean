import Mathlib

namespace RUInvariantInduction

/-- State `(r, u, s)` of the word recurrences of note n-61f632ee46. -/
structure St where
  r : ℚ
  u : ℕ
  s : ℕ

/-- Empty word: `r = 0`, `u = 1`, `s = 0`. -/
def init : St := ⟨0, 1, 0⟩

/-- Append one letter: `false` is letter 0, `true` is letter 1. -/
def step (x : St) : Bool → St
  | false => ⟨(x.r + 1) / 2, x.u, x.s + 1⟩
  | true => ⟨3 * x.r / 2, x.u + 2 ^ x.s, x.s + 1⟩

/-- The state after reading the word `w` letter by letter from the left. -/
def run (w : List Bool) : St := w.foldl step init

/-- The joint invariant `r ≥ 0` and `r + u / 2^s ≥ 1`. -/
def Inv (x : St) : Prop := 0 ≤ x.r ∧ 1 ≤ x.r + (x.u : ℚ) / 2 ^ x.s

theorem inv_init : Inv init := by
  simp [Inv, init]

theorem inv_step (x : St) (b : Bool) (h : Inv x) : Inv (step x b) := by
  obtain ⟨h0, h1⟩ := h
  have hp : (0 : ℚ) < 2 ^ x.s := by positivity
  cases b with
  | false =>
    refine ⟨?_, ?_⟩
    · show 0 ≤ (x.r + 1) / 2
      positivity
    · show 1 ≤ (x.r + 1) / 2 + ((x.u : ℕ) : ℚ) / 2 ^ (x.s + 1)
      have e : ((x.u : ℕ) : ℚ) / 2 ^ (x.s + 1) = (x.u : ℚ) / 2 ^ x.s / 2 := by
        rw [pow_succ, div_div]
      rw [e]
      linarith
  | true =>
    refine ⟨?_, ?_⟩
    · show 0 ≤ 3 * x.r / 2
      positivity
    · show 1 ≤ 3 * x.r / 2 + (((x.u + 2 ^ x.s : ℕ)) : ℚ) / 2 ^ (x.s + 1)
      have e : (((x.u + 2 ^ x.s : ℕ)) : ℚ) / 2 ^ (x.s + 1)
          = (x.u : ℚ) / 2 ^ x.s / 2 + 1 / 2 := by
        push_cast
        rw [pow_succ]
        field_simp
      rw [e]
      linarith

theorem inv_foldl (w : List Bool) (x : St) (h : Inv x) : Inv (w.foldl step x) := by
  induction w generalizing x with
  | nil => simpa using h
  | cons b w ih => exact ih (step x b) (inv_step x b h)

theorem s_foldl (w : List Bool) (x : St) : (w.foldl step x).s = x.s + w.length := by
  induction w generalizing x with
  | nil => simp
  | cons b w ih =>
    rw [List.foldl_cons, ih]
    cases b <;> simp [step] <;> omega

/-- `s` is the length of the word. -/
theorem run_s (w : List Bool) : (run w).s = w.length := by
  simp [run, s_foldl, init]

/-- `r_w ≥ 0` for every word `w`. -/
theorem run_r_nonneg (w : List Bool) : 0 ≤ (run w).r :=
  (inv_foldl w init inv_init).1

/-- The joint invariant `r_w + u_w / 2^|w| ≥ 1` for every word `w`. -/
theorem run_r_add_u_div_ge_one (w : List Bool) :
    1 ≤ (run w).r + ((run w).u : ℚ) / 2 ^ w.length := by
  have h : Inv (run w) := inv_foldl w init inv_init
  rw [← run_s w]
  exact h.2

end RUInvariantInduction
