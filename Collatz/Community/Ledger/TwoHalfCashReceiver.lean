import Mathlib

/-!
# The two-half cash receiver: affine word formula and the clock witness

Part lean-092b960cbd6a, pieces of kelvinleung's note n-1c550f87a2.

In the shifted coordinate `z = x + 1` an odd shortcut maps `z ↦ (3/2) z` and a half maps
`z ↦ z/2 + 1/2`.  For a receiver word `σ` (`true` = odd, read left to right):

* `eval_affine` : `eval σ z = slope σ * z + C σ` with `slope σ = 3^j / 2^(j+H)` and
  `C σ = Σ_{halves} 3^(odds after) / 2^(letters after + 1)`.  Numbering the halves backwards
  this is `Σ_i 3^(q_i) / 2^(q_i + i)`, the note's exact shifted intercept.
* `w2` = `O^12 H O^13 H O^12`; `w2_slope : slope w2 = 3^37/2^39` and
  `w2_C : C w2 = 3^12/2^13 + 3^25/2^27`  (so `q = (12, 25)`, `j = 37`, `H = 2`).
* `pm_spec` : a fuel-bounded square-and-multiply `pm a n fuel b = a^b % n` for `b < 2^fuel`.
* `witness` : with `b = 75858596928`,
  `3^37 ∣ 2^b (3^12 2^14 + 3^25 - 2^27) + 2^27`, i.e.
  `2^(-b) ≡ 1 - 3^12/2^13 - 3^25/2^27 (mod 3^37)`: the full depth-37 receiver congruence.
* `price_j37` : `3^37 > 4·196609·2^39` and `3^36 ≤ 4·196609·2^38`, so `j_H = 37` at `H = 2`.

Not here: the minimality of `b` over all 741 tuples (finite enumeration), the reduction to
`J = min(j_H, 39)` for general `H`, and the 17-residue phase cover (log enclosures).
-/

namespace CollatzConjecture.TwoHalfCashReceiver

def step (c : Bool) (z : ℚ) : ℚ := if c then 3/2 * z else z/2 + 1/2

def eval : List Bool → ℚ → ℚ
  | [], z => z
  | c :: σ, z => eval σ (step c z)

def odds : List Bool → ℕ
  | [] => 0
  | c :: σ => odds σ + (if c then 1 else 0)

def slope (σ : List Bool) : ℚ := 3^(odds σ) / 2^σ.length

def C : List Bool → ℚ
  | [] => 0
  | c :: σ => (if c then 0 else slope σ / 2) + C σ

theorem odds_true (σ : List Bool) : odds (true :: σ) = odds σ + 1 := by simp [odds]
theorem odds_false (σ : List Bool) : odds (false :: σ) = odds σ := by simp [odds]

theorem slope_true (σ : List Bool) : slope (true :: σ) = slope σ * (3/2) := by
  rw [slope, slope, odds_true, List.length_cons, pow_succ, pow_succ]
  ring

theorem slope_false (σ : List Bool) : slope (false :: σ) = slope σ / 2 := by
  rw [slope, slope, odds_false, List.length_cons, pow_succ]
  ring

theorem C_true (σ : List Bool) : C (true :: σ) = C σ := by simp [C]
theorem C_false (σ : List Bool) : C (false :: σ) = slope σ / 2 + C σ := by simp [C]
theorem step_true (z : ℚ) : step true z = 3/2 * z := by simp [step]
theorem step_false (z : ℚ) : step false z = z/2 + 1/2 := by simp [step]
theorem eval_cons (c : Bool) (σ : List Bool) (z : ℚ) : eval (c :: σ) z = eval σ (step c z) := rfl

theorem eval_affine (σ : List Bool) : ∀ z, eval σ z = slope σ * z + C σ := by
  induction σ with
  | nil => intro z; simp [eval, slope, C, odds]
  | cons c σ ih =>
    intro z
    rw [eval_cons, ih]
    cases c
    · rw [step_false, slope_false, C_false]
      ring
    · rw [step_true, slope_true, C_true]
      ring

/-- The receiver word `O^12 H O^13 H O^12`. -/
def w2 : List Bool :=
  List.replicate 12 true ++ [false] ++ List.replicate 13 true ++ [false] ++ List.replicate 12 true

set_option maxRecDepth 100000 in
theorem w2_slope : slope w2 = 3^37 / 2^39 := by decide +kernel

set_option maxRecDepth 100000 in
theorem w2_C : C w2 = 3^12 / 2^13 + 3^25 / 2^27 := by decide +kernel

/-- Square-and-multiply with explicit fuel. -/
def sqStep (a n bit r : ℕ) : ℕ := if bit = 1 then r * r % n * a % n else r * r % n

def pm (a n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | fuel+1, b => sqStep a n (b % 2) (pm a n fuel (b / 2))

theorem sq_mod (a n x : ℕ) :
    (x % n) * (x % n) % n * a % n = x * x * a % n := by
  have hx := Nat.mod_modEq x n
  have h : Nat.ModEq n ((x % n) * (x % n) % n * a % n) (x * x * a) :=
    (Nat.mod_modEq _ n).trans (((Nat.mod_modEq _ n).trans (hx.mul hx)).mul_right a)
  calc (x % n) * (x % n) % n * a % n = (x % n) * (x % n) % n * a % n % n :=
        (Nat.mod_mod _ _).symm
    _ = x * x * a % n := h

theorem sq_mod' (n x : ℕ) : (x % n) * (x % n) % n = x * x % n := by
  have hx := Nat.mod_modEq x n
  have h : Nat.ModEq n ((x % n) * (x % n) % n) (x * x) :=
    (Nat.mod_modEq _ n).trans (hx.mul hx)
  calc (x % n) * (x % n) % n = (x % n) * (x % n) % n % n := (Nat.mod_mod _ _).symm
    _ = x * x % n := h

theorem pm_spec (a n : ℕ) : ∀ fuel b, b < 2^fuel → pm a n fuel b = a^b % n := by
  intro fuel
  induction fuel with
  | zero =>
    intro b hb
    have : b = 0 := by simp at hb; omega
    subst this
    simp [pm]
  | succ fuel ih =>
    intro b hb
    have hb2 : b / 2 < 2^fuel := by rw [pow_succ] at hb; omega
    show sqStep a n (b % 2) (pm a n fuel (b / 2)) = a^b % n
    rw [ih (b/2) hb2, sqStep]
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · rw [if_neg (by omega), sq_mod']
      congr 1
      have e : b = (b/2) * 2 := by omega
      conv_rhs => rw [e, pow_mul, sq]
    · rw [if_pos h, sq_mod]
      congr 1
      have e : b = (b/2) * 2 + 1 := by omega
      conv_rhs => rw [e, pow_succ, pow_mul, sq]

set_option maxRecDepth 100000 in
/-- The full depth-37 congruence for `q = (12, 25)` at `b = 75858596928`. -/
theorem witness :
    (2^75858596928 * (3^12 * 2^14 + 3^25 - 2^27) + 2^27) % 3^37 = 0 := by
  rw [Nat.add_mod, Nat.mul_mod, ← pm_spec 2 (3^37) 37 75858596928 (by norm_num)]
  decide +kernel

theorem price_j37 : 4 * 196609 * 2^39 < 3^37 ∧ 3^36 ≤ 4 * 196609 * 2^38 := by
  constructor <;> norm_num

#print axioms eval_affine
#print axioms w2_C
#print axioms witness

end CollatzConjecture.TwoHalfCashReceiver
