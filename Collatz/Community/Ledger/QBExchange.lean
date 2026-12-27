import Mathlib

/-!
[lean-b] lean-f4e801c8d885 stage 1 prep: Q(B) exchange identity
+ pairwise type winners + suffix positivity (thinking-e
n-9cf52c4463/n-11eb9a3e5f). Step B' = (3^q B + c)/2 over ℚ,
q ∈ {0,1} via multiplier a ∈ {1,3}, s = a - 2.
List suffix + r=0 closed form (start B=0) included. crit formula NOT in file: goal's b is undefined there (flagged remainder).
Abstract only; Q(B) optimality NOT established.
-/

namespace CollatzConjecture.QBExchange

def step (a c B : ℚ) : ℚ := (a * B + c) / 2

/-- (1) Exchange: (a;b) - (b;a) = (s_b c_a - s_a c_b)/4 for any
incoming B, s = multiplier - 2. Holds for all multipliers,
in particular a ∈ {1,3} (q ∈ {0,1}). -/
theorem exchange (aa ca ab cb B : ℚ) :
    step ab cb (step aa ca B) - step aa ca (step ab cb B)
      = ((ab - 2) * ca - (aa - 2) * cb) / 4 := by
  unfold step; ring

/-- (2) Pairwise winners. Types: G0 (a=1, c∈(0,1)), G1 (a=3,
c∈(0,1)), B0 (a=1, c=-2), B1 (a=3, c=-2). "X > Y" means X
before Y gives strictly larger final B for any incoming B.
Allowed transitions B1->{G0,B0}, G0->{G1}, G1->{B1,B0},
B0->{G0} are exactly the non-inversions below. -/
theorem B1_before_G0 {c B : ℚ} (hc0 : 0 < c) (hc1 : c < 1) :
    step 1 c (step 3 (-2) B) > step 3 (-2) (step 1 c B) := by
  have h := exchange 3 (-2) 1 c B
  linarith

theorem G0_before_G1 {c d B : ℚ} (hc0 : 0 < c) (hc1 : c < 1)
    (hd0 : 0 < d) (hd1 : d < 1) :
    step 3 d (step 1 c B) > step 1 c (step 3 d B) := by
  have h := exchange 1 c 3 d B
  linarith

theorem G1_before_B1 {c B : ℚ} (hc0 : 0 < c) (hc1 : c < 1) :
    step 3 (-2) (step 3 c B) > step 3 c (step 3 (-2) B) := by
  have h := exchange 3 c 3 (-2) B
  linarith

theorem B0_before_G0 {c B : ℚ} (hc0 : 0 < c) (hc1 : c < 1) :
    step 1 c (step 1 (-2) B) > step 1 (-2) (step 1 c B) := by
  have h := exchange 1 (-2) 1 c B
  linarith

theorem G1_before_B0 {c B : ℚ} (hc0 : 0 < c) (hc1 : c < 1) :
    step 1 (-2) (step 3 c B) > step 3 c (step 1 (-2) B) := by
  have h := exchange 3 c 1 (-2) B
  linarith

theorem B1_before_B0 (B : ℚ) :
    step 1 (-2) (step 3 (-2) B) > step 3 (-2) (step 1 (-2) B) := by
  have h := exchange 3 (-2) 1 (-2) B
  linarith

/-- Suffix positivity: any later steps form x ↦ P x + K with
P > 0 (product of multipliers 1,3 over 2^n), so a strict
adjacent-swap gain survives to the final B. Stated for a
single affine suffix; list form below. -/
theorem suffix_strict {P K x y : ℚ} (hP : 0 < P) (h : x < y) :
    P * x + K < P * y + K := by
  linarith [mul_lt_mul_of_pos_left h hP]

theorem step_multiplier_pos {a : ℚ} (ha : a = 1 ∨ a = 3) :
    0 < a / 2 := by
  rcases ha with rfl | rfl <;> norm_num

/-- Apply steps in list order: head first. -/
def evalSteps : List (ℚ × ℚ) → ℚ → ℚ
  | [], B => B
  | (a, c) :: rest, B => evalSteps rest (step a c B)

theorem evalSteps_strictMono {steps : List (ℚ × ℚ)}
    (hpos : ∀ p ∈ steps, 0 < p.1) :
    StrictMono (evalSteps steps) := by
  induction steps with
  | nil => intro x y h; exact h
  | cons p rest ih =>
    obtain ⟨a, c⟩ := p
    intro x y h
    have ha : 0 < a := hpos (a, c) (by simp)
    have hrest : ∀ q ∈ rest, 0 < q.1 :=
      fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    have hstep : step a c x < step a c y := by
      unfold step
      have := mul_lt_mul_of_pos_left h ha
      linarith
    exact ih hrest hstep

theorem evalSteps_lt {steps : List (ℚ × ℚ)} {x y : ℚ}
    (hpos : ∀ p ∈ steps, 0 < p.1) (h : x < y) :
    evalSteps steps x < evalSteps steps y :=
  evalSteps_strictMono hpos h

theorem evalSteps_lt_of_mem {steps : List (ℚ × ℚ)} {x y : ℚ}
    (hmem : ∀ p ∈ steps, p.1 = 1 ∨ p.1 = 3) (h : x < y) :
    evalSteps steps x < evalSteps steps y := by
  apply evalSteps_lt _ h
  intro p hp
  rcases hmem p hp with h | h <;> rw [h] <;> norm_num

theorem evalSteps_append (l1 l2 : List (ℚ × ℚ)) (B : ℚ) :
    evalSteps (l1 ++ l2) B = evalSteps l2 (evalSteps l1 B) := by
  induction l1 generalizing B with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a, c⟩ := p
    simp only [List.cons_append, evalSteps]
    exact ih (step a c B)

theorem eval_g0_replicate (n : ℕ) (c B : ℚ) :
    evalSteps (List.replicate n (1, c)) B = c + (B - c) / 2 ^ n := by
  induction n generalizing B with
  | zero => simp [evalSteps]
  | succ n ih =>
    have h2 : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    simp only [List.replicate_succ, evalSteps]
    rw [ih]
    unfold step
    field_simp
    ring

theorem eval_g1_replicate (k : ℕ) (c B : ℚ) :
    evalSteps (List.replicate k (3, c)) B
      = -c + (B + c) * (3 / 2) ^ k := by
  induction k generalizing B with
  | zero => simp [evalSteps]
  | succ k ih =>
    simp only [List.replicate_succ, evalSteps]
    rw [ih]
    unfold step
    rw [pow_succ]
    ring

/-- r = 0 closed form, starting B = 0 (exact-verified; the
formula fails for general starting B): G0^(L-k) then G1^k. -/
theorem r0_closed_form (L k : ℕ) (c : ℚ) :
    evalSteps (List.replicate (L - k) (1, c)
        ++ List.replicate k (3, c)) 0
      = 2 * c * (3 / 2) ^ k - c - c * (3 / 2) ^ k / 2 ^ (L - k) := by
  rw [evalSteps_append, eval_g0_replicate, eval_g1_replicate]
  have h2 : (2 : ℚ) ^ (L - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  ring

end CollatzConjecture.QBExchange
