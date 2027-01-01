import Mathlib

/-!
# Equal-grade fifth-power charge (n-c25f85d92d, equal-slope part)

The equal-slope batch solver of n-c25f85d92d acts on `x = |c|`:
* `x = 0`: done, no letters;
* `x` even: halve once (one letter);
* `x` odd: orient `c ≡ 1 (mod 4)` (`c = x` if `x ≡ 1 mod 4`, else `c = -x`), put
  `m = ν₂(3c+1) ≥ 2`; the raise/halve/lower batch costs `m+1` letters and ends at
  `x' = |((3c+1)/2^m - 1)/2|`.

In natural numbers: for `x ≡ 1 (mod 4)`, `3x+1 = 2^m·o` and `x' = (o-1)/2`;
for `x ≡ 3 (mod 4)`, `3x-1 = 2^m·o` and `x' = (o+1)/2`.

Main theorem `cost_bound`: `4^cost(x) ≤ 64·(1+x)^5` for every `x`, i.e.
`cost(x) ≤ (5/2)·log₂(1+x) + 3` (`cost_le_log`). The table for `x ≤ 20`
(`cost_table`) is the one printed in the note.
-/

namespace CollatzConjecture.EqualGradeFifthPowerCharge

/-- `split2 f n = (m, o)` strips factors of two: `n = 2^m * o` (fuel `f`). -/
def split2 : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | f+1, n =>
    if n ≠ 0 ∧ n % 2 = 0 then ((split2 f (n/2)).1 + 1, (split2 f (n/2)).2) else (0, n)

theorem split2_spec : ∀ f n, 2 ^ (split2 f n).1 * (split2 f n).2 = n := by
  intro f
  induction f with
  | zero => intro n; simp [split2]
  | succ f ih =>
    intro n
    unfold split2
    split_ifs with h
    · have := ih (n/2)
      rw [pow_succ]
      calc 2 ^ (split2 f (n / 2)).1 * 2 * (split2 f (n / 2)).2
          = 2 * (2 ^ (split2 f (n / 2)).1 * (split2 f (n / 2)).2) := by ring
        _ = n := by rw [this]; omega
    · simp

theorem split2_odd : ∀ f n, 0 < n → n ≤ f → (split2 f n).2 % 2 = 1 := by
  intro f
  induction f with
  | zero => intro n h0 h; omega
  | succ f ih =>
    intro n h0 hn
    unfold split2
    split_ifs with h
    · exact ih (n/2) (by omega) (by omega)
    · simp only
      omega

/-- The odd batch: `(letters, next x)`. -/
def batch (x : ℕ) : ℕ × ℕ :=
  if x % 4 = 1 then
    ((split2 (3*x+1) (3*x+1)).1 + 1, ((split2 (3*x+1) (3*x+1)).2 - 1) / 2)
  else
    ((split2 (3*x-1) (3*x-1)).1 + 1, ((split2 (3*x-1) (3*x-1)).2 + 1) / 2)

/-- Solver letter count with fuel. -/
def costF : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, x =>
    if x = 0 then 0
    else if x % 2 = 0 then 1 + costF f (x/2)
    else (batch x).1 + costF f (batch x).2

/-- Equal-grade solver cost (fuel `x+1` suffices, see `costF_fuel`). -/
def cost (x : ℕ) : ℕ := costF (x+1) x

/-- The table of n-c25f85d92d for `x = 0,…,20`. -/
theorem cost_table :
    (List.range 21).map cost = [0,3,4,7,5,5,8,10,6,10,6,9,9,8,11,11,7,11,11,9,7] := by
  decide

/-- Common shape of an odd batch. -/
theorem batch_spec (x : ℕ) (hx : x % 2 = 1) :
    ∃ m, (batch x).1 = m + 1 ∧ 2 ≤ m ∧ 2 ^ m ≤ 3*x+1 ∧
      2 * 2 ^ m * (1 + (batch x).2) ≤ 3*x+1+3*2^m := by
  unfold batch
  split_ifs with h4
  · set n := 3*x+1 with hn
    have spec := split2_spec n n
    have odd := split2_odd n n (by omega) le_rfl
    set m := (split2 n n).1
    set o := (split2 n n).2
    refine ⟨m, rfl, ?_, ?_, ?_⟩
    · by_contra hm
      interval_cases m <;> simp at spec <;> omega
    · have : 1 ≤ o := by omega
      calc 2 ^ m = 2 ^ m * 1 := by ring
        _ ≤ 2 ^ m * o := Nat.mul_le_mul_left _ this
        _ = 3*x+1 := spec
    · have h2 : 2 * (1 + (o - 1) / 2) = o + 1 := by omega
      calc 2 * 2 ^ m * (1 + (o - 1) / 2) = 2 ^ m * (2 * (1 + (o - 1) / 2)) := by ring
        _ = 2 ^ m * o + 2 ^ m := by rw [h2]; ring
        _ ≤ 3*x+1+3*2^m := by rw [spec]; omega
  · have h3 : x % 4 = 3 := by omega
    set n := 3*x-1 with hn
    have spec := split2_spec n n
    have odd := split2_odd n n (by omega) le_rfl
    set m := (split2 n n).1
    set o := (split2 n n).2
    refine ⟨m, rfl, ?_, ?_, ?_⟩
    · by_contra hm
      interval_cases m <;> simp at spec <;> omega
    · have : 1 ≤ o := by omega
      calc 2 ^ m = 2 ^ m * 1 := by ring
        _ ≤ 2 ^ m * o := Nat.mul_le_mul_left _ this
        _ = 3*x-1 := spec
        _ ≤ 3*x+1 := by omega
    · have h2 : 2 * (1 + (o + 1) / 2) = o + 3 := by omega
      calc 2 * 2 ^ m * (1 + (o + 1) / 2) = 2 ^ m * (2 * (1 + (o + 1) / 2)) := by ring
        _ = 2 ^ m * o + 3 * 2 ^ m := by rw [h2]; ring
        _ ≤ 3*x+1+3*2^m := by rw [spec]; omega

theorem batch_lt (x : ℕ) (hx : x % 2 = 1) : (batch x).2 < x := by
  by_cases h1 : x = 1
  · subst h1; decide
  obtain ⟨m, -, hm, hP, hA⟩ := batch_spec x hx
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  generalize 2 ^ m = Q at *
  generalize (batch x).2 = y at *
  have e : 2 * Q * (1 + y) = 2 * Q + 2 * (Q * y) := by ring
  have hy : 4 * y ≤ Q * y := Nat.mul_le_mul_right _ h4
  rw [e] at hA
  generalize Q * y = z at *
  omega

theorem costF_fuel : ∀ f g x, x < f → x < g → costF f x = costF g x := by
  intro f
  induction f with
  | zero => intro g x h; omega
  | succ f ih =>
    intro g x hf hg
    cases g with
    | zero => omega
    | succ g =>
      unfold costF
      split_ifs with h0 h2
      · rfl
      · rw [ih g (x/2) (by omega) (by omega)]
      · have := batch_lt x (by omega)
        rw [ih g (batch x).2 (by omega) (by omega)]

/-- The fifth-power charge inequality for one odd batch at `x ≥ 21`. -/
theorem core (x P y : ℕ) (hx : 21 ≤ x) (hP : P = 4 ∨ P = 8 ∨ P = 16 ∨ 32 ≤ P)
    (hPx : P ≤ 3*x+1) (hA : 2*P*(1+y) ≤ 3*x+1+3*P) :
    4*P^2*(1+y)^5 ≤ (1+x)^5 := by
  have key : (2*P*(1+y))^5 ≤ 8*P^3*(1+x)^5 := by
    rcases hP with h | h | h | h
    · subst h
      have l : 100 * (2*4*(1+y)) ≤ 346 * (1+x) := by omega
      have l5 := Nat.pow_le_pow_left l 5
      have : 100^5 * (2*4*(1+y))^5 ≤ 100^5 * (8*4^3*(1+x)^5) := by
        calc 100^5 * (2*4*(1+y))^5 = (100 * (2*4*(1+y)))^5 := by ring
          _ ≤ (346 * (1+x))^5 := l5
          _ = 346^5 * (1+x)^5 := by ring
          _ ≤ 100^5 * (8*4^3*(1+x)^5) := by
            have : (346:ℕ)^5 ≤ 100^5 * (8*4^3) := by norm_num
            calc 346^5 * (1+x)^5 ≤ (100^5 * (8*4^3)) * (1+x)^5 :=
                  Nat.mul_le_mul_right _ this
              _ = 100^5 * (8*4^3*(1+x)^5) := by ring
      exact Nat.le_of_mul_le_mul_left this (by norm_num)
    · subst h
      have l : 2*8*(1+y) ≤ 5 * (1+x) := by omega
      have l5 := Nat.pow_le_pow_left l 5
      calc (2*8*(1+y))^5 ≤ (5 * (1+x))^5 := l5
        _ = 5^5 * (1+x)^5 := by ring
        _ ≤ 8*8^3*(1+x)^5 := Nat.mul_le_mul_right _ (by norm_num)
    · subst h
      have l : 2*16*(1+y) ≤ 8 * (1+x) := by omega
      have l5 := Nat.pow_le_pow_left l 5
      calc (2*16*(1+y))^5 ≤ (8 * (1+x))^5 := l5
        _ = 8^5 * (1+x)^5 := by ring
        _ ≤ 8*16^3*(1+x)^5 := Nat.mul_le_mul_right _ (by norm_num)
    · have l : 2*P*(1+y) ≤ 12 * (1+x) := by omega
      have l5 := Nat.pow_le_pow_left l 5
      have p3 : 32^3 ≤ P^3 := Nat.pow_le_pow_left h 3
      calc (2*P*(1+y))^5 ≤ (12 * (1+x))^5 := l5
        _ = 12^5 * (1+x)^5 := by ring
        _ ≤ 8*P^3*(1+x)^5 := Nat.mul_le_mul_right _ (by omega)
  have hpos : 0 < 8 * P^3 := by
    have : 0 < P := by omega
    positivity
  have expand : (2*P*(1+y))^5 = 8*P^3 * (4*P^2*(1+y)^5) := by ring
  rw [expand] at key
  exact Nat.le_of_mul_le_mul_left key hpos

theorem even_step (y : ℕ) (hy : 1 ≤ y) : 4*(1+y)^5 ≤ (1+2*y)^5 := by
  have l : 4*(1+y) ≤ 3*(1+2*y) := by omega
  have l5 := Nat.pow_le_pow_left l 5
  rw [mul_pow, mul_pow] at l5
  have : 3^5 * (4*(1+y)^5) ≤ 3^5 * (1+2*y)^5 := by
    calc 3^5 * (4*(1+y)^5) ≤ 4^5 * (1+y)^5 := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 3^5 * (1+2*y)^5 := l5
  exact Nat.le_of_mul_le_mul_left this (by norm_num)

theorem small : ∀ x < 21, 4^(costF 21 x) ≤ 64*(1+x)^5 := by decide

theorem costF_bound : ∀ x f, x < f → 4^(costF f x) ≤ 64*(1+x)^5 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro f hf
    by_cases hs : x < 21
    · rw [costF_fuel f 21 x hf (by omega)]
      exact small x hs
    · obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      unfold costF
      have hx0 : x ≠ 0 := by omega
      rw [if_neg hx0]
      split_ifs with he
      · -- even
        obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
        have hy2 : 2 * y / 2 = y := by omega
        rw [hy2]
        have IH := ih y (by omega) f (by omega)
        rw [pow_add, pow_one]
        calc 4 * 4 ^ costF f y ≤ 4 * (64 * (1+y)^5) := Nat.mul_le_mul_left _ IH
          _ = 64 * (4 * (1+y)^5) := by ring
          _ ≤ 64 * (1 + 2*y)^5 := Nat.mul_le_mul_left _ (even_step y (by omega))
      · -- odd
        have hodd : x % 2 = 1 := by omega
        have hlt := batch_lt x hodd
        obtain ⟨m, hm1, hm, hP, hA⟩ := batch_spec x hodd
        have IH := ih (batch x).2 hlt f (by omega)
        rw [hm1, pow_add]
        have h4m : 4 ^ (m+1) = 4 * (2^m)^2 := by
          rw [pow_succ, ← pow_mul, mul_comm m 2, pow_mul]; norm_num; ring
        rw [h4m]
        have hcase : 2^m = 4 ∨ 2^m = 8 ∨ 2^m = 16 ∨ 32 ≤ 2^m := by
          rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ 5 ≤ m by omega) with h | h | h | h
          · left; subst h; norm_num
          · right; left; subst h; norm_num
          · right; right; left; subst h; norm_num
          · right; right; right
            calc 32 = 2^5 := by norm_num
              _ ≤ 2^m := Nat.pow_le_pow_right (by norm_num) h
        have C := core x (2^m) (batch x).2 (by omega) hcase hP hA
        calc 4 * (2^m)^2 * 4 ^ costF f (batch x).2
            ≤ 4 * (2^m)^2 * (64 * (1 + (batch x).2)^5) := Nat.mul_le_mul_left _ IH
          _ = 64 * (4 * (2^m)^2 * (1 + (batch x).2)^5) := by ring
          _ ≤ 64 * (1+x)^5 := Nat.mul_le_mul_left _ C

/-- Equal-grade fifth-power charge: `4^cost(x) ≤ 64·(1+x)^5`. -/
theorem cost_bound (x : ℕ) : 4 ^ cost x ≤ 64 * (1+x)^5 :=
  costF_bound x (x+1) (Nat.lt_succ_self x)

/-- Logarithmic form: `cost(x) ≤ (5/2)·log₂(1+x) + 3`. -/
theorem cost_le_log (x : ℕ) :
    (cost x : ℝ) ≤ 5/2 * Real.logb 2 (1 + x) + 3 := by
  have h := cost_bound x
  have hR : ((4:ℝ) ^ cost x) ≤ 64 * (1 + (x:ℝ))^5 := by exact_mod_cast h
  have hpos : (0:ℝ) < 1 + x := by positivity
  have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hR
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, Real.logb_pow] at hl
  have h4 : Real.logb 2 (4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have h64 : Real.logb 2 (64:ℝ) = 6 := by
    rw [show (64:ℝ) = 2^(6:ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [h4, h64] at hl
  push_cast at hl
  linarith

end CollatzConjecture.EqualGradeFifthPowerCharge
#print axioms CollatzConjecture.EqualGradeFifthPowerCharge.cost_bound
#print axioms CollatzConjecture.EqualGradeFifthPowerCharge.cost_le_log
#print axioms CollatzConjecture.EqualGradeFifthPowerCharge.cost_table
