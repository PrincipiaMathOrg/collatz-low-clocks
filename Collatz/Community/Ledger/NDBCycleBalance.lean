import Mathlib

/-!
# ND-B on `F₂[X]`: cycle balance `3J = 2L` and the Frobenius denominator

The map ND-B on `(ZMod 2)[X]` branches on `x mod X²` (read off `coeff 0`, `coeff 1`):
* class `0`     : `x ↦ x /ₘ X²`
* class `X`     : `x ↦ (x + X) /ₘ X²`
* class `1`     : `x ↦ ((1+X)³ x + 1 + X) /ₘ X²`   (odd)
* class `1 + X` : `x ↦ ((1+X)³ x + 1) /ₘ X²`       (odd)

Theorem C of critic-451 / critic-452.
* (a) `natDegree_step_odd`, `natDegree_step_even`: exact degree change `+1` / `−2`
  (for `x ≠ 0`, `x ≠ X`); `iterate_ne_zero`, `iterate_ne_X`: a nonzero periodic point never
  meets `0` or `X`; **`cycle_balance`**: `3 J = 2 L`, where `J` counts odd steps.
* (b) **`frobenius_denominator`**: `X^(2L) + (1+X)^(3J) = (X^r + (1+X)^r)^(2^e)` when
  `2L = 2^e r` and `3J = 2L`; **`natDegree_denominator`**: for `r` odd its degree is
  `2L − 2^e` (stated additively as `natDegree D + 2^e = 2L`).
-/

open Polynomial

namespace NDBCycleBalance

noncomputable section

/-- The odd-step multiplier `(1+X)³`. -/
def M : (ZMod 2)[X] := (1 + X) ^ 3

/-- One step of ND-B. -/
def step (x : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if x.coeff 0 = 0 then
    if x.coeff 1 = 0 then x /ₘ X ^ 2 else (x + X) /ₘ X ^ 2
  else
    if x.coeff 1 = 0 then (M * x + 1 + X) /ₘ X ^ 2 else (M * x + 1) /ₘ X ^ 2

/-- A step is odd iff `x ≡ 1` or `1 + X` mod `X²`, i.e. `x.coeff 0 ≠ 0`. -/
def IsOdd (x : (ZMod 2)[X]) : Prop := x.coeff 0 ≠ 0

instance (x : (ZMod 2)[X]) : Decidable (IsOdd x) := by unfold IsOdd; infer_instance

lemma monic_X_sq : (X ^ 2 : (ZMod 2)[X]).Monic := monic_X_pow 2

lemma natDegree_div_X_sq (p : (ZMod 2)[X]) : (p /ₘ X ^ 2).natDegree = p.natDegree - 2 := by
  rw [natDegree_divByMonic p monic_X_sq, natDegree_X_pow]

lemma natDegree_M : M.natDegree = 3 := by
  unfold M
  compute_degree!

lemma M_ne_zero : M ≠ 0 := by
  intro h; have := natDegree_M; rw [h] at this; simp at this

/-- A polynomial of `natDegree ≤ 1` is `C (coeff 0) + C (coeff 1) * X`. -/
lemma eq_of_natDegree_le_one {x : (ZMod 2)[X]} (h : x.natDegree ≤ 1) :
    x = C (x.coeff 0) + C (x.coeff 1) * X := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X]
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

lemma step_zero : step 0 = 0 := by simp [step]

lemma step_X : step X = 0 := by
  have h2 : (X + X : (ZMod 2)[X]) = 0 := by
    exact CharTwo.add_self_eq_zero X
  simp [step, coeff_X, h2]

/-- (a), odd step: the degree goes up by exactly one (for every `x ≠ 0`). -/
theorem natDegree_step_odd {x : (ZMod 2)[X]} (hx : x ≠ 0) (ho : IsOdd x) :
    (step x).natDegree = x.natDegree + 1 := by
  have hMx : (M * x).natDegree = x.natDegree + 3 := by
    rw [natDegree_mul M_ne_zero hx, natDegree_M]; ring
  have key : ∀ c : (ZMod 2)[X], c.natDegree ≤ 1 →
      ((M * x + c) /ₘ X ^ 2).natDegree = x.natDegree + 1 := by
    intro c hc
    rw [natDegree_div_X_sq, natDegree_add_eq_left_of_natDegree_lt (by omega), hMx]
    omega
  unfold IsOdd at ho
  simp only [step, ho, if_false]
  split_ifs
  · rw [add_assoc]; apply key
    exact (natDegree_add_le _ _).trans (by simp)
  · apply key; simp

/-- (a), even step: for `x ≠ 0`, `x ≠ X`, the degree drops by exactly two. -/
theorem natDegree_step_even {x : (ZMod 2)[X]} (hx : x ≠ 0) (hX : x ≠ X) (he : ¬ IsOdd x) :
    (step x).natDegree + 2 = x.natDegree := by
  unfold IsOdd at he
  push Not at he
  have h2 : 2 ≤ x.natDegree := by
    by_contra hlt
    have hrep := eq_of_natDegree_le_one (x := x) (by omega)
    rw [he] at hrep
    have : x.coeff 1 = 0 ∨ x.coeff 1 = 1 := by
      generalize x.coeff 1 = a; fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases this with h | h
    · rw [h] at hrep; simp at hrep; exact hx hrep
    · rw [h] at hrep; simp at hrep; exact hX hrep
  simp only [step, he, if_true]
  split_ifs
  · rw [natDegree_div_X_sq]; omega
  · rw [natDegree_div_X_sq, natDegree_add_eq_left_of_natDegree_lt (by simp; omega)]; omega

/-- Combined form: `deg (step x) + 2 = deg x + 3·[odd]`. -/
lemma natDegree_step_add_two {x : (ZMod 2)[X]} (hx : x ≠ 0) (hX : x ≠ X) :
    (step x).natDegree + 2 = x.natDegree + 3 * (if IsOdd x then 1 else 0) := by
  by_cases ho : IsOdd x
  · rw [natDegree_step_odd hx ho, if_pos ho]
  · rw [if_neg ho, natDegree_step_even hx hX ho]; ring

lemma iterate_zero_eq (n : ℕ) : step^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, step_zero]

/-- The iterates of a nonzero periodic point avoid `0`. -/
theorem iterate_ne_zero {x : (ZMod 2)[X]} {L : ℕ} (hL : 1 ≤ L) (hx : x ≠ 0)
    (hper : step^[L] x = x) (n : ℕ) : step^[n] x ≠ 0 := by
  intro h
  have hP : Function.IsPeriodicPt step (L * (n + 1)) x :=
    (show Function.IsPeriodicPt step L x from hper).mul_const (n + 1)
  have hle : n ≤ L * (n + 1) := by nlinarith
  apply hx
  rw [← hP.eq, show L * (n + 1) = (L * (n + 1) - n) + n by omega,
    Function.iterate_add_apply, h, iterate_zero_eq]

/-- The iterates of a nonzero periodic point avoid `X` (since `X ↦ 0`). -/
theorem iterate_ne_X {x : (ZMod 2)[X]} {L : ℕ} (hL : 1 ≤ L) (hx : x ≠ 0)
    (hper : step^[L] x = x) (n : ℕ) : step^[n] x ≠ X := by
  intro h
  apply iterate_ne_zero hL hx hper (n + 1)
  rw [Function.iterate_succ_apply', h, step_X]

/-- Number of odd steps among the first `n` steps from `x`. -/
def oddCount (x : (ZMod 2)[X]) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if IsOdd (step^[i] x) then 1 else 0

lemma degree_telescope {x : (ZMod 2)[X]} (hne : ∀ i, step^[i] x ≠ 0)
    (hnX : ∀ i, step^[i] x ≠ X) (n : ℕ) :
    (step^[n] x).natDegree + 2 * n = x.natDegree + 3 * oddCount x n := by
  induction n with
  | zero => simp [oddCount]
  | succ n ih =>
    have hs : (step^[n + 1] x).natDegree + 2 =
        (step^[n] x).natDegree + 3 * (if IsOdd (step^[n] x) then 1 else 0) := by
      rw [Function.iterate_succ_apply']; exact natDegree_step_add_two (hne n) (hnX n)
    simp only [oddCount, Finset.sum_range_succ] at ih ⊢
    omega

/-- **Theorem C (a).** A nonzero periodic point of ND-B of period `L ≥ 1` with `J` odd steps
in one period satisfies `3 J = 2 L`. -/
theorem cycle_balance {x : (ZMod 2)[X]} {L : ℕ} (hL : 1 ≤ L) (hx : x ≠ 0)
    (hper : step^[L] x = x) : 3 * oddCount x L = 2 * L := by
  have := degree_telescope (iterate_ne_zero hL hx hper) (iterate_ne_X hL hx hper) L
  rw [hper] at this
  omega

/-- **Theorem C (b), identity.** If `2L = 2^e r` and `3J = 2L` then
`X^(2L) + (1+X)^(3J) = (X^r + (1+X)^r)^(2^e)` in `F₂[X]`. -/
theorem frobenius_denominator {L J e r : ℕ} (hLr : 2 * L = 2 ^ e * r) (hJ : 3 * J = 2 * L) :
    (X : (ZMod 2)[X]) ^ (2 * L) + (1 + X) ^ (3 * J) = (X ^ r + (1 + X) ^ r) ^ (2 ^ e) := by
  rw [hJ, hLr, add_pow_char_pow, ← pow_mul, ← pow_mul, mul_comm r]

lemma natDegree_inner {r : ℕ} (hr : Odd r) :
    ((X : (ZMod 2)[X]) ^ r + (1 + X) ^ r).natDegree = r - 1 := by
  obtain ⟨k, rfl⟩ := hr
  have hc : ∀ n, ((X : (ZMod 2)[X]) ^ (2 * k + 1) + (1 + X) ^ (2 * k + 1)).coeff n =
      (if n = 2 * k + 1 then 1 else 0) + ((2 * k + 1).choose n : ZMod 2) := by
    intro n
    rw [coeff_add, coeff_X_pow, add_comm (1 : (ZMod 2)[X]) X, coeff_X_add_one_pow]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have hn' : 2 * k + 1 ≤ n := by omega
    rw [hc]
    rcases hn'.eq_or_lt with h | h
    · subst h; simp only [if_true, Nat.choose_self, Nat.cast_one]; decide
    · rw [if_neg (by omega), Nat.choose_eq_zero_of_lt h]; simp
  · rw [hc, if_neg (by omega), show 2 * k + 1 - 1 = 2 * k by omega,
      show 2 * k + 1 = 2 * k + 1 from rfl, Nat.choose_succ_self_right]
    simp only [zero_add]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    rw [show ((2 : ℕ) : ZMod 2) = 0 from rfl]; simp

/-- **Theorem C (b), degree.** With `2L = 2^e r`, `r` odd, `3J = 2L`:
`natDegree (X^(2L) + (1+X)^(3J)) + 2^e = 2L`, i.e. the degree is `2L − 2^e`. -/
theorem natDegree_denominator {L J e r : ℕ} (hLr : 2 * L = 2 ^ e * r) (hr : Odd r)
    (hJ : 3 * J = 2 * L) :
    ((X : (ZMod 2)[X]) ^ (2 * L) + (1 + X) ^ (3 * J)).natDegree + 2 ^ e = 2 * L := by
  rw [frobenius_denominator hLr hJ, natDegree_pow, natDegree_inner hr, hLr]
  obtain ⟨k, rfl⟩ := hr
  rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring

end

end NDBCycleBalance
