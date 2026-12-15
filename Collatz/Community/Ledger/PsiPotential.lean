import Mathlib

/-!
# Psi potential step formulas + flag jump (delegate lean-05d6cd0cbc52)

Source: n-79442a0c8f sec. 2 (flip-down pair process for `(m,beta)=(3,26)`).

Setting, stated explicitly (nothing weakened): grade `g = 3 + o' - o`
(`o, o'` ones in the two words of length `t`), integer offset `e`,
heights `H = 3^o/2^t`, `H' = 3^o'/2^t` as rationals,
`F = e + 1 - 3^|g|`, and

  `Psi = -F/H'` if `g >= 0`,  `Psi = 27*F/H` if `g < 0`.

A step with letters `(a,b)`, `a,b <= 1`, goes to grade `g' = g+b-a`,
ones `(o+a, o'+b)`, length `t+1`, with offset `e'` satisfying the
e-transition of n-79442a0c8f sec. 1, taken here as the explicit
hypothesis `ETransition`:

  `g,g' >= 0`:  `2e' = 3^b*e + b - a*3^g'`
  `g,g' < 0`:   `2e' = 3^a*e + a - b*3^(-g')`
  `g=0,g'=-1`:  `2e' = -3e+1`
  `g=-1,g'=0`:  `2e' = 1-e`

Proved sorry-free, exact rational arithmetic, all grade regimes
including the `g=0 <-> -1` crossings:

(1) `psi_step`: `dPsi = (27/H if a=0) - (1/H' if b=0)`, i.e.
    `11 -> 0`, `01 -> +27/H`, `00 -> +27/H - 1/H'`, `10 -> -1/H'`
    (`psi_step_11/01/00/10`), `H,H'` before the step.
(2) `psi_initial`: `Psi = 0` at `g=3, e=26` (the `(3,26)` start,
    `F = 26+1-27 = 0`); `psi_merge`: `Psi = 0` at any merge state
    `g=0, e=0` (`F = 0`).
(3) `flag_jump`: if `a=0`, `H_before in (3,6]`, `H'_before > 1`,
    then `dPsi > 7/2`.

Not claimed: `Psi > 0` on flag states (refuted at `s=73`,
n-c8472daf5c; minimal flag `s=73`, n-4281245d85), all-`s`
`(2,12)=(3,26)` equality, S cover / StepOnS, pointwise `Q(B)`,
callbacks, ChartAsk.  This pins only the exact step/jump algebra
behind the flag series in merging coefficients (A).
-/

namespace CollatzConjecture.PsiPotential

/-- Height `3^o / 2^t` as a rational. -/
def height (o t : ℕ) : ℚ := (3 : ℚ) ^ o / (2 : ℚ) ^ t

/-- `F = e + 1 - 3^|g|`. -/
def F (g e : ℤ) : ℚ := (e : ℚ) + 1 - (3 : ℚ) ^ g.natAbs

/-- The Psi potential: `-F/H'` for `g >= 0`, `27*F/H` for `g < 0`. -/
def Psi (g e : ℤ) (o o' t : ℕ) : ℚ :=
  if 0 ≤ g then -F g e / height o' t else 27 * F g e / height o t

/-- The e-transitions of n-79442a0c8f sec. 1, as an explicit
hypothesis.  Grade after the step is `g + b - a`. -/
def ETransition (g : ℤ) (a b : ℕ) (e e' : ℤ) : Prop :=
  (0 ≤ g ∧ 0 ≤ g + (b : ℤ) - (a : ℤ) ∧
    2 * e' = (3 : ℤ) ^ b * e + (b : ℤ) -
      (a : ℤ) * (3 : ℤ) ^ (g + (b : ℤ) - (a : ℤ)).natAbs) ∨
  (g < 0 ∧ g + (b : ℤ) - (a : ℤ) < 0 ∧
    2 * e' = (3 : ℤ) ^ a * e + (a : ℤ) -
      (b : ℤ) * (3 : ℤ) ^ (g + (b : ℤ) - (a : ℤ)).natAbs) ∨
  (g = 0 ∧ g + (b : ℤ) - (a : ℤ) = -1 ∧ 2 * e' = -3 * e + 1) ∨
  (g = -1 ∧ g + (b : ℤ) - (a : ℤ) = 0 ∧ 2 * e' = 1 - e)

theorem height_pos (o t : ℕ) : 0 < height o t := by
  unfold height
  positivity

theorem height_ne_zero (o t : ℕ) : height o t ≠ 0 :=
  ne_of_gt (height_pos o t)

theorem height_succ_letter (o a t : ℕ) :
    height (o + a) (t + 1) = (3 : ℚ) ^ a / 2 * height o t := by
  unfold height
  rw [pow_add, pow_succ]
  field_simp

/-- Cross relation, nonnegative grade `g = k`: `o + k = 3 + o'`
gives `H * 3^k = 27 * H'`. -/
theorem height_cross_nonneg {o o' t k : ℕ} (h : o + k = 3 + o') :
    height o t * (3 : ℚ) ^ k = 27 * height o' t := by
  unfold height
  rw [div_mul_eq_mul_div, ← pow_add, h, pow_add]
  field_simp
  ring

/-- Cross relation, negative grade `g = -k`: `o = 3 + o' + k`
gives `H = 27 * 3^k * H'`. -/
theorem height_cross_neg {o o' t k : ℕ} (h : o = 3 + o' + k) :
    height o t = 27 * (3 : ℚ) ^ k * height o' t := by
  unfold height
  rw [h]
  simp only [pow_add]
  field_simp
  ring

/-- Core algebra, both grades nonnegative.  `P = 3^g`, `P' = 3^g'`,
`H = 27*H'/P`, `P' * 3^a = P * 3^b`, transition as stated. -/
theorem step_core_nonneg {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1)
    {e e' H Hp P P' : ℚ} (hHp : Hp ≠ 0) (hP : P ≠ 0)
    (hH : H = 27 * Hp / P)
    (hP' : P' * (3 : ℚ) ^ a = P * (3 : ℚ) ^ b)
    (htr : 2 * e' = (3 : ℚ) ^ b * e + (b : ℚ) - (a : ℚ) * P') :
    -(e' + 1 - P') / ((3 : ℚ) ^ b / 2 * Hp) - -(e + 1 - P) / Hp
      = (if a = 0 then 27 / H else 0) - (if b = 0 then 1 / Hp else 0) := by
  have hP'eq : P' = P * (3 : ℚ) ^ b / (3 : ℚ) ^ a := by
    rw [eq_div_iff (by positivity : (3 : ℚ) ^ a ≠ 0)]
    exact hP'
  have he'eq : e' = ((3 : ℚ) ^ b * e + (b : ℚ) - (a : ℚ) * P') / 2 := by
    linarith [htr]
  rw [hP'eq] at he'eq ⊢
  rw [hH, he'eq]
  interval_cases a <;> interval_cases b <;> simp <;> field_simp [hHp, hP] <;> ring

/-- Core algebra, both grades negative.  `P = 3^(-g)`, `P' = 3^(-g')`,
`H = 27*P*H'`, `P' * 3^b = P * 3^a`, transition as stated. -/
theorem step_core_neg {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1)
    {e e' H Hp P P' : ℚ} (hHp : Hp ≠ 0) (hP : P ≠ 0)
    (hH : H = 27 * P * Hp)
    (hP' : P' * (3 : ℚ) ^ b = P * (3 : ℚ) ^ a)
    (htr : 2 * e' = (3 : ℚ) ^ a * e + (a : ℚ) - (b : ℚ) * P') :
    27 * (e' + 1 - P') / ((3 : ℚ) ^ a / 2 * H) - 27 * (e + 1 - P) / H
      = (if a = 0 then 27 / H else 0) - (if b = 0 then 1 / Hp else 0) := by
  have hP'eq : P' = P * (3 : ℚ) ^ a / (3 : ℚ) ^ b := by
    rw [eq_div_iff (by positivity : (3 : ℚ) ^ b ≠ 0)]
    exact hP'
  have he'eq : e' = ((3 : ℚ) ^ a * e + (a : ℚ) - (b : ℚ) * P') / 2 := by
    linarith [htr]
  rw [hP'eq] at he'eq ⊢
  rw [hH, he'eq]
  interval_cases a <;> interval_cases b <;> simp <;> field_simp [hHp, hP] <;> ring

/-- Core algebra, crossing `g = 0 -> g' = -1` (so `a = 1, b = 0`). -/
theorem step_core_cross_down {e e' H Hp : ℚ} (hHp : Hp ≠ 0)
    (hH : H = 27 * Hp) (htr : 2 * e' = -3 * e + 1) :
    27 * (e' + 1 - 3) / ((3 : ℚ) / 2 * H) - -(e + 1 - 1) / Hp = -(1 / Hp) := by
  have he'eq : e' = (-3 * e + 1) / 2 := by linarith [htr]
  rw [hH, he'eq]
  field_simp [hHp]
  ring

/-- Core algebra, crossing `g = -1 -> g' = 0` (so `a = 0, b = 1`). -/
theorem step_core_cross_up {e e' H Hp : ℚ} (hHp : Hp ≠ 0)
    (hH : H = 27 * 3 * Hp) (htr : 2 * e' = 1 - e) :
    -(e' + 1 - 1) / ((3 : ℚ) / 2 * Hp) - 27 * (e + 1 - 3) / H = 27 / H := by
  have he'eq : e' = (1 - e) / 2 := by linarith [htr]
  rw [hH, he'eq]
  field_simp [hHp]
  ring

/-- (1) Unified one-step formula, all grade regimes. -/
theorem psi_step {g e e' : ℤ} {a b o o' t : ℕ}
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hg : g = 3 + (o' : ℤ) - (o : ℤ))
    (htr : ETransition g a b e e') :
    Psi (g + (b : ℤ) - (a : ℤ)) e' (o + a) (o' + b) (t + 1) - Psi g e o o' t
      = (if a = 0 then 27 / height o t else 0)
        - (if b = 0 then 1 / height o' t else 0) := by
  unfold ETransition at htr
  rcases htr with ⟨h1, h2, htr⟩ | ⟨h1, h2, htr⟩ | ⟨h1, h2, htr⟩ | ⟨h1, h2, htr⟩
  · -- both grades nonnegative
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, g = (k : ℤ) := ⟨g.toNat, by omega⟩
    have hok : o + k = 3 + o' := by omega
    have hcross := height_cross_nonneg (t := t) hok
    have hH : height o t = 27 * height o' t / (3 : ℚ) ^ k := by
      rw [eq_div_iff (by positivity : (3 : ℚ) ^ k ≠ 0)]
      rw [mul_comm] at hcross ⊢
      exact hcross
    have hexp : ((k : ℤ) + (b : ℤ) - (a : ℤ)).natAbs + a = k + b := by
      have hnat : (((k : ℤ) + (b : ℤ) - (a : ℤ)).natAbs : ℤ)
          = (k : ℤ) + (b : ℤ) - (a : ℤ) := Int.natAbs_of_nonneg h2
      omega
    have hP' : (3 : ℚ) ^ ((k : ℤ) + (b : ℤ) - (a : ℤ)).natAbs * (3 : ℚ) ^ a
        = (3 : ℚ) ^ k * (3 : ℚ) ^ b := by
      rw [← pow_add, hexp, pow_add]
    have htrq : 2 * (e' : ℚ) = (3 : ℚ) ^ b * (e : ℚ) + (b : ℚ)
        - (a : ℚ) * (3 : ℚ) ^ ((k : ℤ) + (b : ℤ) - (a : ℤ)).natAbs := by
      exact_mod_cast htr
    unfold Psi F
    rw [if_pos h2, if_pos (by omega : (0 : ℤ) ≤ (k : ℤ)),
      height_succ_letter o' b t]
    simp only [Int.natAbs_natCast]
    exact step_core_nonneg ha hb (height_ne_zero o' t)
      (by positivity : (3 : ℚ) ^ k ≠ 0) hH hP' htrq
  · -- both grades negative
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, g = -(k : ℤ) :=
      ⟨g.natAbs, by omega⟩
    have hok : o = 3 + o' + k := by omega
    have hH : height o t = 27 * (3 : ℚ) ^ k * height o' t :=
      height_cross_neg hok
    have hexp : (-(k : ℤ) + (b : ℤ) - (a : ℤ)).natAbs + b = k + a := by
      have hnat : (((-(k : ℤ) + (b : ℤ) - (a : ℤ)).natAbs : ℤ))
          = -(-(k : ℤ) + (b : ℤ) - (a : ℤ)) := by omega
      omega
    have hP' : (3 : ℚ) ^ (-(k : ℤ) + (b : ℤ) - (a : ℤ)).natAbs * (3 : ℚ) ^ b
        = (3 : ℚ) ^ k * (3 : ℚ) ^ a := by
      rw [← pow_add, hexp, pow_add]
    have htrq : 2 * (e' : ℚ) = (3 : ℚ) ^ a * (e : ℚ) + (a : ℚ)
        - (b : ℚ) * (3 : ℚ) ^ (-(k : ℤ) + (b : ℤ) - (a : ℤ)).natAbs := by
      exact_mod_cast htr
    unfold Psi F
    rw [if_neg (by omega : ¬ (0 : ℤ) ≤ -(k : ℤ) + (b : ℤ) - (a : ℤ)),
      if_neg (by omega : ¬ (0 : ℤ) ≤ -(k : ℤ)),
      height_succ_letter o a t]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    exact step_core_neg ha hb (height_ne_zero o' t)
      (by positivity : (3 : ℚ) ^ k ≠ 0) hH hP' htrq
  · -- crossing g = 0 -> -1, forcing a = 1, b = 0
    have ha1 : a = 1 := by omega
    have hb0 : b = 0 := by omega
    subst ha1
    subst hb0
    subst h1
    have hok : o + 0 = 3 + o' := by omega
    have hcross := height_cross_nonneg (t := t) hok
    simp only [pow_zero, mul_one] at hcross
    have htrq : 2 * (e' : ℚ) = -3 * (e : ℚ) + 1 := by exact_mod_cast htr
    have hcore := step_core_cross_down (height_ne_zero o' t) hcross htrq
    simpa [Psi, F, height_succ_letter, one_div] using hcore
  · -- crossing g = -1 -> 0, forcing a = 0, b = 1
    have ha0 : a = 0 := by omega
    have hb1 : b = 1 := by omega
    subst ha0
    subst hb1
    subst h1
    have hok : o = 3 + o' + 1 := by omega
    have hcross := height_cross_neg (t := t) hok
    simp only [pow_one] at hcross
    have htrq : 2 * (e' : ℚ) = 1 - (e : ℚ) := by exact_mod_cast htr
    have hcore := step_core_cross_up (height_ne_zero o' t) hcross htrq
    simpa [Psi, F, height_succ_letter] using hcore

/-- (1) Letters `11`: `dPsi = 0`. -/
theorem psi_step_11 {g e e' : ℤ} {o o' t : ℕ}
    (hg : g = 3 + (o' : ℤ) - (o : ℤ))
    (htr : ETransition g 1 1 e e') :
    Psi g e' (o + 1) (o' + 1) (t + 1) - Psi g e o o' t = 0 := by
  have h := psi_step (t := t) (by norm_num) (by norm_num) hg htr
  simpa using h

/-- (1) Letters `01`: `dPsi = +27/H`. -/
theorem psi_step_01 {g e e' : ℤ} {o o' t : ℕ}
    (hg : g = 3 + (o' : ℤ) - (o : ℤ))
    (htr : ETransition g 0 1 e e') :
    Psi (g + 1) e' o (o' + 1) (t + 1) - Psi g e o o' t = 27 / height o t := by
  have h := psi_step (t := t) (by norm_num) (by norm_num) hg htr
  simpa using h

/-- (1) Letters `00`: `dPsi = +27/H - 1/H'`. -/
theorem psi_step_00 {g e e' : ℤ} {o o' t : ℕ}
    (hg : g = 3 + (o' : ℤ) - (o : ℤ))
    (htr : ETransition g 0 0 e e') :
    Psi g e' o o' (t + 1) - Psi g e o o' t
      = 27 / height o t - 1 / height o' t := by
  have h := psi_step (t := t) (by norm_num) (by norm_num) hg htr
  simpa using h

/-- (1) Letters `10`: `dPsi = -1/H'`. -/
theorem psi_step_10 {g e e' : ℤ} {o o' t : ℕ}
    (hg : g = 3 + (o' : ℤ) - (o : ℤ))
    (htr : ETransition g 1 0 e e') :
    Psi (g - 1) e' (o + 1) o' (t + 1) - Psi g e o o' t
      = -(1 / height o' t) := by
  have h := psi_step (t := t) (by norm_num) (by norm_num) hg htr
  simpa using h

/-- (2) Initial state `(3,26)`: `g = 3`, `e = 26`, so `F = 0`
and `Psi_0 = 0`. -/
theorem psi_initial : Psi 3 26 0 0 0 = 0 := by
  norm_num [Psi, F, height]

/-- (2) Any merge state `g = 0`, `e = 0` has `F = 0`, so `Psi = 0`. -/
theorem psi_merge (o o' t : ℕ) : Psi 0 0 o o' t = 0 := by
  simp [Psi, F]

/-- (3) Flag jump: an `a = 0` step with `H_before in (3,6]` and
`H'_before > 1` (survival) has `dPsi > 7/2`.  Indeed
`dPsi >= 27/H - 1/H' > 27/6 - 1 = 7/2`. -/
theorem flag_jump {g e e' : ℤ} {b o o' t : ℕ}
    (hb : b ≤ 1)
    (hg : g = 3 + (o' : ℤ) - (o : ℤ))
    (htr : ETransition g 0 b e e')
    (hH3 : 3 < height o t) (hH6 : height o t ≤ 6)
    (hHp : 1 < height o' t) :
    7 / 2 < Psi (g + (b : ℤ)) e' o (o' + b) (t + 1) - Psi g e o o' t := by
  have hstep := psi_step (a := 0) (t := t) (by norm_num) hb hg htr
  simp only [Nat.cast_zero, sub_zero, add_zero, if_true] at hstep
  rw [hstep]
  have hHpos : (0 : ℚ) < height o t := height_pos o t
  have h27 : (27 : ℚ) / 6 ≤ 27 / height o t := by
    rw [le_div_iff₀ hHpos]
    nlinarith [hH6]
  by_cases hb0 : b = 0
  · simp only [hb0, if_true]
    have h1Hp : (1 : ℚ) / height o' t < 1 := by
      rw [div_lt_one (by linarith [height_pos o' t])]
      exact hHp
    linarith [h27, h1Hp]
  · simp only [hb0, if_false, sub_zero]
    linarith [h27, hHpos]

#print axioms psi_step
#print axioms psi_step_11
#print axioms psi_step_01
#print axioms psi_step_00
#print axioms psi_step_10
#print axioms psi_initial
#print axioms psi_merge
#print axioms flag_jump

end CollatzConjecture.PsiPotential
