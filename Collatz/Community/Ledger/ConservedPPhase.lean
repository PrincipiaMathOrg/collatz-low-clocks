import Mathlib

/-!
# Conserved p-phase for 3x+d (gate-fate Lemma 1.1, algebraic core; critic-110 item 1)

`T d x = x/2` (x even), `(3x+d)/2` (x odd) on ℤ, with `d` odd.  If `n ∣ d` then in `ZMod n`
every step multiplies by `2⁻¹` or `3·2⁻¹`:

* `phase`: `2^t · T^t x = 3^(oddSteps d t x) · x` in `ZMod n` (any `n ∣ d`).
* `step_eq`: in `ZMod p` (p prime ≥ 5, p ∣ d), `T x = x·2⁻¹` (x even) or `x·(3·2⁻¹)` (x odd).
* `not_dvd_T`, `not_dvd_iterate`: `p ∤ x ⇒ p ∤ T^t x`; `dvd_iterate`: `p ∣ x ⇒ p ∣ T^t x`.
* `invariant`: `2^t · 3^(−b_t) · T^t x = x` in `ZMod p` (the conserved quantity).
* `ratio`: `y_t · x_t⁻¹ = (y·x⁻¹) · 3^(b_t(y) − b_t(x))` (joint run, 2-powers cancel).
* `merge`: `T^t x = T^t y ⇒ y = 3^(b_t(x) − b_t(y)) · x` in `ZMod p`;
  `align`: `T^t y = 3^j T^t x ⇒ y = 3^(j + b_t(x) − b_t(y)) · x`.
* `merge_modEq`: integer form, `y ≡ 3^k x [ZMOD p]` with `k = b_t(x) − b_t(y)` when that is ≥ 0.
-/

namespace CollatzConjecture.ConservedPPhase

/-- The 3x+d shortcut map on ℤ. -/
def T (d x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + d) / 2

/-- Number of odd steps among the first `t` iterates `x, T x, …, T^(t-1) x`. -/
def oddSteps (d : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | t + 1, x => (if x % 2 = 0 then 0 else 1) + oddSteps d t (T d x)

theorem two_mul_T {d : ℤ} (hd : Odd d) (x : ℤ) :
    2 * T d x = if x % 2 = 0 then x else 3 * x + d := by
  obtain ⟨k, rfl⟩ := hd
  unfold T
  split_ifs with h
  · exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h)
  · exact Int.mul_ediv_cancel' (by omega)

theorem oddSteps_succ (d : ℤ) (t : ℕ) (x : ℤ) :
    oddSteps d (t + 1) x = (if x % 2 = 0 then 0 else 1) + oddSteps d t (T d x) := rfl

theorem oddSteps_le (d : ℤ) (t : ℕ) (x : ℤ) : oddSteps d t x ≤ t := by
  induction t generalizing x with
  | zero => exact le_refl 0
  | succ t ih =>
    rw [oddSteps_succ]
    have := ih (T d x)
    split_ifs <;> omega

/-- One step mod `n`, for `n ∣ d`: `2 · T x = x` or `3 x`. -/
theorem step_cast {d : ℤ} (hd : Odd d) {n : ℕ} (hn : (n : ℤ) ∣ d) (x : ℤ) :
    (2 : ZMod n) * (T d x : ZMod n) = (if x % 2 = 0 then 1 else 3) * (x : ZMod n) := by
  have h := congrArg (fun z : ℤ => (z : ZMod n)) (two_mul_T hd x)
  have hd0 : (d : ZMod n) = 0 := by
    obtain ⟨k, rfl⟩ := hn
    push_cast; rw [ZMod.natCast_self, zero_mul]
  simp only [Int.cast_mul, Int.cast_ofNat] at h
  rw [h]
  split_ifs <;> push_cast [hd0] <;> ring

/-- **Phase identity** (any modulus `n ∣ d`): `2^t · T^t x = 3^(b_t) · x` in `ZMod n`. -/
theorem phase {d : ℤ} (hd : Odd d) {n : ℕ} (hn : (n : ℤ) ∣ d) (t : ℕ) (x : ℤ) :
    (2 : ZMod n) ^ t * (((T d)^[t] x : ℤ) : ZMod n) = 3 ^ oddSteps d t x * (x : ZMod n) := by
  induction t generalizing x with
  | zero => simp [oddSteps]
  | succ t ih =>
    rw [Function.iterate_succ_apply, oddSteps_succ, pow_succ, mul_comm ((2 : ZMod n) ^ t) 2,
      mul_assoc, ih, pow_add, mul_left_comm, step_cast hd hn, ← mul_assoc]
    split_ifs <;> simp [mul_comm]

section prime

variable {p : ℕ} [hp : Fact p.Prime]

theorem two_ne_zero_p (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

theorem three_ne_zero_p (hp5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

/-- (i) One step in `𝔽_p`: multiplication by `2⁻¹` (even) or `3·2⁻¹` (odd). -/
theorem step_eq {d : ℤ} (hd : Odd d) (hpd : (p : ℤ) ∣ d) (hp5 : 5 ≤ p) (x : ℤ) :
    (T d x : ZMod p) = (x : ZMod p) * (if x % 2 = 0 then 2⁻¹ else 3 * 2⁻¹) := by
  have h2 := two_ne_zero_p hp5
  have h := step_cast hd hpd x
  have e : (T d x : ZMod p) = 2⁻¹ * (2 * (T d x : ZMod p)) := by field_simp
  rw [e, h]
  split_ifs <;> ring

theorem intCast_ne_zero_iff (x : ℤ) : (x : ZMod p) ≠ 0 ↔ ¬ (p : ℤ) ∣ x := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- `p ∤ x ⇒ p ∤ T x`. -/
theorem not_dvd_T {d : ℤ} (hd : Odd d) (hpd : (p : ℤ) ∣ d) (hp5 : 5 ≤ p) {x : ℤ}
    (hx : ¬ (p : ℤ) ∣ x) : ¬ (p : ℤ) ∣ T d x := by
  rw [← intCast_ne_zero_iff] at hx ⊢
  rw [step_eq hd hpd hp5]
  have h2 := two_ne_zero_p hp5
  have h3 := three_ne_zero_p hp5
  split_ifs <;> simp [hx, h2, h3]

/-- `p ∤ x ⇒ p ∤ T^t x` for all `t`. -/
theorem not_dvd_iterate {d : ℤ} (hd : Odd d) (hpd : (p : ℤ) ∣ d) (hp5 : 5 ≤ p) {x : ℤ}
    (hx : ¬ (p : ℤ) ∣ x) (t : ℕ) : ¬ (p : ℤ) ∣ (T d)^[t] x := by
  rw [← intCast_ne_zero_iff] at hx ⊢
  intro h
  have := phase hd hpd t x
  rw [h, mul_zero] at this
  exact mul_ne_zero (pow_ne_zero _ (three_ne_zero_p hp5)) hx this.symm

/-- `p ∣ x ⇒ p ∣ T^t x` for all `t` (critic-110 (c)). -/
theorem dvd_iterate {d : ℤ} (hd : Odd d) (hpd : (p : ℤ) ∣ d) (hp5 : 5 ≤ p) {x : ℤ}
    (hx : (p : ℤ) ∣ x) (t : ℕ) : (p : ℤ) ∣ (T d)^[t] x := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx ⊢
  have := phase hd hpd t x
  rw [hx, mul_zero] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (two_ne_zero_p hp5))

/-- `T^t x = 2^(-t) · 3^(b_t) · x` in `𝔽_p`. -/
theorem iterate_eq {d : ℤ} (hd : Odd d) (hpd : (p : ℤ) ∣ d) (hp5 : 5 ≤ p) (t : ℕ) (x : ℤ) :
    (((T d)^[t] x : ℤ) : ZMod p) = (2 : ZMod p)⁻¹ ^ t * 3 ^ oddSteps d t x * (x : ZMod p) := by
  have h := phase hd hpd t x
  have h2 : (2 : ZMod p) ^ t ≠ 0 := pow_ne_zero _ (two_ne_zero_p hp5)
  rw [mul_assoc, ← h, ← mul_assoc, inv_pow, inv_mul_cancel₀ h2, one_mul]

/-- **Conserved quantity**: `2^t · 3^(−b_t) · T^t x = x` in `𝔽_p`. -/
theorem invariant {d : ℤ} (hd : Odd d) (hpd : (p : ℤ) ∣ d) (hp5 : 5 ≤ p) (t : ℕ) (x : ℤ) :
    (2 : ZMod p) ^ t * ((3 : ZMod p) ^ oddSteps d t x)⁻¹ * (((T d)^[t] x : ℤ) : ZMod p) =
      (x : ZMod p) := by
  have h3 : (3 : ZMod p) ^ oddSteps d t x ≠ 0 := pow_ne_zero _ (three_ne_zero_p hp5)
  rw [mul_right_comm, phase hd hpd]
  field_simp

/-- **Joint ratio law** (ii): `y_t · x_t⁻¹ = (y · x⁻¹) · 3^(b_t(y) − b_t(x))` in `𝔽_p`. -/
theorem ratio {d : ℤ} (hd : Odd d) (hpd : (p : ℤ) ∣ d) (hp5 : 5 ≤ p) (t : ℕ) (x y : ℤ)
    (hx : ¬ (p : ℤ) ∣ x) :
    (((T d)^[t] y : ℤ) : ZMod p) * (((T d)^[t] x : ℤ) : ZMod p)⁻¹ =
      ((y : ZMod p) * (x : ZMod p)⁻¹) *
        (3 : ZMod p) ^ ((oddSteps d t y : ℤ) - (oddSteps d t x : ℤ)) := by
  have h2 := two_ne_zero_p hp5
  have h3 := three_ne_zero_p hp5
  have hx' : (x : ZMod p) ≠ 0 := (intCast_ne_zero_iff x).mpr hx
  rw [iterate_eq hd hpd hp5, iterate_eq hd hpd hp5, zpow_sub₀ h3, zpow_natCast, zpow_natCast]
  field_simp

/-- **Equal-time merge**: `T^t x = T^t y ⇒ y = 3^(b_t(x) − b_t(y)) · x` in `𝔽_p`
(no hypothesis `p ∤ x` is needed for this direction). -/
theorem merge {d : ℤ} (hd : Odd d) (hpd : (p : ℤ) ∣ d) (hp5 : 5 ≤ p) {t : ℕ} {x y : ℤ}
    (h : (T d)^[t] x = (T d)^[t] y) :
    (y : ZMod p) = (3 : ZMod p) ^ ((oddSteps d t x : ℤ) - (oddSteps d t y : ℤ)) * (x : ZMod p) := by
  have h3 := three_ne_zero_p hp5
  have hx := phase hd hpd (n := p) t x
  have hy := phase hd hpd (n := p) t y
  rw [h, hy] at hx
  have h3b : (3 : ZMod p) ^ oddSteps d t y ≠ 0 := pow_ne_zero _ h3
  rw [zpow_sub₀ h3, zpow_natCast, zpow_natCast, div_mul_eq_mul_div, eq_div_iff h3b]
  linear_combination hx

/-- **Alignment** (Lemma 1.1, mod-p part): `T^t y = 3^j · T^t x ⇒ y = 3^(j + b_t(x) − b_t(y)) · x`. -/
theorem align {d : ℤ} (hd : Odd d) (hpd : (p : ℤ) ∣ d) (hp5 : 5 ≤ p) {t j : ℕ} {x y : ℤ}
    (h : (T d)^[t] y = 3 ^ j * (T d)^[t] x) :
    (y : ZMod p) =
      (3 : ZMod p) ^ ((j : ℤ) + oddSteps d t x - oddSteps d t y) * (x : ZMod p) := by
  have h3 := three_ne_zero_p hp5
  have hx := phase hd hpd (n := p) t x
  have hy := phase hd hpd (n := p) t y
  rw [h] at hy
  push_cast at hy
  rw [zpow_sub₀ h3, zpow_add₀ h3, zpow_natCast, zpow_natCast, zpow_natCast]
  have h3b : (3 : ZMod p) ^ oddSteps d t y ≠ 0 := pow_ne_zero _ h3
  rw [div_mul_eq_mul_div, eq_div_iff h3b]
  linear_combination (-1 : ZMod p) * hy + (3 : ZMod p) ^ j * hx

/-- Integer form of `merge`: if `b_t(y) ≤ b_t(x)` then `y ≡ 3^(b_t(x) − b_t(y)) · x [ZMOD p]`. -/
theorem merge_modEq {d : ℤ} (hd : Odd d) (hpd : (p : ℤ) ∣ d) (hp5 : 5 ≤ p) {t : ℕ} {x y : ℤ}
    (h : (T d)^[t] x = (T d)^[t] y) (hle : oddSteps d t y ≤ oddSteps d t x) :
    y ≡ 3 ^ (oddSteps d t x - oddSteps d t y) * x [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff, merge hd hpd hp5 h, ← Nat.cast_sub hle, zpow_natCast]
  push_cast; ring

/-- Merge with equal odd counts forces `y ≡ x (mod p)`. -/
theorem merge_modEq_of_eq {d : ℤ} (hd : Odd d) (hpd : (p : ℤ) ∣ d) (hp5 : 5 ≤ p) {t : ℕ}
    {x y : ℤ} (h : (T d)^[t] x = (T d)^[t] y) (he : oddSteps d t x = oddSteps d t y) :
    y ≡ x [ZMOD p] := by
  have := merge_modEq hd hpd hp5 h he.ge
  rwa [he, Nat.sub_self, pow_zero, one_mul] at this

end prime

end CollatzConjecture.ConservedPPhase

#print axioms CollatzConjecture.ConservedPPhase.phase
#print axioms CollatzConjecture.ConservedPPhase.ratio
#print axioms CollatzConjecture.ConservedPPhase.merge
#print axioms CollatzConjecture.ConservedPPhase.align
#print axioms CollatzConjecture.ConservedPPhase.merge_modEq
#print axioms CollatzConjecture.ConservedPPhase.not_dvd_iterate
#print axioms CollatzConjecture.ConservedPPhase.invariant
