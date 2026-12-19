import Mathlib

/-! # Equal-exponent runs: `2^(aL) ∣ (2^a - 3) x - 1`

A run of `L` odd blocks with the same exponent `a` is `x_{j+1} = (3 x_j + 1) / 2^a`, integral at
every step.  With `D y = (2^a - 3) y - 1` (the offset from the fixed point `1/(2^a-3)`), each step
gives `2^a D(x_{j+1}) = 3 D(x_j)`.  Hence the run has length `L` exactly when
`2^(aL) ∣ (2^a - 3) x - 1` (the equal-exponent item of part lean-28a7b5c13476, n-c320e555a9). -/

namespace CollatzConjecture
namespace EqualExponentRun


/-- One block with exponent `a` (integer division). -/
def g (a : ℕ) (y : ℤ) : ℤ := (3 * y + 1) / 2 ^ a

/-- Offset from the fixed point `1 / (2^a - 3)`, scaled. -/
def D (a : ℕ) (y : ℤ) : ℤ := (2 ^ a - 3) * y - 1

theorem D_step (a : ℕ) (y y' : ℤ) (h : 2 ^ a * y' = 3 * y + 1) :
    2 ^ a * D a y' = 3 * D a y := by
  unfold D; linear_combination ((2 : ℤ) ^ a - 3) * h

/-- Along any integral run, `2^(aL) D(x_L) = 3^L D(x_0)`. -/
theorem run_D (a L : ℕ) (x : ℕ → ℤ) (h : ∀ j < L, 2 ^ a * x (j + 1) = 3 * x j + 1) :
    2 ^ (a * L) * D a (x L) = 3 ^ L * D a (x 0) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have ih := ih (fun j hj => h j (by omega))
    have s := D_step a _ _ (h L (by omega))
    rw [show a * (L + 1) = a * L + a by ring, pow_add, pow_succ]
    linear_combination (2 : ℤ) ^ (a * L) * s + 3 * ih

/-- An integral run of length `L` forces `2^(aL) ∣ (2^a - 3) x_0 - 1`. -/
theorem dvd_of_run (a L : ℕ) (x : ℕ → ℤ) (h : ∀ j < L, 2 ^ a * x (j + 1) = 3 * x j + 1) :
    (2 : ℤ) ^ (a * L) ∣ D a (x 0) := by
  have hc : IsCoprime ((2 : ℤ) ^ (a * L)) (3 ^ L) :=
    IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
  exact hc.dvd_of_dvd_mul_left ⟨D a (x L), by rw [run_D a L x h, mul_comm]⟩

theorem step_of_dvd (a : ℕ) (y : ℤ) (h : (2 : ℤ) ^ a ∣ D a y) : 2 ^ a * g a y = 3 * y + 1 := by
  have e : 3 * y + 1 = 2 ^ a * y - D a y := by unfold D; ring
  have : (2 : ℤ) ^ a ∣ 3 * y + 1 := by rw [e]; exact (dvd_mul_right _ _).sub h
  exact Int.mul_ediv_cancel' this

theorem dvd_D_of_scaled (a L j : ℕ) (hj : j < L) (x y : ℤ) (hd : (2 : ℤ) ^ (a * L) ∣ D a x)
    (E : 2 ^ (a * j) * D a y = 3 ^ j * D a x) : (2 : ℤ) ^ a ∣ D a y := by
  have h1 : (2 : ℤ) ^ (a * L) ∣ 2 ^ (a * j) * D a y := by
    rw [E]; exact dvd_mul_of_dvd_right hd _
  rw [show a * L = a * j + a * (L - j) by rw [← mul_add]; congr 1; omega, pow_add] at h1
  have h2 := (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ (a * j) ≠ 0)).mp h1
  have hle : a ≤ a * (L - j) := by
    calc a = a * 1 := (mul_one a).symm
      _ ≤ a * (L - j) := Nat.mul_le_mul_left a (by omega)
  exact (pow_dvd_pow 2 hle).trans h2

theorem iterate_D (a L : ℕ) (x : ℤ) (hd : (2 : ℤ) ^ (a * L) ∣ D a x) :
    ∀ j ≤ L, 2 ^ (a * j) * D a ((g a)^[j] x) = 3 ^ j * D a x := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have E := ih (by omega)
    have s := D_step a _ _ (step_of_dvd a _ (dvd_D_of_scaled a L j (by omega) x _ hd E))
    rw [Function.iterate_succ_apply', show a * (j + 1) = a * j + a by ring, pow_add, pow_succ]
    linear_combination (2 : ℤ) ^ (a * j) * s + 3 * E

/-- **Equal-exponent run criterion.** `L` blocks of exponent `a` from `x` are all integral
exactly when `2^(aL) ∣ (2^a - 3) x - 1`. -/
theorem run_iff (a L : ℕ) (x : ℤ) :
    (∀ j < L, 2 ^ a * g a ((g a)^[j] x) = 3 * (g a)^[j] x + 1) ↔
      (2 : ℤ) ^ (a * L) ∣ D a x := by
  constructor
  · intro h
    exact dvd_of_run a L (fun j => (g a)^[j] x)
      (fun j hj => by simp only [Function.iterate_succ_apply']; exact h j hj)
  · intro hd j hj
    exact step_of_dvd a _ (dvd_D_of_scaled a L j hj x _ hd (iterate_D a L x hd j hj.le))

end EqualExponentRun
end CollatzConjecture
