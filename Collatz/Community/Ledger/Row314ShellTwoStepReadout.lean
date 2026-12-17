import Collatz.Community.Ledger.Row314JacobiPriceWindow
import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Row314ShellTwoStepReadout
open Row314JacobiEisensteinPencil (E4 E4_coeff baseCoeff)

/-- A true label has value one. The zero shell is omitted separately in `shell`. -/
noncomputable def indicator (P : ℕ → Prop) (n : ℕ) : ℂ := by
  classical
  exact if P n then 1 else 0

noncomputable def shell (P : ℕ → Prop) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => if n=0 then 0 else indicator P n * PowerSeries.coeff n E4)

noncomputable def residual (P : ℕ → Prop) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => PowerSeries.coeff (3*n) (shell P) +
    (if 3 ∣ n then 27*PowerSeries.coeff (n/3) (shell P) else 0) -
    28*PowerSeries.coeff n (shell P))

/-- Physical credit: extremal_words gave the two simultaneous two-step readouts. -/
theorem two_steps (u : ℕ) :
    shortcutStep^[2] (1+12*u)=1+9*u ∧
    shortcutStep^[2] (3*(1+12*u))=9*(1+9*u)-1 := by
  have lower := shortcutIterate_add_pow 2 1 (3*u)
  have upper := shortcutIterate_add_pow 2 3 (9*u)
  have first : shortcutStep^[2] 1 = 1 := by decide
  have second : shortcutStep^[2] 3 = 8 := by decide
  have sl : shortcutSlope 2 1=3 := by decide
  have su : shortcutSlope 2 3=9 := by decide
  rw [first,sl] at lower
  rw [second,su] at upper
  constructor
  · simpa only [show 1+2^2*(3*u)=1+12*u by omega,show 1+3*(3*u)=1+9*u by omega] using lower
  · simpa only [show 3+2^2*(9*u)=3*(1+12*u) by omega,
      show 8+9*(9*u)=9*(1+9*u)-1 by omega] using upper

private theorem same {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) :
    indicator P n = indicator P (shortcutStep^[2] n) := by
  classical
  have h : P n ↔ P (shortcutStep^[2] n) := (inv n).trans (inv (shortcutStep n))
  simp only [indicator,h]

private theorem shell_positive (P : ℕ → Prop) {n : ℕ} (hn : n ≠ 0) :
    PowerSeries.coeff n (shell P) = indicator P n * (240*(ArithmeticFunction.sigma 3 n : ℂ)) := by
  rw [shell,PowerSeries.coeff_mk,ite_eq_right hn,E4_coeff,baseCoeff,ite_eq_right hn]
  push_cast
  rfl

private theorem sigma_triple (r : ℕ) (hr : ¬3 ∣ r) :
    ArithmeticFunction.sigma 3 (3*r)=28*ArithmeticFunction.sigma 3 r := by
  have prime : Nat.Prime 3 := by decide
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (prime.coprime_iff_not_dvd.mpr hr)]
  have atThree : ArithmeticFunction.sigma 3 3=28 := by
    simpa using (show ArithmeticFunction.sigma 3 (3^1)=28 by
      rw [ArithmeticFunction.sigma_apply_prime_pow prime]
      norm_num [Finset.sum_range_succ])
  rw [atThree]

theorem coefficient {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (u : ℕ) :
    PowerSeries.coeff (1+12*u) (residual P) =
      (28*240*(ArithmeticFunction.sigma 3 (1+12*u) : ℂ)) *
        (indicator P (9*(1+9*u)-1) - indicator P (1+9*u)) := by
  let r := 1+12*u
  have nz : r ≠ 0 := by dsimp [r]; omega
  have un : ¬3 ∣ r := by dsimp [r]; omega
  have lo := same inv r
  have hi := same inv (3*r)
  rw [(two_steps u).1] at lo
  rw [(two_steps u).2] at hi
  change PowerSeries.coeff r (residual P) = _
  rw [residual,PowerSeries.coeff_mk,ite_eq_right un,shell_positive P (by omega : 3*r≠0),
    shell_positive P nz,sigma_triple r un,lo,hi]
  push_cast
  dsimp [r]
  ring

theorem zero_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (u : ℕ) :
    PowerSeries.coeff (1+12*u) (residual P)=0 ↔ (P (1+9*u) ↔ P (9*(1+9*u)-1)) := by
  classical
  rw [coefficient inv]
  have nonzero : (ArithmeticFunction.sigma 3 (1+12*u) : ℂ) ≠ 0 := by
    exact_mod_cast (ArithmeticFunction.sigma_pos 3 (1+12*u) (by omega)).ne'
  by_cases h : P (1+9*u) <;> by_cases g : P (9*(1+9*u)-1) <;>
    simp [indicator,h,g,nonzero]

theorem complement {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (u : ℕ) :
    PowerSeries.coeff (1+12*u) (residual (fun n => ¬P n)) =
      -PowerSeries.coeff (1+12*u) (residual P) := by
  classical
  rw [coefficient (fun n => not_congr (inv n)),coefficient inv]
  by_cases h : P (1+9*u) <;> by_cases g : P (9*(1+9*u)-1) <;>
    simp [indicator,h,g]

#print axioms coefficient
#print axioms zero_iff
#print axioms complement
end CollatzConjecture.Row314ShellTwoStepReadout
