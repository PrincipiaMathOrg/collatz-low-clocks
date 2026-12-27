import Collatz.Community.Ledger.HeightOneOldformReadings
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace CollatzConjecture.HeightOneE4Factors
open HeightOneBuyerCoefficient

noncomputable def baseCoeff (n : ℕ) : ℤ :=
  if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ)

/-- Coefficient operation for f(q) − z f(q^p). -/
def cut (p : ℕ) (z : ℤ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  f n - z * (if p ∣ n then f (n / p) else 0)

private def geom (p k : ℕ) : ℤ := ∑ i ∈ Finset.range (k+1), ((p:ℤ)^3)^i

private theorem tail (p k : ℕ) :
    geom p (k+1) = 1 + (p:ℤ)^3 * geom p k := by
  unfold geom
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ', pow_zero, add_comm]

private theorem sigma_factor {p u : ℕ} (pr : p.Prime) (cop : p.Coprime u) (k : ℕ) :
    (ArithmeticFunction.sigma 3 (p^k*u) : ℤ) = geom p k * (ArithmeticFunction.sigma 3 u : ℤ) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left k),
    ArithmeticFunction.sigma_apply_prime_pow pr]
  push_cast
  unfold geom
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.mul_comm j 3, pow_mul]

private def factor (p : ℕ) (leading : Bool) (k : ℕ) : ℤ :=
  if leading then 1 else ((p:ℤ)^k)^3

def scale (p : ℕ) (leading : Bool) : ℤ := if leading then (p:ℤ)^3 else 1

private theorem prime_cut {p u : ℕ} (pr : p.Prime) (cop : p.Coprime u)
    (f : ℕ → ℤ) (M : ℤ) (h : ∀ k, f (p^k*u) = geom p k * M) (leading : Bool) (k : ℕ) :
    cut p (scale p leading) f (p^k*u) = factor p leading k * M := by
  cases k with
  | zero =>
    have atUnit := h 0
    simp [geom] at atUnit
    simp [cut, (pr.coprime_iff_not_dvd.mp cop), atUnit, factor]
  | succ k =>
    have eqn : p^(k+1)*u = p*(p^k*u) := by ring
    have divides : p ∣ p^(k+1)*u := eqn ▸ dvd_mul_right _ _
    have quot : p^(k+1)*u / p = p^k*u := by rw [eqn, Nat.mul_div_cancel_left _ pr.pos]
    rw [cut, ite_eq_left divides, quot, h, h]
    cases leading with
    | true => simp only [scale, factor, ite_true, tail]; ring
    | false =>
      simp only [scale, factor, Bool.false_eq_true, ite_false, one_mul]
      rw [show geom p (k+1) = geom p k + ((p:ℤ)^3)^(k+1) by
        unfold geom; rw [Finset.sum_range_succ]]
      rw [←pow_mul, ←pow_mul, Nat.mul_comm 3 (k+1)]
      ring

noncomputable def coefficient (leading : Bool) :=
  cut 3 (scale 3 leading) (cut 2 (scale 2 leading) baseCoeff)

private theorem positive {u : ℕ} (hu : 0 < u) (cop : Nat.Coprime 6 u) (a e : ℕ) (leading : Bool) :
    coefficient leading (2^a*3^e*u) =
      (divisorMass u : ℤ) * (if leading then 1 else (((2:ℤ)^a*3^e)^3)) := by
  have c2 := Nat.Coprime.coprime_dvd_left (by decide : 2 ∣ 6) cop
  have c3 := Nat.Coprime.coprime_dvd_left (by decide : 3 ∣ 6) cop
  have c23 : Nat.Coprime 2 3 := by decide
  have c32 := c23.symm
  have inner (k : ℕ) : cut 2 (scale 2 leading) baseCoeff (3^k*(2^a*u)) =
      geom 3 k * (factor 2 leading a * (240*(ArithmeticFunction.sigma 3 u : ℤ))) := by
    rw [show 3^k*(2^a*u) = 2^a*(3^k*u) by ring]
    have cop' := (c23.pow_right k).mul_right c2
    have line (i : ℕ) : baseCoeff (2^i*(3^k*u)) =
        geom 2 i * (240*(ArithmeticFunction.sigma 3 (3^k*u) : ℤ)) := by
      rw [baseCoeff, ite_eq_right (by positivity : 2^i*(3^k*u) ≠ 0), sigma_factor (by decide) cop']
      ring
    rw [prime_cut (by decide) cop' _ _ line, sigma_factor (by decide) c3]
    ring
  rw [coefficient, show 2^a*3^e*u = 3^e*(2^a*u) by ring,
    prime_cut (by decide) ((c32.pow_right a).mul_right c3) _ _ inner]
  have mass : (divisorMass u : ℤ) = 240*(ArithmeticFunction.sigma 3 u : ℤ) := by
    rw [divisorMass, ArithmeticFunction.sigma_apply]
    push_cast
    rfl
  rw [mass]
  cases leading <;> simp [factor]
  ring

private theorem parts_smooth (n : ℕ) (hn : 0 < n) : ∃ a e : ℕ, (parts n).1 = 2^a*3^e := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [parts, dite_eq_right (Nat.ne_of_gt hn)]
    split
    · obtain ⟨a,e,eqn⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨a+1,e,by change 2 * (parts (n/2)).1 = _; rw [eqn]; ring⟩
    split
    · obtain ⟨a,e,eqn⟩ := ih (n/3) (by omega) (by omega)
      exact ⟨a,e+1,by change 3 * (parts (n/3)).1 = _; rw [eqn]; ring⟩
    · exact ⟨0,0,rfl⟩

theorem shifted (b r : ℕ) (leading : Bool) :
    (if b < r then 0 else coefficient leading (b-r)) =
      if leading then ((readAt b r).1 : ℤ) else ((readAt b r).2 : ℤ) := by
  by_cases lt : b < r
  · cases leading <;> simp [lt, readAt]
  by_cases eqn : b = r
  · subst b
    cases leading <;> norm_num [readAt, coefficient, cut, baseCoeff, scale]
  have pos : 0 < b-r := by omega
  obtain ⟨mult,cop⟩ := parts_spec (b-r)
  obtain ⟨a,e,smooth⟩ := parts_smooth (b-r) pos
  have upos : 0 < (parts (b-r)).2 := Nat.pos_of_mul_pos_left (by rw [mult]; exact pos)
  have form : b-r = 2^a*3^e*(parts (b-r)).2 := by rw [← smooth, mult]
  rw [ite_eq_right lt, form, positive upos cop]
  simp only [readAt, ite_eq_right lt, ite_eq_right eqn, smooth, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  cases leading <;> simp

end CollatzConjecture.HeightOneE4Factors
