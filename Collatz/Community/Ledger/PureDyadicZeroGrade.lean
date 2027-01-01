import Collatz.Community.Ledger.PurePackedSteps

namespace CollatzConjecture.PureDyadicZeroGrade

def ray (t : ℕ) : ℕ := 3^(73+6*t)
def mark (t : ℕ) : ℕ := 2187*ray t+11719

private theorem stepShape (n : ℕ) :
    ∃ q : ℕ, 3^(6*2^n) = 1+2^(n+3)*(2*q+1) := by
  induction n with
  | zero => exact ⟨45, by decide +kernel⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q+2^(n+1)*(2*q+1)^2, ?_⟩
    have four : (2:ℕ)^(n+3)=4*2^(n+1) := by
      rw [show n+3=(n+1)+2 by omega, pow_add]
      ring
    calc
      _ = (3^(6*2^n))^2 := by
        rw [← pow_mul, pow_succ]
        ring
      _ = _ := by
        rw [hq, show n.succ+3=(n+3)+1 by omega, pow_succ, four]
        ring

private theorem shift (n t : ℕ) :
    ∃ q : ℕ, mark (t+2^n) = mark t+2^(n+3)*(2*q+1) := by
  obtain ⟨p,hp⟩ := stepShape n
  let R := 2187*ray t
  let s := R/2
  have odd : R%2=1 := by
    have h := ((by decide : Nat.ModEq 2 3 1).pow (73+6*t)).mul_left 2187
    change R%2=(2187*(1:ℕ)^(73+6*t))%2 at h
    simpa only [one_pow, Nat.mul_one] using h
  have form : R=2*s+1 := by
    have h := Nat.mod_add_div R 2
    change R%2+2*s=R at h
    omega
  have step : mark (t+2^n) = R*(1+2^(n+3)*(2*p+1))+11719 := by
    change 2187*3^(73+6*(t+2^n))+11719 =
      (2187*3^(73+6*t))*(1+2^(n+3)*(2*p+1))+11719
    rw [show 73+6*(t+2^n)=(73+6*t)+6*2^n by ring, pow_add, hp]
    ring
  refine ⟨s+p+2*s*p, ?_⟩
  change _ = R+11719+2^(n+3)*(2*(s+p+2*s*p)+1)
  rw [step, form]
  ring

private theorem doubleDiv {D q : ℕ} (even : q%2=0) :
    2*D ∣ D*q := by
  refine ⟨q/2, ?_⟩
  calc
    _ = D*(2*(q/2)) := by congr 1; omega
    _ = _ := by ring

private theorem halfMod {D q : ℕ} (positive : 0<D) (odd : q%2=1) :
    D*q%(2*D)=D := by
  have h : D*q=D+(2*D)*(q/2) := by
    calc
      _ = D*(2*(q/2)+1) := by congr 1; omega
      _ = _ := by ring
  rw [h, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_right (2*D) (q/2)),
    Nat.add_zero, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem existsMatch (n : ℕ) : ∃ t < 2^n, 2^(n+3) ∣ mark t := by
  induction n with
  | zero => exact ⟨0, by decide, by decide +kernel⟩
  | succ n ih =>
    obtain ⟨t,ht,q,hq⟩ := ih
    obtain ⟨v,hv⟩ := shift n t
    have gradeBound : (2:ℕ)^(n+1)=2*2^n := by rw [pow_succ]; ring
    have power : (2:ℕ)^(n.succ+3)=2*2^(n+3) := by
      rw [show n.succ+3=(n+3)+1 by omega, pow_succ]
      ring
    by_cases odd : q%2=1
    · refine ⟨t+2^n, by rw [gradeBound]; omega, ?_⟩
      rw [power, hv, hq, ← Nat.mul_add]
      exact doubleDiv (q := q+(2*v+1)) (by omega)
    · refine ⟨t, by rw [gradeBound]; omega, ?_⟩
      rw [power, hq]
      exact doubleDiv (by omega)

private theorem exactAt (n : ℕ) : ∃ t < 2^(n+1), mark t%2^(n+4)=2^(n+3) := by
  obtain ⟨t,ht,q,hq⟩ := existsMatch n
  obtain ⟨v,hv⟩ := shift n t
  have gradeBound : (2:ℕ)^(n+1)=2*2^n := by rw [pow_succ]; ring
  have power : (2:ℕ)^(n+4)=2*2^(n+3) := by rw [pow_succ]; ring
  have positive : 0<(2:ℕ)^(n+3) := by positivity
  by_cases odd : q%2=1
  · refine ⟨t, by rw [gradeBound]; omega, ?_⟩
    rw [power, hq]
    exact halfMod positive odd
  · refine ⟨t+2^n, by rw [gradeBound]; omega, ?_⟩
    rw [power, hv, hq, ← Nat.mul_add]
    exact halfMod positive (by omega)

/-- The exact dyadic phase of the paired zero template at any precision. -/
theorem exactProgression (n : ℕ) :
    ∃ t < 2^(n+1), ∀ v : ℕ,
      mark (t+2^(n+1)*v)%2^(n+4)=2^(n+3) := by
  obtain ⟨t,ht,hm⟩ := exactAt n
  refine ⟨t,ht,fun v => ?_⟩
  obtain ⟨q,hq⟩ := stepShape (n+1)
  have period : Nat.ModEq (2^(n+4)) ((3:ℕ)^(6*2^(n+1))) 1 := by
    change (3:ℕ)^(6*2^(n+1))%2^(n+4)=1%2^(n+4)
    rw [hq, show n+1+3=n+4 by omega, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (dvd_mul_right (2^(n+4)) (2*q+1)), Nat.add_zero, Nat.mod_mod]
  have h := (((period.pow v).mul_left (ray t)).mul_left 2187).add (Nat.ModEq.refl 11719)
  rw [one_pow, Nat.mul_one, ← pow_mul] at h
  unfold ray at h
  rw [← pow_add] at h
  change (2187*3^(73+6*t+6*2^(n+1)*v)+11719)%2^(n+4)=mark t%2^(n+4) at h
  unfold mark ray
  rw [show 73+6*(t+2^(n+1)*v) = 73+6*t+6*2^(n+1)*v by ring]
  exact h.trans hm

#print axioms exactProgression
end CollatzConjecture.PureDyadicZeroGrade
