import Collatz.Community.Ledger.WeightedCentreNegativeCycleIterNow

namespace CollatzConjecture.WeightedCentreNegativeCycleLinearNow
open WeightedCentrePhysicalPhaseRebaseNow WeightedCentreNegativeCycleIterNow
set_option maxHeartbeats 4000000

/-- Six actual cycle laps more than double the leading cash. -/
private theorem six_gain (h : ℕ) : 2^h*8^(6*h)≤9^(6*h) := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.mul_succ,pow_succ (2:ℕ),pow_add (8:ℕ),pow_add (9:ℕ)]
    calc
      _ = (2^h*8^(6*h))*(2*8^6) := by ring
      _ ≤ 9^(6*h)*(2*8^6) := Nat.mul_le_mul_right _ ih
      _ ≤ 9^(6*h)*9^6 := Nat.mul_le_mul_left _ (by decide)

/-- A uniform exact linear bound on the number of actual pump laps.
This strengthens the earlier existence bound without using real logs. -/
theorem cash_linear (q J d : ℕ) :
    2^(d+(J+3*(6*(d+J+1))))<3^(q+2*(6*(d+J+1))+2) := by
  let h := d+J+1
  let n := 6*h
  have hs : 2^(d+J)<2^h := by
    dsimp [h]
    rw [pow_succ]
    have hp : 0<(2:ℕ)^(d+J) := by positivity
    omega
  have hlt : 2^(d+J)*8^n<9^n :=
    (Nat.mul_lt_mul_of_pos_right hs (by positivity)).trans_le (six_gain h)
  have hp : 1≤(3:ℕ)^(q+2) := Nat.succ_le_of_lt (by positivity)
  change 2^(d+(J+3*n))<3^(q+2*n+2)
  calc
    _ = 2^(d+J)*8^n := by rw [show d+(J+3*n)=d+J+3*n by omega,pow_add,pow_mul] <;> rfl
    _ < 9^n := hlt
    _ ≤ 3^(q+2)*9^n := by simpa only [one_mul] using Nat.mul_le_mul_right (9^n) hp
    _ = _ := by
      have hpow : (9:ℕ)^n=3^(2*n) := (pow_mul (3:ℕ) 2 n).symm
      calc
        3^(q+2)*9^n = 3^(q+2)*3^(2*n) := congrArg (fun v : ℕ => 3^(q+2)*v) hpow
        _ = 3^(q+2+2*n) := (pow_add (3:ℕ) (q+2) (2*n)).symm
        _ = 3^(q+2*n+2) := congrArg (fun v : ℕ => 3^v) (by omega)

/-- The quantified affine phase and the exact linear cash bound coexist. -/
theorem pump_linear {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hD : ∀ v,P.y v=P.x v+3) (d : ℕ) :
    let n := 6*(d+J+1)
    ∃ r : ℕ, r<9^n ∧
      ∃ Q : Phase (q+2*n) (J+3*n) (fun v=>f (r+9^n*v)) (fun v=>g (r+9^n*v)),
      (∀ v,Q.y v=Q.x v+3) ∧
      (∀ v,9^n*(Q.x v+10)=8^n*(P.x (r+9^n*v)+10)) ∧
      2^(d+(J+3*n))<3^(q+2*n+2) := by
  dsimp only
  obtain ⟨r,hr,Q,hQ,hx⟩ := pump_iter P hD (6*(d+J+1))
  exact ⟨r,hr,Q,hQ,hx,cash_linear q J d⟩

#print axioms cash_linear
#print axioms pump_linear
end CollatzConjecture.WeightedCentreNegativeCycleLinearNow
