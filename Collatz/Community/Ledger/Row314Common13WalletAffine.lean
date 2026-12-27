import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient

namespace CollatzConjecture.Row314Common13WalletAffine
open Row314RunOneSourceOriginal (stock)

/-- Literal natural coefficients of an already registered original wallet. -/
structure Ray where
  base : ℕ
  step : ℕ
  rate : ℕ
  deriving DecidableEq

abbrev val (r : Ray) (j : ℕ) := r.base+r.step*j
def Registered (r : Ray) : Prop := ∀ j, stock (val r j) = r.rate*val r j

/-- The finite checker reconstructs both original indices, with the least
natural cofactor included. It also permits a cheaper earlier registration. -/
def accepts (r : Ray) (d ds cap : ℕ) : Bool :=
  decide (0<r.step ∧ d=r.base+r.step*((d-r.base)/r.step) ∧
    ds=r.step*(ds/r.step) ∧ r.rate≤cap)

theorem bound {r : Ray} {d ds cap : ℕ} (registered : Registered r)
    (ok : accepts r d ds cap = true) (k : ℕ) :
    stock (d+ds*k) ≤ cap*(d+ds*k) := by
  obtain ⟨_,first,step,price⟩ := of_decide_eq_true ok
  let i := (d-r.base)/r.step
  let j := ds/r.step
  change d=r.base+r.step*i at first
  change ds=r.step*j at step
  have eqn : d+ds*k=val r (i+j*k) := by
    calc
      d+ds*k = (r.base+r.step*i)+(r.step*j)*k := congrArg₂ (fun a b : ℕ => a+b*k) first step
      _ = val r (i+j*k) := by unfold val; ring
  rw [eqn,registered]
  exact Nat.mul_le_mul_right _ price

#print axioms bound
end CollatzConjecture.Row314Common13WalletAffine
