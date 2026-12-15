import Collatz.Community.Ledger.HeightOneJacobiChargeSeries

namespace CollatzConjecture.Row314CofactorCharge

open HeightOneJacobiChargeSeries (observed atCharge)

def stride (h a : ℕ) := 2^h * 3^a

def reading (base h a r j k b : ℕ) : Prop :=
  observed (PowerSeries.coeff b (atCharge (base+stride h a*r))) (stride (h+j) (a+k))

/-- Read a mixed cofactor progression at the physical degree, including its least member. -/
theorem decode (base h a t r j k : ℕ) :
    reading base h a r j k (base+stride h a*t) ↔ ∃ n, t=r+stride j k*n := by
  unfold reading stride
  rw [HeightOneJacobiChargeSeries.observed_iff, HeightOneBuyerCoefficient.selected_iff]
  have hs : 0 < 2^h*3^a := by positivity
  have eqn : 2^(h+j)*3^(a+k) = (2^h*3^a)*(2^j*3^k) := by
    rw [pow_add, pow_add]
    ring
  rw [eqn]
  constructor
  · rintro ⟨n,e⟩
    refine ⟨n,Nat.eq_of_mul_eq_mul_left hs ?_⟩
    apply Nat.add_left_cancel (n := base)
    calc
      _ = base+(2^h*3^a)*r+(2^h*3^a*(2^j*3^k))*n := e
      _ = _ := by ring
  · rintro ⟨n,rfl⟩
    exact ⟨n,by ring⟩

/-- Two readings can use the dyadic and ternary factors shared by several products. -/
theorem two_axes (base h a t r s j k : ℕ) :
    (reading base h a r j 0 (base+stride h a*t) ∧
      reading base h a s 0 k (base+stride h a*t)) ↔
    (∃ u,t=r+2^j*u) ∧ (∃ v,t=s+3^k*v) := by
  rw [decode base h a t r j 0, decode base h a t s 0 k]
  simp [stride]

#print axioms decode
#print axioms two_axes
end CollatzConjecture.Row314CofactorCharge
