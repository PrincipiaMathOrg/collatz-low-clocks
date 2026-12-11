import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
import Collatz.Community.Ledger.Row314CommonRank

namespace CollatzConjecture.Row314CompFiveMergers

open ThreeHeightSixGateCertificates (Form endpoint upper value)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314CommonRank (parent Paid)

def caller (r p : ℕ) : Form := ⟨2098 + 2304*r, 2304*p⟩

/-- A test on two affine forms certifies a comparison on a whole progression
at every weight. The clocks are applied to both sides of the original caller. -/
theorem paid {r p j : ℕ} (precise : 2^j ∣ (caller r p).slope)
    (same : endpoint (caller r p) j = endpoint (upper (caller r p)) j)
    (W : ℕ → ℕ) (u : ℕ) : Paid W (7 + 8*(r+p*u)) := by
  let f := caller r p
  have address : value f u = parent (7 + 8*(r+p*u)) := by
    dsimp [f, caller, value, parent]
    simp only [Nat.mul_add, Nat.mul_assoc]
    omega
  have upperPrecise : 2^j ∣ (upper f).slope := by
    obtain ⟨q, eq⟩ := precise
    refine ⟨9*q, ?_⟩
    change 9 * (caller r p).slope = 2^j * (9*q)
    rw [eq]
    ac_rfl
  have pos : 0 < f.constant := by dsimp [f, caller]; omega
  refine Or.inl ⟨j,?_⟩
  rw [← address, ← upper_value f u pos, endpoint_value f j u precise,
    endpoint_value (upper f) j u upperPrecise]
  exact congrArg (fun g => value g u) same

/-- The widest companion-five progression merged by clock 28. -/
theorem clock16 (W : ℕ → ℕ) (u : ℕ) : Paid W (7+8*(137+256*u)) :=
  paid (j:=16) (by decide +kernel) (by decide +kernel) W u

#print axioms paid
#print axioms clock16
end CollatzConjecture.Row314CompFiveMergers
