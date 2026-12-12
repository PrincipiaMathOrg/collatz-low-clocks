import Collatz.Community.Ledger.FundedParentGeometry
import Collatz.Community.Ledger.TernaryReversal36Rescue
namespace CollatzConjecture.TernaryReversal36Address
open FundedParentGeometry (outer height)
open TernaryReversal36Rescue (peak)
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
def idx (u : ℕ) := 119808415+3486784401*u
def K := 23698162860765431943225
def M := 847288609443
private theorem reduce (a n m r : ℕ) (h : (a%m*Nat.powMod 2 n m)%m=r) :
    (a*2^n)%m=r := by simpa only [Nat.powMod_def,←Nat.mul_mod] using h
private theorem cycle (A M B E : ℕ) (base : A%M=E) (step : E*B%M=E) (t : ℕ) :
    A*B^t%M=E := by
  induction t with
  | zero=>simpa using base
  | succ t ih=>
    rw [pow_succ,←Nat.mul_assoc,Nat.mul_mod,ih,Nat.mul_mod_mod]
    exact step
private theorem base : (K*2^6469655196)%M=170987480661 := by
  exact reduce _ _ _ _ (by decide +kernel)
private theorem advance : (170987480661*(2^188286357654))%M=170987480661 := by
  exact reduce _ _ _ _ (by decide +kernel)

private theorem scale (u : ℕ) : K*2^300*2^height (idx u)=
  K*2^6469655196*(2^188286357654)^u := by
  have e : 300+height (idx u)=6469655196+188286357654*u := by unfold height idx;omega
  rw [Nat.mul_assoc,←pow_add,e,pow_add,pow_mul,Nat.mul_assoc]
private theorem phase (u : ℕ) : (K*2^6469655196*(2^188286357654)^u)%M=170987480661 := cycle _ _ _ _ base advance u

theorem address (u : ℕ) : outer (idx u)%M=170987480560 := by
  let z:=K*2^300*2^height (idx u)
  have r : z%M=170987480661 := (congrArg (fun x : ℕ=>x%M) (scale u)).trans (phase u)
  have e:=Nat.mod_add_div z M
  change (z-101)%M=170987480560
  unfold M at *;omega

theorem hits (u : ℕ) : TernaryReversal36Rescue.covers (outer (idx u))=true := by
  apply List.any_eq_true.mpr
  exact ⟨peak,TernaryReversal36Rescue.peak_mem,beq_iff_eq.mpr (address u)⟩
theorem whole_hole (u : ℕ) : FundedParentGeometry.outer (1+9*u)%2187=2035 := by
  let z:=K*2^300*2^height (1+9*u)
  have e : 300+height (1+9*u)=840+486*u := by unfold height;omega
  have eq : z=K*2^840*(2^486)^u := by
    dsimp only [z];rw [Nat.mul_assoc,←pow_add,e,pow_add,pow_mul,Nat.mul_assoc]
  have ph : z%2187=2136 := by rw [eq];exact cycle _ _ _ _ (by decide +kernel) (by decide +kernel) u
  have total:=Nat.mod_add_div z 2187
  change (z-101)%2187=2035;omega
#print axioms whole_hole
#print axioms address
#print axioms hits
end CollatzConjecture.TernaryReversal36Address
