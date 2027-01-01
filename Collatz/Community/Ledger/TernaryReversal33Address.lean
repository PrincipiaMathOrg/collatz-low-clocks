import Collatz.Community.Ledger.FundedParentGeometry
import Collatz.Community.Ledger.TernaryReversal33Book
namespace CollatzConjecture.TernaryReversal33Address
open FundedParentGeometry (outer height)
open TernaryReversal33Book (peak)
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
def idx (u : ℕ) := 2603750+387420489*u
def K := 23698162860765431943225
def M := 94143178827
private theorem reduce (a n m r : ℕ) (h : (a%m*Nat.powMod 2 n m)%m=r) :
    (a*2^n)%m=r := by simpa only [Nat.powMod_def,←Nat.mul_mod] using h
private theorem cycle (A M B E : ℕ) (base : A%M=E) (step : E*B%M=E) (t : ℕ) :
    A*B^t%M=E := by
  induction t with
  | zero=>simpa using base
  | succ t ih=>
    rw [pow_succ,←Nat.mul_assoc,Nat.mul_mod,ih,Nat.mul_mod_mod]
    exact step
private theorem base : (K*2^140603286)%M=40409317290 := by
  exact reduce _ _ _ _ (by decide +kernel)
private theorem advance : (40409317290*(2^20920706406))%M=40409317290 := by
  exact reduce _ _ _ _ (by decide +kernel)

private theorem scale (u : ℕ) : K*2^300*2^height (idx u)=
  K*2^140603286*(2^20920706406)^u := by
  have e : 300+height (idx u)=140603286+20920706406*u := by unfold height idx;omega
  rw [Nat.mul_assoc,←pow_add,e,pow_add,pow_mul,Nat.mul_assoc]
private theorem phase (u : ℕ) : (K*2^140603286*(2^20920706406)^u)%M=40409317290 := cycle _ _ _ _ base advance u

theorem address (u : ℕ) : outer (idx u)%M=40409317189 := by
  let z:=K*2^300*2^height (idx u)
  have r : z%M=40409317290 := (congrArg (fun x : ℕ=>x%M) (scale u)).trans (phase u)
  have e:=Nat.mod_add_div z M
  change (z-101)%M=40409317189
  unfold M at *;omega

theorem hits (u : ℕ) : TernaryReversal33Book.covers (outer (idx u))=true := by
  apply List.any_eq_true.mpr
  exact ⟨peak,TernaryReversal33Book.peak_mem,beq_iff_eq.mpr (address u)⟩
#print axioms address
#print axioms hits
end CollatzConjecture.TernaryReversal33Address
