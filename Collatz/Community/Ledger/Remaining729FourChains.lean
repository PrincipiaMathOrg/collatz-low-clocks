import Collatz.Community.Ledger.Original54HeightOneBook
import Mathlib.Data.Nat.ModEq
namespace CollatzConjecture.Remaining729FourChains
open Function Original54HeightOneBook
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

private theorem phase (s p n d : ℕ) (lt : n<d)
    (first : Nat.powMod 2 (770+54*s) d=n)
    (step : (n*Nat.powMod 2 (54*p) d)%d=n) (u : ℕ) :
    ∃ q,(2:ℕ)^(770+54*(s+p*u))=n+d*q := by
  have base : (2:ℕ)^(770+54*s) ≡ n [MOD d] := by
    change _%d=n%d
    rw [←Nat.powMod_def, first, Nat.mod_eq_of_lt lt]
  have period : n*(2:ℕ)^(54*p) ≡ n [MOD d] := by
    change _%d=n%d
    rw [Nat.mul_mod, ←Nat.powMod_def, Nat.mod_eq_of_lt lt, step]
  have all (z : ℕ) : (2:ℕ)^(770+54*(s+p*z)) ≡ n [MOD d] := by
    induction z with
    | zero=>simpa using base
    | succ z ih=>
      rw [show 770+54*(s+p*(z+1))=(770+54*(s+p*z))+54*p by ring,pow_add]
      exact (ih.mul_right _).trans period
  let w:=(2:ℕ)^(770+54*(s+p*u))
  have hm : w%d=n%d := all u
  have h : w%d=n := hm.trans (Nat.mod_eq_of_lt lt)
  exact ⟨w/d,by rw [←h];exact (Nat.mod_add_div w d).symm⟩

def A (q : ℕ) := 107908606612+185752092672*q
def C (q : ℕ) := 31972920436+55037657088*q
def E (q : ℕ) := 16841702539+28991029248*q
def B (q : ℕ) := 89822415835+154618822656*q
def N (q : ℕ) := 161862909952+278628139008*q
theorem powers (u : ℕ) : ∃ q,(2:ℕ)^(770+54*(5103+6561*u))=N q :=
  phase 5103 6561 161862909952 278628139008 (by decide) (by decide +kernel) (by decide +kernel) u
theorem paths (q : ℕ) :
    shortcutStep^[6] (A q)=shortcutStep^[0] (N q/32-1) ∧
    shortcutStep^[14] (9*A q-1)=shortcutStep^[17] (C q) ∧
    shortcutStep^[23] (9*C q-1)=shortcutStep^[30] (9*E q-1) ∧
    shortcutStep^[24] (E q)=shortcutStep^[28] (9*B q-1) ∧
    shortcutStep^[18] (B q)=shortcutStep^[0] (N q/8-1) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hh:=lift (by decide +kernel : pair 6 0 107908606612 5058215935 185752092672 8707129344) q
    convert hh using 2 <;> simp only [A,C,E,B,N] <;> omega
  · have hh:=lift (by decide +kernel : pair 14 17 971177459507 31972920436 1671768834048 55037657088) q
    convert hh using 2 <;> simp only [A,C,E,B,N] <;> omega
  · have hh:=lift (by decide +kernel : pair 23 30 287756283923 151575322850 495338913792 260919263232) q
    convert hh using 2 <;> simp only [A,C,E,B,N] <;> omega
  · have hh:=lift (by decide +kernel : pair 24 28 16841702539 808401742514 28991029248 1391569403904) q
    convert hh using 2 <;> simp only [A,C,E,B,N] <;> omega
  · have hh:=lift (by decide +kernel : pair 18 0 89822415835 20232863743 154618822656 34828517376) q
    convert hh using 2 <;> simp only [A,C,E,B,N] <;> omega
#print axioms paths
#print axioms powers
end CollatzConjecture.Remaining729FourChains
