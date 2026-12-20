import Collatz.Ledger.PowerHeightReduction

/-!
# Three even calls for the simultaneous negative centers

Write u = 71+81*q, so the two inputs are 9*u-1 and 81*u-7.
For 65536 dividing u the two normalized endpoints go through
different negative cycles. Three calls with even indices and
clocks 24, 33, 33 connect the two endpoints after clock 16.
-/
namespace CollatzConjecture.PowerHeightResonance
open ThreeHeightSixGateCertificates (Form value)
open PowerPairTransfer
open PowerPairTrace (Uses)
open PowerOneHeight (second After)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 90000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 8192

def High (n : ℕ) := (71+81*n)%65536=0
instance (n : ℕ) : Decidable (High n) := by unfold High;infer_instance
def rank (n : ℕ) : ℕ := if High n then 131075*n else n
def plan : Plan := ⟨second,second,⟨0,131075⟩⟩
def base : Form := ⟨55017,65536⟩
def calls : List Call :=
  [⟨⟨1140850686,1358954496⟩,24,false⟩,
   ⟨⟨7211303106,8589934592⟩,33,false⟩,
   ⟨⟨7211303026,8589934592⟩,33,false⟩]

theorem checked : success plan base 16 calls=true := by decide +kernel

variable {P : ℕ → Prop} {n m : ℕ}

theorem high_iff : High n ↔ n%65536=55017 := by
  unfold High
  constructor
  · intro t
    have v : 18609*((71+81*n)/65536)*65536=18609*(71+81*n) := by
      have eq : (71+81*n)/65536*65536=71+81*n := by omega
      rw [Nat.mul_assoc,eq]
    have b : n = 55017 + 65536*(n/65536) := by omega
    omega
  intro t
  omega

theorem even (used : Uses base n m (.leaf 16 calls)) : m%2=0 := by
  obtain ⟨j,_,a,h,rfl⟩:=used
  simp only [calls,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> simp only [value] <;> omega

theorem bridge (inv : Inv P) (h : High n) (miss : ¬After P n) :
    ∃ m, Uses base n m (.leaf 16 calls) ∧ 0 < m ∧ m%2=0 ∧ rank m < rank n ∧ ¬After P m := by
  have a:=high_iff.mp h
  have eq : n=value base (n/65536) := by change n=55017+65536*(n/65536);omega
  have z:=PowerPairTrace.leaf_failure inv checked (n/65536)
  rw [←eq] at z
  obtain ⟨t,hit,p,le,fail⟩:=z miss
  have e:=even hit
  have no : ¬High t := fun y => by have f:=high_iff.mp y;omega
  rw [show plan.bound=⟨0,131075⟩ from rfl] at le
  refine ⟨t,hit,p,e,?_,fail⟩
  rw [rank,ite_eq_right no,rank,ite_eq_left h]
  change t < 0+131075*n at le
  omega

def Remaining (P : ℕ → Prop) :=
  ∀ n, 0 < n → ¬High n → (∀ m, 0 < m → rank m < rank n → After P m) → After P n

theorem all (inv : Inv P) (ok : Remaining P) : ∀ n, 0 < n → After P n := by
  intro n
  induction n using (measure rank).wf.induction with
  | h n ih =>
    intro p
    by_cases b : High n
    · by_contra miss
      obtain ⟨m,_,mp,_,lt,f⟩:=bridge inv b miss
      exact f (ih m lt mp)
    exact ok n p b (fun m mp lt => ih m lt mp)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  constructor
  · intro ok n p _ _
    exact PowerHeightReduction.line_iff.mp ok n p
  exact fun h => PowerHeightReduction.line_iff.mpr (all invariant h)

#print axioms checked
#print axioms high_iff
#print axioms even
#print axioms bridge
#print axioms all
#print axioms open_steps_iff
end CollatzConjecture.PowerHeightResonance
