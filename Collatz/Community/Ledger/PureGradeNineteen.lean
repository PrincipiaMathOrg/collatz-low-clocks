import Collatz.Community.Ledger.PureGradeReversal
namespace CollatzConjecture.PureGradeNineteen
open Zero81HeightThreeCells (Cell B C physical)
open PureGradeReversal
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

def entry (side : Bool) : Cell :=
  if side then ⟨252552,531441,143512219,301989888,19,0,19,0,true,188273,531441⟩
  else ⟨382719,531441,217479259,301989888,19,0,19,0,true,68555,531441⟩

theorem checked (side : Bool) : good (entry side)=true := by cases side <;> decide +kernel

theorem clean (side : Bool) (n : ℕ) : C (entry side) n%9216≠1819 := by
  cases side <;> simp only [entry, Bool.false_eq_true,ite_true,ite_false,C] <;> omega

theorem reverse (side : Bool) (n : ℕ) :
    shortcutStep^[19] (C (entry side) n)=9*B (entry side) n-1 ∧
    shortcutStep^[19] (9*C (entry side) n-1)=B (entry side) n := by
  cases side
  · exact contacts (checked false) n
  · exact contacts (checked true) n

def index (side : Bool) (u : ℕ) := (if side then 188273 else 68555)+531441*u

theorem later (side : Bool) (u : ℕ) : 4096 < index side u := by
  unfold index;split <;> omega

theorem lift (side : Bool) (u : ℕ) :
    ∃ n,2^(812+66*index side u)-12=B (entry side) n := by
  have eq : index side u=(entry side).first+(entry side).period*u := by cases side <;> rfl
  obtain ⟨n,e⟩:=power (checked side) u
  exact ⟨n,by rw [eq,e,Nat.add_sub_cancel]⟩

theorem cofinal (side : Bool) (bound : ℕ) :
    ∃ t n, bound<t ∧ t%531441=(if side then 188273 else 68555) ∧
    2^(812+66*t)-12=B (entry side) n := by
  obtain ⟨n,e⟩:=lift side bound
  exact ⟨index side bound,n,by unfold index;split <;> omega,by unfold index;split <;> omega,e⟩
#print axioms checked
#print axioms reverse
#print axioms clean
#print axioms cofinal
end CollatzConjecture.PureGradeNineteen
