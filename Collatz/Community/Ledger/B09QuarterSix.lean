import Collatz.Community.Ledger.B09QuarterBill
import Collatz.Community.Ledger.B09FixedSix
import Collatz.Community.Ledger.B09TritTransport

namespace CollatzConjecture.B09QuarterSix
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


open B09QuarterStep B09QuarterBill B09TritTransport
open B09FixedSix (arms sizes)

def tests (j : ℕ) :=
  bill (b9 j) (arms (w j)).1 ++ bill (b9 j) (arms (w j)).2

theorem three {j n : ℕ} (small : 2*n≤w j) : (bill (b9 j) n).length≤3 := by
  apply B09QuarterBill.length
  have := (limits n).2
  unfold w at small
  unfold b9
  norm_num;omega

theorem six (j : ℕ) : (tests j).length≤6 := by
  have h := sizes (W:=w j) (by unfold w;omega)
  unfold tests
  rw [List.length_append]
  exact Nat.add_le_add (three h.2.1) (three h.2.2.2)

theorem bound {j v : ℕ} (mem : v ∈ tests j) :
    Candidate (b9 j) v ∧ ¬ Bottom v ∧ 8*v≤w j+2 ∧ 799*v<20*b9 j := by
  obtain ⟨_,a,_,b⟩ := sizes (W:=w j) (by unfold w;omega)
  have aux : ∀ n, 2*n≤w j → v ∈ bill (b9 j) n →
      Candidate (b9 j) v ∧ ¬ Bottom v ∧ 8*v≤w j+2 ∧ 799*v<20*b9 j := by
    intro n h m
    obtain ⟨g,e⟩ := B09QuarterBill.range m
    refine ⟨g,g.2.2.2.2.2 ?_,by omega,?_⟩ <;> clear * - h e <;>
      unfold w at h <;> unfold b9 <;> omega
  exact (List.mem_append.mp mem).elim (aux _ a) (aux _ b)

def prior (j : ℕ) := 203707+248832*j

theorem bottom (j : ℕ) : 0<prior j ∧ Bottom (prior j) ∧ prior j<b9 j := by
  unfold prior Bottom b9;omega

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem endpoints {j : ℕ} (q : Q P (prior j)) :
    Q P (b9 j) ↔ (P (arms (w j)).1 ↔ P (arms (w j)).2) := by
  have sw := B09RowSwitch.swap inv (22+27*j)
  rw [show 227+2187*(22+27*j)=w j by unfold w;omega,
      show 955+9216*(22+27*j)=prior j by unfold prior;omega] at sw
  exact (atW inv j).trans (B09FixedSix.reduce inv (by unfold w;omega) (sw.mpr q))

theorem parity {j : ℕ} (paid : Paid P (b9 j)) :
    Q P (b9 j) ↔ EvenQ P (tests j) := by
  obtain ⟨p,b,e⟩ := bottom j
  have a := sizes (W:=w j) (by unfold w;omega)
  exact (endpoints inv (j:=j) (paid _ p b e)).trans (pair inv paid a.1 a.2.2.1).symm

theorem b09 {j : ℕ} (paid : Paid P (b9 j))
    (rest : ∀ v ∈ tests j, Q P v) : Q P (b9 j) :=
  (parity inv paid).mpr (enough P _ rest)

theorem failed {j : ℕ} (paid : Paid P (b9 j)) (bad : ¬ Q P (b9 j)) :
    ∃ v ∈ tests j, ¬ Q P v := by
  by_contra! h
  exact bad (b09 inv paid h)

#print axioms three
#print axioms six
#print axioms bound
#print axioms bottom
#print axioms endpoints
#print axioms parity
#print axioms b09
#print axioms failed
end CollatzConjecture.B09QuarterSix
