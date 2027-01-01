import Collatz.Community.Ledger.Cell28FloorTable
namespace CollatzConjecture.Cell28AllTicketMergers
open Function
open Cell28FloorTable (row)
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

structure Word where
  ticket : Fin 29
  residue : ℕ
  bits : ℕ
  clock : ℕ

def selected : Fin 29 → Word := ![
  ⟨0,2827,14,36⟩,
  ⟨1,3,2,27⟩,
  ⟨2,10043,14,36⟩,
  ⟨3,0,2,27⟩,
  ⟨4,872,10,32⟩,
  ⟨5,23,6,31⟩,
  ⟨6,53,6,31⟩,
  ⟨7,55,6,27⟩,
  ⟨8,541,10,32⟩,
  ⟨9,6,4,29⟩,
  ⟨10,3235,12,37⟩,
  ⟨11,120,10,32⟩,
  ⟨12,20155,15,40⟩,
  ⟨13,7,6,31⟩,
  ⟨14,828,10,31⟩,
  ⟨15,468,10,32⟩,
  ⟨16,759,10,32⟩,
  ⟨17,7,3,24⟩,
  ⟨18,53,6,31⟩,
  ⟨19,24,5,26⟩,
  ⟨20,905,10,32⟩,
  ⟨21,266,9,32⟩,
  ⟨22,56,6,31⟩,
  ⟨23,36,6,31⟩,
  ⟨24,286,10,34⟩,
  ⟨25,614,11,34⟩,
  ⟨26,22,6,31⟩,
  ⟨27,25,7,32⟩,
  ⟨28,16,6,31⟩]
def start (a : Word) := (row a.ticket).gate+(row a.ticket).stride*a.residue
def step (a : Word) := (row a.ticket).stride*2^a.bits
def Valid (a : Word) : Prop := 0<start a ∧ pair a.clock a.clock (start a) (9*start a-1) (step a) (9*step a)
instance (a : Word) : Decidable (Valid a) := by unfold Valid;infer_instance


theorem all_valid (i : Fin 29) : Valid (selected i) ∧ (selected i).ticket=i :=
  (by decide +kernel : ∀ i : Fin 29,Valid (selected i) ∧ (selected i).ticket=i) i

theorem concrete (i : Fin 29) (u : ℕ) :
    let n:=start (selected i)+step (selected i)*u
    shortcutStep^[(selected i).clock] n=shortcutStep^[(selected i).clock] (9*n-1) := by
  obtain ⟨pos,h⟩:=(all_valid i).1
  dsimp only
  rw [show 9*(start (selected i)+step (selected i)*u)-1=
      9*start (selected i)-1+(9*step (selected i))*u by rw [Nat.mul_add,←Nat.mul_assoc];omega]
  exact lift h u

theorem reached (i : Fin 29) (u : ℕ) {b c : ℕ} (k : ℕ)
    (addr : c=start (selected i)+step (selected i)*u)
    (s : shortcutStep^[k] b=9*c-1 ∧ shortcutStep^[k] (9*b-1)=c) :
    shortcutStep^[(selected i).clock+k] b=shortcutStep^[(selected i).clock+k] (9*b-1) := by
  simp only [iterate_add_apply,s.1,s.2,addr]
  exact (concrete i u).symm

#print axioms all_valid
#print axioms concrete
#print axioms reached
end CollatzConjecture.Cell28AllTicketMergers
