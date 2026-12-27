import Collatz.Community.Ledger.Cell28FloorTable
namespace CollatzConjecture.Cell28InteriorMergers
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

def words : List Word := [
  ⟨1,0,3,28⟩,
  ⟨1,18,5,30⟩,
  ⟨1,10,6,31⟩,
  ⟨1,90,7,32⟩,
  ⟨1,186,8,33⟩,
  ⟨1,14,4,29⟩,
  ⟨1,61,8,33⟩,
  ⟨1,3,2,27⟩,
  ⟨3,0,2,27⟩,
  ⟨3,74,8,33⟩,
  ⟨3,5,3,28⟩,
  ⟨3,11,4,29⟩,
  ⟨3,199,8,33⟩,
  ⟨3,103,7,32⟩,
  ⟨3,23,6,31⟩,
  ⟨3,31,5,30⟩,
  ⟨5,94,8,33⟩,
  ⟨5,126,7,32⟩,
  ⟨5,199,8,33⟩,
  ⟨5,103,7,32⟩,
  ⟨5,23,6,31⟩,
  ⟨5,239,8,33⟩,
  ⟨6,2,7,32⟩,
  ⟨6,162,8,33⟩,
  ⟨6,197,8,33⟩,
  ⟨6,37,7,32⟩,
  ⟨6,53,6,31⟩,
  ⟨6,125,8,33⟩,
  ⟨7,133,8,29⟩,
  ⟨7,7,7,28⟩,
  ⟨7,231,8,29⟩,
  ⟨7,55,6,27⟩,
  ⟨7,143,8,29⟩,
  ⟨9,192,8,33⟩,
  ⟨9,40,6,31⟩,
  ⟨9,216,8,33⟩,
  ⟨9,120,7,32⟩,
  ⟨9,18,5,30⟩,
  ⟨9,74,8,33⟩,
  ⟨9,42,7,32⟩,
  ⟨9,58,6,31⟩,
  ⟨9,6,4,29⟩,
  ⟨9,91,7,32⟩,
  ⟨9,123,8,33⟩,
  ⟨13,214,8,33⟩,
  ⟨13,118,7,32⟩,
  ⟨13,7,6,31⟩,
  ⟨13,87,7,32⟩,
  ⟨13,55,8,33⟩,
  ⟨13,31,8,33⟩,
  ⟨17,124,8,29⟩,
  ⟨17,2,5,26⟩,
  ⟨17,74,7,28⟩,
  ⟨17,170,8,29⟩,
  ⟨17,58,6,27⟩,
  ⟨17,70,7,28⟩,
  ⟨17,102,8,29⟩,
  ⟨17,9,4,25⟩,
  ⟨17,5,5,26⟩,
  ⟨17,45,6,27⟩,
  ⟨17,93,7,28⟩,
  ⟨17,125,8,29⟩,
  ⟨17,7,3,24⟩,
  ⟨18,132,8,33⟩,
  ⟨18,36,7,32⟩,
  ⟨18,5,7,32⟩,
  ⟨18,229,8,33⟩,
  ⟨18,53,6,31⟩,
  ⟨18,205,8,33⟩,
  ⟨19,32,6,27⟩,
  ⟨19,16,7,28⟩,
  ⟨19,176,8,29⟩,
  ⟨19,24,5,26⟩,
  ⟨19,68,8,29⟩,
  ⟨19,100,7,28⟩,
  ⟨19,222,8,29⟩,
  ⟨22,192,8,33⟩,
  ⟨22,8,8,33⟩,
  ⟨22,104,7,32⟩,
  ⟨22,56,6,31⟩,
  ⟨22,69,7,32⟩,
  ⟨22,229,8,33⟩,
  ⟨23,36,6,31⟩,
  ⟨23,84,8,33⟩,
  ⟨23,116,7,32⟩,
  ⟨23,60,8,33⟩,
  ⟨23,226,8,33⟩,
  ⟨23,19,7,32⟩,
  ⟨23,243,8,33⟩,
  ⟨26,70,7,32⟩,
  ⟨26,230,8,33⟩,
  ⟨26,22,6,31⟩,
  ⟨26,222,8,33⟩,
  ⟨26,27,8,33⟩,
  ⟨26,123,7,32⟩,
  ⟨27,25,7,32⟩,
  ⟨27,185,8,33⟩,
  ⟨27,247,8,33⟩,
  ⟨28,0,7,32⟩,
  ⟨28,32,8,33⟩,
  ⟨28,16,6,31⟩,
  ⟨28,24,8,33⟩,
  ⟨28,85,8,33⟩,
  ⟨28,53,7,32⟩]

def start (a : Word) := (row a.ticket).gate+(row a.ticket).stride*a.residue
def step (a : Word) := (row a.ticket).stride*2^a.bits
def Valid (a : Word) : Prop := 0<start a ∧ pair a.clock a.clock (start a) (9*start a-1) (step a) (9*step a)
instance (a : Word) : Decidable (Valid a) := by unfold Valid;infer_instance

theorem verified : words.all (fun a=>decide (Valid a))=true := by decide +kernel

theorem merger (a : Word) (mem : a∈words) (v : ℕ) :
    let n:=start a+step a*v
    shortcutStep^[a.clock] n=shortcutStep^[a.clock] (9*n-1) := by
  obtain ⟨pos,h⟩:=of_decide_eq_true (List.all_eq_true.mp verified a mem)
  dsimp only
  rw [show 9*(start a+step a*v)-1=9*start a-1+(9*step a)*v by rw [Nat.mul_add,←Nat.mul_assoc];omega]
  exact lift h v

theorem source (a : Word) (mem : a∈words) (v : ℕ) {b c : ℕ} (k : ℕ)
    (address : c=start a+step a*v) (swap : shortcutStep^[k] b=9*c-1 ∧ shortcutStep^[k] (9*b-1)=c) :
    shortcutStep^[a.clock+k] b=shortcutStep^[a.clock+k] (9*b-1) := by
  simp only [iterate_add_apply,swap.1,swap.2,address]
  exact (merger a mem v).symm

#print axioms verified
#print axioms merger
#print axioms source
end CollatzConjecture.Cell28InteriorMergers
