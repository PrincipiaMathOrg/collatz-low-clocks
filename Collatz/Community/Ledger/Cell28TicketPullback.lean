import Collatz.Community.Ledger.Cell28AllTicketMergers
namespace CollatzConjecture.Cell28TicketPullback
open Function
open Cell28FloorTable (Row Accept helper buyer)
open Cell28AllTicketMergers (selected start step reached)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

structure Ray where
  record : Row
  ticket : Fin 29
  residue : ℕ
  period : ℕ
  offset : ℕ
  slope : ℕ

def Fits (a : Ray) : Prop :=
  let s:=selected a.ticket
  a.record.ordinary=false ∧ 0<a.period ∧ a.residue<a.period ∧
  a.record.h0+a.record.hs*a.residue=start s+step s*a.offset ∧ a.record.hs*a.period=step s*a.slope

instance (a : Ray) : Decidable (Fits a) := by unfold Fits;infer_instance

theorem merges (a : Ray) (checked : Accept a.record) (f : Fits a) (n : ℕ) :
    let b:=buyer a.record (a.residue+a.period*n)
    let k:=(selected a.ticket).clock+a.record.clock
    shortcutStep^[k] b=shortcutStep^[k] (9*b-1) := by
  obtain ⟨sw,_,_,base,shift⟩:=f
  let v:=a.residue+a.period*n
  have address : helper a.record v=start (selected a.ticket)+step (selected a.ticket)*(a.offset+a.slope*n) := by
    unfold helper v
    rw [Nat.mul_add,Nat.mul_add,←Nat.add_assoc,base,←Nat.mul_assoc a.record.hs,shift]
    ring
  obtain ⟨l,h⟩:=Cell28FloorTable.contacts _ checked v
  simp only [sw,Bool.not_false,Cell28FloorTable.end0,Bool.false_eq_true,ite_false,ite_true] at l h
  exact reached a.ticket _ a.record.clock address ⟨l,h⟩

#print axioms merges
end CollatzConjecture.Cell28TicketPullback
