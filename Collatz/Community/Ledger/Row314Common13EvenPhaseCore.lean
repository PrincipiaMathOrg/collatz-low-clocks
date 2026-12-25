import Collatz.Community.Ledger.Row314Common13TicketDatum
import Collatz.Community.Ledger.Row314CommonSignTrie
import Collatz.Community.Ledger.Row314Exact29PhysicalData
import Collatz.Community.Ledger.Row314Common13TicketLift

namespace CollatzConjecture.Row314Common13EvenPhase
open Row314Common13TicketData (Entry)
open Row314CommonSignTrie (Ticket)
open Row314OriginalTernaryCover (Applies)
open Row314Exact29PhysicalSigns (caseAt)
structure Phase where
  stride : ℕ
  offset : ℕ
  signs : ℕ
  deriving DecidableEq

private def phases : Array Phase := #[
  ⟨1,0,20282409603651670423947251286015⟩,
  ⟨2,0,297182683153482438412639076607⟩,
  ⟨2,1,19985226920498187985534612209408⟩,
  ⟨4,0,77069021071364371664339199⟩,
  ⟨4,1,19729669394485435641668632320⟩,
  ⟨4,2,297105614132411074040974737408⟩,
  ⟨4,3,19965497251103702549892943577088⟩,
  ⟨8,0,70931694131085567⟩,
  ⟨8,1,18374686479671688960⟩,
  ⟨8,2,4703919738795952373760⟩,
  ⟨8,3,297509088420788705427456⟩,
  ⟨8,4,77069021000432677533253632⟩,
  ⟨8,5,19729669376110749161996943360⟩,
  ⟨8,6,297105609428491335245022363648⟩,
  ⟨8,7,19965496953594614129104238149632⟩,
  ⟨16,0,255⟩,
  ⟨16,1,65280⟩,
  ⟨16,2,16711680⟩,
  ⟨16,3,1056964608⟩,
  ⟨16,4,67645734912⟩,
  ⟨16,5,1030792151040⟩,
  ⟨16,6,69269232549888⟩,
  ⟨16,7,1055531162664960⟩,
  ⟨16,8,70931694131085312⟩,
  ⟨16,9,18374686479671623680⟩,
  ⟨16,10,4703919738795935662080⟩,
  ⟨16,11,297509088420787648462848⟩,
  ⟨16,12,77069021000432609887518720⟩,
  ⟨16,13,19729669376110748131204792320⟩,
  ⟨16,14,297105609428491265975789813760⟩,
  ⟨16,15,19965496953594613073573075484672⟩]

def phaseAt (i : Fin 31) : Phase := phases[i.val]?.getD ⟨1,0,0⟩
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem phases_ok : ∀ k : Fin 31, ∀ j : Fin 104,
    (phaseAt k).signs.testBit j.val = true ↔
      (caseAt j).1 % (phaseAt k).stride = (phaseAt k).offset := by decide +kernel

def row (e : Entry) : Phase :=
  phaseAt ⟨(e.binaryStride-1+e.offset)%31,Nat.mod_lt _ (by decide)⟩

def Usable (e : Entry) : Prop :=
  e.binaryStride ∣ 16 ∧ Nat.Coprime e.binaryStride e.modulus ∧
  (row e).stride = e.binaryStride ∧ (row e).offset = e.offset
instance (e : Entry) : Decidable (Usable e) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def clipped (e : Entry) (id : Nat) : Ticket :=
  ⟨id,e.residue,e.modulus,e.signs &&& (row e).signs⟩

theorem lift_entry {e : Entry} {id t : Nat} {j : Fin 104}
    (use : Usable e) (wordLt : e.word<e.modulus) (offsetLt : e.offset<e.binaryStride)
    (phase : (caseAt j).1 = t%16) (covers : Applies (clipped e id).grant j.val t) :
    ∃ n, t = e.first+e.stride*n ∧ e.signs.testBit j.val = true := by
  obtain ⟨bd,cop,stride,offset⟩ := use
  obtain ⟨_,bits,trit⟩ := covers
  change (e.signs &&& (row e).signs).testBit j.val = true at bits
  rw [Nat.testBit_and,Bool.and_eq_true] at bits
  let k : Fin 31 := ⟨(e.binaryStride-1+e.offset)%31,Nat.mod_lt _ (by decide)⟩
  have bit : (phaseAt k).signs.testBit j.val = true := bits.2
  have parity := (phases_ok k j).mp bit
  change (caseAt j).1 % (row e).stride = (row e).offset at parity
  rw [stride,offset,phase,Nat.mod_mod_of_dvd t bd] at parity
  obtain ⟨n,eqn⟩ := Row314Common13TicketLift.cofactor cop offsetLt wordLt parity trit
  exact ⟨n,eqn,bits.1⟩

#print axioms lift_entry
end CollatzConjecture.Row314Common13EvenPhase
