import Collatz.Community.Ledger.WalletPumpedPhysical
import Collatz.Community.Ledger.WalletPumpedOriginal
import Collatz.Community.Ledger.WalletCriticalBookTransfer
namespace CollatzConjecture.WalletPumpedEveryPrefix
open WalletCriticalSampleCheck (Row axis)
open WalletCriticalBookPrices (idx index_eq)
open WalletPumpedContacts (clock suffix input)
open WalletPumpedWords (shift)
open WalletPumpedPhysical (lengthFor)
open WalletCriticalBookTransfer (Licensed)
open WalletCappedBlocks (Ticket)
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
def S (g:ℕ):ℕ:=3^(lengthFor g+27)
def V (z:Row) (g:ℕ):ℕ:=2^(lengthFor g+shift z+suffix z)
def J (z:Row) (g:ℕ):ℕ:=37+lengthFor g+shift z+suffix z
theorem series_at (z:Row) (g:ℕ):∃u r:ℕ,∀t:ℕ,WalletPumpedPhysical.location z (r+S g*t) ∧ (Licensed z (r+S g*t)→
    Ticket old g (idx z (r+S g*t)) (79341+2^17*(u+V z g*t)) (clock z) (J z g)):=by
  obtain ⟨u,r,phys⟩:=WalletPumpedPhysical.affordable_at z g
  refine ⟨u,r,fun t=>?_⟩
  obtain ⟨place,lt,hit⟩:=phys t
  refine ⟨place,fun lic=>?_⟩
  let v:=u+V z g*t
  let R:=r+S g*t
  have cap:2^g*old (input v) < old (axis z R):=by
    calc
      _≤2^g*(K*input v):=Nat.mul_le_mul_left _ (WalletCurrentGateBlocks.ceiling _)
      _=K*(2^g*input v):=by ring
      _<K*(2^30*axis z R):=Nat.mul_lt_mul_of_pos_left lt (Nat.succ_pos _)
      _=old (axis z R):=(WalletCriticalBookTransfer.price lic).symm
  unfold Ticket
  rw [←index_eq]
  exact ⟨cap,(hit false).symm,(hit true).symm⟩
theorem series (z:Row) (g:ℕ):∃u r:ℕ,∀t:ℕ,Licensed z (r+S g*t)→
    Ticket old g (idx z (r+S g*t)) (79341+2^17*(u+V z g*t)) (clock z) (J z g):=by
  obtain ⟨u,r,h⟩:=series_at z g
  exact ⟨u,r,fun t=>(h t).2⟩
theorem prefix_at (b:Bool) (g e a:ℕ):∃v u:ℕ,∀t:ℕ,
    let z:=WalletPumpedOriginal.physical b
    let R:=a+2^e*(v+S g*t)
    WalletPumpedPhysical.location z R ∧ Ticket old g (idx z R) (79341+2^17*(u+V z g*2^e*t)) (clock z) (J z g):=by
  let z:=WalletPumpedOriginal.physical b
  obtain ⟨u,r,work⟩:=series_at z g
  obtain ⟨v,w,eq⟩:=WalletPumpedWords.progressions (2^e) (S g) a r (by positivity) (by unfold S;positivity)
    (((by decide:Nat.Coprime 2 3).pow_left _).pow_right _)
  refine ⟨v,u+V z g*w,fun t=>?_⟩
  dsimp only
  have lic:Licensed z (r+S g*(w+2^e*t)):=by
    have neq:z≠.k24:=by cases b <;> decide
    exact fun k=>(neq k).elim
  obtain ⟨pos,proof⟩:=work (w+2^e*t)
  have h:=proof lic
  rw [←eq] at pos
  rw [←eq] at h
  have coef:u+V z g*(w+2^e*t)=u+V z g*w+V z g*2^e*t:=by ring
  rw [coef] at h;exact ⟨pos,h⟩
theorem every_prefix (b:Bool) (g e a:ℕ):∃v u:ℕ,∀t:ℕ,
    let z:=WalletPumpedOriginal.physical b
    let R:=a+2^e*(v+S g*t)
    Ticket old g (idx z R) (79341+2^17*(u+V z g*2^e*t)) (clock z) (J z g):=by
  obtain ⟨v,u,h⟩:=prefix_at b g e a
  exact ⟨v,u,fun t=>(h t).2⟩
#print axioms prefix_at
#print axioms series
#print axioms every_prefix
end CollatzConjecture.WalletPumpedEveryPrefix
