import Collatz.Community.Ledger.WalletAffineOrbitBlocks
import Collatz.Community.Ledger.Row314CommonRank
namespace CollatzConjecture.WalletRow314ComponentBlocks
open WalletPairedWords (Arm val)
open WalletAffineOrbitBlocks (root)
open WalletWholeWindow (T)
open Row314CommonRank (parent Paid)

private def lower (i : ℕ) : Arm :=⟨i+1,1,by decide⟩
private def upper (i : ℕ) : Arm :=⟨9*(i+1)-1,9,by decide⟩

theorem physical (K H b : ℕ) (unit : ¬3∣b) :
    ∃ t j,H≤t ∧ H≤j ∧ ∀ c≤K,T^[j] (t+1+c)=b ∧ T^[j] (9*(t+1+c)-1)=b :=by
  let F:=(List.range (K+1)).flatMap (fun i=>[lower i,upper i])
  have compatible (a) (mem : a∈F) : WalletPairedAll.Compatible root a :=by
    obtain ⟨i,_,inside⟩:=List.mem_flatMap.mp mem
    rcases List.mem_cons.mp inside with rfl|tail
    · exact ⟨0,0,rfl⟩
    obtain rfl : a=upper i :=List.mem_singleton.mp tail
    exact ⟨2,0,rfl⟩
  obtain ⟨t,j,tb,jb,_,visits⟩:=WalletAffineOrbitBlocks.realize F compatible b unit 0 0 H
  refine ⟨t,j,tb,jb,?_⟩
  intro c short
  have entry : c∈List.range (K+1) :=List.mem_range.mpr (by omega)
  have a:=visits (lower c) (List.mem_flatMap.mpr ⟨c,entry,by simp⟩)
  have z:=visits (upper c) (List.mem_flatMap.mpr ⟨c,entry,by simp⟩)
  have leq : val (lower c) t=t+1+c :=by dsimp [val,lower];omega
  have heq : val (upper c) t=9*(t+1+c)-1 :=by dsimp [val,upper];omega
  exact ⟨leq ▸ a,heq ▸ z⟩

theorem owners (L m s H b : ℕ) (mp : 0 < m) (unit : ¬3∣b) :
    ∃ h j,H≤h ∧ H≤j ∧ h ≡ s [MOD m] ∧ ∀ i≤L,
      T^[j] (parent (h+i))=b ∧ T^[j] (9*parent (h+i)-1)=b :=by
  let K:=370+288*(2*m+L)
  obtain ⟨t,j,tb,jb,pairs⟩:=physical K (288*H) b unit
  let h0:=t/288+1
  obtain ⟨v,vs,addr⟩:=WalletThickOrbitBasins.offset h0 m s mp
  refine ⟨h0+v,j,by dsimp [h0];omega,by omega,addr,?_⟩
  intro i inside
  let n:=parent (h0+v+i)
  have floor : t+1≤n :=by dsimp [n,parent,h0];omega
  have cap : n-(t+1)≤K :=by dsimp [n,parent,h0,K];omega
  have eq : t+1+(n-(t+1))=n :=by omega
  simpa only [eq,n] using pairs _ cap

theorem universal_paid (L m s H b : ℕ) (mp : 0 < m) (unit : ¬3∣b) :
    ∃ h j,H≤h ∧ H≤j ∧ h ≡ s [MOD m] ∧ ∀ i≤L,
      T^[j] (parent (h+i))=b ∧ ∀ W,Paid W (h+i) :=by
  obtain ⟨h,j,hb,jb,addr,all⟩:=owners L m s H b mp unit
  refine ⟨h,j,hb,jb,addr,?_⟩
  intro i hi
  obtain ⟨low,high⟩:=all i hi
  exact ⟨low,fun _=>Or.inl ⟨j,low.trans high.symm⟩⟩
#print axioms physical
#print axioms owners
#print axioms universal_paid
end CollatzConjecture.WalletRow314ComponentBlocks
