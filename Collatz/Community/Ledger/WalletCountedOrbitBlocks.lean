import Collatz.Community.Ledger.WalletOrbitBlockEmbedding
namespace CollatzConjecture.WalletCountedOrbitBlocks
open WalletWholeWindow (T)
open WalletThickOrbitBasins (FirstAt)
open WalletOrbitBlockEmbedding (UnitTarget)

theorem count (b : ℕ) (unit : ¬3∣b) (L m s H : ℕ) (mp : 0 < m) :
    ∃ K,∀ h,∃ S : Finset ℕ,S.card=2^h ∧ ∀ t∈S,H≤t ∧ t ≡ s [MOD m] ∧
      3^h*t≤K*64^h ∧ ∃ j≤K+6*h,∀ i≤L,T^[j] (t+i)=b :=by
  classical
  have bp : 0<b :=by by_contra! h;omega
  let a:=WalletInverseOddGrowth.child false b
  let p:=WalletInverseOddGrowth.clock (b%9) false
  obtain ⟨ao,au,_,endA⟩:=WalletInverseOddGrowth.one false b bp unit
  obtain ⟨C,start,clk,inj,cert⟩:=WalletOrbitBlockEmbedding.embedding L m s H mp
  let K:=C*a+C+p
  refine ⟨K,?_⟩
  intro h
  obtain ⟨D,num,tree⟩:=WalletInverseOddGrowth.layers h a ao au
  let pack (v : {x // x∈D}) : UnitTarget:=⟨v.val,(tree _ v.property).1,(tree _ v.property).2.1⟩
  have inject : Function.Injective (fun v=>start (pack v)) :=by
    intro v w eq
    exact Subtype.ext (congrArg (fun y : UnitTarget => y.val) (inj eq))
  refine ⟨D.attach.image (fun v=>start (pack v)),?_,?_⟩
  · rw [Finset.card_image_of_injective _ inject,Finset.card_attach,num]
  intro t ht
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp ht
  obtain ⟨lo,hi,time,phase,gate⟩:=cert (pack v)
  obtain ⟨_,_,cost,j,jh,path⟩:=tree _ v.property
  refine ⟨lo,phase,?_,p+j+clk (pack v),by dsimp [K];omega,?_⟩
  · change start (pack v) ≤ C*v.val at hi
    calc 3^h*start (pack v) ≤ 3^h*(C*v.val) :=Nat.mul_le_mul_left _ hi
         _ = C*(3^h*v.val) :=by ring
         _ ≤ C*(64^h*a) :=Nat.mul_le_mul_left _ cost
         _ = C*a*64^h :=by ring
         _ ≤ _ :=Nat.mul_le_mul_right _ (by dsimp [K];omega)
  intro i il
  rw [Function.iterate_add_apply,(gate i il).1,Function.iterate_add_apply]
  change T^[p] (T^[j] v.val)=b
  rw [path];exact endA

#print axioms count
end CollatzConjecture.WalletCountedOrbitBlocks
