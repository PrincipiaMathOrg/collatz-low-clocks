import Collatz.Community.Ledger.WalletOffsetLayers
namespace CollatzConjecture.WalletOffsetDouble
open WalletInverseDebt (ones)
open WalletOffsetPeaks (offset offset_unique)
open WalletOffsetLayers (layer layer_mem twin)

def all : ℕ → Finset (List Bool)
  | 0 => {[]}
  | r+1 => (all r).image (List.cons false) ∪ (all r).image (List.cons true)

theorem mem_all (r : ℕ) (w : List Bool) : w∈all r ↔ w.length=r :=by
  induction r generalizing w with
  | zero=>cases w <;> simp [all]
  | succ r ih=>cases w with
    | nil=>simp [all]
    | cons b w=>cases b <;> simp [all,ih]

def family (r : ℕ) := (all r).image (List.cons false)

def Near (r : ℕ) (w : List Bool) := w∈family r ∧ ∀ v∈family r,offset v=offset w → ones v≤ones w+1

theorem pair {r : ℕ} (pr : 0<r) {w : List Bool} (hw : w∈family r) :
    ∃ u v,Near r u ∧ Near r v ∧ offset u=offset w ∧ offset v=offset w ∧ u≠v :=by
  classical
  let F:=(family r).filter (fun y=>offset y=offset w)
  obtain ⟨p,hp,top⟩:=Finset.exists_max_image F ones ⟨w,Finset.mem_filter.mpr ⟨hw,rfl⟩⟩
  obtain ⟨ps,pe⟩:=Finset.mem_filter.mp hp
  obtain ⟨tail,inall,rfl⟩:=Finset.mem_image.mp ps
  have len:tail.length=r:=(mem_all _ _).mp inall
  cases tail with
  | nil=>simp at len;omega
  | cons b t=>
    have ff: false::false::t∈family r:=Finset.mem_image.mpr ⟨false::t,(mem_all _ _).mpr (by simpa using len),rfl⟩
    have tt: false::true::t∈family r:=Finset.mem_image.mpr ⟨true::t,(mem_all _ _).mpr (by simpa using len),rfl⟩
    obtain ⟨sig,gr⟩:=twin t
    cases b with
    | false=>
      have big:=top _ (Finset.mem_filter.mpr ⟨tt,sig.trans pe⟩)
      omega
    | true=>
      refine ⟨false::true::t,false::false::t,⟨tt,?_⟩,⟨ff,?_⟩,pe,sig.symm.trans pe,by simp⟩
      · intro v vs eq
        have k:=top v (Finset.mem_filter.mpr ⟨vs,eq.trans pe⟩)
        omega
      · intro v vs eq
        have k:=top v (Finset.mem_filter.mpr ⟨vs,eq.trans (sig.symm.trans pe)⟩)
        omega

theorem count (r a : ℕ) (pos : 0<r) (P : Finset (List Bool)) (keep : ∀ w,Near r w → w∈P) :
    2*r.choose a≤P.card :=by
  classical
  let L:=layer r a
  let f (w : List Bool) := false::w
  have valid (w : List Bool) (h : w∈L) : f w∈family r:=by
    exact Finset.mem_image.mpr ⟨w,(mem_all _ _).mpr ((layer_mem r a w).mp h).1,rfl⟩
  have twice (w : List Bool) (h : w∈L) : ∃ t : Bool → List Bool,
      Function.Injective t ∧ ∀ b,Near r (t b) ∧ offset (t b)=offset (f w):=by
    obtain ⟨u,v,hu,hv,su,sv,ne⟩:=pair pos (valid w h)
    refine ⟨fun b=>if b then u else v,?_,?_⟩
    · intro b c eq
      cases b <;> cases c <;> simp_all
    · intro b;cases b <;> simp [hu,hv,su,sv]
  let index (z : List Bool×Bool) := if h:z.1∈L then Classical.choose (twice z.1 h) z.2 else f z.1
  have spec (w : List Bool) (h : w∈L) (b : Bool) :
      Near r (index (w,b)) ∧ offset (index (w,b))=offset (f w) :=by
    simpa [index,h] using (Classical.choose_spec (twice w h)).2 b
  have inj : ∀ w (h:w∈L),Function.Injective (fun b=>index (w,b)):=by
    intro w h b c eq
    apply (Classical.choose_spec (twice w h)).1
    simpa only [index,dif_pos h] using eq
  have est : (L ×ˢ (Finset.univ : Finset Bool)).card≤P.card :=by
    apply Finset.card_le_card_of_injOn index
    · rintro ⟨w,b⟩ h
      exact keep _ (spec w (Finset.mem_product.mp h).1 b).1
    · rintro ⟨w,b⟩ hw ⟨v,c⟩ hv eq
      have wm:= (Finset.mem_product.mp hw).1
      have vm:= (Finset.mem_product.mp hv).1
      obtain ⟨wl,wo⟩:=(layer_mem r a w).mp wm
      obtain ⟨vl,vo⟩:=(layer_mem r a v).mp vm
      have off : offset (f w)=offset (f v):=((spec w wm b).2.symm).trans ((congrArg offset eq).trans (spec v vm c).2)
      have raw : f w=f v:=offset_unique (by simp [f,wl,vl]) (by simp [f,ones,wo,vo]) off
      have same : w=v:=List.cons.inj raw |>.2
      subst v
      exact Prod.ext rfl (inj w wm eq)
  simpa [L,WalletOffsetLayers.size,Nat.mul_comm] using est

#print axioms count
end CollatzConjecture.WalletOffsetDouble
