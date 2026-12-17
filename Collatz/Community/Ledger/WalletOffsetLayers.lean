import Collatz.Community.Ledger.WalletOffsetPeaks
namespace CollatzConjecture.WalletOffsetLayers
open WalletInverseDebt (ones debt)
open WalletOffsetPeaks (offset)

def layer : ℕ → ℕ → Finset (List Bool)
  | 0,0 => {[]}
  | 0,_+1 => ∅
  | r+1,0 => (layer r 0).image (List.cons false)
  | r+1,k+1 => (layer r (k+1)).image (List.cons false) ∪ (layer r k).image (List.cons true)

theorem layer_mem (r k : ℕ) (w : List Bool) : w∈layer r k ↔ w.length=r ∧ ones w=k :=by
  induction r generalizing k w with
  | zero =>cases k <;> cases w <;> simp [layer,ones]
  | succ r ih =>
    cases k <;> cases w with
    | nil =>simp [layer]
    | cons b w =>cases b <;> simp [layer,ih,ones] <;> omega

theorem separated (s t : Finset (List Bool)) :
    Disjoint (s.image (List.cons false)) (t.image (List.cons true)) :=by
  rw [Finset.disjoint_left]
  intro w a b
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp a
  obtain ⟨j,_,eq⟩:=Finset.mem_image.mp b
  simp at eq

theorem cons_size (b : Bool) (s : Finset (List Bool)) : (s.image (List.cons b)).card=s.card :=
  Finset.card_image_of_injective _ (fun _ _ h=>List.cons.inj h |>.2)

theorem size (r k : ℕ) : (layer r k).card=r.choose k :=by
  induction r generalizing k with
  | zero=>cases k <;> simp [layer]
  | succ r ih=>
    cases k with
    | zero=>simp [layer,cons_size,ih]
    | succ k=>
      rw [layer,Finset.card_union_of_disjoint (separated _ _)]
      simp only [cons_size,ih,Nat.choose_succ_succ]
      ac_rfl

theorem twin (w : List Bool) :
    offset (false::true::w)=offset (false::false::w) ∧
    ones (false::true::w)=ones (false::false::w)+1 :=by
  simp [offset,ones,debt,pow_succ]
  ring

def available (l : ℕ) : Prop := l=2 ∨ l=4 ∨ l=5 ∨ l=8 ∨ l=9 ∨ l=10 ∨ 12≤l

theorem options {g a : ℕ} (below : a≤g) :
    a=g ∨ a+1=g ∨ a+7=g ∨ ∃ l,available l ∧ (a+l=g ∨ a+l+1=g) :=by
  by_cases h : available (g-a)
  · exact Or.inr (Or.inr (Or.inr ⟨g-a,h,Or.inl (by omega)⟩))
  by_cases j : available (g-a-1)
  · exact Or.inr (Or.inr (Or.inr ⟨g-a-1,j,Or.inr (by unfold available at j;omega)⟩))
  unfold available at h j
  omega

#print axioms size
#print axioms twin
#print axioms options
end CollatzConjecture.WalletOffsetLayers
