import Collatz.Community.Ledger.BatchDistinctHelpers
namespace CollatzConjecture.BatchHelperCounts
open BatchDistinctHelpers
variable {W : ℕ→ℕ} {K b : ℕ}
def small (N K : ℕ) := ((N-1)/K+8)/9
def shield (N : ℕ) := (N+493)/576

theorem size {i : Idx W b} : 0<caller W b i ∧ caller W b i%9=1 ∧ W (caller W b i)<W b := by
  exact ⟨by unfold caller;omega,by unfold caller;omega,i.property⟩

theorem caller_inj : Function.Injective (caller W b) := by
  intro i j e;apply Subtype.ext;apply Fin.ext;unfold caller at e;omega

theorem count (kp : 0<K)
    (split : ∀ c,W c<W b → (c%576=82 ∧ c<W b) ∨ K*c<W b) :
    Fintype.card (Idx W b) ≤ small (W b) K + shield (W b) := by
  classical
  let lo:=small (W b) K
  let hi:=shield (W b)
  have low {c : ℕ} (unit : c%9=1) (h : K*c<W b) : c/9<lo := by
    have le : c≤(W b-1)/K := (Nat.le_div_iff_mul_le kp).mpr (by rw [Nat.mul_comm];omega)
    unfold lo small;omega
  have high {c : ℕ} (h : c%576=82 ∧ c<W b) : c/576<hi := by unfold hi shield;omega
  let encode (i : Idx W b) : Fin lo ⊕ Fin hi :=
    if h : K*caller W b i<W b then Sum.inl ⟨_,low ((size (i:=i)).2.1) h⟩
    else Sum.inr ⟨_,high ((split _ i.property).resolve_right h)⟩
  have inj : Function.Injective encode := by
    intro i j e;apply caller_inj
    have si:=size (i:=i);have sj:=size (i:=j)
    dsimp only [encode] at e
    split_ifs at e with a z z
    · have eq := congrArg Fin.val (Sum.inl.inj e);dsimp at eq;omega
    · have eq:=congrArg Fin.val (Sum.inr.inj e)
      change caller W b i/576=caller W b j/576 at eq
      have pi:=((split _ si.2.2).resolve_right a).1
      have pj:=((split _ sj.2.2).resolve_right z).1
      omega
  simpa [lo,hi] using Fintype.card_le_of_injective encode inj

theorem shield_only (cheap : W b≤K)
    (split : ∀ c,W c<W b → (c%576=82 ∧ c<W b) ∨ K*c<W b) :
    Fintype.card (Idx W b) ≤ shield (W b) := by
  have phase (i : Idx W b) : caller W b i%576=82 ∧ caller W b i<W b := by
    refine (split _ i.property).resolve_right ?_
    exact Nat.not_lt_of_ge (cheap.trans (Nat.le_mul_of_pos_right K (size (i:=i)).1))
  let enc (i : Idx W b) : Fin (shield (W b)) :=
    ⟨caller W b i/576,by have := phase i;unfold shield;omega⟩
  have inj : Function.Injective enc := by
    intro i j e;apply caller_inj
    have eq:=congrArg Fin.val e
    change caller W b i/576=caller W b j/576 at eq
    have hi:=phase i;have hj:=phase j;omega
  simpa using Fintype.card_le_of_injective enc inj
#print axioms count
#print axioms shield_only
end CollatzConjecture.BatchHelperCounts
