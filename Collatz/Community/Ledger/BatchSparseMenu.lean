import Collatz.Community.Ledger.BatchHelperCounts
namespace CollatzConjecture.BatchSparseMenu
open BatchDistinctHelpers BatchHelperCounts
def compress (n : ℕ) := n-(n+142)/256
def countShield (N : ℕ) := compress (shield N)
theorem mono : Monotone compress := by
  apply monotone_nat_of_le_succ
  intro n;unfold compress;omega
theorem strict {n m : ℕ} (inc : n<m) (keep : n%256≠113) : compress n<compress m := by
  have exactStep : compress n<compress (n+1) := by unfold compress;omega
  exact exactStep.trans_le (mono (by omega))
theorem countShield_eq (N : ℕ) :
    countShield N=(N+493)/576-(N+82285)/147456 := by
  unfold countShield compress shield;omega

theorem count {W : ℕ→ℕ} {K b : ℕ} (kp : 0<K)
    (split : ∀ c,W c<W b → (c%576=82 ∧ c%147456≠65170 ∧ c<W b) ∨ K*c<W b) :
    Fintype.card (Idx W b)≤small (W b) K+
      (countShield (W b)-countShield ((W b-1)/K+1)) := by
  classical
  let q:=(W b-1)/K
  let start:=shield (q+1)
  let finish:=shield (W b)
  let lo:=small (W b) K
  let hi:=compress finish-compress start
  have low {i : Idx W b} (h : K*caller W b i<W b) : caller W b i/9<lo := by
    have le : caller W b i≤q := (Nat.le_div_iff_mul_le kp).mpr (by rw [Nat.mul_comm];omega)
    have u := (size (i:=i)).2.1
    unfold lo small;unfold q at le;omega
  have high {i : Idx W b} (h : ¬K*caller W b i<W b) :
      start≤caller W b i/576 ∧ caller W b i/576<finish ∧
      (caller W b i/576)%256≠113 ∧ caller W b i%576=82 := by
    obtain ⟨res,avoid,cap⟩:=(split (caller W b i) (size (i:=i)).2.2).resolve_right h
    have large : q<caller W b i := by
      by_contra! small
      have prod:=(Nat.le_div_iff_mul_le kp).mp small
      rw [Nat.mul_comm] at prod
      omega
    unfold start finish shield
    omega
  let enc (i : Idx W b) : Fin lo ⊕ Fin hi :=
    if h : K*caller W b i<W b then Sum.inl ⟨_,low h⟩
    else Sum.inr ⟨compress (caller W b i/576)-compress start,by
      obtain ⟨l,r,ph,_⟩:=high h
      have a:=mono l;have z:=strict r ph;unfold hi;omega⟩
  have inject : Function.Injective enc := by
    intro i j e;apply caller_inj
    dsimp only [enc] at e
    split_ifs at e with x y y
    · have a:=(size (i:=i)).2.1;have z:=(size (i:=j)).2.1
      have eq:=congrArg Fin.val (Sum.inl.inj e)
      change caller W b i/9=caller W b j/9 at eq;omega
    · obtain ⟨l,_,ph,m⟩:=high x
      obtain ⟨l',_,ph',m'⟩:=high y
      have a:=mono l;have z:=mono l'
      have eq:=congrArg Fin.val (Sum.inr.inj e)
      change compress (caller W b i/576)-compress start=compress (caller W b j/576)-compress start at eq
      have same : caller W b i/576=caller W b j/576 := by
        rcases lt_trichotomy (caller W b i/576) (caller W b j/576) with less|same|more
        · have :=strict less ph;omega
        · exact same
        · have :=strict more ph';omega
      omega
  simpa [lo,hi,start,finish,q,countShield] using Fintype.card_le_of_injective enc inject
#print axioms countShield_eq
#print axioms count
end CollatzConjecture.BatchSparseMenu
