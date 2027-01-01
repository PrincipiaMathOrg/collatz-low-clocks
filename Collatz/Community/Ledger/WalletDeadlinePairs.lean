import Collatz.Community.Ledger.WalletOrdinaryOrbitTrace
namespace CollatzConjecture.WalletDeadlinePairs
open PairedWalk WalletPairedWords Filter Topology
noncomputable section
open scoped Classical

def Diverges (J : ℕ→ℕ) := ∀ D,∃ B,∀ t,B≤t → D≤J t
def Sublinear (g : ℕ→ℕ) := ∀ A,∃ B,∀ t,B≤t → A*g t<t
def Before (F : ℕ→ℕ) (J g : ℕ→ℕ) (t x y : ℕ) :=∃ j≤J t,
  F^[j] x=F^[j] y ∧ ∀ l≤j,g t<F^[l] x ∧ g t<F^[l] y

theorem words_sparse {p q : Arm} (comp : WalletPairedAll.Compatible p q) {E : ℕ→Prop}
    (paid : ∀ d,∃ B,∀ t,B≤t → t%2^d∈words p q d → ¬E t) : Sparse E :=by
  apply WalletFiniteOrbitTrace.eventually_sparse
  intro ε ep
  obtain ⟨d,hd⟩:=((compatible_density comp).eventually_const_lt (by linarith : 1-ε<1)).exists
  obtain ⟨B,b⟩:=paid d
  let S:=Finset.range (2^d) \ words p q d
  refine ⟨2^d,B,S,by positivity,?_,?_⟩
  · have sub : words p q d ⊆ Finset.range (2^d) :=Finset.filter_subset _ _
    have card:=Finset.card_le_card sub
    rw [Finset.card_range] at card
    unfold S
    rw [Finset.card_sdiff_of_subset sub,Finset.card_range,Nat.cast_sub card]
    push_cast
    rw [fraction,lt_div_iff₀ (by positivity),count] at hd
    linarith
  · intro t tb bad
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos d)),fun good=>b t tb good bad⟩

private theorem finish {F J g : ℕ→ℕ} {t x y j D : ℕ}
    (lower : ∀ n l,n≤2^l*F^[l] n) (px : t≤x) (py : t≤y)
    (clock : j≤D) (cheap : D≤J t) (high : 2^D*g t<t) (join : F^[j] x=F^[j] y) :
    Before F J g t x y :=by
  refine ⟨j,clock.trans cheap,join,?_⟩
  intro l early
  have cap : 2^l≤2^D :=Nat.pow_le_pow_right (by decide) (early.trans clock)
  have gt (n : ℕ) (big : t≤n) : g t<F^[l] n :=by
    by_contra! small
    exact high.not_ge (big.trans ((lower n l).trans (Nat.mul_le_mul cap small)))
  exact ⟨gt x px,gt y py⟩

theorem ordinary (J g : ℕ→ℕ) (late : Diverges J) (tiny : Sublinear g) (i : ℕ) :
    Sparse (fun t=>¬Before collatzStep J g t t (t+i)) :=by
  have cp : WalletPairedAll.Compatible WalletOrdinaryOrbitTrace.root (WalletOrdinaryOrbitTrace.move i) :=⟨0,0,rfl⟩
  apply words_sparse cp
  intro d
  obtain ⟨K,delay⟩:=late (2*d)
  obtain ⟨M,limit⟩:=tiny (2^(2*d))
  refine ⟨max K M,?_⟩
  intro t large win bad
  obtain ⟨j,jb,hit⟩:=WalletOrdinaryOrbitTrace.meeting win
  exact bad (finish WalletOrdinaryOrbitTrace.lower le_rfl (Nat.le_add_right _ _) jb
    (delay _ (by omega)) (limit _ (by omega)) hit)

theorem affine (J g : ℕ→ℕ) (late : Diverges J) (tiny : Sublinear g) (a b j s : ℕ) (sp : 0<s) :
    Sparse (fun t=>¬Before shortcutStep J g t (a+s*t) (b+3^j*s*t)) :=by
  obtain ⟨k,u,uo,rfl⟩:=Nat.exists_eq_two_pow_mul_odd sp.ne'
  have vo : Odd (3^j*u) := ((show Odd (3:ℕ) by decide).pow).mul uo
  have cp : WalletPairedAll.Compatible (armAfter k a u uo) (armAfter k b (3^j*u) vo) :=by
    refine ⟨shortcutOddCount k b+j,shortcutOddCount k a,?_⟩
    simp only [armAfter,pow_add];ring
  apply words_sparse cp
  intro d
  obtain ⟨K,delay⟩:=late (d+k)
  obtain ⟨M,limit⟩:=tiny (2^(d+k))
  refine ⟨max K M,?_⟩
  intro t large word bad
  have w:=(Finset.mem_filter.mp word).2 (t/2^d)
  rw [Nat.mod_add_div,after_val,after_val] at w
  have lf : t≤a+2^k*u*t :=by have:=Nat.le_mul_of_pos_left t sp;omega
  have poss : 0<3^j*(2^k*u) :=Nat.mul_pos (by positivity) sp
  have rt : t≤b+3^j*(2^k*u)*t :=by have:=Nat.le_mul_of_pos_left t poss;omega
  apply bad (finish WalletWholeWindow.lower lf rt le_rfl (delay _ (by omega)) (limit _ (by omega)) ?_)
  rw [Function.iterate_add_apply,Function.iterate_add_apply,
    show 3^j*(2^k*u)*t=2^k*(3^j*u)*t by ring]
  exact w

theorem owner (J g : ℕ→ℕ) (late : Diverges J) (tiny : Sublinear g) :
    Sparse (fun h=>¬Before shortcutStep J g h (Row314CommonRank.parent h) (9*Row314CommonRank.parent h-1)) :=by
  have h:=affine J g late tiny 82 737 2 288 (by decide)
  apply h.subset
  intro t bad
  change ¬Before shortcutStep J g t (82+288*t) (9*(82+288*t)-1) at bad
  change ¬Before shortcutStep J g t (82+288*t) (737+3^2*288*t)
  rw [show 737+3^2*288*t=9*(82+288*t)-1 by omega]
  exact bad

#print axioms ordinary
#print axioms affine
#print axioms owner
end
end CollatzConjecture.WalletDeadlinePairs
