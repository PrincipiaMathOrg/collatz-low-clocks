import Collatz.Community.Ledger.OriginalFixedFractionWindow
namespace CollatzConjecture.OriginalFixedWalletCensus
open Finset
set_option maxRecDepth 12000
set_option exponentiation.threshold 30000
def grade (q : ℕ):=q.log2/20
abbrev price : ℕ :=2^1066
def failed (n lo : ℕ):=OriginalFixedFractionWindow.bad price n lo
def Keep (q : ℕ) := q%(2^(20*grade q))∈failed (grade q) (q-q%(2^(20*grade q)))
instance (q : ℕ) : Decidable (Keep q) :=inferInstanceAs (Decidable (_∈_))
private theorem capacity {n : ℕ} (hn : 257≤n) : price^2*3^(20*n)≤4^(20*n) :=by
  induction n,hn using Nat.le_induction with
  | base=>decide +kernel
  | succ n _ ih=>rw [Nat.mul_succ,pow_add,pow_add,←Nat.mul_assoc];exact Nat.mul_le_mul ih (Nat.pow_le_pow_left (by decide) 20)
private theorem block {n lo : ℕ} (hn : 257≤n) (size : (2:ℕ)^(20*n) ≤ lo) : (failed n lo).card≤(10*price)*2^(19*n) :=OriginalFixedFractionWindow.count (capacity hn) size

def kept (N : ℕ):=(range N).filter Keep

private theorem exact_grade {j n : ℕ} (l : 2^(20*n)≤j) (h : j<2^(20*(n+1))) : grade j=n :=by
  have pos :=Nat.two_pow_pos (20*n)
  have jp : j≠0 :=by omega
  have a:=(Nat.le_log2 jp).mpr l
  have b : j.log2<20*(n+1) :=by
    by_contra! no
    have wide:=(Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) no).trans (Nat.log2_self_le jp)
    omega
  unfold grade;omega

private theorem next {n K : ℕ} (enough : 257≤n) (eqK : K=2^20) :
    (kept (2^(20*(n+1)))).card≤(kept (2^(20*n))).card+K*(10*price)*2^(19*n) :=by
  let M:=2^(20*n)
  let piece (j : ℕ):=(failed n ((j+1)*M)).image fun v=>(j+1)*M+v
  let all:=(range K).biUnion piece
  have size (j : ℕ) : M≤(j+1)*M :=by
    rw [Nat.add_mul,Nat.one_mul];omega
  have pieces (j : ℕ) : (piece j).card≤(10*price)*2^(19*n) :=
    card_image_le.trans (block enough (size j))
  have total : all.card ≤ K*((10*price)*2^(19*n)) :=by
    calc
      _ ≤ ∑ j∈range K,(piece j).card :=card_biUnion_le
      _ ≤ ∑ _j∈range K,(10*price)*2^(19*n) :=sum_le_sum fun j _=>pieces j
      _ = _ :=by simp
  have cover : kept (2^(20*(n+1))) ⊆ kept M ∪ all :=by
    intro x hx
    have cap:=mem_range.mp (mem_filter.mp hx).1
    have hard:=(mem_filter.mp hx).2
    by_cases small : x<M
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr small,hard⟩)
    have gradeEq:=exact_grade (Nat.le_of_not_gt small) cap
    have mp:=Nat.two_pow_pos (20*n)
    let j:=x/M-1
    have xp : 0<x/M :=Nat.div_pos (by omega) mp
    have eqj : j+1=x/M :=by dsimp [j];omega
    have factor : (2:ℕ)^(20*(n+1))=K*M :=by rw [eqK];dsimp [M];rw [Nat.mul_succ,pow_add];ac_rfl
    have lim : x/M<K :=(Nat.div_lt_iff_lt_mul mp).mpr (by rwa [←factor])
    have jr : j<K :=by dsimp [j];omega
    have xform : (j+1)*M+x%M=x :=by
      rw [eqj,Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
    have member : x%M∈failed n ((j+1)*M) :=by
      unfold Keep at hard
      rw [gradeEq] at hard
      have start : x-x%M=(j+1)*M :=by omega
      change x%M∈failed n (x-x%M) at hard
      rwa [start] at hard
    apply mem_union_right _
    apply mem_biUnion.mpr
    exact ⟨j,mem_range.mpr jr,mem_image.mpr ⟨x%M,member,xform⟩⟩
  have union:=(card_le_card cover).trans (card_union_le _ _)
  exact union.trans (Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using total) _)

theorem count (n : ℕ) : (kept (2^(20*n))).card≤(21*price)*2^(19*n) :=by
  induction n with
  | zero=>decide +kernel
  | succ n ih=>
    by_cases enough : 257≤n
    · have h:=(next enough rfl).trans (Nat.add_le_add_right ih _)
      rw [show (2:ℕ)^(19*(n+1))=2^(19*n)*2^19 by rw [Nat.mul_succ,pow_add]]
      apply h.trans
      have coef : 21*price+2^20*(10*price) ≤ 21*price*2^19 :=by decide +kernel
      have bound:=Nat.mul_le_mul_right (2^(19*n)) coef
      rw [Nat.add_mul] at bound
      apply bound.trans_eq
      ac_rfl
    · have raw : (kept (2^(20*(n+1)))).card≤2^(20*(n+1)) :=by
        exact (card_le_card (filter_subset _ _)).trans_eq (card_range _)
      apply raw.trans
      have lim : 2^(n+1) ≤ 21*price :=(Nat.pow_le_pow_right (by decide) (show n+1≤257 by omega)).trans (by decide +kernel)
      have eqp : (2:ℕ)^(20*(n+1))=2^(n+1)*2^(19*(n+1)) :=by rw [←pow_add];congr 1;omega
      rw [eqp];exact Nat.mul_le_mul_right _ lim

theorem all_sizes {N : ℕ} (np : 0<N) : (kept N).card^20 ≤ ((21*price)*2^19)^20*N^19 :=by
  let j:=N.log2/20
  have low : 2^(20*j)≤N :=(Nat.pow_le_pow_right (by decide) (by dsimp [j];omega)).trans (Nat.log2_self_le np.ne')
  have high : N<2^(20*(j+1)) :=(Nat.lt_log2_self (n:=N)).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [j];omega))
  have mono : kept N⊆kept (2^(20*(j+1))) :=by
    intro x hx
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hx).1).trans high),(mem_filter.mp hx).2⟩
  have bounded:=Nat.pow_le_pow_left ((card_le_card mono).trans (count _)) 20
  have factor : ((21*price)*2^(19*(j+1)))^20=((21*price)*2^19)^20*(2^(20*j))^19 :=by
    rw [Nat.mul_succ,pow_add]
    rw [mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul]
    ring
  rw [factor] at bounded
  exact bounded.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 19))
#print axioms count
#print axioms all_sizes
end CollatzConjecture.OriginalFixedWalletCensus
