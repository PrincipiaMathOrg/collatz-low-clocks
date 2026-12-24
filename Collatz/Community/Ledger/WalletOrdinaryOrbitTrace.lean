import Collatz.Community.Ledger.WalletOrdinaryClock
import Collatz.Community.Ledger.WalletFiniteOrbitTrace
namespace CollatzConjecture.WalletOrdinaryOrbitTrace
open PairedWalk WalletPairedWords Filter Topology
open WalletWholeWindow (T)
open WalletFiniteOrbitTrace (clip eventually_sparse)
noncomputable section
open scoped Classical

theorem time_change (d n : ℕ) :
    collatzStep^[d+shortcutOddCount d n] n=T^[d] n :=by
  induction d generalizing n with
  | zero => simp [shortcutOddCount]
  | succ d ih =>
    rw [Function.iterate_succ_apply,shortcutOddCount]
    by_cases h : Even n
    · have same : collatzStep n=T n :=by simp [T,shortcutStep,collatzStep,h]
      rw [if_pos h,show d+1+(shortcutOddCount d (shortcutStep n)+0)=d+shortcutOddCount d (T n)+1 by dsimp [T];omega,Function.iterate_succ_apply,same]
      exact ih _
    · have odd:=Nat.not_even_iff_odd.mp h
      have ev : Even (3*n+1) :=by obtain ⟨k,eq⟩:=odd;exact ⟨3*k+2,by omega⟩
      have same : collatzStep (collatzStep n)=T n :=by simp [T,shortcutStep,collatzStep,h,ev]
      rw [if_neg h,show d+1+(shortcutOddCount d (shortcutStep n)+1)=d+shortcutOddCount d (T n)+1+1 by dsimp [T];omega,Function.iterate_succ_apply,Function.iterate_succ_apply,same]
      exact ih _

theorem lower (n j : ℕ) : n≤2^j*collatzStep^[j] n :=by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have s : n≤2*collatzStep n :=by
      unfold collatzStep
      split <;> rename_i h
      · obtain ⟨u,e⟩:=h;omega
      · omega
    rw [Function.iterate_succ_apply,pow_succ']
    exact (s.trans (Nat.mul_le_mul_left 2 (ih _))).trans_eq (Nat.mul_assoc ..).symm

private theorem preserves {M d x y : ℕ} (xlarge : 2^d*M<x) (ylarge : 2^d*M<y)
    (join : collatzStep^[d] x=collatzStep^[d] y) (j : ℕ) :
    clip M (collatzStep^[j] x)=clip M (collatzStep^[j] y) :=by
  by_cases fin : d≤j
  · obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le fin
    rw [Nat.add_comm d l,Function.iterate_add_apply,Function.iterate_add_apply,join]
  have high (n : ℕ) (room : 2^d*M<n) : M<collatzStep^[j] n :=by
    by_contra! small
    exact room.not_ge ((lower n j).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) small))
  simp [clip,min_eq_left (show M+1 ≤ _ from high x xlarge),min_eq_left (show M+1 ≤ _ from high y ylarge)]

def root : Arm:=⟨0,1,by decide⟩
def move (i : ℕ) : Arm:=⟨i,1,by decide⟩
def Diff (M i t : ℕ) := ∃ j,clip M (collatzStep^[j] t) ≠ clip M (collatzStep^[j] (t+i))
theorem meeting {i d t : ℕ} (win : t%2^d∈words root (move i) d) :
    ∃ k≤2*d,collatzStep^[k] t=collatzStep^[k] (t+i) :=by
  have all:=(Finset.mem_filter.mp win).2
  have one:=all (t/2^d)
  have two:=all (t/2^d+1)
  rw [Nat.mod_add_div] at one
  rw [Nat.mul_add,Nat.mul_one,←Nat.add_assoc,Nat.mod_add_div] at two
  have same : T^[d] t=T^[d] (t+i) :=by simpa [root,move,val,T,Nat.add_comm i] using one
  have next : T^[d] (t+2^d)=T^[d] (t+i+2^d) :=by simpa [root,move,val,T,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using two
  have count:=WalletOrdinaryClock.counts same next
  let k:=d+shortcutOddCount d t
  have joined : collatzStep^[k] t=collatzStep^[k] (t+i) :=by
    rw [show k=d+shortcutOddCount d t from rfl,time_change,same,count,time_change]
  have kbound : k≤2*d :=by have:=shortcutOddCount_le d t;dsimp [k];omega
  exact ⟨k,kbound,joined⟩

theorem safe {M i d t : ℕ} (bound : 2^(2*d)*M+1≤t)
    (win : t%2^d∈words root (move i) d) : ¬Diff M i t :=by
  rintro ⟨j,diff⟩
  obtain ⟨k,kbound,joined⟩:=meeting win
  have lim :=Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide : 0<2) kbound)
  exact diff (preserves (by omega) (by omega) joined j)

theorem finite_bound (M i d a N : ℕ) : hits (Diff M i) a N ≤
    2^(2*d)*M+1+(2^d-(words root (move i) d).card)*(N/2^d+1) :=by
  classical
  let B:=2^(2*d)*M+1
  let S:=Finset.range (2^d) \ words root (move i) d
  let R:=fun t : ℕ=>t%2^d∈S
  have cap:=residue_cap (E:=R) (Nat.two_pow_pos d) S (fun _ h=>h) a N
  have cut : hits (Diff M i) a N ≤ B+hits R a N :=by
    unfold hits
    have sub : ((Finset.range N).filter fun n=>Diff M i (a+n)) ⊆
        Finset.range B ∪ ((Finset.range N).filter fun n=>R (a+n)) :=by
      intro n hn
      obtain ⟨time,bad⟩:=Finset.mem_filter.mp hn
      by_cases small : a+n<B
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
      · apply Finset.mem_union_right _
        apply Finset.mem_filter.mpr
        exact ⟨time,Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos d)),
          fun win=>safe (by omega) win bad⟩⟩
    convert ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)) using 1 <;> simp [Finset.card_range] <;> congr 2
  have size : S.card=2^d-(words root (move i) d).card :=by
    rw [Finset.card_sdiff_of_subset,Finset.card_range]
    exact Finset.filter_subset _ _
  rw [size] at cap
  exact cut.trans (Nat.add_le_add_left cap B)

theorem shifted (M i : ℕ) : Sparse (fun t=>∃ j,clip M (collatzStep^[j] t) ≠ clip M (collatzStep^[j] (t+i))) :=by
  let p : Arm:=⟨0,1,by decide⟩
  let q : Arm:=⟨i,1,by decide⟩
  have comp : WalletPairedAll.Compatible p q :=⟨0,0,rfl⟩
  apply eventually_sparse
  intro ε ep
  obtain ⟨d,hd⟩:=((compatible_density comp).eventually_const_lt (by linarith : 1-ε<1)).exists
  let S:=Finset.range (2^d) \ words p q d
  refine ⟨2^d,2^(2*d)*M+1,S,by positivity,?_,?_⟩
  · have sub : words p q d ⊆ Finset.range (2^d) :=Finset.filter_subset _ _
    have card:=Finset.card_le_card sub
    rw [Finset.card_range] at card
    unfold S
    rw [Finset.card_sdiff_of_subset sub,Finset.card_range,Nat.cast_sub card]
    push_cast
    rw [fraction,lt_div_iff₀ (by positivity),count] at hd
    linarith
  · rintro t bound ⟨j,diff⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
    intro win
    exact safe bound win ⟨j,diff⟩

theorem window (M L : ℕ) : Sparse (fun t=>∃ i≤L,∃ j,
    clip M (collatzStep^[j] t) ≠ clip M (collatzStep^[j] (t+i))) :=by
  apply (Sparse.finite (Finset.range (L+1)) _ (fun i _=>shifted M i)).subset
  rintro t ⟨i,hi,bad⟩
  exact ⟨i,Finset.mem_range.mpr (by omega),bad⟩

def HitsOneFirst (n j : ℕ) := collatzStep^[j] n=1 ∧ ∀ h<j,collatzStep^[h] n≠1

theorem stopping (L : ℕ) : Sparse (fun t=>∃ i≤L,∃ j,¬(HitsOneFirst t j ↔ HitsOneFirst (t+i) j)) :=by
  apply (window 1 L).subset
  rintro t ⟨i,il,j,diff⟩
  refine ⟨i,il,?_⟩
  by_contra! equal
  have one (h : ℕ) : collatzStep^[h] t=1 ↔ collatzStep^[h] (t+i)=1 :=by
    have obs:=equal h
    dsimp [clip] at obs
    omega
  exact diff (and_congr (one _) (forall_congr' fun h=>forall_congr' fun _=>(one h).not))
#print axioms finite_bound
#print axioms window
#print axioms stopping
end
end CollatzConjecture.WalletOrdinaryOrbitTrace
