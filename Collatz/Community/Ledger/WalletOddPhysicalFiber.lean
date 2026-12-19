import Collatz.Community.Ledger.WalletPaidDelayedIntervals
namespace CollatzConjecture.WalletOddPhysicalFiber
open WalletPairedWords (Arm val)
open WalletDelayedPrefixes (sub value)
open WalletDelayedIntervals (Scalar offset)
open PairedWalk (hits Win)
noncomputable section
open scoped Classical
theorem unique {p q:Arm} {d r z w:ℕ} (non:¬Win p q d r)
    (first:¬Scalar p q d (r+2^d*z)) (second:¬Scalar p q d (r+2^d*w)):z=w:=by
  by_contra ne
  have v0:val (sub p d r) z=val (sub q d r) z:=by rw [value,value];exact not_ne_iff.mp first
  have v1:val (sub p d r) w=val (sub q d r) w:=by rw [value,value];exact not_ne_iff.mp second
  have both {i j:ℕ} (lt:i<j) (aa:val (sub p d r) i=val (sub q d r) i)
    (bb:val (sub p d r) j=val (sub q d r) j):False:=by
    have shape:j=i+(j-i):=by omega
    have atBoth:val (sub p d r) (i+(j-i))=val (sub q d r) (i+(j-i)):=by rw [←shape];exact bb
    unfold val at aa atBoth
    simp only [Nat.mul_add] at atBoth
    have prod:(sub p d r).slope*(j-i)=(sub q d r).slope*(j-i):=by omega
    have sl:=Nat.eq_of_mul_eq_mul_right (show 0<j-i by omega) prod
    rw [sl] at aa
    have ab:(sub p d r).base=(sub q d r).base:=by omega
    apply non;intro n
    rw [←value,←value];unfold val;rw [sl,ab]
  rcases lt_or_gt_of_ne ne with a|b
  · exact both a v0 v1
  · exact both b v1 v0
theorem phase {M p r h:ℕ} (cop:Nat.Coprime p M) (mp:0<M) (rb:r<p) (hb:h<M):
    ∃v<M,∀k:ℕ,(r+p*k)%M=h ↔ k%M=v:=by
  obtain ⟨t,one,two⟩:=Nat.chineseRemainder cop r h
  have mod1:t%p=r:=by simpa only [Nat.ModEq,Nat.mod_eq_of_lt rb] using one
  have shape:r+p*(t/p)=t:=(congrArg (fun x=>x+p*(t/p)) mod1.symm).trans (Nat.mod_add_div _ _)
  refine ⟨(t/p)%M,Nat.mod_lt _ mp,?_⟩;intro k
  have witness:r+p*(t/p)≡h [MOD M]:=by rw [shape];exact two
  constructor
  · intro eq
    have had:r+p*k≡h [MOD M]:=by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hb] using eq
    exact Nat.ModEq.cancel_left_of_coprime cop.symm (Nat.ModEq.add_left_cancel' r (had.trans witness.symm))
  · intro eq
    have x:k≡t/p [MOD M]:=eq
    have y:=(x.mul_left p).add_left r
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt hb] using y.trans witness
theorem lower_residue {M v:ℕ} (vb:v<M) (E:ℕ→Prop) (char:∀k,k%M=v→E k) (a n:ℕ):n/M≤hits E a n:=by
  obtain ⟨i,ib,eq⟩:=offset vb a
  rw [←Finset.card_range (n/M)]
  apply Finset.card_le_card_of_injOn (fun j:ℕ=>i+M*j)
  · intro j hj;have small:=Finset.mem_range.mp hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_,?_⟩
    · have u:=Nat.mul_le_mul_left M (show j+1≤n/M by omega)
      have w:=Nat.mul_div_le n M
      change i+M*j<n
      rw [Nat.mul_add,Nat.mul_one] at u;omega
    · apply char
      change (a+(i+M*j))%M=v
      rw [←Nat.add_assoc,Nat.add_mul_mod_self_left,eq]
  · intro j _ k _ eq;exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel eq)
theorem fiber {p q:Arm} {d r M h:ℕ} (non:¬Win p q d r) (rb:r<2^d)
    (mp:0<M) (hb:h<M) (cop:Nat.Coprime (2^d) M) (a n:ℕ):
    let E:=fun k=>(r+2^d*k)%M=h ∧ Scalar p q d (r+2^d*k)
    n/M≤hits E a n+1 ∧ hits E a n≤n/M+1:=by
  obtain ⟨v,vb,trans⟩:=phase cop mp rb hb
  let F (k:ℕ):Prop:=k%M=v
  let D (k:ℕ):Prop:=Scalar p q d (r+2^d*k)
  let G:=((Finset.range n).filter fun i=>F (a+i))
  have ident:G.card=hits F a n:=by
    unfold G hits;congr 1;ext i;simp
  have ge:n/M≤G.card:=ident ▸ lower_residue vb F (fun _ h=>h) a n
  have up:G.card≤n/M+1:=by
    have k:=PairedWalk.residue_cap (E:=F) mp {v} (fun k f=>by simpa using f) a n
    rw [ident];simpa only [Finset.card_singleton,Nat.one_mul] using k
  let yes:=G.filter fun i=>D (a+i)
  let no:=G.filter fun i=>¬D (a+i)
  have small:no.card≤1:=by
    apply Finset.card_le_one.mpr
    intro i mi j mj
    have eq:=unique non (Finset.mem_filter.mp mi).2 (Finset.mem_filter.mp mj).2
    exact Nat.add_left_cancel eq
  have sum:yes.card+no.card=G.card:=Finset.card_filter_add_card_filter_not _
  have swap:hits (fun k=>(r+2^d*k)%M=h ∧ Scalar p q d (r+2^d*k)) a n=yes.card:=by
    unfold hits yes G F D
    congr 1;ext i;simp only [Finset.mem_filter,trans];tauto
  dsimp only
  rw [swap]
  omega
#print axioms fiber
end
end CollatzConjecture.WalletOddPhysicalFiber
