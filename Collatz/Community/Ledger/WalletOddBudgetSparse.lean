import Collatz.Community.Ledger.PairedWalkDensity
import Collatz.Community.Ledger.WalletWholeWindow
namespace CollatzConjecture.WalletOddBudgetSparse
open PairedWalk (Sparse hits)
open WalletWholeWindow (T)
noncomputable section
open scoped Classical

def Back (S : ℕ→Prop) (Q : ℕ→ℕ) (n : ℕ) := ∃ d,S (T^[d] n) ∧ shortcutOddCount d n≤Q n
def Dilate (S : ℕ→Prop) (n : ℕ) := ∃ k y,S y ∧ n=2^k*y
def Prev (S : ℕ→Prop) (n : ℕ) := ∃ y,n=2*y+1 ∧ S (3*y+2)
def Layer (S : ℕ→Prop) : ℕ→ℕ→Prop
  | 0 => Dilate S
  | k+1 => Dilate (fun n=>S n ∨ Prev (Layer S k) n)

theorem sparse_preimage {S : ℕ→Prop} (thin : Sparse S) (a p : ℕ) (pp : 0<p) :
    Sparse (fun i=>S (a+p*i)) :=by
  intro ε ep
  have pr : (0:ℝ)<p :=by exact_mod_cast pp
  obtain ⟨M,c⟩:=thin (ε/p) (div_pos ep pr)
  refine ⟨M,?_⟩
  intro N big t
  have inject : hits (fun i=>S (a+p*i)) t N≤hits S (a+p*t) (p*N) :=by
    apply Finset.card_le_card_of_injOn (fun i=>p*i)
    · intro i hi
      obtain ⟨before,h⟩:=Finset.mem_filter.mp hi
      have ip:=Finset.mem_range.mp before
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left ip pp),?_⟩
      simpa [Nat.mul_add,Nat.add_assoc] using h
    · intro i _ j _ eq;exact Nat.eq_of_mul_eq_mul_left pp eq
  have bounded:=c (p*N) (big.trans (Nat.le_mul_of_pos_left _ pp)) (a+p*t)
  have z : (hits (fun i=>S (a+p*i)) t N:ℝ)≤(hits S (a+p*t) (p*N):ℝ) :=by exact_mod_cast inject
  apply z.trans
  convert bounded using 1 <;> push_cast <;> field_simp

private theorem sum_hits {S P Q : ℕ→Prop} (cover :∀ n,S n→P n ∨ Q n) (a N : ℕ) :
    hits S a N≤hits P a N+hits Q a N :=by
  classical
  unfold hits
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro i hi
  obtain ⟨range,s⟩:=Finset.mem_filter.mp hi
  rcases cover _ s with p|q
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨range,p⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨range,q⟩)

theorem sparse_dilate {S : ℕ→Prop} (thin : Sparse S) : Sparse (Dilate S) :=by
  classical
  intro ε ep
  obtain ⟨K,kb⟩:=exists_nat_ge (4/ε)
  let m:=2^K
  have mp : 0 < m :=Nat.two_pow_pos _
  have capacity : 4≤(m:ℝ)*ε :=(div_le_iff₀ ep).mp
    (kb.trans (by exact_mod_cast (show K ≤ m from Nat.lt_two_pow_self.le)))
  let E:=fun n=>∃ k∈Finset.range K,∃ y,S y ∧ n=0+2^k*y
  have early : Sparse E :=PairedWalk.Sparse.finite (Finset.range K) _
    (fun k _=>thin.affine_image 0 (2^k) (Nat.two_pow_pos k))
  obtain ⟨B,eb⟩:=early (ε/2) (by positivity)
  refine ⟨max B m,?_⟩
  intro N big a
  have cover (n) (dn : Dilate S n) : E n ∨ m∣n :=by
    obtain ⟨k,v,h,rfl⟩:=dn
    by_cases before : k<K
    · exact Or.inl ⟨k,Finset.mem_range.mpr before,v,h,by simp⟩
    · exact Or.inr (dvd_mul_of_dvd_left (pow_dvd_pow 2 (show K≤k by omega)) _)
  have total:=sum_hits cover a N
  have late:=PairedWalk.residue_cap (E:=fun v=>m∣v) mp {0} (fun x xdiv=>by
    simpa only [Finset.mem_singleton] using Nat.mod_eq_zero_of_dvd xdiv) a N
  simp only [Finset.card_singleton,one_mul] at late
  have z : (hits (Dilate S) a N:ℝ) ≤ (hits E a N:ℝ)+((N/m:ℕ)+1:ℝ) :=by
    exact_mod_cast total.trans (Nat.add_le_add_left late _)
  have room : (m:ℝ)*((N/m:ℕ)+1:ℝ) ≤ 2*N :=by
    exact_mod_cast (show m*(N/m+1)≤2*N by rw [mul_add,mul_one];have:=Nat.mul_div_le N m;omega)
  have pos : (0:ℝ)≤(N/m:ℕ)+1 :=by positivity
  have late' : ((N/m:ℕ)+1:ℝ)≤ε/2*N :=by
    nlinarith only [mul_le_mul_of_nonneg_right capacity pos,mul_le_mul_of_nonneg_left room ep.le]
  linarith [eb N (by omega) a]

theorem layer_sparse {S : ℕ→Prop} (thin : Sparse S) (q : ℕ) : Sparse (Layer S q) :=by
  induction q with
  | zero => exact sparse_dilate thin
  | succ q ih =>
    apply sparse_dilate (thin.union ?_)
    have sub:=(sparse_preimage ih 2 3 (by decide)).affine_image 1 2 (by decide)
    apply sub.subset
    rintro n ⟨y,rfl,hit⟩
    exact ⟨y,by simpa [Nat.add_comm 2] using hit,by omega⟩

private theorem zero {S : ℕ→Prop} {n : ℕ} (s : S n) : Dilate S n :=⟨0,n,s,by simp⟩
private theorem twice {S : ℕ→Prop} {n : ℕ} (s : Dilate S n) : Dilate S (2*n) :=by
  obtain ⟨k,y,s,rfl⟩:=s
  exact ⟨k+1,y,s,by rw [pow_succ',Nat.mul_assoc]⟩

theorem bounded {S : ℕ→Prop} (d q n : ℕ) (hit : S (T^[d] n)) (afford : shortcutOddCount d n≤q) :
    Layer S q n :=by
  induction d generalizing q n with
  | zero =>
    change S n at hit
    cases q with
    | zero => exact zero hit
    | succ q => exact zero (Or.inl hit)
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hit
    rw [shortcutOddCount] at afford
    by_cases h : Even n
    · rw [if_pos h,Nat.add_zero] at afford
      have atnext:=ih q (T n) hit afford
      have eq : n=2*T n :=by obtain ⟨v,eq⟩:=h;rw [T,shortcutStep,if_pos (show Even n from ⟨v,eq⟩)];omega
      rw [eq]
      cases q <;> exact twice atnext
    rw [if_neg h] at afford
    cases q with
    | zero => omega
    | succ q =>
      obtain ⟨y,eq⟩:=Nat.not_even_iff_odd.mp h
      have step : T n=3*y+2 :=by rw [T,shortcutStep,if_neg h];omega
      have child:=ih q (T n) hit (by dsimp [T];omega)
      exact zero (Or.inr ⟨y,eq,step ▸ child⟩)

theorem fixed {S : ℕ→Prop} (thin : Sparse S) (q : ℕ) : Sparse (Back S (fun _=>q)) :=by
  apply (layer_sparse thin q).subset
  rintro n ⟨d,h,b⟩
  exact bounded d q n h b
#print axioms fixed
#print axioms sparse_dilate
end
end CollatzConjecture.WalletOddBudgetSparse
