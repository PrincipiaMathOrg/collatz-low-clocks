import Collatz.Community.Ledger.WalletUnitDonorArithmetic
namespace CollatzConjecture.WalletUnitDonorCone
open WalletUnitDonorArithmetic
local notation "T" => shortcutStep

private theorem scaled (x h a j t : ℕ) (hit : T^[h] x=1) :
    T^[h] (x+2^(h+a+3+2*j)*t) = 1+4^j*(8*((2^a*3^(shortcutOddCount h x))*t)) :=by
  have mul : 2^(h+a+3+2*j)*t=2^h*(2^a*8*4^j*t) :=by
    rw [pow_add,pow_add,pow_add,pow_mul];ring
  rw [mul,shortcutIterate_add_pow,hit,shortcutSlope_eq_three_pow];ring

private theorem priced (C N j A : ℕ) (cr : C*(2+8*N)<2^A) (large : 2^A*3^j≤4^j)
    (t k : ℕ) (tp : 0<t) (limit : k≤N) :
    C*((1+8*(3^j*t*k))+1)<4^j*t :=by
  have p : 1≤3^j*t :=Nat.succ_le_of_lt (Nat.mul_pos (by positivity) tp)
  have strictly :=Nat.mul_lt_mul_of_pos_right cr (Nat.mul_pos (by positivity : 0<3^j) tp)
  have paid :=Nat.mul_le_mul_right t large
  calc C*((1+8*(3^j*t*k))+1) ≤ C*((2+8*N)*(3^j*t)) :=by
         apply Nat.mul_le_mul_left
         have v:=Nat.mul_le_mul_left (3^j*t) limit
         nlinarith [v,p]
       _ < 2^A*3^j*t :=by simpa only [Nat.mul_assoc] using strictly
       _ ≤ _ :=paid

private theorem enough (A j : ℕ) (fit : 3*A≤j) : 2^A*3^j≤4^j :=by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le fit
  have base:=Nat.pow_le_pow_left (show 2*3^3≤4^3 by decide) A
  rw [Nat.mul_pow] at base
  rw [pow_add,pow_add,pow_mul,pow_mul,←Nat.mul_assoc]
  exact Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide) _)

private theorem next_pow (n : ℕ) : n<2^(n.log2+1) :=by
  by_cases zero : n=0
  · subst n;decide
  · exact (Nat.log2_lt zero).mp (by omega)

def depthOf (b h k C depth : ℕ) : ℕ :=
  let H:=max h k
  let U:=2^(H-h)*3^(shortcutOddCount h b)
  let V:=2^(H-k)*3^(shortcutOddCount k (9*b-1)+2)
  let N:=2*(U+V)
  let A:=(C*(2+8*N)).log2+1
  H+3+2*max (3*A+2) (max depth (b.log2+1))

theorem quantified (b h k : ℕ) (bp : 0<b) (lo : T^[h] b=1) (hi : T^[k] (9*b-1)=1)
    (C depth : ℕ) : ∃ M j N,M=depthOf b h k C depth ∧ depth≤M ∧ b<2^M ∧ 2≤j ∧
    (∀ t k,0<t → k≤N → C*((1+8*(3^j*t*k))+1)<b+2^M*t) ∧
    ∀ t {P : ℕ→Prop},(∀ n,P n↔P (T n)) →
      (∀ k,k≤N→Q P (1+8*(3^j*t*k))) → Q P (b+2^M*t) :=by
  let H:=max h k
  let a:=H-h
  let c:=H-k
  let p:=shortcutOddCount h b
  let q:=shortcutOddCount k (9*b-1)
  let U:=2^a*3^p
  let V:=2^c*3^(q+2)
  let N:=2*(U+V)
  let A:=(C*(2+8*N)).log2+1
  let j:=max (3*A+2) (max depth (b.log2+1))
  let M:=H+3+2*j
  have hl : h+a=H :=by dsimp [H,a];omega
  have hu : k+c=H :=by dsimp [H,c];omega
  have price :=priced C N j A (next_pow _) (enough _ _ (by dsimp only [j];omega))
  refine ⟨M,j,N,rfl,by dsimp only [j,M];omega,?_,by dsimp only [j];omega,?_,?_⟩
  · exact (next_pow b).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp only [M,j];omega))
  · intro t v tp bound
    have small : 4^j≤2^M :=by
      calc 4^j=2^(2*j) :=(pow_mul (2:ℕ) 2 j).symm
           _ ≤ _ :=Nat.pow_le_pow_right (by decide) (by dsimp only [M];omega)
    exact (price t v tp bound).trans_le ((Nat.mul_le_mul_right t small).trans (Nat.le_add_left ..))
  · intro t P inv fund
    have left:=scaled b h a j t lo
    have right:=scaled (9*b-1) k c j (9*t) hi
    rw [hl] at left
    rw [hu] at right
    have upper : 9*(b+2^M*t)-1=(9*b-1)+2^M*(9*t) :=by
      have bpos : 0<9*b :=by omega
      rw [Nat.mul_add,Nat.mul_left_comm];omega
    have re : 1+4^j*(8*((2^c*3^q)*(9*t)))=1+4^j*(8*(V*t)) :=by
      dsimp only [V];rw [pow_add];ring
    change T^[k] ((9*b-1)+2^M*(9*t))=1+4^j*(8*((2^c*3^q)*(9*t))) at right
    rw [re] at right
    change T^[h] (b+2^M*t)=1+4^j*(8*(U*t)) at left
    have reduce (a p : ℕ) (fit : 2*(2^a*3^p)≤N) :
        Label P (4^j*(8*((2^a*3^p)*t))) ↔ Label P (8*(3^j*t)) :=by
      apply (shrink inv _ j).trans
      have al:=collapse inv (3^j*t) a p (fun v hv=>fund v (hv.trans fit))
      convert al using 1 <;> congr 1 <;> ring
    have l:=reduce a p (by change 2*U≤2*(U+V);omega)
    have r:=reduce c (q+2) (by change 2*V≤2*(U+V);omega)
    have lhs:=walk inv h (b+2^M*t)
    have rhs:=walk inv k (9*(b+2^M*t)-1)
    rw [left] at lhs
    rw [upper,right,←upper] at rhs
    exact lhs.trans (l.trans (r.symm.trans rhs.symm))

theorem cone (b h k : ℕ) (bp : 0<b) (lo : T^[h] b=1) (hi : T^[k] (9*b-1)=1)
    (C depth : ℕ) : ∃ M j N,depth≤M ∧ b<2^M ∧ 2≤j ∧
    (∀ t k,0<t → k≤N → C*((1+8*(3^j*t*k))+1)<b+2^M*t) ∧
    ∀ t {P : ℕ→Prop},(∀ n,P n↔P (T n)) →
      (∀ k,k≤N→Q P (1+8*(3^j*t*k))) → Q P (b+2^M*t) :=by
  obtain ⟨M,j,N,_,data⟩:=quantified b h k bp lo hi C depth
  exact ⟨M,j,N,data⟩

#print axioms quantified
#print axioms cone
end CollatzConjecture.WalletUnitDonorCone
