import Collatz.Community.Ledger.WalletGermComponents
namespace CollatzConjecture.WalletRationalGerm
open RayComponentCore
open WalletGermComponents (Matches Known)
abbrev Jet := ℤ×ℚ
def T (d : ℤ) (q : Jet) : Jet :=
  if q.1%2=0 then (q.1/2,q.2/2) else ((3*q.1+d)/2,3*q.2/2)
def atQ (d z : ℤ) (k : ℕ) (x : Label) : Jet :=(d*x.1+x.2*z,(x.2:ℚ)/2^k)

theorem advance_at (d z : ℤ) (odd : d%2=1) (k : ℕ) (x : Label) (hs : x.2%2=0) :
    atQ d z k (advance x)=T d (atQ d z k x) :=by
  rcases x with ⟨a,s⟩
  change s%2=0 at hs
  have ss : (s:ℤ)=2*(s/2:ℕ) :=by omega
  have sq : (s:ℚ) = 2*(s/2:ℕ) :=by exact_mod_cast (show s=2*(s/2) by omega)
  change atQ d z k (if s%2=0 then if a%2=0 then (a/2,s/2) else ((3*a+1)/2,3*(s/2)) else (a,s))=_
  rw [if_pos hs]
  by_cases ha : a%2=0
  · rw [if_pos ha]
    have aa : (a:ℤ)=2*(a/2:ℕ) :=by omega
    have val : d*(a:ℤ)+(s:ℤ)*z=2*(d*(a/2:ℕ)+(s/2:ℕ)*z) :=by
      conv_lhs=>rw [aa,ss]
      ring
    simp only [atQ,T,Prod.fst,Prod.snd,val,Int.mul_emod_right,if_pos rfl]
    apply Prod.ext
    · dsimp;omega
    · dsimp;conv_rhs=>rw [sq]
      ring
  · rw [if_neg ha]
    have aa : (a:ℤ)=2*(a/2:ℕ)+1 :=by omega
    have dd : d=2*(d/2)+1 :=by omega
    have mod : (d*(a:ℤ)+(s:ℤ)*z)%2=1 :=by
      have eq:d*(a:ℤ)+(s:ℤ)*z=2*(d*(a/2:ℕ)+(s/2:ℕ)*z+d/2)+1 :=by
        conv_lhs=>rw [aa,ss]
        linear_combination dd
      rw [eq];omega
    have AA : (3*(a:ℤ)+1)=2*((3*a+1)/2:ℕ) :=by omega
    have val : 3*(d*(a:ℤ)+(s:ℤ)*z)+d=2*(d*((3*a+1)/2:ℕ)+3*(s/2:ℕ)*z) :=by
      calc _= d*(3*(a:ℤ)+1)+3*(s:ℤ)*z :=by ring
           _=_ :=by rw [AA];conv_lhs=>rw [ss]
                    ring
    simp only [atQ,T,Prod.fst,Prod.snd,mod,show (1:ℤ)≠0 by decide,if_neg,Nat.cast_mul,Nat.cast_ofNat]
    apply Prod.ext
    · dsimp
      rw [val]
      simp [Int.natCast_ediv,Int.mul_ediv_cancel_left]
    · dsimp;conv_rhs=>rw [sq]
      ring

theorem restrict_at (d z : ℤ) (k r : ℕ) (x : Label) :
    atQ d z (k+1) (restrict r x)=atQ d (d*r+2*z) k x :=by
  apply Prod.ext
  · simp only [atQ,restrict,evalAt,Prod.fst,Prod.snd,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
  · simp only [atQ,restrict,Prod.snd,Nat.cast_mul,Nat.cast_ofNat,pow_succ];field_simp

theorem advance_color {P : Jet→Prop} {d : ℤ} (odd : d%2=1) (inv : ∀ q,P q ↔ P (T d q))
    (z : ℤ) (k : ℕ) (x : Label) : P (atQ d z k (advance x)) ↔ P (atQ d z k x) :=by
  by_cases ev : x.2%2=0
  · rw [advance_at _ _ odd _ _ ev];exact (inv _).symm
  · simp only [advance,ev,ite_false]

theorem child_color {P : Jet→Prop} {d : ℤ} (odd : d%2=1) (inv : ∀ q,P q ↔ P (T d q))
    (z : ℤ) (k r : ℕ) (x : Label) :
    P (atQ d z (k+1) (child r x)) ↔ P (atQ d (d*r+2*z) k x) :=by
  unfold child;rw [advance_color odd inv,restrict_at]

#print axioms advance_at
#print axioms restrict_at
#print axioms child_color
end CollatzConjecture.WalletRationalGerm
