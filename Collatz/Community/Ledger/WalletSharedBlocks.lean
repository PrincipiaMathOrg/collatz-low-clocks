import Collatz.Community.Ledger.WalletGateSynthesis
import Collatz.Community.Ledger.WalletPrimitiveSlope

namespace CollatzConjecture.WalletCommonWindow
local notation "T" => shortcutStep
def ray (A u p l t:ℕ) := A+2^u*(3^p*l)*t
def Hit (A B u p q l h t:ℕ) := T^[h+u] (ray A u p l t)=T^[h] (ray B 0 q l t)
theorem refine_one (A B u p q l b d:ℕ) (odd:Odd l) :
    ∃ k r h,∀ t,Hit A B u p q l h (b+2^d*(r+2^k*t)) :=by
  obtain ⟨k,r,_,ok⟩:=WalletFixedProfiles.cylinder (ray A u p l b) (ray B 0 q l b) (u+d) d p q l odd
  refine ⟨k,r,k+d,?_⟩
  intro t
  unfold Hit
  have wx : ray A u p l (b+2^d*(r+2^k*t))=
      ray A u p l b+2^(u+d)*(3^p*l)*(r+2^k*t):=by unfold ray;rw [pow_add];ring
  have wy : ray B 0 q l (b+2^d*(r+2^k*t))=
      ray B 0 q l b+2^d*(3^q*l)*(r+2^k*t):=by unfold ray;simp only [pow_zero,one_mul];ring
  rw [wx,wy,show k+d+u=k+(u+d) by omega];exact ok t

theorem bank {ι:Type*} (F:Finset ι) (A B u p q:ι→ℕ) (l:ℕ) (odd:Odd l) :
   ∃ b d,∀ i∈F,∃ h,∀ t,Hit (A i) (B i) (u i) (p i) (q i) l h (b+2^d*t) :=by
  classical
  induction F using Finset.induction_on with
  | empty=>exact ⟨0,0,by simp⟩
  | @insert i S _ ih=>
    obtain ⟨b,d,old⟩:=ih
    obtain ⟨k,r,h,new⟩:=refine_one (A i) (B i) (u i) (p i) (q i) l b d odd
    refine ⟨b+2^d*r,d+k,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|mem
    · refine ⟨h,fun t=>?_⟩
      convert new t using 1 <;> rw [pow_add] <;> ring
    · obtain ⟨hh,ok⟩:=old j mem
      refine ⟨hh,fun t=>?_⟩
      convert ok (r+2^k*t) using 1 <;> rw [pow_add] <;> ring

theorem later {A B u p q l h t:ℕ} (hit:Hit A B u p q l h t) (j:ℕ) :
    Hit A B u p q l (j+h) t :=by
  unfold Hit at *
  simpa only [Nat.add_assoc,Function.iterate_add_apply] using congrArg (T^[j]) hit

theorem common {ι:Type*} (F:Finset ι) (A B u p q:ι→ℕ) (l:ℕ) (odd:Odd l) :
    ∃ b d H,∀ i∈F,∀ t,Hit (A i) (B i) (u i) (p i) (q i) l H (b+2^d*t) :=by
  classical
  obtain ⟨b,d,ok⟩:=bank F A B u p q l odd
  let h (i:ι):ℕ:=if mem:i∈F then (ok i mem).choose else 0
  let H:=F.sup h
  refine ⟨b,d,H,?_⟩
  intro i mem t
  have e:Hit (A i) (B i) (u i) (p i) (q i) l (h i) (b+2^d*t):=by
    simpa only [h,dif_pos mem] using (ok i mem).choose_spec t
  have le:h i≤H:=Finset.le_sup mem
  simpa only [Nat.sub_add_cancel le] using later e (H-h i)
#print axioms common
end CollatzConjecture.WalletCommonWindow

namespace CollatzConjecture.WalletSharedGate
open WalletCommonWindow (ray Hit)
open WalletDenseTritUpper (C)
local notation "T" => shortcutStep
theorem upper {A:ℕ} (ap:0<A) (u p l t:ℕ) :
    9*ray A u p l t-1=ray (9*A-1) u (p+2) l t :=by
  unfold ray
  rw [Nat.mul_add,pow_add]
  have z:9*A-1+1=9*A:=by omega
  have e:9*A+9*(2^u*(3^p*l)*t)=(9*A-1+2^u*(3^p*3^2*l)*t)+1:=by
    calc
      _=(9*A-1+1)+9*(2^u*(3^p*l)*t):=by rw [z]
      _=_:=by ring
  omega
theorem consensus {ι:Type*} (F:Finset ι) (A u p:ι→ℕ) (l:ℕ) (odd:Odd l)
    (pos:∀ i∈F,0<A i):
    ∃ b d H,∀ i∈F,∀ t,let w:=b+2^d*t
       T^[H+u i] (ray (A i) (u i) (p i) l w)=T^[H] (1+l*w) ∧
       T^[H+u i] (9*ray (A i) (u i) (p i) l w-1)=T^[H] (9*(1+l*w)-1) :=by
  classical
  let Xa (ib:ι×Bool):=if ib.2 then 9*A ib.1-1 else A ib.1
  let Ya (ib:ι×Bool):ℕ:=if ib.2 then 8 else 1
  let xp (ib:ι×Bool):=if ib.2 then p ib.1+2 else p ib.1
  let yp (ib:ι×Bool):ℕ:=if ib.2 then 2 else 0
  obtain ⟨b,d,H,ok⟩:=WalletCommonWindow.common (F×ˢ(Finset.univ:Finset Bool)) Xa Ya (fun ib=>u ib.1) xp yp l odd
  refine ⟨b,d,H,?_⟩
  intro i hi t
  have low:=ok (i,false) (by simp [hi]) t
  have high:=ok (i,true) (by simp [hi]) t
  have base (w:ℕ) : ray 1 0 0 l w=1+l*w:=by simp [ray]
  have up (w:ℕ) : ray 8 0 2 l w=9*(1+l*w)-1:=by
    simpa only [base] using (upper (by decide:0<1) 0 0 l w).symm
  refine ⟨?_,?_⟩
  · simpa [Hit,Xa,Ya,xp,yp,base] using low
  · simpa [Hit,Xa,Ya,xp,yp,←upper (pos i hi),up] using high

theorem menu {ι:Type*} (F:Finset ι) (A u p:ι→ℕ) (l g:ℕ) (odd:Odd l)
    (pos:∀ i∈F,0<A i) :
    ∃ b d K J e v,0<d ∧ ∀ i∈F,∀ t,
    let O:=ray (A i) (u i) (p i) l (b+d*t)
    let n:=e+v*t
    2^g*C n<O ∧ T^[K+u i] O=T^[J] (C n) ∧ T^[K+u i] (9*O-1)=T^[J] (9*C n-1) :=by
  obtain ⟨b,d,H,ok⟩:=consensus F A u p l odd pos
  have lp:0<l:=by obtain ⟨w,hw⟩:=odd;omega
  obtain ⟨c,f,k,z,e,v,fp,field⟩:=WalletAffineGateMenu.freeze (1+l*b) (l*2^d) g (by omega) (by positivity)
  refine ⟨b+2^d*c,2^d*f,H+k,H+k+z,e,v,by positivity,?_⟩
  intro i hi t
  let w:=b+2^d*(c+f*t)
  have rep:b+2^d*c+2^d*f*t=w:=by dsimp [w];ring
  have anc:1+l*b+l*2^d*(c+f*t)=1+l*w:=by dsimp [w];ring
  obtain ⟨cut,lower,upperA⟩:=field t
  rw [anc] at cut lower upperA
  obtain ⟨x,y⟩:=ok i hi (c+f*t)
  change T^[H+u i] (ray (A i) (u i) (p i) l w)=T^[H] (1+l*w) at x
  change T^[H+u i] (9*ray (A i) (u i) (p i) l w-1)=T^[H] (9*(1+l*w)-1) at y
  have cheap:1+l*w≤ray (A i) (u i) (p i) l w:=by
    have part:l≤2^(u i)*(3^(p i)*l):=
      (Nat.le_mul_of_pos_left _ (by positivity:0<3^(p i))).trans (Nat.le_mul_of_pos_left _ (by positivity:0<2^(u i)))
    exact Nat.add_le_add (pos i hi) (Nat.mul_le_mul_right w part)
  change _ < ray _ _ _ _ _ ∧ _ ∧ _
  rw [rep]
  refine ⟨cut.trans_le cheap,?_,?_⟩
  · rw [show H+k+u i=k+(H+u i) by omega,Function.iterate_add_apply,x,←Function.iterate_add_apply,
        Nat.add_comm k H,Function.iterate_add_apply,lower,←Function.iterate_add_apply,Nat.add_assoc]
  · rw [show H+k+u i=k+(H+u i) by omega,Function.iterate_add_apply,y,←Function.iterate_add_apply,
        Nat.add_comm k H,Function.iterate_add_apply,upperA,←Function.iterate_add_apply,Nat.add_assoc]
#print axioms menu
end CollatzConjecture.WalletSharedGate

namespace CollatzConjecture.WalletGateBlocks
open Row314CommonRank (Paid parent)
open WalletDenseTritUpper (C)
open WalletCommonWindow (ray)
local notation "T" => shortcutStep
theorem real_bank {ι:Type*} (F:Finset ι) (h u p:ι→ℕ) (l g:ℕ) (odd:Odd l)
    (fee:ℕ→ℕ) (stock:∀ n,fee (C n)=C n) (face:∀ x,x≤fee x) :
    ∃ b d K J e v,0<d ∧ ∀ i∈F,∀ t,
    let x:=ray (h i) (u i) (p i) l (b+d*t)
    let n:=e+v*t
    2^g*fee (C n)<fee (parent x) ∧ T^[K+u i] (parent x)=T^[J] (C n) ∧
        T^[K+u i] (9*parent x-1)=T^[J] (9*C n-1) ∧ Paid fee x :=by
  obtain ⟨b,d,K,J,e,v,dp,bank⟩:=WalletSharedGate.menu F (fun i=>parent (h i))
    (fun i=>u i+5) (fun i=>p i+2) l g odd (fun i _=>by unfold parent;omega)
  refine ⟨b,d,K+5,J,e,v,dp,?_⟩
  intro i hi t
  let w:=b+d*t
  let x:=ray (h i) (u i) (p i) l w
  let n:=e+v*t
  have physical:ray (parent (h i)) (u i+5) (p i+2) l w=parent x:=by
    unfold x ray parent;rw [pow_add,pow_add];ring
  obtain ⟨cash,lower,upper⟩:=bank i hi t
  change 2^g*C n<ray _ _ _ _ w at cash
  change T^[K+(u i+5)] (ray _ _ _ _ w)=_ at lower
  change T^[K+(u i+5)] (9*ray _ _ _ _ w-1)=_ at upper
  rw [physical] at cash lower upper
  rw [show K+(u i+5)=K+5+u i by omega] at lower upper
  have money:2^g*fee (C n)<fee (parent x):=by rw [stock];exact cash.trans_le (face _)
  refine ⟨money,lower,upper,?_⟩
  have np:0<C n:=by unfold C;omega
  have mark:C n%9=1:=by unfold C;omega
  have price:fee (C n)<fee (parent x):=(Nat.le_mul_of_pos_left _ (by positivity:0<2^g)).trans_lt money
  exact Or.inr (Or.inr (Or.inl ⟨C n,np,mark,price,⟨_,_,lower⟩,⟨_,_,upper⟩⟩))

theorem blocks (N g:ℕ) (fee:ℕ→ℕ) (stock:∀ n,fee (C n)=C n) (face:∀ x,x≤fee x) :
    ∃ b d K J e v,0<d ∧ ∀ i<N,∀ t,
      let x:=b+d*t+i
      let n:=e+v*t
      2^g*fee (C n)<fee (parent x) ∧ T^[K] (parent x)=T^[J] (C n) ∧
          T^[K] (9*parent x-1)=T^[J] (9*C n-1) ∧ Paid fee x :=by
  obtain ⟨b,d,K,J,e,v,dp,ok⟩:=real_bank (Finset.range N) id (fun _=>0) (fun _=>0) 1 g (by decide) fee stock face
  refine ⟨b,d,K,J,e,v,dp,?_⟩
  intro i hi t
  simpa [ray,Nat.add_comm i] using ok i (Finset.mem_range.mpr hi) t
#print axioms real_bank
#print axioms blocks
end CollatzConjecture.WalletGateBlocks

namespace CollatzConjecture.WalletGateInvariant
open WalletPrimitiveSlope (primitive)
local notation "T" => shortcutStep
private theorem pure (a b:ℕ) : primitive (2^a*3^b)=1 :=
   (WalletPrimitiveSlope.smooth _).mpr ⟨a,b,rfl⟩
theorem slope {A B S V i j:ℕ} (eq:∀ t,T^[i] (A+S*t)=T^[j] (B+V*t)) :
    ∃ h k, 2^j*3^h*S=2^i*3^k*V :=by
  have z:=eq 0
  simp only [Nat.mul_zero,Nat.add_zero] at z
  have f:=eq (2^(i+j))
  have x:S*2^(i+j)=2^i*(2^j*S):=by rw [pow_add];ring
  have y:V*2^(i+j)=2^j*(2^i*V):=by rw [pow_add];ring
  rw [x,y,shortcutIterate_add_pow,shortcutIterate_add_pow,z] at f
  have c:=Nat.add_left_cancel f
  rw [shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow] at c
  exact ⟨_,_,by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using c⟩
theorem necessary {A B S V i j:ℕ} (eq:∀ t,T^[i] (A+S*t)=T^[j] (B+V*t)) :
    primitive S=primitive V :=by
  obtain ⟨h,k,cut⟩:=slope eq
  have:=congrArg primitive cut
  simpa only [WalletPrimitiveSlope.mul,(show primitive (2^j)=1 by simpa using pure j 0),
      (show primitive (3^h)=1 by simpa using pure 0 h),(show primitive (2^i)=1 by simpa using pure i 0),
      (show primitive (3^k)=1 by simpa using pure 0 k),one_mul] using this
theorem common_restriction {A B C S V W b d i j k m:ℕ} (dp:0<d)
    (x:∀ t,T^[i] (A+S*(b+d*t))=T^[j] (C+W*t))
    (y:∀ t,T^[k] (B+V*(b+d*t))=T^[m] (C+W*t)) : primitive S=primitive V :=by
  have eq : primitive (S*d)=primitive (V*d):=
      (necessary (A:=A+S*b) (S:=S*d) (B:=C) (V:=W) (i:=i) (j:=j) (fun t=>by simpa [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using x t)).trans
      (necessary (A:=B+V*b) (S:=V*d) (B:=C) (V:=W) (i:=k) (j:=m) (fun t=>by simpa [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using y t)).symm
  rw [WalletPrimitiveSlope.mul,WalletPrimitiveSlope.mul] at eq
  obtain ⟨a,c,rec⟩:=WalletPrimitiveSlope.restore d
  have pos:0<primitive d:=by by_contra! h;rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at rec;omega
  exact Nat.eq_of_mul_eq_mul_right pos eq
#print axioms common_restriction
end CollatzConjecture.WalletGateInvariant
