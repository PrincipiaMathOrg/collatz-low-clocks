import Collatz.Community.Ledger.WalletDenseTritDynamics
import Collatz.Community.Ledger.PairedWalkDensity
import Collatz.Community.Ledger.Row314CommonRank

namespace CollatzConjecture.WalletZerothLowerDensity
open WalletPairedWords (val)
open PairedWalk (armAfter after_val Sparse)
local notation "T" => shortcutStep
theorem fixed_delay {E:ℕ→Prop} (a b i j p q s:ℕ) (odd:Odd s)
    (avoid:∀ t,E t → ∀ k:ℕ,T^[k+i] (a+2^i*(3^p*s)*t)≠T^[k+j] (b+2^j*(3^q*s)*t)) :
    Sparse E :=by
  have op:Odd (3^p*s):=((by decide:Odd (3:ℕ)).pow).mul odd
  have oq:Odd (3^q*s):=((by decide:Odd (3:ℕ)).pow).mul odd
  let A:=armAfter i a _ op
  let B:=armAfter j b _ oq
  have comp:WalletPairedAll.Compatible A B:=by
    refine ⟨shortcutOddCount j b+q,shortcutOddCount i a+p,?_⟩
    dsimp [A,B,armAfter];simp only [pow_add];ring
  apply PairedWalk.sparse_of_compatible comp
  intro t ht k eq
  have left:=after_val i a _ op t
  have right:=after_val j b _ oq t
  change T^[k] (val (armAfter i a _ op) t)=T^[k] (val (armAfter j b _ oq) t) at eq
  rw [left,right,←Function.iterate_add_apply,←Function.iterate_add_apply] at eq
  exact avoid t ht k eq

theorem ordinary {E:ℕ→Prop} (a b i j p q s:ℕ) (odd:Odd s)
    (avoid:∀ t,E t → ∀ h k:ℕ,T^[h] (a+2^i*(3^p*s)*t)≠T^[k] (b+2^j*(3^q*s)*t)) :
    Sparse E := fixed_delay a b i j p q s odd (fun t ht k=>avoid t ht (k+i) (k+j))

theorem simultaneous {x y a b i j u v k:ℕ}
    (lo:T^[k+i] x=T^[k+j] y) (hi:T^[u] a=T^[v] b) (aligned:u+j=v+i) :
    ∃ h, u≤h+i ∧ T^[h+i] x=T^[h+j] y ∧ T^[h+i] a=T^[h+j] b :=by
  let h:=k+u
  have grow:=congrArg (T^[u]) lo
  have graft:=congrArg (T^[k+i]) hi
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply] at grow graft
  exact ⟨h,by dsimp [h];omega,
    (by simpa only [h,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using grow),
    (by convert graft using 1 <;> congr 1 <;> dsimp [h] <;> omega)⟩

theorem payment {E:ℕ→Prop} (a b i j p q s:ℕ) (odd:Odd s) (W:ℕ→ℕ) (key:ℕ→ℕ)
    (addr:∀ t,Row314CommonRank.parent (key t)=a+2^i*(3^p*s)*t)
    (pos:∀ t,0<b+2^j*(3^q*s)*t)
    (row:∀ t,(b+2^j*(3^q*s)*t)%9=1)
    (cash:∀ t,W (b+2^j*(3^q*s)*t)<W (Row314CommonRank.parent (key t)))
    (upper:∀ t,Row314SmallerTransfers.Meets (9*Row314CommonRank.parent (key t)-1) (9*(b+2^j*(3^q*s)*t)-1))
    (unpaid:∀ t,E t → ¬Row314CommonRank.Paid W (key t)) : Sparse E :=by
  apply ordinary a b i j p q s odd
  intro t ht h k lo
  apply unpaid t ht
  refine Or.inr (Or.inr (Or.inl ⟨b+2^j*(3^q*s)*t,pos t,row t,cash t,?_,upper t⟩))
  rw [addr];exact ⟨h,k,lo⟩
#print axioms fixed_delay
#print axioms simultaneous
#print axioms ordinary
#print axioms payment
end CollatzConjecture.WalletZerothLowerDensity

namespace CollatzConjecture.WalletDenseTritVector
open WalletDenseTritTransport (vStep uStep vOddStep nStep)
open WalletDenseTritUpper (C)
open WalletWholeCalledExit (Y O B)
open PairedWalk (Sparse)
local notation "T" => shortcutStep
def Joined (v n t gap:ℕ) :=∃ h≥465+t,T^[h] (O v)=T^[h+gap] (C n) ∧
    T^[h] (9*O v-1)=T^[h+gap] (9*C n-1)
theorem sparse {a m k t v U V n s:ℕ}
    (grade:m=2*a+256) (offset:k=239+t) (phase:m=s+131)
    (pos:0<V) (head:Y v+112=2^199*U) (shell:3^130*U=5+2^(k+1)*V)
    (line:3^(m+15)*C n+11650842*3^m=2^(20+m)*(2^a*(2^k*V-1)+1)) (bits:ℕ) :
    Sparse (fun x=>¬Joined (v+vStep k bits s*x) (n+nStep a m k bits*x) t (a+m-206)) :=by
  let i:=200+k+bits+26
  let j:=a+m+k+bits+20
  apply WalletZerothLowerDensity.fixed_delay (O v) (C n) i j (s+7) 10 1 (by decide)
  intro x blocked l equal
  dsimp only [i,j] at equal
  simp only [Nat.mul_one,←WalletDenseTritTransport.owner_form,←WalletDenseTritTransport.donor_form] at equal
  have headx:=WalletDenseTritTransport.head head k bits s x
  have shellx:=WalletDenseTritTransport.shell shell bits s x
  have linex:=WalletDenseTritTransport.line pos line phase bits x
  have posx : 0<V+vOddStep bits s*x:=pos.trans_le (Nat.le_add_right ..)
  have clk:k+1=240+t:=by omega
  rw [clk] at shellx
  have own:=(WalletStaticOwnerReference.owner headx shellx).2
  have op:T^[465+t] (9*O (v+vStep k bits s*x)-1)=3^k*(V+vOddStep bits s*x)-1:=by
    rw [offset] at own ⊢
    exact Nat.eq_sub_of_add_eq own
  have donor:=WalletDenseTritUpper.upper posx linex
  have hi:=op.trans donor.symm
  have matchClock:(465+t)+j=(20+m+a+k)+i:=by dsimp [i,j];omega
  obtain ⟨h,le,lo,up⟩:=WalletZerothLowerDensity.simultaneous equal hi matchClock
  apply blocked
  refine ⟨h+i,le,?_,?_⟩
  have d:h+i+(a+m-206)=h+j:=by dsimp [i,j];omega
  · rw [d];exact lo
  · have d:h+i+(a+m-206)=h+j:=by dsimp [i,j];omega
    rw [d];exact up
#print axioms sparse
end CollatzConjecture.WalletDenseTritVector

namespace CollatzConjecture.WalletDenseTritPaid
open WalletDenseTritTransport (vStep uStep nStep vOddStep)
open WalletDenseTritUpper (C)
open WalletWholeCalledExit (Y O B)
open Row314CommonRank (parent Paid)
open PairedWalk (Sparse)
open WalletDenseTritVector (Joined)
local notation "T" => shortcutStep
set_option maxRecDepth 5000
set_option exponentiation.threshold 1200
theorem paid {v n t gap : ℕ} (W:ℕ→ℕ) (unit:W (C n)≤C n) (owner:O v≤W (O v))
    (small:C n<B v) (hit:Joined v n t gap) : Paid W (O v/288) :=by
  obtain ⟨h,_,lo,hi⟩:=hit
  have addr:parent (O v/288)=O v:=by unfold parent O;omega
  have price:=unit.trans_lt ((small.trans (by unfold B O;omega : B v<O v)).trans_le owner)
  apply Or.inr;apply Or.inr;apply Or.inl
  rw [addr]
  exact ⟨C n,(Nat.lt_of_lt_of_le (by decide:0<170422476850) (Nat.le_add_right ..)),
    (by unfold C;omega),price,⟨h,h+gap,lo⟩,⟨h,h+gap,hi⟩⟩

theorem missing {P:ℕ→Prop} (s:Sparse (fun x=>¬P x)) (a:ℕ) : ∃ x≥a,P x :=by
  classical
  obtain ⟨N,rate⟩:=s (1/2) (by norm_num)
  by_contra! bad
  have ct:PairedWalk.hits (fun x=>¬P x) a (N+1)=N+1:=by
    unfold PairedWalk.hits
    convert Finset.card_range (N+1) using 1
    congr 1
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun q=>q.1,fun q=>⟨q,bad _ (Nat.le_add_right ..)⟩⟩
  have q:=rate (N+1) (by omega) a
  rw [ct] at q;push_cast at q;linarith

theorem every (W:ℕ→ℕ) (unit:∀ n,W (C n)≤C n) (owner:∀ v,O v≤W (O v)) (h v0 H:ℕ) :
    ∃ a≥H,∀ t bits suffix bound:ℕ,∃ v≥bound,v≡v0 [MOD 3^h] ∧
    ∃ U V n, Y v+112=2^199*U ∧ 3^130*U=5+2^(240+t)*V ∧ V≡suffix [MOD 2^bits] ∧
      C n<B v ∧ Joined v n t (a+(2*a+256)-206) ∧ Paid W (O v/288) :=by
  obtain ⟨a,al,deep,all⟩:=WalletDenseTritNatural.seeds h v0 H
  refine ⟨a,al,?_⟩
  intro t bits suffix bound
  obtain ⟨b,bl,res,U,V,n,head,shell,low,_,_,pos,line,_⟩:=all t bits suffix bound
  let m:=2*a+256
  let k:=239+t
  let s:=m-131
  have ph:m=s+131:=by dsimp [s,m];omega
  have clk:k+1=240+t:=by dsimp [k];omega
  rw [←clk] at shell
  have sp:=WalletDenseTritVector.sparse (a:=a) (m:=m) (t:=t) rfl rfl ph pos head shell line bits
  obtain ⟨z,_,joined⟩:=missing sp 0
  let v:=b+vStep k bits s*z
  let c:=n+nStep a m k bits*z
  let U':=U+uStep k bits s*z
  let V':=V+vOddStep bits s*z
  have head':Y v+112=2^199*U':=WalletDenseTritTransport.head head k bits s z
  have shell':3^130*U'=5+2^(k+1)*V':=WalletDenseTritTransport.shell shell bits s z
  have p':0<V':=pos.trans_le (Nat.le_add_right ..)
  have sm:C c<B v:=WalletDenseTritCost.small p' head' shell' (WalletDenseTritTransport.line pos line ph bits z)
  have vr:v≡b [MOD 3^h]:=by
    apply (Nat.modEq_iff_exists_eq_add (Nat.le_add_right ..)).mpr _ |>.symm
    have dh:h ≤ s:=by dsimp [s,m];omega
    have split : s=h+(s-h):=(Nat.add_sub_of_le dh).symm
    have pow:(3:ℕ)^s=3^h*3^(s-h):=(congrArg (fun u:ℕ=>(3:ℕ)^u) split).trans (pow_add ..)
    exact ⟨2^(200+k+bits)*3^(s-h)*z,by dsimp [v,vStep];rw [pow];ring⟩
  have sr:V'≡V [MOD 2^bits]:=by
    apply (Nat.modEq_iff_exists_eq_add (Nat.le_add_right ..)).mpr _ |>.symm
    exact ⟨3^(156+s)*z,by dsimp [V',vOddStep];ring⟩
  have joined':Joined v c t (a+m-206):=joined
  rw [clk] at shell'
  exact ⟨v,bl.trans (Nat.le_add_right ..),vr.trans res,U',V',c,head',shell',sr.trans low,sm,joined',
    paid W (unit _) (owner _) sm joined'⟩
#print axioms every
end CollatzConjecture.WalletDenseTritPaid
