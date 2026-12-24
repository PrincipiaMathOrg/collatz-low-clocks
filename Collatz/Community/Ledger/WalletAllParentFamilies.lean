import Collatz.Community.Ledger.WalletAllParentBook
import Collatz.Community.Ledger.PairedWalkDensity
namespace CollatzConjecture.WalletThickSyndetic
open PairedWalk (Sparse hits)
noncomputable section
open scoped Classical

theorem pull {E:ℕ→Prop} (he:Sparse E) (b s:ℕ) (hs:0<s) : Sparse (fun t=>E (b+s*t)) :=by
  intro ε ep
  have sr:0<(s:ℝ):=by exact_mod_cast hs
  obtain ⟨M,h⟩:=he (ε/s) (by positivity)
  refine ⟨M,?_⟩
  intro N hn a
  have cap:hits (fun t=>E (b+s*t)) a N≤hits E (b+s*a) (s*N) :=by
    unfold hits
    apply Finset.card_le_card_of_injOn (fun i=>s*i)
    · intro i hi
      obtain ⟨bound,e⟩:=Finset.mem_filter.mp hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp bound) hs),?_⟩
      convert e using 1 <;> ring
    · intro i _ j _ eq
      exact Nat.eq_of_mul_eq_mul_left hs eq
  refine (Nat.cast_le.mpr cap).trans ((h _ (hn.trans (Nat.le_mul_of_pos_left _ hs)) _).trans_eq ?_)
  push_cast;field_simp

def InEvery (G:ℕ→Prop) := ∀ A s,0<s → ∃ b d,0<d ∧ Sparse (fun t=>¬G (A+s*(b+d*t)))

theorem shifts {G:ℕ→Prop} (ok:InEvery G) (v w:ℕ) (pos:0<w) : InEvery (fun t=>G (v+w*t)) :=by
  intro A s sp
  obtain ⟨b,d,dp,hs⟩:=ok (v+w*A) (w*s) (Nat.mul_pos pos sp)
  refine ⟨b,d,dp,hs.subset ?_⟩
  intro t fail
  convert fail using 2 <;> ring

theorem inter {F G:ℕ→Prop} (f:InEvery F) (g:InEvery G) : InEvery (fun t=>F t ∧ G t) :=by
  intro A s sp
  obtain ⟨b,d,dp,h₁⟩:=f A s sp
  obtain ⟨c,e,ep,h₂⟩:=g (A+s*b) (s*d) (Nat.mul_pos sp dp)
  refine ⟨b+d*c,d*e,Nat.mul_pos dp ep,((pull h₁ c e ep).union h₂).subset ?_⟩
  intro t failed
  have one:A+s*(b+d*c+d*e*t)=A+s*(b+d*(c+e*t)):=by ring
  have two:A+s*(b+d*c+d*e*t)=A+s*b+s*d*(c+e*t):=by ring
  by_cases h:F (A+s*(b+d*(c+e*t)))
  · exact Or.inr (fun k=>failed ⟨one ▸ h,two ▸ k⟩)
  · exact Or.inl h

theorem mono {F G:ℕ→Prop} (f:InEvery F) (imp:∀ t,F t→G t) : InEvery G :=by
  intro A s sp
  obtain ⟨b,d,dp,q⟩:=f A s sp
  exact ⟨b,d,dp,q.subset (fun _ ng f=>ng (imp _ f))⟩

theorem finite {ι:Type*} (F:Finset ι) (G:ι→ℕ→Prop) (hs:∀ i∈F,InEvery (G i)) :
    InEvery (fun t=>∀ i∈F,G i t) :=by
  induction F using Finset.induction_on with
  | empty =>
    intro A s sp
    exact ⟨0,1,by decide,PairedWalk.Sparse.empty.subset (by simp)⟩
  | @insert i S hi ih =>
    have first:=hs i (by simp)
    have rest:=ih (fun j hj=>hs j (by simp [hj]))
    exact mono (inter first rest) (by intro t h;simpa using h)

theorem hits_full (E:ℕ→Prop) (a N:ℕ) (covered:∀ i<N,E (a+i)) :
    hits E a N=N :=by
  unfold hits
  rw [Finset.filter_eq_self.mpr,Finset.card_range]
  intro i hi;exact covered i (Finset.mem_range.mp hi)

theorem no_long_holes {G:ℕ→Prop} (ok:Sparse (fun t=>¬G t)) :
    ∃ N>0,∀ a,∃ t<N,G (a+t) :=by
  obtain ⟨M,h⟩:=ok (1/2) (by norm_num)
  refine ⟨M+1,by omega,?_⟩
  intro a
  by_contra! bad
  have count:=hits_full (fun t=>¬G t) a (M+1) bad
  have small:=h (M+1) (by omega) a
  rw [count] at small
  push_cast at small
  have :0≤(M:ℝ):=by positivity
  linarith

theorem syndetic {G:ℕ→Prop} (every:InEvery G) (A s:ℕ) (sp:0<s) :
    ∃ K,∀ a,∃ t<K,G (A+s*(a+t)) :=by
  obtain ⟨b,d,dp,most⟩:=every A s sp
  obtain ⟨N,np,good⟩:=no_long_holes most
  refine ⟨b+d*(N+1)+1,?_⟩
  intro a
  let u:=a/d+1
  obtain ⟨i,lt,hit⟩:=good u
  have ge:a≤b+d*(u+i):=by
    have q:=Nat.mod_add_div a d
    have r:=Nat.mod_lt a dp
    dsimp [u];rw [Nat.mul_add,Nat.mul_add,Nat.mul_one];omega
  have cap:b+d*(u+i)<a+(b+d*(N+1)+1):=by
    have lo:=Nat.mul_div_le a d
    have bound:=Nat.mul_le_mul_left d (show 1+i≤N by omega)
    dsimp [u]
    rw [show d*(a/d+1+i)=d*(a/d)+d*(1+i) by ring, Nat.mul_add d N 1,Nat.mul_one]
    omega
  exact ⟨b+d*(u+i)-a,by omega,by simpa only [Nat.add_sub_of_le ge] using hit⟩
#print axioms finite
#print axioms syndetic
end
end CollatzConjecture.WalletThickSyndetic

namespace CollatzConjecture.WalletParentWindow
open Row314CommonRank (Paid parent)
variable (tariff:ℕ→ℕ)
open WalletDenseTritUpper (C)
open WalletAllParentProfiles (Won)
open PairedWalk (Sparse)
theorem price (fee:∀ n,tariff (C n)=C n) (floor:∀ x,x≤tariff x) {g h:ℕ} (win:Won g (parent h)) : Paid tariff h :=by
  obtain ⟨n,z,cut,k,lo,hi⟩:=win
  have pos:0<C n:=by unfold C;omega
  have row:C n%9=1:=by unfold C;omega
  have cash:tariff (C n)<tariff (parent h):=by
    rw [fee]
    exact ((Nat.le_mul_of_pos_left _ (by positivity : 0<(2:ℕ)^g)).trans_lt cut).trans_le
      (floor _)
  exact Or.inr (Or.inr (Or.inl ⟨C n,pos,row,cash,⟨k,k+z,lo⟩,⟨k,k+z,hi⟩⟩))

theorem every (fee:∀ n,tariff (C n)=C n) (floor:∀ x,x≤tariff x) (h s g:ℕ) (pos:0<s) : ∃ b d, 0<d ∧
    Sparse (fun t=>¬Paid tariff (h+s*(b+d*t))) :=by
  obtain ⟨b,d,dp,ok⟩:=WalletAllParentProfiles.most (parent h) (288*s) g
    (by change 0<82+288*h;omega) (by positivity)
  refine ⟨b,d,dp,ok.subset ?_⟩
  intro t unpaid won
  apply unpaid
  apply price tariff fee floor (g:=g)
  convert won using 1
  unfold parent;ring
#print axioms price
#print axioms every
end CollatzConjecture.WalletParentWindow

namespace CollatzConjecture.WalletParentFamilies
open WalletAllParentProfiles (Won)
open WalletAllParentDensity (Joined)
open WalletDenseTritUpper (C)
open WalletThickSyndetic (InEvery)
open Row314CommonRank (parent Paid)
variable (tariff:ℕ→ℕ)

def Bought (g h:ℕ) := ∃ n z, 2^g*tariff (C n)<tariff (parent h) ∧
    Joined (parent h) n z ∧ Paid tariff h

theorem one (fee:∀ n,tariff (C n)=C n) (floor:∀ x,x≤tariff x) (g:ℕ) : InEvery (Bought tariff g) :=by
  intro h s sp
  obtain ⟨b,d,dp,ok⟩:=WalletAllParentProfiles.most (parent h) (288*s) g
    (by change 0<82+288*h;omega) (by positivity)
  refine ⟨b,d,dp,ok.subset ?_⟩
  intro t fail win
  let u:=h+s*(b+d*t)
  have atU:parent u=parent h+288*s*(b+d*t):=by unfold parent;dsimp [u];ring
  have won:Won g (parent u):=atU ▸ win
  have paid:=WalletParentWindow.price tariff fee floor won
  obtain ⟨n,z,cut,joined⟩:=won
  apply fail
  exact ⟨n,z,(by rw [fee];exact cut.trans_le (floor _)),joined,paid⟩

theorem simultaneous (fee:∀ n,tariff (C n)=C n) (floor:∀ x,x≤tariff x) {ι:Type*} (F:Finset ι) (h s g:ι→ℕ) (pos:∀ i∈F,0<s i) :
    InEvery (fun x=>∀ i∈F,Bought tariff (g i) (h i+s i*x)) :=
  WalletThickSyndetic.finite F _ (fun i hi=>WalletThickSyndetic.shifts (one tariff fee floor (g i)) _ _ (pos i hi))

theorem bounded_gaps (fee:∀ n,tariff (C n)=C n) (floor:∀ x,x≤tariff x) {ι:Type*} (F:Finset ι) (h s g:ι→ℕ) (pos:∀ i∈F,0<s i)
    (A step:ℕ) (positive:0<step) :
    ∃ K,∀ a,∃ t<K,∀ i∈F,Bought tariff (g i) (h i+s i*(A+step*(a+t))) :=
  WalletThickSyndetic.syndetic (simultaneous tariff fee floor F h s g pos) A step positive

#print axioms one
#print axioms simultaneous
#print axioms bounded_gaps
end CollatzConjecture.WalletParentFamilies

namespace CollatzConjecture.WalletFixedProfiles
open PairedWalk (armAfter after_val)
open WalletDenseTritUpper (C)
open WalletAllParentPreimage (Line contact cheap select)
open WalletAllParentDensity (sourceStep donorStep extend)
local notation "T" => shortcutStep
def At (g k z O:ℕ) := ∃ n, 2^g*C n<O ∧ T^[k] O=T^[k+z] (C n) ∧
    T^[k] (9*O-1)=T^[k+z] (9*C n-1)

theorem cylinder (A B i j p q l:ℕ) (odd:Odd l) :
    ∃ k r, r<2^k ∧ ∀ t,
    T^[k+i] (A+2^i*(3^p*l)*(r+2^k*t))=T^[k+j] (B+2^j*(3^q*l)*(r+2^k*t)) :=by
  have op:Odd (3^p*l):=((by decide:Odd (3:ℕ)).pow).mul odd
  have oq:Odd (3^q*l):=((by decide:Odd (3:ℕ)).pow).mul odd
  let P:=armAfter i A _ op
  let Q:=armAfter j B _ oq
  have comp:WalletPairedAll.Compatible P Q:=by
    refine ⟨shortcutOddCount j B+q,shortcutOddCount i A+p,?_⟩
    dsimp [P,Q,armAfter];simp only [pow_add];ring
  obtain ⟨k,r,lt,h⟩:=WalletPairedAll.sufficient comp
  refine ⟨k,r,lt,?_⟩
  intro t
  have hit:=h t
  rw [after_val,after_val,←Function.iterate_add_apply,←Function.iterate_add_apply] at hit
  exact hit

theorem freeze (A s g:ℕ) (pos:0<A) (sp:0<s) :
    ∃ b d k z,0<d ∧ ∀ t,At g k z (A+s*(b+d*t)) :=by
  obtain ⟨i,j,l,rfl,pl,unit,odd⟩:=WalletAllParentProfiles.factor s sp
  obtain ⟨a,_,gain,m,grade,_,t0,n,line⟩:=select A i j l g 0 pos pl unit
  let O:=A+2^i*3^j*l*t0
  have pp:0<O:=pos.trans_le (Nat.le_add_right ..)
  let z:=20+m+a
  obtain ⟨k,r,_,low⟩:=cylinder O (C n) i (i+z) (j+(m+25)) (j+12) l odd
  refine ⟨t0+3^(m+25)*r,3^(m+25)*2^k,k+i,z,by positivity,?_⟩
  intro v
  let t:=r+2^k*v
  let X:=O+sourceStep i j m l*t
  let N:=n+donorStep i j m a l*t
  have px:0<X:=pp.trans_le (Nat.le_add_right ..)
  have lx:O+2^i*(3^(j+(m+25))*l)*t=X:=by dsimp [X,sourceStep];ring
  have ln:C n+2^(i+z)*(3^(j+12)*l)*t=C N:=by
    unfold C;dsimp [N,donorStep,z]
    rw [show i+(20+m+a)=20+(m+a+i) by omega,pow_add (2:ℕ) 20 _,show j+12=10+(j+2) by omega,pow_add (3:ℕ) 10 _];ring
  have lower:=low v
  change T^[k+i] (O+2^i*(3^(j+(m+25))*l)*t)=T^[k+(i+z)] (C n+2^(i+z)*(3^(j+12)*l)*t) at lower
  rw [lx,ln,←Nat.add_assoc] at lower
  have next:=extend pp line i j l t
  have val:A+2^i*3^j*l*(t0+3^(m+25)*r+3^(m+25)*2^k*v)=X:=by
    dsimp [X,O,t,sourceStep];rw [pow_add (3:ℕ) j (m+25)];ring
  rw [val]
  refine ⟨N,cheap px gain grade next,lower,?_⟩
  rw [Function.iterate_add_apply _ (k+i) z]
  exact congrArg (T^[k+i]) (contact px next).symm

theorem finite {ι:Type*} (F:Finset ι) (A s g:ι→ℕ) (pos:∀ i∈F,0<A i ∧ 0<s i) :
    ∃ b d,0<d ∧ ∀ i∈F,∃ k z,∀ t,At (g i) k z (A i+s i*(b+d*t)) :=by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0,1,by decide,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨b,d,dp,old⟩:=ih (fun j hj=>pos j (by simp [hj]))
    obtain ⟨ap,sp⟩:=pos i (by simp)
    obtain ⟨c,e,k,z,ep,fresh⟩:=freeze (A i+s i*b) (s i*d) (g i) (ap.trans_le (Nat.le_add_right ..)) (Nat.mul_pos sp dp)
    refine ⟨b+d*c,d*e,Nat.mul_pos dp ep,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|prev
    · exact ⟨k,z,by intro t;convert fresh t using 1 <;> ring⟩
    · obtain ⟨k0,z0,last⟩:=old j prev
      exact ⟨k0,z0,by intro t;convert last (c+e*t) using 1 <;> ring⟩

theorem later {g k z O:ℕ} (hit:At g k z O) (h:ℕ) : At g (h+k) z O :=by
  obtain ⟨n,small,lower,upper⟩:=hit
  refine ⟨n,small,?_,?_⟩
  · simpa only [Function.iterate_add_apply,Nat.add_assoc] using congrArg (T^[h]) lower
  · simpa only [Function.iterate_add_apply,Nat.add_assoc] using congrArg (T^[h]) upper

theorem shared_clock {ι:Type*} (F:Finset ι) (A s g:ι→ℕ) (pos:∀ i∈F,0<A i ∧ 0<s i) :
    ∃ b d K,0<d ∧ ∀ i∈F,∃ z,∀ t,At (g i) K z (A i+s i*(b+d*t)) :=by
  classical
  obtain ⟨b,d,dp,ok⟩:=finite F A s g pos
  let k (i:ι):ℕ:=if hi:i∈F then (ok i hi).choose else 0
  let K:=F.sup k
  refine ⟨b,d,K,dp,?_⟩
  intro i hi
  have base:∃ z,∀ t,At (g i) (k i) z (A i+s i*(b+d*t)):=by
    simpa only [k,dif_pos hi] using (ok i hi).choose_spec
  obtain ⟨z,hz⟩:=base
  have le:k i≤K:=Finset.le_sup hi
  refine ⟨z,fun t=>?_⟩
  simpa only [Nat.sub_add_cancel le] using later (hz t) (K-k i)
#print axioms shared_clock
end CollatzConjecture.WalletFixedProfiles

namespace CollatzConjecture.WalletFixedProfiles
open Row314CommonRank (Paid parent)
open WalletDenseTritUpper (C)
local notation "T" => shortcutStep
theorem fixed_book (tariff:ℕ→ℕ) (fee:∀ n,tariff (C n)=C n) (floor:∀ x,x≤tariff x) {ι:Type*} (F:Finset ι) (h s g:ι→ℕ) (pos:∀ i∈F,0<s i) :
    ∃ b d K,0<d ∧ ∀ i∈F,∃ z,∀ t,
    let x:=h i+s i*(b+d*t)
    ∃ n,2^(g i)*tariff (C n)<tariff (parent x) ∧ T^[K] (parent x)=T^[K+z] (C n) ∧
        T^[K] (9*parent x-1)=T^[K+z] (9*C n-1) ∧ Paid tariff x :=by
  obtain ⟨b,d,K,dp,ok⟩:=WalletFixedProfiles.shared_clock F (fun i=>parent (h i)) (fun i=>288*s i) g
    (fun i hi=>⟨by change 0<82+288*h i;omega,Nat.mul_pos (by decide) (pos i hi)⟩)
  refine ⟨b,d,K,dp,?_⟩
  intro i hi
  obtain ⟨z,fixed⟩:=ok i hi
  refine ⟨z,?_⟩
  intro t
  let x:=h i+s i*(b+d*t)
  have eq:parent (h i)+288*s i*(b+d*t)=parent x:=by unfold parent;dsimp [x];ring
  have field:=fixed t;rw [eq] at field
  obtain ⟨n,cut,lo,up⟩:=field
  refine ⟨n,?_,lo,up,WalletParentWindow.price tariff fee floor (g:=g i) ⟨n,z,cut,K,lo,up⟩⟩
  rw [fee]
  exact cut.trans_le (floor _)

#print axioms fixed_book
end CollatzConjecture.WalletFixedProfiles
