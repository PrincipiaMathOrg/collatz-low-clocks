import Collatz.Community.Ledger.WalletAllParentFamilies

namespace CollatzConjecture.WalletAffineGateMenu
open WalletDenseTritUpper (C)
open WalletAllParentPreimage (Line contact cheap select)
open WalletAllParentDensity (sourceStep donorStep extend)
open WalletFixedProfiles (cylinder)
local notation "T" => shortcutStep
def On (g K z O n:ℕ) := 2^g*C n<O ∧ T^[K] O=T^[K+z] (C n) ∧
    T^[K] (9*O-1)=T^[K+z] (9*C n-1)
theorem freeze (A s g:ℕ) (pos:0<A) (sp:0<s) :
    ∃ b d k z e v,0<d ∧ ∀ t,On g k z (A+s*(b+d*t)) (e+v*t) :=by
  obtain ⟨i,j,l,rfl,pl,unit,odd⟩:=WalletAllParentProfiles.factor s sp
  obtain ⟨a,_,gain,m,grade,_,t0,n,line⟩:=select A i j l g 0 pos pl unit
  let O:=A+2^i*3^j*l*t0
  have pp:0<O:=pos.trans_le (Nat.le_add_right ..)
  let z:=20+m+a
  obtain ⟨k,r,_,low⟩:=cylinder O (C n) i (i+z) (j+(m+25)) (j+12) l odd
  refine ⟨t0+3^(m+25)*r,3^(m+25)*2^k,k+i,z,n+donorStep i j m a l*r,donorStep i j m a l*2^k,by positivity,?_⟩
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
  have num:n+donorStep i j m a l*r+donorStep i j m a l*2^k*v=N:=by dsimp [N,t];ring
  rw [num]
  refine ⟨cheap px gain grade next,lower,?_⟩
  rw [Function.iterate_add_apply _ (k+i) z]
  exact congrArg (T^[k+i]) (contact px next).symm

theorem finite {ι:Type*} (F:Finset ι) (A s g:ι→ℕ) (pos:∀ i∈F,0<A i ∧ 0<s i) :
    ∃ b d,0<d ∧ ∀ i∈F,∃ k z e v,∀ t,On (g i) k z (A i+s i*(b+d*t)) (e+v*t) :=by
  classical
  induction F using Finset.induction_on with
  | empty=>exact ⟨0,1,by decide,by simp⟩
  | @insert i S _ ih=>
    obtain ⟨b,d,dp,old⟩:=ih (fun j hj=>pos j (by simp [hj]))
    obtain ⟨ap,sp⟩:=pos i (by simp)
    obtain ⟨c,f,k,z,e,v,fp,new⟩:=freeze (A i+s i*b) (s i*d) (g i)
      (ap.trans_le (Nat.le_add_right ..)) (Nat.mul_pos sp dp)
    refine ⟨b+d*c,d*f,Nat.mul_pos dp fp,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|prev
    · refine ⟨k,z,e,v,?_⟩
      intro t;convert new t using 1 <;> ring
    · obtain ⟨k0,z0,e0,v0,raw⟩:=old j prev
      refine ⟨k0,z0,e0+v0*c,v0*f,?_⟩
      intro t;convert raw (c+f*t) using 1 <;> ring

theorem later {g K z O n:ℕ} (hit:On g K z O n) (h:ℕ) : On g (h+K) z O n :=by
  obtain ⟨cut,l,r⟩:=hit
  refine ⟨cut,?_,?_⟩
  · simpa only [Function.iterate_add_apply,Nat.add_assoc] using congrArg (T^[h]) l
  · simpa only [Function.iterate_add_apply,Nat.add_assoc] using congrArg (T^[h]) r

theorem common {ι:Type*} (F:Finset ι) (A s g:ι→ℕ) (pos:∀ i∈F,0<A i ∧ 0<s i) :
    ∃ b d K,0<d ∧ ∀ i∈F,∃ z e v,∀ t,On (g i) K z (A i+s i*(b+d*t)) (e+v*t) :=by
  classical
  obtain ⟨b,d,dp,ok⟩:=finite F A s g pos
  let k (i:ι):ℕ:=if hi:i∈F then (ok i hi).choose else 0
  let K:=F.sup k
  refine ⟨b,d,K,dp,?_⟩
  intro i hi
  have base:∃ z e v,∀ t,On (g i) (k i) z (A i+s i*(b+d*t)) (e+v*t):=by
    simpa only [k,dif_pos hi] using (ok i hi).choose_spec
  obtain ⟨z,e,v,field⟩:=base
  have le:k i≤K:=Finset.le_sup hi
  exact ⟨z,e,v,fun t=>by simpa only [Nat.sub_add_cancel le] using later (field t) (K-k i)⟩
#print axioms common
end CollatzConjecture.WalletAffineGateMenu

namespace CollatzConjecture.WalletGateSheet
open WalletDenseTritUpper (C)
open WalletAffineGateMenu (On)
local notation "T" => shortcutStep
def priceStep : ℕ := 61917364224
theorem expand (e v n:ℕ) : C (e+v*n)=C e+priceStep*v*n :=by unfold C priceStep;ring
theorem arm {a:ℕ} (ap:0<a) (s n:ℕ) :
    9*(a+s*n)-1=(9*a-1)+9*s*n :=by rw [Nat.mul_add,Nat.mul_assoc];omega
theorem equal_on_ray {A S B V i j:ℕ} (ld:2^i∣S) (rd:2^j∣V)
    (base:T^[i] A=T^[j] B) (one:T^[i] (A+S)=T^[j] (B+V)) (n:ℕ) :
    T^[i] (A+S*n)=T^[j] (B+V*n) :=by
  obtain ⟨s,rfl⟩:=ld
  obtain ⟨v,rfl⟩:=rd
  rw [shortcutIterate_add_pow,shortcutIterate_add_pow,base] at one
  have coeff:=Nat.add_left_cancel one
  rw [Nat.mul_assoc,Nat.mul_assoc,shortcutIterate_add_pow,shortcutIterate_add_pow,base,
      ←Nat.mul_assoc,←Nat.mul_assoc,coeff]

def Good (A S g K z e v:ℕ) : Prop :=
  0<A ∧ 2^K∣S ∧ 2^(K+z)∣priceStep*v ∧ 2^g*C e<A ∧ 2^g*(priceStep*v)≤S ∧
  T^[K] A=T^[K+z] (C e) ∧ T^[K] (A+S)=T^[K+z] (C e+priceStep*v) ∧
  T^[K] (9*A-1)=T^[K+z] (9*C e-1) ∧
  T^[K] (9*(A+S)-1)=T^[K+z] (9*(C e+priceStep*v)-1)
instance (A S g K z e v:ℕ) : Decidable (Good A S g K z e v) :=by unfold Good;infer_instance
theorem sound {A S g K z e v:ℕ} (ok:Good A S g K z e v) (n:ℕ) :
    On g K z (A+S*n) (e+v*n) :=by
  obtain ⟨ap,ld,rd,cut,budget,l0,l1,r0,r1⟩:=ok
  have cp:0<C e:=by unfold C;omega
  unfold On
  rw [expand,Nat.mul_add,←Nat.mul_assoc (2^g)]
  refine ⟨Nat.add_lt_add_of_lt_of_le cut (Nat.mul_le_mul_right n budget),equal_on_ray ld rd l0 l1 n,?_⟩
  rw [arm ap,arm cp]
  have r1':T^[K] (9*A-1+9*S)=T^[K+z] (9*C e-1+9*(priceStep*v)):=by
    simpa using (show T^[K] (9*A-1+9*S*1)=T^[K+z] (9*C e-1+9*(priceStep*v)*1) by rw [←arm ap,←arm cp];simpa using r1)
  exact equal_on_ray (dvd_mul_of_dvd_right ld 9) (dvd_mul_of_dvd_right rd 9) r0 r1' n
theorem slope_le {a b c d:ℕ} (ht:∀ t,a+b*t<c+d*t) : b≤d :=by
  by_contra! h
  have hb:=Nat.mul_le_mul_right (c+1) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hb
  have:=ht (c+1);omega
#print axioms sound
end CollatzConjecture.WalletGateSheet

namespace CollatzConjecture.WalletGateSearch
open WalletDenseTritUpper (C)
open WalletAffineGateMenu (On)
open WalletGateSheet (Good priceStep)
local notation "T" => shortcutStep
abbrev Entry := ℕ×ℕ×ℕ
abbrev Book := ℕ×ℕ×ℕ×List Entry
def entry (book:Book) (i:ℕ) : Entry := (book.2.2.2[i]?).getD (0,0,0)
def GoodBook {L:ℕ} (A s g:Fin L→ℕ) (book:Book) : Prop :=
  0<book.2.1 ∧ book.2.2.2.length=L ∧ ∀ i:Fin L,
  let row:=entry book i.val
  Good (A i+s i*book.1) (s i*book.2.1) (g i) book.2.2.1 row.1 row.2.1 row.2.2
instance {L:ℕ} (A s g:Fin L→ℕ) (book:Book) : Decidable (GoodBook A s g book) :=by unfold GoodBook;infer_instance
def test {L:ℕ} (A s g:Fin L→ℕ) (code:ℕ) : Bool :=
  match Encodable.decode (α:=Book) code with
  | none => false
  | some book => decide (GoodBook A s g book)
theorem sound {L:ℕ} {A s g:Fin L→ℕ} {code:ℕ} (ok:test A s g code=true) :
    ∃ book:Book,Encodable.decode code=some book ∧ 0<book.2.1 ∧ ∀ (i:Fin L) (t:ℕ),
    let row:=entry book i.val
    On (g i) book.2.2.1 row.1 (A i+s i*(book.1+book.2.1*t)) (row.2.1+row.2.2*t) :=by
  unfold test at ok
  split at ok
  · contradiction
  rename_i book hx
  obtain ⟨dp,_,cells⟩:=of_decide_eq_true ok
  refine ⟨book,hx,dp,?_⟩
  intro i t
  simpa only [Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc] using WalletGateSheet.sound (cells i) t

theorem build {L:ℕ} (A s g:Fin L→ℕ) (pos:∀ i,0<A i ∧ 0<s i) : ∃ book,GoodBook A s g book :=by
  classical
  obtain ⟨b,d,K,dp,h⟩:=WalletAffineGateMenu.common (Finset.univ) A s g (fun i _=>pos i)
  have all:(∀ i:Fin L,∃ z e v,∀ t,On (g i) K z (A i+s i*(b+d*t)) (e+v*t)):=fun i=>h i (Finset.mem_univ _)
  choose z e v fields using all
  let M:=K+Finset.univ.sup z
  let R:=2^M
  let rows:=List.ofFn (fun i:Fin L=>(z i,e i,v i*R))
  let book:Book:=(b,d*R,K,rows)
  have rp:0<R:=by dsimp [R];positivity
  refine ⟨book,Nat.mul_pos dp rp,by simp [book,rows],?_⟩
  intro i
  have cell:entry book i.val=(z i,e i,v i*R):=by simp [entry,book,rows]
  rw [cell]
  change Good (A i+s i*b) (s i*(d*R)) (g i) K (z i) (e i) (v i*R)
  have ht (t:ℕ) : On (g i) K (z i) ((A i+s i*b)+(s i*(d*R))*t) (e i+(v i*R)*t):=by
    convert fields i (R*t) using 1 <;> ring
  have zero:=ht 0
  have one:=ht 1
  simp only [Nat.mul_zero,Nat.add_zero] at zero
  simp only [Nat.mul_one] at one
  have ez: C (e i+v i*R)=C (e i)+priceStep*(v i*R):=by simpa using WalletGateSheet.expand (e i) (v i*R) 1
  have ldiv:2^K∣R:=pow_dvd_pow 2 (Nat.le_add_right _ _)
  have le:z i≤Finset.univ.sup z:=Finset.le_sup (Finset.mem_univ i)
  have rdiv:2^(K+z i)∣R:=pow_dvd_pow 2 (Nat.add_le_add_left le K)
  refine ⟨(pos i).1.trans_le (Nat.le_add_right ..),dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ldiv _) _,
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right rdiv _) _,zero.1,?_,zero.2.1,?_,zero.2.2,?_⟩
  · apply WalletGateSheet.slope_le (a:=2^(g i)*C (e i)) (c:=A i+s i*b)
    intro t
    simpa only [WalletGateSheet.expand,Nat.mul_add,←Nat.mul_assoc] using (ht t).1
  · simpa only [ez] using one.2.1
  · simpa only [ez] using one.2.2

theorem terminates {L:ℕ} (A s g:Fin L→ℕ) (pos:∀ i,0<A i ∧ 0<s i) : ∃ code,test A s g code=true :=by
  obtain ⟨book,h⟩:=build A s g pos
  exact ⟨Encodable.encode book,by unfold test;rw [Encodable.encodek];exact decide_eq_true h⟩
#print axioms terminates
#print axioms sound
end CollatzConjecture.WalletGateSearch

namespace CollatzConjecture.WalletGateProgram
open WalletGateSearch (Book GoodBook entry test)
open Row314CommonRank (parent Paid)
open WalletDenseTritUpper (C)
def first {L:ℕ} (A s g:Fin L→ℕ) (pos:∀ i,0<A i ∧ 0<s i) : ℕ :=
   Nat.find (WalletGateSearch.terminates A s g pos)
theorem first_ok {L:ℕ} (A s g:Fin L→ℕ) (pos:∀ i,0<A i ∧ 0<s i) :
    test A s g (first A s g pos)=true :=by unfold first;exact Nat.find_spec (WalletGateSearch.terminates A s g pos)
theorem first_min {L:ℕ} {A s g:Fin L→ℕ} (pos:∀ i,0<A i ∧ 0<s i)
    {n:ℕ} (ok:test A s g n=true) : first A s g pos≤n :=Nat.find_min' _ ok
def sample : Book :=(22463718196391695666458969196159472569,3^61*2^31,36,[(84,104268903201615477571785673058,2^100)])
theorem sample_ok : GoodBook (fun _:Fin 1=>82) (fun _=>288) (fun _=>0) sample :=by decide +kernel
#print axioms first_ok
#print axioms sample_ok
end CollatzConjecture.WalletGateProgram
