import Collatz.Community.Ledger.WalletCriticalDualPorts
namespace CollatzConjecture.WalletWholeAffineRigidity
local notation "T" => shortcutStep
theorem no_shrink (n j:ℕ):n≤2^j*T^[j] n:=by
  induction j generalizing n with
  | zero=>simp
  | succ j ih=>
    have one:n≤2*T n:=by unfold shortcutStep;split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega
    calc
      _≤2*T n:=one
      _≤2*(2^j*T^[j] (T n)):=Nat.mul_le_mul_left _ (ih _)
      _=_:=by rw [Function.iterate_succ_apply,pow_succ];ring
theorem even_run (j n:ℕ):T^[j] (2^j*n)=n:=by
  induction j generalizing n with
  | zero=>simp
  | succ j ih=>
    rw [pow_succ',Nat.mul_assoc,Function.iterate_succ_apply,shortcutStep,if_pos (even_two_mul _),Nat.mul_div_cancel_left _ (by decide)]
    exact ih _
theorem root {s:ℕ} (os:Odd s) (a j:ℕ):∃r k,a+s*r=2^j*k:=by
  induction j with
  | zero=>exact ⟨0,a,by simp⟩
  | succ j ih=>
    obtain ⟨r,k,e⟩:=ih
    obtain ⟨u,hs⟩:=os
    rcases Nat.even_or_odd k with ⟨m,hm⟩|⟨m,hm⟩
    · refine ⟨r,m,?_⟩;rw [e,hm,pow_succ];ring
    · refine ⟨r+2^j,m+u+1,?_⟩;rw [Nat.mul_add,←Nat.add_assoc,e,hm,hs,pow_succ];ring
private theorem arbitrarily {a s b v i j:ℕ} (os:Odd s)
    (hit:∀t:ℕ,T^[i] (a+s*t)=T^[j] (b+v*t)) (K:ℕ):
    ∃t,K≤t ∧ 2^i*b+(2^i*v)*t≤2^j*a+(2^j*s)*t:=by
  obtain ⟨r,k,h⟩:=root os a i
  let t:=r+2^i*K
  have av:a+s*t=2^i*(k+s*K):=by dsimp [t];rw [Nat.mul_add,←Nat.add_assoc,h];ring
  have bound:b+v*t≤2^j*(k+s*K):=by
    have v:=no_shrink (b+v*t) j;rw [←hit,av,even_run] at v;exact v
  refine ⟨t,?_,?_⟩
  · dsimp [t];have lk:=Nat.le_mul_of_pos_left K (Nat.two_pow_pos i);omega
  · calc
      _=2^i*(b+v*t):=by ring
      _≤2^i*(2^j*(k+s*K)):=Nat.mul_le_mul_left _ bound
      _=2^j*(a+s*t):=by rw [av];ring
      _=_:=by ring
private theorem coeff {a s b v:ℕ} (often:∀K,∃t:ℕ,K≤t ∧ a+s*t≤b+v*t):s≤v:=by
  by_contra! h
  obtain ⟨t,large,hit⟩:=often (b+1)
  have bound:=Nat.mul_le_mul_right t (show v+1 ≤ s by omega)
  rw [Nat.add_mul,Nat.one_mul] at bound;omega
private theorem twos (a:ℕ) {m:ℕ} (hm:Odd m):(2^a*m).factorization 2=a:=by
  rw [Nat.factorization_mul (by positivity) hm.pos.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hm.not_two_dvd_nat]
  simp [Nat.factorization_pow,Nat.Prime.factorization_self Nat.prime_two]
theorem fixed {a s b v i j:ℕ} (os:Odd s) (ov:Odd v)
    (hit:∀t:ℕ,T^[i] (a+s*t)=T^[j] (b+v*t)):i=j ∧ s=v ∧ a=b:=by
  have l:=arbitrarily os hit
  have r:=arbitrarily ov (fun t=>(hit t).symm)
  have eq:=Nat.le_antisymm (coeff l) (coeff r)
  have poweq:=congrArg (fun n:ℕ=>n.factorization 2) eq
  rw [twos _ ov,twos _ os] at poweq
  subst j
  have sl:=Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i) eq
  subst v
  obtain ⟨t,_,left⟩:=l 0
  obtain ⟨u,_,right⟩:=r 0
  have b1:=Nat.le_of_add_le_add_right left
  have b2:=Nat.le_of_add_le_add_right right
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.le_antisymm b2 b1)⟩
theorem normalize {F G:ℕ→ℕ} {a s b v I J i j:ℕ} (os:Odd s) (ov:Odd v)
    (first:∀t,T^[I] (F t)=a+s*t) (second:∀t,T^[J] (G t)=b+v*t)
    (hit:∀t,T^[i] (F t)=T^[j] (G t)):
    J+i=I+j ∧ s=v ∧ a=b:=by
  apply fixed os ov
  intro t
  rw [←first t,←second t,←Function.iterate_add_apply,←Function.iterate_add_apply,
    show J+i+I=(I+J)+i by omega,show I+j+J=(I+J)+j by omega,
    Function.iterate_add_apply,Function.iterate_add_apply,hit t]
  simp only [Function.iterate_add_apply]
#print axioms normalize
#print axioms fixed
end CollatzConjecture.WalletWholeAffineRigidity

namespace CollatzConjecture.WalletUnorderedPorts
open WalletWholeAffineRigidity (no_shrink even_run)
local notation "T" => shortcutStep
structure Port where
  a:ℕ
  s:ℕ
  j:ℕ
  odd:Odd s
  deriving DecidableEq
def raw (p:Port) (t:ℕ):ℕ:=p.a+p.s*t
def out (t:ℕ) (p:Port):ℕ:=T^[p.j] (raw p t)
def slope (H:ℕ) (p:Port):ℕ:=2^(H-p.j)*p.s
def base (H:ℕ) (p:Port):ℕ:=2^(H-p.j)*p.a
def score (H t:ℕ) (p:Port):ℕ:=base H p+slope H p*t
theorem bound {p:Port} {H:ℕ} (le:p.j≤H) (t:ℕ):
    score H t p≤2^H*out t p:=by
  have pow:2^(H-p.j)*2^p.j=(2^H:ℕ):=by rw [←pow_add,Nat.sub_add_cancel le]
  calc
    _=2^(H-p.j)*raw p t:=by unfold score slope base raw;ring
    _≤2^(H-p.j)*(2^p.j*out t p):=Nat.mul_le_mul_left _ (no_shrink _ _)
    _=_:=by rw [←Nat.mul_assoc,pow]
theorem attained {p:Port} {H:ℕ} (le:p.j≤H) {t k:ℕ} (hit:raw p t=2^p.j*k):
    score H t p=2^H*out t p:=by
  have pow:2^(H-p.j)*2^p.j=(2^H:ℕ):=by rw [←pow_add,Nat.sub_add_cancel le]
  calc
    _=2^(H-p.j)*raw p t:=by unfold score slope base raw;ring
    _=2^H*k:=by rw [hit,←Nat.mul_assoc,pow]
    _=_:=by unfold out;rw [hit,even_run]
private theorem ord {j m:ℕ} (hm:Odd m):(2^j*m).factorization 2=j:=by
  rw [Nat.factorization_mul (by positivity) hm.pos.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hm.not_two_dvd_nat]
  simp [Nat.factorization_pow,Nat.Prime.factorization_self Nat.prime_two]
theorem separate {p q:Port} {H K:ℕ} (hp:p.j≤H) (hq:q.j≤H) (bp:base H p<K) (bq:base H q<K)
    (ne:p≠q) (order:score H K p ≤ score H K q) {t:ℕ} (large:K≤t):
    score H t p < score H t q:=by
  have div (v:Port) (bd:base H v<K):score H K v/K=slope H v:=by
    unfold score;rw [Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt bd,Nat.zero_add]
  have le:=Nat.div_le_div_right (c:=K) order
  rw [div p bp,div q bq] at le
  rcases lt_or_eq_of_le le with low|same
  · have gap:=Nat.mul_le_mul_right t (show slope H p+1 ≤ slope H q by omega)
    rw [Nat.add_mul,Nat.one_mul] at gap;unfold score;omega
  · have eq:base H p≠base H q:=by
      intro be
      have ix:=congrArg (fun n:ℕ=>n.factorization 2) same
      unfold slope at ix same;rw [ord p.odd,ord q.odd] at ix
      have clk:p.j=q.j:=by omega
      unfold base at be
      rw [clk] at same be
      have ss:=Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) same
      have aa:=Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) be
      exact ne (by cases p;cases q;congr)
    unfold score at order ⊢;rw [same] at order ⊢;omega
theorem bounded_root {s:ℕ} (os:Odd s) (a j:ℕ):∃r<2^j,∃k,a+s*r=2^j*k:=by
  induction j with
  | zero=>exact ⟨0,by decide,a,by simp⟩
  | succ j ih=>
    obtain ⟨r,rb,k,e⟩:=ih
    obtain ⟨u,hs⟩:=os
    rcases Nat.even_or_odd k with ⟨m,hm⟩|⟨m,hm⟩
    · refine ⟨r,by rw [pow_succ];omega,m,?_⟩;rw [e,hm,pow_succ];ring
    · refine ⟨r+2^j,by rw [pow_succ];omega,m+u+1,?_⟩;rw [Nat.mul_add,←Nat.add_assoc,e,hm,hs,pow_succ];ring
theorem gap {p:Port} {H K:ℕ} (hp:p.j≤H) (bp:base H p<K) (others:Multiset Port)
    (details:∀q∈others,q.j≤H ∧ base H q<K ∧ p≠q ∧ score H K p ≤ score H K q):
    ∃r<2^p.j,∀n,∀q∈others,out (K+r+2^p.j*n) p<out (K+r+2^p.j*n) q:=by
  obtain ⟨r,rb,k,eq⟩:=bounded_root p.odd (p.a+p.s*K) p.j
  refine ⟨r,rb,?_⟩
  intro n q mem
  obtain ⟨hq,bq,ne,ord⟩:=details q mem
  let t:=K+r+2^p.j*n
  have hit:raw p t=2^p.j*(k+p.s*n):=by
    unfold raw;dsimp [t];rw [Nat.mul_add,Nat.mul_add,←Nat.add_assoc,←Nat.add_assoc,eq];ring
  have strict:=separate hp hq bp bq ne ord (t:=t) (by dsimp [t];omega)
  rw [attained hp hit] at strict
  exact Nat.lt_of_mul_lt_mul_left (strict.trans_le (bound hq _))
#print axioms gap
end CollatzConjecture.WalletUnorderedPorts

namespace CollatzConjecture.WalletPortFingerprint
open WalletUnorderedPorts (Port score base gap out)
def Bad (H K:ℕ) (A B:Multiset Port):Prop:=∃j≤H,∃r<2^j,∀n,A.map (out (K+r+2^j*n))≠B.map (out (K+r+2^j*n))
private theorem witness {H K:ℕ} {A B:Multiset Port} {p:Port} (mem:p∈A)
    (hp:p.j≤H) (bp:base H p<K)
    (other:∀q∈B,q.j≤H ∧ base H q<K ∧ p≠q ∧ score H K p ≤ score H K q):Bad H K A B:=by
  obtain ⟨r,rb,sm⟩:=gap hp bp B other
  refine ⟨p.j,hp,r,rb,?_⟩;intro n eq
  have chosen:=Multiset.mem_map_of_mem (out (K+r+2^p.j*n)) mem
  rw [eq] at chosen
  obtain ⟨q,qm,match_⟩:=Multiset.mem_map.mp chosen
  exact (sm n q qm).ne' match_
theorem distinguish (A B:Multiset Port) {H K:ℕ}
    (data:∀p∈A+B,p.j≤H ∧ base H p<K) (ne:A≠B):Bad H K A B:=by
  classical
  by_cases overlap:∃p,p∈A ∧ p∈B
  · obtain ⟨p,pa,pb⟩:=overlap
    obtain ⟨A',rfl⟩:=Multiset.exists_cons_of_mem pa
    obtain ⟨B',rfl⟩:=Multiset.exists_cons_of_mem pb
    have small:∀v∈A'+B',v.j≤H ∧ base H v<K:=by
      intro v h;apply data v;simpa only [Multiset.mem_add,Multiset.mem_cons] using
        (show (v=p ∨ v∈A') ∨ (v=p ∨ v∈B') from (Multiset.mem_add.mp h).imp Or.inr Or.inr)
    obtain ⟨j,jb,r,rb,fail⟩:=distinguish A' B' small (fun eq=>ne (congrArg (Multiset.cons p) eq))
    exact ⟨j,jb,r,rb,fun n eq=>fail n (by simpa only [Multiset.map_cons,Multiset.cons_inj_right] using eq)⟩
  · have exists_:(A+B).toFinset.Nonempty:=by
      by_contra no
      have abs:∀p,p∉A+B:=fun p h=>no ⟨p,Multiset.mem_toFinset.mpr h⟩
      have a:=Multiset.eq_zero_of_forall_notMem (s:=A) (fun p h=>abs p (Multiset.mem_add.mpr (Or.inl h)))
      have b:=Multiset.eq_zero_of_forall_notMem (s:=B) (fun p h=>abs p (Multiset.mem_add.mpr (Or.inr h)))
      exact ne (a.trans b.symm)
    obtain ⟨p,mem,least⟩:=Finset.exists_min_image (A+B).toFinset (score H K) exists_
    have total:=Multiset.mem_toFinset.mp mem
    have bounds:=data p total
    rcases Multiset.mem_add.mp total with left|right
    · apply witness left bounds.1 bounds.2
      intro q h;have m:=Multiset.mem_add.mpr (Or.inr h : q∈A ∨ q∈B)
      exact ⟨(data q m).1,(data q m).2,fun e=>overlap ⟨p,left,e ▸ h⟩,least _ (Multiset.mem_toFinset.mpr m)⟩
    · have fail:Bad H K B A:=by
        apply witness right bounds.1 bounds.2
        intro q h;have m:=Multiset.mem_add.mpr (Or.inl h : q∈A ∨ q∈B)
        exact ⟨(data q m).1,(data q m).2,fun e=>overlap ⟨p,e ▸ h,right⟩,least _ (Multiset.mem_toFinset.mpr m)⟩
      obtain ⟨j,jb,r,rb,fail⟩:=fail
      exact ⟨j,jb,r,rb,fun n eq=>fail n eq.symm⟩
termination_by A.card
decreasing_by decreasing_tactic
theorem finite_test {A B:Multiset Port} {H K:ℕ} (data:∀p∈A+B,p.j≤H ∧ base H p<K):
    A=B ↔ ∀r<2^H,A.map (out (K+r))=B.map (out (K+r)):=by
  constructor
  · intro e r _;rw [e]
  · intro pass;by_contra ne
    obtain ⟨j,le,r,rb,fail⟩:=distinguish _ _ data ne
    apply fail 0
    simpa only [Nat.mul_zero,Nat.add_zero] using pass r (rb.trans_le (Nat.pow_le_pow_right (by decide) le))
#print axioms distinguish
#print axioms finite_test
end CollatzConjecture.WalletPortFingerprint

namespace CollatzConjecture.WalletInitialMultisets
open WalletUnorderedPorts (Port out base)
local notation "T" => shortcutStep
structure Raw where
  a:ℕ
  s:ℕ
  odd:Odd s
  height:ℕ
  clock:ℕ
def argument (p:Raw) (t:ℕ):ℕ:=p.a+2^p.height*(p.s*t)
def observe (t:ℕ) (p:Raw):ℕ:=T^[p.clock] (argument p t)
def normalized (pad:ℕ) (p:Raw):Port:=
  ⟨T^[p.height] p.a,3^(shortcutOddCount p.height p.a)*p.s,pad+p.clock-p.height,
    (show Odd (3^(shortcutOddCount p.height p.a)) from (by decide:Odd 3).pow).mul p.odd⟩
def seed (p:Raw):ℕ×ℕ:=(T^[p.height] p.a,3^(shortcutOddCount p.height p.a)*p.s)
theorem transfer {p:Raw} {pad:ℕ} (hp:p.height≤pad) (t:ℕ):
    out t (normalized pad p)=T^[pad] (observe t p):=by
  have start:T^[p.height] (argument p t)=T^[p.height] p.a+(3^(shortcutOddCount p.height p.a)*p.s)*t:=by
    unfold argument;rw [shortcutIterate_add_pow,shortcutSlope_eq_three_pow];ring
  unfold out WalletUnorderedPorts.raw normalized observe
  dsimp
  rw [←start,←Function.iterate_add_apply,←Function.iterate_add_apply,
    show pad+p.clock-p.height+p.height=pad+p.clock by omega]
theorem necessary (A B:Multiset Raw) {pad H K:ℕ}
    (depth:∀p∈A+B,p.height≤pad)
    (size:∀p∈A+B,(normalized pad p).j≤H ∧ base H (normalized pad p)<K)
    (pass:∀r<2^H,A.map (observe (K+r))=B.map (observe (K+r))):
    A.map seed=B.map seed:=by
  have detail:∀p∈A.map (normalized pad)+B.map (normalized pad),p.j≤H ∧ base H p<K:=by
    intro p hp;rw [←Multiset.map_add] at hp
    obtain ⟨v,m,rfl⟩:=Multiset.mem_map.mp hp;exact size v m
  have ready: A.map (normalized pad)=B.map (normalized pad):=by
    apply (WalletPortFingerprint.finite_test detail).mpr
    intro r rb
    have tab (L:Multiset Raw) (hl:∀p∈L,p.height≤pad):
        (L.map (normalized pad)).map (out (K+r))=(L.map (observe (K+r))).map (T^[pad]):=by
      rw [Multiset.map_map,Multiset.map_map]
      apply Multiset.map_congr rfl
      intro p h;exact transfer (hl p h) _
    rw [tab A (fun p h=>depth p (Multiset.mem_add.mpr (Or.inl h))),
        tab B (fun p h=>depth p (Multiset.mem_add.mpr (Or.inr h))),pass r rb]
  have copy:=congrArg (fun t:Multiset Port=>t.map fun p=>(p.a,p.s)) ready
  have e:(fun p:Port=>(p.a,p.s)) ∘ normalized pad=seed:=by funext t;rfl
  simpa only [Multiset.map_map,e] using copy
#print axioms necessary
end CollatzConjecture.WalletInitialMultisets
