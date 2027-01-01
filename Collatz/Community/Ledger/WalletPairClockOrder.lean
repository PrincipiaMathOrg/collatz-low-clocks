import Collatz.Community.Ledger.WalletParentDistanceBook
namespace CollatzConjecture.WalletPairLinearFloor
open PairedWalk (State lo hi)
open WalletMergerEnvelopes (Reach grade)
theorem signed {n:ℕ} {s:State} (hit:Reach n s) : -(3:ℤ)^n<s.2 ∧ s.2<3^n :=by
  induction n generalizing s with
  | zero=>change s=(0,0) at hit;subst s;decide
  | succ n ih=>
    obtain ⟨k,c⟩:=s
    change -(3:ℤ)^(n+1)<c ∧ c<(3:ℤ)^(n+1)
    rw [pow_succ]
    have P:0<(3:ℤ)^n:=by positivity
    rcases hit with h|h
    · have lw:=ih h
      by_cases ev:c%2=0 <;> simp only [lo,ev,if_true,if_false] at lw <;> omega
    · have lw:=ih h
      have lev:=grade h
      by_cases ev:c%2=0
      · simp only [hi,ev,if_true] at lw lev
        have bound:(3:ℤ)^k≤3^n:=pow_le_pow_right₀ (by decide) lev
        have pp:0<(3:ℤ)^k:=by positivity
        omega
      · by_cases z:k=0
        · subst k;simp only [hi,ev,if_false,if_true] at lw;omega
        · simp only [hi,ev,z,if_false] at lw lev
          have bound:(3:ℤ)^(k-1)≤3^n:=pow_le_pow_right₀ (by decide) lev
          have p:0<(3:ℤ)^(k-1):=by positivity
          omega
theorem both {n k:ℕ} {c:ℤ} (hit:Reach n (k,c)) : k≤n ∧ c.natAbs+1≤3^n :=by
  refine ⟨grade hit,?_⟩
  have lr:=signed hit
  change -(3:ℤ)^n<c ∧ c<3^n at lr
  have b:|c|<(3:ℤ)^n:=(abs_lt.mpr lr)
  rw [←Int.natCast_natAbs] at b
  exact_mod_cast b
end CollatzConjecture.WalletPairLinearFloor
namespace CollatzConjecture.WalletPairForcing
open PairedWalk (State lo hi)
inductive Walk : ℕ→State→State→Prop
 | zero (s) : Walk 0 s s
 | low {n s t} : Walk n (lo s) t→Walk (n+1) s t
 | high {n s t} : Walk n (hi s) t→Walk (n+1) s t
theorem join {i j a b c} (left:Walk i a b) (right:Walk j b c) : Walk (j+i) a c :=by
  induction left with
  | zero=>exact right
  | low _ ih=>exact Walk.low (ih right)
  | high _ ih=>exact Walk.high (ih right)
theorem toReach {i a} (path:Walk i a (0,0)) : WalletMergerEnvelopes.Reach i a :=by
  generalize hz : ((0,0):State)=z at path
  induction path with
  | zero=>exact hz.symm
  | low _ ih=>exact Or.inl (ih hz)
  | high _ ih=>exact Or.inr (ih hz)
theorem odd_near (n k:ℕ) (c:ℤ) (miss:¬(2:ℤ)^n∣c) :
    ∃ d<n,∃ z:ℤ,Walk d (k,c) (k,z) ∧ z%2=1 :=by
  induction n generalizing c with
  | zero=>simp at miss
  | succ n ih=>
    by_cases ev:c%2=0
    · have x:2*(c/2)=c:=by omega
      have nd:¬(2:ℤ)^n∣c/2:=by
        rintro ⟨t,eq⟩;apply miss;refine ⟨t,?_⟩;rw [←x,eq,pow_succ'];ring
      obtain ⟨d,lt,z,path,last⟩:=ih _ nd
      refine ⟨d+1,by omega,z,Walk.low ?_,last⟩
      simpa only [lo,ev,if_true] using path
    · exact ⟨0,by omega,c,Walk.zero _,by omega⟩
theorem drop (k v:ℕ) (c:ℤ) (miss:¬(2:ℤ)^(v+1)∣3^(k+1)-1) :
    ∃ d≤v+1,∃ z:ℤ,Walk d (k+1,c) (k,z) :=by
  have finish (w:ℤ) (od:w%2=1) : Walk 1 (k+1,w) (k,(w-3^k)/2):=by
    apply Walk.high
    simp only [hi,show w%2≠0 by omega,if_false,Nat.succ_ne_zero,Nat.add_one_sub_one]
    exact Walk.zero _
  by_cases hd:(2:ℤ)^(v+1)∣c
  · obtain ⟨m,hm⟩:=hd
    have ev:c%2=0:=by rw [hm,pow_succ',mul_assoc];omega
    let z:ℤ:=(3*c+1-3^(k+1))/2
    have po:Odd ((3:ℤ)^(k+1)):=(by decide:Odd (3:ℤ)).pow
    have zz:2*z=3*c+1-3^(k+1):=by obtain ⟨a,ha⟩:=po;dsimp [z];omega
    have fail:¬(2:ℤ)^v∣z:=by
      rintro ⟨a,eq⟩
      apply miss;refine ⟨3*m-a,?_⟩
      calc
        _=3*c-2*z:=by omega
        _=_:=by rw [hm,eq,pow_succ'];ring
    obtain ⟨d,lt,w,reach,od⟩:=odd_near v (k+1) z fail
    refine ⟨(1+d)+1,by omega,(w-3^k)/2,Walk.high ?_⟩
    have h:=join reach (finish w od)
    simpa only [hi,ev,if_true,z] using h
  · obtain ⟨d,lt,w,p,od⟩:=odd_near (v+1) (k+1) c hd
    exact ⟨1+d,by omega,_,join p (finish w od)⟩
end CollatzConjecture.WalletPairForcing
namespace CollatzConjecture.WalletPairZeroCycle
open WalletPairForcing (Walk join)
open PairedWalk (lo hi)
theorem halves (q k:ℕ) (z:ℤ) : Walk q (k,2^q*z) (k,z) := by
  induction q with
  | zero=>simpa using Walk.zero (k,z)
  | succ q ih=>
    apply Walk.low
    simpa [lo,pow_succ',mul_assoc] using ih
theorem odd_part {r:ℤ} (non:r≠0) : ∃ q:ℕ,∃ w:ℤ,r=2^q*w ∧ w%2=1 :=by
  obtain ⟨q,m,⟨t,ht⟩,hm⟩:=Nat.exists_eq_two_pow_mul_odd (show r.natAbs≠0 by omega)
  have h:(r.natAbs:ℤ)=2^q*(m:ℤ):=by exact_mod_cast hm
  have o:(m:ℤ)=2*(t:ℤ)+1:=by exact_mod_cast ht
  by_cases hr:0≤r
  · exact ⟨q,m,by omega,by omega⟩
  · exact ⟨q,-(m:ℤ),by rw [mul_neg];omega,by omega⟩
theorem odd_cycle {c:ℤ} (odd:c%2=1) :
    ∃ q:ℕ,∃ s:ℤ,Walk (q+3) (0,c) (0,s) ∧
       2^q*max 1 s.natAbs≤c.natAbs ∧ (s=0 ∨ 2*s.natAbs ≤ c.natAbs) :=by
  let x:=if c%4=1 then c else -c
  have hx:x%4=1:=by dsimp [x];split <;> omega
  have ab:x.natAbs=c.natAbs:=by dsimp [x];split <;> simp
  let r:ℤ:=(3*x+1)/4
  have eq:4*r=3*x+1:=by dsimp [r];omega
  have nz:r≠0:=by omega
  obtain ⟨q,w,hw,ow⟩:=odd_part nz
  let s:ℤ:=(w-1)/2
  have ws:2*s=w-1:=by dsimp [s];omega
  have P:(0:ℤ)<2^q:=by positivity
  have first:Walk 2 (0,c) (1,r):=by
    by_cases plus:c%4=1
    · apply Walk.low
      simp only [lo,show c%2≠0 by omega,ite_false,Nat.zero_add]
      apply Walk.low
      have cc:2*r=(3*c+1)/2:=by dsimp [x] at eq;simp [plus] at eq;omega
      simp only [lo,show (3*c+1)/2%2=0 by omega,ite_true]
      rw [←cc,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ)≠0)]
      exact Walk.zero _
    · apply Walk.high
      simp only [hi,show c%2≠0 by omega,ite_false,ite_true]
      apply Walk.low
      have cc:2*r=(1-3*c)/2:=by dsimp [x] at eq;simp [plus] at eq;omega
      simp only [lo,show (1-3*c)/2%2=0 by omega,ite_true]
      rw [←cc,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ)≠0)]
      exact Walk.zero _
  have middle:Walk q (1,r) (1,w):=hw ▸ halves q 1 w
  have last:Walk 1 (1,w) (0,s):=by
    apply Walk.high
    simp only [hi,show w%2≠0 by omega,ite_false,Nat.one_ne_zero,Nat.reduceSub,pow_zero]
    exact Walk.zero _
  refine ⟨q,s,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using join first (join middle last),?_,?_⟩
  have aw:w.natAbs≤r.natAbs:=by
    rw [hw,Int.natAbs_mul,Int.natAbs_pow];simpa using Nat.le_mul_of_pos_left w.natAbs (show 0<2^q by positivity)
  · have b:max 1 s.natAbs≤w.natAbs:=by omega
    have step:=Nat.mul_le_mul_left (2^q) b
    have a:r.natAbs=(2:ℕ)^q*w.natAbs:=by rw [hw,Int.natAbs_mul,Int.natAbs_pow];rfl
    omega
  · have aw:w.natAbs≤r.natAbs:=by
      rw [hw,Int.natAbs_mul,Int.natAbs_pow];simpa using Nat.le_mul_of_pos_left w.natAbs (show 0<2^q by positivity)
    by_cases pos:0≤w
    · have rp:0≤r:=hw ▸ mul_nonneg P.le pos
      by_cases ss : (0 ≤ s) <;> omega
    · have rn:r≤0:=hw ▸ mul_nonpos_of_nonneg_of_nonpos P.le (by omega)
      by_cases ss : (0 ≤ s) <;> omega
end CollatzConjecture.WalletPairZeroCycle
namespace CollatzConjecture.WalletPairZeroTime
open WalletPairForcing (Walk join)
theorem zero_time (n:ℕ) (c:ℤ) (small:c.natAbs<2^n) : ∃ d≤4*n,Walk d (0,c) (0,0) :=by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih=>
    by_cases cz:c=0
    · subst c;exact ⟨0,by omega,Walk.zero _⟩
    have pos:0<n:=by
      by_contra! bad
      have eq:n=0:=by omega
      rw [eq,pow_zero] at small
      omega
    have prev:n-1+1=n:=by omega
    have power:2^n=(2:ℕ)^(n-1)*2:=by conv_lhs=>rw [←prev,pow_succ]
    by_cases even:c%2=0
    · have ce:2*(c/2)=c:=by omega
      have b:(c/2).natAbs<2^(n-1):=by rw [power] at small;omega
      obtain ⟨d,dl,w⟩:=ih (n-1) (by omega) (c/2) b
      refine ⟨d+1,by omega,Walk.low ?_⟩
      simpa [PairedWalk.lo,even] using w
    · obtain ⟨q,z,path,b,s⟩:=WalletPairZeroCycle.odd_cycle (by omega:c%2=1)
      have hq:(2:ℕ)^q≤c.natAbs:=(Nat.le_mul_of_pos_right (2^q) (by omega:max 1 z.natAbs>0)).trans b
      have qlt:q<n:=by
        by_contra! nq
        have:=pow_le_pow_right₀ (by decide:1≤(2:ℕ)) nq
        omega
      by_cases zz:z=0
      · subst z;exact ⟨q+3,by omega,path⟩
      let a:=max 1 q
      have ap:0<a:=by dsimp [a];omega
      have an:a≤n:=by dsimp [a];omega
      have ab:z.natAbs<2^(n-a):=by
        by_cases qz:q=0
        · have hh:a=1:=by simp [a,qz]
          rw [hh];rw [power] at small;omega
        · have aq:a=q:=by dsimp [a];omega
          rw [aq]
          have ee:(2:ℕ)^n=2^q*2^(n-q):=by rw [←pow_add];congr 1;omega
          have hmul:2^q*z.natAbs≤c.natAbs:=(Nat.mul_le_mul_left _ (le_max_right _ _)).trans b
          rw [ee] at small
          exact Nat.lt_of_mul_lt_mul_left (hmul.trans_lt small)
      obtain ⟨d,db,w⟩:=ih (n-a) (by omega) z ab
      exact ⟨d+(q+3),by dsimp [a] at *;omega,join path w⟩
end CollatzConjecture.WalletPairZeroTime
namespace CollatzConjecture.WalletPairGradeTime
open WalletPairForcing (Walk join)
open Nat
theorem odd_three (a:ℕ) : 3^(2*a+1)%4=3 :=by
  induction a with
  | zero=>decide
  | succ a ih=>
    rw [show 2*(a+1)+1=2*a+1+2 by omega,pow_add,Nat.mul_mod,ih]
    decide
theorem force {j:ℕ} (pos:0<j) :
    ∃ v:ℕ, v≤1+(if j%2=0 then 1 else 0)+multiplicity 2 j ∧ ¬ (2:ℤ)^(v+1)∣3^j-1 :=by
  let v:=multiplicity 2 (3^j-1)
  have large:=Nat.one_lt_pow (a:=3) (n:=j) (by omega) (by decide)
  have notdvd:¬(2:ℕ)^(v+1)∣3^j-1:=pow_succ_multiplicity_not_dvd (by omega)
  refine ⟨v,?_,?_⟩
  · by_cases ev:j%2=0
    · have f:=Nat.multiplicity_pow_two_sub_one (x:=3) (n:=j) (by decide) (by decide) (by omega) ⟨j/2,by omega⟩
      rw [show multiplicity 2 (3+1) = 2 from multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),
          show multiplicity 2 (3-1:ℕ) = 1 from multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)] at f
      dsimp [v];simp [ev];omega
    · have r:=odd_three (j/2)
      rw [show 2*(j/2)+1=j by omega] at r
      have upper:¬4∣3^j-1:=by omega
      have hm:v=1:=multiplicity_eq_of_dvd_of_not_dvd (by omega) upper
      rw [hm];omega
  · have bz:=mt Int.ofNat_dvd.mp notdvd
    simpa only [Nat.cast_sub large.le,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using bz
theorem grade_time (k:ℕ) (c:ℤ) :
    ∃ d≤2*k+k/2+multiplicity 2 k.factorial,∃ z:ℤ,Walk d (k,c) (0,z) :=by
  induction k generalizing c with
  | zero=>exact ⟨0,by omega,c,Walk.zero _⟩
  | succ k ih=>
    obtain ⟨v,vl,miss⟩:=force (j:=k+1) (by omega)
    obtain ⟨d,dl,z,w⟩:=WalletPairForcing.drop k v c miss
    obtain ⟨h,hl,u,p⟩:=ih z
    refine ⟨h+d,?_,u,join w p⟩
    rw [Nat.factorial_succ,Nat.multiplicity_mul (by omega) (Nat.factorial_ne_zero _)]
    split at vl <;> omega
theorem linear (k:ℕ) (c:ℤ) : ∃ d,2*d≤7*k ∧ ∃ z:ℤ,Walk d (k,c) (0,z) :=by
  obtain ⟨d,dl,p⟩:=grade_time k c
  have:=multiplicity_factorial_le 2 k
  exact ⟨d,by omega,p⟩
end CollatzConjecture.WalletPairGradeTime
namespace CollatzConjecture.WalletPairShortest
open WalletPairForcing (Walk join toReach)
open PairedWalk (State lo hi)
open WalletMergerEnvelopes (Reach)
def size (s:State) : ℕ := s.2.natAbs+3^s.1
theorem one (s:State) : size (lo s)≤4*size s ∧ size (hi s)≤4*size s :=by
  obtain ⟨k,c⟩:=s
  have p:0<(3:ℕ)^k:=by positivity
  have h:(0:ℤ)<3^k:=by positivity
  have pz:((3:ℕ)^k:ℤ)=3^k:=by norm_cast
  have pz':((3:ℕ)^(k-1):ℤ)=3^(k-1):=by norm_cast
  have less:(3:ℕ)^(k-1)≤3^k:=pow_le_pow_right₀ (by decide) (by omega)
  by_cases ev:c%2=0
  · simp only [size,lo,hi,ev,ite_true];omega
  · cases k with
    | zero=>simp only [size,lo,hi,ev,ite_false,ite_true,pow_zero,Nat.zero_add,pow_one];omega
    | succ k=>simp only [size,lo,hi,ev,ite_false,Nat.succ_ne_zero,Nat.add_one_sub_one,pow_succ] at *;omega
theorem along {n a b} (w:Walk n a b) : size b≤2^(2*n)*size a :=by
  induction w with
  | zero=>simp
  | @low n x y w ih=>
    have le:=Nat.mul_le_mul_left (2^(2*n)) (one x).1
    simpa only [show 2*(n+1)=2*n+2 by omega,pow_add,show (2:ℕ)^2=4 by decide,Nat.mul_assoc] using ih.trans le
  | @high n x y w ih=>
    have le:=Nat.mul_le_mul_left (2^(2*n)) (one x).2
    simpa only [show 2*(n+1)=2*n+2 by omega,pow_add,show (2:ℕ)^2=4 by decide,Nat.mul_assoc] using ih.trans le
theorem upper {k n:ℕ} {c:ℤ} (width:c.natAbs+3^k<2^n) :
    ∃ d,2*d≤63*k+8*n ∧ Reach d (k,c) :=by
  obtain ⟨h,ht,z,p⟩:=WalletPairGradeTime.linear k c
  have a:=along p
  change z.natAbs+3^0≤2^(2*h)*(c.natAbs+3^k) at a
  have b: z.natAbs < 2^(2*h+n):=by
    rw [pow_add]
    have m:=Nat.mul_lt_mul_of_pos_left width (show 0<2^(2*h) by positivity)
    omega
  obtain ⟨i,il,q⟩:=WalletPairZeroTime.zero_time (2*h+n) z b
  exact ⟨i+h,by omega,toReach (join p q)⟩
theorem origin : Reach 0 (0,0) :=rfl
end CollatzConjecture.WalletPairShortest
namespace CollatzConjecture.WalletPairDistance
open WalletMergerEnvelopes (Reach)
theorem finite_width (k:ℕ) (c:ℤ) :
    ∃ d,2*d≤79*k+8*Nat.log 2 (1+c.natAbs)+16 ∧ Reach d (k,c) :=by
  let h:=Nat.log 2 (1+c.natAbs)
  have small:=Nat.lt_pow_succ_log_self (by decide:1<2) (1+c.natAbs)
  have b:c.natAbs<2^(2*k+h+1):=by
    have le:(2:ℕ)^(h+1)≤2^(2*k+h+1):=pow_le_pow_right₀ (by decide) (by omega)
    change 1+c.natAbs<2^(h+1) at small
    omega
  have p:(3:ℕ)^k≤2^(2*k):=by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
  have p':(3:ℕ)^k≤2^(2*k+h+1):=p.trans (pow_le_pow_right₀ (by decide) (by omega))
  have width:c.natAbs+3^k<2^(2*k+h+2):=by rw [pow_succ];omega
  obtain ⟨d,dl,hit⟩:=WalletPairShortest.upper width
  exact ⟨d,by dsimp [h] at dl;omega,hit⟩
theorem exists_reach (k:ℕ) (c:ℤ) : ∃ d,Reach d (k,c) :=by
  obtain ⟨d,_,p⟩:=finite_width k c;exact ⟨d,p⟩
noncomputable def distance (k:ℕ) (c:ℤ) : ℕ :=by classical exact Nat.find (exists_reach k c)
theorem reaches (k:ℕ) (c:ℤ) : Reach (distance k c) (k,c) :=by
  classical exact Nat.find_spec (exists_reach k c)
theorem minimal {k d:ℕ} {c:ℤ} (hit:Reach d (k,c)) : distance k c≤d :=by
  classical exact Nat.find_min' (exists_reach k c) hit
theorem origin_iff {k:ℕ} {c:ℤ} : distance k c=0 ↔ k=0 ∧ c=0 :=by
  constructor
  · intro z;have w:=reaches k c;rw [z] at w;exact Prod.mk.inj w
  · rintro ⟨rfl,rfl⟩;exact Nat.eq_zero_of_le_zero (minimal WalletPairShortest.origin)
theorem bounds (k:ℕ) (c:ℤ) :
    k≤distance k c ∧ c.natAbs+1≤3^(distance k c) ∧
    2*(distance k c)≤79*k+8*Nat.log 2 (1+c.natAbs)+16 :=by
  obtain ⟨k₀,c₀⟩:=WalletPairLinearFloor.both (reaches k c)
  obtain ⟨d,upper,hit⟩:=finite_width k c
  have:=minimal hit
  exact ⟨k₀,c₀,by omega⟩
end CollatzConjecture.WalletPairDistance
#print axioms CollatzConjecture.WalletPairDistance.bounds
#print axioms CollatzConjecture.WalletPairDistance.origin_iff
