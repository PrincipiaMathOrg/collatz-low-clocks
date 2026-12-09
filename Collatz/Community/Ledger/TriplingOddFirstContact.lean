import Collatz.Community.Ledger.TriplingTwoSiteVisitorFloors
import Collatz.Ledger.TriplingShallowAdaptive

/-! Bounded first contacts on the secondary clock-two progression.
The signed binary centers separate the two physical arms at independent clocks.
At the ternary center, a strictly negative integral origin cannot reach the
upper path at interval price. An admitted gate is checked at its first reverse
prefix with one more odd step than the native prefix. The two possible integer
gate centers and their complete forward paths control all subsequent clocks. -/
namespace CollatzConjecture.TriplingOddFirstContact
open Function
open private nodes scaled_affine_lift from Collatz.Community.Ledger.TriplingTwoSiteVisitorFloors
open private ones from Collatz.Community.Ledger.TriplingTwoSiteVisitorFloors

private def offs : ℕ→List ℕ
  | 0=>[1]
  | 1=>[2]
  | 2=>[3,4]
  | 3=>[6,8]
  | 4=>[11,12,16]
  | 5=>[15,22,24,32]
  | 6=>[29,30,43,44,48,64]
  | 7=>[39,58,59,60,86,88,96,128]
  | _=>[]

private def anchor (t b : ℕ) : ℤ := 2531-(2:ℤ)^(8-t)*b

private def short (t d p j : ℕ) (z : ℤ) : Prop :=
    let den:=(2:ℤ)^(8-t-d)
    (9*9^j:ℤ)∣z+(j:ℤ)*den-9^j*den →
    2187*2^(t+d+1)≤2048*9^j*3^(p+1) →
    z+(j:ℤ)*den=9^j*den

private instance (t d p j : ℕ) (z : ℤ) : Decidable (short t d p j z) := by
  unfold short;infer_instance

private def long (t d p j h : ℕ) (z : ℤ) : Prop :=
    let s:=10*9^j-j
    ((shortcutStep^[h] s:ℕ):ℤ)=z →
      2048*9^j*3^(p+ones 1 h (s:ℤ)+1) ≤ 2187*2^(t+d+h+1)

private instance (t d p j h : ℕ) (z : ℤ) : Decidable (long t d p j h z) := by
  unfold long;infer_instance

private def good (t b d : ℕ) (z : ℤ) (p : ℕ) : Prop :=
    0<z ∧ z*3^p≤anchor t b ∧ (d<8-t → ∀ j:Fin 2, short t d p j z) ∧
    (d=8-t → 0<z ∧ ∀ j:Fin 2, ∀ h:Fin 24, long t d p j h z)

private instance (t b d : ℕ) (z : ℤ) (p : ℕ) : Decidable (good t b d z p) := by unfold good;infer_instance

private def check (t b : ℕ) : Bool :=
    (List.range (8-t+1)).all fun d=>(nodes (8-t) (anchor t b) d).all
       fun (z,p)=>decide (good t b d z p)

private theorem proof : ∀ t:Fin 8,(offs t).all (check t)=true := by decide +kernel
private theorem valid {t b d p : ℕ} {z : ℤ} (ht:t≤7) (hb:b∈offs t)
    (hd:d≤8-t) (hz:(z,p)∈nodes (8-t) (anchor t b) d) : good t b d z p := by
  have h:=List.all_eq_true.mp (proof ⟨t,by omega⟩) b hb
  change check t b=true at h
  have hh:=List.all_eq_true.mp h d (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp hh (z,p) hz)

open private seed scaledStep physical_iterate ones_append cycleAt from Collatz.Community.Ledger.TriplingTwoSiteVisitorFloors
private theorem unbounded {t b j z d : ℕ} {a : ℤ} (ht:t≤7) (hb:b∈offs t)
    (mem:(a,z)∈nodes (8-t) (anchor t b) (8-t)) (hj:j≤1)
    (hit:((shortcutStep^[d] (10*9^j-j):ℕ):ℤ)=a) :
    2048*9^j*3^(z+ones 1 d ((10*9^j-j:ℕ):ℤ)+1) ≤2187*2^(t+(8-t)+d+1) := by
  induction d using Nat.strong_induction_on with
  | ind h ih =>
    by_cases hh:h<24
    · exact ((valid ht hb (Nat.le_refl _) mem).2.2.2 rfl).2 ⟨j,by omega⟩ ⟨h,hh⟩ hit
    obtain ⟨a,ha⟩:=Nat.exists_eq_add_of_le (by omega:24≤h);subst h
    have HC:=cycleAt j hj
    change shortcutStep^[24] (10*9^j-j)=shortcutStep^[22] (10*9^j-j) ∧ _ at HC
    have it:shortcutStep^[24+a] (10*9^j-j)=shortcutStep^[22+a] (10*9^j-j) := by
      rw [Nat.add_comm 24 a,Nat.add_comm 22 a,iterate_add_apply,iterate_add_apply,HC.1]
    have IC:(scaledStep 1)^[24] (10*9^j-j:ℕ)=(scaledStep 1)^[22] (10*9^j-j:ℕ) := by
      rw [physical_iterate,physical_iterate,HC.1]
    have cnt:ones 1 (24+a) (10*9^j-j:ℕ)=ones 1 (22+a) (10*9^j-j:ℕ)+1 := by
      rw [ones_append,ones_append,IC];have e:=HC.2;change ones 1 24 (10*9^j-j:ℕ)=ones 1 22 (10*9^j-j:ℕ)+1 at e;rw [e];omega
    have base:=ih (22+a) (by omega) (by rwa [←it])
    rw [cnt,show z+(ones 1 (22+a) (10*9^j-j:ℕ)+1)+1=(z+ones 1 (22+a) (10*9^j-j:ℕ)+1)+1 by omega,pow_succ,
        show t+(8-t)+(24+a)+1=(t+(8-t)+(22+a)+1)+2 by omega,pow_add (2:ℕ) _ 2]
    nlinarith only [Nat.mul_le_mul_left 3 base,Nat.zero_le (2187*2^(t+(8-t)+(22+a)+1))]
open private ones pullback price cancelPrice scale_eq budget_eq from Collatz.Community.Ledger.TriplingTwoSiteVisitorFloors

private theorem anchorImpossible {B D n E z X c j p g : ℕ}
    (hn:0<n) (eg:0<E) (pos:0<X) (sh:B=10+4*3^D*n)
    (hj:j≤1) (arm:9^j*c=z+j) (cap:c<B)
    (admit:c%9=1) (light:c%4782969≠1)
    (hit:shortcutStep^[g] z=X+3^(D+6-p)*E*n)
    (small:ones 1 g (z:ℤ)+p+16≤D+6) (hD:14≤D)
    (size:X*3^p≤2531*E)
    (reject:∀ k, shortcutStep^[k] (10*9^j-j)=X →
       4*9^j*3^(ones 1 k (10*9^j-j:ℕ)+p)≤729*2^k*E) : False := by
  let r:=ones 1 g (z:ℤ)
  let total:=r+p
  let C:=3^(D+6-total)
  let M:=C*E*n
  have grade:total+16≤D+6:=small
  have Cpos:0<C:=by dsimp [C];positivity
  have mp:0<M:=Nat.mul_pos (Nat.mul_pos Cpos eg) hn
  have extended:shortcutStep^[g] z=X+3^r*M := by
    have gap:D+6-p=r+(D+6-total):=by dsimp [total] at *; omega
    rw [hit,gap,pow_add]
    dsimp [M,C]
    ring
  obtain ⟨z0,zpos,zshape,zmeet,zcount,zlower⟩:=pullback g z X M pos mp extended
  let K:=3^(D-14)
  let N:=3^(D+6-total-14)
  let J:=3^14*n
  have split:M=E*N*J := by
    dsimp [M,C,N,J]
    have ex:D+6-total=(D+6-total-14)+14:=by omega
    conv_lhs => rw [ex,pow_add]
    ring
  have sc:N*3^total=K*3^6:=scale_eq hD (by omega)
  have coef:1*9^j*c=(z0+j)+(2^g*E*N)*J:=by rw [one_mul,arm,zshape,split];ring
  have pay:1*c<10+4*K*J := by rw [one_mul,←budget_eq hD,←sh];exact cap
  have margin:10*(1*9^j)≤J :=by dsimp [J]; interval_cases j <;> norm_num <;> omega
  have pr:=price coef pay margin (by positivity)
  have up:2^g*E*729≤4*9^j*3^total := by
    have h:=cancelPrice (f:=1) (den:=1) (e:=9^j) (mult:=2^g*E) (by simpa using pr) sc (by dsimp [K];positivity)
    norm_num at h;exact h
  have lower:3^total*z0≤2^g*(2531*E) :=by
    calc
      _=3^p*(3^r*z0):=by dsimp [total];rw [pow_add];ring
      _≤3^p*(2^g*X):=Nat.mul_le_mul_left _ zlower
      _=2^g*(X*3^p):=by ring
      _≤_:=Nat.mul_le_mul_left _ size
  have ratio:729*z0≤4*9^j*2531 :=by
    apply Nat.le_of_mul_le_mul_right (c:=3^total*E) _ (by positivity)
    calc
      _=729*E*(3^total*z0):=by ring
      _≤729*E*(2^g*(2531*E)):=Nat.mul_le_mul_left _ lower
      _=(2^g*E*729)*(2531*E):=by ring
      _≤(4*9^j*3^total)*(2531*E):=Nat.mul_le_mul_right _ up
      _=_:=by ring
  have modulus : ∃ k : ℕ,9^j*c=z0+j+3^16*k :=by
    refine ⟨2^g*3^(D+6-total-16)*E*n,?_⟩
    rw [arm,zshape];dsimp [M,C]
    have ex:D+6-total=16+(D+6-total-16):=by omega
    conv_lhs => rw [ex,pow_add]
    ring
  have center:z0=10*9^j-j := by
    obtain ⟨k,hk⟩:=modulus
    interval_cases j <;> norm_num at ratio hk ⊢ <;> omega
  have low:=reject g (by rwa [←center])
  rw [←center,zcount] at low
  change 4*9^j*3^total≤729*2^g*E at low
  have poweq:C*3^total=3^D*729 := by
    dsimp [C];rw [←pow_add,show D+6-total+total=D+6 by omega,pow_add];rfl
  have charge:4*9^j*3^D≤2^g*C*E :=by
    apply Nat.le_of_mul_le_mul_right (c:=3^total) _ (by positivity)
    calc
      _=(4*9^j*3^total)*3^D:=by ring
      _≤(729*2^g*E)*3^D:=Nat.mul_le_mul_right _ low
      _=2^g*(C*3^total)*E:=by rw [poweq];ring
      _=_:=by ring
  have origin:z0+j=10*9^j:=by rw [center]; interval_cases j <;> decide
  have bbig:B≤c:=by
    apply Nat.le_of_mul_le_mul_left (c:=9^j) _ (by positivity)
    rw [sh,arm,zshape]
    calc
      _=(z0+j)+(4*9^j*3^D)*n:=by rw [origin];ring
      _≤(z0+j)+(2^g*C*E)*n:=Nat.add_le_add_left (Nat.mul_le_mul_right n charge) _
      _=_:=by dsimp [M];ring
  omega
open private tailRep gateResidue GateResidue split_eq ones_le ones_append physical_iterate from Collatz.Community.Ledger.TriplingTwoSiteVisitorFloors

private theorem cancel_one {d j c k : ℕ} (hj:j≤1) (cpos:0<c)
    (eqn:2^d*9^j*c=9^j*2^d+3^16*k) : c%4782969=1 := by
  have cop:Nat.Coprime (3^14) (2^d) := Nat.Coprime.pow 14 d (by decide:Nat.Coprime 3 2)
  have div:3^14∣2^d*(c-1):=by
    rw [Nat.mul_sub,Nat.mul_one]
    interval_cases j
    · norm_num at eqn;use 9*k;omega
    · norm_num at eqn;use k;nlinarith only [eqn,Nat.sub_add_cancel (show 2^d≤2^d*c from by simpa using Nat.mul_le_mul_left (2^d) cpos)]
  have h:=cop.dvd_of_dvd_mul_left div
  obtain ⟨m,hm⟩:=h;norm_num at hm;omega

private theorem small_surface {B D n t b f z X c j : ℕ}
    (tlim:t≤7) (bo:b∈offs t) (_rpos:0<anchor t b)
    (hn:0<n) (sh:B=10+4*3^D*n) (root:(2:ℤ)^(8-t)*X=anchor t b+3^(D+6)*(n:ℤ))
    (hj:j≤1) (arm:9^j*c=z+j) (cpos:0<c) (cap:c<B) (admit:c%9=1)
    (light:c%4782969≠1) (hit:shortcutStep^[f] z=X)
    (small:ones 1 f (z:ℤ)+16≤D+6) (hD:14≤D) : False := by
  let q:=8-t
  let p:=ones 1 f (z:ℤ)
  let K:=3^(D-14)
  let M:=3^(D+6-p-14)
  by_cases less:f<q
  · obtain ⟨x,mem,eqn⟩:=tailRep root f z less.le (by omega) hit
    have cert:=valid tlim bo less.le mem
    let den:=2^(q-f)
    have xp:(x.toNat:ℤ)=x:=Int.toNat_of_nonneg cert.1.le
    have rep:den*z=x.toNat+3^(D+6-p)*n:=by
      change 2^(q-f)*z=x.toNat+3^(D+6-p)*n
      rw [←xp] at eqn
      exact_mod_cast eqn
    have eqq:den*9^j*c=x.toNat+j*den+M*(3^14*n):=by
      rw [Nat.mul_assoc,arm,←split_eq (show p+14≤D+6 by dsimp [p];omega)]
      nlinarith only [rep]
    have db:den≤256:=Nat.pow_le_pow_right (by decide) (show q-f≤8 by dsimp [q];omega)
    have jb:9^j≤9:=Nat.pow_le_pow_right (by decide) hj
    have fee:1*c<10+4*K*(3^14*n):=by rw [one_mul,←budget_eq hD,←sh];exact cap
    have raw:=price eqq fee (show 10*(den*9^j)≤3^14*n by nlinarith only [Nat.mul_le_mul db jb,hn])
      (by dsimp [den];positivity)
    have sc:M*3^p=K*3^6 := scale_eq hD (by dsimp [p];omega)
    have limit:729≤4*den*9^j*3^p :=by
      have zz:=cancelPrice (f:=1) (den:=den) (e:=9^j) (mult:=1) (by simpa using raw) sc (by dsimp [K];positivity)
      simpa using zz
    have dmul:den*2^f*2^t=256:=by dsimp [den,q];rw [←pow_add,←pow_add,show 8-t-f+f+t=8 by dsimp [q] at less;omega];rfl
    have localprice:2187*2^(t+f+1)≤2048*9^j*3^(p+1):=by
      rw [pow_succ,pow_add,pow_succ]
      nlinarith only [Nat.mul_le_mul_right (2^f*2^t) limit,congrArg (fun y=>4*y*9^j*3^p) dmul]
    have adm:GateResidue q f x j:=by
      apply gateResidue hj admit (M:=M) (n:=n)
      have cast:((den*9^j*c:ℕ):ℤ)=((x.toNat+j*den+M*(3^14*n):ℕ):ℤ):=by exact_mod_cast eqq
      push_cast at cast;rw [xp] at cast;exact cast
    have found: x+(j:ℤ)*(2:ℤ)^(q-f)=9^j*(2:ℤ)^(q-f) :=
      cert.2.2.1 less ⟨j,by omega⟩ adm localprice
    rw [←xp] at found
    have fc:x.toNat+j*den=9^j*den :=by exact_mod_cast found
    have hp:p+16≤D+6:=small
    apply light
    apply cancel_one (d:=q-f) hj cpos (k:=3^(D+6-p-16)*n)
    change den*9^j*c=9^j*den+3^16*(3^(D+6-p-16)*n)
    rw [←fc,Nat.mul_assoc,arm,show den*(z+j)=den*z+j*den by ring,rep]
    have ex:D+6-p=16+(D+6-p-16):=by omega
    conv_lhs => rw [ex,pow_add]
    ring
  · let h:=f-q
    let y:=shortcutStep^[h] z
    let p':=ones 1 q (y:ℤ)
    have time:f=h+q:=by dsimp [h];omega
    have cnt:ones 1 f (z:ℤ)=ones 1 h (z:ℤ)+p' :=by rw [time,ones_append,physical_iterate]
    have stop:shortcutStep^[q] y=X:=by rw [time,Nat.add_comm h q,iterate_add_apply] at hit;exact hit
    obtain ⟨a,mem,rep⟩:=tailRep root q y (by rfl) (by change p'≤D+6;omega) stop
    have ce:=valid tlim bo (Nat.le_refl _) mem
    have apos:(a.toNat:ℤ)=a:=Int.toNat_of_nonneg ce.1.le
    have target:shortcutStep^[h] z=a.toNat+3^(D+6-p')*1*n:=by
      change (2:ℤ)^(q-q)*y=a+3^(D+6-p')*(n:ℤ) at rep
      rw [←apos,Nat.sub_self,pow_zero,one_mul] at rep
      simp only [Nat.mul_one];change y=a.toNat+3^(D+6-p')*n
      exact_mod_cast rep
    apply anchorImpossible (E:=1) hn (by decide) (by exact_mod_cast (show (0:ℤ)<(a.toNat:ℤ) by rw [apos];exact ce.1)) sh hj arm cap admit light target (by omega) hD
    · have size:=ce.2.1
      have upper:anchor t b≤2531:=by
        dsimp [anchor]
        have nn:(0:ℤ)≤2^(8-t)*(b:ℤ):=by positivity
        omega
      rw [←apos] at size
      exact_mod_cast size.trans upper
    · intro k reach
      have hit':((shortcutStep^[k] (10*9^j-j):ℕ):ℤ)=a:=by rw [reach,apos]
      have endp:=unbounded tlim bo mem hj hit'
      change 2048*9^j*3^(p'+ones 1 k (10*9^j-j:ℕ)+1)≤2187*2^(t+(8-t)+k+1) at endp
      rw [show t+(8-t)=8 by omega,pow_succ (2:ℕ),pow_add (2:ℕ) 8 k,pow_succ (3:ℕ)] at endp
      rw [Nat.add_comm (ones _ _ _) p',Nat.mul_one]
      nlinarith only [endp]
private def token (x : ℕ) : Bool := decide (x%2=1)
private def bit (x : ℕ) : ℕ := (token x).toNat
private def count (x : ℕ) : ℕ→ℕ
  | 0 => 0
  | n+1 => bit x + count (shortcutStep x) n

private theorem count_le (x n : ℕ) : count x n≤n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h:=ih (shortcutStep x)
    have b:bit x≤1 := by unfold bit;cases token x <;> decide
    dsimp [count];omega

private def act (b : Bool) (x : ℚ) := if b then (3*x+1)/2 else x/2

private theorem act_phys (x : ℕ) : act (token x) x=(shortcutStep x:ℕ) := by
  simp only [token,act,decide_eq_true_eq,shortcutStep,Nat.even_iff]
  by_cases h:x%2=0
  · rw [ite_eq_left h,ite_eq_right (by omega)]
    have eq:2*(x/2)=x := by omega
    exact (div_eq_iff (by norm_num)).mpr (by exact_mod_cast (by omega:x=x/2*2))
  · rw [ite_eq_right h,ite_eq_left (by omega)]
    apply (div_eq_iff (by norm_num)).2;exact_mod_cast (by omega:3*x+1=(3*x+1)/2*2)

private noncomputable def virt (x r L : ℕ) (δ : ℚ) : ℚ :=
    x-(2:ℚ)^r*3^L*δ/(2^L*3^(count x r))

private theorem advance (x r L : ℕ) (δ : ℚ) :
    act (token x) (virt x (r+1) L δ)=virt (shortcutStep x) r L δ := by
  have phys:=act_phys x
  cases e : token x <;> simp only [e,act,Bool.false_eq_true,ite_false,ite_true] at phys ⊢ <;>
    simp only [virt,count,bit,e,Bool.toNat,Bool.cond_false,Bool.cond_true,Nat.zero_add,Nat.one_add,pow_succ] <;>
    field_simp at phys ⊢ <;> linear_combination (norm:=ring_nf)
      (2^L*3^(count (shortcutStep x) r)) * phys

private theorem integral_virt (x r L M t : ℕ) (reach:L+9≤r) (cap:count x r≤M) :
    ∃ k : ℤ, virt x r L ((3:ℚ)^M*t/512)=(k:ℚ) := by
  let k:=((x:ℤ)-2^(r-(L+9))*3^L*3^(M-count x r)*t)
  refine ⟨k,?_⟩
  have a:r=(r-(L+9))+(L+9):=by omega
  have b:M=(M-count x r)+count x r:=by omega
  dsimp [k,virt];push_cast
  conv_lhs => rw [a,b]
  rw [show r-(L+9)+(L+9)=r by omega]
  -- Only powers in the numerator are expanded.
  rw [show (2:ℚ)^r=2^(r-(L+9))*(2^L*512) by
    conv_lhs => rw [a,pow_add,pow_add];norm_num]
  field_simp
  ring

private theorem upper_of_integer (a b : ℤ) (t : Bool) (ha:a≤-1)
    (h : act t a=(b:ℚ)) : b≤-1 := by
  by_contra! bad
  have ac:(a:ℚ)≤-1:=by exact_mod_cast ha
  have bc:(0:ℚ)≤b:=by exact_mod_cast (by omega:0≤b)
  cases t <;> simp [act] at h <;> linarith

private theorem run_bound (x i r L : ℕ) (hi:i≤r) (D : ℚ) (a : ℚ)
    (start:virt x r L D≤a-1) (one:(1:ℚ)≤2*a) :
    virt (shortcutStep^[i] x) (r-i) L D ≤ (3/2:ℚ)^i*a-1 := by
  induction i generalizing x r a with
  | zero => simpa using start
  | succ i ih =>
    obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
    have next:virt (shortcutStep x) r L D≤(3/2)*a-1 := by
      rw [←advance];cases token x <;> simp only [act,Bool.false_eq_true,ite_false,ite_true] <;> linarith
    have h:=ih (shortcutStep x) r (by omega) ((3/2)*a) next (by linarith)
    rw [iterate_succ_apply,Nat.succ_sub_succ_eq_sub,pow_succ]
    linarith only [h]

private theorem negative_to_boundary (x r L M t : ℕ) (room:L+9≤r)
    (cap:r≤M) (neg:virt x r L ((3:ℚ)^M*t/512)≤-1) :
    ∃ x', shortcutStep^[r] x=shortcutStep^[L+9] x' ∧
       virt x' (L+9) L ((3:ℚ)^M*t/512)≤-1 := by
  induction r generalizing x with
  | zero => omega
  | succ r ih =>
    by_cases eq:r+1=L+9
    · exact ⟨x,by rw [eq],by rwa [←eq]⟩
    obtain ⟨a,ha⟩:=integral_virt x (r+1) L M t room ((count_le _ _).trans cap)
    obtain ⟨b,hb⟩:=integral_virt (shortcutStep x) r L M t (by omega) ((count_le _ _).trans (by omega))
    have link:=advance x r L ((3:ℚ)^M*t/512)
    rw [ha,hb] at link
    rw [ha] at neg
    have bneg:=upper_of_integer _ _ _ (by exact_mod_cast neg) link
    obtain ⟨y,hy,hy'⟩:=ih (shortcutStep x) (by omega) (by omega) (by rw [hb];exact_mod_cast bneg)
    exact ⟨y,by rwa [iterate_succ_apply],hy'⟩

/-- One explicit uniform threshold turns strict integer-valued prices into
weak slope caps, including the upper arm of a charged gate. -/
private theorem slope_of_price (U B d k o x fee arm : ℕ) (word:d*x+o=k*U)
    (positive : 0<d) (cost:fee*x<arm*B) (parent:2187*B≤2048*U)
    (large:2187*fee*o≤U) : 2187*fee*k≤2048*arm*d := by
  by_contra! bad
  have step:=Nat.mul_le_mul_right U (show 2048*arm*d+1≤2187*fee*k by omega)
  have rank:=Nat.mul_le_mul_left (arm*d) parent
  have strict:=Nat.mul_lt_mul_of_pos_left cost (show 0<2187*d by positivity)
  have re:=congrArg (fun t=>2187*fee*t) word
  change 2187*fee*(d*x+o)=2187*fee*(k*U) at re
  nlinarith only [strict,rank,re,large,step]

private theorem upper_four (j : ℕ) :
    shortcutStep^[4] (2*(1427+1458*(6165545+6377292*j))+1)=
      30339110378+31381059609*j := by
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep _)))=_
  simp only [shortcutStep,Nat.even_iff]
  split_ifs <;> omega

private theorem upper_prefix (j H p : ℕ) (hp:p≤H)
    (div : 2^(H+6)∣31381059609*j+30339110379) :
    let U := 31381059609*j+30339110379
    2^p*(shortcutStep^[p+4] (2*(1427+1458*(6165545+6377292*j))+1)+1)=3^p*U := by
  intro U
  obtain ⟨v,hv⟩ : 2^p∣U := dvd_trans (pow_dvd_pow _ (show p≤H+6 by omega)) div
  have live : 0<v := by
    by_contra! bad
    have hzero : U=0 := by rw [hv,show v=0 by omega,Nat.mul_zero]
    dsimp [U] at hzero
    omega
  have early : 30339110378+31381059609*j=2^p*v-1 := by dsimp [U] at hv;omega
  rw [iterate_add_apply,upper_four,early,adaptive_odd_shift p v live]
  have pv : 0<3^p*v := Nat.mul_pos (by positivity) live
  rw [show 3^p*v-1+1=3^p*v by omega,hv]
  ring

private theorem precise_word (u L r x : ℕ) (start : 2^L*(shortcutStep^[r] x+1)=3^L*u) :
    ∃ o : ℕ, (2^L*3^(count x r))≤o ∧ o≤2^L*3^r ∧
      o≤(2^L*3^(count x r))*2^(r-count x r) ∧
      (2^L*3^(count x r))*x+o=(2^r*3^L)*u := by
  induction r generalizing x with
  | zero => exact ⟨2^L,by simp [count],by simp,by simp [count],by simpa [count,Nat.mul_add] using start⟩
  | succ r ih =>
    rw [iterate_succ_apply] at start
    obtain ⟨o,olo,ohi,sh,word⟩:=ih _ start
    let d:=2^L*3^(count (shortcutStep x) r)
    change o≤d*2^(r-count (shortcutStep x) r) at sh
    change d≤o at olo;change d*shortcutStep x+o=_ at word
    by_cases even : Even x
    · have e:bit x=0 := by rw [Nat.even_iff] at even;simp [bit,token,even]
      have twice : 2*shortcutStep x=x := by rw [shortcutStep,ite_eq_left even];rcases even with ⟨u,hu⟩;omega
      refine ⟨2*o,?_,?_,?_,?_⟩
      · simp only [count,e,Nat.zero_add];change d≤2*o;omega
      · rw [pow_succ]; nlinarith only [ohi]
      · simp only [count,e,Nat.zero_add]
        rw [show r+1-count (shortcutStep x) r=(r-count (shortcutStep x) r)+1 by have:=count_le (shortcutStep x) r;omega,pow_succ]
        change 2*o≤d*_
        nlinarith only [sh]
      · simp only [count,e,Nat.zero_add];change d*x+2*o=_
        rw [←twice,pow_succ];nlinarith only [word]
    · have e:bit x=1 := by rw [Nat.even_iff] at even;simp [bit,token,show x%2=1 by omega]
      have twice : 2*shortcutStep x=3*x+1 := by
        rw [shortcutStep,ite_eq_right even];rw [Nat.even_iff] at even;omega
      refine ⟨2*o+d,?_,?_,?_,?_⟩
      · simp only [count,e,Nat.one_add,pow_succ];dsimp [d] at *;nlinarith only [olo]
      · rw [pow_succ];nlinarith only [ohi,olo]
      · simp only [count,e,Nat.one_add,Nat.succ_sub_succ_eq_sub,pow_succ]
        dsimp [d] at *
        nlinarith only [olo,sh]
      · simp only [count,e,Nat.one_add,pow_succ]
        have z:=congrArg (d*·) twice
        change d*(2*shortcutStep x)=d*(3*x+1) at z
        dsimp [d] at *;nlinarith only [word,z]

/-- Up to the native grade plus one, the offset in the reverse word is
integral and at most one doubling for every reversed even step. -/
private theorem pregrade (L r x U : ℕ) (dyad : 2^L∣U) (tri : 3∣U)
    (native : 2^L*(shortcutStep^[r] x+1)=3^L*U) (grade:count x r≤L+1) :
    ∃ b : ℕ, 1≤b ∧ b≤2^(r-count x r) ∧
       (2^L*3^(count x r))*(x+b)=(2^r*3^L)*U := by
  let a:=count x r
  have cop : (2^L).Coprime 3 := (by decide: Nat.Coprime 2 3).pow_left L
  obtain ⟨v,hv⟩:=Nat.Coprime.mul_dvd_of_dvd_of_dvd cop dyad tri
  obtain ⟨o,lo,_,hi,eq⟩:=precise_word _ _ _ _ native
  let V:=2^r*3^(L+1-a)*v
  let d:=2^L*3^a
  have scale : d*V=(2^r*3^L)*U := by
    rw [hv]
    dsimp [d,V]
    have exponent:(3:ℕ)^a*3^(L+1-a)=3^L*3 := by rw [←pow_add,←pow_succ]; congr 1;dsimp [a];omega
    linear_combination (norm:=ring_nf) (2^L*2^r*v)*exponent
  have dp:0<d:= by dsimp [d];positivity
  change d≤o at lo
  change o≤d*2^(r-a) at hi
  change d*x+o=_ at eq
  rw [←scale] at eq
  have le:x≤V:=Nat.le_of_mul_le_mul_left (by omega:d*x≤d*V) dp
  refine ⟨V-x,?_,?_,?_⟩
  · by_contra! no
    have same:x=V:=by omega
    rw [same] at eq;omega
  · apply Nat.le_of_mul_le_mul_left (c:=d) _ dp
    change d*(V-x)≤d*2^(r-a)
    rw [Nat.mul_sub]
    omega
  · rw [Nat.add_sub_of_le le];exact scale

private def nr (s t : ℕ) := if s=0 then 2^(t+1) else 2^t*3^(s-1)
private def dr (s : ℕ) := if s=0 then 3 else 2^(s-1)

private theorem table : ∀ s : Fin 7, ∀ t : Fin 4, ∀ b : Fin 9, ∀ j : Fin 2,
    0<b.val → b.val≤2^t.val →
    2187*nr s t≤2048*9^j.val*dr s →
    ¬ (9*3^(if s.val=0 then 1 else 0)*9^j.val:ℤ)∣
      ((512:ℤ)*dr s*(9^j.val+b.val-j.val)-7593*(nr s t:ℤ)) := by
  decide +kernel

private theorem ratio (L r a : ℕ) (within:a≤r) (grade:a≤L+1) :
    2^L*3^a*nr (L+1-a) (r-a)=(2^r*3^L)*dr (L+1-a) := by
  by_cases eq : a=L+1
  · subst a;simp only [Nat.sub_self,nr,dr,ite_true]
    calc
      _=2^(L+(r-(L+1)+1))*3^L*3 := by rw [pow_add,pow_succ (3:ℕ)];ring
      _=_ := by rw [show L+(r-(L+1)+1)=r by omega]
  · have g:a≤L:=by omega
    simp only [nr,dr,ite_eq_right (show L+1-a≠0 by omega),show L+1-a-1=L-a by omega]
    calc
      _=(2^a*2^(r-a))*2^(L-a)*3^L := by
        conv_lhs => rw [show L=a+(L-a) by omega,pow_add]
        rw [show a+(L-a)-a=L-a by omega,show (3:ℕ)^L=3^a*3^(L-a) by rw [←pow_add];congr 1;omega]
        ring
      _=_ := by rw [←pow_add,show a+(r-a)=r by omega];ring

private theorem small_exponents (s t j : ℕ) (hj:j≤1)
    (cap:2187*nr s t≤2048*9^j*dr s) : s<7 ∧ t<4 := by
  have j9 : 9^j≤9 := by interval_cases j <;> decide
  have h:2187*nr s t≤18432*dr s:=by nlinarith only [cap,Nat.mul_le_mul_right (2048*dr s) j9]
  cases s with
  | zero =>
    simp only [nr,dr,ite_true] at h
    constructor
    · decide
    · by_contra! fail
      have z:=Nat.pow_le_pow_right (by decide : 0<2) (show 5≤t+1 by omega);omega
  | succ s =>
    simp only [nr,dr,Nat.add_one_sub_one,Nat.succ_ne_zero,ite_false] at h
    have ht:(1:ℕ)≤2^t:= Nat.succ_le_of_lt (by positivity)
    have hd:(0:ℕ)<2^s:=by positivity
    have le:=Nat.pow_le_pow_left (by decide:2≤3) s
    constructor
    · by_contra! fail
      have hd': (0:ℕ)<2^(s-6):=by positivity
      have hh: (2:ℕ)^s=64*2^(s-6) := by
        conv_lhs => rw [show s=6+(s-6) by omega,pow_add]
        norm_num
      have h3:(3:ℕ)^s=729*3^(s-6) := by
        conv_lhs => rw [show s=6+(s-6) by omega,pow_add]
        norm_num
      have ge:=Nat.pow_le_pow_left (by decide:2≤3) (s-6)
      have hp:=Nat.mul_le_mul_right (3^s) ht
      rw [h3] at hp h;rw [hh] at h
      nlinarith only [h,ge,hd',hp]
    · by_contra! fail
      have z:=Nat.pow_le_pow_right (by decide:0<2) (show 4≤t by omega)
      nlinarith only [h,le,hd,Nat.mul_le_mul_right (3^s) z]

/-- If the inverse word has not crossed the native odd grade by two,
its dyadic and ternary data already exclude an admitted affordable arm. -/
private theorem early_gate (j p r x c J : ℕ) (hj:j≤1)
    (arm:9^j*c=x+j) (admit:c%9=1)
    (dyad : 2^p∣31381059609*J+30339110379)
    (native : 2^p*(shortcutStep^[r] x+1)=3^p*(31381059609*J+30339110379))
    (price : 2187*(2^r*3^p)≤2048*9^j*(2^p*3^(count x r)))
    (grade:count x r≤p+1) : False := by
  let U:=31381059609*J+30339110379
  let a:=count x r
  let s:=p+1-a;let t:=r-a
  let d:=2^p*3^a;let k:=2^r*3^p
  obtain ⟨b,bpos,bcap,eq⟩:=pregrade p r x U dyad (by dsimp [U];omega) native grade
  have rat:=ratio p r a (count_le x r) grade
  change d*nr s t=k*dr s at rat
  change 2187*k≤2048*9^j*d at price
  change d*(x+b)=k*U at eq
  have dp:0<d:=by dsimp [d];positivity
  have bound:2187*nr s t≤2048*9^j*dr s := by
    apply Nat.le_of_mul_le_mul_left (c:=d) _ dp
    have h:=Nat.mul_le_mul_right (dr s) price
    nlinarith only [h,congrArg (2187*·) rat]
  obtain ⟨hs,ht⟩:=small_exponents s t j hj bound
  have bbound:b<9 := by change b≤2^t at bcap;have:=Nat.pow_le_pow_right (by decide:0<2) (show t≤3 by omega);omega
  have ne:=table ⟨s,hs⟩ ⟨t,ht⟩ ⟨b,bbound⟩ ⟨j,by omega⟩ bpos bcap bound
  have E : dr s*(x+b)=nr s t*U := by
    apply Nat.eq_of_mul_eq_mul_left dp
    linear_combination (norm:=ring_nf) dr s * eq - U*rat
  have ei : (dr s:ℤ)*(x+b)=nr s t*(U:ℤ):=by exact_mod_cast E
  obtain ⟨c0,hc⟩:∃ i:ℕ,c=9*i+1:=⟨c/9,by omega⟩
  have ai:(9:ℤ)^j*c=x+j:=by exact_mod_cast arm
  have ci:(c:ℤ)=9*c0+1:=by exact_mod_cast hc
  have eqU:(512:ℤ)*U=7593+243*(66119763456*J+63924380685):=by dsimp [U];ring
  apply ne
  change (9*3^(if s=0 then 1 else 0)*9^j:ℤ)∣512*(dr s:ℤ)*(9^j+b-j)-7593*nr s t
  have re: 512*(dr s:ℤ)*(9^j+b-j)-7593*nr s t =
      243*(66119763456*J+63924380685)*(nr s t:ℤ)-512*dr s*9^j*(9*c0) := by
    linear_combination 512*ei+512*(dr s:ℤ)*ai-512*dr s*9^j*ci+(nr s t:ℤ)*eqU
  rw [re]
  rw [mul_assoc (243:ℤ)]
  let v : ℤ:=(66119763456*(J:ℤ)+63924380685)*(nr s t:ℤ)
  change (9*3^(if s=0 then 1 else 0)*9^j:ℤ)∣243*v-512*dr s*9^j*(9*c0)
  by_cases h:s=0
  · rw [h] at *
    interval_cases j
    · refine ⟨9*v-512*c0,?_⟩;norm_num [dr];ring
    · refine ⟨v-512*c0,?_⟩;norm_num [dr];ring
  · simp only [h,ite_false,pow_zero,mul_one]
    interval_cases j
    · refine ⟨27*v-512*(dr s)*c0,?_⟩;norm_num;ring
    · refine ⟨3*v-512*(dr s)*c0,?_⟩;norm_num;ring

private theorem double_off {t b : ℕ} (tlim:t+1≤7) (H:b∈offs t) : 2*b∈offs (t+1) := by
  have cap:t≤6:=by omega
  interval_cases t <;> simp [offs] at H ⊢ <;> omega

private theorem odd_off {t b b' : ℕ} (tlim:t≤7) (H:b∈offs t) (eq:3*b'=2*b+1) : b'∈offs t := by
  interval_cases t <;> simp [offs] at H ⊢ <;> omega

private theorem bounded_offset (L r x U : ℕ) (dyad : 2^L∣U) (tri : 3∣U)
    (native : 2^L*(shortcutStep^[r] x+1)=3^L*U) (grade:count x r≤L+1)
    (small:r-count x r≤7) : ∃ b∈offs (r-count x r),
       (2^L*3^(count x r))*(x+b)=(2^r*3^L)*U := by
  induction r generalizing x with
  | zero => exact ⟨1,by simp [count,offs],by simpa [count] using native⟩
  | succ r ih =>
    obtain ⟨b,_,_,eq⟩:=pregrade L _ x U dyad tri native grade
    rw [iterate_succ_apply] at native
    let y:=shortcutStep x
    let a:=count y r
    let d:=2^L*3^a
    have pos:0<d:=by dsimp [d];positivity
    have ca:=count_le y r
    by_cases ev:Even x
    · have e:bit x=0:=by rw [Nat.even_iff] at ev;simp [bit,token,ev]
      have cs:count x (r+1)=a:= by simp [count,e,a,y]
      have ts:r+1-a=r-a+1:=by dsimp [a];omega
      rw [cs] at small grade eq ⊢
      rw [ts] at small ⊢
      obtain ⟨b0,h0,eq0⟩:=ih y native grade (by omega)
      have twice:2*y=x:=by dsimp [y];rw [shortcutStep,ite_eq_left ev];rcases ev with ⟨z,ez⟩;omega
      have cut:b=2*b0:=by
        apply Nat.eq_of_mul_eq_mul_left pos
        change d*(y+b0)=_ at eq0;change d*(x+b)=_ at eq
        rw [←twice,pow_succ (2:ℕ)] at eq
        nlinarith only [eq,eq0]
      exact ⟨b,by rw [cut];exact double_off small h0,eq⟩
    · have e:bit x=1:=by rw [Nat.even_iff] at ev;simp [bit,token,show x%2=1 by omega]
      have cs:count x (r+1)=a+1:=by simp [count,e,a,y,Nat.add_comm]
      rw [cs,Nat.succ_sub_succ_eq_sub] at small ⊢
      rw [cs] at grade eq
      obtain ⟨b0,h0,eq0⟩:=ih y native (by omega) small
      have twice:2*y=3*x+1:=by dsimp [y];rw [shortcutStep,ite_eq_right ev];rw [Nat.even_iff] at ev;omega
      have cut:3*b=2*b0+1:=by
        apply Nat.eq_of_mul_eq_mul_left pos
        change d*(y+b0)=_ at eq0
        rw [pow_succ (3:ℕ),pow_succ (2:ℕ)] at eq
        change 2^L*(3^a*3)*(x+b)=_ at eq
        dsimp [d] at *
        nlinarith only [eq,eq0,congrArg (fun h=>2^L*3^a*h) twice]
      exact ⟨b,odd_off small h0 cut,eq⟩

private theorem split_at (r x K : ℕ) (bound:K≤count x r) :
    ∃ h d, r=h+d ∧ count (shortcutStep^[h] x) d=K := by
  induction r generalizing x with
  | zero =>
    have kk:K=0:=by simpa [count] using bound
    exact ⟨0,0,rfl,by simp [count,kk]⟩
  | succ r ih =>
    by_cases eq:K=count x (r+1)
    · exact ⟨0,r+1,by omega,by simpa using eq.symm⟩
    have b:bit x≤1:=by unfold bit;cases token x <;> decide
    have e:count x (r+1)=bit x+count (shortcutStep x) r:=rfl
    obtain ⟨h,d,hd,ct⟩:=ih (shortcutStep x) (by omega)
    exact ⟨h+1,d,by omega,by rwa [iterate_succ_apply]⟩
private theorem ct_ones (h x : ℕ) : count x h=ones 1 h (x:ℤ) := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    have e:scaledStep 1 (x:ℤ)=(shortcutStep x:ℕ) :=by simpa using physical_iterate x 1
    simp only [count,ones,e,←ih,bit,token]
    by_cases q:x%2=0
    · simp [q,show (x:ℤ)%2=0 by exact_mod_cast q]
    · simp [show x%2=1 by omega,show (x:ℤ)%2≠0 by exact_mod_cast q]

private theorem peak (j : ℕ) (hj:j≤1) (h : ℕ) : shortcutStep^[h] (10*9^j-j)≤152 :=by
  have tab:∀ i:Fin 2,∀ k:Fin 24,shortcutStep^[k.val] (10*9^i.val-i.val)≤152:=by decide +kernel
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases hh:h<24
    · exact tab ⟨j,by omega⟩ ⟨h,hh⟩
    obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le (by omega:24≤h)
    have e:shortcutStep^[24] (10*9^j-j)=shortcutStep^[22] (10*9^j-j):=(cycleAt j hj).1
    have :=ih (22+a) (by omega);rw [Nat.add_comm 22 a,iterate_add_apply] at this
    rwa [Nat.add_comm 24 a,iterate_add_apply,e]

private theorem crossing {L k y U : ℕ} (cnt:count y k=L+1) (b : ℕ)
    (eq:2^L*3^(count y k)*(y+b)=(2^k*3^L)*U) :
    3*(y+b)=2^(k-(L+1)+1)*U :=by
  have w:=count_le y k;rw [cnt] at w eq
  apply Nat.eq_of_mul_eq_mul_left (n:=2^L*3^L) (by positivity)
  have pw:(2:ℕ)^k=2^L*2^(k-(L+1)+1) := by rw [←pow_add];congr 1;omega
  rw [pw,pow_succ (3:ℕ)] at eq
  nlinarith only [eq]

private theorem gate_core {B J H L r x c j : ℕ} (jcap:j≤1) (cpos:0<c)
    (Bform:B=4510+4608*(6165545+6377292*J))
    (arm:9^j*c=x+j) (cfee:c<B) (cadm:c%9=1) (light:c%4782969≠1)
    (Hlim:r≤H+4) (dyad:2^L∣31381059609*J+30339110379)
    (ter:3^(H+20)∣512*J+495)
    (native:2^L*(shortcutStep^[r] x+1)=3^L*(31381059609*J+30339110379))
    (bound:2187*(2^r*3^L)≤2048*9^j*(2^L*3^(count x r))) : False := by
  by_cases low:count x r≤L+1
  · exact early_gate j L r x c J jcap arm cadm dyad native bound low
  obtain ⟨f,k,tk,ck⟩:=split_at r x (L+1) (by omega)
  let y:=shortcutStep^[f] x
  have cy:count y k=L+1:=ck
  have hit:shortcutStep^[k] y=shortcutStep^[r] x :=by rw [tk,Nat.add_comm f k,iterate_add_apply]
  have nlim:=count_le y k
  let t:=k-(L+1)
  let U:=31381059609*J+30339110379
  have rep:2^L*(shortcutStep^[k] y+1)=3^L*U:=by rw [hit];exact native
  obtain ⟨n0,nt⟩:=ter
  let D:=H+15
  let n:=3^20*n0
  have np:0<n:=by
    have npos:0<n0:=by by_contra! a;rw [show n0=0 by omega,Nat.mul_zero] at nt;omega
    dsimp [n];positivity
  have scaled:512*U=7593+3^(D+7)*n :=by
    have ex:D+7=(H+20)+2:=rfl
    rw [ex,pow_add];dsimp [n,U]
    nlinarith only [nt]
  have base:B=10+4*3^D*n:=by
    have p3:(3:ℕ)^(H+20)=3^D*243:=by rw [show H+20=D+5 by rfl,pow_add];rfl
    rw [p3] at nt;dsimp [n];rw [Bform]; nlinarith only [nt]
  have ascale:(3:ℕ)^(D+7)=3^(D+6)*3:=by rw [pow_succ]
  have enough:ones 1 f (x:ℤ)+16≤D+6:=by
    rw [←ct_ones];have:=count_le x f;dsimp [D];omega
  have source (b : ℕ) (q : 3*(y+b)=2^(t+1)*U) :
      256*(y+b)=2^t*(2531+3^(D+6)*n) :=by
    rw [ascale] at scaled
    rw [pow_succ] at q
    nlinarith only [congrArg (512*·) q,congrArg (fun s=>2^t*s) scaled]
  by_cases few:t≤7
  · obtain ⟨b,member,eb⟩:=bounded_offset L k y U dyad (by dsimp [U];omega) rep cy.le (by rwa [cy])
    rw [cy] at member
    have form:=source b (crossing cy b eb)
    change b∈offs t at member
    have cs : 2^(8-t)*(y+b)=2531+3^(D+6)*n :=by
      apply Nat.eq_of_mul_eq_mul_left (n:=2^t) (by positivity)
      rw [←Nat.mul_assoc,←pow_add,show t+(8-t)=8 by omega];exact form
    have bc:b≤2^t:=by interval_cases t <;> simp [offs] at member <;> omega
    have coeff:2^(8-t)*2^t=256:=by rw [←pow_add,show 8-t+t=8 by omega];rfl
    have lo:2^(8-t)*b≤256:=by rw [←coeff];exact Nat.mul_le_mul_left _ bc
    have lz:(2:ℤ)^(8-t)*b≤256:=by exact_mod_cast lo
    have cz:(2:ℤ)^(8-t)*(y+b)=2531+3^(D+6)*n:=by exact_mod_cast cs
    apply small_surface few member (by dsimp [anchor];omega) np base (X:=y) (by dsimp [anchor];linarith only [cz]) jcap arm cpos cfee cadm light (by rfl) enough (by dsimp [D];omega)
  · obtain ⟨b,_,bc,eb⟩:=pregrade L k y U dyad (by dsimp [U];omega) rep cy.le
    rw [cy] at bc
    have form:=source b (crossing cy b eb)
    let E:=2^(t-8)
    have ep:0<E:=by dsimp [E];positivity
    have pow:(2:ℕ)^t=256*E:=by
      dsimp [E];conv_lhs => rw [show t=8+(t-8) by omega,pow_add]
      norm_num
    change b≤2^t at bc;rw [pow] at bc form
    have loc:y+b=E*2531+3^(D+6)*E*n:=by nlinarith only [form]
    let site:=E*2531-b
    have sp:152<site:=by dsimp [site];omega
    have smax:site*3^0≤2531*E:=by dsimp [site];omega
    have loc':shortcutStep^[f] x=site+3^(D+6-0)*E*n:= by change y=_;dsimp [site];omega
    apply anchorImpossible np ep (by omega:0<site) base jcap arm cfee cadm light loc' (by simpa using enough) (by dsimp [D];omega) smax
    intro g reach
    have ub:=peak j jcap g
    rw [reach] at ub;omega
private theorem affine_zero {a M : ℕ} (cop : a.Coprime M) (large : 1<M) (b : ℕ) :
    ∃ r, a*r+b≡0 [MOD M] := by
  obtain ⟨x, _, hx⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop large
  have one : a*x ≡ 1 [MOD M] := by change _%M=1%M; rwa [Nat.mod_eq_of_lt large]
  have h:= (one.mul_right ((M-1)*b)).add_right b
  rw [one_mul, show (M-1)*b+b=M*b by cases M <;> simp_all [Nat.succ_mul]] at h
  refine ⟨x*((M-1)*b),?_⟩
  rw [←Nat.mul_assoc]
  exact h.trans (by simp [Nat.ModEq])

private theorem occupied (H N : ℕ) : ∃ j>N, 2^(H+6)∣31381059609*j+30339110379 ∧
    3^(H+20)∣512*j+495 := by
  let M:=2^(H+6); let Q:=3^(H+20)
  have hm:1<M:=one_lt_pow₀ (by decide) (by omega)
  have hq:1<Q:=one_lt_pow₀ (by decide) (by omega)
  obtain ⟨r,hr⟩:=affine_zero ((by decide : Nat.Coprime 31381059609 2).pow_right (H+6)) hm 30339110379
  obtain ⟨s,hs⟩:=affine_zero ((by decide : Nat.Coprime 512 3).pow_right (H+20)) hq 495
  let x:= Nat.chineseRemainder (Nat.Coprime.pow (H+6) (H+20) (by decide : Nat.Coprime 2 3)) r s
  let G:=M*Q*(N+1)
  have high : N<G := by dsimp [G]; nlinarith only [hm,hq,Nat.mul_le_mul (show 1≤M by omega) (show 1≤Q by omega)]
  have eqm : x.val+G ≡ r [MOD M] := by
    apply Nat.ModEq.trans _ x.property.1
    change (x.val+M*Q*(N+1))%M=_
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have eqq : x.val+G ≡ s [MOD Q] := by
    apply Nat.ModEq.trans _ x.property.2
    change (x.val+M*Q*(N+1))%Q=_
    rw [Nat.mul_comm M Q,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  refine ⟨x.val+G, by omega, Nat.dvd_of_mod_eq_zero ?_,Nat.dvd_of_mod_eq_zero ?_⟩
  · exact ((eqm.mul_left 31381059609).add_right 30339110379).trans hr
  · exact ((eqq.mul_left 512).add_right 495).trans hs

private theorem times_nine (p n : ℕ) :
    (scaledStep 9)^[p] (9*(n:ℤ))=9*(shortcutStep^[p] n:ℕ) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    generalize shortcutStep^[p] n = b
    simp only [scaledStep,shortcutStep,Nat.even_iff]
    by_cases e : b%2=0
    · rw [ite_eq_left e,ite_eq_left (by omega)];omega
    · rw [ite_eq_right e,ite_eq_right (by omega)];omega

private theorem retain (p H n : ℕ) (s : ℤ) (within:p≤H) (k : ℕ)
    (start : 9*(n:ℤ)=s+2^(H+5)*(k:ℤ)) :
    (9*(shortcutStep^[p] n:ℕ):ℤ)%32=((scaledStep 9)^[p] s)%32 := by
  have expand : 2^(H+5)*(k:ℤ)=2^p*(32*(2^(H-p)*(k:ℤ))) := by
    rw [show H+5=p+((H-p)+5) by omega,pow_add,pow_add]
    ring
  rw [←times_nine,start,expand,scaled_affine_lift]
  rw [show (3:ℤ)^(ones 9 p s)*(32*(2^(H-p)*(k:ℤ)))=32*(3^(ones 9 p s)*(2^(H-p)*(k:ℤ))) by ring]
  omega

private theorem plain (p : ℕ) : ((scaledStep 9)^[p] (-11))∈([-11,-12,-6,-3,0]:List ℤ) := by
  induction p with
  | zero => decide
  | succ p ih =>
    rw [iterate_succ_apply']
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ih
    rcases ih with h|h|h|h|h <;> rw [h] <;> decide

private theorem upper (p : ℕ) : ((scaledStep 9)^[p] (-13))∈([-13,-15,-18,-9]:List ℤ) := by
  induction p with
  | zero => decide
  | succ p ih =>
    rw [iterate_succ_apply']
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ih
    rcases ih with h|h|h|h <;> rw [h] <;> decide

private theorem disjoint (H j p q : ℕ) (hp:p≤H) (hq:q≤H)
    (hd : 2^(H+6)∣31381059609*j+30339110379) :
    let w:=1427+1458*(6165545+6377292*j)
    shortcutStep^[p] (2*w+1) ≠ shortcutStep^[q] w := by
  intro w
  let V:=10460353203*j+10113036793
  have cop : Nat.Coprime (2^(H+6)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
  have dv : 2^(H+6) ∣ 3*V := by rwa [show 3*V=31381059609*j+30339110379 by dsimp [V];ring]
  obtain ⟨t,ht⟩ := cop.dvd_of_dvd_mul_left dv
  have e : 9*w+11=8*V := by dsimp [w,V];ring
  rw [ht,pow_succ] at e
  have ei : (9:ℤ)*(w:ℤ)+11=8*(2^(H+5)*2*(t:ℤ)) := by exact_mod_cast e
  have a:=retain p H (2*w+1) (-13) hp (32*t) (by push_cast;nlinarith only [ei])
  have b:=retain q H w (-11) hq (16*t) (by push_cast;nlinarith only [ei])
  intro bad
  rw [bad] at a
  have ap:=upper p;have bq:=plain q
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ap bq
  rcases ap with t|t|t|t <;> rcases bq with s|s|s|s|s <;> rw [t] at a <;> rw [s] at b <;> omega

private theorem large_clock (L r x : ℕ) (sl :
    2187*38*(2^r*3^L)≤2048*(2^L*3^(count x r))) : L+9≤r := by
  have le:= (Nat.mul_le_mul_left (2048*2^L) (Nat.pow_le_pow_right (by decide:0<3) (count_le x r)))
  have h:(2187:ℚ)*38*(2^r*3^L)≤2048*(2^L*3^r):=by exact_mod_cast (by nlinarith only [sl,le] : 2187*38*(2^r*3^L)≤2048*(2^L*3^r))
  have ratio : 2187*38*(3/2:ℚ)^L≤2048*(3/2:ℚ)^r := by
    rw [div_pow,div_pow];field_simp;linarith only [h]
  by_contra! fail
  have a:=pow_le_pow_right₀ (by norm_num: (1:ℚ)≤3/2) (show r≤L+8 by omega)
  rw [pow_add] at a
  have pos : 0<(3/2:ℚ)^L:=by positivity
  norm_num at a
  linarith

private theorem envelope (y L : ℕ) (D : ℚ) (neg:virt y (L+9) L D≤-1) :
    virt (shortcutStep^[L+9] y) 0 L D≤(3/2:ℚ)^L*(3/4)*(3/2)^7-1 := by
  have n1:virt (shortcutStep y) (L+8) L D≤-1/2 := by
    rw [←advance];cases token y <;> simp only [act,Bool.false_eq_true,ite_false,ite_true] <;> linarith only [neg]
  have n2:virt (shortcutStep (shortcutStep y)) (L+7) L D≤-1/4 := by
    rw [←advance];cases token (shortcutStep y) <;> simp only [act,Bool.false_eq_true,ite_false,ite_true] <;> linarith only [n1]
  have b:=run_bound (shortcutStep (shortcutStep y)) (L+7) (L+7) L (by omega) D (3/4) (by linarith) (by norm_num)
  rw [Nat.sub_self,pow_add] at b
  have it:shortcutStep^[L+9] y=shortcutStep^[L+7] (shortcutStep (shortcutStep y)) :=
    iterate_add_apply shortcutStep (L+7) 2 y
  rw [it];linarith only [b]
private theorem interval_exclusion (H j p q x : ℕ) (hp:p≤H) (hq:q≤H)
    (dyadic : 2^(H+6)∣31381059609*j+30339110379)
    (ternary : 3^(H+20)∣512*j+495)
    (cutoff : 2187*38*(2^H*3^(H+4))≤31381059609*j+30339110379)
    (budget:38*x<4510+4608*(6165545+6377292*j)) :
    shortcutStep^[p] (2*(1427+1458*(6165545+6377292*j))+1)≠shortcutStep^[q] x := by
  intro contact
  let r:=q+4
  let U:=31381059609*j+30339110379
  have rev:=congrArg (shortcutStep^[4]) contact
  change shortcutStep^[4] (shortcutStep^[p] _) = shortcutStep^[4] (shortcutStep^[q] _) at rev
  rw [←iterate_add_apply,←iterate_add_apply,Nat.add_comm 4 p,Nat.add_comm 4 q] at rev
  have start:=upper_prefix j H p hp dyadic
  dsimp only at start
  rw [rev] at start
  change 2^p*(shortcutStep^[r] x+1)=3^p*U at start
  obtain ⟨o,ol,oh,_,eq⟩:=precise_word U p r x start
  have big:=Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) hp)
      (Nat.pow_le_pow_right (by decide : 0<3) (show r≤H+4 by dsimp [r];omega))
  have raw:=slope_of_price U (4510+4608*(6165545+6377292*j)) _ _ o x 38 1 eq (by positivity) (by simpa using budget) (by dsimp [U];omega) ((Nat.mul_le_mul_left _ (oh.trans big)).trans cutoff)
  simp only [Nat.mul_one] at raw
  have room:=large_clock p r x raw
  obtain ⟨t,ht⟩:=ternary
  let M:=H+20
  let D:ℚ:=3^M*(31381059609*t:ℕ)/512
  have val : (U:ℚ)=7593/512+D := by
    have hs : (512:ℚ)*j+495=3^M*t := by exact_mod_cast ht
    dsimp [D,U];push_cast;linarith only [hs]
  have cr:count x r≤M := (count_le _ _).trans (by dsimp [r,M];omega)
  obtain ⟨c,centre⟩:=integral_virt x r p M (31381059609*t) room cr
  change virt x r p D=(c:ℚ) at centre
  have negr : virt x r p D<0 := by
    let den : ℚ :=2^p*3^(count x r)
    let num : ℚ :=2^r*3^p
    have eq' : den*x+o=num*U := by dsimp [den,num];exact_mod_cast eq
    have sm : (2187:ℚ)*38*num≤2048*den := by dsimp [den,num];exact_mod_cast raw
    have ol' : den≤o := by dsimp [den];exact_mod_cast ol
    have denpos : 0<den := by dsimp [den];positivity
    change (x:ℚ)-num*D/den<0
    apply (sub_neg.mpr ((lt_div_iff₀ denpos).2 _))
    rw [val,mul_add] at eq'
    nlinarith only [eq',sm,ol',denpos]
  have cneg:c≤-1 := by
    rw [centre] at negr
    have cv:c<0:=by exact_mod_cast negr
    omega
  obtain ⟨y,ye,yn⟩:=negative_to_boundary x r p M (31381059609*t) room (by dsimp [r,M];omega) (by rw [centre];exact_mod_cast cneg)
  have last:=envelope y p D yn
  rw [←ye] at last
  have finish : virt (shortcutStep^[r] x) 0 p D=(3/2:ℚ)^p*(7593/512)-1 := by
    simp only [virt,count,pow_zero,one_mul,mul_one,div_pow]
    have hs : (2:ℚ)^p*((shortcutStep^[r] x:ℕ)+1)=3^p*(U:ℚ) := by exact_mod_cast start
    rw [val] at hs
    field_simp
    nlinarith only [hs]
  rw [finish] at last
  have positive : 0<(3/2:ℚ)^p := by positivity
  norm_num at last
  linarith
private theorem parent_weight (W : ℕ → ℕ) (hw : TriplingRaisedWeightCompatible W) (j : ℕ) :
    let b := 4510+4608*(6165545+6377292*j)
    W b = b := by
  intro b
  have h4 : b%4=2 := by dsimp [b]; omega
  have h3 : b%4782969=10 := by dsimp [b]; omega
  have e : extendedTriplingWeight b=b := by
    simp only [extendedTriplingWeight]; split_ifs <;> omega
  exact Nat.le_antisymm (hw.2.2 b e (Or.inl (by omega)) (by omega)) (by simpa only [e] using hw.1 b)
private theorem charged_weight (W : ℕ → ℕ) (hw : TriplingRaisedWeightCompatible W)
    (a : ℕ) (ha : a%4782969=1) : W a=1048576*a := by
  apply Nat.le_antisymm (hw.2.1 a)
  have e : extendedTriplingWeight a=1048576*a := by
    simp only [extendedTriplingWeight]; split_ifs <;> omega
  simpa only [e] using hw.1 a
private theorem weighted_interval (W : ℕ→ℕ) (hw : TriplingRaisedWeightCompatible W)
    (H j p q x : ℕ) (hp:p≤H) (hq:q≤H)
    (dyadic : 2^(H+6)∣31381059609*j+30339110379)
    (ternary : 3^(H+20)∣512*j+495)
    (cutoff : 2187*38*(2^H*3^(H+4))≤j)
    (budget : 38*x<W (4510+4608*(6165545+6377292*j))) :
    shortcutStep^[p] (2*(1427+1458*(6165545+6377292*j))+1)≠shortcutStep^[q] x := by
  have hbudget:=parent_weight W hw j
  rw [hbudget] at budget
  exact interval_exclusion H j p q x hp hq dyadic ternary (by omega) budget

private theorem heavy_arms (W : ℕ→ℕ) (hw : TriplingRaisedWeightCompatible W)
    (H j p q c : ℕ) (hp:p≤H) (hq:q≤H)
    (dyadic : 2^(H+6)∣31381059609*j+30339110379)
    (ternary : 3^(H+20)∣512*j+495)
    (cutoff : 2187*38*(2^H*3^(H+4))≤j)
    (cap : W c<W (4510+4608*(6165545+6377292*j))) (heavy : 342*c≤W c) :
    let upper:=shortcutStep^[p] (2*(1427+1458*(6165545+6377292*j))+1)
    upper≠shortcutStep^[q] c ∧ upper≠shortcutStep^[q] (9*c-1) := by
  exact ⟨weighted_interval W hw H j p q c hp hq dyadic ternary cutoff (by omega),
    weighted_interval W hw H j p q (9*c-1) hp hq dyadic ternary cutoff (by omega)⟩

private theorem weighted_gate (W : ℕ→ℕ) (hw : TriplingRaisedWeightCompatible W)
    (H j p q c s : ℕ) (hp:p≤H) (hq:q≤H) (sc:s≤1)
    (dyadic : 2^(H+6)∣31381059609*j+30339110379)
    (ternary : 3^(H+20)∣512*j+495)
    (cutoff : 2187*38*(2^H*3^(H+4))≤j)
    (admit:c%9=1) (fee:W c<W (4510+4608*(6165545+6377292*j))) :
    shortcutStep^[p] (2*(1427+1458*(6165545+6377292*j))+1)≠shortcutStep^[q] (9^s*c-s) := by
  let B:=4510+4608*(6165545+6377292*j)
  let U:=31381059609*j+30339110379
  have cap:c<B:=by
    have h:W B=B:=parent_weight W hw j
    change W c<W B at fee;rw [h] at fee;exact ((extendedTriplingWeight_ge c).trans (hw.1 c)).trans_lt fee
  have pc:0<c:=by omega
  by_cases charge:c%4782969=1
  · have pay:342*c≤W c:=by rw [charged_weight W hw c charge];omega
    have both:=heavy_arms W hw H j p q c hp hq dyadic ternary cutoff fee pay
    interval_cases s
    · simpa using both.1
    · simpa using both.2
  intro visit
  let z:=9^s*c-s
  have arm:9^s*c=z+s:=by
    dsimp [z];interval_cases s
    · simp
    · simp;omega
  let r:=q+4
  have rev:=congrArg (shortcutStep^[4]) visit
  change shortcutStep^[4] (shortcutStep^[p] _) = shortcutStep^[4] (shortcutStep^[q] _) at rev
  rw [←iterate_add_apply,←iterate_add_apply,Nat.add_comm 4 p,Nat.add_comm 4 q] at rev
  have start:=upper_prefix j H p hp dyadic
  dsimp only at start
  rw [rev] at start
  change 2^p*(shortcutStep^[r] z+1)=3^p*U at start
  obtain ⟨o,_,oh,_,eq⟩:=precise_word U p r z start
  have big:=Nat.mul_le_mul (Nat.pow_le_pow_right (by decide:0<2) hp)
      (Nat.pow_le_pow_right (by decide:0<3) (show r≤H+4 by dsimp [r];omega))
  have cost:1*z<9^s*B:=by rw [one_mul];have m:=Nat.mul_lt_mul_of_pos_left cap (show 0<9^s by positivity);omega
  have pay:2187*1*o≤U :=by
    have h:=Nat.mul_le_mul_left (2187*38) (oh.trans big)
    dsimp [U];omega
  have slope:=slope_of_price U B _ _ o z 1 (9^s) eq (by positivity) cost (by dsimp [U,B];omega) pay
  rw [Nat.mul_one] at slope
  exact gate_core sc pc rfl arm cap admit charge (by dsimp [r];omega)
    (dvd_trans (pow_dvd_pow _ (show p≤H+6 by omega)) dyadic) ternary start slope

/-- On each bounded-clock horizon, both original arms are disjoint and the upper
arm avoids every ordinary interval source and both arms of every earlier gate. -/
theorem bounded_first_contact (H : ℕ) :
    (∀ N : ℕ, ∃ j>N, 2^(H+6)∣31381059609*j+30339110379 ∧ 3^(H+20)∣512*j+495) ∧
    ∃ J0 : ℕ, ∀ j>J0, 2^(H+6)∣31381059609*j+30339110379 → 3^(H+20)∣512*j+495 →
      ∀ (W : ℕ→ℕ), TriplingRaisedWeightCompatible W → ∀ p≤H, ∀ q≤H,
      let B:=4510+4608*(6165545+6377292*j)
      let w:=1427+1458*(6165545+6377292*j)
      let upper:=shortcutStep^[p] (2*w+1)
      upper≠shortcutStep^[q] w ∧
      (∀ y>0, 38*y<W B → upper≠shortcutStep^[q] y) ∧
      (∀ c>0, c%9=1 → W c<W B → upper≠shortcutStep^[q] c ∧ upper≠shortcutStep^[q] (9*c-1)) := by
  refine ⟨occupied H,2187*38*(2^H*3^(H+4)),?_⟩
  intro j hj hb ht W hw p hp q hq B w upper
  refine ⟨disjoint H j p q hp hq hb,fun y _ cost=>weighted_interval W hw H j p q y hp hq hb ht hj.le cost,?_⟩
  intro c _ admit fee
  have lo:=weighted_gate W hw H j p q c 0 hp hq (by decide) hb ht hj.le admit fee
  have hi:=weighted_gate W hw H j p q c 1 hp hq (by decide) hb ht hj.le admit fee
  exact ⟨by simpa using lo,by simpa using hi⟩
#print axioms bounded_first_contact

end CollatzConjecture.TriplingOddFirstContact
