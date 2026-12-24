import Mathlib.Tactic

namespace CollatzConjecture.RayFortyExitParityControl

private theorem pow_odd (e : ℕ) : ((3 : ℤ)^e)%2=1 := by
  induction e with
  | zero => norm_num
  | succ e ih => rw [pow_succ, Int.mul_emod, ih]; norm_num

private theorem quotient {n x : ℤ} (eq : n=2*x) : n/2=x := by omega

theorem HH (e : ℕ) (b y : ℤ) (phase : b%2=0) (even : y%2=0) :
    ((3:ℤ)^e*y+b)/2 = 3^e*(y/2)+b/2 := by
  apply quotient
  have hy : 2*(y/2)=y := by omega
  have hb : 2*(b/2)=b := by omega
  linear_combination -((3:ℤ)^e)*hy-hb

theorem OO (e : ℕ) (b y : ℤ) (phase : b%2=0) (odd : y%2=1) :
    (3*((3:ℤ)^e*y+b)+1)/2 = 3^e*((3*y+1)/2)+(3*b+1-3^e)/2 := by
  apply quotient
  have hy : 2*((3*y+1)/2)=3*y+1 := by omega
  have he := pow_odd e
  have hb : 2*((3*b+1-(3:ℤ)^e)/2)=3*b+1-3^e := by omega
  linear_combination -((3:ℤ)^e)*hy-hb

theorem HO (e : ℕ) (b y : ℤ) (phase : b%2=1) (even : y%2=0) :
    (3*((3:ℤ)^e*y+b)+1)/2 = 3^(e+1)*(y/2)+(3*b+1)/2 := by
  apply quotient
  have hy : 2*(y/2)=y := by omega
  have hb : 2*((3*b+1)/2)=3*b+1 := by omega
  rw [pow_succ]
  linear_combination -(3*((3:ℤ)^e))*hy-hb

theorem OH (e : ℕ) (b y : ℤ) (phase : b%2=1) (odd : y%2=1) :
    ((3:ℤ)^(e+1)*y+b)/2 = 3^e*((3*y+1)/2)+(b-3^e)/2 := by
  apply quotient
  have hy : 2*((3*y+1)/2)=3*y+1 := by omega
  have he := pow_odd e
  have hb : 2*((b-(3:ℤ)^e)/2)=b-3^e := by omega
  rw [pow_succ]
  linear_combination -((3:ℤ)^e)*hy-hb

structure State where
  power : ℕ
  offset : ℤ
  residue : ℤ
  deriving DecidableEq

def step (st : State) (lowerOdd : Bool) : Option State :=
  let e := st.power
  let b := st.offset
  let r := st.residue
  let rr := if lowerOdd then 5*(3*r+1)%9 else 5*r%9
  if b%2=0 then
    if lowerOdd then some ⟨e,(3*b+1-3^e)/2,rr⟩ else some ⟨e,b/2,rr⟩
  else if lowerOdd then
    if e=0 then none else some ⟨e-1,(b-3^(e-1))/2,rr⟩
  else some ⟨e+1,(3*b+1)/2,rr⟩

def finish (m r : ℕ) (word : List Bool) : Option State :=
  word.foldl (fun st o => st.bind (fun v => step v o)) (some ⟨2,-(m:ℤ),r⟩)

def words : List (ℕ × List Bool) :=
  [(1,[true,true,false,false,false]),
   (3,[true,true,false,false,false]),
   (5,[true,true,false,false,true,false,false,false]),
   (7,[false,true,false,false,true,false,false,false]),
   (9,[false,true,true,false,false,true,false,false,false]),
   (11,[true,false,false,true,false,false,false]),
   (13,[true,false,false,true,false,false,false]),
   (15,[false,false,true,false,false,true,false,false,false]),
   (17,[true,false,true,false,false,true,false,false,false])]

theorem table_checked :
    words.all (fun p => (List.range 9).all (fun r =>
      decide (finish p.1 r p.2 = some ⟨2,-1,1⟩))) = true := by
  decide +kernel

/-- Carry the same parity choices through both arms of the normalized pair. -/
def run (st : State) (word : List Bool) : Option State :=
  word.foldl (fun s o => s.bind (fun v => step v o)) (some st)

def ReachWithin (n : ℕ) (s t : State) : Prop :=
  ∃ word : List Bool, word.length ≤ n ∧ run s word=some t

private theorem ReachWithin.single {s t : State} {o : Bool} (h : step s o=some t) :
    ReachWithin 1 s t := ⟨[o],le_rfl,h⟩

private theorem ReachWithin.nil (s : State) : ReachWithin 0 s s := ⟨[],le_rfl,rfl⟩

private theorem run_append {s m t : State} {u v : List Bool}
    (first : run s u=some m) (second : run m v=some t) : run s (u++v)=some t := by
  unfold run at *
  rw [List.foldl_append,first]
  exact second

private theorem ReachWithin.trans {n m : ℕ} {a b c : State}
    (first : ReachWithin n a b) (second : ReachWithin m b c) : ReachWithin (n+m) a c := by
  obtain ⟨u,hu,h₁⟩ := first
  obtain ⟨v,hv,h₂⟩ := second
  exact ⟨u++v,by rw [List.length_append]; exact Nat.add_le_add hu hv,run_append h₁ h₂⟩

private theorem ReachWithin.weaken {n m : ℕ} {a b : State} (h : ReachWithin n a b)
    (nm : n≤m) : ReachWithin m a b := by
  obtain ⟨w,size,done⟩ := h
  exact ⟨w,size.trans nm,done⟩

private abbrev neg (e m : ℕ) (r : ℤ) : State := ⟨e,-(m:ℤ),r⟩

private theorem negative_half (e m : ℕ) (r : ℤ) (even : m%2=0) :
    step (neg e m r) false=some (neg e (m/2) (5*r%9)) := by
  have phase : (-(m:ℤ))%2=0 := by omega
  have div : -(m:ℤ)/2 = -((m/2:ℕ):ℤ) := by omega
  simp [step,phase,div]

private theorem negative_raise (e m : ℕ) (r : ℤ) (odd : m%2=1) :
    step (neg e m r) false=some (neg (e+1) ((3*m-1)/2) (5*r%9)) := by
  have phase : (-(m:ℤ))%2=1 := by omega
  have div : (3*(-(m:ℤ))+1)/2 = -(((3*m-1)/2:ℕ):ℤ) := by omega
  simp only [step,neg,phase,one_ne_zero,ite_false,Bool.false_eq_true,div]

private theorem negative_lower (e m : ℕ) (r : ℤ) (odd : m%2=1) :
    step (neg (e+1) m r) true = some (neg e ((m+3^e)/2) (5*(3*r+1)%9)) := by
  have phase : (-(m:ℤ))%2=1 := by omega
  have powPhase : ((3:ℤ)^e)%2=1 := pow_odd e
  have div : (-(m:ℤ)-(3:ℤ)^e)/2 = -(((m+3^e)/2:ℕ):ℤ) := by
    have cast : (((3:ℕ)^e:ℕ):ℤ) = (3:ℤ)^e := by push_cast; rfl
    rw [←cast] at powPhase ⊢
    omega
  simp [step,phase,div]

/-- Divide the magnitude of a negative offset until it is odd. -/
private theorem strip (d e m : ℕ) (r : ℤ) (pos : 0 < m) (size : m < 2^d) :
    ∃ a R, 0 < a ∧ a%2=1 ∧ a≤m ∧ ReachWithin d (neg e m r) (neg e a R) := by
  induction d generalizing m r with
  | zero => simp only [pow_zero] at size; omega
  | succ d ih =>
    by_cases odd : m%2=1
    · exact ⟨m,r,pos,odd,le_rfl,(ReachWithin.nil _).weaken (Nat.zero_le _)⟩
    · have even : m%2=0 := by omega
      have half_pos : 0 < m/2 := by omega
      have half_size : m/2 < 2^d := by rw [pow_succ] at size; omega
      obtain ⟨a,R,ap,ao,le,tail⟩ := ih _ _ half_pos half_size
      have first := ReachWithin.single (negative_half e m r even)
      refine ⟨a,R,ap,ao,le.trans (Nat.div_le_self _ _),?_⟩
      exact (first.trans tail).weaken (by omega)

private theorem ternary_lt_binary {l : ℕ} (lp : 0 < l) : 3^l < 2^(2*l) := by
  rw [pow_mul (2:ℕ) 2 l]
  exact Nat.pow_lt_pow_left (by decide : 3 < 4) lp.ne'

/-- At each level above two, strip the negative offset and then decrement
    its ternary exponent by choosing an odd lower step. -/
private theorem descend (l : ℕ) (lp : 0 < l) (d m : ℕ) (r : ℤ)
    (exponent : 2+d≤l) (pos : 0 < m) (size : m < 3^l) :
    ∃ a R, 0 < a ∧ a%2=1 ∧ a < 3^l ∧
      ReachWithin (d*(2*l+1)+2*l) (neg (2+d) m r) (neg 2 a R) := by
  induction d generalizing m r with
  | zero =>
    obtain ⟨a,R,ap,ao,small,hit⟩ := strip (2*l) 2 m r pos (size.trans (ternary_lt_binary lp))
    exact ⟨a,R,ap,ao,small.trans_lt size,by simpa only [Nat.zero_mul,zero_add,Nat.add_zero] using hit⟩
  | succ d ih =>
    obtain ⟨a,R,ap,ao,small,head⟩ := strip (2*l) (2+(d+1)) m r pos (size.trans (ternary_lt_binary lp))
    let next : ℕ := (a+3^(2+d))/2
    have powPos : 0 < (3:ℕ)^(2+d) := by positivity
    have powLe : (3:ℕ)^(2+d) ≤ 3^l := Nat.pow_le_pow_right (by decide) (by omega)
    have nextPos : 0 < next := by dsimp only [next]; omega
    have nextSmall : next < 3^l := by dsimp only [next]; omega
    have middle := ReachWithin.single (negative_lower (2+d) a R ao)
    obtain ⟨b,T,bp,bo,bsize,tail⟩ := ih next (5*(3*R+1)%9) (by omega) nextPos nextSmall
    refine ⟨b,T,bp,bo,bsize,?_⟩
    refine ((head.trans middle).trans tail).weaken ?_
    apply le_of_eq
    ring

/-- One bounded raise-and-lower pass contracts the excess above 17. -/
private theorem round (l : ℕ) (lp : 0 < l) (m : ℕ) (r : ℤ)
    (pos : 0 < m) (odd : m%2=1) (size : m < 3^l) :
    ∃ b R, 0 < b ∧ b%2=1 ∧ b < 3^l ∧ 4*(b-17)≤3*(m-17) ∧
      ReachWithin (4*l+3) (neg 2 m r) (neg 2 b R) := by
  by_cases big : 17 < m
  · let raised : ℕ := (3*m-1)/2
    have rp : 0 < raised := by dsimp only [raised]; omega
    have limit := size.trans (ternary_lt_binary lp)
    have raisedSize : raised < 2^(2*l+1) := by
      rw [pow_succ]
      dsimp only [raised]
      omega
    obtain ⟨a,S,ap,ao,ale,halves⟩ := strip (2*l+1) 3 raised (5*r%9) rp raisedSize
    let middle : ℕ := (a+9)/2
    have mp : 0 < middle := by dsimp only [middle]; omega
    have contracted : 4*middle ≤ 3*m+17 := by dsimp only [middle,raised] at *; omega
    have mLess : middle < m := by omega
    obtain ⟨b,T,bp,bo,ble,tail⟩ := strip (2*l) 2 middle (5*(3*S+1)%9) mp (mLess.trans limit)
    have first := ReachWithin.single (negative_raise 2 m r odd)
    have restore := ReachWithin.single (negative_lower 2 a S ao)
    refine ⟨b,T,bp,bo,ble.trans_lt (mLess.trans size),by omega,?_⟩
    exact (((first.trans halves).trans restore).trans tail).weaken (by omega)
  · exact ⟨m,r,pos,odd,size,by omega,(ReachWithin.nil _).weaken (Nat.zero_le _)⟩

private theorem short_offset (l : ℕ) (lp : 0 < l) (d m : ℕ) (r : ℤ)
    (pos : 0 < m) (odd : m%2=1) (size : m < 3^l) (excess : m-17 < 2^d) :
    ∃ b R, 0 < b ∧ b%2=1 ∧ b≤17 ∧
      ReachWithin (3*d*(4*l+3)) (neg 2 m r) (neg 2 b R) := by
  induction d generalizing m r with
  | zero =>
    simp only [pow_zero] at excess
    exact ⟨m,r,pos,odd,by omega, (ReachWithin.nil _).weaken (Nat.zero_le _)⟩
  | succ d ih =>
    obtain ⟨a,S,ap,ao,asize,drop₁,p₁⟩ := round l lp m r pos odd size
    obtain ⟨b,T,bp,bo,bsize,drop₂,p₂⟩ := round l lp a S ap ao asize
    obtain ⟨c,U,cp,co,csize,drop₃,p₃⟩ := round l lp b T bp bo bsize
    have shrink : c-17 < 2^d := by rw [pow_succ] at excess; omega
    obtain ⟨z,V,zp,zo,zsize,after⟩ := ih c U cp co csize shrink
    refine ⟨z,V,zp,zo,zsize,?_⟩
    refine (((p₁.trans p₂).trans p₃).trans after).weaken ?_
    apply le_of_eq
    ring

private def residue_ok (r : ℤ) : Prop := 0≤r ∧ r<9

private theorem step_residue {s t : State} {o : Bool} (hit : step s o=some t) :
    residue_ok t.residue := by
  cases o <;>
    simp only [step,Bool.false_eq_true,ite_false,ite_true] at hit <;>
    split_ifs at hit <;>
    injection hit with eq <;>
    subst t <;>
    exact ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩

private theorem foldl_none (w : List Bool) :
    w.foldl (fun (s : Option State) o => s.bind (fun v => step v o)) none = none := by
  induction w with
  | nil => rfl
  | cons _ w ih => exact ih

private theorem run_residue {w : List Bool} {s t : State} (initial : residue_ok s.residue)
    (hit : run s w=some t) : residue_ok t.residue := by
  induction w generalizing s with
  | nil =>
    change some s=some t at hit
    cases hit
    exact initial
  | cons o w ih =>
    cases info : step s o with
    | none => simp [run,info,foldl_none] at hit
    | some middle =>
      apply ih (step_residue info)
      simpa [run,info] using hit

private theorem finale {m : ℕ} {r : ℤ} (pos : 0 < m) (odd : m%2=1) (small : m≤17)
    (phase : residue_ok r) : ReachWithin 9 (neg 2 m r) ⟨2,-1,1⟩ := by
  have found : words.any (fun p => decide (p.1=m ∧ p.2.length≤9))=true := by
    interval_cases m <;> first | decide +kernel | omega
  obtain ⟨p,pMem,pOk⟩ := List.any_eq_true.mp found
  obtain ⟨same,len⟩ := of_decide_eq_true pOk
  have rn : r.toNat < 9 := by change 0≤r ∧ r<9 at phase; omega
  have exact_r : (r.toNat:ℤ)=r := Int.toNat_of_nonneg phase.1
  have row := List.all_eq_true.mp table_checked p pMem
  have checked := of_decide_eq_true (List.all_eq_true.mp row r.toNat (List.mem_range.mpr rn))
  refine ⟨p.2,len,?_⟩
  simpa only [finish,run,neg,same,exact_r] using checked

/-- The physical input fixes these first bits. In the second case its exact
    dyadic valuation is one. -/
def initialWord (odd : Bool) : List Bool := if odd then [true] else [false,true]

private theorem first_negative {l : ℕ} (lp : 3≤l) (r : ℤ) (odd : Bool) :
    ∃ e m R, 2≤e ∧ e≤l ∧ 0 < m ∧ m<3^l ∧
      run ⟨l,2,r⟩ (initialWord odd)=some (neg e m R) := by
  cases odd with
  | true =>
    let p : ℕ := 3^l
    let m : ℕ := (p-7)/2
    have big : 27≤p := Nat.pow_le_pow_right (show 0 < (3:ℕ) by decide) lp
    have pc : (p:ℤ)=(3:ℤ)^l := by dsimp only [p]; push_cast; rfl
    have parity : (p:ℤ)%2=1 := pc ▸ pow_odd l
    have mp : 0 < m := by dsimp only [m]; omega
    have msmall : m<p := by dsimp only [m]; omega
    have offset : (3*(2:ℤ)+1-(3:ℤ)^l)/2=-(m:ℤ) := by
      rw [←pc]
      dsimp only [m]
      omega
    refine ⟨l,m,5*(3*r+1)%9,by omega,le_rfl,mp,msmall,?_⟩
    change step ⟨l,2,r⟩ true=some (neg l m (5*(3*r+1)%9))
    simp only [step,neg,show (2:ℤ)%2=0 by decide,ite_true,offset]
  | false =>
    let e : ℕ := l-1
    let p : ℕ := 3^e
    let m : ℕ := (p-1)/2
    have ee : e+1=l := by dsimp only [e]; omega
    have e2 : 2≤e := by dsimp only [e]; omega
    have el : e≤l := Nat.sub_le _ _
    have big : 9≤p := Nat.pow_le_pow_right (show 0 < (3:ℕ) by decide) e2
    have pc : (p:ℤ)=(3:ℤ)^e := by dsimp only [p]; push_cast; rfl
    have parity : (p:ℤ)%2=1 := pc ▸ pow_odd e
    have mp : 0 < m := by dsimp only [m]; omega
    have msmall : m<3^l := (show m<p by dsimp only [m]; omega).trans_le
      (Nat.pow_le_pow_right (by decide) el)
    have offset : ((1:ℤ)-(3:ℤ)^e)/2=-(m:ℤ) := by
      rw [←pc]
      dsimp only [m]
      omega
    have step1 : step ⟨l,2,r⟩ false=some ⟨l,1,5*r%9⟩ := by
      simp only [step,show (2:ℤ)%2=0 by decide,ite_true,Bool.false_eq_true,ite_false]
      rfl
    have step2 : step ⟨l,1,5*r%9⟩ true=some (neg e m (5*(3*(5*r%9)+1)%9)) := by
      have lz : l≠0 := by omega
      simp only [step,neg,show (1:ℤ)%2≠0 by decide,ite_false,ite_true,ite_eq_right lz]
      change some (⟨e,((1:ℤ)-(3:ℤ)^e)/2,_⟩ : State)=_
      rw [offset]
    refine ⟨e,m,5*(3*(5*r%9)+1)%9,e2,el,mp,msmall,?_⟩
    simp only [run,initialWord,Bool.false_eq_true,ite_false,List.foldl_cons,List.foldl_nil,Option.bind_some,step1,step2]

/-- A bounded control word starts on the exact parity of the physical exit,
    lowers the exponent to two, and contracts the offset before the finite finale. -/
theorem bounded_alignment {j : ℕ} (jp : 1≤j) (r : ℤ) (phase : residue_ok r) (odd : Bool) :
    ∃ tail : List Bool, (initialWord odd++tail).length ≤ 32*(j+3)^2 ∧
      run ⟨j+2,2,r⟩ (initialWord odd++tail)=some ⟨2,-1,1⟩ := by
  let l : ℕ := j+2
  have lp : 3≤l := by dsimp only [l]; omega
  have lpos : 0 < l := by omega
  obtain ⟨e,m,R,e2,el,mp,msize,first⟩ := first_negative lp r odd
  let d := e-2
  have de : 2+d=e := by dsimp only [d]; omega
  have dl : d≤l := (Nat.sub_le _ _).trans el
  obtain ⟨a,S,ap,ao,asize,desc⟩ := descend l lpos d m R (by omega) mp msize
  rw [de] at desc
  have sm : a-17 < 2^(2*l) := (Nat.sub_le _ _).trans_lt ((asize.trans (ternary_lt_binary lpos)))
  obtain ⟨b,T,bp,bo,bsize,localRound⟩ := short_offset l lpos (2*l) a S ap ao asize sm
  obtain ⟨u,ulen,uhit⟩ := desc.trans localRound
  have tPhase := run_residue (run_residue phase first) uhit
  obtain ⟨v,vlen,vhit⟩ := finale bp bo bsize tPhase
  have prefixLen : (initialWord odd).length≤2 := by cases odd <;> decide
  refine ⟨u++v,?_,run_append first (run_append uhit vhit)⟩
  simp only [List.length_append]
  have metric := Nat.mul_le_mul_right (2*l+1) dl
  have arith : 2+(d*(2*l+1)+2*l+3*(2*l)*(4*l+3))+9 ≤ 32*(l+1)^2 := by
    nlinarith only [metric,show 0≤l*l from Nat.zero_le _,show 0≤l from Nat.zero_le _]
  rw [show j+3=l+1 by rfl]
  omega

#print axioms HH
#print axioms OO
#print axioms HO
#print axioms OH
#print axioms table_checked
#print axioms round
#print axioms bounded_alignment
end CollatzConjecture.RayFortyExitParityControl
