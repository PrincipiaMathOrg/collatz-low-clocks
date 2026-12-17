import Collatz.Community.Ledger.SignedLinear

/-!
# Directed power transfers within the nine low profiles

There are twelve disjoint classes because we keep the two halves
of 224, 303 and 314 separate. Each supplies both paths on its own.
At an odd parameter t a single path suffices for signed tripling.
A different profile and a different path may be used at each t.
-/
namespace CollatzConjecture.SignedPower.Profiles
set_option maxRecDepth 58000
set_option maxHeartbeats 7200000
set_option exponentiation.threshold 8192

structure Leg where
  a : ℕ
  m : ℕ
  h : ℕ
deriving DecidableEq

structure Table where
  r : ℕ
  s : ℕ
  up : List Leg
  down : List Leg

def lo (l : Leg) := run l.h ⟨l.a,l.m⟩
def hi (l : Leg) := run l.h ⟨9*l.a-1,9*l.m⟩
def buy (l : Leg) (t : ℕ) := l.a+l.m*t
def gate (p : ℕ) : Option Form := some ⟨1,3^p⟩
def Goes (P : ℕ → Prop) (b : ℕ) := P b → P (9*b-1)
def Owes (P : ℕ → Prop) (ls : List Leg) (t : ℕ) :=
  ∀ l∈ls, Goes P (buy l t)

def minimum : ℕ := 2176782336
def maximum : ℕ := 356241772609588

def good (R : Table) (l : Leg) : Bool :=
  decide (0< l.a ∧ minimum≤ l.m ∧ l.a+l.m≤ maximum ∧ l.a%R.s=R.r ∧ l.m%R.s=0)

def walk (b : Option Form) : List Leg → Option Form → Bool
  | [],a => decide (a=b)
  | l::ls,a => decide (lo l=a ∧ a≠none) && walk b ls (hi l)

def allLegs (R : Table) := R.up++R.down

def apart (l k : Leg) : Bool :=
  let d:=Nat.gcd (2*l.m) (2*k.m)
  decide (l=k ∨ (l.a+l.m)%d≠(k.a+k.m)%d)

def certified (R : Table) : Bool :=
  decide (0< R.r ∧ R.r< R.s ∧ R.r%9=1 ∧ R.s%9=0 ∧ R.up.length≤6 ∧ R.down.length≤15)
  && (allLegs R).all (good R)
  && (allLegs R).all (fun l => (allLegs R).all (apart l))
  && walk (gate 16) R.up (gate 15) && walk (gate 15) R.down (gate 16)

variable {P : ℕ → Prop} {x y t u v a b s h : ℕ} {l k : Leg}
  {ls : List Leg} {f g : Option Form}

def evalAt (P : ℕ → Prop) (t : ℕ) : Option Form → Prop
  | none => False
  | some p => P (val p t)

theorem input (i : Inv P) (l : Leg) (t : ℕ) :
    evalAt P t (lo l) → P (buy l t) := by
  unfold lo
  cases e : run l.h ⟨l.a,l.m⟩ with
  | none => exact False.elim
  | some m => exact (run_ok i e t).mpr

theorem output (i : Inv P) (l : Leg) (t : ℕ) (p : 0< l.a) (n : hi l≠none) :
    P (9*buy l t-1) → evalAt P t (hi l) := by
  unfold hi at n ⊢
  rw [show 9*buy l t-1=9*l.a-1+9*l.m*t by
    unfold buy
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega]
  cases e : run l.h ⟨9*l.a-1,9*l.m⟩ with
  | none => contradiction
  | some m => exact (run_ok i e t).mp

theorem start (w : walk g ls f=true) (n : g≠none) : f≠none := by
  cases ls with
  | nil =>
    simp only [walk,decide_eq_true_eq] at w
    exact w.symm ▸ n
  | cons l ls =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at w
    exact w.1.2

theorem travel (i : Inv P) (w : walk g ls f=true) (n : g≠none)
    (p : ∀ l∈ls, 0< l.a) (r : Owes P ls t) : evalAt P t f → evalAt P t g := by
  induction ls generalizing f with
  | nil =>
    simp only [walk,decide_eq_true_eq] at w
    rw [w]; exact id
  | cons l ls ih =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at w
    rw [←w.1.1]
    intro c
    apply ih w.2 (fun k h => p k (List.mem_cons_of_mem l h))
      (fun k h => r k (List.mem_cons_of_mem l h))
    exact output i l t (p _ (by simp)) (start w.2 n)
      (r _ (by simp) (input i l t c))

def p213 : Table :=
  ⟨46,144,
   [⟨45838,2087354105856,33⟩,
    ⟨15310,695784701952,33⟩,
    ⟨1198,55037657088,23⟩],
   [⟨46,2176782336,12⟩,
    ⟨1198,57982058496,31⟩]⟩

def p214 : Table :=
  ⟨10,144,
   [⟨2314,115964116992,32⟩,
    ⟨6922,347892350976,32⟩],
   [⟨155530,7421703487488,38⟩,
    ⟨408970,19791209299968,41⟩]⟩

def p224a : Table :=
  ⟨244,576,
   [⟨4276,195689447424,28⟩,
    ⟨272692,12524124635136,34⟩],
   [⟨81460,5566277615616,36⟩,
    ⟨5210164,356241767399424,42⟩,
    ⟨8308,618475290624,36⟩,
    ⟨1396,36691771392,24⟩,
    ⟨8308,220150628352,25⟩,
    ⟨91252,2473901162496,38⟩,
    ⟨272692,7421703487488,38⟩]⟩

def p224b : Table :=
  ⟨532,576,
   [⟨275284,12524124635136,34⟩,
    ⟨53524,2473901162496,38⟩],
   [⟨208468,9895604649984,40⟩,
    ⟨14356,695784701952,33⟩,
    ⟨1227412,59373627899904,41⟩]⟩

def p225 : Table :=
  ⟨28,288,
   [⟨604,27518828544,22⟩,
    ⟨9820,463856467968,34⟩,
    ⟨410716,19791209299968,41⟩],
   [⟨211420,11132555231232,37⟩,
    ⟨1127260,59373627899904,41⟩,
    ⟨1738108,89060441849856,40⟩,
    ⟨3090268,158329674399744,44⟩,
    ⟨211420,5566277615616,36⟩,
    ⟨1127260,29686813949952,40⟩,
    ⟨1738108,44530220924928,39⟩,
    ⟨3090268,79164837199872,43⟩]⟩

def p235 : Table :=
  ⟨568,576,
   [⟨1729720,79164837199872,43⟩,
    ⟨20152,927712935936,35⟩,
    ⟨476344,22265110462464,38⟩,
    ⟨119224,5566277615616,36⟩],
   [⟨1024696,44530220924928,39⟩,
    ⟨2556856,112717121716224,34⟩,
    ⟨126136,5566277615616,36⟩,
    ⟨8632,347892350976,32⟩,
    ⟨2866744,118747255799808,42⟩,
    ⟨119224,4947802324992,39⟩,
    ⟨1024696,22265110462464,38⟩,
    ⟨2556856,56358560858112,33⟩,
    ⟨126136,2783138807808,35⟩,
    ⟨8632,173946175488,31⟩,
    ⟨4439224,89060441849856,40⟩,
    ⟨476344,9895604649984,40⟩,
    ⟨119224,2473901162496,38⟩]⟩

def p303a : Table :=
  ⟨91,288,
   [⟨25147,1236950581248,37⟩,
    ⟨20539,1043677052928,32⟩,
    ⟨291547,14843406974976,39⟩,
    ⟨24283,1236950581248,37⟩],
   [⟨4411,231928233984,33⟩,
    ⟨15931,927712935936,35⟩,
    ⟨20539,1236950581248,37⟩,
    ⟨3835,231928233984,33⟩,
    ⟨245467,14843406974976,39⟩]⟩

def p303b : Table :=
  ⟨235,288,
   [⟨1099,57982058496,31⟩,
    ⟨281899,14843406974976,39⟩],
   [⟨73675,3710851743744,37⟩,
    ⟨3115,154618822656,34⟩]⟩

def p313 : Table :=
  ⟨118,288,
   [⟨118,4831838208,29⟩,
    ⟨2710,110075314176,24⟩,
    ⟨14230,618475290624,36⟩],
   [⟨199702,9895604649984,40⟩,
    ⟨19990,990677827584,24⟩,
    ⟨149590,7421703487488,38⟩]⟩

def p314a : Table :=
  ⟨82,576,
   [⟨772498,19791209299968,41⟩,
    ⟨4427794,112717121716224,34⟩,
    ⟨3498130,89060441849856,40⟩,
    ⟨772498,39582418599936,42⟩,
    ⟨4427794,225434243432448,35⟩,
    ⟨3498130,178120883699712,41⟩],
   [⟨772498,33397665693696,37⟩,
    ⟨5251474,237494511599616,43⟩,
    ⟨1969426,89060441849856,40⟩,
    ⟨81874,3710851743744,37⟩,
    ⟨4427794,200385994162176,38⟩,
    ⟨3498130,158329674399744,44⟩,
    ⟨2744722,59373627899904,41⟩,
    ⟨128530,2783138807808,35⟩,
    ⟨910738,19791209299968,41⟩,
    ⟨222994,4947802324992,39⟩,
    ⟨2676178,59373627899904,41⟩,
    ⟨1786258,39582418599936,42⟩,
    ⟨879058,19791209299968,41⟩,
    ⟨4427794,100192997081088,37⟩,
    ⟨3498130,79164837199872,43⟩]⟩

def p314b : Table :=
  ⟨370,576,
   [⟨406450,19791209299968,41⟩,
    ⟨514738,25048249270272,35⟩,
    ⟨56242,2783138807808,35⟩],
   [⟨2674,115964116992,32⟩,
    ⟨144370,6262062317568,33⟩,
    ⟨56242,2473901162496,38⟩,
    ⟨2674,57982058496,31⟩,
    ⟨144370,3131031158784,32⟩,
    ⟨56242,1236950581248,37⟩]⟩

def p325 : Table :=
  ⟨460,576,
   [⟨1612,73383542784,25⟩,
    ⟨17164,782757789696,30⟩,
    ⟨28108,1391569403904,34⟩],
   [⟨581068,29686813949952,40⟩,
    ⟨4655116,237494511599616,43⟩,
    ⟨2944396,150289495621632,36⟩,
    ⟨4651084,237494511599616,43⟩,
    ⟨387532,19791209299968,41⟩,
    ⟨581068,14843406974976,39⟩,
    ⟨775756,19791209299968,41⟩,
    ⟨4969036,126806761930752,31⟩,
    ⟨6978700,178120883699712,41⟩,
    ⟨387532,9895604649984,40⟩]⟩

inductive Row where
  | p213 | p214 | p224a | p224b | p225 | p235 | p303a | p303b | p313 | p314a | p314b | p325
deriving DecidableEq

def table : Row → Table
  | .p213 => p213
  | .p214 => p214
  | .p224a => p224a
  | .p224b => p224b
  | .p225 => p225
  | .p235 => p235
  | .p303a => p303a
  | .p303b => p303b
  | .p313 => p313
  | .p314a => p314a
  | .p314b => p314b
  | .p325 => p325

theorem checked (r : Row) : certified (table r)=true := by
  cases r <;> decide +kernel

theorem separate (r s : Row) : r=s ∨
    (table r).r % Nat.gcd (table r).s (table s).s ≠
    (table s).r % Nat.gcd (table r).s (table s).s := by
  cases r <;> cases s <;> decide +kernel

variable {r q : Row}

def Support (r : Row) (l : Leg) := l∈allLegs (table r)
def Member (r : Row) (x : ℕ) := x%(table r).s=(table r).r

structure Verified (r : Row) : Prop where
  form : 0<(table r).r ∧ (table r).r<(table r).s ∧ (table r).r%9=1 ∧
    (table r).s%9=0 ∧ (table r).up.length≤6 ∧ (table r).down.length≤15
  leg : ∀ l, Support r l → 0< l.a ∧ minimum≤ l.m ∧ l.a+l.m≤ maximum ∧
    l.a%(table r).s=(table r).r ∧ l.m%(table r).s=0
  disjoint : ∀ l, Support r l → ∀ k, Support r k → l=k ∨
    (l.a+l.m)%Nat.gcd (2*l.m) (2*k.m) ≠ (k.a+k.m)%Nat.gcd (2*l.m) (2*k.m)
  up : walk (gate 16) (table r).up (gate 15)=true
  down : walk (gate 15) (table r).down (gate 16)=true

theorem verified (r : Row) : Verified r := by
  have e:=checked r
  simp only [certified,good,apart,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
  exact ⟨e.1.1.1.1,e.1.1.1.2,e.1.1.2,e.1.2,e.2⟩

theorem in_row (a : Support r l) (t : ℕ) : Member r (buy l t) := by
  obtain ⟨_,_,_,w,e⟩:=(verified r).leg l a
  unfold Member buy
  rw [Nat.add_mod,Nat.mul_mod,e,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,w]

theorem valid (a : Support r l) (t : ℕ) : 0< buy l t ∧ buy l t%9=1 := by
  have f:=(verified r).form
  have h:=in_row a t
  unfold Member at h
  have p:=((verified r).leg _ a).1
  exact ⟨by unfold buy;omega,by
    rw [←Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero f.2.2.2.1),h,f.2.2.1]⟩

theorem row_unique (x : Member r t) (y : Member q t) : r=q := by
  rcases separate r q with a|a
  · exact a
  unfold Member at x y
  apply False.elim ∘ a
  rw [←x,←y,Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left _ _),
    Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _)]

theorem amount (a : Support r l) (o : t%2=1) :
    minimum*t≤ buy l t ∧ buy l t≤ maximum*t := by
  obtain ⟨_,f,g,_⟩:=(verified r).leg l a
  have b:=Nat.mul_le_mul_right t f
  have d:=Nat.mul_le_mul_right t g
  have w:=Nat.le_mul_of_pos_right l.a (by omega : 0< t)
  rw [Nat.add_mul] at d
  unfold buy
  omega

theorem odd_mod (o : t%2=1) (l : Leg) (d : ℕ) (v : d∣2*l.m) :
    buy l t%d=(l.a+l.m)%d := by
  have w : buy l t=l.a+l.m+(2*l.m)*(t/2) := by
    unfold buy
    calc
      _ = l.a+l.m*(2*(t/2)+1) := by congr 2;omega
      _ = _ := by ring
  rw [w,Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd v,zero_mul,Nat.zero_mod,
      add_zero,Nat.mod_mod]

theorem unique (a : Support r l) (b : Support q k) (o : t%2=1) (p : u%2=1)
    (e : buy l t=buy k u) : r=q ∧ l=k ∧ t=u := by
  have j:=row_unique (in_row a t) (show Member q (buy l t) by rw [e];exact in_row b u)
  subst q
  have f : l=k := by
    rcases (verified r).disjoint l a k b with w|w
    · exact w
    apply False.elim ∘ w
    rw [←odd_mod o l _ (Nat.gcd_dvd_left _ _),
        ←odd_mod p k _ (Nat.gcd_dvd_right _ _),e]
  subst k
  have m : 0< l.m := (show 0< minimum by decide).trans_le ((verified r).leg l a).2.1
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left m (Nat.add_left_cancel e)⟩

theorem ups (a : l∈(table r).up) : Support r l :=
  List.mem_append.mpr (.inl a)

theorem downs (a : l∈(table r).down) : Support r l :=
  List.mem_append.mpr (.inr a)

theorem rise (i : Inv P) (r : Row) (o : t%2=1) (w : Owes P (table r).up t) :
    P (3^14*t) → P (3^15*t) := by
  have h:=travel i (verified r).up (by decide)
    (fun l a => ((verified r).leg l (ups a)).1) w
  exact fun f => (pair_iff i o 15).mpr (h ((pair_iff i o 14).mp f))

theorem fall (i : Inv P) (r : Row) (o : t%2=1) (w : Owes P (table r).down t) :
    P (3^15*t) → P (3^14*t) := by
  have h:=travel i (verified r).down (by decide)
    (fun l a => ((verified r).leg l (downs a)).1) w
  exact fun f => (pair_iff i o 14).mpr (h ((pair_iff i o 15).mp f))

/- Opposite failures at the same parameter within every row. -/
def Conflict (P : ℕ → Prop) (r : Row) (t : ℕ) :=
  ∃ l∈(table r).up, ∃ k∈(table r).down,
    let x:=buy l t
    let y:=buy k t
    Member r x ∧ Member r y ∧ x≠y ∧
    minimum*t≤ x ∧ x≤ maximum*t ∧ minimum*t≤ y ∧ y≤ maximum*t ∧
    ¬P x ∧ P (9*x-1) ∧ P y ∧ ¬P (9*y-1)

theorem opposed (i : Inv P) (o : t%2=1) (s : P (3^15*t)) (d : ¬P (3^14*t))
    (r : Row) : Conflict P r t := by
  classical
  have a : ¬Owes (fun y => ¬P y) (table r).up t := fun h => rise (inv_neg i) r o h d s
  have b : ¬Owes P (table r).down t := fun h => d (fall i r o h s)
  unfold Owes Goes at a b
  push Not at a b
  obtain ⟨l,w,c,f⟩:=a
  obtain ⟨k,h,g,z⟩:=b
  have j:=ups w
  have e:=downs h
  have del : buy l t≠buy k t := fun eq => c (eq.symm ▸ g)
  exact ⟨l,w,k,h,in_row j t,in_row e t,del,(amount j o).1,(amount j o).2,
    (amount e o).1,(amount e o).2,c,f,g,z⟩

theorem first_failure (h : ¬(NoNontrivialCycle ∧ NoDivergentOrbit)) :
    ∃ t, t%2=1 ∧ Prior Reach t ∧ Reach (3^15*t) ∧ ¬Reach (3^14*t) ∧
      ∀ r, Conflict Reach r t := by
  classical
  have w : ∃ t : ℕ, t%2=1 ∧ Reach (3^15*t) ∧ ¬Reach (3^14*t) := by
    have b:=mt open_steps_iff.mpr h
    unfold Trip at b
    push Not at b
    exact b
  obtain ⟨o,s,d⟩:=Nat.find_spec w
  refine ⟨Nat.find w,o,?_,s,d,opposed invariant o s d⟩
  intro u m l a
  exact Classical.byContradiction fun c => Nat.find_min w l ⟨m,a,c⟩

/- True selects the up path in reverse, false the forward down path. -/
abbrev Pick := Row × Bool
def legs (q : Pick) := if q.2 then (table q.1).up else (table q.1).down
def Due (P : ℕ → Prop) (q : Pick) (x : ℕ) :=
  if q.2 then P (9*x-1) → P x else Goes P x
def Pays (P : ℕ → Prop) (q : Pick) (t : ℕ) :=
  ∀ l∈legs q, Due P q (buy l t)

theorem selected {s : Pick} (a : l∈legs s) : Support s.1 l := by
  unfold legs at a
  split at a
  · exact ups a
  exact downs a

theorem payment {s : Pick} (i : Inv P) (o : t%2=1) (e : Pays P s t) :
    P (3^15*t) → P (3^14*t) := by
  obtain ⟨r,b⟩:=s
  cases b with
  | false => exact fall i r o e
  | true =>
    have h : Owes (fun y => ¬P y) (table r).up t :=
      fun l v f g => f (e l v g)
    exact fun w => Classical.byContradiction fun z => rise (inv_neg i) r o h z w

theorem paid_if_done (h : NoNontrivialCycle ∧ NoDivergentOrbit) (s : Pick) (t : ℕ) :
    Pays Reach s t := by
  intro l w
  have p:=(valid (selected w) t).1
  have a:=collatz_of_open_steps h.1 h.2
  unfold Due
  split
  · exact fun _ => a _ p
  exact fun _ => a _ (by omega)

def Remaining (P : ℕ → Prop) :=
  ∀ t : ℕ, t%2=1 → Prior P t → ∃ s : Pick, Pays P s t

theorem single (s : Pick) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ t : ℕ, t%2=1 → Pays Reach s t := by
  exact ⟨fun h t _ => paid_if_done h s t,fun h =>
    open_steps_iff.mpr (fun t o => payment invariant o (h t o))⟩

theorem induction (i : Inv P) (h : Remaining P) : Trip P := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro o
    obtain ⟨s,v⟩:=h t o (fun u a w => ih u w a)
    exact payment i o v

theorem remaining_steps :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining Reach :=
  ⟨fun h t _ _ => ⟨(.p314a,true),paid_if_done h _ t⟩,
   fun h => open_steps_iff.mpr (induction invariant h)⟩


#print axioms input
#print axioms output
#print axioms start
#print axioms travel
#print axioms checked
#print axioms separate
#print axioms verified
#print axioms in_row
#print axioms valid
#print axioms row_unique
#print axioms amount
#print axioms odd_mod
#print axioms unique
#print axioms ups
#print axioms downs
#print axioms rise
#print axioms fall
#print axioms opposed
#print axioms first_failure
#print axioms selected
#print axioms payment
#print axioms paid_if_done
#print axioms single
#print axioms induction
#print axioms remaining_steps
end CollatzConjecture.SignedPower.Profiles
