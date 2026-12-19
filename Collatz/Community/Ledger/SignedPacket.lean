import Collatz.Community.Ledger.SignedLinear

/-!
# A bounded set of affine comparisons at every unit input

Every use of the signed hypothesis at u is connected to the original
parameter x by a relation a*x+c=b*u+d with a,b positive and all
four coefficients bounded independently of x. The sign may be chosen
separately at each x.
-/
namespace CollatzConjecture.SignedPower.Packet
set_option maxRecDepth 48000
set_option maxHeartbeats 4600000
set_option exponentiation.threshold 8192

def NearBy (K x y : ℕ) :=
  ∃ a b c d : ℕ, 0< a ∧ 0< b ∧ a≤ K ∧ b≤ K ∧ c≤ K ∧ d≤ K ∧ a*x+c=b*y+d

def Required (K x : ℕ) (P : ℕ → Prop) :=
  ∀ u : ℕ, u%2=1 → NearBy K x u → Arrow 15 14 P u

def Affordable (Q : Claim) : Prop :=
  ∃ K, ∀ P, Inv P → ∀ x, Required K x P → Q P x

variable {Q R S : Claim} {P : ℕ → Prop}
  {p q k j x y z n t d b K L : ℕ} {o : Bool}

theorem widen (r : NearBy K x y) (v : K≤ L) : NearBy L x y := by
  obtain ⟨a,b,c,d,i,j,h,l,m,n,e⟩:=r
  exact ⟨a,b,c,d,i,j,h.trans v,l.trans v,m.trans v,n.trans v,e⟩

theorem invert (r : NearBy K x y) : NearBy K y x := by
  obtain ⟨a,b,c,d,i,j,h,l,m,n,e⟩:=r
  exact ⟨b,a,d,c,j,i,l,h,n,m,e.symm⟩

theorem compose (r : NearBy K x y) (s : NearBy L y z) :
    NearBy (K*L+K*L) x z := by
  obtain ⟨a,b,c,d,i,j,h,l,m,n,e⟩:=r
  obtain ⟨u,v,w,t,p,q,A,B,C,D,f⟩:=s
  refine ⟨a*u,b*v,c*u+b*w,d*u+b*t,by positivity,by positivity,
    (Nat.mul_le_mul h A).trans (Nat.le_add_right ..),
    (Nat.mul_le_mul l B).trans (Nat.le_add_right ..),
    Nat.add_le_add (Nat.mul_le_mul m A) (Nat.mul_le_mul l C),
    Nat.add_le_add (Nat.mul_le_mul n A) (Nat.mul_le_mul l D),?_⟩
  calc
    _ = (a*x+c)*u+b*w := by ring
    _ = (b*y+d)*u+b*w := by rw [e]
    _ = b*(u*y+w)+d*u := by ring
    _ = b*(v*z+t)+d*u := by rw [f]
    _ = _ := by ring

theorem free_claim (h : ∀ P, Inv P → ∀ x, Q P x) : Affordable Q :=
  ⟨0,fun P i x _ => h P i x⟩

theorem send (a : Affordable Q) (f : ∀ P, Inv P → ∀ x, Q P x → R P x) :
    Affordable R := by
  obtain ⟨K,h⟩:=a
  exact ⟨K,fun P i x r => f P i x (h P i x r)⟩

theorem combine (a : Affordable Q) (b : Affordable R)
    (f : ∀ P, Inv P → ∀ x, Q P x → R P x → S P x) : Affordable S := by
  obtain ⟨K,h⟩:=a
  obtain ⟨L,g⟩:=b
  exact ⟨max K L,fun P i x r => f P i x
    (h P i x (fun u o d => r u o (widen d (le_max_left ..))))
    (g P i x (fun u o d => r u o (widen d (le_max_right ..))))⟩

theorem within (a : Affordable Q) (k : ℕ) :
    Affordable (fun P x => ∀ y, NearBy k x y → Q P y) := by
  obtain ⟨K,h⟩:=a
  exact ⟨k*K+k*K,fun P i x r y v => h P i y (fun u o d => r u o (compose v d))⟩

theorem along (a : Affordable Q) (r s : ℕ) (l : 0< s) :
    Affordable (fun P x => Q P (r+s*x)) := by
  apply send (within a (r+s))
  intro P _ x u
  exact u _ ⟨s,1,r,0,l,by decide,by omega,by omega,by omega,by omega,by omega⟩

theorem quotient (a : Affordable Q) (k : ℕ) (v : 0< k) :
    Affordable (fun P x => Q P (x/k)) := by
  apply send (within a k)
  intro P _ x u
  exact u _ ⟨1,k,0,x%k,by decide,v,v,le_rfl,Nat.zero_le _,(Nat.mod_lt x v).le,
    by simpa [Nat.add_comm] using (Nat.mod_add_div x k).symm⟩

theorem ordered : Affordable (DropAt true 15) := by
  refine ⟨1,fun P i x r a w => ?_⟩
  have u:=a rfl
  have h:=pair_iff i u 14
  have g:=pair_iff i u 15
  unfold F at w ⊢
  rw [show 3^15*(3*x)=3^(15+1)*x by ring] at w
  exact h.mp (r x u ⟨1,1,0,0,by decide,by decide,le_rfl,le_rfl,by decide,by decide,rfl⟩
    (g.mpr w))

theorem extend_drop (a : Affordable (DropAt o p)) (l : p≤ q) :
    Affordable (DropAt o q) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le l
  apply send (along a 0 (3^k) (by positivity))
  intro P _ x w b f
  simp only [zero_add] at w
  rw [←scale p k, Nat.mul_left_comm (3^k) 3] at f
  exact (scale p k _).mp (w (dom b k) f)


theorem reduce_column (a : Domain o y) (l : j≤ k)
    (r : ∀ v, v< k → DropAt o p P (3^v*y)) :
    F P p (3^k*y) → F P p (3^j*y) := by
  induction k,l using Nat.le_induction with
  | base => exact id
  | succ k l ih =>
    rw [pow_succ',Nat.mul_assoc]
    exact fun w => ih (fun v h => r v (by omega)) (r k (by omega) (dom a k) w)

def Size (p : ℕ) := 3^(ceiling p)+(2^(ceiling p)*729+729*3^p+729)

theorem short_lift (i : Inv P) (h : ∀ y, NearBy (Size p) x y → DropAt o p P y)
    (a : Domain o x) (u : x%3≠0) : P x → F P p x := by
  obtain ⟨n,w,b,V,e⟩:=bounded_align u (17+2*p) p
  change n≤ ceiling p at V
  have NN : 0<3^(ceiling p) := by positivity
  have root (j : ℕ) (v : j≤ ceiling p) : DropAt o p P (3^j*x) := by
    have f : (3:ℕ)^j≤3^(ceiling p) := Nat.pow_le_pow_right (by decide) v
    unfold Size at h
    exact h _ ⟨3^j,1,0,0,by positivity,by decide,by omega,by omega,by omega,by omega,by simp⟩
  have turn (j : ℕ) (v : j<6) : DropAt o p P (3^j*w) := by
    have f : (3:ℕ)^j≤729 := Nat.pow_le_pow_right (by decide) (show j≤6 by omega)
    have l : 2^n*3^j≤2^(ceiling p)*729 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) V) f
    unfold Size at h
    refine h _ ⟨2^n*3^j,729*3^p,0,3^j,by positivity,by positivity,by omega,by omega,
      by omega,by omega,?_⟩
    rw [Nat.mul_right_comm (2^n) (3^j) x,e]
    ring
  have t : Near (3^p*w) := by
    unfold Near
    rw [←e]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ) (show 17≤ n by omega)) _
  have z : Domain o w := by
    intro _
    obtain ⟨v,r⟩:=residue t
    have m : 3^p*w%2=1 := by
      rw [r,Nat.add_mod,Nat.mul_mod,show (131072:ℕ)%2=0 by decide,zero_mul]
      rfl
    rwa [Nat.mul_mod,odd_power,one_mul,Nat.mod_mod] at m
  intro j
  have top : F P p (3^6*w) := by
    unfold F
    rw [Nat.mul_left_comm (3^p) (3^6)]
    change P (1+729*(3^p*w))
    rw [←e]
    exact (doubles i n x).mpr j
  have out (r : ℕ) (l : r≤ ceiling p) (v : P (1+2^(2*(p+r))*x)) : F P p x := by
    have k:=(pairs i (p+r) x).mp v
    rw [pow_add 3 p,Nat.mul_assoc] at k
    have f:=reduce_column (P:=P) (p:=p) a (Nat.zero_le r) (fun j b => root j (by omega)) k
    simpa using f
  have parity : (∃ r, n=6+2*(p+r)) ∨ (∃ r, n=13+2*(p+r)) := by
    by_cases r : n%2=0
    · exact .inl ⟨(n-6-2*p)/2,by omega⟩
    exact .inr ⟨(n-13-2*p)/2,by omega⟩
  rcases parity with ⟨r,rfl⟩|⟨r,rfl⟩
  · have f : P (1+27*(3^p*w)) := by
      rw [Nat.mul_left_comm 27 (3^p)]
      exact reduce_column z (show 3≤6 by decide) turn top
    rw [pow_add 2 6,Nat.mul_assoc] at e
    exact out r (by omega) ((six i t e.symm).mp f)
  rw [pow_add 2 13,Nat.mul_assoc] at e
  have base:=reduce_column z (Nat.zero_le 6) turn top
  rw [pow_zero,one_mul] at base
  exact out r (by omega) ((thirteen i t e.symm).mp base)

theorem plus_at (a : Affordable (DropAt o p)) :
    Affordable (PlusAt o p) := by
  apply send (within a (Size p))
  exact fun _ i _ h => short_lift i h

theorem minus_at (a : Affordable (EqualAt o p)) :
    Affordable (MinusAt o p) := by
  apply send (within a (Size p))
  intro P i x f d u z
  have h : ∀ y, NearBy (Size p) x y → DropAt o p (fun m => ¬P m) y :=
    fun y b a w v => w ((f y b a).mpr v)
  exact Classical.byContradiction fun v => short_lift (inv_neg i) h d u v z

open private okUp24 okUp20 okUp18 okUp17 okUp16 ok15 ok14 ok13 ok12 ok11 ok10 ok9 ok8 ok7 ok6 ok5 ok4 ok3 okLow1 okLow2 okLow4 okLow5 okLow7 okLow8 from Collatz.Community.Ledger.SignedPower


theorem extend_equal (a : Affordable (EqualAt o p)) (l : p≤ q) :
    Affordable (EqualAt o q) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le l
  apply send (along a 0 (3^k) (by positivity))
  intro P _ x w b
  simp only [zero_add] at w
  rw [←scale p k,←scale p k,Nat.mul_left_comm (3^k) 3]
  exact w (dom b k)

def Relation (both : Bool) (A B : Prop) := (A → B) ∧ (both=true → B → A)
def Budget (both o : Bool) (p q : ℕ) :=
  (∀ k, p≤ k → Affordable (fun P x =>
    Domain o x → x%3≠0 → Relation both (P x) (F P k x))) ∧
  (∀ k, q≠0 → q≤ k → Affordable (fun P x =>
    Domain o x → x%3≠0 → Relation both (F P k x) (P x)))

theorem one_way (a : Affordable (DropAt o p)) (b : q≠0 → Affordable (EqualAt o q)) :
    Budget false o p q := by
  constructor
  · intro k v
    apply send (plus_at (extend_drop a v))
    exact fun P _ x u d z => ⟨u d z,by simp⟩
  intro k l v
  apply send (minus_at (extend_equal (b l) v))
  exact fun P _ x u d z => ⟨u d z,by simp⟩

def JumpsFrom (o : Bool) (p : ℕ) :=
  ∀ k, p≤ k → Affordable (fun P x => Domain o x → x%3≠0 → (P x ↔ F P k x))

theorem jumps_of_equal (a : Affordable (EqualAt o p)) : JumpsFrom o p := by
  intro k e
  have y:=extend_equal a e
  have d : Affordable (DropAt o k) := send y (fun _ _ _ w b => (w b).mp)
  apply combine (plus_at d) (minus_at y)
  exact fun _ _ _ v w b z => ⟨v b z,w b z⟩

theorem both_ways (a : JumpsFrom o p) : Budget true o p p := by
  constructor
  · intro k l
    apply send (a k l)
    exact fun _ _ _ z b u => ⟨(z b u).mp,fun _ => (z b u).mpr⟩
  intro k _ l
  apply send (a k l)
  exact fun _ _ _ z b u => ⟨(z b u).mpr,fun _ => (z b u).mp⟩

variable {both : Bool} {f g : Form} {zs : List Link}

theorem one_link {z : Link} (e : Budget both o p q) (a : Good o p q f z) (pos : 0< z.base.m) :
    Affordable (fun P t => Relation both (P (val f t)) (P (val z.out t))) := by
  obtain ⟨u,m,l,b,w,s,v⟩:=a
  have unit (t : ℕ) : val z.base t%3≠0 := by
    unfold val
    rwa [Nat.add_mod,Nat.mul_mod,m,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
  have domain (t : ℕ) : Domain o (val z.base t) := by
    intro r
    unfold val
    rw [Nat.add_mod,Nat.mul_mod,(l r).1,(l r).2,zero_mul]
    rfl
  have same (P : ℕ → Prop) (t : ℕ) :
      P (val (liftedForm z) t) ↔ F P z.k (val z.base t) := by
    simp only [F,liftedForm,val,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  cases y : z.rev with
  | false =>
    apply send (along (e.1 _ b) z.base.a z.base.m pos)
    intro P i t h
    have r:=h (domain t) (unit t)
    have c:=contact i s t
    have d:=contact i v t
    simp only [y,Bool.false_eq_true,ite_false] at c d
    exact ⟨fun a => d.mp ((same P t).mpr (r.1 (c.mpr a))),
      fun m a => c.mp (r.2 m ((same P t).mp (d.mpr a)))⟩
  | true =>
    apply send (along (e.2 _ (w y).1 (w y).2) z.base.a z.base.m pos)
    intro P i t h
    have r:=h (domain t) (unit t)
    have c:=contact i s t
    have d:=contact i v t
    simp only [y,ite_true] at c d
    exact ⟨fun a => c.mp (r.1 ((same P t).mp (d.mpr a))),
      fun m a => d.mp ((same P t).mpr (r.2 m (c.mpr a)))⟩

theorem many_links (e : Budget both o p q) (a : check o p q g zs f=true)
    (positive : zs.all (fun z => decide (0< z.base.m))=true) :
    Affordable (fun P t => Relation both (P (val f t)) (P (val g t))) := by
  induction zs generalizing f with
  | nil =>
    simp only [check,decide_eq_true_eq] at a
    rw [a]
    exact free_claim (fun _ _ _ => ⟨id,fun _ => id⟩)
  | cons z zs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at a
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at positive
    apply combine (one_link e a.1 positive.1) (ih a.2 positive.2)
    exact fun _ _ _ l r => ⟨fun x => r.1 (l.1 x),fun m x => l.2 m (r.2 m x)⟩

theorem affordable_path (e : Budget false o p q) (a : check o p q g zs f=true)
    (v : zs.all (fun z => decide (0< z.base.m))=true := by decide +kernel) :
    Affordable (fun P t => P (val f t) → P (val g t)) :=
  send (many_links e a v) (fun _ _ _ z => z.1)

theorem affordable_walk (e : JumpsFrom o p) (a : check o p p g zs f=true)
    (v : zs.all (fun z => decide (0< z.base.m))=true := by decide +kernel) :
    Affordable (fun P t => P (val f t) ↔ P (val g t)) :=
  send (many_links (both_ways e) a v) (fun _ _ _ z => ⟨z.1,z.2 rfl⟩)


theorem down_from (a : 15≤ k) : Affordable (DropAt true k) :=
  extend_drop (o:=true) (p:=15) ordered a

theorem level24 : Affordable (EqualAt true 24) := by
  have u : Affordable (fun P x => F P 24 x → F P 26 x) :=
    affordable_path (one_way (p:=15) (o:=true) (q:=0) ordered (by simp)) okUp24
  have g : Affordable (fun P x => Domain true x → F P 24 x → F P 25 x) := by
    apply combine u (down_from (k:=25) (by decide))
    intro P _ x h d o a
    exact d o ((scale 25 1 x).mpr (h a))
  apply combine (down_from (k:=24) (by decide)) g
  exact fun _ _ x d a o => ⟨d o,fun z => (scale 24 1 x).mpr (a o z)⟩

theorem shift_level (b : 15≤ k)
    (h : Affordable (fun P x => F P k x → P (2+3^(k+1)*x))) :
    Affordable (EqualAt true k) := by
  have g : Affordable (fun P x => F P k x → F P k (2*x)) :=
    send h (fun _ i x u v => (dbl i k x).mpr (u v))
  have a : Affordable (fun P x => F P k x → F P k (3*x)) := by
    apply combine g (along g 0 2 (by decide))
    intro P i x u v w
    rw [zero_add] at v
    apply (four i k x).mp
    rw [show 4*x=2*(2*x) by omega]
    exact v (u w)
  apply combine (down_from b) a
  exact fun _ _ _ d r o => ⟨d o,r⟩

theorem level20 : Affordable (EqualAt true 20) :=
  shift_level (by decide)
    (affordable_path (one_way (p:=15) (o:=true) ordered (fun _ => level24)) okUp20)

theorem level18 : Affordable (EqualAt true 18) :=
  shift_level (by decide)
    (affordable_path (one_way (p:=15) (o:=true) ordered (fun _ => level20)) okUp18)

theorem level17 : Affordable (EqualAt true 17) :=
  shift_level (by decide)
    (affordable_path (one_way (p:=15) (o:=true) ordered (fun _ => level18)) okUp17)

theorem level16 : Affordable (EqualAt false 16) := by
  have h : Affordable (fun P x => F P 16 x ↔ F P 17 x) :=
    affordable_walk (jumps_of_equal level17) okUp16
  exact send h (fun _ _ x v _ => (scale 16 1 x).trans v.symm)

theorem insert_level (j : JumpsFrom false (p+1))
    (a : Affordable (fun P x => x%3≠0 → (P x ↔ F P p x))) :
    JumpsFrom false p := by
  intro k b
  by_cases e : p=k
  · subst k
    exact send a (fun _ _ _ u _ => u)
  exact j k (by omega)

theorem drop_trit (j : JumpsFrom false (p+1)) (v : p< q)
    (a : Affordable (fun P x => F P p x ↔ F P q x)) : JumpsFrom false p := by
  apply insert_level j
  apply combine (j q v) a
  exact fun _ _ _ z h u => (z (by simp [Domain]) u).trans h.symm

theorem drop_bit (j : JumpsFrom false (p+1))
    (a : Affordable (fun P x => F P p x ↔ F P p (2*x))) : JumpsFrom false p := by
  apply drop_trit (q:=p+1) j (by omega)
  apply combine a (along a 0 2 (by decide))
  intro P i x v w
  rw [zero_add] at w
  have e:=v.trans w
  rw [show 2*(2*x)=4*x by omega] at e
  exact e.trans ((four i p x).trans (scale p 1 x))

theorem cheaper15 (a : JumpsFrom false 16) : JumpsFrom false 15 := by
  apply drop_trit (q:=16) a (by decide)
  exact affordable_walk a ok15

theorem cheaper14 (a : JumpsFrom false 15) : JumpsFrom false 14 := by
  apply drop_trit (q:=16) a (by decide)
  exact affordable_walk a ok14

theorem cheaper13 (a : JumpsFrom false 14) : JumpsFrom false 13 := by
  apply drop_trit (q:=15) a (by decide)
  exact affordable_walk a ok13

theorem cheaper12 (a : JumpsFrom false 13) : JumpsFrom false 12 := by
  apply drop_bit a
  apply send (affordable_walk a ok12)
  exact fun _ i x z => z.trans (dbl i 12 x).symm

theorem cheaper11 (a : JumpsFrom false 12) : JumpsFrom false 11 := by
  apply drop_trit (q:=13) a (by decide)
  exact affordable_walk a ok11

theorem cheaper10 (a : JumpsFrom false 11) : JumpsFrom false 10 := by
  apply drop_bit a
  apply send (along (affordable_walk a ok10) 0 2 (by decide))
  intro P i x f
  rw [zero_add] at f
  change F P 10 (2*x) ↔ P (2+3^10*(2*x)) at f
  rw [show 2+3^10*(2*x)=2*(1+3^10*x) by ring] at f
  exact (f.trans (i.twice _)).symm

theorem cheaper9 (a : JumpsFrom false 10) : JumpsFrom false 9 := by
  apply drop_trit (q:=11) a (by decide)
  exact affordable_walk a ok9

theorem cheaper8 (a : JumpsFrom false 9) : JumpsFrom false 8 := by
  apply drop_trit (q:=9) a (by decide)
  exact affordable_walk a ok8

theorem cheaper7 (a : JumpsFrom false 8) : JumpsFrom false 7 := by
  apply drop_trit (q:=8) a (by decide)
  exact affordable_walk a ok7

theorem cheaper6 (a : JumpsFrom false 7) : JumpsFrom false 6 := by
  apply drop_trit (q:=7) a (by decide)
  exact affordable_walk a ok6

theorem cheaper5 (a : JumpsFrom false 6) : JumpsFrom false 5 := by
  apply drop_trit (q:=6) a (by decide)
  exact affordable_walk a ok5

theorem cheaper4 (a : JumpsFrom false 5) : JumpsFrom false 4 := by
  apply drop_bit a
  apply send (affordable_walk a ok4)
  exact fun _ i x z => z.trans (dbl i 4 x).symm

theorem cheaper3 (a : JumpsFrom false 4) : JumpsFrom false 3 := by
  apply drop_bit a
  apply send (affordable_walk a ok3)
  exact fun _ i x z => z.trans (dbl i 3 x).symm

theorem affordable3 : JumpsFrom false 3 :=
  cheaper3 (cheaper4 (cheaper5 (cheaper6 (cheaper7 (cheaper8 (cheaper9 (cheaper10 (cheaper11 (cheaper12 (cheaper13 (cheaper14 (cheaper15 (jumps_of_equal level16)))))))))))))
theorem joint (a : Affordable Q) (b : Affordable R) :
    Affordable (fun P x => Q P x ∧ R P x) :=
  combine a b (fun _ _ _ h l => ⟨h,l⟩)

def LowClass (a : ℕ) : Claim := fun P t => P (a+9*t) ↔ F P 2 (a+9*t)

theorem affordable2 : JumpsFrom false 2 := by
  apply insert_level affordable3
  have w1 : Affordable (LowClass 1) := by
    apply send (affordable_walk affordable3 okLow1)
    intro P _ t f
    unfold LowClass F
    rw [show 1+3^2*(1+9*t)=10+81*t by ring]
    exact f
  have w2 : Affordable (LowClass 2) := by
    apply send (affordable_walk affordable3 okLow2)
    intro P _ t f
    unfold LowClass F
    rw [show 1+3^2*(2+9*t)=19+81*t by ring]
    exact f
  have w4 : Affordable (LowClass 4) := by
    apply send (affordable_walk affordable3 okLow4)
    intro P _ t f
    unfold LowClass F
    rw [show 1+3^2*(4+9*t)=37+81*t by ring]
    exact f
  have w5 : Affordable (LowClass 5) := by
    apply send (affordable_walk affordable3 okLow5)
    intro P _ t f
    unfold LowClass F
    rw [show 1+3^2*(5+9*t)=46+81*t by ring]
    exact f
  have w7 : Affordable (LowClass 7) := by
    apply send (affordable_walk affordable3 okLow7)
    intro P _ t f
    unfold LowClass F
    rw [show 1+3^2*(7+9*t)=64+81*t by ring]
    exact f
  have w8 : Affordable (LowClass 8) := by
    apply send (affordable_walk affordable3 okLow8)
    intro P _ t f
    unfold LowClass F
    rw [show 1+3^2*(8+9*t)=73+81*t by ring]
    exact f
  apply send (quotient (joint w1 (joint w2 (joint w4 (joint w5 (joint w7 w8))))) 9 (by decide))
  intro P _ x f u
  obtain ⟨a,b,c,d,e,g⟩:=f
  have z : x=1+9*(x/9) ∨ x=2+9*(x/9) ∨ x=4+9*(x/9) ∨ x=5+9*(x/9) ∨
      x=7+9*(x/9) ∨ x=8+9*(x/9) := by omega
  rcases z with v|v|v|v|v|v
  · rw [v];exact a
  · rw [v];exact b
  · rw [v];exact c
  · rw [v];exact d
  · rw [v];exact e
  · rw [v];exact g


/- Adjacency after splitting t modulo 24. -/
def links : ℕ → List Link
  | 0 => [⟨⟨1,48⟩,⟨1,27⟩,4,2,true⟩]
  | 1 => []
  | 2 => [⟨⟨5,48⟩,⟨1,9⟩,4,3,true⟩]
  | 3 => [⟨⟨7,48⟩,⟨13,81⟩,4,2,true⟩]
  | 4 => [⟨⟨1,6⟩,⟨2,9⟩,1,2,true⟩,
          ⟨⟨5,24⟩,⟨17,81⟩,3,3,false⟩]
  | 5 => [⟨⟨2,9⟩,⟨19,81⟩,0,2,false⟩,
          ⟨⟨11,48⟩,⟨20,81⟩,4,2,true⟩]
  | 6 => [⟨⟨13,48⟩,⟨8,27⟩,4,3,true⟩]
  | 7 => [⟨⟨23,72⟩,⟨80,243⟩,3,2,true⟩]
  | 8 => [⟨⟨17,48⟩,⟨10,27⟩,4,2,true⟩]
  | 9 => []
  | 10 => [⟨⟨31,72⟩,⟨35,81⟩,3,2,false⟩,
          ⟨⟨5,12⟩,⟨4,9⟩,2,2,true⟩]
  | 11 => [⟨⟨23,48⟩,⟨40,81⟩,4,2,true⟩]
  | 12 => [⟨⟨14,27⟩,⟨127,243⟩,0,2,false⟩,
          ⟨⟨25,48⟩,⟨44,81⟩,4,3,true⟩]
  | 13 => [⟨⟨5,9⟩,⟨46,81⟩,0,2,false⟩,
          ⟨⟨109,192⟩,⟨47,81⟩,6,3,true⟩]
  | 14 => [⟨⟨29,48⟩,⟨17,27⟩,4,3,true⟩]
  | 15 => [⟨⟨31,48⟩,⟨161,243⟩,4,2,true⟩]
  | 16 => [⟨⟨4,6⟩,⟨2,3⟩,1,2,true⟩,
          ⟨⟨2,3⟩,⟨19,27⟩,0,2,false⟩]
  | 17 => []
  | 18 => [⟨⟨37,48⟩,⟨7,9⟩,4,3,true⟩]
  | 19 => [⟨⟨22,27⟩,⟨199,243⟩,0,2,false⟩,
          ⟨⟨157,192⟩,⟨67,81⟩,6,2,true⟩]
  | 20 => [⟨⟨23,27⟩,⟨208,243⟩,0,2,false⟩,
          ⟨⟨41,48⟩,⟨71,81⟩,4,3,true⟩]
  | 21 => [⟨⟨8,9⟩,⟨73,81⟩,0,2,false⟩,
          ⟨⟨43,48⟩,⟨74,81⟩,4,2,true⟩]
  | 22 => [⟨⟨89,96⟩,⟨226,243⟩,5,2,false⟩,
          ⟨⟨25,27⟩,⟨25,27⟩,0,2,true⟩,
          ⟨⟨11,12⟩,⟨26,27⟩,2,2,true⟩]
  | 23 => [⟨⟨47,48⟩,⟨242,243⟩,4,2,true⟩]
  | _ => []

def valid (r : ℕ) : Bool :=
  match run 3 ⟨1+3*r,72⟩,run 3 ⟨2+3*r,72⟩ with
  | some a, some b => check false 2 2 b (links r) a &&
                        (links r).all (fun z => decide (0< z.base.m))
  | _,_ => false

theorem table : ∀ r : Fin 24, valid r.val=true := by decide +kernel

def Adj (P : ℕ → Prop) (t : ℕ) := P (1+3*t) ↔ P (2+3*t)

theorem residue (r : ℕ) (v : r<24) :
    Affordable (fun P x => Adj P (r+24*x)) := by
  have ok : valid r=true := table ⟨r,v⟩
  unfold valid at ok
  cases a : run 3 ⟨1+3*r,72⟩ with
  | none => simp [a] at ok
  | some f =>
    cases b : run 3 ⟨2+3*r,72⟩ with
    | none => simp [a,b] at ok
    | some g =>
      simp only [a,b,Bool.and_eq_true] at ok
      apply send (affordable_walk affordable2 ok.1 ok.2)
      intro P i x h
      unfold Adj
      rw [show 1+3*(r+24*x)=1+3*r+72*x by ring,show 2+3*(r+24*x)=2+3*r+72*x by ring]
      exact (run_ok i a x).trans (h.trans (run_ok i b x).symm)

theorem all_residues (m : ℕ) (l : m≤24) :
    Affordable (fun P x => ∀ r, r< m → Adj P (r+24*x)) := by
  induction m with
  | zero => exact free_claim (fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim)
  | succ m ih =>
    apply combine (ih (by omega)) (residue m l)
    intro P _ x u w r g
    by_cases e : r=m
    · subst r
      exact w
    exact u r (by omega)

theorem adjacency : Affordable Adj := by
  apply send (quotient (all_residues 24 le_rfl) 24 (by decide))
  intro P _ t f
  have g:=f (t%24) (Nat.mod_lt t (by decide))
  rwa [Nat.mod_add_div] at g

/- Every packet can be evaluated on a fixed finite template. -/
abbrev Index (K : ℕ) := Fin (K+1) × Fin (K+1) × Fin (K+1) × Fin (K+1)

def addr (x : ℕ) (i : Index K) : ℕ :=
  (i.1.val*x+i.2.2.1.val-i.2.2.2.val)/i.2.1.val

def addresses (K x : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Index K)).image (addr x)

theorem listed (h : NearBy K x y) : y ∈ addresses K x := by
  obtain ⟨a,b,c,d,_,p,f,g,j,k,e⟩:=h
  let i : Index K := (⟨a,by omega⟩,⟨b,by omega⟩,⟨c,by omega⟩,⟨d,by omega⟩)
  refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
  change (a*x+c-d)/b=y
  rw [e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ p]

theorem card_addresses (K x : ℕ) : (addresses K x).card ≤ (K+1)^4 := by
  calc
    _ ≤ (Finset.univ : Finset (Index K)).card := Finset.card_image_le
    _ = (K+1)^4 := by simp [Index];ring

def Local (K : ℕ) := ∀ P, Inv P → ∀ x, Required K x P → Adj P x

theorem choose_local : ∃ K, 0< K ∧ Local K := by
  obtain ⟨K,h⟩:=adjacency
  exact ⟨K+1,by omega,fun P i x r => h P i x (fun u o d => r u o (widen d (by omega)))⟩

def Conflict (P : ℕ → Prop) (u v : ℕ) :=
  u%2=1 ∧ v%2=1 ∧ P (3^15*u) ∧ ¬P (3^14*u) ∧ P (3^14*v) ∧ ¬P (3^15*v)

theorem witness (a : Local K) (i : Inv P) (f : ¬Adj P x) :
    ∃ u v, NearBy K x u ∧ NearBy K x v ∧ Conflict P u v := by
  classical
  have l : ¬Required K x P := fun w => f (a _ i x w)
  have b : ¬Required K x (fun y => ¬P y) := by
    intro w
    have e:=a _ (inv_neg i) x w
    exact f ⟨fun r => Classical.byContradiction fun s => e.mpr s r,
      fun r => Classical.byContradiction fun s => e.mp s r⟩
  unfold Required Arrow at l b
  push Not at l b
  obtain ⟨u,o,j,h,d⟩:=l
  obtain ⟨v,p,k,c,r⟩:=b
  exact ⟨u,v,j,k,o,p,h,d,r,c⟩

theorem local_agree (a : Local K) (i : Inv P)
    (w : ∀ u ∈ addresses K x, ∀ v ∈ addresses K x, ¬Conflict P u v) : Adj P x := by
  by_contra f
  obtain ⟨u,v,j,k,c⟩:=witness a i f
  exact w u (listed j) v (listed k) c

theorem adjacent_descent (i : Inv P) (r : P 1) (h : ∀ x, Adj P x)
    (n : ℕ) (a : 0< n) : P n := by
  have units (m : ℕ) (p : 0< m) (l : m%3≠0) : P m := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases z : m=1
      · exact z.symm ▸ r
      by_cases u : m%2=0
      · have f:=(i.twice _).mpr (ih (m/2) (by omega) (by omega) (by omega))
        rwa [show 2*(m/2)=m by omega] at f
      by_cases v : m%3=1
      · have f:=(i.twice _).mpr (ih ((m+1)/2) (by omega) (by omega) (by omega))
        rw [show 2*((m+1)/2)=2+3*(m/3) by omega] at f
        have t:=(h (m/3)).mpr f
        rwa [show 1+3*(m/3)=m by omega] at t
      have f:=(i.twice _).mpr (ih ((m-1)/2) (by omega) (by omega) (by omega))
      rw [show 2*((m-1)/2)=1+3*(m/3) by omega] at f
      have t:=(h (m/3)).mp f
      rwa [show 2+3*(m/3)=m by omega] at t
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases o : n%2=1
    · exact (i.odd n o).mpr (units _ (by omega) (by omega))
    have f:=(i.twice _).mpr (ih (n/2) (by omega) (by omega))
    rwa [show 2*(n/2)=n by omega] at f

theorem finite_steps (a : Local K) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ t, ∀ u ∈ addresses K t, ∀ v ∈ addresses K t, ¬Conflict Reach u v := by
  constructor
  · intro h _ u _ _ _ w
    have p : 0< u := by have:=w.1;omega
    exact w.2.2.2.1 (collatz_of_open_steps h.1 h.2 _ (by positivity))
  intro g
  exact open_steps_of_collatz (adjacent_descent invariant ⟨0,rfl⟩
    (fun x => local_agree a invariant (g x)))

/- The movable interval argument of Row314RelayShell, here with the
standalone invariant and the checked odd-step identities. -/
def left (P : ℕ → Prop) (t : ℕ) := P (1+3*t)
def right (P : ℕ → Prop) (t : ℕ) := P (2+3*t)

theorem even_g (i : Inv P) (t : ℕ) : right P (2*t) ↔ left P t := by
  unfold left right
  rw [show 2+3*(2*t)=2*(1+3*t) by omega]
  exact i.twice _

theorem odd_f (i : Inv P) (t : ℕ) : left P (2*t+1) ↔ right P t := by
  unfold left right
  rw [show 1+3*(2*t+1)=2*(2+3*t) by omega]
  exact i.twice _

theorem even_f (i : Inv P) (t : ℕ) : left P (2*t) ↔ right P (3*t) := by
  unfold left right
  rw [show 1+3*(2*t)=1+2*(3*t) by omega]
  exact odd_step i _

theorem odd_g (i : Inv P) (t : ℕ) : right P (2*t+1) ↔ right P (3*t+2) := by
  unfold right
  rw [show 2+3*(2*t+1)=1+2*(3*t+2) by omega]
  exact odd_step i _

def Band (P : ℕ → Prop) (n : ℕ) :=
  ∀ t, n≤ t+1 → t+1≤6*n → Adj P t

def Cut (P : ℕ → Prop) (n d : ℕ) : Prop :=
  2*n≤ d ∧ d≤6*n ∧ ¬(right P (d-1) ↔ right P d)

theorem shift (p : 0< n) (i : Inv P) (a : Band P n) (h : Cut P n d) :
    ∃ s, d=2*s ∧ (Cut P n s ∨ Cut P n (3*s)) := by
  obtain ⟨l,r,w⟩:=h
  by_cases z : d%2=1
  · obtain ⟨s,e⟩ : ∃ s, d=2*s+1 := ⟨d/2,by omega⟩
    apply False.elim
    apply w
    rw [e,show 2*s+1-1=2*s by omega]
    exact (even_g i s).trans ((a s (by omega) (by omega)).trans
      ((odd_f i s).symm.trans (a _ (by omega) (by omega))))
  obtain ⟨s,e⟩ : ∃ s, d=2*s := ⟨d/2,by omega⟩
  refine ⟨s,e,?_⟩
  rw [e] at w
  have b : 2*s-1=2*(s-1)+1 := by omega
  by_cases m : 4*n≤ d
  · left
    refine ⟨by omega,by omega,fun c => w ?_⟩
    rw [b]
    exact (a _ (by omega) (by omega)).symm.trans ((odd_f i (s-1)).trans
      (c.trans ((a s (by omega) (by omega)).symm.trans (even_g i s).symm)))
  right
  refine ⟨by omega,by omega,fun c => w ?_⟩
  rw [b]
  have z:=odd_g i (s-1)
  rw [show 3*(s-1)+2=3*s-1 by omega] at z
  exact z.trans (c.trans ((even_f i s).symm.trans (a _ (by omega) (by omega))))

theorem strip (k d : ℕ) (h : 2^k∣3*d) : 2^k∣d := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    obtain ⟨u,e⟩:=h
    rw [pow_succ',Nat.mul_assoc] at e
    obtain ⟨v,b⟩ : ∃ v, d=2*v := ⟨d/2,by omega⟩
    rw [b,pow_succ']
    obtain ⟨q,f⟩:=ih v ⟨u,by omega⟩
    exact ⟨q,by rw [Nat.mul_assoc,f]⟩

theorem divisible (p : 0< n) (i : Inv P) (a : Band P n)
    (h : Cut P n d) (k : ℕ) : 2^k ∣ d := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    obtain ⟨s,e,c⟩:=shift p i a h
    have v : 2^k ∣ s := by
      rcases c with c|c
      · exact ih c
      exact strip k s (ih c)
    obtain ⟨q,f⟩:=v
    exact ⟨q,by rw [e,pow_succ',Nat.mul_assoc,f]⟩

theorem across (p : 0< n) (i : Inv P) (a : Band P n)
    (l : 2*n≤ d) (r : d≤6*n) : right P (d-1) ↔ right P d := by
  by_contra no
  have b:=divisible p i a (d:=d) ⟨l,r,no⟩ (Nat.log 2 d+1)
  exact (Nat.lt_pow_succ_log_self (by decide : 1<2) d).not_ge
    (Nat.le_of_dvd (by omega) b)

theorem flat (p : 0< n) (i : Inv P) (a : Band P n)
    (l : 2*n≤ t) (r : t≤6*n) : right P t ↔ right P (2*n) := by
  induction t, l using Nat.le_induction with
  | base => exact Iff.rfl
  | succ t l ih =>
    have e:=across p i a (d:=t+1) (by omega) r
    rw [Nat.add_sub_cancel] at e
    exact e.symm.trans (ih (by omega))

theorem binary_hit (_p : 0< n) (q : 0< x) (l : x≤6*n) :
    ∃ j : ℕ, 6*n≤2^j*x ∧ 2^j*x<12*n := by
  have e : ∃ j, 6*n≤2^j*x := by
    refine ⟨Nat.log 2 (6*n)+1,?_⟩
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le.trans
      (Nat.le_mul_of_pos_right _ q)
  refine ⟨Nat.find e,Nat.find_spec e,?_⟩
  by_cases z : Nat.find e=0
  · rw [z,pow_zero,one_mul];omega
  obtain ⟨j,h⟩:=Nat.exists_eq_succ_of_ne_zero z
  have b : ¬6*n≤2^j*x := Nat.find_min e (show j< Nat.find e by omega)
  rw [h,pow_succ',Nat.mul_assoc]
  omega

theorem label (p : 0< n) (i : Inv P) (a : Band P n)
    (u : x%3≠0) (l : x≤6*n) : P x ↔ right P (2*n) := by
  obtain ⟨j,s,b⟩:=binary_hit p (by omega : 0< x) l
  have w:=two_unit u j
  let t:=2^j*x/3
  have v : 2*n≤ t := by dsimp [t];omega
  have h : t+1≤6*n := by dsimp [t];omega
  apply (doubles i j x).symm.trans
  apply Iff.trans _ (flat p i a v (by omega))
  rcases (show 2^j*x=1+3*t ∨ 2^j*x=2+3*t by dsimp [t];omega) with r|r
  · rw [r];exact a t (by omega) h
  rw [r];exact Iff.rfl

theorem constant_below (p : 0< n) (i : Inv P) (a : Band P n)
    (u : x%3≠0) (l : x≤6*n) : P x ↔ P 1 :=
  (label p i a u l).trans (label p i a (x:=1) (by decide) (by omega)).symm

theorem miss (i : Inv P) (u : x%3≠0) (h : ¬(P x ↔ P 1))
    (p : 0< n) (b : x≤6*n) : ∃ t, n≤ t+1 ∧ t+1≤6*n ∧ ¬Adj P t := by
  by_contra no
  exact h (constant_below p i (fun t l r => Classical.byContradiction fun a => no ⟨t,l,r,a⟩) u b)


theorem remote_pair (a : Local K) (i : Inv P) (u : x%3≠0)
    (l : ¬(P x ↔ P 1)) (p : 0< n) (j : x≤6*n) :
    ∃ t v w, n≤ t+1 ∧ t+1≤6*n ∧ NearBy K t v ∧ NearBy K t w ∧
      NearBy (K*K+K*K) v w ∧ Conflict P v w := by
  obtain ⟨t,h,e,f⟩:=miss i u l p j
  obtain ⟨v,w,r,s,z⟩:=witness a i f
  exact ⟨t,v,w,h,e,r,s,compose (invert r) s,z⟩

theorem lower_size (h : NearBy K x y) : x≤ K*(y+1) := by
  obtain ⟨a,b,c,d,i,_,_,l,_,n,e⟩:=h
  have s:=Nat.le_mul_of_pos_left x i
  have t:=Nat.mul_le_mul_right y l
  rw [Nat.mul_add,Nat.mul_one]
  omega

def Clear (K : ℕ) (P : ℕ → Prop) (L : ℕ) :=
  ∀ v w, L≤ v → L≤ w → NearBy K v w → ¬Conflict P v w

theorem remote_adj (a : Local K) (i : Inv P) (h : Clear (K*K+K*K) P L)
    (x : ℕ) : Adj P x := by
  have units (z : ℕ) (u : z%3≠0) : P z ↔ P 1 := by
    by_contra l
    let n:=z+K*L+2
    obtain ⟨t,v,w,r,_,c,d,e,f⟩:=remote_pair a i u l (n:=n)
      (by dsimp [n];omega) (by dsimp [n];omega)
    have large (y : ℕ) (g : NearBy K t y) : L≤ y := by
      by_contra! small
      have j:=(lower_size g).trans (Nat.mul_le_mul_left K (show y+1≤ L by omega))
      dsimp [n] at r
      omega
    exact h v w (large _ c) (large _ d) e f
  exact (units (1+3*x) (by omega)).trans (units (2+3*x) (by omega)).symm

theorem remote_steps (a : Local K) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∃ L, Clear (K*K+K*K) Reach L := by
  constructor
  · intro h
    refine ⟨0,fun u _ _ _ _ w => ?_⟩
    have p : 0< u := by have:=w.1;omega
    exact w.2.2.2.1 (collatz_of_open_steps h.1 h.2 _ (by positivity))
  rintro ⟨L,h⟩
  exact open_steps_of_collatz (adjacent_descent invariant ⟨0,rfl⟩ (remote_adj a invariant h))

/- A counterexample would give a fixed affine relation with
oppositely directed violations at arbitrarily large pairs. -/
def Line (a b c d u v : ℕ) := a*u+c=b*v+d

def Recurring (P : ℕ → Prop) (a b c d : ℕ) :=
  ∀ L : ℕ, ∃ u v, L≤ u ∧ L≤ v ∧ Line a b c d u v ∧ Conflict P u v

def Hit (K : ℕ) (P : ℕ → Prop) :=
  ∃ a b c d, 0< a ∧ 0< b ∧ a≤ K ∧ b≤ K ∧ c≤ K ∧ d≤ K ∧ Recurring P a b c d

theorem no_hit_iff : (¬Hit K P) ↔ ∃ L, Clear K P L := by
  classical
  constructor
  · intro f
    have cutoff (i : Index K) : ∃ L : ℕ, ∀ u v, L≤ u → L≤ v → 0< i.1.val →
        0< i.2.1.val → Line i.1.val i.2.1.val i.2.2.1.val i.2.2.2.val u v →
        ¬Conflict P u v := by
      by_contra h
      push Not at h
      obtain ⟨_,_,_,_,p,q,_⟩:=h 0
      refine f ⟨i.1.val,i.2.1.val,i.2.2.1.val,i.2.2.2.val,p,q,
        Nat.le_of_lt_succ i.1.isLt,Nat.le_of_lt_succ i.2.1.isLt,
        Nat.le_of_lt_succ i.2.2.1.isLt,Nat.le_of_lt_succ i.2.2.2.isLt,?_⟩
      intro L
      obtain ⟨u,v,s,t,_,_,l,r⟩:=h L
      exact ⟨u,v,s,t,l,r⟩
    choose N h using cutoff
    refine ⟨Finset.univ.sup N,?_⟩
    intro v w x y e
    obtain ⟨a,b,c,d,p,q,s,t,r,m,z⟩:=e
    let i : Index K := (⟨a,by omega⟩,⟨b,by omega⟩,⟨c,by omega⟩,⟨d,by omega⟩)
    have low : N i ≤ Finset.univ.sup N := Finset.le_sup (f:=N) (Finset.mem_univ i)
    exact h i v w (low.trans x) (low.trans y) p q z
  rintro ⟨L,h⟩ ⟨a,b,c,d,p,q,s,t,r,m,u⟩
  obtain ⟨v,w,x,y,e,f⟩:=u L
  exact h v w x y ⟨a,b,c,d,p,q,s,t,r,m,e⟩ f

theorem line_steps (a : Local K) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ¬Hit (K*K+K*K) Reach :=
  (remote_steps a).trans no_hit_iff.symm

theorem necessary :
    ∃ B : ℕ, 0< B ∧ ((NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ¬Hit B Reach) := by
  obtain ⟨K,p,a⟩:=choose_local
  exact ⟨K*K+K*K,by positivity,line_steps a⟩


#print axioms widen
#print axioms invert
#print axioms compose
#print axioms free_claim
#print axioms send
#print axioms combine
#print axioms within
#print axioms along
#print axioms quotient
#print axioms ordered
#print axioms extend_drop
#print axioms reduce_column
#print axioms short_lift
#print axioms plus_at
#print axioms minus_at
#print axioms extend_equal
#print axioms one_way
#print axioms jumps_of_equal
#print axioms both_ways
#print axioms one_link
#print axioms many_links
#print axioms affordable_path
#print axioms affordable_walk
#print axioms down_from
#print axioms level24
#print axioms shift_level
#print axioms level20
#print axioms level18
#print axioms level17
#print axioms level16
#print axioms insert_level
#print axioms drop_trit
#print axioms drop_bit
#print axioms cheaper15
#print axioms cheaper14
#print axioms cheaper13
#print axioms cheaper12
#print axioms cheaper11
#print axioms cheaper10
#print axioms cheaper9
#print axioms cheaper8
#print axioms cheaper7
#print axioms cheaper6
#print axioms cheaper5
#print axioms cheaper4
#print axioms cheaper3
#print axioms affordable3
#print axioms joint
#print axioms affordable2
#print axioms table
#print axioms residue
#print axioms all_residues
#print axioms adjacency
#print axioms listed
#print axioms card_addresses
#print axioms choose_local
#print axioms witness
#print axioms local_agree
#print axioms adjacent_descent
#print axioms finite_steps
#print axioms even_g
#print axioms odd_f
#print axioms even_f
#print axioms odd_g
#print axioms shift
#print axioms strip
#print axioms divisible
#print axioms across
#print axioms flat
#print axioms binary_hit
#print axioms label
#print axioms constant_below
#print axioms miss
#print axioms remote_pair
#print axioms lower_size
#print axioms remote_adj
#print axioms remote_steps
#print axioms no_hit_iff
#print axioms line_steps
#print axioms necessary
end CollatzConjecture.SignedPower.Packet
