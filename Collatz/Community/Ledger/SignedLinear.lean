import Collatz.Community.Ledger.SignedNeighborhood

/-!
# A uniform earlier-price bound for the signed comparison

All inequalities use a single budget t. A predicate at x is affordable
if it follows from Prior P t once a fixed multiple of x+1 fits in t.
The multiplier is independent of the input and of the invariant label P.
-/
namespace CollatzConjecture.SignedPower
set_option maxRecDepth 46000
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 8192

abbrev Claim := (ℕ → Prop) → ℕ → Prop
def Affordable (Q : Claim) : Prop :=
  ∃ C : ℕ, ∀ (P : ℕ → Prop), Inv P → ∀ t, Prior P t → ∀ x, C*(x+1)≤ t → Q P x

variable {Q R S : Claim} {P : ℕ → Prop} {p q k j x y n t d b : ℕ} {o : Bool}

theorem free_claim (h : ∀ P, Inv P → ∀ x, Q P x) : Affordable Q :=
  ⟨0,fun P i _ _ x _ => h P i x⟩

theorem send (a : Affordable Q) (f : ∀ P, Inv P → ∀ x, Q P x → R P x) :
    Affordable R := by
  obtain ⟨C,c⟩:=a
  exact ⟨C,fun P i t e x h => f P i x (c P i t e x h)⟩

theorem combine (a : Affordable Q) (b : Affordable R)
    (f : ∀ P, Inv P → ∀ x, Q P x → R P x → S P x) : Affordable S := by
  obtain ⟨C,c⟩:=a
  obtain ⟨D,d⟩:=b
  refine ⟨C+D,fun P i t e x h => ?_⟩
  rw [Nat.add_mul] at h
  exact f P i x (c P i t e x (by omega)) (d P i t e x (by omega))

theorem within (a : Affordable Q) (m : ℕ) :
    Affordable (fun P x => ∀ y, y≤ m*(x+1) → Q P y) := by
  obtain ⟨C,c⟩:=a
  refine ⟨C*(m+1),fun P i t e x h y b => c P i t e y ?_⟩
  rw [Nat.mul_assoc] at h
  refine (Nat.mul_le_mul_left C ?_).trans h
  rw [Nat.add_mul,one_mul]
  omega

theorem along (a : Affordable Q) (r s : ℕ) :
    Affordable (fun P x => Q P (r+s*x)) := by
  apply send (within a (r+s))
  intro P _ x u
  apply u
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

theorem initial_segment (a : Affordable Q) :
    Affordable (fun P x => ∀ y, y≤ x → Q P y) := by
  apply send (within a 1)
  exact fun _ _ _ h _ l => h _ (by omega)

theorem ordered :
    Affordable (fun P x => Domain true x → F P 15 (3*x) → F P 15 x) := by
  refine ⟨1,fun P i t e x b a w => ?_⟩
  have u:=a rfl
  have h:=pair_iff i u 14
  have g:=pair_iff i u 15
  unfold F at w ⊢
  rw [show 3^15*(3*x)=3^(15+1)*x by ring] at w
  exact h.mp (e x u (by omega) (g.mpr w))

def DropAt (o : Bool) (p : ℕ) : Claim :=
  fun P x => Domain o x → F P p (3*x) → F P p x

def EqualAt (o : Bool) (p : ℕ) : Claim :=
  fun P x => Domain o x → (F P p (3*x) ↔ F P p x)

def PlusAt (o : Bool) (p : ℕ) : Claim :=
  fun P x => Domain o x → x%3≠0 → P x → F P p x

def MinusAt (o : Bool) (p : ℕ) : Claim :=
  fun P x => Domain o x → x%3≠0 → F P p x → P x

theorem extend_drop (a : Affordable (DropAt o p)) (l : p≤ q) :
    Affordable (DropAt o q) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le l
  apply send (along a 0 (3^k))
  intro P _ x w b f
  simp only [zero_add] at w
  rw [←scale p k, Nat.mul_left_comm (3^k) 3] at f
  exact (scale p k _).mp (w (dom b k) f)

theorem short_lower (h : ∀ y, y≤ b → DropAt o p P y) (a : Domain o x) (r : ℕ)
    (v : 3^r*x≤ b) : F P p (3^r*x) → F P p x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',Nat.mul_assoc] at v ⊢
    exact fun f => ih (by omega) (h _ (by omega) (dom a r) f)


theorem bounded_rotate (x : ℕ) (hx : x%3=1) (n : ℕ) :
    ∃ k z : ℕ, k≤3^n ∧ 4^k*x=1+3^(n+1)*z := by
  induction n with
  | zero => exact ⟨0,x/3,Nat.zero_le _,by simp only [pow_zero,one_mul];omega⟩
  | succ n ih =>
    obtain ⟨k,z,B,r⟩:=ih
    obtain ⟨u,w,v⟩:=binomial n
    let m:=3^(n+1)
    have mv : m%3=0 := by unfold m;rw [pow_succ];omega
    have shift (j y : ℕ) (eq : 4^j*x=1+m*y) :
        ∃ b : ℕ, 4^(3^n+j)*x=1+m*b ∧ b%3=(y+1)%3 := by
      refine ⟨u+y+m*u*y,?_,?_⟩
      · rw [pow_add,w,Nat.mul_assoc,eq]
        unfold m
        ring
      have d : (m*u*y)%3=0 := by
        rw [Nat.mul_assoc,Nat.mul_mod,mv,Nat.zero_mul]
      omega
    have finish (j y : ℕ) (eq : 4^j*x=1+m*y) (e : y%3=0) (c : j≤3^(n+1)) :
        ∃ l b : ℕ, l≤3^(n+1) ∧ 4^l*x=1+3^(n+1+1)*b := by
      refine ⟨j,y/3,c,?_⟩
      rw [pow_succ 3 (n+1),Nat.mul_assoc,show 3*(y/3)=y by omega]
      exact eq
    obtain ⟨a,h,s⟩:=shift k z r
    obtain ⟨b,g,t⟩:=shift _ _ h
    by_cases z0 : z%3=0
    · exact finish _ _ r z0 (by rw [pow_succ];omega)
    by_cases a0 : a%3=0
    · exact finish _ _ h a0 (by rw [pow_succ];omega)
    exact finish _ _ g (by omega) (by rw [pow_succ];omega)

theorem bounded_align (u : x%3≠0) (L p : ℕ) :
    ∃ n w : ℕ, L≤ n ∧ n≤2*3^(5+p)+1+L ∧ 2^n*x=1+729*(3^p*w) := by
  have v:=two_unit u L
  obtain ⟨e,z,h⟩ : ∃ e : ℕ, e≤1 ∧ (2^e*(2^L*x))%3=1 := by
    by_cases z : (2^L*x)%3=1
    · exact ⟨0,by decide,by simpa using z⟩
    exact ⟨1,by decide,by simp only [pow_one];omega⟩
  obtain ⟨k,w,c,b⟩:=bounded_rotate _ h (5+p)
  refine ⟨2*k+e+L,w,by omega,by omega,?_⟩
  rw [pow_add,pow_add,pow_mul,Nat.mul_assoc,Nat.mul_assoc]
  rw [show 5+p+1=6+p by omega,pow_add 3 6,Nat.mul_assoc] at b
  exact b


def ceiling (p : ℕ) := 2*3^(5+p)+1+(17+2*p)

theorem short_lift (i : Inv P) (h : ∀ y, y≤3^(ceiling p)*(x+1) → DropAt o p P y)
    (a : Domain o x) (u : x%3≠0) : P x → F P p x := by
  obtain ⟨n,w,b,V,e⟩:=bounded_align u (17+2*p) p
  change n≤ ceiling p at V
  have mul (r : ℕ) (z : r≤ ceiling p) : 3^r*x≤3^(ceiling p)*(x+1) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) z) (by omega)
  have small : 3^6*w≤3^(ceiling p)*(x+1) := by
    have f : w≤3^p*w := Nat.le_mul_of_pos_left _ (by positivity)
    calc
      3^6*w ≤ 2^n*x := by rw [e]; change 729*w≤_;omega
      _ ≤ 3^n*x := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) n)
      _ ≤ _ := mul n V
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
    exact short_lower h a r (mul r l) k
  have parity : (∃ r, n=6+2*(p+r)) ∨ (∃ r, n=13+2*(p+r)) := by
    by_cases r : n%2=0
    · exact .inl ⟨(n-6-2*p)/2,by omega⟩
    exact .inr ⟨(n-13-2*p)/2,by omega⟩
  rcases parity with ⟨r,rfl⟩|⟨r,rfl⟩
  · have f : P (1+27*(3^p*w)) := by
      rw [Nat.mul_left_comm 27 (3^p)]
      apply short_lower (x:=27*w) h (dom z 3) 3
      · rwa [show 3^3*(27*w)=3^6*w by ring]
      rw [show 3^3*(27*w)=3^6*w by ring]
      exact top
    rw [pow_add 2 6,Nat.mul_assoc] at e
    exact out r (by omega) ((six i t e.symm).mp f)
  rw [pow_add 2 13,Nat.mul_assoc] at e
  exact out r (by omega) ((thirteen i t e.symm).mp (short_lower h z 6 small top))

theorem plus_at (a : Affordable (DropAt o p)) :
    Affordable (PlusAt o p) := by
  apply send (within a (3^(ceiling p)))
  exact fun _ i _ h => short_lift i h

theorem minus_at (a : Affordable (EqualAt o p)) :
    Affordable (MinusAt o p) := by
  apply send (within a (3^(ceiling p)))
  intro P i x f d u z
  have h : ∀ y, y≤3^(ceiling p)*(x+1) → DropAt o p (fun m => ¬P m) y :=
    fun y b a w v => w ((f y b a).mpr v)
  exact Classical.byContradiction fun v => short_lift (inv_neg i) h d u v z

open private okUp24 okUp20 okUp18 okUp17 okUp16 ok15 ok14 ok13 ok12 ok11 ok10 ok9 ok8 ok7 ok6 ok5 ok4 ok3 okLow1 okLow2 okLow4 okLow5 okLow7 okLow8 from Collatz.Community.Ledger.SignedPower


theorem extend_equal (a : Affordable (EqualAt o p)) (l : p≤ q) :
    Affordable (EqualAt o q) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le l
  apply send (along a 0 (3^k))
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

theorem one_link {z : Link} (e : Budget both o p q) (a : Good o p q f z) :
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
    apply send (along (e.1 _ b) z.base.a z.base.m)
    intro P i t h
    have r:=h (domain t) (unit t)
    have c:=contact i s t
    have d:=contact i v t
    simp only [y,Bool.false_eq_true,ite_false] at c d
    exact ⟨fun a => d.mp ((same P t).mpr (r.1 (c.mpr a))),
      fun m a => c.mp (r.2 m ((same P t).mp (d.mpr a)))⟩
  | true =>
    apply send (along (e.2 _ (w y).1 (w y).2) z.base.a z.base.m)
    intro P i t h
    have r:=h (domain t) (unit t)
    have c:=contact i s t
    have d:=contact i v t
    simp only [y,ite_true] at c d
    exact ⟨fun a => c.mp (r.1 ((same P t).mp (d.mpr a))),
      fun m a => d.mp ((same P t).mpr (r.2 m (c.mpr a)))⟩

theorem many_links (e : Budget both o p q) (a : check o p q g zs f=true) :
    Affordable (fun P t => Relation both (P (val f t)) (P (val g t))) := by
  induction zs generalizing f with
  | nil =>
    simp only [check,decide_eq_true_eq] at a
    rw [a]
    exact free_claim (fun _ _ _ => ⟨id,fun _ => id⟩)
  | cons z zs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at a
    apply combine (one_link e a.1) (ih a.2)
    exact fun _ _ _ l r => ⟨fun x => r.1 (l.1 x),fun m x => l.2 m (r.2 m x)⟩

theorem affordable_path (e : Budget false o p q) (a : check o p q g zs f=true) :
    Affordable (fun P t => P (val f t) → P (val g t)) :=
  send (many_links e a) (fun _ _ _ z => z.1)

theorem affordable_walk (e : JumpsFrom o p) (a : check o p p g zs f=true) :
    Affordable (fun P t => P (val f t) ↔ P (val g t)) :=
  send (many_links (both_ways e) a) (fun _ _ _ z => ⟨z.1,z.2 rfl⟩)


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
    apply combine g (along g 0 2)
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
  apply combine a (along a 0 2)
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
  apply send (along (affordable_walk a ok10) 0 2)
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
  apply send (initial_segment (joint w1 (joint w2 (joint w4 (joint w5 (joint w7 w8))))))
  intro P _ x f u
  obtain ⟨a,b,c,d,e,g⟩:=f (x/9) (by omega)
  have z : x=1+9*(x/9) ∨ x=2+9*(x/9) ∨ x=4+9*(x/9) ∨ x=5+9*(x/9) ∨
      x=7+9*(x/9) ∨ x=8+9*(x/9) := by omega
  rcases z with v|v|v|v|v|v
  · rw [v];exact a
  · rw [v];exact b
  · rw [v];exact c
  · rw [v];exact d
  · rw [v];exact e
  · rw [v];exact g

theorem finite_levels (b : ℕ) : Affordable (fun P x =>
    ∀ k, k≤ b → x%3≠0 → (P x ↔ F P (2+k) x)) := by
  induction b with
  | zero =>
    apply send (affordable2 2 le_rfl)
    intro P _ x f k h
    obtain rfl : k=0 := by omega
    exact f (by simp [Domain])
  | succ b ih =>
    apply combine ih (affordable2 (2+(b+1)) (by omega))
    intro P _ x f g k h u
    by_cases l : k≤ b
    · exact f _ l u
    rw [show k=b+1 by omega]
    exact g (by simp [Domain]) u

theorem short_fixed (f : ∀ y, y≤ b → EqualAt false 16 P y) (k : ℕ)
    (a : 3^k*x≤ b) : F P 16 (3^k*x) ↔ F P 16 x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc] at a ⊢
    exact (f _ (by omega) (by simp [Domain])).trans (ih (by omega))

def Contract : Claim := fun P y => ∀ k x : ℕ, y=3^k*x → x%3≠0 → (P x ↔ P (1+9*y))

theorem all_levels : Affordable Contract := by
  apply combine (initial_segment (finite_levels 14)) (initial_segment level16)
  intro P _ y f g k x a u
  have l : x≤ y := by rw [a];exact Nat.le_mul_of_pos_left x (by positivity)
  have h : P (1+9*y) ↔ F P (2+k) x := by
    unfold F
    rw [pow_add 3 2,Nat.mul_assoc,←a]
    rfl
  refine Iff.trans ?_ h.symm
  by_cases v : k≤14
  · exact f x l k v u
  obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le (show 14≤ k by omega)
  have c : 3^m*x≤ y := by
    rw [a,pow_add 3 14,Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  rw [←Nat.add_assoc,←scale (2+14) m x]
  exact (f x l 14 le_rfl u).trans (short_fixed g _ c).symm

theorem short_descent (i : Inv P) (a : ∀ y, y≤ b → Contract P y)
    (v : P 1) (n : ℕ) (h : n≤ b) (l : 0< n) : P n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have small (y : ℕ) (p : 0< y) (m : y< n) : P (1+9*y) := by
      obtain ⟨k,x,u,r,f,e⟩:=factor y p
      exact (a y (by omega) k x e f).mp (ih x (by omega) (by omega) u)
    by_cases z : n=1
    · exact z.symm ▸ v
    by_cases ev : n%2=0
    · have v:=(i.twice _).mpr (ih (n/2) (by omega) (by omega) (by omega))
      rwa [show 2*(n/2)=n by omega] at v
    by_cases t : n%3=0
    · apply (i.odd _ (by omega)).mpr
      rw [show 3*n=9*(n/3) by omega]
      exact small _ (by omega) (by omega)
    by_cases v : n%3=2
    · have y:=ih ((2*n-1)/3) (by omega) (by omega) (by omega)
      have w:=(i.odd _ (show ((2*n-1)/3)%2=1 by omega)).mp y
      rw [show 1+3*((2*n-1)/3)=2*n by omega] at w
      exact (i.twice _).mp w
    have c : n%9=1 ∨ n%9=4 ∨ n%9=7 := by omega
    rcases c with r|r|r
    · have w:=small (n/9) (by omega) (by omega)
      rwa [show 1+9*(n/9)=n by omega] at w
    · let t:=n/9
      have e : n=4+9*t := by dsimp [t];omega
      have w:=ih (3+8*t) (by omega) (by omega) (by omega)
      have y:=(odd_step i (1+4*t)).mp (by rwa [show 1+2*(1+4*t)=3+8*t by omega])
      have u:=(odd_step i (2+6*t)).mp
        (by rwa [show 1+2*(2+6*t)=2+3*(1+4*t) by omega])
      rw [show 2+3*(2+6*t)=2*n by omega] at u
      exact (i.twice _).mp u
    have w:=small ((4*n-1)/9) (by omega) (by omega)
    rw [show 1+9*((4*n-1)/9)=2*(2*n) by omega] at w
    exact (i.twice _).mp ((i.twice _).mp w)

theorem affordable_floor : Affordable (fun P x => 0< x → (P x ↔ P 1)) := by
  apply send (initial_segment all_levels)
  intro P i x f p
  have a : ∀ y, y≤ x → Contract (fun t => ¬P t) y :=
    fun y b k z e u => not_congr (f y b k z e u)
  exact ⟨fun w => Classical.byContradiction fun v =>
      short_descent (inv_neg i) a v x le_rfl p w,
    fun w => short_descent i f w x le_rfl p⟩

def Threshold (C : ℕ) :=
  ∀ P, Inv P → ∀ t, Prior P t → ∀ x, 0< x → C*x≤ t → (P x ↔ P 1)

theorem linear_bound : ∃ C : ℕ, 0< C ∧ Threshold C := by
  obtain ⟨M,a⟩:=affordable_floor
  refine ⟨M*2+1,by omega,fun P i t e x p b => a P i t e x ?_ p⟩
  calc
    _ ≤ M*(2*x) := Nat.mul_le_mul_left M (by omega)
    _ ≤ _ := by rw [←Nat.mul_assoc];exact (Nat.mul_le_mul_right x (Nat.le_succ _)).trans b


/- A finite interval of parameters at each step of ordinary induction.
A single direction can be selected independently at every n. -/
def Arrow (a b : ℕ) (P : ℕ → Prop) (t : ℕ) :=
  P (3^a*t) → P (3^b*t)

def Earlier (a b : ℕ) (P : ℕ → Prop) (t : ℕ) :=
  ∀ u, u%2=1 → u< t → Arrow a b P u

def Sign (a b : ℕ) := (a=15 ∧ b=14) ∨ (a=14 ∧ b=15)

theorem at_threshold {C a b : ℕ} (w : Threshold C) (s : Sign a b)
    (i : Inv P) (e : Earlier a b P t) (v : 0< x) (z : C*x≤ t) : P x ↔ P 1 := by
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact w P i t e x v z
  have h : Prior (fun y => ¬P y) t := fun u o l r f => r (e u o l f)
  have d:=w _ (inv_neg i) t h x v z
  exact ⟨fun c => Classical.byContradiction fun r => d.mpr r c,
    fun c => Classical.byContradiction fun r => d.mp r c⟩

theorem paid_center {a b : ℕ} (s : Sign a b) (i : Inv P)
    (e : Earlier a b P t) (f : Neighborhood t) : Arrow a b P t := by
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (local_pair i e f).mp
  exact (local_up i e f).mpr

theorem one_clock (i : Inv P) (x : ℕ) : P x ↔ P (collatzStep x) := by
  by_cases ev : x%2=0
  · have e : collatzStep x=x/2 := by simp [collatzStep,Nat.even_iff,ev]
    rw [e,←i.twice (x/2),show 2*(x/2)=x by omega]
  have e : collatzStep x=1+3*x := by simp [collatzStep,Nat.even_iff,ev,Nat.add_comm]
  rw [e]
  exact i.odd _ (by omega)

theorem iterate_label (i : Inv P) (x j : ℕ) : P x ↔ P (collatzStep^[j] x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact (one_clock i x).trans (ih _)

def Interval (P : ℕ → Prop) (C n a b : ℕ) :=
  ∀ u, u%2=1 → u< C*n → ¬Neighborhood u → Earlier a b P u →
    (∀ j, n≤ collatzStep^[j] (3^b*u)) → Arrow a b P u

theorem at_interval {C a b : ℕ} (w : Threshold C) (s : Sign a b) (i : Inv P)
    (r : P 1) (h : 0< n) (l : ∀ x, 0< x → x< n → P x)
    (m : Interval P C n a b) : P n := by
  have e : Earlier a b P (C*n) := by
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro o f
      have y : Earlier a b P u := fun v k c => ih v c k (by omega)
      by_cases z : Neighborhood u
      · exact paid_center s i y z
      by_cases g : ∀ j, n≤ collatzStep^[j] (3^b*u)
      · exact m u o f z y g
      push Not at g
      obtain ⟨j,v⟩:=g
      have c : 0< u := by omega
      have p:=iterate_collatzStep_pos (show 0<3^b*u by positivity) j
      exact fun _ => (iterate_label i _ j).mpr (l _ p v)
  exact (at_threshold w s i e h le_rfl).mpr r

def Choose (P : ℕ → Prop) (C : ℕ) :=
  ∀ n, 0< n → Interval P C n 15 14 ∨ Interval P C n 14 15

theorem choose_all {C : ℕ} (w : Threshold C) (i : Inv P)
    (r : P 1) (g : Choose P C) (n : ℕ) (h : 0< n) : P n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have l : ∀ x, 0< x → x< n → P x := fun x p u => ih x u p
    rcases g n h with a|a
    · exact at_interval w (.inl ⟨rfl,rfl⟩) i r h l a
    exact at_interval w (.inr ⟨rfl,rfl⟩) i r h l a

theorem choose_steps {C : ℕ} (w : Threshold C) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Choose Reach C := by
  constructor
  · intro h n _
    left
    intro u o _ _ _ _ _
    have v : 0< u := by omega
    exact collatz_of_open_steps h.1 h.2 _ (by positivity)
  intro g
  exact open_steps_of_collatz (choose_all w invariant ⟨0,rfl⟩ g)

theorem some_cutoff :
    ∃ C : ℕ, 0< C ∧ Threshold C ∧
      ((NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Choose Reach C) := by
  obtain ⟨C,v,w⟩:=linear_bound
  exact ⟨C,v,w,choose_steps w⟩


#print axioms free_claim
#print axioms send
#print axioms combine
#print axioms within
#print axioms along
#print axioms initial_segment
#print axioms ordered
#print axioms extend_drop
#print axioms short_lower
#print axioms bounded_rotate
#print axioms bounded_align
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
#print axioms finite_levels
#print axioms short_fixed
#print axioms all_levels
#print axioms short_descent
#print axioms affordable_floor
#print axioms linear_bound
#print axioms at_threshold
#print axioms paid_center
#print axioms one_clock
#print axioms iterate_label
#print axioms at_interval
#print axioms choose_all
#print axioms choose_steps
#print axioms some_cutoff
end CollatzConjecture.SignedPower
