import Collatz.Reduction

/-!
# Reduction to a single sign between consecutive powers of three

The only hypothesis beyond invariance is stated in `tripling`. This file
uses the official Collatz definition and the elementary two-step reduction.
Numbers in all certificates are naturals. Kernel reduction checks the
constant and slope of each affine form, with an even slope required at
every shortcut. No computation about an individual orbit is assumed.
-/
namespace CollatzConjecture.SignedPower
set_option maxRecDepth 38000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 8192

def Reach (x : ℕ) : Prop := ∃ j, collatzStep^[j] x = 1

structure Inv (P : ℕ → Prop) : Prop where
  twice : ∀ x, P (2*x) ↔ P x
  odd : ∀ x, x%2=1 → (P x ↔ P (1+3*x))

variable {P : ℕ → Prop} {x y z n k p q d : ℕ}

theorem inv_neg (i : Inv P) : Inv (fun x => ¬P x) :=
  ⟨fun x => not_congr (i.twice x), fun x h => not_congr (i.odd x h)⟩

theorem advance (x : ℕ) : Reach x ↔ Reach (collatzStep x) := by
  constructor
  · rintro ⟨j,h⟩
    cases j with
    | zero =>
      change x=1 at h
      subst x
      exact ⟨2,by simp [Function.iterate_succ_apply,collatzStep_one,collatzStep_four,collatzStep_two]⟩
    | succ j => exact ⟨j,by rwa [Function.iterate_succ_apply] at h⟩
  rintro ⟨j,h⟩
  exact ⟨j+1,by rwa [Function.iterate_succ_apply]⟩

theorem invariant : Inv Reach where
  twice x := by
    have h : collatzStep (2*x)=x := by
      simp [collatzStep]
    exact (advance _).trans (by rw [h])
  odd x o := by
    have h : collatzStep x=1+3*x := by
      simp [collatzStep,Nat.even_iff,o,Nat.add_comm]
    exact (advance _).trans (by rw [h])

theorem doubles (i : Inv P) (k x : ℕ) : P (2^k*x) ↔ P x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc]
    exact (i.twice _).trans ih

theorem odd_step (i : Inv P) (x : ℕ) : P (1+2*x) ↔ P (2+3*x) := by
  have a:=i.odd (1+2*x) (by omega)
  rw [show 1+3*(1+2*x)=2*(2+3*x) by omega] at a
  exact a.trans (i.twice _)

theorem exchange (i : Inv P) (x : ℕ) : P (1+4*x) ↔ P (1+3*x) := by
  have a:=odd_step i (2*x)
  rw [show 2*(2*x)=4*x by omega,show 2+3*(2*x)=2*(1+3*x) by omega] at a
  exact a.trans (i.twice _)

theorem pairs (i : Inv P) (k x : ℕ) :
    P (1+2^(2*k)*x) ↔ P (1+3^k*x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2+2*k by omega,pow_add,pow_succ' (3:ℕ),
      Nat.mul_assoc (2^2),Nat.mul_assoc (3:ℕ)]
    apply (exchange i _).trans
    rw [show 3*(2^(2*k)*x)=2^(2*k)*(3*x) by exact Nat.mul_left_comm ..,
        show 3*(3^k*x)=3^k*(3*x) by exact Nat.mul_left_comm ..]
    exact ih (3*x)

/- Arithmetic verifier for a whole progression. -/
structure Form where
  a : ℕ
  m : ℕ
deriving DecidableEq

def val (f : Form) (t : ℕ) := f.a+f.m*t
def step (f : Form) : Form :=
  if f.a%2=0 then ⟨f.a/2,f.m/2⟩ else ⟨(3*f.a+1)/2,3*(f.m/2)⟩

def run : ℕ → Form → Option Form
  | 0, f => some f
  | h+1, f => if f.m%2=0 then run h (step f) else none

def Contact (f g : Form) (h j : ℕ) : Prop :=
  run h f=run j g ∧ run j g ≠ none

instance (f g : Form) (h j : ℕ) : Decidable (Contact f g h j) := by
  unfold Contact
  infer_instance

variable {f g : Form}

theorem step_ok (i : Inv P) (m : f.m%2=0) (t : ℕ) :
    P (val f t) ↔ P (val (step f) t) := by
  have a : f.m=2*(f.m/2) := by omega
  by_cases b : f.a%2=0
  · have u : val f t=2*val (step f) t := by
      simp only [val,step,b,ite_true,Nat.mul_add,←Nat.mul_assoc 2 (f.m/2),←a]
      omega
    rw [u,i.twice]
  have l : val f t%2=1 := by
    unfold val
    rw [Nat.add_mod,Nat.mul_mod,m,zero_mul]
    omega
  have u : 1+3*val f t=2*val (step f) t := by
    have v : 1+3*f.a=2*((3*f.a+1)/2) := by omega
    simp only [val,step,b,ite_false]
    calc
      _ = (1+3*f.a)+3*(f.m*t) := by ring
      _ = _ := by rw [v];nth_rw 1 [a];ring
  exact (i.odd _ l).trans (by rw [u,i.twice])

theorem run_ok (i : Inv P) (h : run k f=some g) (t : ℕ) :
    P (val f t) ↔ P (val g t) := by
  induction k generalizing f with
  | zero =>
    simp only [run,Option.some.injEq] at h
    rw [h]
  | succ k ih =>
    rw [run] at h
    split at h
    · exact (step_ok (f:=f) i (by assumption) t).trans (ih h)
    contradiction

theorem contact {a b : ℕ} (i : Inv P) (j : Contact f g a b) (t : ℕ) :
    P (val f t) ↔ P (val g t) := by
  obtain ⟨e,h⟩:=j
  cases u : run b g with
  | none => contradiction
  | some y => exact (run_ok i (e.trans u) t).trans (run_ok i u t).symm

/- Rotation through arbitrary ternary precision. -/
theorem binomial (n : ℕ) :
    ∃ u : ℕ, 4^(3^n)=1+3^(n+1)*u ∧ u%3=1 := by
  induction n with
  | zero => exact ⟨1,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨u,w,v⟩:=ih
    refine ⟨u*(1+3*(3^n*u)+3*(3^n*u)^2),?_,?_⟩
    · rw [pow_succ 3 n,pow_mul,w,pow_succ 3 (n+1),pow_succ 3 n]
      ring
    rw [Nat.mul_mod,v,show (1+3*(3^n*u)+3*(3^n*u)^2)%3=1 by omega]

theorem rotate (x : ℕ) (hx : x%3=1) (n : ℕ) :
    ∃ k z : ℕ, 4^k*x=1+3^(n+1)*z := by
  induction n with
  | zero => exact ⟨0,x/3,by simp only [pow_zero,one_mul];omega⟩
  | succ n ih =>
    obtain ⟨k,z,r⟩:=ih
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
    have finish (j y : ℕ) (eq : 4^j*x=1+m*y) (e : y%3=0) :
        ∃ l b : ℕ, 4^l*x=1+3^(n+1+1)*b := by
      refine ⟨j,y/3,?_⟩
      rw [pow_succ 3 (n+1),Nat.mul_assoc,show 3*(y/3)=y by omega]
      exact eq
    obtain ⟨a,h,s⟩:=shift k z r
    obtain ⟨b,g,t⟩:=shift _ _ h
    by_cases z0 : z%3=0
    · exact finish _ _ r z0
    by_cases a0 : a%3=0
    · exact finish _ _ h a0
    exact finish _ _ g (by omega)

theorem two_unit (u : x%3≠0) (e : ℕ) : (2^e*x)%3≠0 := by
  induction e with
  | zero => simpa using u
  | succ e ih =>
    rw [pow_succ',Nat.mul_assoc]
    omega

theorem align (u : x%3≠0) (L p : ℕ) :
    ∃ n w : ℕ, L≤ n ∧ 2^n*x=1+729*(3^p*w) := by
  have v:=two_unit u L
  obtain ⟨e,h⟩ : ∃ e : ℕ, (2^e*(2^L*x))%3=1 := by
    by_cases z : (2^L*x)%3=1
    · exact ⟨0,by simpa using z⟩
    exact ⟨1,by simp only [pow_one];omega⟩
  obtain ⟨k,w,b⟩:=rotate _ h (5+p)
  refine ⟨2*k+e+L,w,by omega,?_⟩
  rw [pow_add,pow_add,pow_mul,Nat.mul_assoc,Nat.mul_assoc]
  rw [show 5+p+1=6+p by omega,pow_add 3 6,Nat.mul_assoc] at b
  exact b

def Near (w : ℕ) := 131072 ∣ 1+729*w

theorem residue {w : ℕ} (m : Near w) : ∃ t, w=107159+131072*t := by
  have a : 1+729*w ≡ 1+729*107159 [MOD 131072] := by
    change (1+729*w)%131072=0
    exact Nat.mod_eq_zero_of_dvd m
  have h : w ≡ 107159 [MOD 131072] :=
    Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 131072 729=1 by decide)
      (Nat.ModEq.add_left_cancel' 1 a)
  change w%131072=107159 at h
  exact ⟨w/131072,(Nat.mod_add_div w 131072).symm.trans (by rw [h])⟩

theorem six (i : Inv P) (m : Near x) (e : 1+729*x=64*y) :
    P (1+27*x) ↔ P (1+y) := by
  obtain ⟨t,r⟩:=residue m
  have h : P (2893294+3538944*t) ↔ P (1220609+1492992*t) :=
    contact (f:=⟨2893294,3538944⟩) (g:=⟨1220609,1492992⟩) (a:=6) (b:=0)
      i (by decide +kernel) t
  rw [r] at e ⊢
  rw [show 1+27*(107159+131072*t)=2893294+3538944*t by ring,
      show 1+y=1220609+1492992*t by omega]
  exact h

theorem thirteen (i : Inv P) (m : Near x) (e : 1+729*x=8192*y) :
    P (1+x) ↔ P (1+y) := by
  obtain ⟨t,r⟩:=residue m
  have h : P (107160+131072*t) ↔ P (9537+11664*t) :=
    contact (f:=⟨107160,131072⟩) (g:=⟨9537,11664⟩) (a:=17) (b:=4)
      i (by decide +kernel) t
  rw [r] at e ⊢
  rw [show 1+(107159+131072*t)=107160+131072*t by omega,
      show 1+y=9537+11664*t by omega]
  exact h

def F (P : ℕ → Prop) (p x : ℕ) := P (1+3^p*x)
def Domain (o : Bool) (x : ℕ) := o=true → x%2=1
def Down (P : ℕ → Prop) (o : Bool) (p : ℕ) :=
  ∀ x, Domain o x → F P p (3*x) → F P p x
def Fixed (P : ℕ → Prop) (o : Bool) (p : ℕ) :=
  ∀ x, Domain o x → (F P p (3*x) ↔ F P p x)

variable {o : Bool}

theorem odd_power (p : ℕ) : (3^p)%2=1 := by
  induction p with
  | zero => decide
  | succ p ih => rw [pow_succ];omega

theorem dom (a : Domain o x) (r : ℕ) : Domain o (3^r*x) := by
  intro h
  rw [Nat.mul_mod,odd_power,a h]

theorem above (h : Down P o p) (m : p≤ q) : Down P o q := by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le m
  intro t a
  unfold F
  rw [pow_add,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm (3^r) 3]
  exact h _ (dom a r)

theorem lower (h : Down P o p) (a : Domain o x) (r : ℕ) :
    F P p (3^r*x) → F P p x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',Nat.mul_assoc 3]
    exact fun v => ih (h _ (dom a r) v)

theorem lifted (i : Inv P) (h : Down P o p) (a : Domain o x) (u : x%3≠0) :
    P x → F P p x := by
  obtain ⟨n,w,b,e⟩:=align u (17+2*p) p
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
  have out (r : ℕ) (v : P (1+2^(2*(p+r))*x)) : F P p x := by
    have k:=(pairs i (p+r) x).mp v
    rw [pow_add 3 p,Nat.mul_assoc] at k
    exact lower h a r k
  have parity : (∃ r, n=6+2*(p+r)) ∨ (∃ r, n=13+2*(p+r)) := by
    by_cases r : n%2=0
    · exact .inl ⟨(n-6-2*p)/2,by omega⟩
    exact .inr ⟨(n-13-2*p)/2,by omega⟩
  rcases parity with ⟨r,rfl⟩|⟨r,rfl⟩
  · have f : P (1+27*(3^p*w)) := by
      rw [Nat.mul_left_comm 27 (3^p)]
      apply lower (x:=27*w) h (dom z 3) 3
      rw [show 3^3*(27*w)=3^6*w by ring]
      exact top
    rw [pow_add 2 6,Nat.mul_assoc] at e
    exact out r ((six i t e.symm).mp f)
  rw [pow_add 2 13,Nat.mul_assoc] at e
  exact out r ((thirteen i t e.symm).mp (lower h z 6 top))

/- The two budgets specify where jumps are known in each direction.
A zero reverse budget disables reverse jumps. -/
structure Rights (P : ℕ → Prop) (o : Bool) (p q : ℕ) : Prop where
  forward : ∀ k, p≤ k → ∀ x, Domain o x → x%3≠0 → P x → F P k x
  reverse : ∀ k, q≠0 → q≤ k → ∀ x, Domain o x → x%3≠0 → F P k x → P x

theorem rights (i : Inv P) (d : Down P o p) (b : q≠0 → Fixed P o q) :
    Rights P o p q where
  forward := fun _ h _ a u => lifted i (above d h) a u
  reverse := by
    intro k l m x a u w
    have f : Down (fun t => ¬P t) o q := fun v z r y => r ((b l v z).mpr y)
    exact Classical.byContradiction fun e => lifted (inv_neg i) (above f m) a u e w

def Jumps (P : ℕ → Prop) (p : ℕ) :=
  ∀ k, p≤ k → ∀ x, x%3≠0 → (P x ↔ F P k x)

theorem free (j : Jumps P p) : Rights P false p p :=
  ⟨fun k l x _ u => (j k l x u).mp, fun k _ l x _ u => (j k l x u).mpr⟩

theorem neg_jumps (j : Jumps P p) : Jumps (fun x => ¬P x) p :=
  fun k l x u => not_congr (j k l x u)

structure Link where
  base : Form
  out : Form
  h : ℕ
  k : ℕ
  rev : Bool

def liftedForm (z : Link) : Form :=
  ⟨1+3^z.k*z.base.a,3^z.k*z.base.m⟩

def Good (o : Bool) (p q : ℕ) (f : Form) (z : Link) : Prop :=
  z.base.a%3≠0 ∧ z.base.m%3=0 ∧ (o=true → z.base.a%2=1 ∧ z.base.m%2=0) ∧
  p≤ z.k ∧ (z.rev=true → q≠0 ∧ q≤ z.k) ∧
  Contact z.base (if z.rev then z.out else f) z.h 0 ∧
  Contact (liftedForm z) (if z.rev then f else z.out) z.h 0

instance (o : Bool) (p q : ℕ) (f : Form) (z : Link) : Decidable (Good o p q f z) := by
  unfold Good
  infer_instance

def check (o : Bool) (p q : ℕ) (g : Form) : List Link → Form → Bool
  | [], f => decide (f=g)
  | z::zs, f => decide (Good o p q f z) && check o p q g zs z.out

theorem edge {z : Link} (i : Inv P) (r : Rights P o p q) (g : Good o p q f z)
    (t : ℕ) : P (val f t) → P (val z.out t) := by
  obtain ⟨a,m,b,l,u,s,v⟩:=g
  have e : val z.base t%3≠0 := by
    unfold val
    rwa [Nat.add_mod,Nat.mul_mod,m,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
  have h : Domain o (val z.base t) := by
    intro w
    unfold val
    rw [Nat.add_mod,Nat.mul_mod,(b w).1,(b w).2,zero_mul]
    rfl
  have j : P (val (liftedForm z) t) ↔ F P z.k (val z.base t) := by
    simp only [F,liftedForm,val,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have c:=contact i s t
  have d:=contact i v t
  cases y : z.rev with
  | false =>
    simp only [y,Bool.false_eq_true,ite_false] at c d
    exact fun a => d.mp (j.mpr (r.forward _ l _ h e (c.mpr a)))
  | true =>
    simp only [y,ite_true] at c d
    exact fun a => c.mp (r.reverse _ (u y).1 (u y).2 _ h e (j.mp (d.mpr a)))

theorem path {zs : List Link} (i : Inv P) (r : Rights P o p q)
    (a : check o p q g zs f=true) (t : ℕ) : P (val f t) → P (val g t) := by
  induction zs generalizing f with
  | nil =>
    simp only [check,decide_eq_true_eq] at a
    rw [a]
    exact fun w => w
  | cons z zs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at a
    exact fun w => ih a.2 (edge i r a.1 t w)

theorem walk {zs : List Link} (i : Inv P) (h : Jumps P p)
    (a : check false p p g zs f=true) (t : ℕ) : P (val f t) ↔ P (val g t) :=
  ⟨path i (free h) a t,fun z => Classical.byContradiction fun w =>
    path (inv_neg i) (free (neg_jumps h)) a t w z⟩

/- Turning an upward displacement into an equilibrium. -/
theorem scale (p k x : ℕ) : F P p (3^k*x) ↔ F P (p+k) x := by
  unfold F
  rw [pow_add,Nat.mul_assoc]

theorem dbl (i : Inv P) (p x : ℕ) : F P p (2*x) ↔ P (2+3^(p+1)*x) := by
  unfold F
  rw [Nat.mul_left_comm (3^p) 2,pow_succ',Nat.mul_assoc]
  exact odd_step i _

theorem four (i : Inv P) (p x : ℕ) : F P p (4*x) ↔ F P p (3*x) := by
  unfold F
  rw [Nat.mul_left_comm (3^p) 4,Nat.mul_left_comm (3^p) 3]
  exact exchange i _

theorem rise (d : Down P o p) (m : p≤ q) (b : 0< k)
    (r : ∀ x, F P q x → F P q (3^k*x)) : Fixed P o q := by
  intro x a
  have h:=above d m
  refine ⟨h x a,fun w => ?_⟩
  have z:=r x w
  rw [show k=k-1+1 by omega,pow_succ 3 (k-1),Nat.mul_assoc] at z
  exact lower h (dom a 1) (k-1) z

theorem one_bit (i : Inv P) (d : Down P o p) (m : p≤ q)
    (r : ∀ x, F P q x → P (2+3^(q+1)*x)) : Fixed P o q := by
  have h (x : ℕ) : F P q x → F P q (2*x) :=
    fun a => (dbl i q x).mpr (r x a)
  intro x a
  refine ⟨above d m x a,fun w => ?_⟩
  have z:=h (2*x) (h x w)
  rw [show 2*(2*x)=4*x by omega] at z
  exact (four i q x).mp z

theorem add_jump (j : Jumps P (p+1))
    (h : ∀ x, x%3≠0 → (P x ↔ F P p x)) : Jumps P p := by
  intro k b x u
  by_cases e : p=k
  · subst k
    exact h x u
  exact j k (by omega) x u

theorem step_trit (j : Jumps P (p+1)) (b : p< q)
    (a : ∀ x, F P p x ↔ F P q x) : Jumps P p :=
  add_jump j (fun x u => (j q b x u).trans (a x).symm)

theorem step_bit (i : Inv P) (j : Jumps P (p+1))
    (a : ∀ x, F P p x ↔ F P p (2*x)) : Jumps P p := by
  apply step_trit (q:=p+1) j (by omega)
  intro x
  have z:=(a x).trans (a (2*x))
  rw [show 2*(2*x)=4*x by omega] at z
  exact z.trans ((four i p x).trans (scale p 1 x))

/- The four directed displacements. -/
private def linksUp24 : List Link :=
  [⟨⟨5309,13510798882111488⟩,⟨1,2541865828329⟩,52,15,false⟩]

private theorem okUp24 : check true 15 0 ⟨1,2541865828329⟩ linksUp24 ⟨1,282429536481⟩=true := by
  decide +kernel

private def linksUp20 : List Link :=
  [⟨⟨7445,422212465065984⟩,⟨10892,617673396283947⟩,47,17,false⟩,
   ⟨⟨1448851,82170781731127296⟩,⟨1929296627,109418989131512359209⟩,34,16,false⟩,
   ⟨⟨238225,13510798882111488⟩,⟨2,10460353203⟩,52,25,true⟩]

private theorem okUp20 : check true 15 24 ⟨2,10460353203⟩ linksUp20 ⟨1,3486784401⟩=true := by
  decide +kernel

private def linksUp18 : List Link :=
  [⟨⟨5645,26388279066624⟩,⟨44045,205891132094649⟩,43,15,false⟩,
   ⟨⟨361285,1688849860263936⟩,⟨2,1162261467⟩,49,21,true⟩]

private theorem okUp18 : check true 15 20 ⟨2,1162261467⟩ linksUp18 ⟨1,387420489⟩=true := by
  decide +kernel

private def linksUp17 : List Link :=
  [⟨⟨427973,158329674399744⟩,⟨135237761,50031545098999707⟩,44,15,false⟩,
   ⟨⟨12695,4696546738176⟩,⟨2,387420489⟩,31,18,true⟩]

private theorem okUp17 : check true 15 18 ⟨2,387420489⟩ linksUp17 ⟨1,129140163⟩=true := by
  decide +kernel

private def linksUp16 : List Link :=
  [⟨⟨1543855,211106232532992⟩,⟨365889013,50031545098999707⟩,46,18,false⟩,
   ⟨⟨1760533,240734712102912⟩,⟨26,3486784401⟩,24,17,true⟩,
   ⟨⟨349649,50096498540544⟩,⟨12933173,1853020188851841⟩,36,17,false⟩,
   ⟨⟨736709,105553116266496⟩,⟨1,129140163⟩,45,17,true⟩]

private theorem okUp16 : check true 17 17 ⟨1,129140163⟩ linksUp16 ⟨1,43046721⟩=true := by
  decide +kernel

theorem fixed17 (i : Inv P) (h : Down P true 15) : Fixed P true 17 := by
  have a : Fixed P true 24 := by
    apply rise (k:=2) h (by decide) (by decide)
    intro x w
    apply (scale 24 2 x).mpr
    exact path i (rights (q:=0) i h (by simp)) okUp24 x w
  have b : Fixed P true 20 := by
    apply one_bit i h (by decide)
    exact fun t => path i (rights i h (fun _ => a)) okUp20 t
  have c : Fixed P true 18 := by
    apply one_bit i h (by decide)
    exact fun t => path i (rights i h (fun _ => b)) okUp18 t
  apply one_bit i h (by decide)
  exact fun t => path i (rights i h (fun _ => c)) okUp17 t

theorem restore (i : Inv P) (h : Fixed P true 17) (x : ℕ) :
    F P 16 x → F P 17 x :=
  path i (rights (p:=17) (q:=17) i (fun t a => (h t a).mp) (fun _ => h)) okUp16 x

theorem fixed16 (i : Inv P) (a : Fixed P true 17) : Fixed P false 16 := by
  have b : Fixed (fun x => ¬P x) true 17 := fun x o => not_congr (a x o)
  intro x _
  have d : F P 16 x ↔ F P 17 x :=
    ⟨restore i a x,fun u => Classical.byContradiction fun f => restore (inv_neg i) b x f u⟩
  exact (scale 16 1 x).trans d.symm

theorem jumps16 (i : Inv P) (a : Down P true 15) : Jumps P 16 := by
  have h:=fixed16 i (fixed17 i a)
  have r : Rights P false 16 16:=rights i (fun x u => (h x u).mp) (fun _ => h)
  exact fun k l x u => ⟨r.forward k l x (by intro e;contradiction) u,
    r.reverse k (by decide) l x (by intro e;contradiction) u⟩

/- Lowering the unrestricted jump threshold by one at each step. -/
private def links15 : List Link :=
  [⟨⟨548554,59373627899904⟩,⟨462242339,50031545098999707⟩,41,16,false⟩,
   ⟨⟨2082791,225434243432448⟩,⟨2612,282429536481⟩,35,16,true⟩,
   ⟨⟨548201,59373627899904⟩,⟨51327209,5559060566555523⟩,41,16,false⟩,
   ⟨⟨1949159,211106232532992⟩,⟨98,10460353203⟩,46,16,true⟩,
   ⟨⟨1560277,169075682574336⟩,⟨461704889,50031545098999707⟩,33,17,false⟩,
   ⟨⟨7792586,844424930131968⟩,⟨290,31381059609⟩,48,16,true⟩,
   ⟨⟨3695974,400771988324352⟩,⟨1384193222,150094635296999121⟩,39,18,false⟩,
   ⟨⟨7787402,844424930131968⟩,⟨4,387420489⟩,48,16,true⟩,
   ⟨⟨736709,79164837199872⟩,⟨17244230,1853020188851841⟩,43,16,false⟩,
   ⟨⟨699298,75144747810816⟩,⟨11,1162261467⟩,35,16,true⟩,
   ⟨⟨340630,37572373905408⟩,⟨453584468,50031545098999707⟩,34,18,false⟩,
   ⟨⟨717706,79164837199872⟩,⟨287,31381059609⟩,43,16,true⟩,
   ⟨⟨1079119,118747255799808⟩,⟨151554361,16677181699666569⟩,42,16,false⟩,
   ⟨⟨5335,587068342272⟩,⟨32,3486784401⟩,28,16,true⟩,
   ⟨⟨32135,3522410053632⟩,⟨152146181,16677181699666569⟩,29,18,false⟩,
   ⟨⟨361111,39582418599936⟩,⟨1,43046721⟩,42,16,true⟩]

private theorem ok15 : check false 16 16 ⟨1,43046721⟩ links15 ⟨1,14348907⟩=true := by
  decide +kernel

theorem lower15 (i : Inv P) (j : Jumps P 16) : Jumps P 15 := by
  apply step_trit (q:=16) j (by decide)
  exact fun x => walk i j ok15 x

private def links14 : List Link :=
  [⟨⟨85,12884901888⟩,⟨16769,2541865828329⟩,32,15,false⟩,
   ⟨⟨696221,105553116266496⟩,⟨1358045,205891132094649⟩,45,15,false⟩,
   ⟨⟨1721,260919263232⟩,⟨26,3486784401⟩,30,15,true⟩,
   ⟨⟨261613,39582418599936⟩,⟨4082404,617673396283947⟩,42,15,false⟩,
   ⟨⟨3449,521838526464⟩,⟨71,10460353203⟩,31,16,true⟩,
   ⟨⟨700985,105553116266496⟩,⟨12306026,1853020188851841⟩,45,15,false⟩,
   ⟨⟨6161,927712935936⟩,⟨1,43046721⟩,35,15,true⟩]

private theorem ok14 : check false 15 15 ⟨1,43046721⟩ links14 ⟨1,4782969⟩=true := by
  decide +kernel

theorem lower14 (i : Inv P) (j : Jumps P 15) : Jumps P 14 := by
  apply step_trit (q:=16) j (by decide)
  exact fun x => walk i j ok14 x

private def links13 : List Link :=
  [⟨⟨1,28311552⟩,⟨269347,7625597484987⟩,20,14,false⟩,
   ⟨⟨10921,309237645312⟩,⟨65441054,1853020188851841⟩,35,14,false⟩,
   ⟨⟨410,11609505792⟩,⟨5,129140163⟩,16,14,true⟩,
   ⟨⟨287,8153726976⟩,⟨89471,2541865828329⟩,25,14,false⟩,
   ⟨⟨14513,412316860416⟩,⟨14,387420489⟩,37,14,true⟩,
   ⟨⟨174001,4947802324992⟩,⟨21721925,617673396283947⟩,39,14,false⟩,
   ⟨⟨55055,1565515579392⟩,⟨125,3486784401⟩,31,14,true⟩,
   ⟨⟨448043,12524124635136⟩,⟨2455211,68630377364883⟩,34,14,false⟩,
   ⟨⟨265507,7421703487488⟩,⟨1,14348907⟩,38,14,true⟩]

private theorem ok13 : check false 14 14 ⟨1,14348907⟩ links13 ⟨1,1594323⟩=true := by
  decide +kernel

theorem lower13 (i : Inv P) (j : Jumps P 14) : Jumps P 13 := by
  apply step_trit (q:=15) j (by decide)
  exact fun x => walk i j ok13 x

private def links12 : List Link :=
  [⟨⟨805,2415919104⟩,⟨10457,31381059609⟩,28,13,false⟩,
   ⟨⟨43453,130459631616⟩,⟨2539907,7625597484987⟩,29,13,false⟩,
   ⟨⟨137333,412316860416⟩,⟨130,387420489⟩,37,13,true⟩,
   ⟨⟨19,56623104⟩,⟨2,1594323⟩,21,13,true⟩]

private theorem ok12 : check false 13 13 ⟨2,1594323⟩ links12 ⟨1,531441⟩=true := by
  decide +kernel

theorem lower12 (i : Inv P) (j : Jumps P 13) : Jumps P 12 := by
  apply step_bit i j
  exact fun x => (walk i j ok12 x).trans (dbl i 12 x).symm

private def links11 : List Link :=
  [⟨⟨2,3538944⟩,⟨53207,94143178827⟩,17,12,false⟩,
   ⟨⟨3641,6442450944⟩,⟨668,1162261467⟩,31,12,true⟩,
   ⟨⟨110743,195689447424⟩,⟨4315417,7625597484987⟩,28,12,false⟩,
   ⟨⟨157679,278628139008⟩,⟨159833,282429536481⟩,19,12,true⟩,
   ⟨⟨36911,65229815808⟩,⟨12945086,22876792454961⟩,28,12,false⟩,
   ⟨⟨116657,206158430208⟩,⟨1,1594323⟩,36,12,true⟩]

private theorem ok11 : check false 12 12 ⟨1,1594323⟩ links11 ⟨1,177147⟩=true := by
  decide +kernel

theorem lower11 (i : Inv P) (j : Jumps P 12) : Jumps P 11 := by
  apply step_trit (q:=13) j (by decide)
  exact fun x => walk i j ok11 x

private def links10 : List Link :=
  [⟨⟨19,3145728⟩,⟨260,43046721⟩,20,11,false⟩,
   ⟨⟨3277,544195584⟩,⟨566905,94143178827⟩,10,11,false⟩,
   ⟨⟨3637,603979776⟩,⟨2,59049⟩,26,12,true⟩]

private theorem ok10 : check false 11 11 ⟨2,59049⟩ links10 ⟨1,59049⟩=true := by
  decide +kernel

theorem lower10 (i : Inv P) (j : Jumps P 11) : Jumps P 10 := by
  apply step_bit i j
  intro x
  have e : F P 10 (2*x) ↔ P (2+3^10*(2*x)) := walk i j ok10 (2*x)
  rw [show 2+3^10*(2*x)=2*(1+3^10*x) by ring] at e
  exact (e.trans (i.twice _)).symm

private def links9 : List Link :=
  [⟨⟨1,196608⟩,⟨74,14348907⟩,16,10,false⟩,
   ⟨⟨16271,3221225472⟩,⟨475535,94143178827⟩,30,10,false⟩,
   ⟨⟨20593,4076863488⟩,⟨1,177147⟩,24,10,true⟩]

private theorem ok9 : check false 10 10 ⟨1,177147⟩ links9 ⟨1,19683⟩=true := by
  decide +kernel

theorem lower9 (i : Inv P) (j : Jumps P 10) : Jumps P 9 := by
  apply step_trit (q:=11) j (by decide)
  exact fun x => walk i j ok9 x

private def links8 : List Link :=
  [⟨⟨1,49152⟩,⟨98,4782969⟩,14,10,false⟩,
   ⟨⟨1937,95551488⟩,⟨1908454,94143178827⟩,17,9,false⟩,
   ⟨⟨16325,805306368⟩,⟨11,531441⟩,28,9,true⟩,
   ⟨⟨8689,452984832⟩,⟨22295,1162261467⟩,24,9,false⟩,
   ⟨⟨181,9437184⟩,⟨1,19683⟩,20,9,true⟩]

private theorem ok8 : check false 9 9 ⟨1,19683⟩ links8 ⟨1,6561⟩=true := by
  decide +kernel

theorem lower8 (i : Inv P) (j : Jumps P 9) : Jumps P 8 := by
  apply step_trit (q:=9) j (by decide)
  exact fun x => walk i j ok8 x

private def links7 : List Link :=
  [⟨⟨1,12288⟩,⟨3509,43046721⟩,12,8,false⟩,
   ⟨⟨1025,12582912⟩,⟨5,59049⟩,22,10,true⟩,
   ⟨⟨10,118098⟩,⟨98417,1162261467⟩,1,8,false⟩,
   ⟨⟨899,10616832⟩,⟨137,1594323⟩,17,8,true⟩,
   ⟨⟨215,2519424⟩,⟨2677967,31381059609⟩,7,9,false⟩,
   ⟨⟨151,1769472⟩,⟨1,6561⟩,16,8,true⟩]

private theorem ok7 : check false 8 8 ⟨1,6561⟩ links7 ⟨1,2187⟩=true := by
  decide +kernel

theorem lower7 (i : Inv P) (j : Jumps P 8) : Jumps P 7 := by
  apply step_trit (q:=8) j (by decide)
  exact fun x => walk i j ok7 x

private def links6 : List Link :=
  [⟨⟨1,3072⟩,⟨58,177147⟩,10,7,false⟩,
   ⟨⟨127,393216⟩,⟨41714,129140163⟩,17,7,false⟩,
   ⟨⟨1286,3981312⟩,⟨20,59049⟩,14,7,true⟩,
   ⟨⟨349,1179648⟩,⟨472,1594323⟩,17,7,false⟩,
   ⟨⟨221,746496⟩,⟨161,531441⟩,10,7,true⟩,
   ⟨⟨47,157464⟩,⟨38546,129140163⟩,3,8,false⟩,
   ⟨⟨11,36864⟩,⟨1,2187⟩,12,7,true⟩]

private theorem ok6 : check false 7 7 ⟨1,2187⟩ links6 ⟨1,729⟩=true := by
  decide +kernel

theorem lower6 (i : Inv P) (j : Jumps P 7) : Jumps P 6 := by
  apply step_trit (q:=7) j (by decide)
  exact fun x => walk i j ok6 x

private def links5 : List Link :=
  [⟨⟨1,768⟩,⟨233,177147⟩,8,6,false⟩,
   ⟨⟨143,110592⟩,⟨55667,43046721⟩,12,6,false⟩,
   ⟨⟨181,139968⟩,⟨26,19683⟩,6,6,true⟩,
   ⟨⟨119,98304⟩,⟨215,177147⟩,15,6,false⟩,
   ⟨⟨151,124416⟩,⟨8,6561⟩,9,6,true⟩,
   ⟨⟨19,18432⟩,⟨548,531441⟩,11,6,false⟩,
   ⟨⟨1,972⟩,⟨1,729⟩,2,6,true⟩]

private theorem ok5 : check false 6 6 ⟨1,729⟩ links5 ⟨1,243⟩=true := by
  decide +kernel

theorem lower5 (i : Inv P) (j : Jumps P 6) : Jumps P 5 := by
  apply step_trit (q:=6) j (by decide)
  exact fun x => walk i j ok5 x

private def links4 : List Link :=
  [⟨⟨2,288⟩,⟨1235,177147⟩,5,5,false⟩,
   ⟨⟨514,73728⟩,⟨47,6561⟩,13,6,true⟩,
   ⟨⟨22,3072⟩,⟨2,243⟩,10,5,true⟩]

private theorem ok4 : check false 5 5 ⟨2,243⟩ links4 ⟨1,81⟩=true := by
  decide +kernel

theorem lower4 (i : Inv P) (j : Jumps P 5) : Jumps P 4 := by
  apply step_bit i j
  exact fun x => (walk i j ok4 x).trans (dbl i 4 x).symm

private def links3 : List Link :=
  [⟨⟨1,48⟩,⟨47,2187⟩,4,4,false⟩,
   ⟨⟨31,1458⟩,⟨1256,59049⟩,1,4,false⟩,
   ⟨⟨49,2304⟩,⟨17,729⟩,8,6,true⟩,
   ⟨⟨29,1296⟩,⟨1322,59049⟩,4,5,false⟩,
   ⟨⟨103,4608⟩,⟨445,19683⟩,9,4,true⟩,
   ⟨⟨263,11664⟩,⟨11983,531441⟩,4,6,false⟩,
   ⟨⟨277,12288⟩,⟨2,81⟩,12,4,true⟩]

private theorem ok3 : check false 4 4 ⟨2,81⟩ links3 ⟨1,27⟩=true := by
  decide +kernel

theorem lower3 (i : Inv P) (j : Jumps P 4) : Jumps P 3 := by
  apply step_bit i j
  exact fun x => (walk i j ok3 x).trans (dbl i 3 x).symm

theorem jumps3 (i : Inv P) (a : Down P true 15) : Jumps P 3 :=
  lower3 i (lower4 i (lower5 i (lower6 i (lower7 i (lower8 i (lower9 i (lower10 i (lower11 i (lower12 i (lower13 i (lower14 i (lower15 i (jumps16 i a)))))))))))))

/- The six invertible classes modulo nine. -/
private def linksLow1 : List Link :=
  [⟨⟨1,9⟩,⟨28,243⟩,0,3,false⟩,
   ⟨⟨11,96⟩,⟨10,81⟩,5,3,true⟩]

private theorem okLow1 : check false 3 3 ⟨10,81⟩ linksLow1 ⟨1,9⟩=true := by
  decide +kernel

private theorem low1 (i : Inv P) (j : Jumps P 3) (t : ℕ) :
    P (1+9*t) ↔ F P 2 (1+9*t) := by
  unfold F
  rw [show 1+3^2*(1+9*t)=10+81*t by ring]
  exact walk i j okLow1 t

private def linksLow2 : List Link :=
  [⟨⟨2,9⟩,⟨55,243⟩,0,3,false⟩,
   ⟨⟨173,768⟩,⟨56,243⟩,8,3,true⟩,
   ⟨⟨149,648⟩,⟨4526,19683⟩,3,5,false⟩,
   ⟨⟨353,1536⟩,⟨506,2187⟩,9,3,true⟩,
   ⟨⟨133,576⟩,⟨19,81⟩,6,3,true⟩]

private theorem okLow2 : check false 3 3 ⟨19,81⟩ linksLow2 ⟨2,9⟩=true := by
  decide +kernel

private theorem low2 (i : Inv P) (j : Jumps P 3) (t : ℕ) :
    P (2+9*t) ↔ F P 2 (2+9*t) := by
  unfold F
  rw [show 1+3^2*(2+9*t)=19+81*t by ring]
  exact walk i j okLow2 t

private def linksLow4 : List Link :=
  [⟨⟨4,9⟩,⟨109,243⟩,0,3,false⟩,
   ⟨⟨43,96⟩,⟨37,81⟩,5,3,true⟩]

private theorem okLow4 : check false 3 3 ⟨37,81⟩ linksLow4 ⟨4,9⟩=true := by
  decide +kernel

private theorem low4 (i : Inv P) (j : Jumps P 3) (t : ℕ) :
    P (4+9*t) ↔ F P 2 (4+9*t) := by
  unfold F
  rw [show 1+3^2*(4+9*t)=37+81*t by ring]
  exact walk i j okLow4 t

private def linksLow5 : List Link :=
  [⟨⟨10,18⟩,⟨407,729⟩,1,3,false⟩,
   ⟨⟨107,192⟩,⟨137,243⟩,6,3,true⟩,
   ⟨⟨274,486⟩,⟨11099,19683⟩,1,3,false⟩,
   ⟨⟨866,1536⟩,⟨46,81⟩,9,3,true⟩]

private theorem okLow5 : check false 3 3 ⟨46,81⟩ linksLow5 ⟨5,9⟩=true := by
  decide +kernel

private theorem low5 (i : Inv P) (j : Jumps P 3) (t : ℕ) :
    P (5+9*t) ↔ F P 2 (5+9*t) := by
  unfold F
  rw [show 1+3^2*(5+9*t)=46+81*t by ring]
  exact walk i j okLow5 t

private def linksLow7 : List Link :=
  [⟨⟨7,9⟩,⟨190,243⟩,0,3,false⟩,
   ⟨⟨190,243⟩,⟨5131,6561⟩,0,3,false⟩,
   ⟨⟨1201,1536⟩,⟨191,243⟩,9,3,true⟩,
   ⟨⟨301,384⟩,⟨64,81⟩,7,3,true⟩]

private theorem okLow7 : check false 3 3 ⟨64,81⟩ linksLow7 ⟨7,9⟩=true := by
  decide +kernel

private theorem low7 (i : Inv P) (j : Jumps P 3) (t : ℕ) :
    P (7+9*t) ↔ F P 2 (7+9*t) := by
  unfold F
  rw [show 1+3^2*(7+9*t)=64+81*t by ring]
  exact walk i j okLow7 t

private def linksLow8 : List Link :=
  [⟨⟨8,9⟩,⟨217,243⟩,0,3,false⟩,
   ⟨⟨685,768⟩,⟨218,243⟩,8,3,true⟩,
   ⟨⟨43,48⟩,⟨74,81⟩,4,3,true⟩,
   ⟨⟨173,192⟩,⟨73,81⟩,6,3,false⟩]

private theorem okLow8 : check false 3 3 ⟨73,81⟩ linksLow8 ⟨8,9⟩=true := by
  decide +kernel

private theorem low8 (i : Inv P) (j : Jumps P 3) (t : ℕ) :
    P (8+9*t) ↔ F P 2 (8+9*t) := by
  unfold F
  rw [show 1+3^2*(8+9*t)=73+81*t by ring]
  exact walk i j okLow8 t

theorem jumps2 (i : Inv P) (h : Down P true 15) : Jumps P 2 := by
  have j:=jumps3 i h
  apply add_jump j
  intro x u
  have c : x=1+9*(x/9) ∨ x=2+9*(x/9) ∨ x=4+9*(x/9) ∨
      x=5+9*(x/9) ∨ x=7+9*(x/9) ∨ x=8+9*(x/9) := by omega
  rcases c with e|e|e|e|e|e
  · rw [e];exact low1 i j _
  · rw [e];exact low2 i j _
  · rw [e];exact low4 i j _
  · rw [e];exact low5 i j _
  · rw [e];exact low7 i j _
  · rw [e];exact low8 i j _

/- Descent with the two-trit jump. -/
theorem factor (n : ℕ) (a : 0< n) :
    ∃ k x : ℕ, 0< x ∧ x≤ n ∧ x%3≠0 ∧ n=3^k*x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases u : n%3=0
    · obtain ⟨k,x,p,l,c,h⟩:=ih (n/3) (by omega) (by omega)
      exact ⟨k+1,x,p,by omega,c,by rw [pow_succ',Nat.mul_assoc,←h];omega⟩
    exact ⟨0,n,a,le_rfl,u,by simp⟩

theorem descend (i : Inv P) (j : Jumps P 2) (b : P 1) (n : ℕ) (a : 0< n) : P n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have small (y : ℕ) (p : 0< y) (m : y< n) : P (1+9*y) := by
      obtain ⟨k,x,u,l,r,e⟩:=factor y p
      have w:=(j (2+k) (by omega) x r).mp (ih x (by omega) u)
      unfold F at w
      rw [pow_add 3 2,Nat.mul_assoc,←e] at w
      exact w
    by_cases z : n=1
    · exact z.symm ▸ b
    by_cases ev : n%2=0
    · have v:=(i.twice _).mpr (ih (n/2) (by omega) (by omega))
      rwa [show 2*(n/2)=n by omega] at v
    by_cases t : n%3=0
    · apply (i.odd _ (by omega)).mpr
      rw [show 3*n=9*(n/3) by omega]
      exact small _ (by omega) (by omega)
    by_cases v : n%3=2
    · have y:=ih ((2*n-1)/3) (by omega) (by omega)
      have w:=(i.odd _ (show ((2*n-1)/3)%2=1 by omega)).mp y
      rw [show 1+3*((2*n-1)/3)=2*n by omega] at w
      exact (i.twice _).mp w
    have c : n%9=1 ∨ n%9=4 ∨ n%9=7 := by omega
    rcases c with r|r|r
    · have w:=small (n/9) (by omega) (by omega)
      rwa [show 1+9*(n/9)=n by omega] at w
    · let t:=n/9
      have e : n=4+9*t := by dsimp [t];omega
      have w:=ih (3+8*t) (by omega) (by omega)
      have y:=(odd_step i (1+4*t)).mp (by rwa [show 1+2*(1+4*t)=3+8*t by omega])
      have u:=(odd_step i (2+6*t)).mp
        (by rwa [show 1+2*(2+6*t)=2+3*(1+4*t) by omega])
      rw [show 2+3*(2+6*t)=2*n by omega] at u
      exact (i.twice _).mp u
    have w:=small ((4*n-1)/9) (by omega) (by omega)
    rw [show 1+9*((4*n-1)/9)=2*(2*n) by omega] at w
    exact (i.twice _).mp ((i.twice _).mp w)

def Trip (P : ℕ → Prop) := ∀ t : ℕ, t%2=1 → P (3^15*t) → P (3^14*t)

theorem tripling (i : Inv P) : Trip P ↔ Down P true 15 := by
  have e (x : ℕ) (o : x%2=1) : P (3^14*x) ↔ F P 15 x := by
    have v:=i.odd (3^14*x) (by rw [Nat.mul_mod,odd_power,o])
    rw [show 3*(3^14*x)=3^15*x by ring] at v
    exact v
  have a (x : ℕ) (o : x%2=1) : P (3^15*x) ↔ F P 15 (3*x) := by
    rw [show 3^15*x=3^14*(3*x) by ring]
    exact e _ (by omega)
  constructor
  · intro h t d w
    have o:=d rfl
    exact (e t o).mp (h t o ((a t o).mpr w))
  exact fun h t o w => (e t o).mpr (h t (fun _ => o) ((a t o).mp w))

theorem constant (i : Inv P) (h : Trip P) (n : ℕ) (a : 0< n) : P n ↔ P 1 := by
  have j:=jumps2 i ((tripling i).mp h)
  exact ⟨fun w => Classical.byContradiction fun f =>
    descend (inv_neg i) (neg_jumps j) f n a w,fun b => descend i j b n a⟩

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Trip Reach := by
  constructor
  · intro c t o _
    apply collatz_of_open_steps c.1 c.2
    omega
  intro h
  apply open_steps_of_collatz
  exact fun n a => (constant invariant h n a).mpr ⟨0,rfl⟩

theorem reverse_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ t : ℕ, t%2=1 → Reach (3^14*t) → Reach (3^15*t) := by
  constructor
  · intro c t o _
    apply collatz_of_open_steps c.1 c.2
    omega
  intro h
  have d : Trip (fun n => ¬Reach n):=fun x o f z => f (h x o z)
  apply open_steps_of_collatz
  intro n a
  exact Classical.byContradiction fun f =>
    (constant (inv_neg invariant) d n a).mp f ⟨0,rfl⟩

/- Two equivalent one-residue formulations, each with just one implication. -/
def Adjacent (P : ℕ → Prop) :=
  ∀ t : ℕ, t%2=1 → P (5758309377+2^58*t) → P (5758309376+2^58*t)

def Dyadic (P : ℕ → Prop) :=
  ∀ t : ℕ, t%2=1 → P (3*(175729+2^43*t)) → P (175729+2^43*t)

theorem pair_iff (i : Inv P) (o : x%2=1) (j : ℕ) :
    P (3^j*x) ↔ P (1+3^(j+1)*x) := by
  rw [pow_succ',Nat.mul_assoc]
  exact i.odd _ (by rw [Nat.mul_mod,odd_power,o])

theorem adjacent_iff (i : Inv P) : Adjacent P ↔ Trip P := by
  have low (t : ℕ) (o : t%2=1) : P (5758309376+2^58*t) ↔ P (3^14*t) := by
    apply Iff.trans _ (pair_iff i o 14).symm
    exact contact (f:=⟨5758309376,2^58⟩) (g:=⟨1,3^15⟩) (a:=58) (b:=0)
      i (by decide +kernel) t
  have high (t : ℕ) (o : t%2=1) : P (5758309377+2^58*t) ↔ P (3^15*t) := by
    apply Iff.trans _ (pair_iff i o 15).symm
    exact contact (f:=⟨5758309377,2^58⟩) (g:=⟨1,3^16⟩) (a:=58) (b:=0)
      i (by decide +kernel) t
  exact ⟨fun h t o z => (low t o).mp (h t o ((high t o).mpr z)),
    fun h t o z => (low t o).mpr (h t o ((high t o).mp z))⟩

theorem dyadic_iff (i : Inv P) : Dyadic P ↔ Trip P := by
  have low (t : ℕ) (o : t%2=1) : P (175729+2^43*t) ↔ P (3^14*t) := by
    apply Iff.trans _ (pair_iff i o 14).symm
    exact contact (f:=⟨175729,2^43⟩) (g:=⟨1,3^15⟩) (a:=43) (b:=0)
      i (by decide +kernel) t
  have high (t : ℕ) (o : t%2=1) : P (3*(175729+2^43*t)) ↔ P (3^15*t) := by
    rw [Nat.mul_add,←Nat.mul_assoc 3 (2^43)]
    apply Iff.trans _ (pair_iff i o 15).symm
    exact contact (f:=⟨527187,3*2^43⟩) (g:=⟨1,3^16⟩) (a:=43) (b:=0)
      i (by decide +kernel) t
  exact ⟨fun h t o z => (low t o).mp (h t o ((high t o).mpr z)),
    fun h t o z => (low t o).mpr (h t o ((high t o).mp z))⟩

theorem adjacent_steps :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Adjacent Reach :=
  open_steps_iff.trans (adjacent_iff invariant).symm

theorem dyadic_steps :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Dyadic Reach :=
  open_steps_iff.trans (dyadic_iff invariant).symm

#print axioms inv_neg
#print axioms advance
#print axioms invariant
#print axioms doubles
#print axioms odd_step
#print axioms exchange
#print axioms pairs
#print axioms step_ok
#print axioms run_ok
#print axioms contact
#print axioms binomial
#print axioms rotate
#print axioms two_unit
#print axioms align
#print axioms residue
#print axioms six
#print axioms thirteen
#print axioms odd_power
#print axioms dom
#print axioms above
#print axioms lower
#print axioms lifted
#print axioms rights
#print axioms free
#print axioms neg_jumps
#print axioms edge
#print axioms path
#print axioms walk
#print axioms scale
#print axioms dbl
#print axioms four
#print axioms rise
#print axioms one_bit
#print axioms add_jump
#print axioms step_trit
#print axioms step_bit
#print axioms fixed17
#print axioms restore
#print axioms fixed16
#print axioms jumps16
#print axioms lower15
#print axioms lower14
#print axioms lower13
#print axioms lower12
#print axioms lower11
#print axioms lower10
#print axioms lower9
#print axioms lower8
#print axioms lower7
#print axioms lower6
#print axioms lower5
#print axioms lower4
#print axioms lower3
#print axioms jumps3
#print axioms jumps2
#print axioms factor
#print axioms descend
#print axioms tripling
#print axioms constant
#print axioms open_steps_iff
#print axioms reverse_iff
#print axioms pair_iff
#print axioms adjacent_iff
#print axioms dyadic_iff
#print axioms adjacent_steps
#print axioms dyadic_steps
end CollatzConjecture.SignedPower
