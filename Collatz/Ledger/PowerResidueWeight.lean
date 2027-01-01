import Collatz.Ledger.PowerResidueMove

/-!
# A checker for local integer prices

For each input residue, the chosen move may have several output
residues. Test them all. Both the intercept at the first input
above one and the incremental cost are checked. The checker uses
no orbit bound, floating point estimate or optimization hypothesis.
-/
namespace CollatzConjecture.PowerResidueWeight
open PowerResidueMove (Move Form Eqn read form guard lift_guard)
set_option maxHeartbeats 6500000
set_option maxRecDepth 65000

abbrev Table := ℕ → ℕ

def allBelow (p : ℕ → Bool) : ℕ → Bool
 | 0 => true
 | k+1 => p k && allBelow p k

theorem checked {p : ℕ → Bool} {k : ℕ} (g : allBelow p k=true) :
    ∀ r, r<k → p r=true := by
  induction k with
  | zero => intro r h; omega
  | succ k ih =>
    rw [allBelow,Bool.and_eq_true] at g
    intro r h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with a|a
    · exact a.symm ▸ g.1
    exact ih g.2 r a

def weight (A : Table) (L x : ℕ) := A (x%L)/8+1
def price (A : Table) (L x : ℕ) := weight A L x*x
def base (L r : ℕ) := if r≤1 then r+L else r

def localTest (A : Table) (L W q r : ℕ) : Bool :=
  let m:=read (A r%8)
  let f:=form q m
  let x:=base L r
  let y:=(f.a*x+f.add-f.sub)/f.k
  let h:=L*f.a/f.k
  let w:=A r/8+1
  guard r m && decide (w≤W ∧ 0<f.k ∧ 0<y ∧ Eqn f x y ∧ f.k*h=L*f.a) &&
    allBelow (fun j =>
      let v:=weight A L (y+h*j)
      decide (v*y<w*x ∧ v*h≤w*L)) f.k

def Good (A : Table) (L W q : ℕ) :=
  0<L ∧ 18∣L ∧ ∀ r, r<L → localTest A L W q r=true

def block (A : Table) (L W q start len : ℕ) : Bool :=
  allBelow (fun j => localTest A L W q (start+j)) len

def Part (A : Table) (L W q start len : ℕ) :=
  ∀ j, j<len → localTest A L W q (start+j)=true

variable {A : Table} {L W q r start len a b k x y h : ℕ}

theorem part (p : block A L W q start len=true) : Part A L W q start len :=
  checked p

theorem join (p : Part A L W q start a) (g : Part A L W q (start+a) b) :
    Part A L W q start (a+b) := by
  intro j l
  by_cases t : j<a
  · exact p j t
  simpa only [show start+a+(j-a)=start+j by omega] using g (j-a) (by omega)

theorem finish (p : 0<L) (u : 18∣L) (g : Part A L W q 0 L) :
    Good A L W q :=
  ⟨p,u,fun r h => by simpa only [zero_add] using g r h⟩

theorem minimum (_p : 0<L) (a : 1<x) :
    ∃ t, x=base L (x%L)+L*t := by
  have z:=Nat.mod_add_div x L
  unfold base
  split
  · have b : 0<x/L := by
      by_contra! e
      rw [Nat.eq_zero_of_le_zero e,mul_zero] at z
      omega
    obtain ⟨j,e⟩:=Nat.exists_eq_succ_of_ne_zero b.ne'
    rw [e,Nat.mul_succ] at z
    exact ⟨j,by omega⟩
  exact ⟨x/L,z.symm⟩

theorem same (A : Table) (y t : ℕ) (eq : k*h=L*a) :
    weight A L (y+h*t) = weight A L (y+h*(t%k)) := by
  have e : y+h*t=y+h*(t%k)+L*(a*(t/k)) := by
    calc
      _ = y+h*(t%k+k*(t/k)) := by rw [Nat.mod_add_div]
      _ = y+h*(t%k)+k*h*(t/k) := by ring
      _ = _ := by rw [eq,mul_assoc]
  unfold weight
  rw [e,Nat.add_mul_mod_self_left]

theorem extend {f : Form} (e : Eqn f x y) (u : f.k*h=L*f.a) (t : ℕ) :
    Eqn f (x+L*t) (y+h*t) := by
  unfold Eqn at *
  calc
    _ = f.k*y+f.sub+f.k*h*t := by ring
    _ = _ := by rw [e,u];ring

theorem less {w : ℕ} (p : w*y < W*x) (u : w*h ≤ W*L) (t : ℕ) :
    w*(y+h*t)<W*(x+L*t) := by
  rw [mul_add,mul_add,←mul_assoc w,←mul_assoc W]
  exact Nat.add_lt_add_of_lt_of_le p (Nat.mul_le_mul_right t u)

theorem Good.move (g : Good A L W q) (p : 1<x) :
    weight A L x≤W ∧
    ∃ (m : Move) (y : ℕ), guard x m=true ∧ Eqn (form q m) x y ∧
      0<y ∧ price A L y < price A L x := by
  have c:=g.2.2 (x%L) (Nat.mod_lt x g.1)
  unfold localTest at c
  simp only [Bool.and_eq_true,decide_eq_true_eq] at c
  obtain ⟨⟨ok,w,kpos,yp,e,inc⟩,test⟩:=c
  obtain ⟨t,d⟩:=minimum g.1 p
  let m:=read (A (x%L)%8)
  let f:=form q m
  let y:=(f.a*base L (x%L)+f.add-f.sub)/f.k
  let h:=L*f.a/f.k
  refine ⟨w,m,y+h*t,lift_guard g.2.1 ok,?_,by change 0<y at yp;omega,?_⟩
  · have z:=extend e inc t
    rw [←d] at z
    exact z
  have b:=checked test (t%f.k) (Nat.mod_lt _ kpos)
  change decide (weight A L (y+h*(t%f.k))*y < weight A L x*base L (x%L) ∧
    weight A L (y+h*(t%f.k))*h ≤ weight A L x*L)=true at b
  have v:=of_decide_eq_true b
  have l:=less v.1 v.2 t
  rw [←d,←same A y t (show f.k*h=L*f.a from inc)] at l
  exact l

theorem Good.bound (g : Good A L W q) (x : ℕ) : weight A L x ≤ W := by
  have c:=g.2.2 (x%L) (Nat.mod_lt x g.1)
  unfold localTest at c
  simp only [Bool.and_eq_true,decide_eq_true_eq] at c
  exact c.1.2.1

theorem self_le (A : Table) (L x : ℕ) : x ≤ price A L x :=
  Nat.le_mul_of_pos_left x (Nat.succ_pos _)

#print axioms checked
#print axioms part
#print axioms join
#print axioms finish
#print axioms minimum
#print axioms same
#print axioms extend
#print axioms less
#print axioms Good.move
#print axioms Good.bound
#print axioms self_le
end CollatzConjecture.PowerResidueWeight
