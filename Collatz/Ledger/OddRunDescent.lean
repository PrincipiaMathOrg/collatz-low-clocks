import Collatz.Ledger.OddBlockDescent

/-!
# Unboundedness descent for arbitrarily long odd runs

For each r ≥ 1 with 3^r - 2^r dividing m+5, a least unbounded start m
cannot have an infinite itinerary of blocks 12 and 1^(r+1)2.
-/

namespace CollatzConjecture.OddBlockDescent
namespace Runs

variable {r h k D d x y u v z w : ℕ}

/-- Exact positive odd steps of exponent one. -/
def Ones (r x y : ℕ) : Prop :=
  x % 2 = 1 ∧ 2^r * (y+1) = 3^r * (x+1) ∧ y % 2 = 1

theorem ones_succ : Ones (r+1) x y ↔ ∃ z, One x z ∧ Ones r z y := by
  constructor
  · rintro ⟨a,b,c⟩
    let z := (3*x+1)/2
    have l : 2*z = 3*x+1 := by unfold z; omega
    have q : 2^r*(y+1) = 3^r*(z+1) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0<2 by decide)
      rw [pow_succ, pow_succ] at b
      calc
        2*(2^r*(y+1)) = 2^r*2*(y+1) := by ring
        _ = 3^r*2*(z+1) := by
          rw [b, mul_assoc, mul_assoc]
          exact congrArg (3^r * ·) (by omega)
        _ = 2*(3^r*(z+1)) := by ring
    have p := (by decide : Nat.Coprime 2 3).pow_right r
    have e : 2 ∣ z+1 := p.dvd_of_dvd_mul_left (q ▸ (show 2 ∣ 2^r*(y+1) from
      dvd_mul_of_dvd_right (by omega) _))
    have j : z % 2 = 1 := by omega
    exact ⟨z, ⟨a,l,j⟩, j,q,c⟩
  · rintro ⟨z,⟨a,l,j⟩,_,q,c⟩
    refine ⟨a,?_,c⟩
    rw [pow_succ, pow_succ]
    calc
      2^r*2*(y+1) = 2*(2^r*(y+1)) := by ring
      _ = 3^r*(2*(z+1)) := by rw [q]; ring
      _ = 3^r*3*(x+1) := by rw [mul_assoc (3^r) 3]; exact congrArg (3^r * ·) (by omega)

theorem Ones.grow (a : Ones r x y) : x ≤ y ∧ Reaches x y := by
  induction r generalizing x with
  | zero =>
    have b := a.2.1
    simp only [pow_zero, one_mul, Nat.add_right_cancel_iff] at b
    exact ⟨b.ge, 0, b.symm⟩
  | succ r ih =>
    obtain ⟨t,g,q⟩ := ones_succ.mp a
    have u := g.2.1
    obtain ⟨b,c⟩ := ih q
    exact ⟨by omega, g.reaches.trans c⟩

def Long (r x y : ℕ) : Prop := ∃ t, Ones (r+1) x t ∧ Two t y
def Move (r x y : ℕ) : Prop := A x y ∨ Long r x y
def Path (r m : ℕ) : Prop := ∃ x : ℕ → ℕ, x 0 = m ∧ ∀ i, Move r (x i) (x (i+1))

theorem Move.starts (g : Move r x y) : x % 4 = 3 := by
  rcases g with ⟨_,⟨_,a,b⟩,_⟩|⟨_,c,_⟩
  · omega
  · obtain ⟨_,⟨_,a,b⟩,_⟩ := ones_succ.mp c
    omega

structure Params (r h k D d : ℕ) : Prop where
  ph : h = 2^r
  pk : k = 3^r
  gap : D+h = k
  scale : d+k = 16*D
  odd : Odd D
  big : 3 ≤ k
  low : 13 ≤ d
  pos : 0 < D

theorem params (g : 1 ≤ r) :
    Params r (2^r) (3^r) (3^r-2^r) (16*(3^r-2^r)-3^r) := by
  obtain ⟨j, rfl⟩ : ∃ j, r=j+1 := ⟨r-1, by omega⟩
  have p : 2^j ≤ (3:ℕ)^j := Nat.pow_le_pow_left (by decide) _
  have s : 0 < (2:ℕ)^j := by positivity
  have o : Odd ((3:ℕ)^j) := (by decide : Odd (3:ℕ)).pow
  obtain ⟨t,a⟩ := o
  refine ⟨rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [pow_succ]
  all_goals first | omega | (rw [Nat.odd_iff]; omega)

variable (p : Params r h k D d)
include p

theorem long_eq (a : Long r x y) : 8*h*(y+5)+36*D = 9*k*(x+5) := by
  obtain ⟨t,⟨_,b,_⟩,⟨_,c,_⟩⟩ := a
  rw [pow_succ, pow_succ, ← p.ph, ← p.pk] at b
  have e : 4*(y+5)=3*(t+1)+18 := by omega
  calc
    _ = 2*h*(4*(y+5))+36*D := by ring
    _ = 3*(h*2*(t+1))+36*(D+h) := by rw [e]; ring
    _ = _ := by rw [b,p.gap]; ring

def coord (D x : ℕ) := (x+5)/(4*D)

theorem coordinate (f : D ∣ x+5) (s : x%4=3) :
    x+5=4*D*coord D x := by
  have a : Nat.Coprime 4 D := (Nat.coprime_two_left.mpr p.odd).pow_left 2
  have b : 4*D ∣ x+5 := a.mul_dvd_of_dvd_of_dvd (by omega) f
  exact (Nat.mul_div_cancel' b).symm

theorem invariant (f : D ∣ x+5) (g : Move r x y) : D ∣ y+5 := by
  have a : Nat.Coprime D 2 := (Nat.coprime_two_left.mpr p.odd).symm
  rcases g with g|g
  · obtain ⟨_,e,_⟩ := A.iff_eq.mp g
    apply (show Nat.Coprime D 8 from a.pow_right 3).dvd_of_dvd_mul_left
    rw [show 8*(y+5) = 9*(x+5) by omega]
    exact dvd_mul_of_dvd_right f _
  · have q : Nat.Coprime D (8*h) := by
      rw [p.ph, show 8*2^r = 2^(r+3) by ring]
      exact a.pow_right _
    apply q.dvd_of_dvd_mul_left
    have e := long_eq p g
    have b : D ∣ 8*h*(y+5)+36*D := by rw [e]; exact dvd_mul_of_dvd_right f _
    exact (Nat.dvd_add_iff_left (dvd_mul_left D 36)).mpr b

def Update (h k u v : ℕ) : Prop := 8*v = 9*u ∨ 8*h*v+9 = 9*k*u

theorem update (a : x+5=4*D*u) (b : y+5=4*D*v) (g : Move r x y) :
    Update h k u v := by
  have j : 0<4*D := Nat.mul_pos (by decide) p.pos
  rcases g with g|g
  · left
    obtain ⟨_,e,_⟩ := A.iff_eq.mp g
    apply Nat.eq_of_mul_eq_mul_left j
    calc
      _ = 8*(4*D*v) := by ring
      _ = 9*(4*D*u) := by rw [← b, ← a]; omega
      _ = _ := by ring
  · right
    have e := long_eq p g
    rw [a,b] at e
    apply Nat.eq_of_mul_eq_mul_left j
    calc
      _ = 8*h*(4*D*v)+36*D := by ring
      _ = 9*k*(4*D*u) := e
      _ = _ := by ring

def liftOdd (d v : ℕ) := 2*d*(v/9)-5
def Link (d v w : ℕ) : Prop := w%2=1 ∧ 9*(w+5)=2*d*v

theorem link (g : Update h k u v) (a : 0<v) : Link d v (liftOdd d v) := by
  have c : 9 ∣ v := by
    rcases g with g|g
    · omega
    · have e : Nat.Coprime 9 (8*h) := by
        rw [p.ph, show 8*2^r = 2^(r+3) by ring]
        exact (by decide : Nat.Coprime 9 2).pow_right _
      apply e.dvd_of_dvd_mul_left
      exact (Nat.dvd_add_iff_left (dvd_refl 9)).mpr (by rw [g]; exact ⟨k*u,by ring⟩)
  obtain ⟨b,rfl⟩ := c
  have j : 13 ≤ d*b := by
    have j : 0<b := by omega
    exact le_trans p.low (Nat.le_mul_of_pos_right _ j)
  unfold Link liftOdd
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 9), mul_assoc 2 d b, mul_left_comm (2*d) 9 b,
    mul_assoc 2 d b]
  omega

/-- Enter the companion block at W itself for A and after its first two odds otherwise. -/
theorem match_move (g : Update h k u v) (b : Link d v w) :
    4*(w+5)=d*u ∨ ∃ z, 4*(z+1)+15=d*u ∧ Ones r z w := by
  obtain ⟨a,b⟩ := b
  rcases g with g|g
  · left
    have e : 8*(9*(w+5))=2*d*(9*u) := by rw [b,←g]; ring
    rw [show 2*d*(9*u)=18*(d*u) by ring] at e
    omega
  right
  have f : 4*h*(w+1)+15*k=k*(d*u) := by
    have size : d+16*h=15*k := by have := p.gap; have := p.scale; omega
    apply Nat.eq_of_mul_eq_mul_left (show 0<18 by decide)
    calc
      _ = 8*h*(9*(w+5))+18*d := by
        rw [show 18*(4*h*(w+1)+15*k)=8*h*(9*(w+1))+18*(15*k) by ring,←size]
        ring
      _ = 2*d*(8*h*v+9) := by rw [b]; ring
      _ = _ := by rw [g]; ring
  have hp : 0<h := by rw [p.ph]; positivity
  have t : 15 < d*u := by
    apply Nat.lt_of_mul_lt_mul_left (a:=k)
    have : 0<4*h*(w+1) := by positivity
    omega
  have e : 4*h*(w+1) = k*(d*u-15) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have dk : Nat.Coprime 8 k := by rw [p.pk]; exact (by decide : Nat.Coprime 8 3).pow_right _
  have db : 8 ∣ d*u-15 := by
    apply dk.dvd_of_dvd_mul_left
    rw [←e]
    have hn : 2 ∣ w+1 := by omega
    obtain ⟨q,hq⟩ := hn
    exact ⟨h*q,by rw [hq]; ring⟩
  obtain ⟨q,hq⟩ := db
  let z := 2*q-1
  have ez : d*u-15=4*(z+1) := by unfold z; omega
  refine ⟨z,by omega,by unfold z; omega,?_,a⟩
  rw [←p.ph, ←p.pk]
  apply Nat.eq_of_mul_eq_mul_left (show 0<4 by decide)
  rw [ez] at e
  calc
    _ = 4*h*(w+1) := by ring
    _ = k*(4*(z+1)) := e
    _ = _ := by ring

theorem first (a : x+5=4*D*u) (g : Update h k u v) (b : Link d v w) :
    ∃ z, 0<z ∧ z<x ∧ Reaches z w := by
  have t : 0<u := by
    by_contra! e
    rw [show u=0 by omega,mul_zero] at a
    omega
  have kp : 3 ≤ k*u := le_trans p.big (Nat.le_mul_of_pos_right _ t)
  have h : d*u+k*u=4*(x+5) := by rw [← Nat.add_mul,p.scale,a];ring
  rcases match_move p g b with e|⟨z,e,l⟩
  · have o := b.1
    exact ⟨w,by omega,by omega,0,rfl⟩
  · have o := l.1
    exact ⟨z,by omega,by omega,l.grow.2⟩

theorem next (a : Link d u y) (g : Update h k u v) (b : Link d v w) :
    y<w ∧ Reaches y w := by
  obtain ⟨o,f⟩ := a
  rw [mul_assoc 2 d u] at f
  rcases match_move p g b with e|⟨z,e,l⟩
  · exact grows (.inl (A.iff_eq.mpr ⟨o,by omega,b.1⟩))
  · have r := l.1
    have s : 8*z=9*y+7 := by omega
    let i := (3*y+1)/4
    have g₀ : Two y i := by unfold Two i; omega
    have g₁ : One i z := by unfold One i; omega
    exact ⟨lt_of_lt_of_le (by omega : y<z) l.grow.1,
      g₀.reaches.trans (g₁.reaches.trans l.grow.2)⟩

theorem descend {m} (f : D ∣ m+5) (g : Path r m) :
    ∃ z, 0<z ∧ z < m ∧ ¬ HasBound z := by
  obtain ⟨x,rfl,a⟩ := g
  let u := fun i => coord D (x i)
  let y := fun i => liftOdd d (u i)
  have eq (i : ℕ) : x i+5=4*D*u i := by
    apply coordinate p _ (a i).starts
    induction i with
    | zero => exact f
    | succ j ih => exact invariant p ih (a j)
  have up (i : ℕ) := update p (eq i) (eq (i+1)) (a i)
  have pos (i : ℕ) : 0<u i := by
    have e := eq i
    by_contra! r
    rw [show u i=0 by omega,mul_zero] at e
    omega
  have ok (i : ℕ) : Link d (u (i+1)) (y (i+1)) := link p (up i) (pos _)
  obtain ⟨z,q,t,e⟩ := first p (eq 0) (up 0) (ok 0)
  exact ⟨z,q,t,unbounded_of_chain (y:=fun j => y (j+1)) e
    (fun j => next p (ok j) (up (j+1)) (ok (j+1)))⟩

omit p in
theorem smaller_unbounded {m} (gr : 1≤r) (f : (3^r-2^r) ∣ m+5) (g : Path r m) :
    ∃ z, 0<z ∧ z < m ∧ ¬ HasBound z :=
  descend (params gr) f g

omit p in
theorem must_exit {m} (below : ∀ z, 0 < z → z < m → HasBound z)
    (gr : 1≤r) (f : (3^r-2^r) ∣ m+5) : ¬ Path r m := by
  intro g
  obtain ⟨z,q,t,e⟩ := smaller_unbounded gr f g
  exact e (below z q t)

#print axioms ones_succ
#print axioms Ones.grow
#print axioms Move.starts
#print axioms params
#print axioms long_eq
#print axioms coordinate
#print axioms invariant
#print axioms update
#print axioms link
#print axioms match_move
#print axioms first
#print axioms next
#print axioms descend
#print axioms smaller_unbounded
#print axioms must_exit

end Runs
end CollatzConjecture.OddBlockDescent
