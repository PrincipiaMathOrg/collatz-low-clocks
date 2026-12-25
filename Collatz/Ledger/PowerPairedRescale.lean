import Collatz.Ledger.PowerPairedMoving

/-!
# Earlier arrival by rescaling a signed centre

Match two signed paths, saving d clocks at each side and the
same number k of odd turns. There is no order constraint on the
size of the receiver. In particular using the same centre when
both paths return with the same period can grow the receiver.
-/
namespace CollatzConjecture.PowerPairedClock
open PowerSignedEntry (atTime odds lift clock count Cycle)
set_option maxHeartbeats 5000000
set_option maxRecDepth 64000
variable {A B C D H d k w t v x y h i r : ℕ}

structure Alignment (A B H d k : ℕ) : Prop where
  target : atTime (H+d) A = atTime H B
  extra : odds (H+d) A = odds H B + k

theorem Alignment.extend (g : Alignment A B H d k) (j : ℕ) :
    Alignment A B (H+j) d k := by
  constructor
  · rw [show H+j+d=H+d+j by omega,clock,clock H j,g.target]
  rw [show H+j+d=H+d+j by omega,count,count H j,g.target,g.extra]
  omega

theorem Alignment.loop (e : atTime H A=r) (s : atTime d r=r) (b : odds d r=k) :
    Alignment A A H d k :=
  ⟨by rw [clock,e,s], by rw [count,e,b]⟩

theorem Alignment.cycle (e : atTime H A=r) (l : Cycle r d k) :
    Alignment A A H d k :=
  Alignment.loop e (PowerSignedEntry.loop l).1 (PowerSignedEntry.loop l).2

def Clear (B H k w : ℕ) := atTime H B + 2 < 3^(odds H B+k)*w

theorem Alignment.ahead (g : Alignment A B H d k) (pos : 0<d)
    (t₀ : t+A=2^(H+d)*w) (v₀ : v+B=2^H*(3^k*w)) (p : Clear B H k w) : Ahead t v := by
  have a:=lift t₀
  have b:=lift v₀
  rw [g.target,g.extra] at a
  rw [←mul_assoc,←pow_add] at b
  unfold Clear at p
  exact ⟨H+d,H,by omega,by omega,by omega⟩

theorem Least.rescale (L : Least t x y h) (pos : 0<d) (A₀ : 0<A) (B₀ : 0<B)
    (g : Alignment A B H d k) (f : Alignment (9*A-2) (9*B-2) H d k)
    (s : t+A=2^(H+d)*w) (l : B<2^H*(3^k*w)) (p : Clear B H k w)
    (q : Clear (9*B-2) H k (9*w)) : False := by
  let v:=2^H*(3^k*w)-B
  have b : v+B=2^H*(3^k*w) := by unfold v;omega
  have u : 9*t+2+(9*A-2)=2^(H+d)*(9*w) := by
    rw [mul_left_comm (2^(H+d)),←s]
    omega
  have z : 9*v+2+(9*B-2)=2^H*(3^k*(9*w)) := by
    rw [mul_left_comm (3^k),mul_left_comm (2^H),←b]
    omega
  exact L.either (by omega : 0<v) (.inl ⟨rfl,rfl⟩) (g.ahead pos s b p) (f.ahead pos u z q)

/-- The two entry times are independent. No assumption about general
behaviour on negative integers is needed. -/
theorem Least.cycles (L : Least t x y h) (A₀ : 0<A)
    (a : atTime i A=r) (b : atTime C (9*A-2)=D)
    (cp : Cycle r d k) (cq : Cycle D d k) (c : i≤H) (e : C≤H)
    (s : t+A=2^(H+d)*w) (l : A<2^H*(3^k*w)) (p : Clear A H k w)
    (q : Clear (9*A-2) H k (9*w)) : False := by
  have x₀:=(Alignment.cycle a cp).extend (H-i)
  have y₀:=(Alignment.cycle b cq).extend (H-C)
  rw [show i+(H-i)=H by omega] at x₀
  rw [show C+(H-C)=H by omega] at y₀
  have u : 0<d := by unfold PowerSignedEntry.Cycle at cp;omega
  exact L.rescale u A₀ A₀ x₀ y₀ s l p q

/-- In particular t=2u with 16 dividing u+1. The receiver is 3u+1. -/
theorem Least.two (L : Least t x y h) (s : t+2=32*w) : False := by
  have a : Alignment 2 2 4 1 1 := ⟨by decide,by decide⟩
  have b : Alignment (9*2-2) (9*2-2) 4 1 1 := ⟨by decide,by decide⟩
  apply L.rescale (by decide : 0<1) (by decide) (by decide) a b (w:=w) s
  · norm_num;omega
  · change 1+2<81*w
    omega
  change 1+2<3*(9*w)
  omega

/-- A smaller receiver t/4 on the five-halving family at −32. -/
theorem Least.thirty_two (L : Least t x y h) (s : t+32=1024*w) : False := by
  have a : Alignment 32 8 8 2 0 := ⟨by decide +kernel,by decide +kernel⟩
  have b : Alignment (9*32-2) (9*8-2) 8 2 0 := ⟨by decide +kernel,by decide +kernel⟩
  apply L.rescale (by decide : 0<2) (by decide) (by decide) a b (w:=w) s
  · norm_num;omega
  · change 1+2<243*w
    omega
  change 7+2<27*(9*w)
  omega

#print axioms Alignment.extend
#print axioms Alignment.loop
#print axioms Alignment.cycle
#print axioms Alignment.ahead
#print axioms Least.rescale
#print axioms Least.cycles
#print axioms Least.two
#print axioms Least.thirty_two
end CollatzConjecture.PowerPairedClock
