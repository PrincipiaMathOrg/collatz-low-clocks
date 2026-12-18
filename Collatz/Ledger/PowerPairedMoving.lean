import Collatz.Ledger.PowerPairedPhase

/-!
# A moving exit at the signed centre −7

Consume every factor of two in Z+7. The two paths starting
at Z+2 and Z−7 differ by exactly one odd step after the first
turn, and use the same negative magnitude thereafter.
-/
namespace CollatzConjecture.PowerPairedClock
open PowerSignedEntry (atTime odds lift count clock)
set_option maxHeartbeats 5400000
set_option maxRecDepth 65000
variable {u x y z a c k w d j h : ℕ}

theorem Sync.prefix (g : Sync (shortcutStep^[k] x) (shortcutStep^[k] y)) :
    Sync x y := by
  obtain ⟨b,r,e⟩:=g
  refine ⟨b+k,?_,?_⟩
  · rwa [Function.iterate_add_apply,Function.iterate_add_apply shortcutStep b k y]
  rwa [Function.iterate_add_apply]

/-- More generally, a can be any length after the first split. -/
theorem moving (p : 7 ≤ z) (e : z+7=2^(a+1)*d)
    (r : w=3^(odds a 7)*d) (q : c=atTime a 7)
    (g : Sync (3*w-c) (w-c)) : Sync (z+2) (z-7) := by
  rw [pow_succ',mul_assoc] at e
  have l : shortcutStep (z+2)+7=2^a*(3*d) := by
    rw [mul_left_comm (2^a),odd (x:=z+2) (y:=(3*(z+2)+1)/2) (by omega) (by omega)]
    omega
  have m : shortcutStep (z-7)+7=2^a*d := by
    rw [even (x:=z-7) (y:=(z-7)/2) (by omega)]
    omega
  have f:=lift l
  have s:=lift m
  rw [mul_left_comm,←r,←q] at f
  rw [←r,←q] at s
  apply Sync.left (a:=z+2) (b:=z-7) _ rfl rfl
  apply Sync.prefix (k:=a)
  rwa [show shortcutStep^[a] (shortcutStep (z+2))=3*w-c by omega,
    show shortcutStep^[a] (shortcutStep (z-7))=w-c by omega]

def Exit (c w : ℕ) : Prop :=
  (c=5 ∧ w%64=15) ∨ (c=7 ∧ w%64=59) ∨ (c=10 ∧ w%256=79)

theorem Exit.sync (g : Exit c w) (l : w ≠ 15) : Sync (3*w-c) (w-c) := by
  rcases g with ⟨rfl,f⟩|⟨rfl,f⟩|⟨rfl,f⟩
  · obtain ⟨i,rfl⟩ : ∃ i, w=64*i+15 := ⟨w/64,by omega⟩
    refine ⟨6,?_⟩
    rw [show 3*(64*i+15)-5=40+2^6*(3*i) by omega,
      show 64*i+15-5=10+2^6*i by omega,
      shortcutIterate_add_pow,shortcutIterate_add_pow,
      show shortcutStep^[6] 40=2 by decide,show shortcutStep^[6] 10=2 by decide,
      show shortcutSlope 6 40=3 by decide,show shortcutSlope 6 10=9 by decide]
    omega
  · obtain ⟨i,rfl⟩ : ∃ i, w=64*i+59 := ⟨w/64,by omega⟩
    refine ⟨6,?_⟩
    rw [show 3*(64*i+59)-7=170+2^6*(3*i) by omega,
      show 64*i+59-7=52+2^6*i by omega,
      shortcutIterate_add_pow,shortcutIterate_add_pow,
      show shortcutStep^[6] 170=8 by decide,show shortcutStep^[6] 52=8 by decide,
      show shortcutSlope 6 170=3 by decide,show shortcutSlope 6 52=9 by decide]
    omega
  obtain ⟨i,rfl⟩ : ∃ i, w=256*i+79 := ⟨w/256,by omega⟩
  refine ⟨8,?_⟩
  rw [show 3*(256*i+79)-10=227+2^8*(3*i) by omega,
    show 256*i+79-10=69+2^8*i by omega,
    shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[8] 227=8 by decide,show shortcutStep^[8] 69=8 by decide,
    show shortcutSlope 8 227=9 by decide,show shortcutSlope 8 69=27 by decide]
  omega

theorem large_exit (p : 120 ≤ z) (e : z+7=2^(a+1)*d)
    (r : w=3^(odds a 7)*d) : w ≠ 15 := by
  intro h
  by_cases s : 3 ≤ a
  · obtain ⟨f,rfl⟩ : ∃ f, a=3+f := ⟨a-3,by omega⟩
    rw [count,show odds 3 7=2 by decide,pow_add,mul_assoc] at r
    omega
  have u : d ≤ 15 := by
    have q : 0 < 3^(odds a 7) := by positivity
    have t:=Nat.le_mul_of_pos_left d q
    omega
  have g:=Nat.mul_le_mul (Nat.pow_le_pow_right (show 0<(2:ℕ) by omega)
    (show a+1 ≤ 3 by omega)) u
  omega

theorem Least.moving_exit (L : Least (2^(2*j)*u) x y h) (q : u%3 ≠ 0) (p : 40 ≤ j)
    (e : 9*(3^j*u)+7=2^(a+1)*d)
    (g : Exit (atTime a 7) (3^(odds a 7)*d)) : False := by
  have lo : 120 ≤ 9*(3^j*u) := by
    have q₁ : 3^3≤(3:ℕ)^j:=Nat.pow_le_pow_right (by omega) (by omega)
    have q₂ := Nat.le_mul_of_pos_right (3^j) (show 0 < u by omega)
    omega
  exact L.seven q p (moving (by omega) e rfl rfl (g.sync (large_exit lo e rfl)))

#print axioms Sync.prefix
#print axioms moving
#print axioms Exit.sync
#print axioms large_exit
#print axioms Least.moving_exit
end CollatzConjecture.PowerPairedClock
