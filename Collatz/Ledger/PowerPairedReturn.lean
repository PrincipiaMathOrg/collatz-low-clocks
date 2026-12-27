import Collatz.Ledger.PowerPairedClock

/-!
# Positive-time returns and an increasing receiver

A least timed discrepancy cannot return to the comparison at two
independent positive times. A separate unbounded family can move
to a larger receiver, saving three steps at both arms.
-/
namespace CollatzConjecture.PowerPairedClock
open PowerSignedEntry (Cycle lift laps)
set_option maxHeartbeats 5200000
set_option maxRecDepth 65000
variable {t x y h a b v j k m w n p q z d u : ℕ}

theorem Least.short (L : Least t x y h) (pos : 0<v) (s : Side v a b)
    (r : 0<p) (e : shortcutStep^[p] x=a) : ReachesOne b := by
  by_cases c : p≤h
  · apply L.prior pos s
    refine ⟨h-p,by omega,?_⟩
    rw [←e,←Function.iterate_add_apply,show h-p+p=h by omega,L.hit]
  have l:=small (p-h)
  rw [show p=p-h+h by omega,Function.iterate_add_apply,L.hit] at e
  unfold Side at s
  have o : b=11 ∨ b=20 := by omega
  apply (reachesOne_iff_shortcut _).mpr
  rcases o with rfl|rfl
  · exact ⟨10,by decide +kernel⟩
  · exact ⟨6,by decide +kernel⟩

theorem Least.returned (L : Least t x y h) (pos : 0<v) (r : 0<p) (e : 0<q)
    (s : Side v (shortcutStep^[p] t) (shortcutStep^[q] (9*t+2))) : False := by
  rcases L.order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact L.failed ((PowerLeftRay.iterate stable q _).mpr (L.short pos s r rfl))
  · exact L.failed ((PowerLeftRay.iterate stable p _).mpr (L.short pos s.swap e rfl))

theorem minus (r : t+1=2^j*u) : shortcutStep^[j] t+1=3^j*u := by
  have e:=lift (m:=1) (a:=1*j) (w:=u) (n:=t) (by simpa using r)
  obtain ⟨a,b⟩:=laps (show Cycle 1 1 1 from .inl ⟨rfl,rfl,rfl⟩) j
  rw [a,b,one_mul] at e
  exact e

theorem even (e : x=2*y) : shortcutStep x=y := by
  rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff];omega)]
  omega

theorem odd (o : x%2=1) (e : 3*x+1=2*y) : shortcutStep x=y := by
  rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]
  omega

theorem fork (r : x+1=3*z) (s : y+1=z) (o : z%4=3) :
    shortcutStep^[2] x=shortcutStep^[2] y ∧ 4*shortcutStep^[2] x+1=3*z := by
  have a:=even (x:=x) (y:=x/2) (by omega)
  have b:=even (x:=x/2) (y:=x/4) (by omega)
  have c:=even (x:=y) (y:=y/2) (by omega)
  have e:=odd (x:=y/2) (y:=x/4) (by omega) (by omega)
  change shortcutStep (shortcutStep x) = shortcutStep (shortcutStep y) ∧
    4*shortcutStep (shortcutStep x)+1=3*z
  rw [a,b,c,e]
  omega

theorem right (s : t+1=8*d) (r : v+1=9*d) :
    shortcutStep^[3] (9*t+2)=9*v+2 := by
  change shortcutStep (shortcutStep (shortcutStep (9*t+2)))=9*v+2
  rw [odd (x:=9*t+2) (y:=108*d-10) (by omega) (by omega),
      even (x:=108*d-10) (y:=54*d-5) (by omega),odd (x:=54*d-5) (y:=9*v+2) (by omega) (by omega)]

/-- The receiver v exceeds t. The argument pays for both signs by time. -/
theorem grow (r : t+1=2^(j+3)*u) (s : v+1=9*(2^j*u)) (o : (3^(j+2)*u)%4=3) :
    t<v ∧ Ahead t v ∧ Ahead (9*t+2) (9*v+2) := by
  have a : t+1=8*(2^j*u) := r.trans (by ring)
  have b : v+1=2^j*(9*u) := s.trans (by ring)
  have c : 3^(j+3)*u=3*(3^(j+2)*u) := by ring
  have f : 3^j*(9*u)=3^(j+2)*u := by ring
  have e:=fork ((minus r).trans c) ((minus b).trans f) o
  refine ⟨by omega,⟨2+(j+3),2+j,by omega,?_⟩,⟨3,0,by decide,?_⟩⟩
  · rw [Function.iterate_add_apply,Function.iterate_add_apply shortcutStep 2 j v]
    have l : 3 ≤ 3^(j+2)*u := by omega
    have h : 9 ≤ 3^(j+2)*u := by
      have z : 3^(j+2)*u=9*(3^j*u) := by ring
      omega
    exact ⟨e.1,by omega⟩
  · rw [right a s,Function.iterate_zero_apply]
    omega

theorem Least.guard (L : Least t x y h) (r : t+1=2^(j+3)*u) :
    (3^(j+2)*u)%4 ≠ 3 := by
  intro o
  have p : 0<2^j*u := by
    have a : t+1=8*(2^j*u) := r.trans (by ring)
    omega
  obtain ⟨a,b,c⟩:=grow r (v:=9*(2^j*u)-1) (by omega) o
  exact L.either (by omega : 0<9*(2^j*u)-1) (.inl ⟨rfl,rfl⟩) b c

theorem Least.swap14 (i : ℕ) (L : Least (64*i+14) x y h) : False := by
  have h₁ : shortcutStep^[6] 14=20 := by decide +kernel
  have h₂ : shortcutSlope 6 14=81 := by decide +kernel
  have h₃ : shortcutStep^[6] 128=2 := by decide +kernel
  have h₄ : shortcutSlope 6 128=1 := by decide +kernel
  apply L.returned (v:=9*i+2) (p:=6) (q:=6) (by omega) (by decide) (by decide)
  right
  rw [show 9*(64*i+14)+2=128+2^6*(9*i) by ring,
      show 64*i+14=14+2^6*i by ring,shortcutIterate_add_pow,shortcutIterate_add_pow,h₁,h₂,h₃,h₄]
  omega

theorem Least.swap94 (i : ℕ) (L : Least (128*i+94) x y h) : False := by
  have h₁ : shortcutStep^[7] 94=182 := by decide +kernel
  have h₂ : shortcutSlope 7 94=243 := by decide +kernel
  have h₃ : shortcutStep^[7] 848=20 := by decide +kernel
  have h₄ : shortcutSlope 7 848=3 := by decide +kernel
  apply L.returned (v:=27*i+20) (p:=7) (q:=7) (by omega) (by decide) (by decide)
  right
  rw [show 9*(128*i+94)+2=848+2^7*(9*i) by ring,
      show 128*i+94=94+2^7*i by ring,shortcutIterate_add_pow,shortcutIterate_add_pow,h₁,h₂,h₃,h₄]
  omega

theorem Least.swap123 (i : ℕ) (L : Least (128*i+123) x y h) : False := by
  have h₁ : shortcutStep^[7] 123=236 := by decide +kernel
  have h₂ : shortcutSlope 7 123=243 := by decide +kernel
  have h₃ : shortcutStep^[7] 1109=26 := by decide +kernel
  have h₄ : shortcutSlope 7 1109=3 := by decide +kernel
  apply L.returned (v:=27*i+26) (p:=7) (q:=7) (by omega) (by decide) (by decide)
  right
  rw [show 9*(128*i+123)+2=1109+2^7*(9*i) by ring,
      show 128*i+123=123+2^7*i by ring,shortcutIterate_add_pow,shortcutIterate_add_pow,h₁,h₂,h₃,h₄]
  omega

#print axioms Least.returned
#print axioms grow
#print axioms Least.guard
#print axioms Least.swap14
#print axioms Least.swap94
#print axioms Least.swap123
end CollatzConjecture.PowerPairedClock
