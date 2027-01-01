import Collatz.Community.Ledger.B09RowSwitch

/-! Each theorem below is an exact parity identity, under invariance
alone. The earlier Q values may independently take either truth value
as far as the proof is concerned. -/
namespace CollatzConjecture.B09DeepRows
open AdjacentSmoothTransport B09RowSwitch B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem fifth (t : ℕ) : (P (784147+1119744*t) ↔ P (82703+118098*t)) ↔
    Q P (4182130+5971968*t) := by
  have a := shortcutLabel_add_mul_of_eq (k:=9) (c:=6) (u:=2187)
    (r:=784147) (β:=1119744) (y:=1116494) (γ:=1594323)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have b := shortcutLabel_add_mul_of_eq (k:=13) (c:=5) (u:=6561)
    (r:=37639169) (β:=53747712) (y:=1116494) (γ:=1594323)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have c := shortcutLabel_add_mul_of_eq (k:=13) (c:=5) (u:=729)
    (r:=4182130) (β:=5971968) (y:=124055) (γ:=177147)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  unfold Q
  rw [show 9*(4182130+5971968*t)-1=37639169+53747712*t by omega,c,b,a,
      odd_label inv (x:=82703+118098*t) (y:=124055+177147*t) (by omega) (by omega)]
  exact iff_comm

theorem common (s : ℕ) : (P (224275+1119744*s) ↔ P (797428+3981312*s)) ↔
    (Q P (3588427+17915904*s) ↔ Q P (797428+3981312*s)) := by
  have a := shortcutLabel_add_mul_of_eq (k:=8) (c:=5) (u:=4374)
    (r:=224275) (β:=1119744) (y:=212888) (γ:=1062882)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) s
  have b := shortcutLabel_add_mul_of_eq (k:=12) (c:=5) (u:=4374)
    (r:=3588427) (β:=17915904) (y:=212888) (γ:=1062882)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) s
  have c := shortcutLabel_add_mul_of_eq (k:=10) (c:=4) (u:=157464)
    (r:=32295842) (β:=161243136) (y:=2554652) (γ:=12754584)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) s
  have d := shortcutLabel_add_mul_of_eq (k:=11) (c:=6) (u:=17496)
    (r:=7176851) (β:=35831808) (y:=2554652) (γ:=12754584)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) s
  unfold Q
  rw [show 9*(3588427+17915904*s)-1=32295842+161243136*s by omega,b,c,a,
      show 9*(797428+3981312*s)-1=7176851+35831808*s by omega,d]
  exact (B09RowSwitch.flip _ _ _).symm

theorem sixth (t : ℕ) : (P (224275+2239488*t) ↔ P (11827+118098*t)) ↔
    (Q P (3588427+35831808*t) ↔ Q P (797428+7962624*t)) := by
  have m := common inv (2*t)
  rw [show 224275+1119744*(2*t)=224275+2239488*t by omega,
    show 797428+3981312*(2*t)=797428+7962624*t by omega,
    show 3588427+17915904*(2*t)=3588427+35831808*t by omega] at m
  have a := shortcutLabel_add_mul_of_eq (k:=15) (c:=6) (u:=243)
    (r:=797428) (β:=7962624) (y:=17741) (γ:=177147)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e : P (797428+7962624*t) ↔ P (11827+118098*t) :=
    a.trans (odd_label inv (by omega) (by omega)).symm
  rw [←e];exact m

theorem seventh (t : ℕ) : (P (3583507+4478976*t) ↔ P (94487+118098*t)) ↔
    (Q P (57336139+71663616*t) ↔ (Q P (12741364+15925248*t) ↔ Q P (25482772+31850496*t))) := by
  have m := common inv (3+4*t)
  rw [show 224275+1119744*(3+4*t)=3583507+4478976*t by omega,
      show 797428+3981312*(3+4*t)=12741364+15925248*t by omega,
      show 3588427+17915904*(3+4*t)=57336139+71663616*t by omega] at m
  have a := shortcutLabel_add_mul_of_eq (k:=15) (c:=7) (u:=486)
    (r:=12741364) (β:=15925248) (y:=850385) (γ:=1062882)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have b := shortcutLabel_add_mul_of_eq (k:=16) (c:=5) (u:=4374)
    (r:=229344947) (β:=286654464) (y:=850385) (γ:=1062882)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have c := shortcutLabel_add_mul_of_eq (k:=17) (c:=6) (u:=243)
    (r:=25482772) (β:=31850496) (y:=141731) (γ:=177147)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p : Q P (25482772+31850496*t) ↔ (P (12741364+15925248*t) ↔ P (94487+118098*t)) := by
    unfold Q
    rw [show 9*(25482772+31850496*t)-1=229344947+286654464*t by omega,b,c,a,
      odd_label inv (x:=94487+118098*t) (y:=141731+177147*t) (by omega) (by omega)]
    exact iff_comm
  rw [←rejoin (Q P (57336139+71663616*t)) (Q P (12741364+15925248*t)) (Q P (25482772+31850496*t)),←m,p]
  exact (B09RowSwitch.join _ _ _).symm

theorem eighth (t : ℕ) :
    ((P (1061941+3538944*t) ↔ P (141752+472392*t)) ↔
      (Q P (18667+62208*t) ↔ Q P (265483+884736*t))) ∧
    ((P (3*(1061941+3538944*t)) ↔ P (4536065+15116544*t)) ↔ Q P (19114939+63700992*t)) := by
  have f := lower inv (7+24*t)
  rw [show 3971+19683*(7+24*t)=141752+472392*t by omega,
      show 523+2592*(7+24*t)=18667+62208*t by omega,
      show 7435+36864*(7+24*t)=265483+884736*t by omega] at f
  have g := shortcutLabel_add_mul_of_eq (k:=9) (c:=2) (u:=6912)
    (r:=1061941) (β:=3538944) (y:=18667) (γ:=62208)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  refine ⟨by rw [g];exact f,?_⟩
  have s := B09RowSwitch.swap inv (2074+6912*t)
  rw [show 227+2187*(2074+6912*t)=4536065+15116544*t by omega,
      show 955+9216*(2074+6912*t)=19114939+63700992*t by omega] at s
  have a := shortcutLabel_add_mul_of_eq (k:=17) (c:=11) (u:=81)
    (r:=3185823) (β:=10616832) (y:=4305719) (γ:=14348907)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have b := shortcutLabel_add_mul_of_eq (k:=8) (c:=4) (u:=177147)
    (r:=13608194) (β:=45349632) (y:=4305719) (γ:=14348907)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  rw [←s,show 3*(4536065+15116544*t)-1=13608194+45349632*t by omega,
      show 3*(1061941+3538944*t)=3185823+10616832*t by omega,a,b]
  exact iff_comm

#print axioms fifth
#print axioms common
#print axioms sixth
#print axioms seventh
#print axioms eighth
end CollatzConjecture.B09DeepRows
