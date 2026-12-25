import Collatz.Ledger.PowerPairedRestartIndex
import Collatz.Ledger.PowerPairedControlFloor

/-!
# A common clock from a failed 9t+2 to a priced minus-five trajectory

The initial clock offset is retained. The caller may be any later
return, and the positive and negative runs can both have arbitrary length.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)

set_option maxHeartbeats 480000
set_option maxRecDepth 8000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z : ℕ}


open PowerPairedGaps (Price Affordable Arrives Common)
open PowerCofactorJoins (C right second_iff)
open PowerTradedPrice (factor)
open PowerPairedControls (Fwd)

variable {p n c : ℕ}

/-- Cylinder slope test using independently certified odd counts. -/
theorem meet_cylinder (f : Fwd 1 a b h i) (g : Fwd 1 (9*a+2) b h j)
    (d : i=j+2) (e : v=a+2^h*q) :
    shortcutStep^[h] v=shortcutStep^[h] (9*v+2) := by
  have p₀:=f v q (by rw [one_mul,e])
  have r₀:=g (9*v+2) (9*q) (by rw [e];ring)
  rw [one_mul,d,pow_add,mul_assoc] at p₀
  rw [one_mul] at r₀
  exact p₀.trans r₀.symm

theorem meet_44005 (q : ℕ) :
    shortcutStep^[16] (44005+65536*q)=1469+2187*q ∧
    shortcutStep^[16] (9*(44005+65536*q)+2)=1469+2187*q := by
  have f : Fwd 1 44005 1469 16 7:=PowerPairedControls.forward (by decide) (by decide +kernel)
  have g : Fwd 1 (9*44005+2) 1469 16 5:=PowerPairedControls.forward (by decide) (by decide +kernel)
  have a₀:=f (44005+65536*q) q (by norm_num)
  rw [one_mul] at a₀
  exact ⟨a₀,(meet_cylinder f g rfl (q:=q) rfl).symm.trans a₀⟩

theorem loss_44005 (q : ℕ) (i : Inv P) : ¬Loss P (44005+65536*q) := by
  intro f
  obtain ⟨g,h⟩:=meet_44005 q
  have a:=f.low
  have b:=f.high
  rw [iterate i 16,g] at a
  rw [i _,nine,iterate i 16,h] at b
  exact b a

theorem pair_fold (l u : ℕ) :
    shortcutStep^[2*l] (9*(4^l*u)+1)=9*(3^l*u)+1 := by
  rw [show 9*(4^l*u)+1=1+4^l*(9*u) by ring,PowerDelayedCentre.run]
  ring

/-- The last two steps are the consecutive exit on the shortcut clock. -/
theorem pair_exit (o : r%2=1) (a₀ : 3*r+1=2^h*z) (p₀ : 3^h*z%4=3) :
    shortcutStep^[h+2] (9*r+1)=shortcutStep^[h+2] (9*r+2) := by
  have w : 0<z:=by
    by_contra! q₀
    rw [show z=0 by omega,mul_zero] at a₀
    omega
  have b : 0<h:=by
    by_contra! k₀
    rw [show h=0 by omega,pow_zero,one_mul] at a₀ p₀
    omega
  have p:=TriplingSparseWitness.tower h z w
  have q:=TriplingSparseWitness.tower h (3*z) (by omega)
  rw [← a₀,Nat.add_sub_cancel] at p
  rw [mul_left_comm (2^h),← a₀,mul_left_comm (3^h),
    show 3*(3*r+1)-1=9*r+2 by omega] at q
  have b₀ : shortcutStep^[h] (9*r+1)=3^h*z-1 := by
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero b.ne'
    rw [Function.iterate_succ_apply] at p ⊢
    have j₀ : shortcutStep (9*r+1)=shortcutStep (3*r):=by
      unfold shortcutStep
      simp only [Nat.even_iff]
      split_ifs <;> omega
    rwa [j₀]
  rw [show h+2=2+h by omega,Function.iterate_add_apply,Function.iterate_add_apply,b₀,q]
  simp only [Function.iterate_succ_apply,Function.iterate_zero,id_eq]
  unfold shortcutStep
  simp only [Nat.even_iff]
  split_ifs <;> omega

theorem fold_exit (o : u%2=1) (e : t=4^l*u)
    (g : 3*(3^l*u)+1=2^h*z) (c₀ : 3^h*z%4=3) :
    shortcutStep^[h+2+2*l] (9*t+1)=shortcutStep^[h+2+2*l] (9*t+2) := by
  rw [e]
  conv_lhs => rw [Function.iterate_add_apply,pair_fold]
  conv_rhs => rw [Function.iterate_add_apply,nine_fold]
  exact pair_exit (odd_three o l) g c₀

/-- Explicit clocks kept opaque to reduction at large literal heights. -/
structure Tick (k x y : ℕ) : Prop where
  eq : shortcutStep^[k] x=y

structure Offset (j k x y : ℕ) : Prop where
  eq : shortcutStep^[j] x=shortcutStep^[k] y

theorem Tick.labels (f : Tick k x y) (e : Inv P) : P x ↔ P y := by
  rw [iterate e k,f.eq]

theorem Offset.common (f : Offset i j x y) : Common x y := ⟨i,j,f.eq⟩

theorem pair_y (g : b+1=2^h*z) (e : 3^h*z=4*t+1) (w : n=2*b+1) :
    Tick (h+2+1) n (9*t+2) := by
  subst n
  exact ⟨(Function.iterate_succ_apply' shortcutStep (h+2) (2*b+1)).trans
    ((congrArg shortcutStep (hinge g e).2).trans (nine t))⟩

theorem from_y (e : 4*t+1=3^h*p) (w : n+1=2^(h+1)*p) :
    Tick (h+2+1) n (9*t+2) := by
  rw [pow_succ',mul_assoc] at w
  obtain ⟨b,g⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : 2^h*p≠0)
  rw [g] at w
  exact pair_y g.symm e.symm (by omega)

theorem Y_clock (e : 4*t+1=3^40*p) (w : n+1=2^41*p) :
    Tick 43 n (9*t+2) :=
  from_y (h:=40) (t:=t) (p:=p) (n:=n) e w

theorem J_land (f : PowerPairedGaps.Land x k p) : Tick (k+63) (B p) x := ⟨f.hit⟩

theorem J_clock (e : 4*t+1=3^40*p) : Tick 65 (B p) (9*t+1) :=
  J_land (x:=9*t+1) (k:=2) (p:=p) (by
    unfold PowerPairedGaps.Land
    rw [show (42:ℕ)=2+40 by decide,pow_add,mul_assoc (3^2),← e]
    ring)

theorem shifted_meet (g : Tick i x a) (f : Tick j y b) (e : Offset k l a b) :
    Offset (k+i) (l+j) x y := by
  constructor
  rw [Function.iterate_add_apply,Function.iterate_add_apply,g.eq,f.eq,e.eq]

theorem pair_clock (e : 4*t+1=3^40*p) (w : n+1=2^41*p)
    (q₀ : shortcutStep^[k] (9*t+1)=shortcutStep^[k] (9*t+2)) :
    Offset (k+43) (k+65) n (B p) :=
  shifted_meet (Y_clock e w) (J_clock e) ⟨q₀.symm⟩

theorem meet_37 (r₀ : t%64=37) :
    shortcutStep^[6] (9*t+1)=shortcutStep^[6] (9*t+2) := by
  have a : 3*t+1=2^4*((3*t+1)/16) := by omega
  have g : 3^4*((3*t+1)/16)%4=3 := by omega
  exact pair_exit (by omega) a g

theorem pair_37 (e : 4*t+1=3^40*p) (w : n+1=2^41*p) (r₀ : t%64=37) :
    Offset 49 71 n (B p) :=
  pair_clock (k:=6) e w (meet_37 r₀)

#print axioms Tick.labels
#print axioms Offset.common
#print axioms from_y
#print axioms J_land
#print axioms pair_y
#print axioms shifted_meet
#print axioms meet_cylinder
#print axioms meet_44005
#print axioms loss_44005
#print axioms pair_fold
#print axioms pair_exit
#print axioms fold_exit
#print axioms Y_clock
#print axioms J_clock
#print axioms pair_clock
#print axioms meet_37
#print axioms pair_37
end CollatzConjecture.PowerPairedPropagation
