import Collatz.Ledger.PowerPairedOpposite
import Collatz.Ledger.PowerPairedSlide

/-!
# Minimal successful time at an actual two-arm discrepancy

The comparison is at t and 9t+2, the latter one shortcut beyond
6t+1. Use both orientations. Only the successful arm needs to
reach a receiver sooner. The failed arm can follow arbitrary clocks.
This argument is for actual reachability, with 1 as the target.
-/
namespace CollatzConjecture.PowerPairedClock
open PowerPairTransfer (Inv)
open PowerPairedHeight (Early Allowed)
open PowerSixBand (First)
open PowerShortWitness (Missing)
open PowerLeftRay (iterate)
set_option maxHeartbeats 4800000
set_option maxRecDepth 65000

variable {t x y h a b v j k m w n p q : ℕ}

def Side (t x y : ℕ) :=
  (x=t ∧ y=9*t+2) ∨ (x=9*t+2 ∧ y=t)

theorem Side.swap (s : Side t x y) : Side t y x := by unfold Side at *; tauto

structure Live (t x y h : ℕ) : Prop where
  positive : 0 < t
  order : Side t x y
  hit : shortcutStep^[h] x=1
  failed : ¬ReachesOne y

structure Least (t x y h : ℕ) : Prop extends Live t x y h where
  minimal : ∀ {v a b k}, Live v a b k → h ≤ k

def Before (h x : ℕ) := ∃ k, k<h ∧ shortcutStep^[k] x=1
def Meet (x y : ℕ) := ∃ p q, shortcutStep^[p] x=shortcutStep^[q] y
def Ahead (x y : ℕ) :=
  ∃ p q, q<p ∧ shortcutStep^[p] x=shortcutStep^[q] y ∧ 2<shortcutStep^[p] x

theorem stable : Inv ReachesOne := PowerBoundarySummable.stable false

theorem Meet.same (r : Meet x y) : ReachesOne x ↔ ReachesOne y := by
  obtain ⟨p,q,e⟩:=r
  rw [iterate stable p x,iterate stable q y,e]

theorem Ahead.meet (r : Ahead x y) : Meet x y := by
  obtain ⟨p,q,_,e,_⟩:=r
  exact ⟨p,q,e⟩

theorem small (k : ℕ) : shortcutStep^[k] 1=1 ∨ shortcutStep^[k] 1=2 := by
  induction k with
  | zero => exact .inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with c|c <;> rw [c] <;> decide +kernel

theorem Ahead.before (r : Ahead x y) (hit : shortcutStep^[h] x=1) : Before h y := by
  obtain ⟨p,q,l,e,z⟩:=r
  have s : p<h := by
    by_contra! g
    have a:=small (p-h)
    rw [show p=p-h+h by omega,Function.iterate_add_apply,hit] at z
    omega
  refine ⟨h-p+q,by omega,?_⟩
  rw [Function.iterate_add_apply,←e,←Function.iterate_add_apply,show h-p+p=h by omega,hit]

theorem Least.prior (L : Least t x y h) (pos : 0<v) (s : Side v a b)
    (r : Before h a) : ReachesOne b := by
  obtain ⟨k,l,e⟩:=r
  by_contra bad
  exact l.not_ge (L.minimal (v:=v) (a:=a) (b:=b) (k:=k) ⟨pos,s,e,bad⟩)

theorem Least.transfer (L : Least t x y h) (pos : 0<v) (s : Side v a b)
    (r : Ahead x a) (e : Meet y b) : False :=
  L.failed (e.same.mpr (L.prior pos s (r.before L.hit)))

theorem Least.either (L : Least t x y h) (pos : 0<v) (s : Side v a b)
    (r : Ahead t a) (e : Ahead (9*t+2) b) : False := by
  rcases L.order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact L.transfer pos s r e.meet
  · exact L.transfer pos s.swap e r.meet

/-- Even if the earlier pair is chosen independently of x, its other arm
cannot meet the failed arm at any two nonnegative times. -/
theorem Least.fresh (L : Least t x y h) (pos : 0<v) (s : Side v a b)
    (r : Before h a) : ¬Meet y b :=
  fun e => L.failed (e.same.mpr (L.prior pos s r))

theorem Least.tall (L : Least t x y h) (f : First ReachesOne m) (j : ℕ) :
    m ≤ shortcutStep^[j] y := by
  have pos:=L.positive
  have o:=L.order
  unfold Side at o
  exact PowerSixShort.stay stable f (by omega) L.failed j

theorem witness (g : Missing ReachesOne w) :
    ∃ h, Live w w (9*w+2) h := by
  obtain ⟨h,e⟩:=(reachesOne_iff_shortcut _).mp g.start
  have o:=g.odd
  refine ⟨h,by omega,.inl ⟨rfl,rfl⟩,e,?_⟩
  exact fun r => g.middle ((PowerSixShort.turn stable (by omega) (by omega)).mpr r)

theorem choose (g : Missing ReachesOne w) : ∃ t x y h, Least t x y h := by
  classical
  obtain ⟨j,e⟩:=witness g
  have ex : ∃ h, ∃ t x y, Live t x y h := ⟨j,_,_,_,e⟩
  obtain ⟨t,x,y,l⟩:=Nat.find_spec ex
  exact ⟨t,x,y,Nat.find ex,l,fun {_ _ _ _} a => Nat.find_min' ex ⟨_,_,_,a⟩⟩

structure Joint (m w t x y h : ℕ) : Prop where
  first : First ReachesOne m
  allowed : Allowed m w
  gap : Missing ReachesOne w
  prior : Early ReachesOne w
  ceiling : ¬3^12 ∣ 4*w+1
  clock : Least t x y h

theorem Joint.price (J : Joint m w t x y h) (r : shortcutStep^[j] w=1) : h≤j := by
  obtain ⟨_,e⟩:=witness J.gap
  exact J.clock.minimal (v:=w) (a:=w) (b:=9*w+2) (k:=j) { e with hit:=r }

theorem select (pos : 0<n) (no : ¬ReachesOne n) :
    ∃ m ≤ n, ∃ w t x y h, Joint m w t x y h := by
  have one : ReachesOne 1 := (reachesOne_iff_shortcut _).mpr ⟨0,rfl⟩
  obtain ⟨m,u,f⟩:=PowerSixBand.first one pos no
  obtain ⟨w,a,g,e⟩:=PowerPairedHeight.select stable f
  obtain ⟨t,x,y,h,l⟩:=choose g
  exact ⟨m,u,w,t,x,y,h,f,a,g,e,PowerPairedOpposite.limit stable f e g,l⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ m w t x y h, ¬Joint m w t x y h := by
  constructor
  · intro g m w t x y h r
    exact r.first.missing (collatz_of_open_steps g.1 g.2 m (by have:=r.first.high; omega))
  · intro pay
    apply open_steps_of_collatz
    intro n p
    change ReachesOne n
    by_contra bad
    obtain ⟨m,_,w,t,x,y,h,l⟩:=select p bad
    exact pay _ _ _ _ _ _ l

#print axioms Least.either
#print axioms Least.fresh
#print axioms Joint.price
#print axioms open_steps_iff
end CollatzConjecture.PowerPairedClock
