import Collatz.Ledger.PowerPairedProper

/-!
# S46 crossings after any finite sequence of permitted transfers

All transfers act on the same tree. A pass, a half and a sign exit
only need the upper trit. The earlier join needs both trits.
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

set_option maxHeartbeats 5800000
set_option maxRecDepth 64000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z : ℕ}


open PowerPairedLists (Chosen)
open PowerPairedGaps (Opposed)

/-- Every intervening trit is either already present or arithmetically licensed. -/
def Supply (s : Data) (l u : ℕ) :=
  ∀ i, i ≤ l → Grant s (3^i*u) ∨ s.P (3*(3^i*u))

theorem supplied (a : 9*u<s.m) (b : 3^l*u<9*s.x) : Supply s l u := by
  intro i h
  refine .inl ?_
  by_cases p : i<2
  · rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · exact .inl (by rw [pow_zero,one_mul]; omega)
    exact .inl (by rw [pow_one]; omega)
  have t:=Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<3) h)
  have g : 3^i*u=9*(3^(i-2)*u) := by
    nth_rw 1 [show i=2+(i-2) by omega]
    rw [pow_add,mul_assoc]
    rfl
  exact .inr (.inl ⟨3^(i-2)*u,g,by omega⟩)

theorem Supply.both (p : Supply s l u) (d : U s) (o : u%2=1) (y : s.P u) :
    s.P (3^l*u) ∧ s.P (3*(3^l*u)) := by
  have h : ∀ i, i ≤ l → ¬Break s (3^i*u) := by
    intro i b f
    rcases p i b with g|v
    · exact f.block d g
    exact f.high v
  have j:=lift_all y o h
  have w:=j (l+1) le_rfl
  rw [pow_succ',mul_assoc] at w
  exact ⟨j l (by omega),w⟩

def Top (s : Data) (l u : ℕ) := s.P u → s.P (3*(3^l*u))

theorem Supply.top (p : Supply s l u) (d : U s) (o : u%2=1) : Top s l u :=
  fun y => (p.both d o y).2

theorem Pass.lift (p : Pass t v l u h z) (g : Top s l u) (e : Loss s.P t) :
    Loss s.P v := by
  have a : Inv s.P := inv
  have c:=g (e.input inv (.inl p.index))
  rw [iterate a (h+2),p.clocks.1] at c
  have m:=e.high
  rw [iterate a (h+2+2*l),p.clocks.2] at m
  exact ⟨p.positive.2,c,m⟩

inductive Cover (s : Data) : ℕ → Prop where
  | half {l u : ℕ} : u%2=1 → Top s l u → Cover s (2*4^l*u)
  | exit {l u : ℕ} : u%2=1 → Top s l u → Exit (3*(3^l*u)+1) → Cover s (4^l*u)
  | earlier {l u : ℕ} : u%2=1 → (s.P u → s.P (3^l*u) ∧ s.P (3*(3^l*u))) →
      Earlier s.m s.w s.u s.c (3^l*u) → Cover s (4^l*u)
  | pass {t v l u h z : ℕ} : Pass t v l u h z → Top s l u → Cover s v → Cover s t

theorem Cover.close (p : Cover s t) : ¬Loss s.P t := by
  induction p with
  | @half l u o g =>
    intro f
    exact f.two inv o (g (f.input (l:=l) inv (.inr rfl)))
  | @exit l u o g b =>
    intro f
    have a:=g (f.input (l:=l) inv (.inl rfl))
    have k : Opposed s.P (3^l*u):=⟨odd_three o l,.inl ⟨a,f.one inv⟩⟩
    exact k.stop inv b
  | @earlier l u o g b =>
    intro f
    obtain ⟨a,c⟩:=g (f.input (l:=l) inv (.inl rfl))
    exact f.one inv (.join (odd_three o l) b a c)
  | pass k g _ ih => exact fun f => ih (k.lift g f)

theorem chosen (d : U s) (c : Chosen s.w s.u s.c s.e s.f t) : Loss s.P t := by
  have a : ¬s.P (6*t+1) := d.bad (.inr (.inr ⟨t,c,rfl⟩))
  have k:=d.hi
  exact ⟨by
    by_contra! b
    exact a (d.frame.first.earlier _ (by omega) (by omega)),.start c,a⟩

theorem exclude (d : U s) (r : Reverse s q) : ¬Cover s (source q) :=
  fun c => c.close (start r d)

theorem exclude_chosen (d : U s) (c : Chosen s.w s.u s.c s.e s.f t) :
    ¬Cover s t := fun b => b.close (chosen d c)

#print axioms supplied
#print axioms Supply.both
#print axioms Supply.top
#print axioms Pass.lift
#print axioms Cover.close
#print axioms chosen
#print axioms exclude
#print axioms exclude_chosen
end CollatzConjecture.PowerPairedPropagation
