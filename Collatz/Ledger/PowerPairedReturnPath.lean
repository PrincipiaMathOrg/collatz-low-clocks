import Collatz.Ledger.PowerPairedReturnMap

/-!
# Paths with no payment at intermediate returns

A terminal return cannot stop the construction. It either pays the
original goal or gives a rejected index strictly below 2t/3.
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


open PowerPairedUnit (one_mod edge)
open PowerPairedLists (Chosen)
open PowerPairedGaps (Common)
variable {d a₀ : Bool}

theorem Block.link (c : Block t b v l u h z d a₀) (i : Inv P) :
    (P b ↔ P v) ∧
    (P (3*(3^l*u)) ↔ P (endpoint a₀ v)) ∧
    (P (9*t+2) ↔ P (endpoint (d && a₀) v)) := by
  exact ⟨(iterate i (h+2) _).trans (by rw [c.lower]),
    (iterate i (h+3) _).trans (by rw [c.upper]),
    (iterate i (length l h d) _).trans (by rw [c.clock])⟩

theorem Block.either (c : Block t b v l u h z d a₀) (i : Inv P) (f : ¬P (9*t+2)) :
    (¬P b ∧ ¬P (3*(3^l*u))) ∨ (Loss P v ∧ (d && a₀)=false) := by
  obtain ⟨p,q,r⟩:=c.link i
  have y : ¬P (endpoint (d && a₀) v) := fun a => f (r.mpr a)
  by_cases g : (d && a₀)=false
  · rw [g] at y
    change ¬P (9*v+2) at y
    by_cases x : P v
    · exact .inr ⟨⟨c.pos.2,x,fun a => y (by rw [← nine]; exact (i _).mp a)⟩,g⟩
    refine .inl ⟨fun e => x (p.mp e),fun e => ?_⟩
    have j:=q.mp e
    cases a₀ with
    | false => exact y j
    | true => exact x j
  have e : d=true ∧ a₀=true := by cases d <;> cases a₀ <;> simp at g ⊢
  obtain ⟨rfl,rfl⟩:=e
  exact .inl ⟨fun e => y (p.mp e),fun e => y (q.mp e)⟩

theorem Block.terminal (c : Block t b v l u h z true true) (i : Inv P) :
    (P (9*t+2) ↔ P b) ∧ (P (9*t+2) ↔ P (3*(3^l*u))) := by
  obtain ⟨p,q,r⟩:=c.link i
  exact ⟨r.trans p.symm,r.trans q.symm⟩

theorem Block.fail (c : Block t b v l u h z true true) (g : U s)
    (n : ¬s.P (9*t+2)) :
    ¬s.P b ∧ ¬s.P (3*(3^l*u)) ∧ edge s.m s.w ≤ b ∧ 4*b<3*t := by
  obtain ⟨p,q⟩:=c.terminal g.frame.inv
  have a : ¬s.P b:=fun e => n (p.mpr e)
  have j:=c.start
  change t=2*4^l*u at j
  rw [mul_assoc] at j
  have z₀:=c.top
  have w:=small_power l u
  refine ⟨a,fun e => n (q.mpr e),?_,by omega⟩
  exact le_of_not_gt fun e => a (one_mod g.frame.inv g.frame.first early c.mod.1 e)

theorem Block.join (c : Block t b v l u h z true true) (g : U s)
    (e : b=6*j+1) (o : j%2=1) (a : Earlier s.m s.w s.u s.c j)
    (x : s.P j) (y : s.P (3*j)) : s.P (9*t+2) := by
  apply (c.terminal g.frame.inv).1.mpr
  rw [e]
  exact .join o a x y

/-- One of these four changes of index represents the lower end. -/
def Lower (b j : ℕ) := b=6*j+1 ∨ b=2*(9*j+2) ∨ 2*b=9*j+2 ∨ 8*b=9*j+2

theorem Lower.labels (e : Lower b j) (i : Inv P) : P b ↔ P (9*j+2) := by
  rcases e with rfl|rfl|e|e
  · exact (i _).trans (by rw [nine])
  · exact halves i _
  · rw [← e,halves i]
  rw [← e,show 8=2^3 by rfl,zero_line i]

theorem Block.lower_index (c : Block t b v l u h z true true) :
    ∃ j, 3*j<2*t ∧ Lower b j := by
  have p:=c.start
  change t=2*4^l*u at p
  rw [mul_assoc] at p
  have e:=c.top
  have y:=small_power l u
  have x:=odd_three c.odd l
  by_cases k : b%2=1
  · exact ⟨b/6,by omega,.inl (by omega)⟩
  rcases show b%9=1 ∨ b%9=4 ∨ b%9=7 by omega with r|r|r
  · exact ⟨(2*b)/9,by omega,.inr (.inr (.inl (by omega)))⟩
  · exact ⟨b/18,by omega,.inr (.inl (by omega))⟩
  exact ⟨(8*b)/9,by omega,.inr (.inr (.inr (by omega)))⟩

def Hop (t v : ℕ) :=
  ∃ b l u h z d a₀, Block t b v l u h z d a₀ ∧ (d && a₀)=false

def Drop (t j : ℕ) :=
  ∃ b v l u h z, Block t b v l u h z true true ∧ Lower b j ∧ 3*j<2*t

theorem Hop.clock (e : Hop t v) :
    ∃ n : ℕ, 0<n ∧ shortcutStep^[n] (9*t+2)=9*v+2 := by
  obtain ⟨b,l,u,h,z,d,a₀,c,g⟩:=e
  refine ⟨length l h d,by unfold length; omega,?_⟩
  have f:=c.clock
  rw [g] at f
  exact f

theorem Drop.labels (e : Drop t j) (i : Inv P) : P (9*t+2) ↔ P (9*j+2) := by
  obtain ⟨_,_,_,_,_,_,c,k,_⟩:=e
  exact (c.terminal i).1.trans (k.labels i)

theorem onward (p : 0<t) : (∃ v, Hop t v) ∨ ∃ j, Drop t j := by
  obtain ⟨b,v,l,u,h,z,d,a₀,c⟩:=block p
  by_cases g : (d && a₀)=false
  · exact .inl ⟨v,b,l,u,h,z,d,a₀,c,g⟩
  have eq : d=true ∧ a₀=true := by cases d <;> cases a₀ <;> simp at g ⊢
  obtain ⟨rfl,rfl⟩:=eq
  obtain ⟨j,w,k⟩:=c.lower_index
  exact .inr ⟨j,b,v,l,u,h,z,c,k,w⟩

inductive Route (t : ℕ) : ℕ → Prop where
  | here : Route t t
  | hop {v w : ℕ} : Route t v → Hop v w → Route t w
  | drop {v w : ℕ} : Route t v → Drop v w → Route t w

theorem Route.labels (e : Route t v) (i : Inv P) : P (9*t+2) ↔ P (9*v+2) := by
  induction e with
  | here => rfl
  | hop _ c ih =>
    obtain ⟨j,_,k⟩:=c.clock
    exact ih.trans ((iterate i j _).trans (by rw [k]))
  | drop _ c ih => exact ih.trans (c.labels i)

theorem Route.goal (e : Route t v) (g : U s) (p : s.G w)
    (c : Common w (9*t+2)) : ¬s.P (9*v+2) :=
  fun a => g.bad p ((c.labels g.frame.inv).mpr ((e.labels g.frame.inv).mpr a))

theorem Route.buyer (e : Route (source q) v) (g : U s) (r : Reverse s q) :
    ¬s.P (9*v+2) := by
  have b:=(start r g).high
  exact fun a => b ((g.frame.inv _).mpr ((nine _).symm ▸ (e.labels g.frame.inv).mpr a))

theorem Route.chosen (e : Route t v) (g : U s) (o : Chosen s.w s.u s.c s.e s.f t) :
    ¬s.P (9*v+2) := by
  have b:=(PowerPairedPropagation.chosen g o).high
  exact fun a => b ((g.frame.inv _).mpr ((nine _).symm ▸ (e.labels g.frame.inv).mpr a))

theorem Route.cut (e : Route t v) (g : U s) (n : ¬s.P (9*t+2))
    (c : Block v b w l u h z true true) :
    edge s.m s.w ≤ b ∧ 4*edge s.m s.w<3*v := by
  have y:=(c.fail g (fun a => n ((e.labels g.frame.inv).mpr a))).2.2
  omega

#print axioms Block.link
#print axioms Block.either
#print axioms Block.terminal
#print axioms Block.fail
#print axioms Block.join
#print axioms Lower.labels
#print axioms Block.lower_index
#print axioms Hop.clock
#print axioms Drop.labels
#print axioms onward
#print axioms Route.labels
#print axioms Route.goal
#print axioms Route.buyer
#print axioms Route.chosen
#print axioms Route.cut
end CollatzConjecture.PowerPairedPropagation
