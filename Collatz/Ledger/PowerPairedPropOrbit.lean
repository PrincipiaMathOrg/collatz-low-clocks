import Collatz.Ledger.PowerPairedPropCover

/-!
# A bounded high orbit must encounter an actual blocked tripling

The backward prefix need only be arithmetic. Once a unit with
no predecessor occurs, ordinary forward transfers cannot repeat.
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

def Goes (t v : ℕ) := t%3≠0 ∧ ∃ l u h z, Pass t v l u h z

theorem Goes.unique (e : Goes t v) (d : Goes w v) : t=w := by
  obtain ⟨g,_,_,_,_,p⟩:=e
  obtain ⟨a,_,_,_,_,q⟩:=d
  exact p.unique q g a

theorem Goes.end_trit (e : Goes t v) : v%3=2 := by
  obtain ⟨_,_,_,_,_,p⟩:=e
  exact p.positive.1

/-- `n` is the exact number of unit predecessors back to a source. -/
inductive Depth : ℕ → ℕ → Prop where
  | base {t : ℕ} : t%3≠0 → (∀ a, ¬Goes a t) → Depth t 0
  | pass {t v n : ℕ} : Depth t n → Goes t v → Depth v (n+1)

theorem Depth.first (p : t%3=1) : Depth t 0 :=
  .base (by omega) (fun _ e => by have := e.end_trit; omega)

theorem Depth.unit (g : Depth t i) : t%3≠0 := by
  cases g with
  | base y _ => exact y
  | pass _ a => have := a.end_trit; omega

theorem Depth.unique (g : Depth t i) (e : Depth t j) : i=j := by
  induction g generalizing j with
  | base a b =>
    cases e with
    | base => rfl
    | pass _ d => exact False.elim (b _ d)
  | pass _ d ih =>
    cases e with
    | base _ h => exact False.elim (h _ d)
    | pass c y =>
      obtain rfl:=d.unique y
      exact congrArg (·+1) (ih c)

theorem Depth.raise (g : Depth t i) (e : Transfer s t v) : Depth v (i+1) := by
  obtain ⟨l,u,h,z,d,_⟩:=e.witness
  exact .pass g ⟨g.unit,l,u,h,z,d⟩

inductive Track (s : Data) (t : ℕ) : ℕ → Prop where
  | here : Track s t t
  | step {v w : ℕ} : Track s t v → Transfer s v w → Track s t w

def Jam (s : Data) (t : ℕ) := ∃ v, Track s t v ∧ Stuck s v

theorem Track.ends (e : Track s t v) (a : Loss s.P t) : Loss s.P v := by
  cases e with
  | here => exact a
  | step _ b => exact b.new.1

theorem Track.clock (e : Track s t v) : ∃ n, shortcutStep^[n] (6*t+1)=6*v+1 := by
  induction e with
  | here => exact ⟨0,rfl⟩
  | step _ b ih =>
    obtain ⟨n,q⟩:=ih
    obtain ⟨k,_,c⟩:=b.clock
    exact ⟨k+n,by rw [Function.iterate_add_apply,q,c]⟩

theorem Track.buyer (e : Track s (source q) v) (p : 0<q) :
    ∃ n, shortcutStep^[n] (B q)=9*v+2 := by
  obtain ⟨k,a⟩:=e.clock
  refine ⟨k+64,?_⟩
  rw [Function.iterate_add_apply,(clocks p).2,← Function.iterate_succ_apply,
    Function.iterate_succ_apply',a]
  unfold shortcutStep
  simp only [Nat.even_iff]
  split_ifs <;> omega

theorem levels (e : Loss s.P t) (g : Depth t j) (p : ¬Jam s t) (i : ℕ) :
    ∃ v, Track s t v ∧ Depth v (j+i) := by
  induction i with
  | zero => exact ⟨t,.here,g⟩
  | succ i ih =>
    obtain ⟨v,a,c⟩:=ih
    rcases (a.ends e).advance with b|⟨w,r⟩
    · exact False.elim (p ⟨v,a,b⟩)
    exact ⟨w,.step a r,c.raise r⟩

theorem grow (e : Loss s.P t) (g : Depth t j) (p : ¬Jam s t) (M : ℕ) :
    ∃ v, Track s t v ∧ M<v := by
  classical
  choose f h k using levels e g p
  by_contra! y
  let r : Fin (M+2) → Fin (M+1) := fun i => ⟨f i.val,Nat.lt_succ_of_le (y _ (h i.val))⟩
  have d : Function.Injective r := by
    intro a b u
    have q : f a.val=f b.val := congrArg Fin.val u
    have s₀:=k a.val
    rw [q] at s₀
    have c:=s₀.unique (k b.val)
    exact Fin.ext (Nat.add_left_cancel c)
  have w:=Fintype.card_le_of_injective r d
  simp only [Fintype.card_fin] at w
  omega

def Bounded (t : ℕ) := ∃ M, ∀ n : ℕ, shortcutStep^[n] t ≤ M

theorem bounded (e : Loss s.P t) (g : Depth t j) (b : Bounded (6*t+1)) :
    Jam s t := by
  obtain ⟨M,f⟩:=b
  by_contra p
  obtain ⟨v,a,h⟩:=grow e g p M
  obtain ⟨n,z⟩:=a.clock
  have := f n
  omega

theorem buyer (d : U s) (r : Reverse s q) (g : Depth (source q) j)
    (b : Bounded (B q)) : Jam s (source q) := by
  obtain ⟨M,f⟩:=b
  by_contra p
  obtain ⟨v,a,h⟩:=grow (start r d) g p M
  obtain ⟨n,z⟩:=a.buyer r.price.pos
  have := f n
  omega

theorem odd_buyer (d : U s) (r : Reverse s q) (o : q%2=1)
    (b : Bounded (B q)) : Jam s (source q) := by
  have k:=(residue r.price.pos).2
  rw [ite_eq_left o] at k
  exact buyer d r (Depth.first k) b

theorem selected (d : U s) (c : Chosen s.w s.u s.c s.e s.f t) (g : Depth t j)
    (b : Bounded (6*t+1)) : Jam s t :=
  bounded (chosen d c) g b

#print axioms Goes.unique
#print axioms Goes.end_trit
#print axioms Depth.first
#print axioms Depth.unit
#print axioms Depth.unique
#print axioms Depth.raise
#print axioms Track.ends
#print axioms Track.clock
#print axioms Track.buyer
#print axioms levels
#print axioms grow
#print axioms bounded
#print axioms buyer
#print axioms odd_buyer
#print axioms selected
end CollatzConjecture.PowerPairedPropagation
