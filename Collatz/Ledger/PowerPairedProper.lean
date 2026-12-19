import Collatz.Ledger.PowerPairedPropagation
import Collatz.Ledger.PowerPairedMultiple

/-!
# Recovery of the entire sixfold comparison from its successor

The loss stays on the same predicate. A blocked trit move at an
intermediate level is the only way the transfer can fail.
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


open PowerAdjacentWalk (Zone In)
open PowerAdjacentRules (adjacent nine core)
open PowerPairedThird (Small Contract purchase)
open PowerPairedGaps (Opposed)

theorem strip (a₀ : a%3≠0) (b₀ : b%3≠0)
    (p : 3^i*a=3^j*b) : i=j ∧ a=b := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using p
    | succ k => rw [pow_zero,one_mul,pow_succ',mul_assoc] at p; omega
  | succ i ih =>
    cases j with
    | zero => rw [pow_zero,one_mul,pow_succ',mul_assoc] at p; omega
    | succ j =>
      rw [pow_succ',pow_succ' 3 j,mul_assoc,mul_assoc 3 (3^j)] at p
      obtain ⟨rfl,rfl⟩:=ih (j:=j) (by omega)
      simp

theorem Pass.restore (e : Pass t v l u h z) (q₀ : t%3≠0) :
    z%3≠0 ∧ u%3≠0 := by
  constructor
  · intro b
    obtain ⟨k,d⟩:=Nat.dvd_of_mod_eq_zero b
    have a:=e.down
    rw [d,show 2^h*(3*k)=3*(2^h*k) by ring] at a
    omega
  intro b
  obtain ⟨k,d⟩:=Nat.dvd_of_mod_eq_zero b
  rw [e.index,d,show 4^l*(3*k)=3*(4^l*k) by ring] at q₀
  omega

theorem Pass.unique (e : Pass t v l u h z) (d : Pass w v j a k b)
    (g : t%3≠0) (y : w%3≠0) : t=w := by
  obtain ⟨p,q⟩:=e.restore g
  obtain ⟨c,f⟩:=d.restore y
  obtain ⟨rfl,rfl⟩:=strip p c (e.exit.trans d.exit.symm)
  have M:=e.down.trans d.down.symm
  obtain ⟨rfl,rfl⟩:=strip (i:=l) (j:=j) q f (by omega)
  exact e.index.trans d.index.symm

/-- An arithmetically licensed tripling. -/
def Grant (s : Data) (a : ℕ) :=
  3*a<s.m ∨ (∃ v, a=9*v ∧ v<s.x) ∨
  (∃ zone : Zone, 4*((9*a+1)/4)=9*a+1 ∧ In zone ((9*a+1)/4) ∧
     (9*a+1)/4<s.t (zone,true)) ∨
  (Small s.m s.w a ∧ Contract s.m s.w s.u s.c s.x s.z s.t a)

theorem Grant.pay (g : Grant s a) (d : U s) (o : a%2=1) (p : s.P a) : s.P (3*a) := by
  rcases g with b|⟨v,rfl,b⟩|⟨zone,e,c,b⟩|⟨b,c⟩
  · exact d.frame.first.earlier _ (by omega) b
  · rw [show 3*(9*v)=27*v by omega]
    exact .walk p (.base (.up (by omega) (by omega) .seed))
  · have z : core ((9*a+1)/4)=a := by unfold core; omega
    obtain ⟨p₁,p₂⟩:=adjacent d.frame.inv (nine c)
    rw [z] at p₁ p₂
    exact p₂.mp (.walk (p₁.mpr p) (.step (r:=(zone,true)) b c (.base .seed) .seed))
  exact purchase d.frame.first b c

structure Break (s : Data) (a : ℕ) : Prop where
  odd : a%2=1
  low : s.P a
  high : ¬s.P (3*a)

theorem Break.block (f : Break s a) (d : U s) : ¬Grant s a :=
  fun g => f.high (g.pay d f.odd f.low)

theorem Break.cost (f : Break s a) (d : U s) :
    s.m≤3*a ∧ (a%9=0 → 9*s.x≤a) := by
  have y:=f.block d
  constructor
  · exact le_of_not_gt (fun p => y (.inl p))
  intro a₀
  exact le_of_not_gt (fun b => y (.inr (.inl ⟨a/9,by omega,by omega⟩)))

structure Stuck (s : Data) (t : ℕ) : Prop where
  witness : ∃ l u i : ℕ, u%2=1 ∧ (t=4^l*u ∨ t=2*4^l*u) ∧ i≤l ∧
    Break s (3^i*u) ∧ ∀ j, j ≤ i → s.P (3^j*u)

structure Transfer (s : Data) (t v : ℕ) : Prop where
  witness : ∃ l u h z, Pass t v l u h z ∧ Missing s.P (3^l*u) ∧
      ¬Earlier s.m s.w s.u s.c (3^l*u)

theorem Transfer.unique (e : Transfer s t v) (g : t%3≠0) (d : Transfer s w v)
    (y : w%3≠0) : t=w := by
  obtain ⟨_,_,_,_,b,_⟩:=e.witness
  obtain ⟨_,_,_,_,c,_⟩:=d.witness
  exact b.unique c g y

theorem Transfer.new (e : Transfer s t v) : Loss s.P v ∧ v%3=2 := by
  obtain ⟨_,_,_,_,b,c,_⟩:=e.witness
  exact ⟨b.push inv c,b.positive.1⟩

theorem Transfer.clock (e : Transfer s t v) :
    ∃ k : ℕ, 0<k ∧ shortcutStep^[k] (6*t+1)=6*v+1 := by
  obtain ⟨l,u,h,z,b,_,_⟩:=e.witness
  exact ⟨h+2+2*l,by omega,b.clocks.2⟩

theorem lift_all (d : s.P u) (o : u%2=1) (m : ∀ i, i≤l → ¬Break s (3^i*u)) :
    ∀ j, j≤l+1 → s.P (3^j*u) := by
  intro j
  induction j with
  | zero => intro; simpa using d
  | succ j ih =>
    intro c
    rw [pow_succ',mul_assoc]
    exact Classical.byContradiction fun p =>
      m j (by omega) ⟨odd_three o j,ih (by omega),p⟩

theorem forward (f : Missing s.P (3^l*u)) (o : u%2=1) :
    ∃ v, Transfer s (4^l*u) v := by
  have a : Opposed s.P (3^l*u) := ⟨f.odd,.inl ⟨f.last,f.middle⟩⟩
  obtain ⟨h,z,b,c⟩:=Nat.exists_eq_two_pow_mul_odd
    (by omega : 3*(3^l*u)+1≠0)
  have h₀ : 0<h := by
    have x:=f.odd
    have z₀:=Nat.odd_iff.mp b
    by_contra! k
    rw [show h=0 by omega,pow_zero,one_mul] at c
    omega
  have r:=odd_three (Nat.odd_iff.mp b) h
  have q : 3^h*z%4≠3:=fun p => a.stop inv ⟨h,z,c,p⟩
  refine ⟨(3^h*z)/4,⟨l,u,h,z,⟨o,rfl,h₀,c,by omega⟩,f,?_⟩⟩
  exact fun y => f.middle (.join f.odd y f.start f.last)

theorem Loss.advance (e : Loss s.P t) : Stuck s t ∨ ∃ v, Transfer s t v := by
  classical
  obtain ⟨l,u,o,k⟩:=norm e.pos
  have p:=e.input inv k
  by_cases g : ∃ i, i≤l ∧ Break s (3^i*u)
  · let i:=Nat.find g
    obtain ⟨b,c⟩:=Nat.find_spec g
    refine .inl ⟨l,u,i,o,k,b,c,?_⟩
    intro j y
    by_cases z : i=0
    · rw [show j=0 by omega,pow_zero,one_mul]
      exact p
    refine lift_all (l:=i-1) p o ?_ j (by omega)
    intro a h w
    exact Nat.find_min g (show a < i by omega) ⟨by change i≤l at b;omega,w⟩
  have x:=lift_all (l:=l) p o (fun i h r => g ⟨i,h,r⟩)
  have y:=x (l+1) le_rfl
  rw [pow_succ',mul_assoc] at y
  rcases k with rfl|rfl
  · exact .inr (forward ⟨odd_three o l,x l (by omega),e.one inv,y⟩ o)
  exact False.elim (e.two inv o y)

#print axioms strip
#print axioms Pass.restore
#print axioms Pass.unique
#print axioms Grant.pay
#print axioms Break.block
#print axioms Break.cost
#print axioms Transfer.unique
#print axioms Transfer.new
#print axioms Transfer.clock
#print axioms lift_all
#print axioms forward
#print axioms Loss.advance
end CollatzConjecture.PowerPairedPropagation
