import Collatz.Ledger.PowerRayTernary
import Collatz.Ledger.PowerHeadRank

/-!
# An inverse-orbit obstruction at the physical minimum

A hypothetical common threshold s puts entire infinite sets at
the price of a single ternary unit. The clocks on the two sides
of an intersection need not be the same. Changes of scale can be
used repeatedly before testing for intersection.
-/
namespace CollatzConjecture.PowerRayEscape
open PowerPairTransfer (Inv)
open PowerRayLift (F)
open PowerRayUniversal (Period Every transport)
open PowerRayUnit (home threes unit unitTwo unitThree)
open PowerFirstCover (one)
open Row314UnitCore (First)
open Row314OrbitSource (Orbit)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 72000
set_option maxHeartbeats 11600000

variable {P : ℕ → Prop} {x y z r j k s d n a b m u v : ℕ}

theorem strip (inv : Inv P) (h : Period P s) (a b x : ℕ) :
    home P s (2^a*3^b*x) ↔ home P s x := by
  have g : home P s (3^b*x) ↔ home P s x := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [show 3^(b+1)*x=3*(3^b*x) by ring]
      exact (unitThree inv h _).trans ih
  induction a with
  | zero => simpa
  | succ a ih =>
    rw [show 2^(a+1)*3^b*x=2*(2^a*3^b*x) by ring]
    exact (unitTwo inv h _).trans ih

theorem mixed (inv : Inv P) (h : Period P s) (g : 2*s ≤ a+2*b) (x : ℕ) :
    P (1+2^a*3^b*x) ↔ home P s x := by
  let j:=a/2
  let r:=a%2
  have c : 2^a=4^j*2^r := by
    have e : 2*j+r=a := by unfold j r;omega
    calc
      _ = 2^(2*j+r) := by rw [e]
      _ = _ := by rw [pow_add,pow_mul];rfl
  have d : j+b≥s := by unfold j;omega
  rw [c,show 4^j*2^r*3^b*x=4^j*(2^r*3^b*x) by ring,transport inv,
      show 3^j*(2^r*3^b*x)=3^(j+b)*(2^r*3^0*x) by ring]
  exact (threes inv h d _).trans (strip inv h r 0 x)

theorem earlier (inv : Inv P) (h : Period P s) (f : First P m)
    (p : 0 < x) (l : x < m) : home P s x ↔ P 1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases t : x%3=0
    · have e:=unitThree inv h (x/3)
      rw [show 3*(x/3)=x by omega] at e
      exact e.trans (ih (x/3) (by omega) (by omega) (by omega))
    exact (unit inv h t).symm.trans (f.prior x p t l)

inductive Node (s x : ℕ) : ℕ → Prop
  | plain (u : x%3≠0) : Node s x x
  | mixed (a b : ℕ) (g : 2*s ≤ a+2*b) : Node s x (1+2^a*3^b*x)
  | triple (j : ℕ) (u : x%3≠0) (g : s ≤ j+1) : Node s x (3^j*x)
  | orbit {y z : ℕ} (v : Node s x y) (o : Orbit y z) : Node s x z
  | append {y : ℕ} (v : Node s x y) (u : y%3≠0)
      (a b : ℕ) (g : 2*s ≤ a+2*b) : Node s x (1+2^a*3^b*y)
  | remove {y a b : ℕ} (v : Node s x (1+2^a*3^b*y)) (u : y%3≠0)
      (g : 2*s ≤ a+2*b) : Node s x y

theorem labels (inv : Inv P) (h : Period P s) (g : Node s x y) :
    P y ↔ home P s x := by
  induction g with
  | plain u => exact unit inv h u
  | mixed a b e => exact mixed inv h e _
  | triple j u e => exact (PowerRayTernary.multiply inv h e u).trans (unit inv h u)
  | orbit _ o ih => exact (o.labels inv).symm.trans ih
  | append _ u a b e ih => exact (mixed inv h e _).trans ((unit inv h u).symm.trans ih)
  | remove _ u e ih => exact (unit inv h u).trans ((mixed inv h e _).symm.trans ih)

def Barrier (s m : ℕ) := ∀ x v y, x < m → Node s m v → Node s x y → ¬ Orbit v y

theorem barrier (inv : Inv P) (h : Period P s) (f : First P m) : Barrier s m := by
  intro x v y l a b o
  have c : home P s x ↔ P 1 := by
    by_cases e : x=0
    · simp [e,home,F]
    exact earlier inv h f (by omega) l
  exact f.differs ((unit inv h f.unit).trans ((labels inv h a).symm.trans
    ((o.labels inv).trans ((labels inv h b).trans c))))

theorem bound (inv : Inv P) (h : Period P s) (f : First P m)
    (v0 : Node s m v) (o : Orbit v (1+2^a*3^b*x)) (g : 2*s ≤ a+2*b) :
    m ≤ x := by
  by_contra! bad
  exact barrier inv h f _ _ _ bad v0 (.mixed a b g) o

theorem cone (inv : Inv P) (h : Period P s) (f : First P m)
    (o : Orbit m y) (w : 2^a*3^b ∣ y-1) (p : 0 < y) (g : 2*s ≤ a+2*b) :
    1+2^a*3^b*m ≤ y := by
  obtain ⟨t,r⟩:=w
  have e : y=1+2^a*3^b*t := by omega
  rw [e] at o ⊢
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (bound inv h f (.plain f.unit) o g)) 1

def Missing (s b : ℕ) :=
    PowerHeadRank.Due b ∧ ¬Q ReachesOne b ∧
      First ReachesOne (PowerHeadRank.cost b) ∧ Barrier s (PowerHeadRank.cost b)

theorem forced (h : Period ReachesOne s) (p : 0 < x) (n : ¬ReachesOne x) :
    ∃ b, Missing s b ∧ 2*PowerHeadRank.cost b ≤ 3*x+1 := by
  obtain ⟨y,k,t,l,w⟩:=Row314UnitCore.lift_to_unit invariant p
  have z : ¬(ReachesOne y ↔ ReachesOne 1) := fun e => n (w.mpr (e.mpr one))
  obtain ⟨m,a,f⟩:=Row314UnitCore.minimum k t z
  obtain ⟨b,⟨r,e,u⟩,_⟩:=PowerHeadRank.home invariant f
  subst m
  exact ⟨b,⟨PowerHeadRank.due f (by omega),u,f,barrier invariant h f⟩,by omega⟩

theorem all_levels_iff : Every ↔
    ∀ s b, Period ReachesOne s → Missing s b → Q ReachesOne b := by
  rw [PowerRayUniversal.all_levels_iff]
  constructor
  · intro a s b h w
    obtain ⟨c,d⟩:=a ⟨s,h⟩
    have u:=w.1.1
    exact iff_of_true (collatz_of_open_steps c d _ (by omega)) (collatz_of_open_steps c d _ (by omega))
  rintro a ⟨s,h⟩
  apply open_steps_of_collatz
  intro x p
  by_contra n
  obtain ⟨b,g,_⟩:=forced h p n
  exact g.2.1 (a s b h g)

def Cross (s m : ℕ) := ∃ x < m, ∃ v y, Node s m v ∧ Node s x y ∧ Orbit v y

theorem enough (g : ∀ s b, PowerHeadRank.Due b → Cross s (PowerHeadRank.cost b)) :
    Every := by
  rw [all_levels_iff]
  intro s b _ w
  obtain ⟨x,l,v,y,p,q,o⟩:=g s b w.1
  exact (w.2.2.2 _ _ _ l p q o).elim

#print axioms strip
#print axioms mixed
#print axioms earlier
#print axioms labels
#print axioms barrier
#print axioms bound
#print axioms cone
#print axioms forced
#print axioms all_levels_iff
#print axioms enough
end CollatzConjecture.PowerRayEscape
