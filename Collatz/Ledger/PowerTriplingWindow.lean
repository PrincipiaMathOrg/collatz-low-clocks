import Collatz.Ledger.PowerTriplingIndex

/-!
# Joint physical and ordinary minima

The ordinary minimum m and the least failed odd comparison u
can be different. Both selected doubling sequences give two
opposite directed failures. Every valid one has to survive
both physical rank budgets simultaneously.
-/
namespace CollatzConjecture.PowerTriplingWindow
open PowerResidueBoundary (Depth buyer valid)
open PowerResidueWindow (Window First)
open PowerTriplingIndex (Limits limits)
open PowerTriplingReturn (Return directed)
open PowerTriplingBand (Pattern Near pattern at_first)
open PowerTradedRank (rank)
open PowerTradedStage (Source)
open PowerPhaseBoundary (Demand)
open Row314CriticalTransfer (Inv Active Valid)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 6600000
set_option maxRecDepth 68000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {b c d m u r s v w : ℕ} {U : ℕ → ℕ}

def norm (P : ℕ → Prop) (x : ℕ) := P x ↔ P 1

theorem normalize (i : Inv P) : Inv (norm P) :=
  fun x => iff_congr (i x) Iff.rfl

theorem label (P : ℕ → Prop) (d : ℕ) : Q (norm P) d ↔ Q P d := by
  unfold Q norm
  tauto

theorem prior (l : Below U P d) : Below U (norm P) d :=
  fun _ p e k => (label _ _).mpr (l _ p e k)

theorem ordinary (a : P 1) (p : 0 < d) (z : ¬Q P d) :
    ∃ m, PowerSixBand.First P m := by
  by_cases f : P d
  · have g : ¬P (9*d-1) := fun q => z (iff_of_true f q)
    obtain ⟨m,_,h⟩:=PowerSixBand.first a (by omega) g
    exact ⟨m,h⟩
  obtain ⟨m,_,h⟩:=PowerSixBand.first a p f
  exact ⟨m,h⟩

theorem size (h : PowerSixBand.First P m) (p : 0 < d) (z : ¬Q P d) : m ≤ 9*d-1 := by
  by_contra! e
  exact z (iff_of_true (h.earlier _ p (by omega)) (h.earlier _ (by omega) e))

def Expensive (d b c : ℕ) :=
  Valid c → rank d ≤ rank c ∧ PowerDoorOrder.rank b ≤ PowerDoorOrder.rank c

def Prices (d b u : ℕ) :=
  Expensive d b (1+4*u) ∧ (Expensive d b (1+8*u) ∨
    Expensive d b (1+12*u) ∨ Expensive d b (1+24*u))

theorem price (l : Below rank P d) (j : Below PowerDoorOrder.rank P b)
    (f : ¬Q P c) : Expensive d b c :=
  fun p => ⟨le_of_not_gt (fun h => f (l c p.1 p.2 h)),
    le_of_not_gt (fun h => f (j c p.1 p.2 h))⟩

theorem prices (i : Inv P) (l : Below rank P d) (j : Below PowerDoorOrder.rank P b)
    (f : Return P u) : Prices d b u := by
  obtain ⟨a,g⟩:=directed i f
  refine ⟨price l j (fun q => a.2 (q.mp a.1)),?_⟩
  rcases g with h|h|h
  · exact .inl (price l j (fun q => h.1 (q.mpr h.2)))
  · exact .inr (.inl (price l j (fun q => h.1 (q.mpr h.2))))
  exact .inr (.inr (price l j (fun q => h.1 (q.mpr h.2))))

theorem odd_minimum (i : Inv P) (h : PowerSixBand.First P m) :
    ∃ u r, u%2=1 ∧ r%2=1 ∧ u ≤ r ∧ (m=3*r ∨ m=6*r+1) ∧ 3*u ≤ m ∧ m ≤ 6*u+1 ∧
      PowerSixOrder.Below P u ∧ Return P u ∧ Return P r := by
  classical
  have a:=h.earlier _ (by decide) h.high
  obtain ⟨r,o,e,t⟩:=PowerTriplingReturn.from_band i h (PowerTriplingBand.near i h) h.missing
  have z : ¬P (6*r+1) := by rw [Nat.add_comm];exact t.2.1
  have ex : ∃ j, j%2=1 ∧ ¬P (6*j+1) := ⟨r,o,z⟩
  let u:=Nat.find ex
  have b : u ≤ r := Nat.find_min' ex ⟨o,z⟩
  have g : u%2=1 ∧ ¬P (6*u+1) := Nat.find_spec ex
  have f : m ≤ 6*u+1 := le_of_not_gt (fun w => g.2 (h.earlier _ (by omega) w))
  have l : PowerSixOrder.Below P u := by
    intro y p k
    refine iff_of_true (h.earlier _ (by omega) (by omega)) ?_
    by_contra q
    exact Nat.find_min ex k ⟨p,q⟩
  exact ⟨u,r,g.1,o,b,e,by omega,f,l,PowerTriplingReturn.at_buyer i a l g.1 g.2,t⟩

structure Joint (d b m u r v w : ℕ) : Prop where
  lower : b < 2^4899*m
  upper : m ≤ 9*min b d-1
  odd : u%2=1
  odd' : r%2=1
  cmp : u ≤ r
  origin : m=3*r ∨ m=6*r+1
  left : 3*u ≤ m
  right : m ≤ 6*u+1
  at_u : Prices d b u
  at_r : Prices d b r
  third : Window d b 3 v
  fourth : Window d b 4 w
  cross : v ≤ 3*w
  cap3 : Limits m 3 v
  cap4 : Limits m 4 w
  price3 : Expensive d b (buyer 3 v)
  price4 : Expensive d b (buyer 4 w)

structure Test (P : ℕ → Prop) (d b m u r v w : ℕ) : Prop where
  inv : Inv P
  left : Below rank P d
  right : Below PowerDoorOrder.rank P b
  ordinary : PowerSixBand.First P m
  inner : PowerSixOrder.Below P u
  actual : Return P u
  from_min : Return P r
  long : ¬P (3*u) → u%8=5 ∧ m=3*u
  band : ∀ x, Near m x → ¬P x → Pattern P x
  before3 : ∀ t, t<v → Q P (buyer 3 t)
  before4 : ∀ t, t<w → Q P (buyer 4 t)

theorem for_label (t : Source d b) (one : P 1) (i : Inv P) (l : Below rank P d)
    (j : Below PowerDoorOrder.rank P b) (z : ¬Q P d) :
    ∃ m u r v w, Joint d b m u r v w ∧ Test P d b m u r v w := by
  have y : ¬Q P b := fun q => z ((t.1.agreement i l j).mpr q)
  obtain ⟨m,h⟩:=ordinary one t.1.first.1 z
  obtain ⟨u,r,o,o',b₀,e,c,k,low,act,g⟩:=odd_minimum i h
  obtain ⟨v,w,p,q,x,h₃,h₄⟩:=PowerResidueWindow.fronts t i l j z
  have t₃ : Depth 3 := .inl rfl
  have t₄ : Depth 4 := .inr rfl
  refine ⟨m,u,r,v,w,
    ⟨?_,?_,o,o',b₀,e,c,k,prices i l j act,prices i l j g,p,q,x,
      limits t₃ i h h₃,limits t₄ i h h₄,
      price l j (fun f => h₃.missed ((PowerResidueBoundary.as_Q t₃ i _).mp f)),
      price l j (fun f => h₄.missed ((PowerResidueBoundary.as_Q t₄ i _).mp f))⟩,
    ⟨i,l,j,h,low,act,g,?_,fun _ => pattern i h,
      (PowerResidueBoundary.prefix_iff t₃ i).mp h₃.before,
      (PowerResidueBoundary.prefix_iff t₄ i).mp h₄.before⟩⟩
  · have s:=h.high
    by_contra! f
    exact h.missing ((PowerTradedStage.interval t i j f (by decide) s.le
      (by omega) le_rfl).mp one)
  · have h₁:=size h t.1.first.1 z
    have h₂:=size h t.1.second.1 y
    omega
  intro f
  have f₁:=(PowerTriplingReturn.actual i one low o f).1
  exact ⟨f₁,le_antisymm (le_of_not_gt (fun e => f (h.earlier _ (by omega) e))) c⟩

theorem at_active (a : Active rank d) :
    ∃ b m u r v w, Source d b ∧ Joint d b m u r v w ∧
      ∃ P, Test P d b m u r v w ∧ ¬Q P d := by
  obtain ⟨b,t,_⟩:=PowerTradedStage.source a
  obtain ⟨R,i₀,l₀,j₀,z₀⟩:=t.1.separated
  let P:=norm R
  have i : Inv P := normalize i₀
  have l : Below rank P d := prior l₀
  have j : Below PowerDoorOrder.rank P b := prior j₀
  have z : ¬Q P d := fun q => z₀ ((label _ _).mp q)
  obtain ⟨m,u,r,v,w,h,g⟩:=for_label t Iff.rfl i l j z
  exact ⟨b,m,u,r,v,w,t,h,P,g,z⟩

theorem joint_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b m u r v w, Demand d → Source d b → Joint d b m u r v w →
      ∀ P, Test P d b m u r v w → Q P d := by
  constructor
  · intro ok d b m u r v w _ s _ P j
    have p:=s.1.first.1
    exact PowerWalkRank.Plan.full ok j.inv p (by omega)
  intro pay
  apply PowerPhaseBoundary.open_steps_iff.mpr
  intro d a _
  obtain ⟨b,m,u,r,v,w,t,f,P,j,z⟩:=at_active (PowerPhaseBoundary.exact_demand.mpr a)
  exact (z (pay d b m u r v w a t f P j)).elim

#print axioms normalize
#print axioms label
#print axioms prior
#print axioms ordinary
#print axioms size
#print axioms price
#print axioms prices
#print axioms odd_minimum
#print axioms for_label
#print axioms at_active
#print axioms joint_iff
end CollatzConjecture.PowerTriplingWindow
