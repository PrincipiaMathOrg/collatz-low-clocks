import Collatz.Ledger.PowerCycleSources
import Collatz.Ledger.PowerSixteenthRank

/-!
# The cycle comparison at the actual three-profile buyer

The outer induction uses the verified rank and its full demand.
The inner induction needs only an actual reduced leaf call at that
buyer. Its two possible parities lead to two tests at a common x.
-/
namespace CollatzConjecture.PowerCycleReduction
open Row314CommonRank (Below)
open Row314CriticalTransfer (Active)
open PowerPairTransfer (Inv orbit)
open PowerCycleLine (Near Far nearPair)
open PowerCycleSources (Source buyer Step)
open PowerRayState (Stage)
open ThreeHeightSixGateCertificates (Form value)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 66000000
set_option maxRecDepth 95000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {i j : ℕ}

def point (t : ℕ) := 365+729*t

def Odd (P : ℕ → Prop) (t : ℕ) := P (point t) ↔ P (3*point t+2)
def Even (P : ℕ → Prop) (t : ℕ) := P (point t) ↔ P (9*point t-1)

theorem odd_eq (inv : Inv P) (t : ℕ) : Near P (1+2*t) ↔ Odd P t := by
  have l:=orbit inv (f:=⟨1,2⟩) (k:=1) (by decide) nearPair.left t
  have r:=orbit inv (f:=⟨1,2⟩) (k:=1) (by decide) nearPair.right t
  change P (1+729*(1+2*t)) ↔ P (365+729*t) at l
  change P (2+729*(1+2*t)) ↔ P (1097+2187*t) at r
  unfold Odd point
  rw [show 3*(365+729*t)+2=1097+2187*t by omega]
  exact iff_congr l r

theorem even_eq (inv : Inv P) (t : ℕ) : Near P (2+4*t) ↔ Even P t := by
  have l:=orbit inv (f:=⟨2,4⟩) (k:=2) (by decide) nearPair.left t
  have r:=orbit inv (f:=⟨2,4⟩) (k:=2) (by decide) nearPair.right t
  change P (1+729*(2+4*t)) ↔ P (3284+6561*t) at l
  change P (2+729*(2+4*t)) ↔ P (365+729*t) at r
  unfold Even point
  rw [show 9*(365+729*t)-1=3284+6561*t by omega]
  exact (iff_congr l r).trans iff_comm

theorem two_arms (inv : Inv P) (src : Source j i) :
    (∃ t, i=1+2*t ∧ (Near P i ↔ Odd P t)) ∨
    (∃ t, i=2+4*t ∧ (Near P i ↔ Even P t)) := by
  have cut:=(PowerCycleSources.bounds src).2.1
  by_cases o : i%2=1
  · obtain ⟨t,rfl⟩ : ∃ t,i=1+2*t := ⟨i/2,by omega⟩
    exact .inl ⟨t,rfl,odd_eq inv t⟩
  obtain ⟨t,rfl⟩ : ∃ t,i=2+4*t := ⟨i/4,by omega⟩
  exact .inr ⟨t,rfl,even_eq inv t⟩

def At (S : Stage) (P : ℕ → Prop) :=
  ∀ j, S.demand (buyer j) → Below S.level.cost P (buyer j) → Step P j

theorem at_stage (S : Stage) (onrow : ∀ ⦃d⦄, Active S.level.cost d → d%9216=7570) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ At S ReachesOne := by
  constructor
  · intro ok j _ _ i _ _
    have c:=collatz_of_open_steps ok.1 ok.2
    exact iff_of_true (c _ (by omega)) (c _ (by omega))
  intro each
  apply S.open_steps_iff.mpr
  intro d demand below
  have row:=onrow (S.exact_demand.mpr demand)
  obtain ⟨n,rfl⟩ : ∃ n,d=buyer n := ⟨d/9216,by unfold buyer;omega⟩
  apply (PowerSixteenthRank.normalize invariant n).mpr
  exact PowerCycleSources.solve invariant (each n demand below)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    At PowerSixteenthRank.stage ReachesOne :=
  at_stage _ (fun _ a => PowerSixteenthRank.residue a)

def Line (P : ℕ → Prop) := ∀ n, 0<n → n%4≠0 → Near P n

theorem line_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Line ReachesOne := by
  constructor
  · intro ok n _ _
    have c:=collatz_of_open_steps ok.1 ok.2
    exact iff_of_true (c _ (by omega)) (c _ (by omega))
  intro h
  apply open_steps_iff.mpr
  intro j _ _ i src _
  have p:=PowerCycleSources.bounds src
  exact h _ p.1 p.2.1

theorem arms_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, Odd ReachesOne t ∧ Even ReachesOne t := by
  constructor
  · intro ok t
    have h:=line_iff.mp ok
    exact ⟨(odd_eq invariant t).mp (h _ (by omega) (by omega)),
      (even_eq invariant t).mp (h _ (by omega) (by omega))⟩
  intro h
  apply open_steps_iff.mpr
  intro j _ _ i src _
  rcases two_arms invariant src with ⟨t,_,a⟩|⟨t,_,a⟩
  · exact a.mpr (h t).1
  exact a.mpr (h t).2

#print axioms odd_eq
#print axioms even_eq
#print axioms two_arms
#print axioms at_stage
#print axioms open_steps_iff
#print axioms line_iff
#print axioms arms_iff
end CollatzConjecture.PowerCycleReduction
