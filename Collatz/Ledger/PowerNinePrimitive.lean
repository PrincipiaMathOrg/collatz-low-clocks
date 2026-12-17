import Collatz.Ledger.PowerNineTwo

/-!
# Removing a directed path of earlier odd-nine requests

At a fixed buyer, a smaller helper must already be received there or
be covered by the existing paid interval. The second theorem uses
the separate criterion on all low positive indices, where every
smaller low positive index is available.
-/
namespace CollatzConjecture.PowerNinePrimitive
open PowerPairTransfer (Inv Call Plan atEnd fits substitute orbit price sub_value)
open PowerPairDirected (Run path pass walk_failure)
open PowerHeightNineReverse (second unit normalize)
open PowerNineFlow (Up)
open PowerNineTwo (Received)
open PowerHeightNine (Close)
open PowerHeightSlice (buyer)
open PowerThirtySecondRank (Demand rank)
open Row314CommonRank (Below)
open ThreeHeightSixGateCertificates (Form value)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 72000000
set_option maxRecDepth 72000

def shift : Plan := ⟨second,second,⟨0,1⟩⟩
def Low (t : ℕ) := 0<t ∧ t%256≠179 ∧ t%256≠223

def Covered (R : ℕ → Prop) (t : ℕ) :=
  ∃ (f : Form) (k m : ℕ) (cs : List Call), 0<f.slope ∧ t=value f m ∧
    pass shift f k cs=true ∧ ∀ c ∈ cs, 0<c.index.slope ∧ R (value c.index m)

def Ready (n t : ℕ) := Received n t ∨ Close (buyer n) t
def Residual (n t : ℕ) :=
  Received n t ∧ ¬Close (buyer n) t ∧ ¬Covered (Ready n) t
def At (P : ℕ → Prop) := ∀ n, Demand (buyer n) → Below rank P (buyer n) →
  ∀ t, Residual n t → Up P t

variable {P R : ℕ → Prop} {n t : ℕ} {f : Form} {k : ℕ} {cs : List Call}

theorem present (inv : Inv P) (t : ℕ) : Up P t ↔ Run second P t := by
  obtain ⟨a,b⟩:=normalize inv t
  exact imp_congr a b

theorem reduce (inv : Inv P) (h : Covered R t) (bad : ¬Up P t) :
    ∃ s, 0<s ∧ s<t ∧ R s ∧ ¬Up P s := by
  obtain ⟨f,k,m,cs,_,rfl,ok,keep⟩:=h
  have div : 2^k ∣ f.slope := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have l:=orbit inv div second.left m
  have r:=orbit inv div second.right m
  have miss : ¬Run second P (value f m) := fun a => bad ((present inv _).mpr a)
  obtain ⟨c,mem,fit,z⟩:=walk_failure inv m (Bool.and_eq_true_iff.mp ok).2
    (fun g => miss (fun a => r.mpr (g (l.mp a))))
  have fee:=price fit m
  rw [sub_value] at fee
  change 0<value c.index m ∧ value c.index m<0+1*value f m at fee
  rw [Nat.one_mul,Nat.zero_add] at fee
  exact ⟨_,fee.1,fee.2,(keep c mem).2,fun a => z ((present inv _).mp a)⟩

theorem merged (p : 0<f.slope) (eq : pass shift f k []=true) (R : ℕ → Prop) (m : ℕ) :
    Covered R (value f m) :=
  ⟨f,k,m,[],p,rfl,eq,by simp⟩

theorem within (inv : Inv P) (h : At P) : PowerNineTwo.At Up P := by
  intro n d below t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro a far
    by_cases v : Covered (Ready n) t
    · by_contra bad
      obtain ⟨s,_,lt,b,z⟩:=reduce inv v bad
      by_cases paid : Close (buyer n) s
      · exact z (PowerHeightNine.paid inv d below paid).mp
      exact z (ih s lt (b.resolve_right paid) paid)
    exact h n d below t ⟨a,far,v⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ At ReachesOne := by
  constructor
  · intro ok _ _ _ t _
    exact (PowerHeightNine.all_of_open ok t).mp
  intro h
  exact PowerHeightNine.open_steps_iff.mpr (PowerHeightNineDirected.forward invariant
    (PowerNineTwo.collect (R:=Up) (fun _ _ e => e.mp) PowerNineLevel.forward invariant
      (within invariant h)))

theorem residual_bounds (h : Residual n t) :
    Low t ∧ unit t < 2^176*buyer n := by
  obtain ⟨p,b,x,y⟩:=PowerNineTwo.bounds h.1
  exact ⟨⟨p,x,y⟩,b⟩

theorem solve (inv : Inv P) (h : ∀ t, Low t → ¬Covered Low t → Up P t) :
    ∀ t, Low t → Up P t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro low
    by_cases a : Covered Low t
    · by_contra bad
      obtain ⟨s,_,lt,b,z⟩:=reduce inv a bad
      exact z (ih _ lt b)
    exact h _ low a

theorem uniform_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, Low t → ¬Covered Low t → Up ReachesOne t := by
  constructor
  · intro ok t _ _
    exact (PowerHeightNine.all_of_open ok t).mp
  intro h
  exact PowerNineTwo.forward_iff.mpr (fun t a b c => solve invariant h t ⟨a,b,c⟩)

theorem mandatory (inv : Inv P) (bad : ¬Up P t) (p : Low t) :
    ∃ s, s≤t ∧ Low s ∧ ¬Covered Low s ∧ ¬Up P s := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases a : Covered Low t
    · obtain ⟨s,_,lt,b,z⟩:=reduce inv a bad
      obtain ⟨j,f,g⟩:=ih s lt z b
      exact ⟨j,f.trans lt.le,g⟩
    exact ⟨t,le_rfl,p,a,bad⟩

#print axioms present
#print axioms reduce
#print axioms merged
#print axioms within
#print axioms open_steps_iff
#print axioms residual_bounds
#print axioms solve
#print axioms uniform_iff
#print axioms mandatory
end CollatzConjecture.PowerNinePrimitive
