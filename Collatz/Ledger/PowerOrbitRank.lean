import Collatz.Ledger.PowerHeightFloor
import Collatz.Ledger.Row314OrbitSource

/-!
# The cheapest prior price at the smallest representative

Two comparisons may have the same two orbit components in either order.
Choose the smallest physical address within a prescribed region for each
such pair. Only the chosen address can be active. A comparison at any
other address uses its representative strictly below its new price.

The pullback to the original caller works for every lower-price hypothesis,
including a hypothesis about a different label from the one witnessing
activity. This retains the physical floor with zero extra binary digits.
-/
namespace CollatzConjecture.PowerOrbitRank
open Row314OrbitSource (Orbit)
open Row314CriticalTransfer (Active Valid Inv Distinct Link)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

variable {x y z b c d k : ℕ} {P : ℕ → Prop} {W : ℕ → ℕ}

def Match (x y : ℕ) : Prop :=
  (Orbit x y ∧ Orbit (9*x-1) (9*y-1)) ∨ (Orbit x (9*y-1) ∧ Orbit (9*x-1) y)

theorem Match.chain (a : Match x y) (b : Match y z) : Match x z := by
  rcases a with ⟨e,f⟩|⟨e,f⟩ <;> rcases b with ⟨g,h⟩|⟨g,h⟩
  · exact .inl ⟨e.chain g,f.chain h⟩
  · exact .inr ⟨e.chain g,f.chain h⟩
  · exact .inr ⟨e.chain h,f.chain g⟩
  exact .inl ⟨e.chain h,f.chain g⟩

theorem Match.labels (a : Match x y) (inv : Inv P) : Q P x ↔ Q P y := by
  rcases a with ⟨e,f⟩|⟨e,f⟩
  · exact iff_congr (e.labels inv) (f.labels inv)
  exact (iff_congr (e.labels inv) (f.labels inv)).trans iff_comm

structure Region where
  keep : ℕ → Prop
  valid : ∀ ⦃x⦄, keep x → Valid x

namespace Region
variable (R : Region)

def Related (x y : ℕ) := x=y ∨ R.keep x ∧ R.keep y ∧ Match x y

theorem exists_related (x : ℕ) : ∃ y, R.Related x y := ⟨x,Or.inl rfl⟩

noncomputable def rep (x : ℕ) : ℕ := by
  classical
  exact Nat.find (R.exists_related x)

theorem related (x : ℕ) : R.Related x (R.rep x) := by
  classical
  exact Nat.find_spec (R.exists_related x)

theorem least (a : R.Related x y) : R.rep x ≤ y := by
  classical
  exact Nat.find_min' (R.exists_related x) a

theorem small (x : ℕ) : R.rep x ≤ x := R.least (.inl rfl)

theorem fixed (x : ℕ) : R.rep (R.rep x)=R.rep x := by
  apply le_antisymm (R.small _)
  apply R.least
  rcases R.related x with h|⟨p,_,a⟩
  · exact .inl (h.trans (congrArg R.rep h))
  rcases R.related (R.rep x) with h|⟨_,q,b⟩
  · rw [←h]
    exact R.related x
  exact .inr ⟨p,q,a.chain b⟩

theorem stays (a : R.keep x) : R.keep (R.rep x) := by
  rcases R.related x with h|h
  · exact h ▸ a
  exact h.2.1

theorem valid_rep (a : Valid x) : Valid (R.rep x) := by
  rcases R.related x with h|h
  · exact h ▸ a
  exact R.valid h.2.1

theorem same (inv : Inv P) (x : ℕ) : Q P x ↔ Q P (R.rep x) := by
  rcases R.related x with h|h
  · rw [←h]
  exact h.2.2.labels inv

def Bid (W : ℕ → ℕ) (d k : ℕ) :=
  k=2*W d+1 ∨ ∃ b, Valid b ∧ R.rep b=d ∧ k=2*W b

theorem exists_bid (W : ℕ → ℕ) (d : ℕ) : ∃ k, R.Bid W d k :=
  ⟨_,.inl rfl⟩

noncomputable def price (W : ℕ → ℕ) (d : ℕ) : ℕ := by
  classical
  exact Nat.find (R.exists_bid W d)

theorem chosen (W : ℕ → ℕ) (d : ℕ) : R.Bid W d (R.price W d) := by
  classical
  exact Nat.find_spec (R.exists_bid W d)

theorem best (h : R.Bid W d k) : R.price W d ≤ k := by
  classical
  exact Nat.find_min' (R.exists_bid W d) h

theorem ceiling (W : ℕ → ℕ) (d : ℕ) : R.price W d ≤ 2*W d+1 := R.best (.inl rfl)

theorem offer (W : ℕ → ℕ) (a : Valid b) : R.price W (R.rep b) ≤ 2*W b :=
  R.best (.inr ⟨b,a,rfl,rfl⟩)

theorem direct (a : Valid d) (h : R.rep d≠d) :
    R.price W (R.rep d)<R.price W d := by
  rcases R.chosen W d with e|⟨b,_,rfl,_⟩
  · have := R.offer W a
    omega
  exact (h (R.fixed b)).elim

theorem pay (a : Valid d) (h : R.rep d≠d) (inv : Inv P) (low : Below (R.price W) P d) :
    Q P d := by
  have v:=R.valid_rep a
  exact (R.same inv d).mpr (low _ v.1 v.2 (R.direct a h))

theorem to_old (low : Below (R.price W) P d) (e : R.price W d=2*W b) :
    Below W P b := by
  intro c p q lt
  have := R.ceiling W c
  exact low c p q (by omega)

theorem to_new (inv : Inv P) (low : Below W P b) (p : R.price W d ≤ 2*W b) :
    Below (R.price W) P d := by
  intro c cp cu lt
  rcases R.chosen W c with e|⟨x,v,rfl,e⟩
  · exact low c cp cu (by omega)
  exact (R.same inv x).mp (low x v.1 v.2 (by omega))

theorem lift_active (a : Active W b) :
    Active (R.price W) (R.rep b) ∧ R.price W (R.rep b)=2*W b := by
  obtain ⟨v,P,inv,l,miss⟩:=a
  have ce:=R.offer W v
  have lo:=R.to_new inv l ce
  have bad : ¬Q P (R.rep b) := fun g => miss ((R.same inv b).mpr g)
  have ok:=R.valid_rep v
  refine ⟨⟨ok,P,inv,lo,bad⟩,le_antisymm ce ?_⟩
  by_contra! lt
  apply bad
  rcases R.chosen W (R.rep b) with e|⟨x,u,z,e⟩
  · exact l _ ok.1 ok.2 (by omega)
  rw [←z]
  exact (R.same inv x).mp (l x u.1 u.2 (by omega))

theorem must_fix (a : Active (R.price W) d) : R.rep d=d := by
  obtain ⟨v,P,inv,l,bad⟩:=a
  by_contra n
  exact bad (R.pay v n inv l)

theorem original (a : Active (R.price W) d) :
    ∃ b, Active W b ∧ R.rep b=d ∧ R.price W d=2*W b := by
  have u:=R.must_fix a
  obtain ⟨v,P,inv,l,bad⟩:=a
  rcases R.chosen W d with h|⟨b,p,rfl,h⟩
  · have z:=R.offer W v
    rw [u] at z
    omega
  exact ⟨b,⟨p,P,inv,R.to_old l h,fun e=>bad ((R.same inv b).mp e)⟩,rfl,h⟩

theorem active_iff : Active (R.price W) d ↔ ∃ b, Active W b ∧ R.rep b=d := by
  constructor
  · intro h
    obtain ⟨b,a,p,_⟩:=R.original h
    exact ⟨b,a,p⟩
  rintro ⟨b,a,rfl⟩
  exact (R.lift_active a).1

theorem distinct (s : Distinct W) : Distinct (R.price W) := by
  intro b c a g eq
  obtain ⟨x,t,rfl,l⟩:=R.original a
  obtain ⟨y,u,rfl,r⟩:=R.original g
  exact congrArg R.rep (s t u (by omega))

theorem no_smaller (a : Active (R.price W) d) (h : R.Related d c) : d ≤ c :=
  (R.must_fix a) ▸ R.least h

theorem back (W : ℕ → ℕ) : PowerHeightFloor.Back (R.price W) W 0 := by
  intro d a P low
  obtain ⟨b,v,rfl,e⟩:=R.original a
  exact ⟨b,v,R.to_old low e,by simpa using R.small b⟩

end Region
#print axioms Match.chain
#print axioms Match.labels
#print axioms Region.fixed
#print axioms Region.direct
#print axioms Region.pay
#print axioms Region.to_old
#print axioms Region.to_new
#print axioms Region.lift_active
#print axioms Region.original
#print axioms Region.active_iff
#print axioms Region.distinct
#print axioms Region.no_smaller
#print axioms Region.back
end CollatzConjecture.PowerOrbitRank
