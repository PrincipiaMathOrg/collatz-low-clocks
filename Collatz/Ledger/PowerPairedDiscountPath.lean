import Collatz.Ledger.PowerPairedDiscountStep

/-!
# Every trit leads to a seven at controlled price

The possible last expansion is absorbed by any one earlier
discount. The path also records the intermediate denied trits.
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
open PowerSixShort (turn)
open PowerPairedSlide (half)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z n e X M : ℕ}


inductive ToSeven (s : Data) : ℕ → ℕ → Prop where
  | stop {a : ℕ} : Break s a → 3*a%8=7 → ToSeven s a a
  | rise {a v : ℕ} : Break s a → Expansion s a v → ToSeven s a (3*weight a)
  | drop {a x z : ℕ} : Break s a → SmallStep s a → Cheaper s a x →
      ToSeven s x z → ToSeven s a z

theorem reaches_seven (d : U s) (b : Break s a) : ∃ z, ToSeven s a z := by
  suffices h : ∀ n a : ℕ, weight a=n → Break s a → ∃ z, ToSeven s a z from
    h _ a rfl b
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a e g
    rcases g.step_or_expand d with q|q|⟨v,w⟩
    · obtain ⟨x,h⟩:=q.discount d
      obtain ⟨z,u⟩:=ih (weight x) (h.2.2.2.trans_eq e) x rfl h.1
      exact ⟨_,.drop g q h u⟩
    · exact ⟨_,.stop g q⟩
    exact ⟨_,.rise g w⟩

theorem Expansion.large (f : Expansion s a v) :
    weight a%32=31 ∧ 31≤weight a ∧ 3*(3*weight a)%32=23 := by
  have j:=f.eqn
  have :=f.shape
  have q:=f.price
  omega

theorem ToSeven.endpt (f : ToSeven s a z) : Break s z ∧ 3*z%8=7 := by
  induction f with
  | stop b o => exact ⟨b,o⟩
  | rise _ e => exact ⟨e.endpt,e.bits⟩
  | drop _ _ _ _ ih => exact ih

theorem ToSeven.cost (f : ToSeven s a z) :
    weight z<weight a ∨ (z=a ∧ 3*a%8=7) ∨
      (z=3*weight a ∧ ∃ v, Expansion s a v) := by
  induction f with
  | stop b o => exact .inr (.inl ⟨rfl,o⟩)
  | rise _ e => exact .inr (.inr ⟨rfl,_,e⟩)
  | drop _ _ h _ ih =>
    have k:=h.2.2.1
    have l:=h.2.2.2
    rcases ih with u|⟨u,_⟩|⟨u,v,e⟩
    · exact .inl (u.trans l)
    · exact .inl (by rwa [u])
    have :=e.large.2.1
    have q:=e.cost
    left
    rw [u]
    omega

theorem ToSeven.cap (f : ToSeven s a z) :
    8*weight z≤9*weight a+1 ∧
    (3*a%8≠7 → 3*a%128≠123 → weight z<weight a) := by
  rcases f.cost with u|⟨u,o⟩|⟨u,v,e⟩
  · exact ⟨by omega,fun _ _ => u⟩
  · rw [u]
    exact ⟨by omega,fun p => False.elim (p o)⟩
  rw [u]
  exact ⟨e.cost.le,fun _ p => False.elim (p e.shape)⟩

theorem Break.to_seven (b : Break s a) (d : U s) :
    ∃ z, ToSeven s a z ∧ Break s z ∧ ¬Grant s z ∧ 3*z%8=7 ∧
      8*weight z≤9*weight a+1 ∧
      (3*a%8≠7 → 3*a%128≠123 → weight z<weight a) := by
  obtain ⟨z,f⟩:=reaches_seven d b
  exact ⟨z,f,f.endpt.1,f.endpt.1.block d,f.endpt.2,f.cap⟩

#print axioms reaches_seven
#print axioms Expansion.large
#print axioms ToSeven.endpt
#print axioms ToSeven.cost
#print axioms ToSeven.cap
#print axioms Break.to_seven
end CollatzConjecture.PowerPairedPropagation
