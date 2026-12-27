import Collatz.Community.Ledger.Row314ComparisonExtension

namespace CollatzConjecture.Row314FiniteWitness
open Row314ComparisonExtension (Rule Series Allowed Same Key extend allowed_iff)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

variable {R : Rule} {P : ℕ → Prop} {F : Series} {x y i j : ℕ}

def Union (R : Rule) (F : Series) (x z : ℕ) : Prop :=
  ∃ k, Same (extend R F k) x z

theorem union_allowed (R : Rule) (F : Series) (x : ℕ) : Allowed R (Union R F x) := by
  have pair (a b : ℕ) (h : Same R a b) : Union R F x a ↔ Union R F x b := by
    constructor
    · rintro ⟨k,hit⟩
      exact ⟨k,hit.chain (h.up F k)⟩
    rintro ⟨k,hit⟩
    exact ⟨k,hit.chain (h.rev.up F k)⟩
  exact ⟨fun z => pair _ _ (fun _ c => c.1 z),
    fun a b r => pair _ _ (fun _ c => c.2 a b r)⟩

theorem union_satisfies (R : Rule) (F : Series) (x i : ℕ) :
    F.At (Union R F x) i := by
  have edge (k : ℕ) : Same (extend R F (k+i+1)) (F.left i) (F.right i) :=
    fun _ a => (allowed_iff.mp a).2 i (by omega)
  constructor
  · rintro ⟨k,hit⟩
    exact ⟨k+i+1,(hit.later (by omega : k≤k+i+1)).chain (edge k)⟩
  rintro ⟨k,hit⟩
  exact ⟨k+i+1,(hit.later (by omega : k≤k+i+1)).chain (edge k).rev⟩

/-- Compactness for equalities of labels. No numerical radius or
computability of the comparison list is assumed. -/
theorem finite (sufficesFor : ∀ P, Allowed R P → (∀ i, F.At P i) → (P x ↔ P y)) :
    ∃ k, Same (extend R F (k+1)) x y := by
  have conclusion := sufficesFor _ (union_allowed R F x) (union_satisfies R F x)
  obtain ⟨k,hit⟩ := conclusion.mp ⟨0,Same.refl _ _⟩
  exact ⟨k,hit.later (Nat.le_succ k)⟩

theorem unique (apart : ¬Same R x y)
    (sufficesFor : ∀ P, Allowed R P → (∀ i, F.At P i) → (P x ↔ P y)) :
    ∃! n, Key R x y F n := by
  obtain ⟨k,done⟩ := finite sufficesFor
  obtain ⟨i,_,key⟩ := Row314ComparisonExtension.select apart done
  exact ⟨i,key,fun j other => other.unique key⟩

def Complete (S : ℕ → Prop) : Prop :=
  ∀ P : ℕ → Prop, Inv P → (∀ c, S c → Q P c) → ∀ z, 0<z → (P z ↔ P 1)

noncomputable def series (S : ℕ → Prop) : Series := by
  classical
  exact ⟨id,fun i => if S i then 9*i-1 else i⟩

variable {S : ℕ → Prop}

theorem at_iff : (series S).At P i ↔ (S i → Q P i) := by
  classical
  by_cases hit : S i
  · simp [Series.At,series,hit,Q]
  simp [Series.At,series,hit]

theorem before : Allowed (extend R (series S) i) P ↔
    Allowed R P ∧ ∀ j, j < i → S j → Q P j := by
  rw [allowed_iff]
  exact and_congr_right (fun _ =>
    ⟨fun h j lt => at_iff.mp (h j lt),fun h j lt => at_iff.mpr (h j lt)⟩)

theorem member (k : Key R x y (series S) i) : S i := by
  by_contra no
  apply k.apart
  intro P a
  exact (k.agreement a).mpr (at_iff.mpr (fun h => (no h).elim))

theorem select (complete : Complete S) (xp : 0<x) (yp : 0<y) (apart : ¬Same R x y) :
    ∃! i, Key R x y (series S) i := by
  apply unique apart
  intro P a all
  have const := complete P a.1 (fun j => at_iff.mp (all j))
  exact (const _ xp).trans (const _ yp).symm

theorem agreement (k : Key R x y (series S) i) (a : Allowed (extend R (series S) i) P) :
    (P x ↔ P y) ↔ Q P i := by
  rw [k.agreement a,at_iff]
  exact ⟨fun f => f (member k),fun h _ => h⟩

#print axioms finite
#print axioms unique
#print axioms member
#print axioms select
#print axioms agreement
end CollatzConjecture.Row314FiniteWitness
