import Collatz.Ledger.PowerPairedHighWitness

/-!
# Two simultaneous prices for the same paired comparison

The delayed rule can be useful even when the first witness is forced
by m itself. When the first witness is above m the two prices coincide.
All trit, adjacent and physical prices stay strict and unchanged.
-/
namespace CollatzConjecture.PowerPairedHigh
open PowerShortWitness (Missing)
open PowerAdjacentRules (Slot)
open PowerAdjacentRoom (Anchor Balance Bridge Output Walk Strict)
open PowerPairedHeight (Common Derive Allowed Early Win)
open PowerPairedStrict (Retain)
open PowerPairedUnit (Front Later index)
open PowerPhaseBoundary (Demand)
open PowerTwinPrice (Site Buy)
open PowerSquareFirst (Limit)
open PowerInterior (Residual)
set_option maxHeartbeats 5600000
set_option maxRecDepth 65000

inductive Reach (d b x z m : ℕ) (t : Slot → ℕ) (w v : ℕ) : ℕ → Prop where
  | earlier {n} : Derive d b x z m t w n → Reach d b x z m t w v n
  | high : Reach d b x z m t w v v
  | high3 : Reach d b x z m t w v (3*v)
  | walk {n l} : Reach d b x z m t w v n → Walk d b x z t n l → Reach d b x z m t w v l
  | join {r} : r%2=1 → (r<w ∨ (m ≤ r ∧ r<v)) →
      Reach d b x z m t w v r → Reach d b x z m t w v (3*r) →
      Reach d b x z m t w v (6*r+1)

def Cross (d b x z m : ℕ) (t : Slot → ℕ) (w v : ℕ) :=
  ∃ n, (Output x z m t n ∨ n=6*w+1 ∨ n=6*v+1) ∧ Reach d b x z m t w v n

structure Both (m x : ℕ) (t : Slot → ℕ) (w v : ℕ) : Prop extends Retain m w x where
  shape : (Front m x t ∧ index t=6*w+1) ∨ Later m w x t
  high : Large m v
  order : w < m ∨ w=v

variable {d b a y x z h k l j m w v r n : ℕ} {t : Slot → ℕ}

theorem old (q : Win d b x z m t w) (v : ℕ) : Cross d b x z m t w v := by
  obtain ⟨n,o,g⟩:=q
  exact ⟨n,o.imp_right Or.inl,.earlier g⟩

theorem reach_sound (q : Reach d b x z m t w v n)
    (s : Missing (Common d b x z m t) w) (p : Early (Common d b x z m t) w)
    (g : Missing (Common d b x z m t) v) (l : Band (Common d b x z m t) m v) :
    Common d b x z m t n := by
  induction q with
  | earlier f => exact f.sound s p
  | high => exact g.start
  | high3 => exact g.last
  | walk _ f ih => exact ih.move f.sound
  | join o a _ _ c e =>
    rcases a with b|⟨i,j⟩
    · exact p _ o b c e
    exact l _ o i j c e

theorem blocked (no : ¬Bridge d b x z m t)
    (s : Missing (Common d b x z m t) w) (p : Early (Common d b x z m t) w)
    (g : Missing (Common d b x z m t) v) (l : Band (Common d b x z m t) m v) :
    ¬Cross d b x z m t w v := by
  rintro ⟨n,q,h⟩
  have f:=reach_sound h s p g l
  rcases q with a|rfl|rfl
  · exact Common.out no a f
  · exact s.middle f
  exact g.middle f

theorem order {P : ℕ → Prop} (s : Missing P w) (p : Early P w)
    (g : Missing P v) (l : Band P m v) : w < m ∨ w=v := by
  have a : w ≤ v := le_of_not_gt fun b => g.middle (p v g.odd b g.start g.last)
  by_cases c : m ≤ w
  · have e : v ≤ w := le_of_not_gt fun b => s.middle (l w s.odd c b s.start s.last)
    exact .inr (le_antisymm a e)
  exact .inl (by omega)

theorem simultaneous (f : Anchor d b a y x z t m) (c : Balance d b a x z m t)
    (no : ¬Bridge d b x z m t) :
    ∃ w v, Both m x t w v ∧ ¬Cross d b x z m t w v := by
  have hi:=f.price.high
  have o:=f.price.shape.bits
  have i:=(Common.strict (d:=d) (b:=b) (x:=x) (z:=z) (t:=t) (m:=m) (by omega)).1.inv
  have h:=Common.first (by omega) no
  obtain ⟨w,p,s,g⟩:=PowerPairedHeight.select i h
  obtain ⟨v,k,r,l⟩:=select i h
  have n:=PowerPairedHeight.blocked no s g
  have a₀:=PowerPairedStrict.retain (by omega) c.min_up p n
  have b₀:=PowerPairedUnit.cases_of_failure (by omega) (f.price.valid _) a₀ n
  refine ⟨w,v,⟨a₀,?_,k,order s g r l⟩,blocked no s g r l⟩
  rcases b₀ with q|q
  · left
    have j:=PowerPairedUnit.fixed (by omega) (f.price.valid _) p n
    have t₀:=q.2.2
    unfold PowerPairedUnit.tip at j
    exact ⟨q,by omega⟩
  exact .inr q

theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b a y x z h v k l j t m w u, Demand d → Site d b a y x z h v k l j →
      Limit d b a x z h v k l → Anchor d b a y x z t m → Balance d b a x z m t →
      Residual x z m t → x≤203*m → z≤769*m → Both m x t w u →
      Buy d b a x z v k j ∨ Cross d b x z m t w u := by
  constructor
  · intro ok d b a y x z h v k l j t m w u g s e f c r p q i
    exact ((PowerPairedStrict.joint_iff.mp ok) _ _ _ _ _ _ _ _ _ _ _ _ _ _ g s e f c r p q
      i.toRetain).imp_right fun h => old h u
  intro solve
  apply PowerInterior.joint_iff.mpr
  intro d b a y x z h v k l j t m g s e f c r
  by_cases no : Bridge d b x z m t
  · exact .inr no
  have hi:=f.price.high
  have st : Strict d b x z t (Common d b x z m t) := Common.strict (by omega)
  have fst:=Common.first (by omega) no
  have p : x≤203*m := le_of_not_gt fun h =>
    fst.missing (PowerInterior.cheap st (by omega) (.inl h))
  have q : z≤769*m := le_of_not_gt fun h =>
    fst.missing (PowerInterior.cheap st (by omega) (.inr (.inl h)))
  obtain ⟨w,u,k₀,n⟩:=simultaneous f c no
  exact .inl ((solve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g s e f c r p q k₀).resolve_right n)

#print axioms old
#print axioms reach_sound
#print axioms blocked
#print axioms order
#print axioms simultaneous
#print axioms joint_iff
end CollatzConjecture.PowerPairedHigh
