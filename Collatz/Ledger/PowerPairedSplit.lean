import Collatz.Ledger.PowerPairedLow

/-!
# One original crossing, one additional source, or a genuine join

Retain every strict price and the uniform height restriction. The only
remaining cases requiring nested joins are on m = 15 mod 48.
-/
namespace CollatzConjecture.PowerPairedUnit
open PowerAdjacentRules (Slot)
open PowerAdjacentRoom (Balance Anchor Bridge)
open PowerPairedHeight (Win)
open PowerPairedStrict (Retain)
open PowerPhaseBoundary (Demand)
open PowerTwinPrice (Site Buy)
open PowerSquareFirst (Limit)
open PowerInterior (Residual)
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000

variable {d b x z m w : ℕ} {t : Slot → ℕ}

/-- The original configuration determines w in the first case. -/
def Front (m x : ℕ) (t : Slot → ℕ) :=
  Retain m (index t/6) x ∧ index t=6*(index t/6)+1 ∧ index t<next m

structure Later (m w x : ℕ) (t : Slot → ℕ) : Prop extends Retain m w x where
  slot : index t=next m
  after : next m<6*w+1
  classes : m%48=15 ∨ (m%192=39 ∧ 32*w ≤ 9*m+1)

/-- Only the third goal needs a two-premise derivation. -/
def Tasks (d b x z m : ℕ) (t : Slot → ℕ) :=
  (Front m x t → Bridge d b x z m t) ∧
  (∀ w, Later m w x t → 3*w < m → Flat d b x z m t w) ∧
  (∀ w, Later m w x t → m ≤ 3*w → m%48=15 → Win d b x z m t w)

theorem cases_of_failure (hi : 1 < m) (a : PowerAdjacentWalk.In low.1 (t low))
    (f : Retain m w x) (no : ¬Win d b x z m t w) :
    Front m x t ∨ Later m w x t := by
  have r:=PowerPairedStrict.room hi no
  have s:=PowerPairedStrict.miss f.toAllowed no
  have o:=(PowerTriplingBand.at_first r.inv r.first).bits
  have j:=fixed hi a f.toAllowed no
  have u:=least r.inv r.first r.early s
  by_cases e : 6*w+1<next m
  · left
    have g : index t=6*w+1 := j.trans (min_eq_left e.le)
    have k : index t/6=w := by omega
    exact ⟨by rw [k];exact f,by omega,by omega⟩
  have p : next m<6*w+1 := by unfold next at e ⊢;omega
  have y : tip m w=next m := min_eq_right p.le
  rw [y] at u j
  have c : m%3=0 := by
    by_contra h
    exact r.first.missing (u.below m h (by unfold next;omega))
  refine .inr ⟨f,j,p,?_⟩
  rcases shape r.inv u with h|h
  · left
    unfold next at h
    omega
  have q:=second r.inv r.first r.early u le_rfl h
  unfold next at h q
  right
  constructor <;> omega

theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b a y x z h v k l j t m, Demand d → Site d b a y x z h v k l j →
      Limit d b a x z h v k l → Anchor d b a y x z t m → Balance d b a x z m t →
      Residual x z m t → x≤203*m → z≤769*m →
      Buy d b a x z v k j ∨ Tasks d b x z m t := by
  rw [PowerPairedStrict.joint_iff]
  constructor
  · intro ok d b a y x z h v k l j t m g s e f c r p q
    by_cases no : Buy d b a x z v k j
    · exact .inl no
    have hi:=f.price.high
    have o:=f.price.shape.bits
    have pay (w : ℕ) (w₀ : Retain m w x) :=
      (ok d b a y x z h v k l j t m w g s e f c r p q w₀).resolve_left no
    refine .inr ⟨?_,?_,fun _ l _ _ => pay _ l.toRetain⟩
    · intro i
      exact (first_iff (by omega) (by omega) (f.price.valid low) i.2.1).mp (pay _ i.1)
    intro w l y₀
    exact (flat_iff l.odd y₀).mp (pay _ l.toRetain)
  intro solve d b a y x z h v k l j t m w g s e f c r p q i
  rcases solve _ _ _ _ _ _ _ _ _ _ _ _ _ g s e f c r p q with buy|go
  · exact .inl buy
  right
  by_contra no
  have hi:=f.price.high
  rcases cases_of_failure (by omega) (f.price.valid low) i no with a₀|a₀
  · exact no (of_bridge (go.1 a₀) w)
  rcases lt_or_ge (3*w) m with v₀|v₀
  · exact no ((flat_iff i.odd v₀).mpr (go.2.1 _ a₀ v₀))
  have d₀:=a₀.classes
  exact no (go.2.2 _ a₀ v₀ (by omega))

#print axioms cases_of_failure
#print axioms joint_iff
end CollatzConjecture.PowerPairedUnit
