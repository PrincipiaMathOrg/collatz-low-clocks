import Collatz.Ledger.PowerInteriorReturn
import Collatz.Ledger.PowerAdjacentBoundary

/-!
# Exclude internal-halving meetings at the six simultaneous prices

The same physical rank, both directed trit tests and all six
strict adjacent tests remain available. An arithmetic test on an
output can be paid from any of four already funded intervals.
-/
namespace CollatzConjecture.PowerInterior
open PowerAdjacentRoom (Input Output Bridge Walk Strict Anchor Balance path_iff)
open PowerAdjacentRules (Slot)
open PowerTwinPrice (Site Buy)
open PowerSquareFirst (Limit)
open PowerPhaseBoundary (Demand)
set_option maxHeartbeats 4800000
set_option maxRecDepth 65000

variable {d b a y x z m N C i j h v k l : ℕ} {t : Slot → ℕ} {P : ℕ → Prop}

/-- Uniformly affordable at one of the existing strict prefixes. -/
def Within (x z m C N : ℕ) :=
  ∀ u, 0 < u → C*u < N →
    u < m ∨ 203*u < x ∨ 769*u < z ∨ 40*u < 9*min x z

def Residual (x z m : ℕ) (t : Slot → ℕ) :=
  ∀ N C, Output x z m t N → Within x z m C N → ¬Pattern C N

theorem cheap (g : Strict d b x z t P) (p : 0 < i)
    (h : 203*i < x ∨ 769*i < z ∨ 40*i < 9*min x z) : P i := by
  have r : PowerTritFirst.Prior P x := fun _ w o => g.1.up _ o (by omega)
  have s : PowerReverseFirst.Prior P z := fun _ w o => g.1.down _ o (by omega)
  rcases h with h|h|h
  · exact PowerTritFirst.interval g.1.inv g.1.one r p h
  · exact PowerReverseFirst.interval g.1.inv g.1.one s p h
  exact PowerSquareFirst.interval g.1.inv g.1.one (PowerSquareFirst.both r s) p h

theorem bridge (w : 1 < m) (out : Output x z m t N)
    (price : Within x z m C N) (g : Drop C N) : Bridge d b x z m t := by
  obtain ⟨u,r,s,p,f,e⟩:=g
  have k (P : ℕ → Prop) (l : Strict d b x z t P) (v : P u) : P N := by
    apply (PowerLeftRay.iterate l.1.inv s N).mpr
    rw [← e]
    exact (PowerLeftRay.iterate l.1.inv r u).mp v
  rcases price u p f with h|h
  · exact ⟨u,N,.inl ⟨p,h⟩,out,path_iff.mp k⟩
  exact ⟨1,N,.inl ⟨by decide,w⟩,out,path_iff.mp (fun P l _ => k P l (cheap l p h))⟩

theorem Residual.main (g : Residual x z m t) : ¬Pattern 1 m :=
  g _ _ (.inr (.inr (.inl rfl))) (fun _ _ w => .inl (by omega))

theorem Residual.up (g : Residual x z m t) : ¬Pattern 5481 (27*x) :=
  g _ _ (.inl rfl) (fun _ _ w => .inr (.inl (by omega)))

theorem Residual.down (g : Residual x z m t) : ¬Pattern 6921 (9*z) :=
  g _ _ (.inr (.inl rfl)) (fun _ _ w => .inr (.inr (.inl (by omega))))

theorem Residual.firstUp (g : Residual x z m t) (p : x≤z) : ¬Pattern 120 (27*x) :=
  g _ _ (.inl rfl) (fun _ _ w => .inr (.inr (.inr (by omega))))

theorem Residual.firstDown (g : Residual x z m t) (p : z≤x) : ¬Pattern 40 (9*z) :=
  g _ _ (.inr (.inl rfl)) (fun _ _ w => .inr (.inr (.inr (by omega))))

theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b a y x z h v k l j t m, Demand d → Site d b a y x z h v k l j →
      Limit d b a x z h v k l → Anchor d b a y x z t m → Balance d b a x z m t →
      Residual x z m t → Buy d b a x z v k j ∨ Bridge d b x z m t := by
  rw [PowerAdjacentRoom.joint_iff]
  constructor
  · exact fun f d b a y x z h v k l j t m u s r g p _ => f d b a y x z h v k l j t m u s r g p
  intro f d b a y x z h v k l j t m u s r g p
  by_cases e : Bridge d b x z m t
  · exact .inr e
  have q:=g.price.high
  exact f d b a y x z h v k l j t m u s r g p (fun _ _ out price test =>
    e (bridge (by omega) out price test.drop))

#print axioms cheap
#print axioms bridge
#print axioms Residual.main
#print axioms Residual.up
#print axioms Residual.down
#print axioms Residual.firstUp
#print axioms Residual.firstDown
#print axioms joint_iff
end CollatzConjecture.PowerInterior
