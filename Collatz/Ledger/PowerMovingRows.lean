import Collatz.Ledger.PowerMovingPositive

/-!
# Excluding simultaneously recurrent blocks from the positive induction
-/

namespace CollatzConjecture.PowerMovingPositive
open PowerMovingIndex (Fits Often)
open PowerPhaseDirection (F Group Lift)
open PowerPhaseRay (Before)
open Row314CriticalTransfer (Inv)
set_option maxHeartbeats 5500000
set_option maxRecDepth 64000

theorem rows (s p : ℕ → ℕ) (M N : ℕ) (f : ∀ i, i<M → Fits (s i) (p i)) :
    ∃ K J, ∀ u : ℕ → ℕ, Often K (fun r =>
      ∀ i, i<M → ∀ j, j<N →
        Return (s i) J (row (s i) (p i) (u i) r) (row (s i) (p i) (u i) (r+(j+1)))) := by
  obtain ⟨K,J,w⟩:=PowerMovingIndex.uniform (fun _ z => z-1) (fun i => 2*p i) M N
    (fun _ _ d => PowerUniformRotation.minus d)
    (fun i h => Nat.mul_pos (by decide) (f i h).1)
  refine ⟨K,J,fun u => ?_⟩
  have fact (i : ℕ) : ∃ a z, Odd z ∧ 1+3^(s i)*u i=2^a*z :=
    Nat.exists_eq_two_pow_mul_odd (by positivity)
  choose a z o e using fact
  exact (w (fun i => 3^(a i+1)*z i) (fun i _ => PowerMovingIndex.odd _ (o i))).map
    (fun _ g i h => block (f i h) (o i) (e i) (g i h))

theorem together (M N : ℕ) :
    ∃ K J, ∀ u : ℕ → ℕ, Often K (fun r =>
      ∀ i, i<M → ∀ j, j<N →
        Return 170 J (row 170 (3^169) (u i) r) (row 170 (3^169) (u i) (r+(j+1)))) :=
  rows _ _ M N (fun _ _ => PowerMovingIndex.common (by decide))

def Needs (v : ℕ) := 0<v ∧ ¬4∣v ∧ ¬Earlier 170 v
def Demand (P : ℕ → Prop) := ∀ v, Needs v → Before P v → F P v →
  ∃ r, r<3 ∧ Group P r (2*v)

private theorem invariant : Inv ReachesOne := fun n =>
  (reachesOne_iff_shortcut n).trans
    ((shortcutReachesOne_step_iff n).symm.trans (reachesOne_iff_shortcut _).symm)

theorem induction {P : ℕ → Prop} (i : Inv P) (d : Demand P) (v : ℕ) : Lift P v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases b : v=0
    · subst v;simp [Lift]
    by_cases g : 4∣v
    · obtain ⟨w,rfl⟩:=g
      exact PowerPhaseRay.small i (ih (3*w) (by omega))
    have p : 0<v := by omega
    have l : Before P v := fun w _ h => ih w h
    by_cases h : Earlier 170 v
    · exact paid i h l
    intro a
    obtain ⟨r,t,c⟩:=d v ⟨p,g,h⟩ l a
    exact PowerPhaseDirection.lift i p t c a

theorem sufficient (d : Demand ReachesOne) : NoNontrivialCycle ∧ NoDivergentOrbit :=
  PowerHart.up (PowerPhaseRay.up invariant (induction invariant d))

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ P : ℕ → Prop, Inv P → Demand P := by
  refine ⟨fun ok P i v l => ?_,fun d => sufficient (d _ invariant)⟩
  exact PowerPhaseRay.open_steps_iff.mp ok P i v l.1 l.2.1

theorem excludes {u v J : ℕ} (g : Return 170 J u v) :
    0<v ∧ ¬4∣v ∧ ¬Needs v :=
  ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) g.1,primitive g,fun l => l.2.2 ⟨u,J,g⟩⟩

#print axioms rows
#print axioms together
#print axioms induction
#print axioms sufficient
#print axioms open_steps_iff
#print axioms excludes
end CollatzConjecture.PowerMovingPositive
