import Collatz.Ledger.PowerSignedBasin
import Collatz.Ledger.PowerSignedEntry
import Collatz.Ledger.PowerDoorTree

/-!
# A single cofactor family forces all invariant comparisons

For L(3^k u) the ordinary forward clocks on the two terminal arms
give x = 3^(40+k)u - 1 and 9x+4. In particular the ternary depth
may be chosen in advance and made arbitrarily large.
-/
namespace CollatzConjecture.PowerLeftRay
open PowerSignedHart (Step)
open PowerSignedEntry (Cycle lift laps)
open PowerCofactorJoins (left first_iff A B)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 58000
set_option maxHeartbeats 18000000

variable {P : ℕ → Prop} {u s k x y : ℕ}

theorem iterate (inv : Inv P) (i n : ℕ) : P n ↔ P (shortcutStep^[i] n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (ih _)

theorem first_clock (p : 0 < u) : (shortcutStep^[40]) (A u)+1 = 3^40*u := by
  have h:=lift (m:=1) (a:=1*40) (w:=u) (n:=A u) (by unfold A;omega)
  obtain ⟨a,b⟩:=laps (show Cycle 1 1 1 from .inl ⟨rfl,rfl,rfl⟩) 40
  rw [a,b] at h
  exact h

theorem second_clock (p : 0 < u) : (shortcutStep^[63]) (B u)+5 = 3^42*u := by
  have h:=lift (m:=5) (a:=3*21) (w:=u) (n:=B u) (by unfold B;omega)
  obtain ⟨a,b⟩:=laps (show Cycle 5 3 2 from .inr (.inl ⟨rfl,rfl,rfl⟩)) 21
  rw [a,b] at h
  exact h

theorem pair (inv : Inv P) (p : 0 < u) (a : x+1=3^40*u) :
    Q P (left u) ↔ (P x ↔ P (9*x+4)) := by
  rw [first_iff inv p,iterate inv 63 (B u),iterate inv 40 (A u)]
  have f:=(first_clock p).trans a.symm
  have b:=second_clock p
  rw [show (shortcutStep^[40]) (A u)=x by omega,
    show (shortcutStep^[63]) (B u)=9*x+4 by omega]
  exact iff_comm

def Ray (P : ℕ → Prop) (k : ℕ) :=
  ∀ u : ℕ, 0 < u → Q P (left (3^k*u))

theorem step_iff (inv : Inv P) (k : ℕ) : Ray P k ↔ Step P (40+k) := by
  constructor
  · rintro z n ⟨u,e⟩
    rw [pow_add,mul_assoc] at e
    have p : 0 < u := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero,mul_zero] at e;omega)
    exact (pair inv (by positivity) e).mp (z u p)
  intro z u p
  let x:=3^40*(3^k*u)-1
  have e : x+1=3^40*(3^k*u) := Nat.sub_add_cancel (show 0 < 3^40*(3^k*u) by positivity)
  apply (pair inv (by positivity) e).mpr
  exact z x ⟨u,by rw [e,pow_add,mul_assoc]⟩

theorem universal (inv : Inv P) (r : Ray P k) (a : 0 < x) (b : 0 < y) : P x ↔ P y :=
  PowerSignedHart.constant inv ((step_iff inv k).mp r) a b

theorem sufficient (r : Ray ReachesOne k) : NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply open_steps_of_collatz
  intro n p
  exact (universal invariant r p (show 0 < 1 by decide)).mpr ⟨0,rfl⟩

theorem iff_open (k : ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Ray ReachesOne k := by
  refine ⟨?_,sufficient⟩
  rintro ⟨a,b⟩ n p
  have g:=collatz_of_open_steps a b
  exact iff_of_true (g _ (by unfold left;omega)) (g _ (by unfold left;omega))

#print axioms pair
#print axioms step_iff
#print axioms universal
#print axioms iff_open
end CollatzConjecture.PowerLeftRay
