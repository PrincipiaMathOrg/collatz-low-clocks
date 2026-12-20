import Collatz.Ledger.PowerFreeBatch
import Collatz.Ledger.BasinDensityBridge

/-!
# The price of a disconnected pair must escape every fixed index

On the very same intervals for all pairs, a walk through index M
is possible exactly when the two endpoints meet ordinarily. The
threshold is in ray indices, after the factor 3^k is removed.
-/
namespace CollatzConjecture.PowerEscape
open PowerFreeBatch (Borrow Interval Frequent interval on_progressions)
open PowerLeftWalk (Walk price edge Grants cheapest exact_walk pay)
open PowerLeftFocus (index toll)
open PowerLeftRay (iterate)
open PowerDoorDrop (connect)
open Row314CriticalTransfer (Inv)
open Row314SmallerTransfers (Meets)
open PowerDoorTree (grade)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 2500000
set_option maxRecDepth 50000

variable {x y M W H k b : ℕ} {P : ℕ → Prop}

theorem through (g : Borrow P M k) (l : 0<M) : Grants P k (toll k M) := by
  intro u p h
  have t : u≤M := le_of_not_gt (fun z => h.not_gt ((index k l p).mpr z))
  simpa only [edge,PowerNormalizedDoors.Kind.buyer,mul_zero,add_zero] using g u p t 0 .L

theorem zero (k : ℕ) (m : Meets x y) : price k x y=0 := by
  apply Nat.eq_zero_of_le_zero
  apply cheapest
  apply (exact_walk k 0 x y).mpr
  rintro P i _
  obtain ⟨s,t,c⟩:=m
  rw [iterate i s x,c]
  exact (iterate i _ _).symm

def Exact (M k : ℕ) :=
  ∀ x y : ℕ, 0<x → 0<y → (price k x y ≤ toll k M ↔ Meets x y)

theorem exact_at (h : ∀ P : ℕ → Prop, Inv P → Borrow P M k) (l : 0<M) : Exact M k := by
  intro x y a b
  refine ⟨fun g => connect (fun P i => pay i (through (h P i) l) a b g),fun m => ?_⟩
  rw [zero k m]
  exact Nat.zero_le _

theorem simultaneous (l : 0<M) (W p r : ℕ) (a : 0<p) :
    ∃ h s : ℕ, 0<h ∧ ∀ t i, i≤W → Exact M (r+p*(s+h*t)+i) := by
  obtain ⟨h,s,b,f⟩:=on_progressions M W p r a
  exact ⟨h,s,b,fun t i e => exact_at (f t i e) l⟩

theorem escape (l : 0<M) (W H : ℕ) :
    ∃ k, H≤k ∧ ∀ i, i≤W → ∀ x y : ℕ, 0<x → 0<y → ¬Meets x y →
      toll (k+i) M < price (k+i) x y := by
  obtain ⟨k,b,f⟩:=interval M W H
  exact ⟨k,b,fun i c x y a d no =>
    lt_of_not_ge (fun g => no ((exact_at (f i c) l x y a d).mp g))⟩

theorem bounded_iff (a : 0<x) (b : 0<y) :
    Meets x y ↔ ∃ M, 0<M ∧ Frequent (fun k => price k x y ≤ toll k M) := by
  constructor
  · intro m
    exact ⟨1,by decide,0,0,fun k _ =>
      ⟨0,le_rfl,le_trans (zero (k+0) m).le (Nat.zero_le _)⟩⟩
  rintro ⟨M,l,H,W,f⟩
  obtain ⟨k,t,g⟩:=interval M W H
  obtain ⟨i,c,d⟩:=f k t
  exact (exact_at (g i c) l x y a b).mp d

/-- The comparison to prove is the upper bound, separately
for each fixed pair with a finite index budget for that pair. -/
theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ x : ℕ, 0<x → ∃ M, 0<M ∧ Frequent (fun k => price k x 1 ≤ toll k M) := by
  constructor
  · rintro ⟨a,b⟩ x p
    apply (bounded_iff p (by decide : 0<1)).mp
    obtain ⟨j,h⟩:=(reachesOne_iff_shortcut x).mp (collatz_of_open_steps a b x p)
    exact ⟨j,0,h⟩
  intro f
  apply open_steps_of_collatz
  intro x p
  obtain ⟨i,j,h⟩:=(bounded_iff p (by decide : 0<1)).mpr (f x p)
  apply (reachesOne_iff_shortcut x).mpr
  have step : shortcutStep 1=2 ∧ shortcutStep 2=1 := by decide
  have c (j : ℕ) : shortcutStep^[j] 1=1 ∨ shortcutStep^[j] 1=2 := by
    induction j with
    | zero => exact .inl rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with z|z
      · rw [z]; exact .inr step.1
      rw [z]; exact .inl step.2
  rcases c j with t|t
  · exact ⟨i,h.trans t⟩
  exact ⟨i+1,by rw [Function.iterate_succ_apply',h,t,step.2]⟩

#print axioms through
#print axioms zero
#print axioms simultaneous
#print axioms escape
#print axioms bounded_iff
#print axioms open_steps_iff
end CollatzConjecture.PowerEscape
