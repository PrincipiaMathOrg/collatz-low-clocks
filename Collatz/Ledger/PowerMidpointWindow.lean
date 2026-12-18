import Collatz.Ledger.PowerWindowChanges
import Collatz.Ledger.PowerWindowCenter

/-!
# A failed midpoint with an arbitrary prescribed block of successes

The summability hypothesis concerns only odd starts whose entire
specified half-scale neighborhood succeeds. The width can be any
fixed natural number. No convergence of that series is asserted.
-/
namespace CollatzConjecture.PowerMidpointWindow
open Filter PowerWindowFilter PowerWindowChanges
open PowerWindowCenter (Window center lift restore next_value)
open PowerPairTransfer (Inv)
open PowerBoundaryQuartet (halves)
open PowerBoundaryReciprocal (reciprocal)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
noncomputable section
set_option maxHeartbeats 56000000
set_option maxRecDepth 56000

variable {P : ℕ → Prop} {R w : ℕ}

def Miss (P : ℕ → Prop) (w n : ℕ) :=
  w < n ∧ (∀ j, j ≤ n+w+1 → n ≤ j+w → P j) ∧ ¬P (2*n+1)

theorem full (inv : Inv P) (s : Tiny (Miss P w)) :
    Tiny (Fall (Window P (2*w+2))) := by
  apply remove_bad
  filter_upwards [late (2*w+3),near (outside s) (w+1)] with n a c
  intro e
  have win (m : ℕ) (u : 2*n ≤ m) (v : m ≤ 2*n+1) :
      Window P (2*w+2) m := by
    intro j y z
    let i:=j/2
    have b : j=2*i ∨ j=2*i+1 := by dsimp [i];omega
    rcases b with b|b
    · rw [b]
      exact (halves inv i).mpr (e.1 i (by omega) (by omega))
    by_contra d
    exact c i (by omega) (by omega) ⟨by omega,
      fun k f g => e.1 k (by omega) (by omega),by rwa [←b]⟩
  exact e.2 ⟨win _ le_rfl (by omega),win _ (by omega) le_rfl⟩

theorem triple (inv : Inv P) (s : Tiny (Fall (Window P R))) :
    ∀ᶠ n in usual, Window P R n → Window P R (3*n) := by
  obtain ⟨d,t,k,A,_,g⟩:=center inv R
  filter_upwards [dyadic s (d+1) (2*t+1),
    affine (dyadic s d (3*t+2)) 3 0 (by decide)] with n a b
  intro z
  have p:=PowerWindowCenter.self (a.mp z)
  have h : shortcutStep (2^(d+1)*n+(2*t+1)) = 2^d*(3*n)+(3*t+2) := by
    rw [pow_succ',Nat.mul_assoc]
    have odd : ¬Even (2*(2^d*n)+(2*t+1)) := by rw [Nat.even_iff];omega
    rw [shortcutStep,ite_eq_right odd,show 2^d*(3*n)=3*(2^d*n) by ring]
    omega
  have q:=(inv _).mp p
  rw [h] at q
  exact b.mpr ((g (3*n)).2 q)

theorem ternary (inv : Inv P) (s : Tiny (Fall (Window P R))) (k b : ℕ) :
    ∀ᶠ n in usual, Window P R n → Window P R (3^k*n+b) := by
  have h (j : ℕ) : ∀ᶠ n in usual, Window P R n → Window P R (3^j*n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      filter_upwards [ih,affine (triple inv s) (3^j) 0 (by positivity)] with n p q
      intro w
      rw [pow_succ',Nat.mul_assoc]
      exact q (p w)
  filter_upwards [h k,affine (shift s b) (3^k) 0 (by positivity)] with n p q
  exact fun w => q.mp (p w)

theorem progression (inv : Inv P) (s : Tiny (Fall (Window P R))) :
    ∃ k A : ℕ, (¬3∣A) ∧ ∀ᶠ n in usual, P (3^k*n+A) → Window P R (3^k*n+A) := by
  obtain ⟨d,t,k,A,un,g⟩:=center inv R
  refine ⟨k,A,un,?_⟩
  filter_upwards [dyadic s d (3*t+2),ternary inv s k A] with n v u
  exact fun p => u (v.mpr ((g n).2 ((g n).1.mpr p)))

theorem unit_line (inv : Inv P) (s : Tiny (Fall (Window P R))) :
    ∀ᶠ n in usual, P (1+729*n) → Window P R (1+729*n) := by
  obtain ⟨k,A,un,g⟩:=progression inv s
  apply residues (d:=3^k) (by positivity)
  intro r _
  obtain ⟨e,u,z⟩:=restore k A (1+729*r) un (by omega)
  filter_upwards [affine g (2^e*729) u (by positivity),
    affine (dyadic s e 0) (729*3^k) (1+729*r) (by positivity)] with n p q
  have y : 3^k*(2^e*729*n+u)+A=2^e*(1+729*(3^k*n+r)) := by
    calc
      _ = 3^k*(2^e*729*n)+(3^k*u+A) := by ring
      _ = _ := by rw [z];ring
  rw [y] at p
  rw [show 729*3^k*n+(1+729*r)=1+729*(3^k*n+r) by ring,Nat.add_zero] at q
  exact fun x => q.mpr (p ((lift inv _ e).mpr x))

theorem sufficient (s : Tiny (Miss ReachesOne w)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply (PowerBoundarySummable.scaled_iff false).mpr
  change Tiny (PowerBoundarySummable.fails false)
  apply remove_bad
  filter_upwards [unit_line invariant (full invariant s)] with n v
  intro f
  obtain ⟨_,a,b⟩:=(PowerBoundarySummable.forward n).mp f
  apply b
  rw [show 2+729*n=1+729*n+1 by omega]
  exact next_value (by omega) (v a)

theorem open_steps_iff (w : ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Summable (reciprocal (Miss ReachesOne w)) := by
  constructor
  · intro h
    have empty : ∀ i, ¬Miss ReachesOne w i :=
      fun i d => d.2.2 (collatz_of_open_steps h.1 h.2 (2*i+1) (by omega))
    have z : reciprocal (Miss ReachesOne w) = 0 := by
      funext i
      simp [reciprocal,PowerBoundaryQuartet.mark,empty]
    rw [z]
    exact summable_zero
  exact fun s => sufficient (PowerBoundaryReciprocal.small s)

#print axioms full
#print axioms triple
#print axioms ternary
#print axioms progression
#print axioms unit_line
#print axioms sufficient
#print axioms open_steps_iff
end
end CollatzConjecture.PowerMidpointWindow
