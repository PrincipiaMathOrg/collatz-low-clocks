import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Collatz.Community.Ledger.Row314CostedPointed

namespace CollatzConjecture.Row314SignedTailOrigins
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314AffineTerminals (Terminal)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

structure Ray where
  index : ℕ
  start : ℕ
  step : ℕ
  claimStart : ℕ
  claimStep : ℕ
  claimFee : ℕ
  deriving DecidableEq

structure Ticket where
  index : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  start : ℕ
  step : ℕ
  g : ℕ
  m : ℤ
  constant : ℤ
  inU : ℤ
  inT : ℤ

def Valid (x : Ticket) : Prop :=
  0<x.g ∧ x.start<x.step ∧
  -(x.g:ℤ)*x.start - (x.g:ℤ)*x.step*x.constant=x.m*((x.a:ℤ)-x.c) ∧
  (x.g:ℤ)-(x.g:ℤ)*x.step*x.inU=x.m*x.b ∧
  -(x.g:ℤ)*x.step*x.inT= -x.m*x.d

instance (x : Ticket) : Decidable (Valid x) := by unfold Valid; infer_instance

theorem solve {x : Ticket} (ok : Valid x) {u t : ℕ}
    (eq : x.a+x.b*u=x.c+x.d*t) : ∃ k : ℕ, u=x.start+x.step*k := by
  obtain ⟨positive,norm,h0,hu,ht⟩ := ok
  let k : ℤ := x.constant+x.inU*u+x.inT*t
  have eqInt : (x.a:ℤ)+x.b*(u:ℤ) = (x.c:ℤ)+x.d*(t:ℤ) := by exact_mod_cast eq
  have scaled : (x.g:ℤ)*((u:ℤ)-x.start-x.step*k)=0 := by
    calc
      _ = (-(x.g:ℤ)*x.start - (x.g:ℤ)*x.step*x.constant)
          + ((x.g:ℤ)-(x.g:ℤ)*x.step*x.inU)*u + (-(x.g:ℤ)*x.step*x.inT)*t := by dsimp [k]; ring
      _ = x.m*((x.a+x.b*(u:ℤ))-(x.c+x.d*(t:ℤ))) := by rw [h0,hu,ht]; ring
      _ = 0 := by rw [eqInt]; simp
  have nz : (x.g:ℤ)≠0 := by exact_mod_cast (Nat.ne_of_gt positive)
  have exactK := (mul_eq_zero.mp scaled).resolve_left nz
  have nk : 0 ≤ k := by
    by_contra! h
    have M := mul_le_mul_of_nonneg_left (show k≤ -1 by omega) (show (0:ℤ)≤x.step by omega)
    rw [mul_neg_one] at M
    have bound : (x.start:ℤ)<x.step := by exact_mod_cast norm
    omega
  refine ⟨k.toNat,?_⟩
  have E : (u:ℤ)=(x.start:ℤ)+x.step*(k.toNat:ℤ) := by
    rw [Int.toNat_of_nonneg nk]
    linarith only [exactK]
  exact_mod_cast E

def stateOf (x : Ticket) (r : Ray) : Prop :=
  r.index=x.index ∧ r.start=x.start ∧ r.step=x.step
instance (x : Ticket) (r : Ray) : Decidable (stateOf x r) := by unfold stateOf; infer_instance

end CollatzConjecture.Row314SignedTailOrigins
