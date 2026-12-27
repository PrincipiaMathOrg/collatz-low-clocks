import Collatz.Ledger.PowerWindowFilter

/-!
# Dyadic child losses control both vertical and horizontal changes

This is an estimate for any binary label Q, even when Q does not
itself satisfy the shortcut invariance equation.
-/
namespace CollatzConjecture.PowerWindowChanges
open Finset Filter PowerWindowFilter
open PowerBoundaryCollect (tally absorb)
open PowerBoundaryMeans (mass scaled mass_nonneg nonneg scaled_sum)
open PowerBoundaryVariation (mono)
open PowerBoundaryQuartet (mark)
open PowerMidpointMass (add bound)
open scoped Classical
noncomputable section
set_option maxHeartbeats 56000000
set_option maxRecDepth 50000

variable {Q : ℕ → Prop}

def Fall (Q : ℕ → Prop) (n : ℕ) := Q n ∧ ¬(Q (2*n) ∧ Q (2*n+1))
def Change (Q : ℕ → Prop) (n : ℕ) := ¬((Q n ↔ Q (2*n)) ∧ (Q n ↔ Q (2*n+1)))
def Jump (Q : ℕ → Prop) (n : ℕ) := ¬(Q n ↔ Q (n+1))

abbrev A (Q : ℕ → Prop) := tally Q
abbrev F (Q : ℕ → Prop) := tally (Fall Q)
abbrev M (Q : ℕ → Prop) := tally (Change Q)
abbrev D (Q : ℕ → Prop) := tally (Jump Q)

theorem two (Q : ℕ → Prop) (n : ℕ) :
    2*mark (Q n) + mark (Change Q n) ≤
    mark (Q (2*n)) + mark (Q (2*n+1)) + 3*mark (Fall Q n) := by
  by_cases a : Q n <;> by_cases b : Q (2*n) <;> by_cases c : Q (2*n+1) <;>
    simp [mark,Change,Fall,a,b,c]

theorem count (Q : ℕ → Prop) (n : ℕ) :
    2*A Q n + M Q n ≤ A Q (2*n) + 3*F Q n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have e:=two Q n
    simp only [A,M,F,Nat.mul_succ,add] at ih ⊢
    omega

theorem four (Q : ℕ → Prop) (n : ℕ) :
    4*A Q n + 2*M Q n ≤ A Q (4*n) + 9*F Q (2*n) := by
  have a:=count Q n
  have b:=count Q (2*n)
  rw [show 2*(2*n)=4*n by omega] at b
  have f : F Q n ≤ F Q (2*n) := mono _ (by omega)
  omega

theorem rate (Q : ℕ → Prop) (j : ℕ) :
    mass (M Q) j ≤ 2*(mass (A Q) (j+1)-mass (A Q) j) + 5*scaled (F Q) 2 j := by
  have h : 4*(A Q (4^j):ℝ)+2*(M Q (4^j):ℝ) ≤
      A Q (4*4^j)+9*(F Q (2*4^j):ℝ) := by exact_mod_cast four Q (4^j)
  unfold mass scaled
  rw [pow_succ',pow_succ']
  field_simp
  linarith [show 0 ≤ (F Q (2*4^j):ℝ) by positivity]

theorem vertical (s : Tiny (Fall Q)) : Tiny (Change Q) := by
  have t:=scaled_sum (show Monotone (F Q) from mono _) s 2
  apply summable_of_sum_range_le (mass_nonneg _) (c:=2+5*∑' i,scaled (F Q) 2 i)
  intro n
  have z:=sum_le_sum (s:=range n) (fun j _ => rate Q j)
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_range_sub] at z
  have h : mass (A Q) n ≤ 1 := by
    unfold mass
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast bound Q (4^n)
  have w:=t.sum_le_tsum (range n) (fun j _ => nonneg _ _ j)
  change ∑ i ∈ range n, mass (M Q) i ≤ _
  linarith [mass_nonneg (A Q) 0]

theorem neighbors (Q : ℕ → Prop) (n : ℕ) :
    mark (Jump Q (2*n)) + mark (Jump Q (2*n+1)) ≤
    mark (Jump Q n) + 2*mark (Change Q n) + mark (Change Q (n+1)) := by
  have b (p : Prop) : mark p ≤ 1 := by unfold mark;split <;> omega
  by_cases h : Change Q n
  · rw [show mark (Change Q n)=1 by simp [mark,h]]
    have:=b (Jump Q (2*n))
    have:=b (Jump Q (2*n+1))
    omega
  have z:=not_not.mp (show ¬¬((Q n ↔ Q (2*n)) ∧ (Q n ↔ Q (2*n+1))) from h)
  unfold Jump
  rw [show 2*n+1+1=2*(n+1) by omega,←propext z.1,←propext z.2]
  by_cases a : Change Q (n+1)
  · rw [show mark (Change Q (n+1))=1 by simp [mark,a],
        show mark (¬(Q n ↔ Q n))=0 by simp [mark]]
    have:=b (¬(Q n ↔ Q (2*(n+1))))
    omega
  have t:=not_not.mp (show ¬¬((Q (n+1) ↔ Q (2*(n+1))) ∧ (Q (n+1) ↔ Q (2*(n+1)+1))) from a)
  rw [←propext t.1,show mark (¬(Q n ↔ Q n))=0 by simp [mark]]
  omega

theorem pair_bound (Q : ℕ → Prop) (n : ℕ) :
    D Q (2*n) ≤ D Q n + 2*M Q n + M Q (n+1) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h:=neighbors Q n
    simp only [D,M,Nat.mul_succ,add] at ih ⊢
    omega

theorem contract (Q : ℕ → Prop) (n : ℕ) :
    D Q (4*n) ≤ D Q n + 6*M Q (4*n) := by
  by_cases z : n=0
  · subst n
    exact le_rfl
  have a:=pair_bound Q n
  have b:=pair_bound Q (2*n)
  rw [show 2*(2*n)=4*n by omega] at b
  have f (u : ℕ) (w : u ≤ 4*n) : M Q u ≤ M Q (4*n) := mono _ w
  have:=f n (by omega)
  have:=f (n+1) (by omega)
  have:=f (2*n) (by omega)
  have:=f (2*n+1) (by omega)
  omega

theorem horizontal (s : Tiny (Fall Q)) : Tiny (Jump Q) := by
  have m : Summable (mass (M Q)) := vertical s
  apply absorb (mass_nonneg _) (fun j => mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (mass_nonneg _ j))
    (m.mul_left 3)
  intro j
  have h : (D Q (4*4^j):ℝ) ≤ D Q (4^j)+6*(M Q (4*4^j):ℝ) := by
    exact_mod_cast contract Q (4^j)
  change mass (D Q) (j+1) ≤ mass (D Q) j/4 + 2*(3*mass (M Q) (j+1))
  unfold mass
  rw [pow_succ',pow_succ']
  field_simp
  linarith [show 0 ≤ (M Q (4*4^j):ℝ) by positivity]

theorem shift (s : Tiny (Fall Q)) (b : ℕ) :
    ∀ᶠ n in usual, Q n ↔ Q (n+b) := by
  have e : ∀ᶠ n in usual, Q n ↔ Q (n+1) :=
    (outside (horizontal s)).mono (fun _ h => not_not.mp h)
  induction b with
  | zero => exact Eventually.of_forall (fun _ => Iff.rfl)
  | succ b ih =>
    filter_upwards [ih,translate e b] with n a c
    exact a.trans c

theorem dyadic (s : Tiny (Fall Q)) (d b : ℕ) :
    ∀ᶠ n in usual, Q n ↔ Q (2^d*n+b) := by
  have e : ∀ᶠ n in usual, Q n ↔ Q (2*n) :=
    (outside (vertical s)).mono (fun _ h => (not_not.mp h).1)
  have h (k : ℕ) : ∀ᶠ n in usual, Q n ↔ Q (2^k*n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      filter_upwards [ih,affine e (2^k) 0 (by positivity)] with n a c
      simpa only [Nat.add_zero,pow_succ',Nat.mul_assoc] using a.trans c
  filter_upwards [h d,affine (shift s b) (2^d) 0 (by positivity)] with n a c
  exact a.trans c

#print axioms two
#print axioms count
#print axioms four
#print axioms rate
#print axioms vertical
#print axioms neighbors
#print axioms pair_bound
#print axioms contract
#print axioms horizontal
#print axioms shift
#print axioms dyadic
end
end CollatzConjecture.PowerWindowChanges
