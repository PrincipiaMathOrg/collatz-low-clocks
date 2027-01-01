import Collatz.Ledger.PowerBoundaryCollect

/-!
# Summable reciprocals suffice for the scaled counts

Each new marked index between successive powers of four costs
at most its reciprocal. Old indices come back at a quarter price.
-/
namespace CollatzConjecture.PowerBoundaryReciprocal
open Finset PowerBoundaryMeans
open PowerBoundaryCollect (tally absorb)
open PowerBoundaryQuartet (total mark)
noncomputable section
set_option maxHeartbeats 18000000
variable {p : ℕ → Prop}

def reciprocal (p : ℕ → Prop) (i : ℕ) : ℝ := (mark (p i):ℝ) / i
def upto (p : ℕ → Prop) (n : ℕ) := ∑ i ∈ range n, reciprocal p i
def part (p : ℕ → Prop) (j : ℕ) := upto p (4^(j+1)) - upto p (4^j)

theorem positive (p : ℕ → Prop) (i : ℕ) : 0 ≤ reciprocal p i := by
  unfold reciprocal
  positivity

theorem growing (p : ℕ → Prop) : Monotone (upto p) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [upto,upto,sum_range_succ]
  exact le_add_of_nonneg_right (positive ..)

theorem part_nn (p : ℕ → Prop) (j : ℕ) : 0 ≤ part p j :=
  sub_nonneg.mpr (growing p (Nat.pow_le_pow_right (by decide) (by omega)))

theorem part_sum (s : Summable (reciprocal p)) : Summable (part p) := by
  apply summable_of_sum_range_le (part_nn _) (c:=∑' i,reciprocal p i)
  intro n
  have h:=s.sum_le_tsum (range (4^n)) (fun i _ => positive _ _)
  change ∑ j ∈ range n, (upto p (4^(j+1)) - upto p (4^j)) ≤ _
  rw [sum_range_sub (fun j => upto p (4^j))]
  have l : 0 ≤ upto p (4^0) := sum_nonneg (fun i _ => positive ..)
  exact (sub_le_self _ l).trans h

theorem interval (p : ℕ → Prop) {a b n : ℕ} (ha : 0 < a) (ab : a ≤ b) (bn : b ≤ n) :
    (tally p b:ℝ)/n ≤ (tally p a:ℝ)/n + (upto p b-upto p a) := by
  induction b, ab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have e : tally p (b+1)=tally p b+mark (p b) := rfl
    have u : upto p (b+1)=upto p b+reciprocal p b := sum_range_succ _ _
    have q : (mark (p b):ℝ)/n ≤ reciprocal p b := by
      unfold reciprocal
      exact div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast (ha.trans_le hab)) (by exact_mod_cast (show b ≤ n by omega))
    rw [e,u,Nat.cast_add,add_div]
    linarith [ih (by omega)]

theorem fee (p : ℕ → Prop) (j : ℕ) :
    mass (tally p) (j+1) ≤ mass (tally p) j/4 + part p j := by
  have e:=interval p (a:=4^j) (b:=4^(j+1)) (n:=4^(j+1)) (by positivity)
    (Nat.pow_le_pow_right (by decide) (by omega)) le_rfl
  push_cast at e
  unfold mass part
  rw [show (tally p (4^j):ℝ)/4^j/4=(tally p (4^j):ℝ)/4^(j+1) by rw [pow_succ];ring]
  exact e

theorem small (s : Summable (reciprocal p)) : Small (tally p) := by
  let q (j : ℕ) := part p (j-1)
  have h (j : ℕ) : 0 ≤ q j := part_nn _ _
  have t : Summable q := by
    rw [←summable_nat_add_iff 1]
    simpa [q] using part_sum s
  apply absorb (mass_nonneg _) h t
  intro j
  have e : q (j+1)=part p j := rfl
  rw [e]
  linarith [fee p j,part_nn p j]

#print axioms positive
#print axioms growing
#print axioms part_nn
#print axioms part_sum
#print axioms interval
#print axioms fee
#print axioms small
end
end CollatzConjecture.PowerBoundaryReciprocal
