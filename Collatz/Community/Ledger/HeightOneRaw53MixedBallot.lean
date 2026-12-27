import Collatz.Community.Ledger.HeightOneAffineBallot
import Collatz.Community.Ledger.HeightOneFiniteEndpointUnion
import Collatz.Community.Ledger.HeightOneSignedBallotEndpoints

namespace CollatzConjecture.HeightOneRaw53MixedBallot

open Finset FullHorizonOccupancy
open Row314Raw53NativePhases (Row rows raw)
open Row314RegisteredCarryCharts (buyer)
open HeightOneSignedBallotEndpoints (total_fibre_weight)

def endpoint (upper : Bool) (b : ℕ) : ℕ := if upper then 9*b-1 else b

def fee (upper : Bool) : ℕ := if upper then 9*2^2131 else 2^2131

def residueSet (upper : Bool) (q : Row) (s d u m : ℕ) : Finset ℕ :=
  (range (2^(5*m))).filter (fun t =>
    prefixPass (HeightOnePrefixCount.g (fee upper)) (5*m)
      (endpoint upper (buyer (raw q (s + 2^d * u*t)))) = true)

/-- All 106 endpoints are tested at their own offsets and odd strides, using
one common parameter and one common binary depth. -/
def exceptional (s u : Row → ℕ) (d m : ℕ) : Finset ℕ :=
  HeightOneFiniteEndpointUnion.exceptional (fun q =>
    residueSet false q (s q) d (u q) m ∪ residueSet true q (s q) d (u q) m) rows

theorem member (s u : Row → ℕ) (d m t : ℕ) :
    t ∈ exceptional s u d m ↔ ∃ q ∈ rows,
      t ∈ residueSet false q (s q) d (u q) m ∨ t ∈ residueSet true q (s q) d (u q) m := by
  unfold exceptional
  rw [HeightOneFiniteEndpointUnion.member]
  simp only [Finset.mem_union]

private theorem slope (upper : Bool) {q : Row} (hq : q ∈ rows) (s d u t : ℕ) :
    endpoint upper (buyer (raw q (s+2^d*u*t))) =
    endpoint upper (buyer (raw q s)) +
      2^(q.1+8+d) * (3^(if upper then 23 else 21) * u) * t := by
  cases upper with
  | false =>
    have h := HeightOneSignedBallotEndpoints.lower hq s 0 (2^d*u*t)
    simp only [pow_zero, one_mul, Nat.add_zero] at h
    change buyer (raw q (s+2^d*u*t)) =
      buyer (raw q s) + 2^(q.1+8+d)*(3^21*u)*t
    rw [h, pow_add 2 (q.1+8) d]
    ac_rfl
  | true =>
    have h := HeightOneSignedBallotEndpoints.upper hq s 0 (2^d*u*t)
    simp only [pow_zero, one_mul, Nat.add_zero] at h
    change 9*buyer (raw q (s+2^d*u*t))-1 =
      (9*buyer (raw q s)-1) + 2^(q.1+8+d)*(3^23*u)*t
    rw [h, pow_add 2 (q.1+8) d]
    ac_rfl

private theorem bound_one (upper : Bool) {q : Row} (hq : q ∈ rows) (s d u m : ℕ)
    (odd : Odd u) (pm : 0 < m) (wide : q.1+8+d ≤ 5*m)
    (budget : fee upper * 769^(3*m) ≤ 2^(5*m)*256^(3*m)) :
    (3^(3*m)*2^(2*m))*(residueSet upper q s d u m).card ≤
      2^(q.1+8+d)*5^(5*m) := by
  have three : Odd (3:ℕ) := ⟨1,rfl⟩
  have powOdd : Odd ((3:ℕ)^(if upper then 23 else 21)) := by
    first | exact three.pow | exact three.pow _
  have pos : 0 < fee upper := by cases upper <;> simp [fee]
  have form : residueSet upper q s d u m = (range (2^(5*m))).filter
      (fun t => prefixPass (HeightOnePrefixCount.g (fee upper)) (5*m)
        (endpoint upper (buyer (raw q s)) + 2^(q.1+8+d)*(3^(if upper then 23 else 21)*u)*t) = true) := by
    apply Finset.filter_congr
    intro t _
    rw [slope upper hq]
  rw [form]
  exact HeightOneAffineBallot.weighted_affine_bound pos pm budget wide (powOdd.mul odd)

private theorem scaled (xs : List Row) (d : ℕ) :
    (xs.map (fun q => 2 * 2^(q.1+8+d))).sum =
      (xs.map (fun q => 2*2^(q.1+8))).sum * 2^d := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul, pow_add 2 (q.1+8) d, Nat.mul_assoc]

private theorem rowCheck : rows.all (fun q => decide (q.1+8 ≤ 73)) = true := by decide +kernel

private theorem lower_fee_le (f c b : ℕ) (h : (9*f)*c ≤ b) : f*c ≤ b :=
  Nat.le_trans (Nat.mul_le_mul_right c (Nat.le_mul_of_pos_left f (by decide : 0 < 9))) h

theorem all_weighted (s u : Row → ℕ) (d m : ℕ) (odd : ∀ q ∈ rows, Odd (u q))
    (pm : 0 < m) (wide : 73+d ≤ 5*m)
    (budget : (9*2^2131)*769^(3*m) ≤ 2^(5*m)*256^(3*m)) :
    (3^(3*m)*2^(2*m))*(exceptional s u d m).card ≤
      (37778931862957157515264*2^d)*5^(5*m) := by
  have each (q : Row) (hq : q ∈ rows) :
      (3^(3*m)*2^(2*m)) *
        (residueSet false q (s q) d (u q) m ∪ residueSet true q (s q) d (u q) m).card
      ≤ (2*2^(q.1+8+d))*5^(5*m) := by
    have e : q.1+8 ≤ 73 := of_decide_eq_true (List.all_eq_true.mp rowCheck q hq)
    have ew : q.1+8+d ≤ 5*m := (Nat.add_le_add_right e d).trans wide
    have low : fee false * 769^(3*m) ≤ 2^(5*m)*256^(3*m) :=
      lower_fee_le (2^2131) (769^(3*m)) (2^(5*m)*256^(3*m)) budget
    have lo := bound_one false hq (s q) d (u q) m (odd q hq) pm ew low
    have hi := bound_one true hq (s q) d (u q) m (odd q hq) pm ew budget
    exact (Nat.mul_le_mul_left _ (Finset.card_union_le ..)).trans (by
      rw [Nat.mul_add, two_mul (2^(q.1+8+d)), Nat.add_mul]
      exact Nat.add_le_add lo hi)
  have z := HeightOneFiniteEndpointUnion.weighted_union rows
    (fun q => residueSet false q (s q) d (u q) m ∪ residueSet true q (s q) d (u q) m)
    (fun q => 2*2^(q.1+8+d)) (3^(3*m)*2^(2*m)) (5^(5*m)) each
  rw [scaled, total_fibre_weight] at z
  exact z

#print axioms member
#print axioms all_weighted
end CollatzConjecture.HeightOneRaw53MixedBallot
