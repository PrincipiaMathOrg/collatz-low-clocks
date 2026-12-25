import Collatz.Community.Ledger.TriplingOneFamilySignedDiagonal

namespace CollatzConjecture.OneFamilyWeightedStaircase1542
open TriplingOneFamilyPoweredSquare TriplingOneFamilySourceExcision

set_option maxRecDepth 4096
set_option maxHeartbeats 0

private theorem lowerStep {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (x y a z u : ℕ) (hz : 0 < z) (hu : 0 < u)
    (hx : x = 2187 ^ a * z) (hy : y = 2048 ^ a * z) :
    P (point (x*u)) ↔ P (point (y*u)) := by
  simpa only [hx, hy, Nat.mul_assoc] using low_merge hp a (z*u) (Nat.mul_pos hz hu)

private theorem upperStep {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (x y b z u : ℕ) (hz : 0 < z) (hu : 0 < u)
    (hx : x = 16384*(9 ^ b * z)) (hy : y = 16384*(8 ^ b * z)) :
    P (9*point (x*u)-1) ↔ P (9*point (y*u)-1) := by
  simpa only [hx, hy, Nat.mul_assoc] using high_merge hp b (z*u) (Nat.mul_pos hz hu)

private theorem purchase {P : ℕ → Prop} {V : ℕ → ℕ}
    (floor_price : ∀ c, c ≤ V c) (ceiling_price : ∀ c, V c ≤ 1769481*c)
    (x y u : ℕ) (hx : 0 < x) (hu : 0 < u) (cheap : 1769481*x ≤ y)
    (below : TriplingAgreementBelowWith V P (point (y*u))) :
    P (point (x*u)) ↔ P (9*point (x*u)-1) := by
  have cost : 1769481*(x*u) ≤ y*u := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right u cheap
  have paid : 1769481*point (x*u) < point (y*u) := by
    unfold point
    have pos : 0 < x*u := Nat.mul_pos hx hu
    omega
  have legal := point_legal (Nat.mul_pos hx hu)
  exact below _ legal.1 legal.2 ((ceiling_price _).trans_lt (paid.trans_le (floor_price _)))

private def c0 : ℕ := 2 ^ 14 * 3 ^ 1542
private def c1 : ℕ := 2 ^ 2434 * 3 ^ 2
private def c2 : ℕ := 2 ^ 2437 * 3 ^ 0
private def c3 : ℕ := 2 ^ 2415 * 3 ^ 14
private def c4 : ℕ := 2 ^ 2436 * 3 ^ 0
private def c5 : ℕ := 2 ^ 2293 * 3 ^ 91
private def c6 : ℕ := 2 ^ 2428 * 3 ^ 1
private def c7 : ℕ := 2 ^ 1548 * 3 ^ 561
private def c8 : ℕ := 2 ^ 1758 * 3 ^ 421
private def c9 : ℕ := 2 ^ 383 * 3 ^ 1296

theorem at_bounded_rank {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (floor_price : ∀ c, c ≤ V c)
    (ceiling_price : ∀ c, V c ≤ 1769481*c) (u : ℕ) (hu : 0 < u)
    (below : TriplingAgreementBelowWith V P (point ((2^14 * 3^1542)*u))) :
    P (point ((2^14 * 3^1542)*u)) ↔ P (9*point ((2^14 * 3^1542)*u)-1) := by
  have move0 := lowerStep hp c0 c1 220 (2^14 * 3^2) u (by positivity) hu (by decide +kernel) (by decide +kernel)
  have move1 := upperStep hp c1 c2 1 (2^2420 * 3^0) u (by positivity) hu (by decide +kernel) (by decide +kernel)
  have move2 := lowerStep hp c3 c2 2 (2^2415 * 3^0) u (by positivity) hu (by decide +kernel) (by decide +kernel)
  have move3 := upperStep hp c3 c4 7 (2^2401 * 3^0) u (by positivity) hu (by decide +kernel) (by decide +kernel)
  have move4 := lowerStep hp c5 c4 13 (2^2293 * 3^0) u (by positivity) hu (by decide +kernel) (by decide +kernel)
  have move5 := upperStep hp c5 c6 45 (2^2279 * 3^1) u (by positivity) hu (by decide +kernel) (by decide +kernel)
  have move6 := lowerStep hp c7 c6 80 (2^1548 * 3^1) u (by positivity) hu (by decide +kernel) (by decide +kernel)
  have move7 := upperStep hp c7 c8 70 (2^1534 * 3^421) u (by positivity) hu (by decide +kernel) (by decide +kernel)
  have move8 := lowerStep hp c9 c8 125 (2^383 * 3^421) u (by positivity) hu (by decide +kernel) (by decide +kernel)
  have move9 := upperStep hp c0 c9 123 (2^0 * 3^1296) u (by positivity) hu (by decide +kernel) (by decide +kernel)
  have paid1 := purchase floor_price ceiling_price c1 c0 u (by decide +kernel) hu (by decide +kernel) below
  have paid2 := purchase floor_price ceiling_price c2 c0 u (by decide +kernel) hu (by decide +kernel) below
  have paid3 := purchase floor_price ceiling_price c3 c0 u (by decide +kernel) hu (by decide +kernel) below
  have paid4 := purchase floor_price ceiling_price c4 c0 u (by decide +kernel) hu (by decide +kernel) below
  have paid5 := purchase floor_price ceiling_price c5 c0 u (by decide +kernel) hu (by decide +kernel) below
  have paid6 := purchase floor_price ceiling_price c6 c0 u (by decide +kernel) hu (by decide +kernel) below
  have paid7 := purchase floor_price ceiling_price c7 c0 u (by decide +kernel) hu (by decide +kernel) below
  have paid8 := purchase floor_price ceiling_price c8 c0 u (by decide +kernel) hu (by decide +kernel) below
  have paid9 := purchase floor_price ceiling_price c9 c0 u (by decide +kernel) hu (by decide +kernel) below
  calc
    P (point (c0*u)) ↔ P (point (c1*u)) := move0
    _ ↔ P (9*point (c1*u)-1) := paid1
    _ ↔ P (9*point (c2*u)-1) := move1
    _ ↔ P (point (c2*u)) := paid2.symm
    _ ↔ P (point (c3*u)) := move2.symm
    _ ↔ P (9*point (c3*u)-1) := paid3
    _ ↔ P (9*point (c4*u)-1) := move3
    _ ↔ P (point (c4*u)) := paid4.symm
    _ ↔ P (point (c5*u)) := move4.symm
    _ ↔ P (9*point (c5*u)-1) := paid5
    _ ↔ P (9*point (c6*u)-1) := move5
    _ ↔ P (point (c6*u)) := paid6.symm
    _ ↔ P (point (c7*u)) := move6.symm
    _ ↔ P (9*point (c7*u)-1) := paid7
    _ ↔ P (9*point (c8*u)-1) := move7
    _ ↔ P (point (c8*u)) := paid8.symm
    _ ↔ P (point (c9*u)) := move8.symm
    _ ↔ P (9*point (c9*u)-1) := paid9
    _ ↔ P (9*point (c0*u)-1) := move9.symm

theorem original_sparse {P : ℕ → Prop} (keep : ℕ → Prop)
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (y : ℕ) (pos : 0 < y)
    (phase : 2^14 * 3^1542 ∣ y)
    (below : TriplingAgreementBelowWith (supportRank keep) P (10+144*(y-1))) :
    P (10+144*(y-1)) ↔ P (9*(10+144*(y-1))-1) := by
  classical
  obtain ⟨u, rfl⟩ := phase
  have hu : 0 < u := by
    by_contra! h
    have h0 : u = 0 := by omega
    simp [h0] at pos
  rw [← point_as_parent pos] at below ⊢
  exact at_bounded_rank hp (by intro c; unfold supportRank; split <;> omega)
    (by intro c; unfold supportRank; split <;> omega) u hu below

#print axioms at_bounded_rank
#print axioms original_sparse
end CollatzConjecture.OneFamilyWeightedStaircase1542
