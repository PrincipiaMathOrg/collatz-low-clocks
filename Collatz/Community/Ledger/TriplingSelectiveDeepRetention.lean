import Collatz.Community.Ledger.TriplingSelectiveDeepCallback
import Collatz.Community.Ledger.TriplingSelectiveScaledRank

/-! Deep235 retention depends only on its three actual helper prices.
No global transport of Below at a discounted parent is used. -/
set_option maxHeartbeats 1000000
namespace CollatzConjecture.TriplingSelectiveDeepRetention
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingSelectiveValuationRank TriplingSelectiveDeepCallback
open private deep_grade from Collatz.Community.Ledger.TriplingSelectiveDeepCallback

/-- Entire ternary grade at least10 in physical235, under its OWN discounted
parent rank. This leaves exactly grades2 through9 as the boundary. -/
theorem comparison_at_local_cost {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (helper_prices : ∀ n, n%576=568 → V n≤cost 8 n) {C : ℕ}
    (cell : C%576=568) (deep : 3^10∣C+8)
    (parent_price : cost 8 C≤V C)
    (below : TriplingAgreementBelowWith V P C) :
    P C ↔ P (9*C-1) := by
  obtain ⟨a,b,q,ha,hb,hq,shape,price,primitive⟩ := minimizing_witness cell
  have high := deep_grade shape primitive deep
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le high
  let z := 2^i*3^j*q
  have zp : 0<z := by dsimp [z]; positivity
  have centred : C+8=3779136*z := by
    rw [shape]
    dsimp [z]
    rw [pow_add,pow_add]
    norm_num
    ring
  have parent : C=3779128+3779136*(z-1) := by omega
  have exact_price : cost 8 C=(26+i+2*j)*q := by
    rw [price]
    congr 1
    omega
  rw [exact_price] at parent_price
  have paid_a : V (2519416+2519424*(z-1))<V C := by
    have equation : (2519416+2519424*(z-1))+8=2^(7+i)*3^(9+j)*q := by
      have e : (2519416+2519424*(z-1))+8=2519424*z := by omega
      rw [e]
      dsimp [z]
      rw [pow_add,pow_add]
      norm_num
      ring
    have h := cost_le_witness (a:=7+i) (b:=9+j) (q:=q)
      (by omega) (by omega) hq equation
    have helper := helper_prices (2519416+2519424*(z-1))
      (by norm_num [Nat.add_mod,Nat.mul_mod])
    exact (helper.trans h).trans_lt
      ((Nat.mul_lt_mul_of_pos_right (by omega) hq).trans_le parent_price)
  have paid_b : V (3538936+3538944*(z-1))<V C := by
    have equation : (3538936+3538944*(z-1))+8=2^(17+i)*3^(3+j)*q := by
      have e : (3538936+3538944*(z-1))+8=3538944*z := by omega
      rw [e]
      dsimp [z]
      rw [pow_add,pow_add]
      norm_num
      ring
    have h := cost_le_witness (a:=17+i) (b:=3+j) (q:=q)
      (by omega) (by omega) hq equation
    have helper := helper_prices (3538936+3538944*(z-1))
      (by norm_num [Nat.add_mod,Nat.mul_mod])
    exact (helper.trans h).trans_lt
      ((Nat.mul_lt_mul_of_pos_right (by omega) hq).trans_le parent_price)
  have paid_c : V (2359288+2359296*(z-1))<V C := by
    have equation : (2359288+2359296*(z-1))+8=2^(18+i)*3^(2+j)*q := by
      have e : (2359288+2359296*(z-1))+8=2359296*z := by omega
      rw [e]
      dsimp [z]
      rw [pow_add,pow_add]
      norm_num
      ring
    have h := cost_le_witness (a:=18+i) (b:=2+j) (q:=q)
      (by omega) (by omega) hq equation
    have helper := helper_prices (2359288+2359296*(z-1))
      (by norm_num [Nat.add_mod,Nat.mul_mod])
    exact (helper.trans h).trans_lt
      ((Nat.mul_lt_mul_of_pos_right (by omega) hq).trans_le parent_price)
  have result := TriplingPairedCycleMerger.minus_eight_at_three_prices
    hp below (z-1) paid_a paid_b paid_c
  simpa only [←parent] using result

/-- Scaling all other cells leaves this exact-grade235 proof intact. -/
theorem comparison_scaled {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {C : ℕ}
    (cell : C%576=568) (deep : 3^10∣C+8)
    (below : TriplingAgreementBelowWith (TriplingSelectiveScaledRank.weight bl) P C) :
    P C ↔ P (9*C-1) := by
  apply comparison_at_local_cost hp ?_ cell deep ?_ below
  · intro n hn
    simp only [TriplingSelectiveScaledRank.weight,if_pos hn]
    exact le_rfl
  · simp only [TriplingSelectiveScaledRank.weight,if_pos cell]
    exact le_rfl

#print axioms comparison_at_local_cost
#print axioms comparison_scaled
end CollatzConjecture.TriplingSelectiveDeepRetention
