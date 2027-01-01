import Collatz.Community.Ledger.TriplingSelectiveValuationRank
import Collatz.Community.Ledger.TriplingPairedCycleMerger

/-! The entire deep-ternary235 callback at its own discounted rank.
The original induction hypothesis pays three strictly smaller costs. -/
set_option maxHeartbeats 4000000
namespace CollatzConjecture.TriplingSelectiveDeepCallback
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingSelectiveValuationRank
open private CostAt cost_exists from Collatz.Community.Ledger.TriplingSelectiveValuationRank

/-- A minimizing valuation witness has no factor3 left in its cofactor. -/
theorem minimizing_witness {C : ℕ} (cell : C%576=568) :
    ∃ a b q : ℕ, 6≤a ∧ 2≤b ∧ 0<q ∧ C+8=2^a*3^b*q ∧
      cost 8 C=(a+2*b)*q ∧ ¬3∣q := by
  classical
  have trial : cost 8 C≤10*(C/576+1) := by
    apply cost_le_witness (a:=6) (b:=2) (q:=C/576+1)
      (by decide) (by decide) (by omega)
    norm_num
    omega
  have strict : cost 8 C<C := by omega
  have chosen : CostAt 8 C (cost 8 C) := Nat.find_spec (cost_exists 8 C)
  rcases chosen with self | ⟨a,b,q,ha,hb,hq,shape,price⟩
  · omega
  refine ⟨a,b,q,ha,hb,hq,shape,price,?_⟩
  rintro ⟨r,hr⟩
  have positive : 0<r := by omega
  have next : C+8=2^a*3^(b+1)*r := by
    rw [shape,hr,pow_succ]
    ring
  have cheap := cost_le_witness ha (by omega : 2≤b+1) positive next
  have less : (a+2*(b+1))*r < (a+2*b)*(3*r) := by
    calc
      _ < (3*(a+2*b))*r := Nat.mul_lt_mul_of_pos_right (by omega) positive
      _ = _ := by ring
  rw [price,hr] at cheap
  omega

private theorem deep_grade {C a b q : ℕ}
    (shape : C+8=2^a*3^b*q) (primitive : ¬3∣q)
    (deep : 3^10∣C+8) : 10≤b := by
  by_contra small
  have exponent : b+1≤10 := by omega
  have first : 3^(b+1)∣3^10 := Nat.pow_dvd_pow 3 exponent
  have whole : 3^(b+1)∣2^a*(3^b*q) := by
    rw [←mul_assoc,←shape]
    exact first.trans deep
  have cop : Nat.Coprime (3^(b+1)) (2^a) :=
    (by decide : Nat.Coprime 3 2).pow (b+1) a
  have cancelled : 3^(b+1)∣3^b*q := cop.dvd_of_dvd_mul_left whole
  rw [pow_succ] at cancelled
  exact primitive (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<3^b) cancelled)

/-- Entire ternary grade at least10 in physical235, under its OWN discounted
parent rank. This leaves exactly grades2 through9 as the boundary. -/
theorem comparison {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {C : ℕ}
    (cell : C%576=568) (deep : 3^10∣C+8)
    (below : TriplingAgreementBelowWith (weight bl) P C) :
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
  have exact_price : weight bl C=(26+i+2*j)*q := by
    rw [weight,if_pos cell,price]
    congr 1
    omega
  have paid_a : weight bl (2519416+2519424*(z-1))<weight bl C := by
    have equation : (2519416+2519424*(z-1))+8=2^(7+i)*3^(9+j)*q := by
      have e : (2519416+2519424*(z-1))+8=2519424*z := by omega
      rw [e]
      dsimp [z]
      rw [pow_add,pow_add]
      norm_num
      ring
    have h := minus_eight_price (bl:=bl) (a:=7+i) (b:=9+j) (q:=q)
      (by omega) (by omega) hq equation
    rw [exact_price]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hq)
  have paid_b : weight bl (3538936+3538944*(z-1))<weight bl C := by
    have equation : (3538936+3538944*(z-1))+8=2^(17+i)*3^(3+j)*q := by
      have e : (3538936+3538944*(z-1))+8=3538944*z := by omega
      rw [e]
      dsimp [z]
      rw [pow_add,pow_add]
      norm_num
      ring
    have h := minus_eight_price (bl:=bl) (a:=17+i) (b:=3+j) (q:=q)
      (by omega) (by omega) hq equation
    rw [exact_price]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hq)
  have paid_c : weight bl (2359288+2359296*(z-1))<weight bl C := by
    have equation : (2359288+2359296*(z-1))+8=2^(18+i)*3^(2+j)*q := by
      have e : (2359288+2359296*(z-1))+8=2359296*z := by omega
      rw [e]
      dsimp [z]
      rw [pow_add,pow_add]
      norm_num
      ring
    have h := minus_eight_price (bl:=bl) (a:=18+i) (b:=2+j) (q:=q)
      (by omega) (by omega) hq equation
    rw [exact_price]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hq)
  have result := TriplingPairedCycleMerger.minus_eight_at_three_prices
    hp below (z-1) paid_a paid_b paid_c
  simpa only [←parent] using result

#print axioms minimizing_witness
#print axioms comparison
end CollatzConjecture.TriplingSelectiveDeepCallback
