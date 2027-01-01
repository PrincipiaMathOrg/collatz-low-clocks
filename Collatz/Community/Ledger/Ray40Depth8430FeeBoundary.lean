import Collatz.Community.Ledger.Ray40TwoStepDonorBoundary

namespace CollatzConjecture.Ray40Depth8430FeeBoundary

open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (A old)
open Row314CostedPointed (K)
open Ray40TwoStepReversePurchase (donor)
open private charged_donor from Collatz.Community.Ledger.Ray40TwoStepReversePurchase
open private old_buyer from Collatz.Community.Ledger.Ray40OddAbsoluteBudget
open Ray40TwoStepDonorBoundary (chart_nine)

set_option exponentiation.threshold 30000
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

/-- The exact chart slope and constant, before applying any tariff. -/
theorem buyer_affine {k v w : ℕ} (chart : terminal v = 1 + 4^k * w) :
    3^13 * buyer v = 2^33 * (4^k * w) + 6826910166 := by
  apply Nat.add_right_cancel (m := (2 : ℕ)^33)
  calc
    _ = 2^33 * terminal v + 6826910166 := by unfold buyer terminal; ring
    _ = _ := by rw [chart]; ring

private abbrev walletSlope (k : ℕ) := 3 * (2^63 * 4^k)
private abbrev walletOffset : ℕ := 3 * (2^30 * 6826910166)
private abbrev chargeSlope (k M : ℕ) := 3^13 * (A * M) * (4 * 3^k)
private abbrev chargeOffset (M : ℕ) := 3^13 * (A * M) * 3

private theorem donor_triple {k w : ℕ} (positive : 0 < k) :
    3 * donor (3^(k-1) * w) = 3 + 4 * (3^k * w) := by
  have power : (3 : ℕ)^k = 3 * 3^(k-1) := by
    rw [← pow_succ', Nat.sub_add_cancel positive]
  rw [power]
  unfold donor
  ring

private theorem wallet_scaled {k v w : ℕ} (chart : terminal v = 1 + 4^k*w) :
    3^14 * old (buyer v) = K * (walletSlope k * w + walletOffset) := by
  calc
    _ = K * (3 * 2^30 * (3^13 * buyer v)) := by rw [old_buyer]; ring
    _ = _ := by rw [buyer_affine chart]; unfold walletSlope walletOffset; ring

private theorem charge_scaled {k w M : ℕ} (positive : 0 < k) :
    3^14 * (K * A * M * donor (3^(k-1)*w)) =
      K * (chargeSlope k M * w + chargeOffset M) := by
  calc
    _ = K * (3^13 * (A*M) * (3 * donor (3^(k-1)*w))) := by ring
    _ = _ := by rw [donor_triple positive]; unfold chargeSlope chargeOffset; ring

private theorem linear_lt {a b c d w : ℕ} (positive : 0 < w)
    (slope : a ≤ b) (atOne : a+c < b+d) : a*w+c < b*w+d := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  simp only [Nat.mul_succ, Nat.add_assoc]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right u slope) _)
    (by simpa only [Nat.add_assoc] using Nat.add_lt_add_left atOne (b*u))

private theorem recover_lt {x y X Y : ℕ} (hx : 3^14 * x = K * X)
    (hy : 3^14 * y = K * Y) : x < y ↔ X < Y := by
  constructor
  · intro h
    have scaled := Nat.mul_lt_mul_of_pos_left h (show 0 < (3 : ℕ)^14 by decide)
    rw [hx,hy] at scaled
    exact Nat.lt_of_mul_lt_mul_left scaled
  · intro h
    apply Nat.lt_of_mul_lt_mul_left (a := (3 : ℕ)^14)
    rw [hx,hy]
    exact Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos _)

private theorem charged_donor_scaled {k v w : ℕ} (positive : 0 < k)
    (chart : terminal v = 1 + 4^k*w) :
    3^14 * old (donor (3^(k-1)*w)) =
      K * (chargeSlope k 152 * w + chargeOffset 152) := by
  have paidResidue : 9 ∣ 3^(k-1)*w := dvd_mul_of_dvd_right (chart_nine chart) _
  calc
    _ = 3^14 * (K*A*152*donor (3^(k-1)*w)) := by rw [charged_donor _ paidResidue]; ring
    _ = _ := charge_scaled positive

private theorem donor_ratio {k v w L U H : ℕ} (positive : 0 < k) (wp : 0 < w)
    (chart : terminal v = 1 + 4^k*w)
    (lowSlope : L*walletSlope k ≤ H*chargeSlope k 152)
    (lowOne : L*(walletSlope k+walletOffset) < H*(chargeSlope k 152+chargeOffset 152))
    (highSlope : H*chargeSlope k 152 ≤ U*walletSlope k)
    (highOne : H*(chargeSlope k 152+chargeOffset 152) < U*(walletSlope k+walletOffset)) :
    L*old (buyer v) < H*old (donor (3^(k-1)*w)) ∧
      H*old (donor (3^(k-1)*w)) < U*old (buyer v) := by
  have b (x : ℕ) :
      3^14*(x*old (buyer v)) = K*(x*(walletSlope k*w+walletOffset)) := calc
    _ = x*(3^14*old (buyer v)) := by ring
    _ = _ := by rw [wallet_scaled chart]; ring
  have d (x : ℕ) :
      3^14*(x*old (donor (3^(k-1)*w))) = K*(x*(chargeSlope k 152*w+chargeOffset 152)) := calc
    _ = x*(3^14*old (donor (3^(k-1)*w))) := by ring
    _ = _ := by rw [charged_donor_scaled positive chart]; ring
  refine ⟨(recover_lt (b L) (d H)).mpr ?_, (recover_lt (d H) (b U)).mpr ?_⟩
  · rw [Nat.mul_add,← Nat.mul_assoc L,Nat.mul_add,← Nat.mul_assoc H]
    exact linear_lt wp lowSlope (by simpa only [Nat.mul_add] using lowOne)
  · rw [Nat.mul_add,← Nat.mul_assoc H,Nat.mul_add,← Nat.mul_assoc U]
    exact linear_lt wp highSlope (by simpa only [Nat.mul_add] using highOne)

/-- The original donor costs between 1.307271 and 1.307272 times the buyer at depth 8430. -/
theorem donor_ratio_4215 {v w : ℕ} (wp : 0 < w) (chart : terminal v = 1 + 4^4215*w) :
    1307271*old (buyer v) < 1000000*old (donor (3^4214*w)) ∧
      1000000*old (donor (3^4214*w)) < 1307272*old (buyer v) :=
  donor_ratio (by decide) wp chart (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The same donor costs between 0.980453 and 0.980454 times the buyer at depth 8432. -/
theorem donor_ratio_4216 {v w : ℕ} (wp : 0 < w) (chart : terminal v = 1 + 4^4216*w) :
    980453*old (buyer v) < 1000000*old (donor (3^4215*w)) ∧
      1000000*old (donor (3^4215*w)) < 980454*old (buyer v) :=
  donor_ratio (by decide) wp chart (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem hypothetical_comparison {k v w M : ℕ} (positive : 0<k)
    (chart : terminal v = 1 + 4^k*w) :
    K*A*M*donor (3^(k-1)*w) < old (buyer v) ↔
      chargeSlope k M*w+chargeOffset M < walletSlope k*w+walletOffset :=
  recover_lt (charge_scaled positive) (wallet_scaled chart)

/-- The two-step donor could be purchased at depth 8430 precisely up to the integer
coefficient 116 when priced at K*A times that coefficient times its value. -/
theorem donor_multiplier_4215 {v w M : ℕ} (wp : 0 < w)
    (chart : terminal v = 1 + 4^4215*w) :
    K*A*M*donor (3^4214*w) < old (buyer v) ↔ M ≤ 116 := by
  have fits : K*A*116*donor (3^4214*w) < old (buyer v) := by
    apply (hypothetical_comparison (by decide) chart).mpr
    exact linear_lt wp (by decide +kernel) (by decide +kernel)
  have fails : old (buyer v) < K*A*117*donor (3^4214*w) := by
    apply (recover_lt (wallet_scaled chart) (charge_scaled (k := 4215) (by decide))).mpr
    exact linear_lt wp (by decide +kernel) (by decide +kernel)
  constructor
  · intro cheap
    by_contra! cap
    have large : K*A*117*donor (3^4214*w) ≤ K*A*M*donor (3^4214*w) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)
    exact (Nat.not_lt_of_ge (fails.le.trans large)) cheap
  · intro cap
    have small : K*A*M*donor (3^4214*w) ≤ K*A*116*donor (3^4214*w) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)
    exact small.trans_lt fits

/-- At depth 8430 a strictly affordable helper on the actual charged tariff
must be physically smaller than 1.0199358519 times the lower-arm cofactor. -/
theorem charged_slope_4215 {v w d : ℕ} (wp : 0 < w) (chart : terminal v = 1+4^4215*w)
    (charged : old d = K*152*A*d) (cheap : old d < old (buyer v)) :
    10000000000*d < 10199358519*(3^4215*w) := by
  have dyadicWallet : 3^13 * old (buyer v) = K * ((2^63*4^4215)*w+2^30*6826910166) := by
    rw [old_buyer]
    calc
      _ = K*(2^30*(3^13*buyer v)) := by ring
      _ = _ := by rw [buyer_affine chart]; ring
  let F := 3^13 * (152*A)
  have scaled := Nat.mul_lt_mul_of_pos_left cheap (by decide : 0 < (3 : ℕ)^13)
  have chargedScaled : 3^13*old d = K*(F*d) := by rw [charged]; unfold F; ring
  rw [chargedScaled,dyadicWallet] at scaled
  have cost := Nat.lt_of_mul_lt_mul_left scaled
  have coeff : 10000000000*(2^63*4^4215+2^30*6826910166) ≤ F*10199358519*3^4215 :=
    by decide +kernel
  apply Nat.lt_of_mul_lt_mul_left (a := F)
  calc
    _ = 10000000000*(F*d) := by ring
    _ < 10000000000*((2^63*4^4215)*w+2^30*6826910166) :=
      Nat.mul_lt_mul_of_pos_left cost (by decide)
    _ ≤ 10000000000*((2^63*4^4215)*w+(2^30*6826910166)*w) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ wp) _)
    _ = (10000000000*(2^63*4^4215+2^30*6826910166))*w := by ring
    _ ≤ (F*10199358519*3^4215)*w := Nat.mul_le_mul_right w coeff
    _ = _ := by ring

#print axioms buyer_affine
#print axioms donor_ratio_4215
#print axioms donor_ratio_4216
#print axioms donor_multiplier_4215
#print axioms charged_slope_4215
end CollatzConjecture.Ray40Depth8430FeeBoundary
