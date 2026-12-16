import Collatz.Community.Ledger.Ray40TwoStepReversePurchase

/-! # The exact depth boundary of the two-step ray-40 donor (part lean-1844626b45ec)

`Ray40TwoStepReversePurchase` pays every original ray-40 buyer at `k ≥ 4216` with the donor
`d = 1 + 4·3^(k-1)·w` (`donor_fee : old d < old B`). Below that depth the same donor is too expensive:

* `chart_nine`: the ray chart `terminal v = 1 + 4^k w` forces `9 ∣ w` (`31381059609 = 3^22`,
  `9 ∣ 8938342107`, `gcd(4^k, 9) = 1`), so the donor is charged for every `k ≥ 1`.
* `cap`: `3·2^30·5388·(4^k+1) ≤ 152·A·(4·3^k)` for `1 ≤ k ≤ 4215` (kernel check at 4215, then downward with
  `3(4^k+1) ≤ 4^(k+1)+1`).
* `buyer_cheaper`: for `1 ≤ k ≤ 4215`, `old (buyer v) < old d` (using `buyer v < 5388·terminal v`).
* `fee_boundary`: for `k ≥ 1`, `old d < old (buyer v) ↔ 4216 ≤ k`.

So this donor removes exactly the depths `2k ≥ 8432`; shallower depths need a different donor. -/

namespace CollatzConjecture.Ray40TwoStepDonorBoundary
open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (old A)
open Row314CostedPointed (K)
open Ray40TwoStepReversePurchase (donor)
open private charged_donor from Collatz.Community.Ledger.Ray40TwoStepReversePurchase
open private old_buyer from Collatz.Community.Ledger.Ray40OddAbsoluteBudget

set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

theorem chart_nine {k v w : ℕ} (addr : terminal v=1+4^k*w) : 9 ∣ w := by
  have m : (4^k*w) % 9 = 0 := by
    have e : 8938342108+31381059609*v = 1+4^k*w := addr
    omega
  have d : 9 ∣ 4^k*w := Nat.dvd_of_mod_eq_zero m
  have cop : Nat.Coprime 9 (4^k) := Nat.Coprime.pow_right k (by decide)
  first
    | exact cop.dvd_of_dvd_mul_left d
    | exact cop.dvd_of_dvd_mul_right (by rwa [Nat.mul_comm] at d)

private theorem step_down {X Y j : ℕ} (hj : 1 ≤ j) (h : X*(4^(j+1)+1) ≤ Y*(4*3^(j+1))) :
    X*(4^j+1) ≤ Y*(4*3^j) := by
  have four : 4 ≤ 4^j := by
    calc 4 = 4^1 := by norm_num
      _ ≤ 4^j := Nat.pow_le_pow_right (by norm_num) hj
  have grow : 3*(4^j+1) ≤ 4^(j+1)+1 := by
    rw [pow_succ]
    omega
  have three : 3*(X*(4^j+1)) ≤ 3*(Y*(4*3^j)) := by
    calc 3*(X*(4^j+1)) = X*(3*(4^j+1)) := by ring
      _ ≤ X*(4^(j+1)+1) := Nat.mul_le_mul_left _ grow
      _ ≤ Y*(4*3^(j+1)) := h
      _ = 3*(Y*(4*3^j)) := by ring
  omega

private theorem cap_all : ∀ d : ℕ, d ≤ 4214 →
    3*2^30*5388*(4^(4215-d)+1) ≤ 152*A*(4*3^(4215-d))
  | 0, _ => by decide +kernel
  | d+1, hd => by
    have e : 4215-d = (4215-(d+1))+1 := by omega
    have hj : 1 ≤ 4215-(d+1) := by omega
    have hd' : d ≤ 4214 := by omega
    have ih := cap_all d hd'
    rw [e] at ih
    exact step_down hj ih

theorem cap {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 4215) :
    3*2^30*5388*(4^k+1) ≤ 152*A*(4*3^k) := by
  have e : 4215-(4215-k) = k := by omega
  have hd : 4215-k ≤ 4214 := by omega
  have h := cap_all (4215-k) hd
  rw [e] at h
  exact h

/-- Below depth `8432` the two-step donor costs more than the original buyer. -/
theorem buyer_cheaper {k v w : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 4215) (wp : 0 < w)
    (addr : terminal v=1+4^k*w) : old (buyer v) < old (donor (3^(k-1)*w)) := by
  have bsize : buyer v < 5388*terminal v := by
    show 48158230212370+169075682574336*v < 5388*(8938342108+31381059609*v)
    omega
  have tsize : terminal v ≤ (4^k+1)*w := by
    rw [addr, Nat.add_mul, one_mul]
    omega
  have qp : 3^k*w=3*(3^(k-1)*w) := by
    have power : (3:ℕ)^k=3*3^(k-1) := by rw [←pow_succ',Nat.sub_add_cancel hk1]
    rw [power, Nat.mul_assoc]
  have dl : 4*(3^k*w) ≤ 3*donor (3^(k-1)*w) := by
    rw [qp]
    unfold donor
    omega
  have unit : 9 ∣ 3^(k-1)*w := Dvd.dvd.mul_left (chart_nine addr) _
  have bound := cap hk1 hk
  apply Nat.lt_of_mul_lt_mul_left (a:=3)
  rw [charged_donor _ unit, old_buyer]
  calc
    3*(K*(2^30*buyer v)) = K*(3*2^30*buyer v) := by ac_rfl
    _ < K*(3*2^30*(5388*terminal v)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left bsize (by positivity)) (Nat.succ_pos _)
    _ ≤ K*(3*2^30*(5388*((4^k+1)*w))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ tsize))
    _ = K*((3*2^30*5388*(4^k+1))*w) := by ac_rfl
    _ ≤ K*((152*A*(4*3^k))*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w bound)
    _ = K*(152*A*(4*(3^k*w))) := by ac_rfl
    _ ≤ K*(152*A*(3*donor (3^(k-1)*w))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ dl)
    _ = 3*(K*152*A*donor (3^(k-1)*w)) := by ac_rfl

/-- The exact depth boundary of the two-step donor on the original ray. -/
theorem fee_boundary {k v w : ℕ} (hk1 : 1 ≤ k) (wp : 0 < w) (addr : terminal v=1+4^k*w) :
    old (donor (3^(k-1)*w)) < old (buyer v) ↔ 4216 ≤ k := by
  constructor
  · intro cheap
    by_contra low
    have hk : k ≤ 4215 := by omega
    exact absurd (buyer_cheaper hk1 hk wp addr) (Nat.lt_asymm cheap)
  · intro hk
    exact Ray40TwoStepReversePurchase.donor_fee hk wp addr

#print axioms chart_nine
#print axioms cap
#print axioms buyer_cheaper
#print axioms fee_boundary
end CollatzConjecture.Ray40TwoStepDonorBoundary
