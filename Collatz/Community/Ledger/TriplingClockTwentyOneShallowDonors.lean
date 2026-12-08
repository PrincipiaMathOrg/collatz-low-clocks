import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingEarlySignedCutoff
import Collatz.Ledger.TriplingUpperHalvingReturn

namespace CollatzConjecture.TriplingClockTwentyOneShallowDonors

/-- Both an ordinary ancestor and a chain of funded comparisons can lead to the donor. -/
structure DonorRoute where
  donor : EarlySignedAffine
  path : List EarlySignedStep
  joinClocks : ℕ × ℕ

def checkDonorRoute (budget start : EarlySignedAffine) (x : ℕ) (c : DonorRoute) : Bool :=
  decide (0 < c.donor.seed ∧ 38 * c.donor.seed < budget.seed ∧
    38 * c.donor.stride ≤ budget.stride) &&
    earlySignedCheck budget c.donor x c.joinClocks start c.path

theorem triplingAffineIntervalDonor38RouteToOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {budget start : EarlySignedAffine} {x : ℕ} {c : DonorRoute}
    (valid : checkDonorRoute budget start x c = true)
    (j : ℕ) {bound : ℕ} (hb : budget.value j ≤ bound)
    (below : TriplingAgreementBelowWith W P bound) : P (start.value j) ↔ P 1 := by
  simp only [checkDonorRoute, Bool.and_eq_true] at valid
  obtain ⟨cost, path⟩ := valid
  obtain ⟨pos, seed, stride⟩ := of_decide_eq_true cost
  have priced : 38 * c.donor.value j < budget.value j := by
    simp only [EarlySignedAffine.value, Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le seed (Nat.mul_le_mul_right j stride)
  exact (earlySignedCheck_sound hp hw path j hb below).trans
    (TriplingInitialInterval38.initial_interval hp hw below
      (pos.trans_le (Nat.le_add_right _ _))
      (priced.trans_le (hb.trans ((extendedTriplingWeight_ge _).trans (hw.1 _)))))

theorem triplingAffineIntervalDonor38PairAtParent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {budget left right : EarlySignedAffine} {x : ℕ} {a b : DonorRoute}
    (ha : checkDonorRoute budget left x a = true) (hb : checkDonorRoute budget right x b = true)
    (j : ℕ) {bound : ℕ} (hc : budget.value j ≤ bound) (below : TriplingAgreementBelowWith W P bound) :
    P (left.value j) ↔ P (right.value j) :=
  (triplingAffineIntervalDonor38RouteToOne hp hw ha j hc below).trans
    (triplingAffineIntervalDonor38RouteToOne hp hw hb j hc below).symm


private structure ShallowClockRow where
  u0 : ℕ
  steps : ℕ
  donor : EarlySignedAffine

private def shallowRow (i : Fin 10) : ShallowClockRow := match i.val with
  | 0 => ⟨2873875, 22, ⟨121379, 177147⟩⟩
  | 1 => ⟨3754161, 17, ⟨187921, 209952⟩⟩
  | 2 => ⟨1251387, 21, ⟨105706, 354294⟩⟩
  | 3 => ⟨417129, 15, ⟨83521, 839808⟩⟩
  | 4 => ⟨139043, 5, ⟨39106, 1179648⟩⟩
  | 5 => ⟨1444449, 2, ⟨1083337, 3145728⟩⟩
  | 6 => ⟨481483, 0, ⟨481483, 4194304⟩⟩
  | 7 => ⟨2956697, 0, ⟨2956697, 4194304⟩⟩
  | 8 => ⟨2383667, 0, ⟨2383667, 4194304⟩⟩
  | _ => ⟨2192657, 0, ⟨2192657, 4194304⟩⟩
private def shallowBudget (i : Fin 10) : EarlySignedAffine :=
  ⟨2 ^ max 1 i.val * (shallowRow i).u0, 2 ^ max 1 i.val * 4194304⟩

private def shallowStart (i : Fin 10) : EarlySignedAffine := ⟨(shallowRow i).u0, 4194304⟩

private def shallowDonor (i : Fin 10) : DonorRoute :=
  ⟨(shallowRow i).donor, [], ((shallowRow i).steps, 0)⟩

private def shallowGood (i : Fin 10) : Prop :=
  (shallowRow i).u0 < 4194304 ∧
  (3^(i.val+3) * (shallowRow i).u0) % 4194304 = 2097153 ∧
  Nat.gcd 4194304 (3^(i.val+3)) = 1 ∧
  38 * 3^(i.val+3) ≤ 2097152 * 2^(max 1 i.val) ∧
  checkDonorRoute (shallowBudget i) (shallowStart i) 0 (shallowDonor i) = true

private instance (i : Fin 10) : Decidable (shallowGood i) := by unfold shallowGood; infer_instance

set_option maxRecDepth 5000 in
private theorem allShallowRows : ∀ i : Fin 10, shallowGood i := by decide +kernel

private theorem stripHalvings {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (d u : ℕ) :
    P (2^d*u) ↔ P u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.mul_comm (2^d) 2, Nat.mul_assoc]
    exact (hp _).trans (by simpa [shortcutStep] using ih)

/-- Both physical phases of clock 21 at every depth from one through nine.
The forward donors work for every positive cofactor, without a residue guard on the parent. -/
theorem triplingAgreementClockTwentyOneDepthsOneThroughNine {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (lo : 1 ≤ d) (hi : d ≤ 9) (phase : D = d+2 ∨ D = d+3)
    (hv : Odd v) (shape : 3^D*u = 1+2^21*v) (below : TriplingAgreementBelowWith W P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  let i : Fin 10 := ⟨D-3, by omega⟩
  have hD : i.val+3=D := by dsimp [i]; omega
  obtain ⟨smallSeed, res, gcd, cap, witness⟩ := allShallowRows i
  rw [hD] at res gcd cap
  have hprod : 3^D*u ≡ 3^D*(shallowRow i).u0 [MOD 4194304] := by
    change (3^D*u)%4194304 = (3^D*(shallowRow i).u0)%4194304
    rw [res, shape]
    obtain ⟨w, hw'⟩ := hv
    change (1+2097152*v)%4194304=2097153
    omega
  have hcancel := Nat.ModEq.cancel_left_div_gcd (by decide : 0<4194304) hprod
  rw [gcd, Nat.div_one] at hcancel
  change u % 4194304 = (shallowRow i).u0 % 4194304 at hcancel
  rw [Nat.mod_eq_of_lt smallSeed] at hcancel
  have hu : (shallowStart i).value (u/4194304) = u := by
    change (shallowRow i).u0 + 4194304*(u/4194304) = u
    rw [← hcancel, Nat.mod_add_div]
  have he : max 1 i.val ≤ d := by dsimp [i]; omega
  have hpow : 2^(max 1 i.val) ≤ 2^d := Nat.pow_le_pow_right (by decide) he
  have budget : (shallowBudget i).value (u/4194304) ≤ 2^d*u := by
    change 2^(max 1 i.val)*(shallowRow i).u0 + (2^(max 1 i.val)*4194304)*(u/4194304) ≤ 2^d*u
    rw [Nat.mul_assoc, ← Nat.mul_add]
    change 2^(max 1 i.val)*(shallowStart i).value (u/4194304) ≤ 2^d*u
    rw [hu]
    exact Nat.mul_le_mul_right u hpow
  have donor := triplingAffineIntervalDonor38RouteToOne hp hw witness (u/4194304) budget below
  rw [hu] at donor
  have posU : 0<u := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at shape; omega
  have posV : 0<v := by obtain ⟨w, hw'⟩ := hv; omega
  have price : 38*v < 2^d*u := by
    have hlt : 2097152*(38*v) < 38*(3^D*u) := by
      rw [shape]
      change 2097152*(38*v) < 38*(1+2097152*v)
      omega
    have hle := Nat.mul_le_mul_right u (cap.trans (Nat.mul_le_mul_left 2097152 hpow))
    rw [Nat.mul_assoc, Nat.mul_assoc] at hle
    exact Nat.lt_of_mul_lt_mul_left (hlt.trans_le hle)
  have paid := TriplingInitialInterval38.initial_interval hp hw below posV
    (price.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have lower := stripHalvings hp d u
  exact lower.trans (donor.trans (paid.symm.trans
    (triplingUpperHalving_upperLabel hp posU (by decide : 2≤21) phase shape).symm))

#print axioms triplingAgreementClockTwentyOneDepthsOneThroughNine
end CollatzConjecture.TriplingClockTwentyOneShallowDonors
