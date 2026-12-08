import Collatz.Ledger.TriplingJointRank

namespace CollatzConjecture

open Function

private theorem exitLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n a x : ℕ} (h : shortcutStep^[n] a = x) : P a ↔ P x := by
  subst x
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem exitAffine (n a u x v stride k : ℕ)
    (hstride : 2 ^ n * u = stride) (ha : shortcutStep^[n] a = x)
    (hs : shortcutSlope n a * u = v) :
    shortcutStep^[n] (a + stride * k) = x + v * k := by
  rw [← hstride, mul_assoc, shortcutIterate_add_pow, ha, ← mul_assoc, hs]

private theorem exitMod (m a s k : ℕ) (hs : s % m = 0) :
    (a + s * k) % m = a % m := by
  have hp : (s * k) % m = 0 := by rw [Nat.mul_mod, hs, zero_mul, Nat.zero_mod]
  rw [Nat.add_mod, hp, add_zero, Nat.mod_mod]

private theorem exitHelperWeight (a s k d : ℕ)
    (hd : d ∣ 1099511627776) (hsd : s % d = 0) (hs81 : s % 81 = 0)
    (h0 : a % d ≠ 0 % d) (h1 : a % d ≠ 1099511627775 % d)
    (h2 : a % d ≠ 1099511627768 % d) (h3 : a % d ≠ 1099511627759 % d)
    (h4 : a % 81 ≠ 1) (h5 : a % 81 ≠ 64) :
    jointTriplingWeight (a + s * k) = a + s * k := by
  have avoids {g m r : ℕ} (hgm : g ∣ m) (hs : s % g = 0) (hr : a % g ≠ r % g) :
      (a + s * k) % m ≠ r := by
    intro he
    have hh := congrArg (fun x : ℕ => x % g) he
    rw [Nat.mod_mod_of_dvd _ hgm, exitMod _ _ _ _ hs] at hh
    exact hr hh
  have h4' := avoids (g := 81) (m := 4782969) (r := 1) (by decide) hs81 h4
  have h5' := avoids (g := 81) (m := 4782969) (r := 4782952) (by decide) hs81 h5
  simp [jointTriplingWeight, avoids hd hsd h0, avoids hd hsd h1, avoids hd hsd h2,
    avoids hd hsd h3, h4', h5']

private theorem exitSelfLeWeight (b : ℕ) : b ≤ jointTriplingWeight b := by
  unfold jointTriplingWeight
  split_ifs <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem triplingAgreement_minusTwentySixExitAt {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (k : ℕ)
    (hbelow : JointTriplingAgreementBelow P (20053990 + 301989888 * k)) :
    P (20053990 + 301989888 * k) ↔ P (9 * (20053990 + 301989888 * k) - 1) := by
  have hw1 := exitHelperWeight 3387934 51018336 k 32
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hw2 := exitHelperWeight 10707544 161243136 k 64
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hlower1 : jointTriplingWeight (3387934 + 51018336 * k) <
      jointTriplingWeight (20053990 + 301989888 * k) := by
    rw [hw1]
    exact lt_of_lt_of_le (by omega) (exitSelfLeWeight _)
  have hlower2 : jointTriplingWeight (10707544 + 161243136 * k) <
      jointTriplingWeight (20053990 + 301989888 * k) := by
    rw [hw2]
    exact lt_of_lt_of_le (by omega) (exitSelfLeWeight _)
  have hc1 := hbelow (3387934 + 51018336 * k) (by omega)
    (by rw [exitMod _ _ _ _ (by decide)]) hlower1
  have hc2 := hbelow (10707544 + 161243136 * k) (by omega)
    (by rw [exitMod _ _ _ _ (by decide)]) hlower2
  rw [show 9 * (3387934 + 51018336 * k) - 1 = 30491405 + 459165024 * k by omega] at hc1
  rw [show 9 * (10707544 + 161243136 * k) - 1 = 96367895 + 1451188224 * k by omega] at hc2
  rw [show 9 * (20053990 + 301989888 * k) - 1 = 180485909 + 2717908992 * k by omega]
  have hFirst := exitAffine 20 20053990 288 3387934 51018336 301989888 k
    (by decide) (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
    (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hMiddle := exitAffine 8 96367895 5668704 30491405 459165024 1451188224 k
    (by decide) (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
    (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLastLeft := exitAffine 7 10707544 1259712 2258624 34012224 161243136 k
    (by decide) (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
    (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLastRight := exitAffine 19 180485909 5184 2258624 34012224 2717908992 k
    (by decide) (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
    (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  exact (exitLabel hp hFirst).trans (hc1.trans ((exitLabel hp hMiddle).symm.trans
    (hc2.symm.trans ((exitLabel hp hLastLeft).trans (exitLabel hp hLastRight).symm))))

/-- Two lower-weight comparisons connect the arms in the exit family at reference −26. -/
theorem triplingAgreement_of_jointMinusTwentySixExit {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ}
    (hb : b % 301989888 = 20053990) (hbelow : JointTriplingAgreementBelow P b) :
    P b ↔ P (9 * b - 1) := by
  have he : 20053990 + 301989888 * (b / 301989888) = b := by
    rw [← hb]
    exact Nat.mod_add_div b _
  rw [← he] at hbelow ⊢
  exact triplingAgreement_minusTwentySixExitAt hp _ hbelow

#print axioms triplingAgreement_of_jointMinusTwentySixExit

end CollatzConjecture
