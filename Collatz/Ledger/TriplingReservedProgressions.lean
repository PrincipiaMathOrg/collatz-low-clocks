import Collatz.Ledger.WeightedTriplingClosure

/-!
# Tripling descent in reserved and ternary progressions

Each finite chain was constructed from signed cycle phases and checked on an
entire affine progression. The final two theorems use these chains to shrink
the shallow induction hypothesis under the original weight.
-/

namespace CollatzConjecture

open Function

private theorem triplingBudget_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n a x : ℕ} (h : shortcutStep^[n] a = x) : P a ↔ P x := by
  subst x
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem triplingBudget_affine (n a u x v stride k : ℕ)
    (hstride : 2 ^ n * u = stride) (ha : shortcutStep^[n] a = x)
    (hs : shortcutSlope n a * u = v) :
    shortcutStep^[n] (a + stride * k) = x + v * k := by
  rw [← hstride, mul_assoc, shortcutIterate_add_pow, ha, ← mul_assoc, hs]

private theorem triplingBudget_mod (m a s k : ℕ) (hs : s % m = 0) :
    (a + s * k) % m = a % m := by
  have hp : (s * k) % m = 0 := by rw [Nat.mul_mod, hs, zero_mul, Nat.zero_mod]
  rw [Nat.add_mod, hp, add_zero, Nat.mod_mod]

private theorem triplingBudget_ruleNever (g m a s k r : ℕ)
    (hgm : g ∣ m) (hs : s % g = 0) (hr : a % g ≠ r % g) :
    (a + s * k) % m ≠ r := by
  intro h
  have hh := congrArg (fun x : ℕ => x % g) h
  rw [Nat.mod_mod_of_dvd _ hgm, triplingBudget_mod _ _ _ _ hs] at hh
  exact hr hh

private theorem triplingBudget_Q (a s k : ℕ) (ha : 0 < a) :
    9 * (a + s * k) - 1 = (9 * a - 1) + (9 * s) * k := by
  rw [Nat.mul_add, Nat.mul_assoc]
  have h : 1 ≤ 9 * a := by omega
  generalize 9 * a = x at h ⊢
  generalize 9 * (s * k) = y
  omega

private theorem triplingBudget_scaledLt (a s u v p q k : ℕ)
    (ha : p * a < q * u) (hs : p * s ≤ q * v) :
    p * (a + s * k) < q * (u + v * k) := by
  simpa only [Nat.mul_add, ← Nat.mul_assoc] using
    Nat.add_lt_add_of_lt_of_le ha (Nat.mul_le_mul_right k hs)

private theorem triplingBudget_self_le_weight (n : ℕ) : n ≤ triplingWeight n := by
  by_cases h : TriplingDeep n
  · rw [triplingWeight_of_deep h]
    exact Nat.le_mul_of_pos_left n (by decide)
  · rw [triplingWeight_of_shallow h]

private theorem triplingBudget_weightLt_of_deep_imp {c b : ℕ} (h : c < b)
    (himp : TriplingDeep c → TriplingDeep b) : triplingWeight c < triplingWeight b := by
  by_cases hc : TriplingDeep c
  · rw [triplingWeight_of_deep hc, triplingWeight_of_deep (himp hc)]
    exact Nat.mul_lt_mul_of_pos_left h (by decide)
  · rw [triplingWeight_of_shallow hc]
    exact h.trans_le (triplingBudget_self_le_weight b)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- Weighted descent on the admissible lifts of -1835 modulo 2^56. -/
theorem triplingAgreement_near_minus1835 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k : ℕ)
    (hbelow : TriplingAgreementBelow P (648518346341349589 + 648518346341351424 * k)) : P (648518346341349589 + 648518346341351424 * k) ↔ P (9 * (648518346341349589 + 648518346341351424 * k) - 1) := by
  have hTargetRank : 1 * (648518346341349589 + 648518346341351424 * k) ≤ triplingWeight (648518346341349589 + 648518346341351424 * k) := by
    simpa only [one_mul] using triplingBudget_self_le_weight (648518346341349589 + 648518346341351424 * k)
  have hRank0 : triplingWeight (20266198323167206 + 20266198323167232 * k) ≤ 1 * (20266198323167206 + 20266198323167232 * k) := by
    have hs : ¬ TriplingDeep (20266198323167206 + 20266198323167232 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (20266198323167206 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (20266198323167206 + 20266198323167232 * k) + 8 = (20266198323167214 + 20266198323167232 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (20266198323167214 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (20266198323167206 + 20266198323167232 * k) + 17 = (20266198323167223 + 20266198323167232 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (20266198323167223 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (20266198323167206 + 20266198323167232 * k) + 1 = (20266198323167207 + 20266198323167232 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (20266198323167207 : ℕ) % 1099511627776 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict0 : triplingWeight (20266198323167206 + 20266198323167232 * k) < triplingWeight (648518346341349589 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 20266198323167206 20266198323167232 648518346341349589 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos0 : 0 < (20266198323167206 + 20266198323167232 * k) := by omega
  have hMod0 : (20266198323167206 + 20266198323167232 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (20266198323167206 + 20266198323167232 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 20266198323167206 20266198323167232 k (by decide)] at hCompare0
  have hRank1 : triplingWeight (22799473113563110 + 22799473113563136 * k) ≤ 1 * (22799473113563110 + 22799473113563136 * k) := by
    have hs : ¬ TriplingDeep (22799473113563110 + 22799473113563136 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (22799473113563110 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (22799473113563110 + 22799473113563136 * k) + 8 = (22799473113563118 + 22799473113563136 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (22799473113563118 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (22799473113563110 + 22799473113563136 * k) + 17 = (22799473113563127 + 22799473113563136 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (22799473113563127 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (22799473113563110 + 22799473113563136 * k) + 1 = (22799473113563111 + 22799473113563136 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (22799473113563111 : ℕ) % 1099511627776 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict1 : triplingWeight (22799473113563110 + 22799473113563136 * k) < triplingWeight (648518346341349589 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 22799473113563110 22799473113563136 648518346341349589 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos1 : 0 < (22799473113563110 + 22799473113563136 * k) := by omega
  have hMod1 : (22799473113563110 + 22799473113563136 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (22799473113563110 + 22799473113563136 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 22799473113563110 22799473113563136 k (by decide)] at hCompare1
  have hRank2 : triplingWeight (10133099161583590 + 10133099161583616 * k) ≤ 1 * (10133099161583590 + 10133099161583616 * k) := by
    have hs : ¬ TriplingDeep (10133099161583590 + 10133099161583616 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (10133099161583590 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (10133099161583590 + 10133099161583616 * k) + 8 = (10133099161583598 + 10133099161583616 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (10133099161583598 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (10133099161583590 + 10133099161583616 * k) + 17 = (10133099161583607 + 10133099161583616 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (10133099161583607 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (10133099161583590 + 10133099161583616 * k) + 1 = (10133099161583591 + 10133099161583616 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (10133099161583591 : ℕ) % 1099511627776 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict2 : triplingWeight (10133099161583590 + 10133099161583616 * k) < triplingWeight (648518346341349589 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 10133099161583590 10133099161583616 648518346341349589 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos2 : 0 < (10133099161583590 + 10133099161583616 * k) := by omega
  have hMod2 : (10133099161583590 + 10133099161583616 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (10133099161583590 + 10133099161583616 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 10133099161583590 10133099161583616 k (by decide)] at hCompare2
  have hRank3 : triplingWeight (20542695432781798 + 20542695432781824 * k) ≤ 1 * (20542695432781798 + 20542695432781824 * k) := by
    have hs : ¬ TriplingDeep (20542695432781798 + 20542695432781824 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 4294967296 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (20542695432781798 : ℕ) % 4294967296 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 4294967296 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (20542695432781798 + 20542695432781824 * k) + 8 = (20542695432781806 + 20542695432781824 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (20542695432781806 : ℕ) % 4294967296 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 4294967296 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (20542695432781798 + 20542695432781824 * k) + 17 = (20542695432781815 + 20542695432781824 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (20542695432781815 : ℕ) % 4294967296 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 4294967296 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (20542695432781798 + 20542695432781824 * k) + 1 = (20542695432781799 + 20542695432781824 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (20542695432781799 : ℕ) % 4294967296 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict3 : triplingWeight (20542695432781798 + 20542695432781824 * k) < triplingWeight (648518346341349589 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank3 (lt_of_lt_of_le
      (triplingBudget_scaledLt 20542695432781798 20542695432781824 648518346341349589 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos3 : 0 < (20542695432781798 + 20542695432781824 * k) := by omega
  have hMod3 : (20542695432781798 + 20542695432781824 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare3 := hbelow (20542695432781798 + 20542695432781824 * k) hPos3 hMod3 hStrict3
  rw [triplingBudget_Q 20542695432781798 20542695432781824 k (by decide)] at hCompare3
  have hLeft0 : shortcutStep^[16] (648518346341349589 + 648518346341351424 * k) = (801543976648703 + 801543976648704 * k) := by
    exact triplingBudget_affine 16 648518346341349589 9895604649984 801543976648703 801543976648704 648518346341351424 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[11] (182395784908504853 + 182395784908505088 * k) = (801543976648703 + 801543976648704 * k) := by
    exact triplingBudget_affine 11 182395784908504853 89060441849856 801543976648703 801543976648704 182395784908505088 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[8] (20266198323167206 + 20266198323167232 * k) = (6412351813189625 + 6412351813189632 * k) := by
    exact triplingBudget_affine 8 20266198323167206 79164837199872 6412351813189625 6412351813189632 20266198323167232 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[5] (22799473113563110 + 22799473113563136 * k) = (6412351813189625 + 6412351813189632 * k) := by
    exact triplingBudget_affine 5 22799473113563110 712483534798848 6412351813189625 6412351813189632 22799473113563136 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[11] (205195258022067989 + 205195258022068224 * k) = (901736973729791 + 901736973729792 * k) := by
    exact triplingBudget_affine 11 205195258022067989 100192997081088 901736973729791 901736973729792 205195258022068224 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[13] (91197892454252309 + 91197892454252544 * k) = (901736973729791 + 901736973729792 * k) := by
    exact triplingBudget_affine 13 91197892454252309 11132555231232 901736973729791 901736973729792 91197892454252544 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[23] (10133099161583590 + 10133099161583616 * k) = (5777633090469881 + 5777633090469888 * k) := by
    exact triplingBudget_affine 23 10133099161583590 1207959552 5777633090469881 5777633090469888 10133099161583616 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[5] (20542695432781798 + 20542695432781824 * k) = (5777633090469881 + 5777633090469888 * k) := by
    exact triplingBudget_affine 5 20542695432781798 641959232274432 5777633090469881 5777633090469888 20542695432781824 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft8 : shortcutStep^[11] (184884258895036181 + 184884258895036416 * k) = (812479653347327 + 812479653347328 * k) := by
    exact triplingBudget_affine 11 184884258895036181 90275517038592 812479653347327 812479653347328 184884258895036416 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight8 : shortcutStep^[35] (5836665117072146300 + 5836665117072162816 * k) = (812479653347327 + 812479653347328 * k) := by
    exact triplingBudget_affine 35 5836665117072146300 169869312 812479653347327 812479653347328 5836665117072162816 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 648518346341349589 648518346341351424 k (by decide)]
  calc
    P (648518346341349589 + 648518346341351424 * k) ↔ P (182395784908504853 + 182395784908505088 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (20266198323167206 + 20266198323167232 * k) := hCompare0.symm
    _ ↔ P (22799473113563110 + 22799473113563136 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (205195258022067989 + 205195258022068224 * k) := hCompare1
    _ ↔ P (91197892454252309 + 91197892454252544 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (10133099161583590 + 10133099161583616 * k) := hCompare2.symm
    _ ↔ P (20542695432781798 + 20542695432781824 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm
    _ ↔ P (184884258895036181 + 184884258895036416 * k) := hCompare3
    _ ↔ P (5836665117072146300 + 5836665117072162816 * k) := (triplingBudget_label hp hLeft8).trans (triplingBudget_label hp hRight8).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- Weighted descent on the admissible lifts of -1016 modulo 2^56. -/
theorem triplingAgreement_near_minus1016 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k : ℕ)
    (hbelow : TriplingAgreementBelow P (648518346341350408 + 648518346341351424 * k)) : P (648518346341350408 + 648518346341351424 * k) ↔ P (9 * (648518346341350408 + 648518346341351424 * k) - 1) := by
  have hTargetRank : 1 * (648518346341350408 + 648518346341351424 * k) ≤ triplingWeight (648518346341350408 + 648518346341351424 * k) := by
    simpa only [one_mul] using triplingBudget_self_le_weight (648518346341350408 + 648518346341351424 * k)
  have hRank0 : triplingWeight (5066549580791782 + 5066549580791808 * k) ≤ 1 * (5066549580791782 + 5066549580791808 * k) := by
    have hs : ¬ TriplingDeep (5066549580791782 + 5066549580791808 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (5066549580791782 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (5066549580791782 + 5066549580791808 * k) + 8 = (5066549580791790 + 5066549580791808 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (5066549580791790 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (5066549580791782 + 5066549580791808 * k) + 17 = (5066549580791799 + 5066549580791808 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (5066549580791799 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (5066549580791782 + 5066549580791808 * k) + 1 = (5066549580791783 + 5066549580791808 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (5066549580791783 : ℕ) % 1099511627776 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict0 : triplingWeight (5066549580791782 + 5066549580791808 * k) < triplingWeight (648518346341350408 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 5066549580791782 5066549580791808 648518346341350408 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos0 : 0 < (5066549580791782 + 5066549580791808 * k) := by omega
  have hMod0 : (5066549580791782 + 5066549580791808 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (5066549580791782 + 5066549580791808 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 5066549580791782 5066549580791808 k (by decide)] at hCompare0
  have hRank1 : triplingWeight (5699868278390758 + 5699868278390784 * k) ≤ 1 * (5699868278390758 + 5699868278390784 * k) := by
    have hs : ¬ TriplingDeep (5699868278390758 + 5699868278390784 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (5699868278390758 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (5699868278390758 + 5699868278390784 * k) + 8 = (5699868278390766 + 5699868278390784 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (5699868278390766 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (5699868278390758 + 5699868278390784 * k) + 17 = (5699868278390775 + 5699868278390784 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (5699868278390775 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (5699868278390758 + 5699868278390784 * k) + 1 = (5699868278390759 + 5699868278390784 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (5699868278390759 : ℕ) % 1099511627776 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict1 : triplingWeight (5699868278390758 + 5699868278390784 * k) < triplingWeight (648518346341350408 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 5699868278390758 5699868278390784 648518346341350408 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos1 : 0 < (5699868278390758 + 5699868278390784 * k) := by omega
  have hMod1 : (5699868278390758 + 5699868278390784 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (5699868278390758 + 5699868278390784 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 5699868278390758 5699868278390784 k (by decide)] at hCompare1
  have hRank2 : triplingWeight (2533274790395878 + 2533274790395904 * k) ≤ 1 * (2533274790395878 + 2533274790395904 * k) := by
    have hs : ¬ TriplingDeep (2533274790395878 + 2533274790395904 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (2533274790395878 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (2533274790395878 + 2533274790395904 * k) + 8 = (2533274790395886 + 2533274790395904 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (2533274790395886 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (2533274790395878 + 2533274790395904 * k) + 17 = (2533274790395895 + 2533274790395904 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (2533274790395895 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (2533274790395878 + 2533274790395904 * k) + 1 = (2533274790395879 + 2533274790395904 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (2533274790395879 : ℕ) % 1099511627776 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict2 : triplingWeight (2533274790395878 + 2533274790395904 * k) < triplingWeight (648518346341350408 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 2533274790395878 2533274790395904 648518346341350408 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos2 : 0 < (2533274790395878 + 2533274790395904 * k) := by omega
  have hMod2 : (2533274790395878 + 2533274790395904 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (2533274790395878 + 2533274790395904 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 2533274790395878 2533274790395904 k (by decide)] at hCompare2
  have hRank3 : triplingWeight (3606947894919142 + 3606947894919168 * k) ≤ 1 * (3606947894919142 + 3606947894919168 * k) := by
    have hs : ¬ TriplingDeep (3606947894919142 + 3606947894919168 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 549755813888 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (3606947894919142 : ℕ) % 549755813888 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 549755813888 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (3606947894919142 + 3606947894919168 * k) + 8 = (3606947894919150 + 3606947894919168 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (3606947894919150 : ℕ) % 549755813888 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 549755813888 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (3606947894919142 + 3606947894919168 * k) + 17 = (3606947894919159 + 3606947894919168 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (3606947894919159 : ℕ) % 549755813888 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 549755813888 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (3606947894919142 + 3606947894919168 * k) + 1 = (3606947894919143 + 3606947894919168 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (3606947894919143 : ℕ) % 549755813888 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict3 : triplingWeight (3606947894919142 + 3606947894919168 * k) < triplingWeight (648518346341350408 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank3 (lt_of_lt_of_le
      (triplingBudget_scaledLt 3606947894919142 3606947894919168 648518346341350408 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos3 : 0 < (3606947894919142 + 3606947894919168 * k) := by omega
  have hMod3 : (3606947894919142 + 3606947894919168 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare3 := hbelow (3606947894919142 + 3606947894919168 * k) hPos3 hMod3 hStrict3
  rw [triplingBudget_Q 3606947894919142 3606947894919168 k (by decide)] at hCompare3
  have hRank4 : triplingWeight (316659348799462 + 316659348799488 * k) ≤ 1 * (316659348799462 + 316659348799488 * k) := by
    have hs : ¬ TriplingDeep (316659348799462 + 316659348799488 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (316659348799462 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (316659348799462 + 316659348799488 * k) + 8 = (316659348799470 + 316659348799488 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (316659348799470 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (316659348799462 + 316659348799488 * k) + 17 = (316659348799479 + 316659348799488 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (316659348799479 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (316659348799462 + 316659348799488 * k) + 1 = (316659348799463 + 316659348799488 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (316659348799463 : ℕ) % 1099511627776 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict4 : triplingWeight (316659348799462 + 316659348799488 * k) < triplingWeight (648518346341350408 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank4 (lt_of_lt_of_le
      (triplingBudget_scaledLt 316659348799462 316659348799488 648518346341350408 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos4 : 0 < (316659348799462 + 316659348799488 * k) := by omega
  have hMod4 : (316659348799462 + 316659348799488 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare4 := hbelow (316659348799462 + 316659348799488 * k) hPos4 hMod4 hStrict4
  rw [triplingBudget_Q 316659348799462 316659348799488 k (by decide)] at hCompare4
  have hRank5 : triplingWeight (641959232274406 + 641959232274432 * k) ≤ 1 * (641959232274406 + 641959232274432 * k) := by
    have hs : ¬ TriplingDeep (641959232274406 + 641959232274432 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 134217728 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (641959232274406 : ℕ) % 134217728 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 134217728 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (641959232274406 + 641959232274432 * k) + 8 = (641959232274414 + 641959232274432 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (641959232274414 : ℕ) % 134217728 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 134217728 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (641959232274406 + 641959232274432 * k) + 17 = (641959232274423 + 641959232274432 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (641959232274423 : ℕ) % 134217728 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 134217728 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (641959232274406 + 641959232274432 * k) + 1 = (641959232274407 + 641959232274432 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (641959232274407 : ℕ) % 134217728 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict5 : triplingWeight (641959232274406 + 641959232274432 * k) < triplingWeight (648518346341350408 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank5 (lt_of_lt_of_le
      (triplingBudget_scaledLt 641959232274406 641959232274432 648518346341350408 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos5 : 0 < (641959232274406 + 641959232274432 * k) := by omega
  have hMod5 : (641959232274406 + 641959232274432 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare5 := hbelow (641959232274406 + 641959232274432 * k) hPos5 hMod5 hStrict5
  rw [triplingBudget_Q 641959232274406 641959232274432 k (by decide)] at hCompare5
  have hLeft0 : shortcutStep^[21] (648518346341350408 + 648518346341351424 * k) = (676302730297343 + 676302730297344 * k) := by
    exact triplingBudget_affine 21 648518346341350408 309237645312 676302730297343 676302730297344 648518346341351424 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[14] (45598946227126037 + 45598946227126272 * k) = (676302730297343 + 676302730297344 * k) := by
    exact triplingBudget_affine 14 45598946227126037 2783138807808 676302730297343 676302730297344 45598946227126272 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[8] (5066549580791782 + 5066549580791808 * k) = (1603087953297401 + 1603087953297408 * k) := by
    exact triplingBudget_affine 8 5066549580791782 19791209299968 1603087953297401 1603087953297408 5066549580791808 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[5] (5699868278390758 + 5699868278390784 * k) = (1603087953297401 + 1603087953297408 * k) := by
    exact triplingBudget_affine 5 5699868278390758 178120883699712 1603087953297401 1603087953297408 5699868278390784 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[11] (51298814505516821 + 51298814505517056 * k) = (225434243432447 + 225434243432448 * k) := by
    exact triplingBudget_affine 11 51298814505516821 25048249270272 225434243432447 225434243432448 51298814505517056 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[13] (22799473113562901 + 22799473113563136 * k) = (225434243432447 + 225434243432448 * k) := by
    exact triplingBudget_affine 13 22799473113562901 2783138807808 225434243432447 225434243432448 22799473113563136 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[14] (2533274790395878 + 2533274790395904 * k) = (1014454095446009 + 1014454095446016 * k) := by
    exact triplingBudget_affine 14 2533274790395878 154618822656 1014454095446009 1014454095446016 2533274790395904 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[5] (3606947894919142 + 3606947894919168 * k) = (1014454095446009 + 1014454095446016 * k) := by
    exact triplingBudget_affine 5 3606947894919142 112717121716224 1014454095446009 1014454095446016 3606947894919168 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft8 : shortcutStep^[11] (32462531054272277 + 32462531054272512 * k) = (142657607172095 + 142657607172096 * k) := by
    exact triplingBudget_affine 11 32462531054272277 15850845241344 142657607172095 142657607172096 32462531054272512 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight8 : shortcutStep^[17] (2849934139195157 + 2849934139195392 * k) = (142657607172095 + 142657607172096 * k) := by
    exact triplingBudget_affine 17 2849934139195157 21743271936 142657607172095 142657607172096 2849934139195392 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft10 : shortcutStep^[23] (316659348799462 + 316659348799488 * k) = (180551034077177 + 180551034077184 * k) := by
    exact triplingBudget_affine 23 316659348799462 37748736 180551034077177 180551034077184 316659348799488 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight10 : shortcutStep^[5] (641959232274406 + 641959232274432 * k) = (180551034077177 + 180551034077184 * k) := by
    exact triplingBudget_affine 5 641959232274406 20061226008576 180551034077177 180551034077184 641959232274432 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft12 : shortcutStep^[19] (5777633090469653 + 5777633090469888 * k) = (650717652052223 + 650717652052224 * k) := by
    exact triplingBudget_affine 19 5777633090469653 11019960576 650717652052223 650717652052224 5777633090469888 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight12 : shortcutStep^[48] (5836665117072153671 + 5836665117072162816 * k) = (650717652052223 + 650717652052224 * k) := by
    exact triplingBudget_affine 48 5836665117072153671 20736 650717652052223 650717652052224 5836665117072162816 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 648518346341350408 648518346341351424 k (by decide)]
  calc
    P (648518346341350408 + 648518346341351424 * k) ↔ P (45598946227126037 + 45598946227126272 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (5066549580791782 + 5066549580791808 * k) := hCompare0.symm
    _ ↔ P (5699868278390758 + 5699868278390784 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (51298814505516821 + 51298814505517056 * k) := hCompare1
    _ ↔ P (22799473113562901 + 22799473113563136 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (2533274790395878 + 2533274790395904 * k) := hCompare2.symm
    _ ↔ P (3606947894919142 + 3606947894919168 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm
    _ ↔ P (32462531054272277 + 32462531054272512 * k) := hCompare3
    _ ↔ P (2849934139195157 + 2849934139195392 * k) := (triplingBudget_label hp hLeft8).trans (triplingBudget_label hp hRight8).symm
    _ ↔ P (316659348799462 + 316659348799488 * k) := hCompare4.symm
    _ ↔ P (641959232274406 + 641959232274432 * k) := (triplingBudget_label hp hLeft10).trans (triplingBudget_label hp hRight10).symm
    _ ↔ P (5777633090469653 + 5777633090469888 * k) := hCompare5
    _ ↔ P (5836665117072153671 + 5836665117072162816 * k) := (triplingBudget_label hp hLeft12).trans (triplingBudget_label hp hRight12).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- Weighted descent on the admissible lifts of -107 modulo 2^56. -/
theorem triplingAgreement_near_minus107 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k : ℕ)
    (hbelow : TriplingAgreementBelow P (648518346341351317 + 648518346341351424 * k)) : P (648518346341351317 + 648518346341351424 * k) ↔ P (9 * (648518346341351317 + 648518346341351424 * k) - 1) := by
  have hTargetRank : 1 * (648518346341351317 + 648518346341351424 * k) ≤ triplingWeight (648518346341351317 + 648518346341351424 * k) := by
    simpa only [one_mul] using triplingBudget_self_le_weight (648518346341351317 + 648518346341351424 * k)
  have hRank0 : triplingWeight (182395784908505062 + 182395784908505088 * k) ≤ 1 * (182395784908505062 + 182395784908505088 * k) := by
    have hs : ¬ TriplingDeep (182395784908505062 + 182395784908505088 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (182395784908505062 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (182395784908505062 + 182395784908505088 * k) + 8 = (182395784908505070 + 182395784908505088 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (182395784908505070 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (182395784908505062 + 182395784908505088 * k) + 17 = (182395784908505079 + 182395784908505088 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (182395784908505079 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (182395784908505062 + 182395784908505088 * k) + 1 = (182395784908505063 + 182395784908505088 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (182395784908505063 : ℕ) % 1099511627776 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict0 : triplingWeight (182395784908505062 + 182395784908505088 * k) < triplingWeight (648518346341351317 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 182395784908505062 182395784908505088 648518346341351317 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos0 : 0 < (182395784908505062 + 182395784908505088 * k) := by omega
  have hMod0 : (182395784908505062 + 182395784908505088 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (182395784908505062 + 182395784908505088 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 182395784908505062 182395784908505088 k (by decide)] at hCompare0
  have hRank1 : triplingWeight (121597189939003366 + 121597189939003392 * k) ≤ 1 * (121597189939003366 + 121597189939003392 * k) := by
    have hs : ¬ TriplingDeep (121597189939003366 + 121597189939003392 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (121597189939003366 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (121597189939003366 + 121597189939003392 * k) + 8 = (121597189939003374 + 121597189939003392 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (121597189939003374 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (121597189939003366 + 121597189939003392 * k) + 17 = (121597189939003383 + 121597189939003392 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (121597189939003383 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (121597189939003366 + 121597189939003392 * k) + 1 = (121597189939003367 + 121597189939003392 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (121597189939003367 : ℕ) % 1099511627776 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict1 : triplingWeight (121597189939003366 + 121597189939003392 * k) < triplingWeight (648518346341351317 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 121597189939003366 121597189939003392 648518346341351317 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos1 : 0 < (121597189939003366 + 121597189939003392 * k) := by omega
  have hMod1 : (121597189939003366 + 121597189939003392 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (121597189939003366 + 121597189939003392 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 121597189939003366 121597189939003392 k (by decide)] at hCompare1
  have hLeft0 : shortcutStep^[10] (648518346341351317 + 648518346341351424 * k) = (51298814505517049 + 51298814505517056 * k) := by
    exact triplingBudget_affine 10 648518346341351317 633318697598976 51298814505517049 51298814505517056 648518346341351424 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[5] (182395784908505062 + 182395784908505088 * k) = (51298814505517049 + 51298814505517056 * k) := by
    exact triplingBudget_affine 5 182395784908505062 5699868278390784 51298814505517049 51298814505517056 182395784908505088 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[11] (1641562064176545557 + 1641562064176545792 * k) = (7213895789838335 + 7213895789838336 * k) := by
    exact triplingBudget_affine 11 1641562064176545557 801543976648704 7213895789838335 7213895789838336 1641562064176545792 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[12] (1094374709451030293 + 1094374709451030528 * k) = (7213895789838335 + 7213895789838336 * k) := by
    exact triplingBudget_affine 12 1094374709451030293 267181325549568 7213895789838335 7213895789838336 1094374709451030528 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[11] (121597189939003366 + 121597189939003392 * k) = (43283374739030009 + 43283374739030016 * k) := by
    exact triplingBudget_affine 11 121597189939003366 59373627899904 43283374739030009 43283374739030016 121597189939003392 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[15] (5836665117072161852 + 5836665117072162816 * k) = (43283374739030009 + 43283374739030016 * k) := by
    exact triplingBudget_affine 15 5836665117072161852 178120883699712 43283374739030009 43283374739030016 5836665117072162816 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 648518346341351317 648518346341351424 k (by decide)]
  calc
    P (648518346341351317 + 648518346341351424 * k) ↔ P (182395784908505062 + 182395784908505088 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (1641562064176545557 + 1641562064176545792 * k) := hCompare0
    _ ↔ P (1094374709451030293 + 1094374709451030528 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (121597189939003366 + 121597189939003392 * k) := hCompare1.symm
    _ ↔ P (5836665117072161852 + 5836665117072162816 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- Weighted descent on the admissible lifts of -368 modulo 2^56. -/
theorem triplingAgreement_near_minus368 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k : ℕ)
    (hbelow : TriplingAgreementBelow P (648518346341351056 + 648518346341351424 * k)) : P (648518346341351056 + 648518346341351424 * k) ↔ P (9 * (648518346341351056 + 648518346341351424 * k) - 1) := by
  have hTargetRank : 1 * (648518346341351056 + 648518346341351424 * k) ≤ triplingWeight (648518346341351056 + 648518346341351424 * k) := by
    simpa only [one_mul] using triplingBudget_self_le_weight (648518346341351056 + 648518346341351424 * k)
  have hRank0 : triplingWeight (115422332637413314 + 115422332637413376 * k) ≤ 1 * (115422332637413314 + 115422332637413376 * k) := by
    have hs : ¬ TriplingDeep (115422332637413314 + 115422332637413376 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (115422332637413314 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (115422332637413314 + 115422332637413376 * k) + 8 = (115422332637413322 + 115422332637413376 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (115422332637413322 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (115422332637413314 + 115422332637413376 * k) + 17 = (115422332637413331 + 115422332637413376 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (115422332637413331 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (115422332637413314 + 115422332637413376 * k) + 1 = (115422332637413315 + 115422332637413376 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (115422332637413315 : ℕ) % 1099511627776 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict0 : triplingWeight (115422332637413314 + 115422332637413376 * k) < triplingWeight (648518346341351056 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 115422332637413314 115422332637413376 648518346341351056 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos0 : 0 < (115422332637413314 + 115422332637413376 * k) := by omega
  have hMod0 : (115422332637413314 + 115422332637413376 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (115422332637413314 + 115422332637413376 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 115422332637413314 115422332637413376 k (by decide)] at hCompare0
  have hRank1 : triplingWeight (1266637395197926 + 1266637395197952 * k) ≤ 1 * (1266637395197926 + 1266637395197952 * k) := by
    have hs : ¬ TriplingDeep (1266637395197926 + 1266637395197952 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (1266637395197926 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (1266637395197926 + 1266637395197952 * k) + 8 = (1266637395197934 + 1266637395197952 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (1266637395197934 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (1266637395197926 + 1266637395197952 * k) + 17 = (1266637395197943 + 1266637395197952 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (1266637395197943 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (1266637395197926 + 1266637395197952 * k) + 1 = (1266637395197927 + 1266637395197952 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (1266637395197927 : ℕ) % 1099511627776 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict1 : triplingWeight (1266637395197926 + 1266637395197952 * k) < triplingWeight (648518346341351056 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 1266637395197926 1266637395197952 648518346341351056 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos1 : 0 < (1266637395197926 + 1266637395197952 * k) := by omega
  have hMod1 : (1266637395197926 + 1266637395197952 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (1266637395197926 + 1266637395197952 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 1266637395197926 1266637395197952 k (by decide)] at hCompare1
  have hRank2 : triplingWeight (1803473947459558 + 1803473947459584 * k) ≤ 1 * (1803473947459558 + 1803473947459584 * k) := by
    have hs : ¬ TriplingDeep (1803473947459558 + 1803473947459584 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 274877906944 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (1803473947459558 : ℕ) % 274877906944 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 274877906944 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (1803473947459558 + 1803473947459584 * k) + 8 = (1803473947459566 + 1803473947459584 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (1803473947459566 : ℕ) % 274877906944 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 274877906944 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (1803473947459558 + 1803473947459584 * k) + 17 = (1803473947459575 + 1803473947459584 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (1803473947459575 : ℕ) % 274877906944 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 274877906944 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (1803473947459558 + 1803473947459584 * k) + 1 = (1803473947459559 + 1803473947459584 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (1803473947459559 : ℕ) % 274877906944 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict2 : triplingWeight (1803473947459558 + 1803473947459584 * k) < triplingWeight (648518346341351056 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 1803473947459558 1803473947459584 648518346341351056 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos2 : 0 < (1803473947459558 + 1803473947459584 * k) := by omega
  have hMod2 : (1803473947459558 + 1803473947459584 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (1803473947459558 + 1803473947459584 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 1803473947459558 1803473947459584 k (by decide)] at hCompare2
  have hRank3 : triplingWeight (109561042308169666 + 109561042308169728 * k) ≤ 1 * (109561042308169666 + 109561042308169728 * k) := by
    have hs : ¬ TriplingDeep (109561042308169666 + 109561042308169728 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 68719476736 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (109561042308169666 : ℕ) % 68719476736 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 68719476736 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (109561042308169666 + 109561042308169728 * k) + 8 = (109561042308169674 + 109561042308169728 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (109561042308169674 : ℕ) % 68719476736 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 68719476736 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (109561042308169666 + 109561042308169728 * k) + 17 = (109561042308169683 + 109561042308169728 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (109561042308169683 : ℕ) % 68719476736 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 68719476736 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (109561042308169666 + 109561042308169728 * k) + 1 = (109561042308169667 + 109561042308169728 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (109561042308169667 : ℕ) % 68719476736 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict3 : triplingWeight (109561042308169666 + 109561042308169728 * k) < triplingWeight (648518346341351056 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank3 (lt_of_lt_of_le
      (triplingBudget_scaledLt 109561042308169666 109561042308169728 648518346341351056 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos3 : 0 < (109561042308169666 + 109561042308169728 * k) := by omega
  have hMod3 : (109561042308169666 + 109561042308169728 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare3 := hbelow (109561042308169666 + 109561042308169728 * k) hPos3 hMod3 hStrict3
  rw [triplingBudget_Q 109561042308169666 109561042308169728 k (by decide)] at hCompare3
  have hLeft0 : shortcutStep^[16] (648518346341351056 + 648518346341351424 * k) = (64925062108544990 + 64925062108545024 * k) := by
    exact triplingBudget_affine 16 648518346341351056 9895604649984 64925062108544990 64925062108545024 648518346341351424 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[4] (115422332637413314 + 115422332637413376 * k) = (64925062108544990 + 64925062108545024 * k) := by
    exact triplingBudget_affine 4 115422332637413314 7213895789838336 64925062108544990 64925062108545024 115422332637413376 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[17] (1038800993736719825 + 1038800993736720384 * k) = (1925877696823295 + 1925877696823296 * k) := by
    exact triplingBudget_affine 17 1038800993736719825 7925422620672 1925877696823295 1925877696823296 1038800993736720384 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[20] (11399736556781333 + 11399736556781568 * k) = (1925877696823295 + 1925877696823296 * k) := by
    exact triplingBudget_affine 20 11399736556781333 10871635968 1925877696823295 1925877696823296 11399736556781568 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[14] (1266637395197926 + 1266637395197952 * k) = (507227047723001 + 507227047723008 * k) := by
    exact triplingBudget_affine 14 1266637395197926 77309411328 507227047723001 507227047723008 1266637395197952 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[5] (1803473947459558 + 1803473947459584 * k) = (507227047723001 + 507227047723008 * k) := by
    exact triplingBudget_affine 5 1803473947459558 56358560858112 507227047723001 507227047723008 1803473947459584 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[19] (16231265527136021 + 16231265527136256 * k) = (1828079220031487 + 1828079220031488 * k) := by
    exact triplingBudget_affine 19 16231265527136021 30958682112 1828079220031487 1828079220031488 16231265527136256 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[17] (986049380773526993 + 986049380773527552 * k) = (1828079220031487 + 1828079220031488 * k) := by
    exact triplingBudget_affine 17 986049380773526993 7522959753216 1828079220031487 1828079220031488 986049380773527552 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft8 : shortcutStep^[4] (109561042308169666 + 109561042308169728 * k) = (61628086298345438 + 61628086298345472 * k) := by
    exact triplingBudget_affine 4 109561042308169666 6847565144260608 61628086298345438 61628086298345472 109561042308169728 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight8 : shortcutStep^[24] (5836665117072159503 + 5836665117072162816 * k) = (61628086298345438 + 61628086298345472 * k) := by
    exact triplingBudget_affine 24 5836665117072159503 347892350976 61628086298345438 61628086298345472 5836665117072162816 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 648518346341351056 648518346341351424 k (by decide)]
  calc
    P (648518346341351056 + 648518346341351424 * k) ↔ P (115422332637413314 + 115422332637413376 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (1038800993736719825 + 1038800993736720384 * k) := hCompare0
    _ ↔ P (11399736556781333 + 11399736556781568 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (1266637395197926 + 1266637395197952 * k) := hCompare1.symm
    _ ↔ P (1803473947459558 + 1803473947459584 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (16231265527136021 + 16231265527136256 * k) := hCompare2
    _ ↔ P (986049380773526993 + 986049380773527552 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm
    _ ↔ P (109561042308169666 + 109561042308169728 * k) := hCompare3.symm
    _ ↔ P (5836665117072159503 + 5836665117072162816 * k) := (triplingBudget_label hp hLeft8).trans (triplingBudget_label hp hRight8).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- Weighted descent on the admissible lifts of -14381 modulo 2^56. -/
theorem triplingAgreement_near_minus14381 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k : ℕ)
    (hbelow : TriplingAgreementBelow P (648518346341337043 + 648518346341351424 * k)) : P (648518346341337043 + 648518346341351424 * k) ↔ P (9 * (648518346341337043 + 648518346341351424 * k) - 1) := by
  have hTargetRank : 1 * (648518346341337043 + 648518346341351424 * k) ≤ triplingWeight (648518346341337043 + 648518346341351424 * k) := by
    simpa only [one_mul] using triplingBudget_self_le_weight (648518346341337043 + 648518346341351424 * k)
  have hRank0 : triplingWeight (19791209299942 + 19791209299968 * k) ≤ 1 * (19791209299942 + 19791209299968 * k) := by
    have hs : ¬ TriplingDeep (19791209299942 + 19791209299968 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (19791209299942 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (19791209299942 + 19791209299968 * k) + 8 = (19791209299950 + 19791209299968 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (19791209299950 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (19791209299942 + 19791209299968 * k) + 17 = (19791209299959 + 19791209299968 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (19791209299959 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (19791209299942 + 19791209299968 * k) + 1 = (19791209299943 + 19791209299968 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (19791209299943 : ℕ) % 1099511627776 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict0 : triplingWeight (19791209299942 + 19791209299968 * k) < triplingWeight (648518346341337043 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 19791209299942 19791209299968 648518346341337043 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos0 : 0 < (19791209299942 + 19791209299968 * k) := by omega
  have hMod0 : (19791209299942 + 19791209299968 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (19791209299942 + 19791209299968 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 19791209299942 19791209299968 k (by decide)] at hCompare0
  have hRank1 : triplingWeight (22265110462438 + 22265110462464 * k) ≤ 1 * (22265110462438 + 22265110462464 * k) := by
    have hs : ¬ TriplingDeep (22265110462438 + 22265110462464 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 274877906944 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (22265110462438 : ℕ) % 274877906944 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 274877906944 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (22265110462438 + 22265110462464 * k) + 8 = (22265110462446 + 22265110462464 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (22265110462446 : ℕ) % 274877906944 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 274877906944 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (22265110462438 + 22265110462464 * k) + 17 = (22265110462455 + 22265110462464 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (22265110462455 : ℕ) % 274877906944 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 274877906944 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (22265110462438 + 22265110462464 * k) + 1 = (22265110462439 + 22265110462464 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (22265110462439 : ℕ) % 274877906944 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict1 : triplingWeight (22265110462438 + 22265110462464 * k) < triplingWeight (648518346341337043 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 22265110462438 22265110462464 648518346341337043 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos1 : 0 < (22265110462438 + 22265110462464 * k) := by omega
  have hMod1 : (22265110462438 + 22265110462464 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (22265110462438 + 22265110462464 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 22265110462438 22265110462464 k (by decide)] at hCompare1
  have hRank2 : triplingWeight (9895604649958 + 9895604649984 * k) ≤ 1 * (9895604649958 + 9895604649984 * k) := by
    have hs : ¬ TriplingDeep (9895604649958 + 9895604649984 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (9895604649958 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (9895604649958 + 9895604649984 * k) + 8 = (9895604649966 + 9895604649984 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (9895604649966 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (9895604649958 + 9895604649984 * k) + 17 = (9895604649975 + 9895604649984 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (9895604649975 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (9895604649958 + 9895604649984 * k) + 1 = (9895604649959 + 9895604649984 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (9895604649959 : ℕ) % 1099511627776 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict2 : triplingWeight (9895604649958 + 9895604649984 * k) < triplingWeight (648518346341337043 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 9895604649958 9895604649984 648518346341337043 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos2 : 0 < (9895604649958 + 9895604649984 * k) := by omega
  have hMod2 : (9895604649958 + 9895604649984 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (9895604649958 + 9895604649984 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 9895604649958 9895604649984 k (by decide)] at hCompare2
  have hRank3 : triplingWeight (14089640214502 + 14089640214528 * k) ≤ 1 * (14089640214502 + 14089640214528 * k) := by
    have hs : ¬ TriplingDeep (14089640214502 + 14089640214528 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 2147483648 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (14089640214502 : ℕ) % 2147483648 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 2147483648 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (14089640214502 + 14089640214528 * k) + 8 = (14089640214510 + 14089640214528 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (14089640214510 : ℕ) % 2147483648 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 2147483648 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (14089640214502 + 14089640214528 * k) + 17 = (14089640214519 + 14089640214528 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (14089640214519 : ℕ) % 2147483648 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 2147483648 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (14089640214502 + 14089640214528 * k) + 1 = (14089640214503 + 14089640214528 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (14089640214503 : ℕ) % 2147483648 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict3 : triplingWeight (14089640214502 + 14089640214528 * k) < triplingWeight (648518346341337043 + 648518346341351424 * k) :=
    lt_of_le_of_lt hRank3 (lt_of_lt_of_le
      (triplingBudget_scaledLt 14089640214502 14089640214528 648518346341337043 648518346341351424 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos3 : 0 < (14089640214502 + 14089640214528 * k) := by omega
  have hMod3 : (14089640214502 + 14089640214528 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare3 := hbelow (14089640214502 + 14089640214528 * k) hPos3 hMod3 hStrict3
  rw [triplingBudget_Q 14089640214502 14089640214528 k (by decide)] at hCompare3
  have hLeft0 : shortcutStep^[36] (648518346341337043 + 648518346341351424 * k) = (45137758519295 + 45137758519296 * k) := by
    exact triplingBudget_affine 36 648518346341337043 9437184 45137758519295 45137758519296 648518346341351424 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[21] (178120883699477 + 178120883699712 * k) = (45137758519295 + 45137758519296 * k) := by
    exact triplingBudget_affine 21 178120883699477 84934656 45137758519295 45137758519296 178120883699712 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[8] (19791209299942 + 19791209299968 * k) = (6262062317561 + 6262062317568 * k) := by
    exact triplingBudget_affine 8 19791209299942 77309411328 6262062317561 6262062317568 19791209299968 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[5] (22265110462438 + 22265110462464 * k) = (6262062317561 + 6262062317568 * k) := by
    exact triplingBudget_affine 5 22265110462438 695784701952 6262062317561 6262062317568 22265110462464 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[11] (200385994161941 + 200385994162176 * k) = (880602513407 + 880602513408 * k) := by
    exact triplingBudget_affine 11 200385994161941 97844723712 880602513407 880602513408 200385994162176 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[13] (89060441849621 + 89060441849856 * k) = (880602513407 + 880602513408 * k) := by
    exact triplingBudget_affine 13 89060441849621 10871635968 880602513407 880602513408 89060441849856 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[14] (9895604649958 + 9895604649984 * k) = (3962711310329 + 3962711310336 * k) := by
    exact triplingBudget_affine 14 9895604649958 603979776 3962711310329 3962711310336 9895604649984 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[5] (14089640214502 + 14089640214528 * k) = (3962711310329 + 3962711310336 * k) := by
    exact triplingBudget_affine 5 14089640214502 440301256704 3962711310329 3962711310336 14089640214528 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft8 : shortcutStep^[22] (126806761930517 + 126806761930752 * k) = (48201307559423 + 48201307559424 * k) := by
    exact triplingBudget_affine 22 126806761930517 30233088 48201307559423 48201307559424 126806761930752 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight8 : shortcutStep^[47] (5836665117072033386 + 5836665117072162816 * k) = (48201307559423 + 48201307559424 * k) := by
    exact triplingBudget_affine 47 5836665117072033386 41472 48201307559423 48201307559424 5836665117072162816 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 648518346341337043 648518346341351424 k (by decide)]
  calc
    P (648518346341337043 + 648518346341351424 * k) ↔ P (178120883699477 + 178120883699712 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (19791209299942 + 19791209299968 * k) := hCompare0.symm
    _ ↔ P (22265110462438 + 22265110462464 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (200385994161941 + 200385994162176 * k) := hCompare1
    _ ↔ P (89060441849621 + 89060441849856 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (9895604649958 + 9895604649984 * k) := hCompare2.symm
    _ ↔ P (14089640214502 + 14089640214528 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm
    _ ↔ P (126806761930517 + 126806761930752 * k) := hCompare3
    _ ↔ P (5836665117072033386 + 5836665117072162816 * k) := (triplingBudget_label hp hLeft8).trans (triplingBudget_label hp hRight8).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The original-rank comparison on every admissible lift of -62 modulo 2^40. -/
theorem triplingAgreement_near_minus62 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k : ℕ)
    (hbelow : TriplingAgreementBelow P (9895604649922 + 9895604649984 * k)) : P (9895604649922 + 9895604649984 * k) ↔ P (9 * (9895604649922 + 9895604649984 * k) - 1) := by
  have hTargetRank : 1 * (9895604649922 + 9895604649984 * k) ≤ triplingWeight (9895604649922 + 9895604649984 * k) := by
    simpa only [one_mul] using triplingBudget_self_le_weight (9895604649922 + 9895604649984 * k)
  have hRank0 : triplingWeight (9393093476299 + 9393093476352 * k) ≤ 1 * (9393093476299 + 9393093476352 * k) := by
    have hs : ¬ TriplingDeep (9393093476299 + 9393093476352 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 4294967296 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (9393093476299 : ℕ) % 4294967296 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 4294967296 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (9393093476299 + 9393093476352 * k) + 8 = (9393093476307 + 9393093476352 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (9393093476307 : ℕ) % 4294967296 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 4294967296 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (9393093476299 + 9393093476352 * k) + 17 = (9393093476316 + 9393093476352 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (9393093476316 : ℕ) % 4294967296 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 4294967296 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (9393093476299 + 9393093476352 * k) + 1 = (9393093476300 + 9393093476352 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (9393093476300 : ℕ) % 4294967296 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict0 : triplingWeight (9393093476299 + 9393093476352 * k) < triplingWeight (9895604649922 + 9895604649984 * k) :=
    lt_of_le_of_lt hRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 9393093476299 9393093476352 9895604649922 9895604649984 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos0 : 0 < (9393093476299 + 9393093476352 * k) := by omega
  have hMod0 : (9393093476299 + 9393093476352 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (9393093476299 + 9393093476352 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 9393093476299 9393093476352 k (by decide)] at hCompare0
  have hRank1 : triplingWeight (7044820107238 + 7044820107264 * k) ≤ 1 * (7044820107238 + 7044820107264 * k) := by
    have hs : ¬ TriplingDeep (7044820107238 + 7044820107264 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1073741824 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (7044820107238 : ℕ) % 1073741824 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1073741824 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (7044820107238 + 7044820107264 * k) + 8 = (7044820107246 + 7044820107264 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (7044820107246 : ℕ) % 1073741824 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1073741824 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (7044820107238 + 7044820107264 * k) + 17 = (7044820107255 + 7044820107264 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (7044820107255 : ℕ) % 1073741824 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1073741824 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (7044820107238 + 7044820107264 * k) + 1 = (7044820107239 + 7044820107264 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (7044820107239 : ℕ) % 1073741824 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict1 : triplingWeight (7044820107238 + 7044820107264 * k) < triplingWeight (9895604649922 + 9895604649984 * k) :=
    lt_of_le_of_lt hRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 7044820107238 7044820107264 9895604649922 9895604649984 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos1 : 0 < (7044820107238 + 7044820107264 * k) := by omega
  have hMod1 : (7044820107238 + 7044820107264 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (7044820107238 + 7044820107264 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 7044820107238 7044820107264 k (by decide)] at hCompare1
  have hRank2 : triplingWeight (6262062317542 + 6262062317568 * k) ≤ 1 * (6262062317542 + 6262062317568 * k) := by
    have hs : ¬ TriplingDeep (6262062317542 + 6262062317568 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 8589934592 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (6262062317542 : ℕ) % 8589934592 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 8589934592 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (6262062317542 + 6262062317568 * k) + 8 = (6262062317550 + 6262062317568 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (6262062317550 : ℕ) % 8589934592 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 8589934592 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (6262062317542 + 6262062317568 * k) + 17 = (6262062317559 + 6262062317568 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (6262062317559 : ℕ) % 8589934592 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 8589934592 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (6262062317542 + 6262062317568 * k) + 1 = (6262062317543 + 6262062317568 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (6262062317543 : ℕ) % 8589934592 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict2 : triplingWeight (6262062317542 + 6262062317568 * k) < triplingWeight (9895604649922 + 9895604649984 * k) :=
    lt_of_le_of_lt hRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 6262062317542 6262062317568 9895604649922 9895604649984 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos2 : 0 < (6262062317542 + 6262062317568 * k) := by omega
  have hMod2 : (6262062317542 + 6262062317568 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (6262062317542 + 6262062317568 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 6262062317542 6262062317568 k (by decide)] at hCompare2
  have hLeft0 : shortcutStep^[17] (9895604649922 + 9895604649984 * k) = (4458050224103 + 4458050224128 * k) := by
    exact triplingBudget_affine 17 9895604649922 75497472 4458050224103 4458050224128 9895604649984 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[9] (84537841286690 + 84537841287168 * k) = (4458050224103 + 4458050224128 * k) := by
    exact triplingBudget_affine 9 84537841286690 165112971264 4458050224103 4458050224128 84537841287168 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[13] (9393093476299 + 9393093476352 * k) = (278628139007 + 278628139008 * k) := by
    exact triplingBudget_affine 13 9393093476299 1146617856 278628139007 278628139008 9393093476352 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[11] (63403380965141 + 63403380965376 * k) = (278628139007 + 278628139008 * k) := by
    exact triplingBudget_affine 11 63403380965141 30958682112 278628139007 278628139008 63403380965376 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[5] (7044820107238 + 7044820107264 * k) = (1981355655161 + 1981355655168 * k) := by
    exact triplingBudget_affine 5 7044820107238 220150628352 1981355655161 1981355655168 7044820107264 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[8] (6262062317542 + 6262062317568 * k) = (1981355655161 + 1981355655168 * k) := by
    exact triplingBudget_affine 8 6262062317542 24461180928 1981355655161 1981355655168 6262062317568 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[11] (56358560857877 + 56358560858112 * k) = (247669456895 + 247669456896 * k) := by
    exact triplingBudget_affine 11 56358560857877 27518828544 247669456895 247669456896 56358560858112 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[18] (89060441849297 + 89060441849856 * k) = (247669456895 + 247669456896 * k) := by
    exact triplingBudget_affine 18 89060441849297 339738624 247669456895 247669456896 89060441849856 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 9895604649922 9895604649984 k (by decide)]
  calc
    P (9895604649922 + 9895604649984 * k) ↔ P (84537841286690 + 84537841287168 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (9393093476299 + 9393093476352 * k) := hCompare0.symm
    _ ↔ P (63403380965141 + 63403380965376 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (7044820107238 + 7044820107264 * k) := hCompare1.symm
    _ ↔ P (6262062317542 + 6262062317568 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (56358560857877 + 56358560858112 * k) := hCompare2
    _ ↔ P (89060441849297 + 89060441849856 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The original-rank comparison when 2^12 * 3^28 divides b + 17. -/
theorem triplingAgreement_minusSeventeen_binaryTernary {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k : ℕ)
    (hbelow : TriplingAgreementBelow P (93703341895520239 + 93703341895520256 * k)) : P (93703341895520239 + 93703341895520256 * k) ↔ P (9 * (93703341895520239 + 93703341895520256 * k) - 1) := by
  have hTargetRank : 1 * (93703341895520239 + 93703341895520256 * k) ≤ triplingWeight (93703341895520239 + 93703341895520256 * k) := by
    simpa only [one_mul] using triplingBudget_self_le_weight (93703341895520239 + 93703341895520256 * k)
  have hTransfer0 : TriplingDeep (46851670947760120 + 46851670947760128 * k) → TriplingDeep (93703341895520239 + 93703341895520256 * k) := by
    rintro (h | h | h | h)
    · have hm := Nat.mod_eq_zero_of_dvd ((show 2048 ∣ (2 : ℕ) ^ 40 by decide).trans h)
      rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
      exact ((by decide : (46851670947760120 : ℕ) % 2048 ≠ 0) hm).elim
    · have hb : 2 ^ 40 ∣ (93703341895520239 + 93703341895520256 * k) + 17 := by
        rw [show (93703341895520239 + 93703341895520256 * k) + 17 = 2 * ((46851670947760120 + 46851670947760128 * k) + 8) by omega]
        exact dvd_mul_of_dvd_right h _
      exact Or.inr (Or.inr (Or.inl hb))
    · have hm := Nat.mod_eq_zero_of_dvd ((show 2048 ∣ (2 : ℕ) ^ 40 by decide).trans h)
      rw [show (46851670947760120 + 46851670947760128 * k) + 17 = (46851670947760137 + 46851670947760128 * k) by omega] at hm
      rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
      exact ((by decide : (46851670947760137 : ℕ) % 2048 ≠ 0) hm).elim
    · have hm := Nat.mod_eq_zero_of_dvd ((show 2048 ∣ (2 : ℕ) ^ 40 by decide).trans h)
      rw [show (46851670947760120 + 46851670947760128 * k) + 1 = (46851670947760121 + 46851670947760128 * k) by omega] at hm
      rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
      exact ((by decide : (46851670947760121 : ℕ) % 2048 ≠ 0) hm).elim
  have hStrict0 : triplingWeight (46851670947760120 + 46851670947760128 * k) < triplingWeight (93703341895520239 + 93703341895520256 * k) := by
    refine triplingBudget_weightLt_of_deep_imp ?_ hTransfer0
    simpa only [one_mul] using
      (triplingBudget_scaledLt 46851670947760120 46851670947760128 93703341895520239 93703341895520256 1 1 k (by decide) (by decide))
  have hPos0 : 0 < (46851670947760120 + 46851670947760128 * k) := by omega
  have hMod0 : (46851670947760120 + 46851670947760128 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (46851670947760120 + 46851670947760128 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 46851670947760120 46851670947760128 k (by decide)] at hCompare0
  have hRank1 : triplingWeight (2533274790394888 + 2533274790395904 * k) ≤ 1 * (2533274790394888 + 2533274790395904 * k) := by
    have hs : ¬ TriplingDeep (2533274790394888 + 2533274790395904 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (2533274790394888 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (2533274790394888 + 2533274790395904 * k) + 8 = (2533274790394896 + 2533274790395904 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (2533274790394896 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (2533274790394888 + 2533274790395904 * k) + 17 = (2533274790394905 + 2533274790395904 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (2533274790394905 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (2533274790394888 + 2533274790395904 * k) + 1 = (2533274790394889 + 2533274790395904 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (2533274790394889 : ℕ) % 1099511627776 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict1 : triplingWeight (2533274790394888 + 2533274790395904 * k) < triplingWeight (93703341895520239 + 93703341895520256 * k) :=
    lt_of_le_of_lt hRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 2533274790394888 2533274790395904 93703341895520239 93703341895520256 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos1 : 0 < (2533274790394888 + 2533274790395904 * k) := by omega
  have hMod1 : (2533274790394888 + 2533274790395904 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (2533274790394888 + 2533274790395904 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 2533274790394888 2533274790395904 k (by decide)] at hCompare1
  have hRank2 : triplingWeight (4565043429505237 + 4565043429507072 * k) ≤ 1 * (4565043429505237 + 4565043429507072 * k) := by
    have hs : ¬ TriplingDeep (4565043429505237 + 4565043429507072 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 8589934592 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (4565043429505237 : ℕ) % 8589934592 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 8589934592 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (4565043429505237 + 4565043429507072 * k) + 8 = (4565043429505245 + 4565043429507072 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (4565043429505245 : ℕ) % 8589934592 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 8589934592 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (4565043429505237 + 4565043429507072 * k) + 17 = (4565043429505254 + 4565043429507072 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (4565043429505254 : ℕ) % 8589934592 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 8589934592 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (4565043429505237 + 4565043429507072 * k) + 1 = (4565043429505238 + 4565043429507072 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (4565043429505238 : ℕ) % 8589934592 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict2 : triplingWeight (4565043429505237 + 4565043429507072 * k) < triplingWeight (93703341895520239 + 93703341895520256 * k) :=
    lt_of_le_of_lt hRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 4565043429505237 4565043429507072 93703341895520239 93703341895520256 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos2 : 0 < (4565043429505237 + 4565043429507072 * k) := by omega
  have hMod2 : (4565043429505237 + 4565043429507072 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (4565043429505237 + 4565043429507072 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 4565043429505237 4565043429507072 k (by decide)] at hCompare2
  have hLeft0 : shortcutStep^[6] (93703341895520239 + 93703341895520256 * k) = (355779876259553411 + 355779876259553472 * k) := by
    exact triplingBudget_affine 6 93703341895520239 1464114717117504 355779876259553411 355779876259553472 93703341895520256 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[5] (421665038529841079 + 421665038529841152 * k) = (355779876259553411 + 355779876259553472 * k) := by
    exact triplingBudget_affine 5 421665038529841079 13177032454057536 355779876259553411 355779876259553472 421665038529841152 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[3] (46851670947760120 + 46851670947760128 * k) = (5856458868470015 + 5856458868470016 * k) := by
    exact triplingBudget_affine 3 46851670947760120 5856458868470016 5856458868470015 5856458868470016 46851670947760128 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[40] (2533274790394888 + 2533274790395904 * k) = (5856458868470015 + 5856458868470016 * k) := by
    exact triplingBudget_affine 40 2533274790394888 2304 5856458868470015 5856458868470016 2533274790395904 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[41] (22799473113553991 + 22799473113563136 * k) = (108452942008661 + 108452942008704 * k) := by
    exact triplingBudget_affine 41 22799473113553991 10368 108452942008661 108452942008704 22799473113563136 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[26] (41085390865547132 + 41085390865563648 * k) = (108452942008661 + 108452942008704 * k) := by
    exact triplingBudget_affine 26 41085390865547132 612220032 108452942008661 108452942008704 41085390865563648 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[33] (4565043429505237 + 4565043429507072 * k) = (5559060566555522 + 5559060566555523 * k) := by
    exact triplingBudget_affine 33 4565043429505237 531441 5559060566555522 5559060566555523 4565043429507072 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[12] (843330077059682150 + 843330077059682304 * k) = (5559060566555522 + 5559060566555523 * k) := by
    exact triplingBudget_affine 12 843330077059682150 205891132094649 5559060566555522 5559060566555523 843330077059682304 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 93703341895520239 93703341895520256 k (by decide)]
  calc
    P (93703341895520239 + 93703341895520256 * k) ↔ P (421665038529841079 + 421665038529841152 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (46851670947760120 + 46851670947760128 * k) := hCompare0.symm
    _ ↔ P (2533274790394888 + 2533274790395904 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (22799473113553991 + 22799473113563136 * k) := hCompare1
    _ ↔ P (41085390865547132 + 41085390865563648 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (4565043429505237 + 4565043429507072 * k) := hCompare2.symm
    _ ↔ P (843330077059682150 + 843330077059682304 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The original-rank comparison at exact binary depth eleven and ternary depth at least forty-four. -/
theorem triplingAgreement_minusSeventeen_binaryEleven {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k : ℕ)
    (hbelow : TriplingAgreementBelow P (2016810807672035804940271 + 4033621615344071609880576 * k)) : P (2016810807672035804940271 + 4033621615344071609880576 * k) ↔ P (9 * (2016810807672035804940271 + 4033621615344071609880576 * k) - 1) := by
  have hTargetRank : 1 * (2016810807672035804940271 + 4033621615344071609880576 * k) ≤ triplingWeight (2016810807672035804940271 + 4033621615344071609880576 * k) := by
    simpa only [one_mul] using triplingBudget_self_le_weight (2016810807672035804940271 + 4033621615344071609880576 * k)
  have hRank0 : triplingWeight (1008405403836017902470136 + 2016810807672035804940288 * k) ≤ 1 * (1008405403836017902470136 + 2016810807672035804940288 * k) := by
    have hs : ¬ TriplingDeep (1008405403836017902470136 + 2016810807672035804940288 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 2048 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (1008405403836017902470136 : ℕ) % 2048 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 2048 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (1008405403836017902470136 + 2016810807672035804940288 * k) + 8 = (1008405403836017902470144 + 2016810807672035804940288 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (1008405403836017902470144 : ℕ) % 2048 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 2048 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (1008405403836017902470136 + 2016810807672035804940288 * k) + 17 = (1008405403836017902470153 + 2016810807672035804940288 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (1008405403836017902470153 : ℕ) % 2048 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 2048 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (1008405403836017902470136 + 2016810807672035804940288 * k) + 1 = (1008405403836017902470137 + 2016810807672035804940288 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (1008405403836017902470137 : ℕ) % 2048 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict0 : triplingWeight (1008405403836017902470136 + 2016810807672035804940288 * k) < triplingWeight (2016810807672035804940271 + 4033621615344071609880576 * k) :=
    lt_of_le_of_lt hRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 1008405403836017902470136 2016810807672035804940288 2016810807672035804940271 4033621615344071609880576 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos0 : 0 < (1008405403836017902470136 + 2016810807672035804940288 * k) := by omega
  have hMod0 : (1008405403836017902470136 + 2016810807672035804940288 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (1008405403836017902470136 + 2016810807672035804940288 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 1008405403836017902470136 2016810807672035804940288 k (by decide)] at hCompare0
  have hRank2 : triplingWeight (340010386766614455371731 + 680020773533228910772224 * k) ≤ 1 * (340010386766614455371731 + 680020773533228910772224 * k) := by
    have hs : ¬ TriplingDeep (340010386766614455371731 + 680020773533228910772224 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (340010386766614455371731 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (340010386766614455371731 + 680020773533228910772224 * k) + 8 = (340010386766614455371739 + 680020773533228910772224 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (340010386766614455371739 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (340010386766614455371731 + 680020773533228910772224 * k) + 17 = (340010386766614455371748 + 680020773533228910772224 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (340010386766614455371748 : ℕ) % 1099511627776 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 1099511627776 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (340010386766614455371731 + 680020773533228910772224 * k) + 1 = (340010386766614455371732 + 680020773533228910772224 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (340010386766614455371732 : ℕ) % 1099511627776 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict2 : triplingWeight (340010386766614455371731 + 680020773533228910772224 * k) < triplingWeight (2016810807672035804940271 + 4033621615344071609880576 * k) :=
    lt_of_le_of_lt hRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 340010386766614455371731 680020773533228910772224 2016810807672035804940271 4033621615344071609880576 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos2 : 0 < (340010386766614455371731 + 680020773533228910772224 * k) := by omega
  have hMod2 : (340010386766614455371731 + 680020773533228910772224 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (340010386766614455371731 + 680020773533228910772224 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 340010386766614455371731 680020773533228910772224 k (by decide)] at hCompare2
  have hRank1 : triplingWeight (1326443518324400147398630 + 2652887036648800294797312 * k) ≤ 1 * (1326443518324400147398630 + 2652887036648800294797312 * k) := by
    have hs : ¬ TriplingDeep (1326443518324400147398630 + 2652887036648800294797312 * k) := by
      rintro (h | h | h | h)
      · have hm := Nat.mod_eq_zero_of_dvd ((show 4294967296 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (1326443518324400147398630 : ℕ) % 4294967296 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 4294967296 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (1326443518324400147398630 + 2652887036648800294797312 * k) + 8 = (1326443518324400147398638 + 2652887036648800294797312 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (1326443518324400147398638 : ℕ) % 4294967296 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 4294967296 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (1326443518324400147398630 + 2652887036648800294797312 * k) + 17 = (1326443518324400147398647 + 2652887036648800294797312 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (1326443518324400147398647 : ℕ) % 4294967296 ≠ 0) hm
      · have hm := Nat.mod_eq_zero_of_dvd ((show 4294967296 ∣ (2 : ℕ) ^ 40 by decide).trans h)
        rw [show (1326443518324400147398630 + 2652887036648800294797312 * k) + 1 = (1326443518324400147398631 + 2652887036648800294797312 * k) by omega] at hm
        rw [triplingBudget_mod _ _ _ _ (by decide)] at hm
        exact (by decide : (1326443518324400147398631 : ℕ) % 4294967296 ≠ 0) hm
    rw [triplingWeight_of_shallow hs, one_mul]
  have hStrict1 : triplingWeight (1326443518324400147398630 + 2652887036648800294797312 * k) < triplingWeight (2016810807672035804940271 + 4033621615344071609880576 * k) :=
    lt_of_le_of_lt hRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 1326443518324400147398630 2652887036648800294797312 2016810807672035804940271 4033621615344071609880576 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos1 : 0 < (1326443518324400147398630 + 2652887036648800294797312 * k) := by omega
  have hMod1 : (1326443518324400147398630 + 2652887036648800294797312 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (1326443518324400147398630 + 2652887036648800294797312 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 1326443518324400147398630 2652887036648800294797312 k (by decide)] at hCompare1
  have hLeft0 : shortcutStep^[6] (2016810807672035804940271 + 4033621615344071609880576 * k) = (7657578535379760946882595 + 15315157070759521893765312 * k) := by
    exact triplingBudget_affine 6 2016810807672035804940271 63025337739751118904384 7657578535379760946882595 15315157070759521893765312 4033621615344071609880576 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[5] (9075648634524161122231223 + 18151297269048322244462592 * k) = (7657578535379760946882595 + 15315157070759521893765312 * k) := by
    exact triplingBudget_affine 5 9075648634524161122231223 567228039657760070139456 7657578535379760946882595 15315157070759521893765312 18151297269048322244462592 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[3] (1008405403836017902470136 + 2016810807672035804940288 * k) = (126050675479502237808767 + 252101350959004475617536 * k) := by
    exact triplingBudget_affine 3 1008405403836017902470136 252101350959004475617536 126050675479502237808767 252101350959004475617536 2016810807672035804940288 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[68] (3060093480899530098345578 + 6120186961799060196950016 * k) = (126050675479502237808767 + 252101350959004475617536 * k) := by
    exact triplingBudget_affine 68 3060093480899530098345578 20736 126050675479502237808767 252101350959004475617536 6120186961799060196950016 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[55] (340010386766614455371731 + 680020773533228910772224 * k) = (52461877433728716767231 + 104923754867457433534464 * k) := by
    exact triplingBudget_affine 55 340010386766614455371731 18874368 52461877433728716767231 104923754867457433534464 680020773533228910772224 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[11] (11937991664919601326587669 + 23875983329839202653175808 * k) = (52461877433728716767231 + 104923754867457433534464 * k) := by
    exact triplingBudget_affine 11 11937991664919601326587669 11658194985273048170496 52461877433728716767231 104923754867457433534464 23875983329839202653175808 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[32] (1326443518324400147398630 + 2652887036648800294797312 * k) = (358948993845926294385122 + 717897987691852588770249 * k) := by
    exact triplingBudget_affine 32 1326443518324400147398630 617673396283947 358948993845926294385122 717897987691852588770249 2652887036648800294797312 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[12] (18151297269048322244462438 + 36302594538096644488925184 * k) = (358948993845926294385122 + 717897987691852588770249 * k) := by
    exact triplingBudget_affine 12 18151297269048322244462438 8862938119652501095929 358948993845926294385122 717897987691852588770249 36302594538096644488925184 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 2016810807672035804940271 4033621615344071609880576 k (by decide)]
  calc
    P (2016810807672035804940271 + 4033621615344071609880576 * k) ↔ P (9075648634524161122231223 + 18151297269048322244462592 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (1008405403836017902470136 + 2016810807672035804940288 * k) := hCompare0.symm
    _ ↔ P (3060093480899530098345578 + 6120186961799060196950016 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (340010386766614455371731 + 680020773533228910772224 * k) := hCompare2.symm
    _ ↔ P (11937991664919601326587669 + 23875983329839202653175808 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (1326443518324400147398630 + 2652887036648800294797312 * k) := hCompare1.symm
    _ ↔ P (18151297269048322244462438 + 36302594538096644488925184 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm

/-- Positive progressions with a checked descent under the original weight. -/
def TriplingBudgetProgression (b : ℕ) : Prop :=
  b % 648518346341351424 = 648518346341349589 ∨
  b % 648518346341351424 = 648518346341350408 ∨
  b % 648518346341351424 = 648518346341351317 ∨
  b % 648518346341351424 = 648518346341351056 ∨
  b % 648518346341351424 = 648518346341337043 ∨
  b % 9895604649984 = 9895604649922 ∨
  b % 93703341895520256 = 93703341895520239 ∨
  b % 4033621615344071609880576 = 2016810807672035804940271

theorem triplingAgreement_of_budgetProgression {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ}
    (hb : TriplingBudgetProgression b) (hbelow : TriplingAgreementBelow P b) :
    P b ↔ P (9 * b - 1) := by
  rcases hb with h | h | h | h | h | h | h | h
  · have hbase : 648518346341349589 + 648518346341351424 * (b / 648518346341351424) = b := by
      rw [← h]
      exact Nat.mod_add_div b 648518346341351424
    have hdescent := triplingAgreement_near_minus1835 hp (b / 648518346341351424)
    rw [hbase] at hdescent
    exact hdescent hbelow
  · have hbase : 648518346341350408 + 648518346341351424 * (b / 648518346341351424) = b := by
      rw [← h]
      exact Nat.mod_add_div b 648518346341351424
    have hdescent := triplingAgreement_near_minus1016 hp (b / 648518346341351424)
    rw [hbase] at hdescent
    exact hdescent hbelow
  · have hbase : 648518346341351317 + 648518346341351424 * (b / 648518346341351424) = b := by
      rw [← h]
      exact Nat.mod_add_div b 648518346341351424
    have hdescent := triplingAgreement_near_minus107 hp (b / 648518346341351424)
    rw [hbase] at hdescent
    exact hdescent hbelow
  · have hbase : 648518346341351056 + 648518346341351424 * (b / 648518346341351424) = b := by
      rw [← h]
      exact Nat.mod_add_div b 648518346341351424
    have hdescent := triplingAgreement_near_minus368 hp (b / 648518346341351424)
    rw [hbase] at hdescent
    exact hdescent hbelow
  · have hbase : 648518346341337043 + 648518346341351424 * (b / 648518346341351424) = b := by
      rw [← h]
      exact Nat.mod_add_div b 648518346341351424
    have hdescent := triplingAgreement_near_minus14381 hp (b / 648518346341351424)
    rw [hbase] at hdescent
    exact hdescent hbelow
  · have hbase : 9895604649922 + 9895604649984 * (b / 9895604649984) = b := by
      rw [← h]
      exact Nat.mod_add_div b 9895604649984
    have hdescent := triplingAgreement_near_minus62 hp (b / 9895604649984)
    rw [hbase] at hdescent
    exact hdescent hbelow
  · have hbase : 93703341895520239 + 93703341895520256 * (b / 93703341895520256) = b := by
      rw [← h]
      exact Nat.mod_add_div b 93703341895520256
    have hdescent := triplingAgreement_minusSeventeen_binaryTernary hp (b / 93703341895520256)
    rw [hbase] at hdescent
    exact hdescent hbelow
  · have hbase : 2016810807672035804940271 + 4033621615344071609880576 * (b / 4033621615344071609880576) = b := by
      rw [← h]
      exact Nat.mod_add_div b 4033621615344071609880576
    have hdescent := triplingAgreement_minusSeventeen_binaryEleven hp (b / 4033621615344071609880576)
    rw [hbase] at hdescent
    exact hdescent hbelow

/-- The shallow step needs only the complement of the checked progressions. -/
theorem collatz_of_shallow_outside_budgetProgressions
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingDeep b →
      ¬ TriplingBudgetProgression b → TriplingAgreementBelow ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  apply collatz_of_shallow_weighted_tripling ?_ n hn
  intro b hb hb9 hshallow hbelow
  by_cases hcovered : TriplingBudgetProgression b
  · apply triplingAgreement_of_budgetProgression ?_ hcovered hbelow
    intro x
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  · exact hs b hb hb9 hshallow hcovered hbelow

#print axioms triplingAgreement_near_minus1835
#print axioms triplingAgreement_near_minus1016
#print axioms triplingAgreement_near_minus107
#print axioms triplingAgreement_near_minus368
#print axioms triplingAgreement_near_minus14381
#print axioms triplingAgreement_near_minus62
#print axioms triplingAgreement_minusSeventeen_binaryTernary
#print axioms triplingAgreement_minusSeventeen_binaryEleven
#print axioms triplingAgreement_of_budgetProgression
#print axioms collatz_of_shallow_outside_budgetProgressions

end CollatzConjecture
