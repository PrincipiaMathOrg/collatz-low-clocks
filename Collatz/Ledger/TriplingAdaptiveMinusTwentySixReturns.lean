import Collatz.Ledger.TriplingAdaptiveRank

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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem adaptiveTriplingTwentySixShortChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (3538918 + 9437184 * k)) :
    P (3538918 + 9437184 * k) ↔ P (9 * (3538918 + 9437184 * k) - 1) := by
  have hTargetRank : 1 * (3538918 + 9437184 * k) ≤ extendedTriplingWeight (3538918 + 9437184 * k) := by
    have hRule0 : (3538918 + 9437184 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1048576 1099511627776 3538918 9437184 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (3538918 + 9437184 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1048576 1099511627776 3538918 9437184 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (3538918 + 9437184 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1048576 1099511627776 3538918 9437184 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (3538918 + 9437184 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1048576 1099511627776 3538918 9437184 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule6 : (3538918 + 9437184 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 3538918 9437184 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (3538918 + 9437184 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 3538918 9437184 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank0 : extendedTriplingWeight (2239480 + 5971968 * k) ≤ 1 * (2239480 + 5971968 * k) := by
    have hRule0 : (2239480 + 5971968 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 8192 1099511627776 2239480 5971968 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (2239480 + 5971968 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 8192 1099511627776 2239480 5971968 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (2239480 + 5971968 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 8192 1099511627776 2239480 5971968 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (2239480 + 5971968 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 8192 1099511627776 2239480 5971968 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (2239480 + 5971968 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 729 4782969 2239480 5971968 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (2239480 + 5971968 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 729 4782969 2239480 5971968 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (2239480 + 5971968 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 2239480 5971968 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (2239480 + 5971968 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 2239480 5971968 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (2239480 + 5971968 * k) ≤ 1 * (2239480 + 5971968 * k) := by
    have hOld : extendedTriplingWeight (2239480 + 5971968 * k) = (2239480 + 5971968 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (2239480 + 5971968 * k) % 4 ≠ 1 ∨ (3 * (2239480 + 5971968 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 2239480 5971968 k 1 (by decide) (by decide) (by decide))
    have hExit : (2239480 + 5971968 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 8192 262144 2239480 5971968 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (2239480 + 5971968 * k) < W (3538918 + 9437184 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 2239480 5971968 3538918 9437184 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (2239480 + 5971968 * k) := by omega
  have hMod0 : (2239480 + 5971968 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (2239480 + 5971968 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 2239480 5971968 k (by decide)] at hCompare0
  have hLeft0 : shortcutStep^[20] (3538918 + 9437184 * k) = (597869 + 1594323 * k) := by
    exact triplingBudget_affine 20 3538918 9 597869 1594323 9437184 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[13] (20155319 + 53747712 * k) = (597869 + 1594323 * k) := by
    exact triplingBudget_affine 13 20155319 6561 597869 1594323 53747712 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[12] (2239480 + 5971968 * k) = (1195742 + 3188646 * k) := by
    exact triplingBudget_affine 12 2239480 1458 1195742 3188646 5971968 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[19] (31850261 + 84934656 * k) = (1195742 + 3188646 * k) := by
    exact triplingBudget_affine 19 31850261 162 1195742 3188646 84934656 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 3538918 9437184 k (by decide)]
  calc
    P (3538918 + 9437184 * k) ↔ P (20155319 + 53747712 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (2239480 + 5971968 * k) := hCompare0.symm
    _ ↔ P (31850261 + 84934656 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem adaptiveTriplingTwentySixPositiveChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (697171942 + 1207959552 * k)) :
    P (697171942 + 1207959552 * k) ↔ P (9 * (697171942 + 1207959552 * k) - 1) := by
  have hTargetRank : 1 * (697171942 + 1207959552 * k) ≤ extendedTriplingWeight (697171942 + 1207959552 * k) := by
    have hRule0 : (697171942 + 1207959552 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 134217728 1099511627776 697171942 1207959552 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (697171942 + 1207959552 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 134217728 1099511627776 697171942 1207959552 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (697171942 + 1207959552 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 134217728 1099511627776 697171942 1207959552 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (697171942 + 1207959552 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 134217728 1099511627776 697171942 1207959552 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule6 : (697171942 + 1207959552 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 697171942 1207959552 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (697171942 + 1207959552 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 697171942 1207959552 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank1 : extendedTriplingWeight (235561222 + 408146688 * k) ≤ 1 * (235561222 + 408146688 * k) := by
    have hRule0 : (235561222 + 408146688 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 256 1099511627776 235561222 408146688 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (235561222 + 408146688 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 256 1099511627776 235561222 408146688 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (235561222 + 408146688 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 256 1099511627776 235561222 408146688 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (235561222 + 408146688 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 256 1099511627776 235561222 408146688 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (235561222 + 408146688 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 1594323 4782969 235561222 408146688 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (235561222 + 408146688 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 1594323 4782969 235561222 408146688 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (235561222 + 408146688 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 235561222 408146688 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (235561222 + 408146688 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 256 8192 235561222 408146688 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (235561222 + 408146688 * k) ≤ 1 * (235561222 + 408146688 * k) := by
    have hOld : extendedTriplingWeight (235561222 + 408146688 * k) = (235561222 + 408146688 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (235561222 + 408146688 * k) % 4 ≠ 1 ∨ (3 * (235561222 + 408146688 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 235561222 408146688 k 1 (by decide) (by decide) (by decide))
    have hExit : (235561222 + 408146688 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 256 262144 235561222 408146688 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (235561222 + 408146688 * k) < W (697171942 + 1207959552 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 235561222 408146688 697171942 1207959552 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos1 : 0 < (235561222 + 408146688 * k) := by omega
  have hMod1 : (235561222 + 408146688 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (235561222 + 408146688 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 235561222 408146688 k (by decide)] at hCompare1
  have hRank0 : extendedTriplingWeight (441179128 + 764411904 * k) ≤ 1 * (441179128 + 764411904 * k) := by
    have hRule0 : (441179128 + 764411904 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1048576 1099511627776 441179128 764411904 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (441179128 + 764411904 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1048576 1099511627776 441179128 764411904 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (441179128 + 764411904 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1048576 1099511627776 441179128 764411904 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (441179128 + 764411904 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1048576 1099511627776 441179128 764411904 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (441179128 + 764411904 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 729 4782969 441179128 764411904 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (441179128 + 764411904 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 729 4782969 441179128 764411904 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (441179128 + 764411904 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 441179128 764411904 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (441179128 + 764411904 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 441179128 764411904 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (441179128 + 764411904 * k) ≤ 1 * (441179128 + 764411904 * k) := by
    have hOld : extendedTriplingWeight (441179128 + 764411904 * k) = (441179128 + 764411904 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (441179128 + 764411904 * k) % 4 ≠ 1 ∨ (3 * (441179128 + 764411904 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 441179128 764411904 k 1 (by decide) (by decide) (by decide))
    have hExit : (441179128 + 764411904 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 441179128 764411904 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (441179128 + 764411904 * k) < W (697171942 + 1207959552 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 441179128 764411904 697171942 1207959552 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (441179128 + 764411904 * k) := by omega
  have hMod0 : (441179128 + 764411904 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (441179128 + 764411904 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 441179128 764411904 k (by decide)] at hCompare0
  have hLeft0 : shortcutStep^[24] (697171942 + 1207959552 * k) = (66251594 + 114791256 * k) := by
    exact triplingBudget_affine 24 697171942 72 66251594 114791256 1207959552 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[5] (235561222 + 408146688 * k) = (66251594 + 114791256 * k) := by
    exact triplingBudget_affine 5 235561222 12754584 66251594 114791256 408146688 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[8] (2120050997 + 3673320192 * k) = (74533043 + 129140163 * k) := by
    exact triplingBudget_affine 8 2120050997 14348907 74533043 129140163 3673320192 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[20] (3970612151 + 6879707136 * k) = (74533043 + 129140163 * k) := by
    exact triplingBudget_affine 20 3970612151 6561 74533043 129140163 6879707136 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[12] (441179128 + 764411904 * k) = (235561223 + 408146688 * k) := by
    exact triplingBudget_affine 12 441179128 186624 235561223 408146688 764411904 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[19] (6274547477 + 10871635968 * k) = (235561223 + 408146688 * k) := by
    exact triplingBudget_affine 19 6274547477 20736 235561223 408146688 10871635968 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 697171942 1207959552 k (by decide)]
  calc
    P (697171942 + 1207959552 * k) ↔ P (235561222 + 408146688 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (2120050997 + 3673320192 * k) := hCompare1
    _ ↔ P (3970612151 + 6879707136 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (441179128 + 764411904 * k) := hCompare0.symm
    _ ↔ P (6274547477 + 10871635968 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem adaptiveTriplingTwentySixMixedChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (10039879553384422 + 81064793292668928 * k)) :
    P (10039879553384422 + 81064793292668928 * k) ↔ P (9 * (10039879553384422 + 81064793292668928 * k) - 1) := by
  have hTargetRank : 1 * (10039879553384422 + 81064793292668928 * k) ≤ extendedTriplingWeight (10039879553384422 + 81064793292668928 * k) := by
    have hRule0 : (10039879553384422 + 81064793292668928 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 10039879553384422 81064793292668928 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (10039879553384422 + 81064793292668928 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 10039879553384422 81064793292668928 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (10039879553384422 + 81064793292668928 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 10039879553384422 81064793292668928 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (10039879553384422 + 81064793292668928 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 10039879553384422 81064793292668928 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule6 : (10039879553384422 + 81064793292668928 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 10039879553384422 81064793292668928 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (10039879553384422 + 81064793292668928 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 10039879553384422 81064793292668928 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank1 : extendedTriplingWeight (4653340781158 + 37572373905408 * k) ≤ 1 * (4653340781158 + 37572373905408 * k) := by
    have hRule0 : (4653340781158 + 37572373905408 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 17179869184 1099511627776 4653340781158 37572373905408 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (4653340781158 + 37572373905408 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 17179869184 1099511627776 4653340781158 37572373905408 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (4653340781158 + 37572373905408 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 17179869184 1099511627776 4653340781158 37572373905408 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (4653340781158 + 37572373905408 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 17179869184 1099511627776 4653340781158 37572373905408 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (4653340781158 + 37572373905408 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 2187 4782969 4653340781158 37572373905408 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (4653340781158 + 37572373905408 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 2187 4782969 4653340781158 37572373905408 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (4653340781158 + 37572373905408 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 4653340781158 37572373905408 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (4653340781158 + 37572373905408 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 4653340781158 37572373905408 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (4653340781158 + 37572373905408 * k) ≤ 1 * (4653340781158 + 37572373905408 * k) := by
    have hOld : extendedTriplingWeight (4653340781158 + 37572373905408 * k) = (4653340781158 + 37572373905408 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (4653340781158 + 37572373905408 * k) % 4 ≠ 1 ∨ (3 * (4653340781158 + 37572373905408 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 4653340781158 37572373905408 k 1 (by decide) (by decide) (by decide))
    have hExit : (4653340781158 + 37572373905408 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 4653340781158 37572373905408 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (4653340781158 + 37572373905408 * k) < W (10039879553384422 + 81064793292668928 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 4653340781158 37572373905408 10039879553384422 81064793292668928 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos1 : 0 < (4653340781158 + 37572373905408 * k) := by omega
  have hMod1 : (4653340781158 + 37572373905408 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (4653340781158 + 37572373905408 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 4653340781158 37572373905408 k (by decide)] at hCompare1
  have hRank2 : extendedTriplingWeight (17668153278496 + 142657607172096 * k) ≤ 1 * (17668153278496 + 142657607172096 * k) := by
    have hRule0 : (17668153278496 + 142657607172096 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 268435456 1099511627776 17668153278496 142657607172096 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (17668153278496 + 142657607172096 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 268435456 1099511627776 17668153278496 142657607172096 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (17668153278496 + 142657607172096 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 268435456 1099511627776 17668153278496 142657607172096 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (17668153278496 + 142657607172096 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 268435456 1099511627776 17668153278496 142657607172096 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (17668153278496 + 142657607172096 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 531441 4782969 17668153278496 142657607172096 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (17668153278496 + 142657607172096 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 531441 4782969 17668153278496 142657607172096 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (17668153278496 + 142657607172096 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 17668153278496 142657607172096 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (17668153278496 + 142657607172096 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 17668153278496 142657607172096 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank2 : W (17668153278496 + 142657607172096 * k) ≤ 1 * (17668153278496 + 142657607172096 * k) := by
    have hOld : extendedTriplingWeight (17668153278496 + 142657607172096 * k) = (17668153278496 + 142657607172096 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank2) (extendedTriplingWeight_ge _)
    have hFree : (17668153278496 + 142657607172096 * k) % 4 ≠ 1 ∨ (3 * (17668153278496 + 142657607172096 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 17668153278496 142657607172096 k 1 (by decide) (by decide) (by decide))
    have hExit : (17668153278496 + 142657607172096 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 17668153278496 142657607172096 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict2 : W (17668153278496 + 142657607172096 * k) < W (10039879553384422 + 81064793292668928 * k) :=
    lt_of_le_of_lt hLiftRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 17668153278496 142657607172096 10039879553384422 81064793292668928 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos2 : 0 < (17668153278496 + 142657607172096 * k) := by omega
  have hMod2 : (17668153278496 + 142657607172096 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (17668153278496 + 142657607172096 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 17668153278496 142657607172096 k (by decide)] at hCompare2
  have hRank3 : extendedTriplingWeight (1507682413095616 + 12173449145352192 * k) ≤ 1 * (1507682413095616 + 12173449145352192 * k) := by
    have hRule0 : (1507682413095616 + 12173449145352192 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 68719476736 1099511627776 1507682413095616 12173449145352192 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (1507682413095616 + 12173449145352192 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 68719476736 1099511627776 1507682413095616 12173449145352192 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (1507682413095616 + 12173449145352192 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 68719476736 1099511627776 1507682413095616 12173449145352192 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (1507682413095616 + 12173449145352192 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 68719476736 1099511627776 1507682413095616 12173449145352192 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (1507682413095616 + 12173449145352192 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 177147 4782969 1507682413095616 12173449145352192 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (1507682413095616 + 12173449145352192 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 177147 4782969 1507682413095616 12173449145352192 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (1507682413095616 + 12173449145352192 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 1507682413095616 12173449145352192 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (1507682413095616 + 12173449145352192 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 1507682413095616 12173449145352192 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank3 : W (1507682413095616 + 12173449145352192 * k) ≤ 1 * (1507682413095616 + 12173449145352192 * k) := by
    have hOld : extendedTriplingWeight (1507682413095616 + 12173449145352192 * k) = (1507682413095616 + 12173449145352192 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank3) (extendedTriplingWeight_ge _)
    have hFree : (1507682413095616 + 12173449145352192 * k) % 4 ≠ 1 ∨ (3 * (1507682413095616 + 12173449145352192 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 1507682413095616 12173449145352192 k 1 (by decide) (by decide) (by decide))
    have hExit : (1507682413095616 + 12173449145352192 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 1507682413095616 12173449145352192 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict3 : W (1507682413095616 + 12173449145352192 * k) < W (10039879553384422 + 81064793292668928 * k) :=
    lt_of_le_of_lt hLiftRank3 (lt_of_lt_of_le
      (triplingBudget_scaledLt 1507682413095616 12173449145352192 10039879553384422 81064793292668928 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos3 : 0 < (1507682413095616 + 12173449145352192 * k) := by omega
  have hMod3 : (1507682413095616 + 12173449145352192 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare3 := hbelow (1507682413095616 + 12173449145352192 * k) hPos3 hMod3 hStrict3
  rw [triplingBudget_Q 1507682413095616 12173449145352192 k (by decide)] at hCompare3
  have hRank0 : extendedTriplingWeight (6353361279876088 + 51298814505517056 * k) ≤ 1 * (6353361279876088 + 51298814505517056 * k) := by
    have hRule0 : (6353361279876088 + 51298814505517056 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 6353361279876088 51298814505517056 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (6353361279876088 + 51298814505517056 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 6353361279876088 51298814505517056 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (6353361279876088 + 51298814505517056 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 6353361279876088 51298814505517056 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (6353361279876088 + 51298814505517056 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 6353361279876088 51298814505517056 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (6353361279876088 + 51298814505517056 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 729 4782969 6353361279876088 51298814505517056 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (6353361279876088 + 51298814505517056 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 729 4782969 6353361279876088 51298814505517056 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (6353361279876088 + 51298814505517056 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 6353361279876088 51298814505517056 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (6353361279876088 + 51298814505517056 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 6353361279876088 51298814505517056 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (6353361279876088 + 51298814505517056 * k) ≤ 1 * (6353361279876088 + 51298814505517056 * k) := by
    have hOld : extendedTriplingWeight (6353361279876088 + 51298814505517056 * k) = (6353361279876088 + 51298814505517056 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (6353361279876088 + 51298814505517056 * k) % 4 ≠ 1 ∨ (3 * (6353361279876088 + 51298814505517056 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 6353361279876088 51298814505517056 k 1 (by decide) (by decide) (by decide))
    have hExit : (6353361279876088 + 51298814505517056 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 6353361279876088 51298814505517056 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (6353361279876088 + 51298814505517056 * k) < W (10039879553384422 + 81064793292668928 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 6353361279876088 51298814505517056 10039879553384422 81064793292668928 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (6353361279876088 + 51298814505517056 * k) := by omega
  have hMod0 : (6353361279876088 + 51298814505517056 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (6353361279876088 + 51298814505517056 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 6353361279876088 51298814505517056 k (by decide)] at hCompare0
  have hLeft0 : shortcutStep^[27] (10039879553384422 + 81064793292668928 * k) = (4417038319616 + 35664401793024 * k) := by
    exact triplingBudget_affine 27 10039879553384422 603979776 4417038319616 35664401793024 81064793292668928 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[8] (41880067030421 + 338151365148672 * k) = (4417038319616 + 35664401793024 * k) := by
    exact triplingBudget_affine 8 41880067030421 1320903770112 4417038319616 35664401793024 338151365148672 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[11] (4653340781158 + 37572373905408 * k) = (552129789953 + 4458050224128 * k) := by
    exact triplingBudget_affine 11 4653340781158 18345885696 552129789953 4458050224128 37572373905408 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[5] (17668153278496 + 142657607172096 * k) = (552129789953 + 4458050224128 * k) := by
    exact triplingBudget_affine 5 17668153278496 4458050224128 552129789953 4458050224128 142657607172096 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[28] (159013379506463 + 1283918464548864 * k) = (944430709835 + 7625597484987 * k) := by
    exact triplingBudget_affine 28 159013379506463 4782969 944430709835 7625597484987 1283918464548864 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[36] (1507682413095616 + 12173449145352192 * k) = (944430709835 + 7625597484987 * k) := by
    exact triplingBudget_affine 36 1507682413095616 177147 944430709835 7625597484987 12173449145352192 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[29] (13569141717860543 + 109561042308169728 * k) = (120887130858626 + 976076478078336 * k) := by
    exact triplingBudget_affine 29 13569141717860543 204073344 120887130858626 976076478078336 109561042308169728 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[39] (57180251518884791 + 461689330549653504 * k) = (120887130858626 + 976076478078336 * k) := by
    exact triplingBudget_affine 39 57180251518884791 839808 120887130858626 976076478078336 461689330549653504 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft8 : shortcutStep^[12] (6353361279876088 + 51298814505517056 * k) = (3392285429465093 + 27390260577042432 * k) := by
    exact triplingBudget_affine 12 6353361279876088 12524124635136 3392285429465093 27390260577042432 51298814505517056 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight8 : shortcutStep^[19] (90358915980459797 + 729583139634020352 * k) = (3392285429465093 + 27390260577042432 * k) := by
    exact triplingBudget_affine 19 90358915980459797 1391569403904 3392285429465093 27390260577042432 729583139634020352 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 10039879553384422 81064793292668928 k (by decide)]
  calc
    P (10039879553384422 + 81064793292668928 * k) ↔ P (41880067030421 + 338151365148672 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (4653340781158 + 37572373905408 * k) := hCompare1.symm
    _ ↔ P (17668153278496 + 142657607172096 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (159013379506463 + 1283918464548864 * k) := hCompare2
    _ ↔ P (1507682413095616 + 12173449145352192 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (13569141717860543 + 109561042308169728 * k) := hCompare3
    _ ↔ P (57180251518884791 + 461689330549653504 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm
    _ ↔ P (6353361279876088 + 51298814505517056 * k) := hCompare0.symm
    _ ↔ P (90358915980459797 + 729583139634020352 * k) := (triplingBudget_label hp hLeft8).trans (triplingBudget_label hp hRight8).symm

/-- Three additional progressions of the actual exit at depth seventeen. -/
def TriplingAdditionalMinusTwentySixCovered (b : ℕ) : Prop :=
  b % 9437184 = 3538918 ∨ b % 1207959552 = 697171942 ∨
    b % 81064793292668928 = 10039879553384422

/-- All three returns descend under the adaptive order and every compatible weight. -/
theorem triplingAgreement_of_additionalMinusTwentySix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hcompat : TriplingRaisedWeightCompatible W) (hp : ∀ x, P x ↔ P (shortcutStep x))
    {b : ℕ} (h : TriplingAdditionalMinusTwentySixCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  rcases h with h | h | h
  · have he : 3538918 + 9437184 * (b / 9437184) = b := by
      rw [← h]
      exact Nat.mod_add_div b 9437184
    have hc := adaptiveTriplingTwentySixShortChart hp hcompat (b / 9437184)
    rw [he] at hc
    exact hc hbelow
  · have he : 697171942 + 1207959552 * (b / 1207959552) = b := by
      rw [← h]
      exact Nat.mod_add_div b 1207959552
    have hc := adaptiveTriplingTwentySixPositiveChart hp hcompat (b / 1207959552)
    rw [he] at hc
    exact hc hbelow
  · have he : 10039879553384422 + 81064793292668928 * (b / 81064793292668928) = b := by
      rw [← h]
      exact Nat.mod_add_div b 81064793292668928
    have hc := adaptiveTriplingTwentySixMixedChart hp hcompat (b / 81064793292668928)
    rw [he] at hc
    exact hc hbelow

/-- The adaptive complement also excludes the three additional returns at depth seventeen. -/
theorem collatz_of_adaptiveTriplingReturnComplement
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ ExtendedTriplingCovered b →
      ¬ TriplingFreePhaseBase b → b % 2359296 ≠ 718831 →
      ¬ TriplingAdditionalMinusTwentySixCovered b →
      TriplingAgreementBelowWith adaptiveTriplingWeight ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply collatz_of_adaptiveTriplingComplement ?_ n hn
  intro b hb hb9 hcovered hfree hexit hbelow
  by_cases h : TriplingAdditionalMinusTwentySixCovered b
  · exact triplingAgreement_of_additionalMinusTwentySix adaptiveTriplingWeight_compatible hp h hbelow
  · exact hs b hb hb9 hcovered hfree hexit h hbelow

#print axioms triplingAgreement_of_additionalMinusTwentySix
#print axioms collatz_of_adaptiveTriplingReturnComplement

end CollatzConjecture
