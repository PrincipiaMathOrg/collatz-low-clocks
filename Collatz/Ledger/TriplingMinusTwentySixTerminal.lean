import Collatz.Ledger.TriplingRevisedRank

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
private theorem minusTwentySixTerminalZeroChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (5436005548006 + 19791209299968 * k)) : P (5436005548006 + 19791209299968 * k) ↔ P (9 * (5436005548006 + 19791209299968 * k) - 1) := by
  have hTargetRank : 1 * (5436005548006 + 19791209299968 * k) ≤ W (5436005548006 + 19791209299968 * k) := by
    simpa only [one_mul] using (extendedTriplingWeight_ge (5436005548006 + 19791209299968 * k)).trans (hcompat.1 (5436005548006 + 19791209299968 * k))
  have hRank0 : extendedTriplingWeight (153060289192 + 557256278016 * k) ≤ 1 * (153060289192 + 557256278016 * k) := by
    have hRule0 : (153060289192 + 557256278016 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1048576 1099511627776 153060289192 557256278016 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (153060289192 + 557256278016 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1048576 1099511627776 153060289192 557256278016 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (153060289192 + 557256278016 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1048576 1099511627776 153060289192 557256278016 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (153060289192 + 557256278016 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1048576 1099511627776 153060289192 557256278016 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (153060289192 + 557256278016 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 531441 4782969 153060289192 557256278016 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (153060289192 + 557256278016 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 531441 4782969 153060289192 557256278016 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (153060289192 + 557256278016 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 153060289192 557256278016 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (153060289192 + 557256278016 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 153060289192 557256278016 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (153060289192 + 557256278016 * k) ≤ 1 * (153060289192 + 557256278016 * k) := by
    have hOld : extendedTriplingWeight (153060289192 + 557256278016 * k) = (153060289192 + 557256278016 * k) :=
      le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (153060289192 + 557256278016 * k) % 4 ≠ 1 ∨ (3 * (153060289192 + 557256278016 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 153060289192 557256278016 k 1
        (by decide) (by decide) (by decide))
    have hExit : (153060289192 + 557256278016 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 153060289192 557256278016 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (153060289192 + 557256278016 * k) < W (5436005548006 + 19791209299968 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 153060289192 557256278016 5436005548006 19791209299968 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos0 : 0 < (153060289192 + 557256278016 * k) := by omega
  have hMod0 : (153060289192 + 557256278016 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (153060289192 + 557256278016 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 153060289192 557256278016 k (by decide)] at hCompare0
  have hRank1 : extendedTriplingWeight (1836723470302 + 6687075336192 * k) ≤ 1 * (1836723470302 + 6687075336192 * k) := by
    have hRule0 : (1836723470302 + 6687075336192 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 4194304 1099511627776 1836723470302 6687075336192 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (1836723470302 + 6687075336192 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 4194304 1099511627776 1836723470302 6687075336192 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (1836723470302 + 6687075336192 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 4194304 1099511627776 1836723470302 6687075336192 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (1836723470302 + 6687075336192 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 4194304 1099511627776 1836723470302 6687075336192 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (1836723470302 + 6687075336192 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 1594323 4782969 1836723470302 6687075336192 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (1836723470302 + 6687075336192 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 1594323 4782969 1836723470302 6687075336192 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (1836723470302 + 6687075336192 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 1836723470302 6687075336192 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (1836723470302 + 6687075336192 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 1836723470302 6687075336192 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (1836723470302 + 6687075336192 * k) ≤ 1 * (1836723470302 + 6687075336192 * k) := by
    have hOld : extendedTriplingWeight (1836723470302 + 6687075336192 * k) = (1836723470302 + 6687075336192 * k) :=
      le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (1836723470302 + 6687075336192 * k) % 4 ≠ 1 ∨ (3 * (1836723470302 + 6687075336192 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 1836723470302 6687075336192 k 1
        (by decide) (by decide) (by decide))
    have hExit : (1836723470302 + 6687075336192 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 1836723470302 6687075336192 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (1836723470302 + 6687075336192 * k) < W (5436005548006 + 19791209299968 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 1836723470302 6687075336192 5436005548006 19791209299968 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos1 : 0 < (1836723470302 + 6687075336192 * k) := by omega
  have hMod1 : (1836723470302 + 6687075336192 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (1836723470302 + 6687075336192 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 1836723470302 6687075336192 k (by decide)] at hCompare1
  have hRank2 : extendedTriplingWeight (120936524788 + 440301256704 * k) ≤ 1 * (120936524788 + 440301256704 * k) := by
    have hRule0 : (120936524788 + 440301256704 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 67108864 1099511627776 120936524788 440301256704 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (120936524788 + 440301256704 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 67108864 1099511627776 120936524788 440301256704 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (120936524788 + 440301256704 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 67108864 1099511627776 120936524788 440301256704 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (120936524788 + 440301256704 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 67108864 1099511627776 120936524788 440301256704 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (120936524788 + 440301256704 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 6561 4782969 120936524788 440301256704 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (120936524788 + 440301256704 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 6561 4782969 120936524788 440301256704 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (120936524788 + 440301256704 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 120936524788 440301256704 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (120936524788 + 440301256704 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 120936524788 440301256704 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank2 : W (120936524788 + 440301256704 * k) ≤ 1 * (120936524788 + 440301256704 * k) := by
    have hOld : extendedTriplingWeight (120936524788 + 440301256704 * k) = (120936524788 + 440301256704 * k) :=
      le_antisymm (by simpa only [one_mul] using hRank2) (extendedTriplingWeight_ge _)
    have hFree : (120936524788 + 440301256704 * k) % 4 ≠ 1 ∨ (3 * (120936524788 + 440301256704 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 120936524788 440301256704 k 1
        (by decide) (by decide) (by decide))
    have hExit : (120936524788 + 440301256704 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 120936524788 440301256704 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict2 : W (120936524788 + 440301256704 * k) < W (5436005548006 + 19791209299968 * k) :=
    lt_of_le_of_lt hLiftRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 120936524788 440301256704 5436005548006 19791209299968 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos2 : 0 < (120936524788 + 440301256704 * k) := by omega
  have hMod2 : (120936524788 + 440301256704 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (120936524788 + 440301256704 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 120936524788 440301256704 k (by decide)] at hCompare2
  have hRank3 : extendedTriplingWeight (612241156792 + 2229025112064 * k) ≤ 1 * (612241156792 + 2229025112064 * k) := by
    have hRule0 : (612241156792 + 2229025112064 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 4194304 1099511627776 612241156792 2229025112064 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (612241156792 + 2229025112064 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 4194304 1099511627776 612241156792 2229025112064 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (612241156792 + 2229025112064 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 4194304 1099511627776 612241156792 2229025112064 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (612241156792 + 2229025112064 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 4194304 1099511627776 612241156792 2229025112064 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (612241156792 + 2229025112064 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 531441 4782969 612241156792 2229025112064 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (612241156792 + 2229025112064 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 531441 4782969 612241156792 2229025112064 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (612241156792 + 2229025112064 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 612241156792 2229025112064 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (612241156792 + 2229025112064 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 612241156792 2229025112064 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank3 : W (612241156792 + 2229025112064 * k) ≤ 1 * (612241156792 + 2229025112064 * k) := by
    have hOld : extendedTriplingWeight (612241156792 + 2229025112064 * k) = (612241156792 + 2229025112064 * k) :=
      le_antisymm (by simpa only [one_mul] using hRank3) (extendedTriplingWeight_ge _)
    have hFree : (612241156792 + 2229025112064 * k) % 4 ≠ 1 ∨ (3 * (612241156792 + 2229025112064 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 612241156792 2229025112064 k 1
        (by decide) (by decide) (by decide))
    have hExit : (612241156792 + 2229025112064 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 612241156792 2229025112064 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict3 : W (612241156792 + 2229025112064 * k) < W (5436005548006 + 19791209299968 * k) :=
    lt_of_le_of_lt hLiftRank3 (lt_of_lt_of_le
      (triplingBudget_scaledLt 612241156792 2229025112064 5436005548006 19791209299968 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos3 : 0 < (612241156792 + 2229025112064 * k) := by omega
  have hMod3 : (612241156792 + 2229025112064 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare3 := hbelow (612241156792 + 2229025112064 * k) hPos3 hMod3 hStrict3
  rw [triplingBudget_Q 612241156792 2229025112064 k (by decide)] at hCompare3
  have hLeft0 : shortcutStep^[25] (5436005548006 + 19791209299968 * k) = (28698804224 + 104485552128 * k) := by
    exact triplingBudget_affine 25 5436005548006 589824 28698804224 104485552128 19791209299968 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[4] (153060289192 + 557256278016 * k) = (28698804224 + 104485552128 * k) := by
    exact triplingBudget_affine 4 153060289192 34828517376 28698804224 104485552128 557256278016 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[0] (1377542602727 + 5015306502144 * k) = (1377542602727 + 5015306502144 * k) := by
    exact triplingBudget_affine 0 1377542602727 5015306502144 1377542602727 5015306502144 5015306502144 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[2] (1836723470302 + 6687075336192 * k) = (1377542602727 + 5015306502144 * k) := by
    exact triplingBudget_affine 2 1836723470302 1671768834048 1377542602727 5015306502144 6687075336192 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[13] (16530511232717 + 60183678025728 * k) = (54482886143 + 198359290368 * k) := by
    exact triplingBudget_affine 13 16530511232717 7346640384 54482886143 198359290368 60183678025728 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[17] (1088428723091 + 3962711310336 * k) = (54482886143 + 198359290368 * k) := by
    exact triplingBudget_affine 17 1088428723091 30233088 54482886143 198359290368 3962711310336 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[12] (120936524788 + 440301256704 * k) = (64572309506 + 235092492288 * k) := by
    exact triplingBudget_affine 12 120936524788 107495424 64572309506 235092492288 440301256704 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[8] (612241156792 + 2229025112064 * k) = (64572309506 + 235092492288 * k) := by
    exact triplingBudget_affine 8 612241156792 8707129344 64572309506 235092492288 2229025112064 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft8 : shortcutStep^[22] (5510170411127 + 20061226008576 * k) = (77574265625 + 282429536481 * k) := by
    exact triplingBudget_affine 22 5510170411127 4782969 77574265625 282429536481 20061226008576 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight8 : shortcutStep^[41] (48924049932053 + 178120883699712 * k) = (77574265625 + 282429536481 * k) := by
    exact triplingBudget_affine 41 48924049932053 81 77574265625 282429536481 178120883699712 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 5436005548006 19791209299968 k (by decide)]
  calc
    P (5436005548006 + 19791209299968 * k) ↔ P (153060289192 + 557256278016 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (1377542602727 + 5015306502144 * k) := hCompare0
    _ ↔ P (1836723470302 + 6687075336192 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (16530511232717 + 60183678025728 * k) := hCompare1
    _ ↔ P (1088428723091 + 3962711310336 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (120936524788 + 440301256704 * k) := hCompare2.symm
    _ ↔ P (612241156792 + 2229025112064 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm
    _ ↔ P (5510170411127 + 20061226008576 * k) := hCompare3
    _ ↔ P (48924049932053 + 178120883699712 * k) := (triplingBudget_label hp hLeft8).trans (triplingBudget_label hp hRight8).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem minusTwentySixTerminalThreeChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (848166886 + 1207959552 * k)) : P (848166886 + 1207959552 * k) ↔ P (9 * (848166886 + 1207959552 * k) - 1) := by
  have hTargetRank : 1 * (848166886 + 1207959552 * k) ≤ W (848166886 + 1207959552 * k) := by
    simpa only [one_mul] using (extendedTriplingWeight_ge (848166886 + 1207959552 * k)).trans (hcompat.1 (848166886 + 1207959552 * k))
  have hRank0 : extendedTriplingWeight (536730616 + 764411904 * k) ≤ 1 * (536730616 + 764411904 * k) := by
    have hRule0 : (536730616 + 764411904 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1048576 1099511627776 536730616 764411904 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (536730616 + 764411904 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1048576 1099511627776 536730616 764411904 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (536730616 + 764411904 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1048576 1099511627776 536730616 764411904 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (536730616 + 764411904 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1048576 1099511627776 536730616 764411904 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (536730616 + 764411904 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 729 4782969 536730616 764411904 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (536730616 + 764411904 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 729 4782969 536730616 764411904 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (536730616 + 764411904 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 536730616 764411904 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (536730616 + 764411904 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 536730616 764411904 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (536730616 + 764411904 * k) ≤ 1 * (536730616 + 764411904 * k) := by
    have hOld : extendedTriplingWeight (536730616 + 764411904 * k) = (536730616 + 764411904 * k) :=
      le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (536730616 + 764411904 * k) % 4 ≠ 1 ∨ (3 * (536730616 + 764411904 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 536730616 764411904 k 1
        (by decide) (by decide) (by decide))
    have hExit : (536730616 + 764411904 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 536730616 764411904 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (536730616 + 764411904 * k) < W (848166886 + 1207959552 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 536730616 764411904 848166886 1207959552 1 1 k (by decide) (by decide)) hTargetRank)
  have hPos0 : 0 < (536730616 + 764411904 * k) := by omega
  have hMod0 : (536730616 + 764411904 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (536730616 + 764411904 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 536730616 764411904 k (by decide)] at hCompare0
  have hLeft0 : shortcutStep^[27] (848166886 + 1207959552 * k) = (30225188 + 43046721 * k) := by
    exact triplingBudget_affine 27 848166886 9 30225188 43046721 1207959552 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[20] (4830575543 + 6879707136 * k) = (30225188 + 43046721 * k) := by
    exact triplingBudget_affine 20 4830575543 6561 30225188 43046721 6879707136 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[12] (536730616 + 764411904 * k) = (286579559 + 408146688 * k) := by
    exact triplingBudget_affine 12 536730616 186624 286579559 408146688 764411904 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[19] (7633501973 + 10871635968 * k) = (286579559 + 408146688 * k) := by
    exact triplingBudget_affine 19 7633501973 20736 286579559 408146688 10871635968 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 848166886 1207959552 k (by decide)]
  calc
    P (848166886 + 1207959552 * k) ↔ P (4830575543 + 6879707136 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (536730616 + 764411904 * k) := hCompare0.symm
    _ ↔ P (7633501973 + 10871635968 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm

/-- Two terminal families in the depth-seventeen return at reference −26. -/
def TriplingMinusTwentySixTerminalCovered (b : ℕ) : Prop :=
  b % 19791209299968 = 5436005548006 ∨
    b % 1207959552 = 848166886

/-- Both terminal families discharge the comparison in every compatible raised weight. -/
theorem triplingAgreement_of_minusTwentySixTerminal {P : ℕ → Prop} {W : ℕ → ℕ}
    (hcompat : TriplingRaisedWeightCompatible W) (hp : ∀ x, P x ↔ P (shortcutStep x))
    {b : ℕ} (hb : TriplingMinusTwentySixTerminalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  rcases hb with h | h
  · have he : 5436005548006 + 19791209299968 * (b / 19791209299968) = b := by
      rw [← h]
      exact Nat.mod_add_div b _
    have hchart := minusTwentySixTerminalZeroChart hp hcompat (b / 19791209299968)
    rw [he] at hchart
    exact hchart hbelow
  · have he : 848166886 + 1207959552 * (b / 1207959552) = b := by
      rw [← h]
      exact Nat.mod_add_div b _
    have hchart := minusTwentySixTerminalThreeChart hp hcompat (b / 1207959552)
    rw [he] at hchart
    exact hchart hbelow

#print axioms triplingAgreement_of_minusTwentySixTerminal

end CollatzConjecture
