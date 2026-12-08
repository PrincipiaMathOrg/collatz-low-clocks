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
private theorem shallowEvenBandChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hprice : 1048576 * (32761 + 36864 * k) ≤ W (32761 + 36864 * k))
    (hbelow : TriplingAgreementBelowWith W P (32761 + 36864 * k)) : P (32761 + 36864 * k) ↔ P (9 * (32761 + 36864 * k) - 1) := by
  have hTargetRank : 1048576 * (32761 + 36864 * k) ≤ W (32761 + 36864 * k) := hprice
  have hLiftRank0 : W (16381 + 18432 * k) ≤ 1048576 * (16381 + 18432 * k) := hcompat.2.1 (16381 + 18432 * k)
  have hStrict0 : W (16381 + 18432 * k) < W (32761 + 36864 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 16381 18432 32761 36864 1048576 1048576 k (by decide) (by decide)) hTargetRank)
  have hPos0 : 0 < (16381 + 18432 * k) := by omega
  have hMod0 : (16381 + 18432 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (16381 + 18432 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 16381 18432 k (by decide)] at hCompare0
  have hRank1 : extendedTriplingWeight (1179622 + 1327104 * k) ≤ 1 * (1179622 + 1327104 * k) := by
    have hRule0 : (1179622 + 1327104 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 16384 1099511627776 1179622 1327104 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (1179622 + 1327104 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 16384 1099511627776 1179622 1327104 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (1179622 + 1327104 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 16384 1099511627776 1179622 1327104 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (1179622 + 1327104 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 16384 1099511627776 1179622 1327104 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (1179622 + 1327104 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 81 4782969 1179622 1327104 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (1179622 + 1327104 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 81 4782969 1179622 1327104 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (1179622 + 1327104 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 1179622 1327104 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (1179622 + 1327104 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 1179622 1327104 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (1179622 + 1327104 * k) ≤ 1 * (1179622 + 1327104 * k) := by
    have hOld : extendedTriplingWeight (1179622 + 1327104 * k) = (1179622 + 1327104 * k) :=
      le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (1179622 + 1327104 * k) % 4 ≠ 1 ∨ (3 * (1179622 + 1327104 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 1179622 1327104 k 1
        (by decide) (by decide) (by decide))
    have hExit : (1179622 + 1327104 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 16384 262144 1179622 1327104 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (1179622 + 1327104 * k) < W (32761 + 36864 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 1179622 1327104 32761 36864 1 1048576 k (by decide) (by decide)) hTargetRank)
  have hPos1 : 0 < (1179622 + 1327104 * k) := by omega
  have hMod1 : (1179622 + 1327104 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (1179622 + 1327104 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 1179622 1327104 k (by decide)] at hCompare1
  have hRank2 : extendedTriplingWeight (1327078 + 1492992 * k) ≤ 1 * (1327078 + 1492992 * k) := by
    have hRule0 : (1327078 + 1492992 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 2048 1099511627776 1327078 1492992 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (1327078 + 1492992 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 2048 1099511627776 1327078 1492992 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (1327078 + 1492992 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 2048 1099511627776 1327078 1492992 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (1327078 + 1492992 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 2048 1099511627776 1327078 1492992 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (1327078 + 1492992 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 729 4782969 1327078 1492992 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (1327078 + 1492992 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 729 4782969 1327078 1492992 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (1327078 + 1492992 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 1327078 1492992 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (1327078 + 1492992 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 2048 8192 1327078 1492992 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank2 : W (1327078 + 1492992 * k) ≤ 1 * (1327078 + 1492992 * k) := by
    have hOld : extendedTriplingWeight (1327078 + 1492992 * k) = (1327078 + 1492992 * k) :=
      le_antisymm (by simpa only [one_mul] using hRank2) (extendedTriplingWeight_ge _)
    have hFree : (1327078 + 1492992 * k) % 4 ≠ 1 ∨ (3 * (1327078 + 1492992 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 1327078 1492992 k 1
        (by decide) (by decide) (by decide))
    have hExit : (1327078 + 1492992 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 2048 262144 1327078 1492992 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict2 : W (1327078 + 1492992 * k) < W (32761 + 36864 * k) :=
    lt_of_le_of_lt hLiftRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 1327078 1492992 32761 36864 1 1048576 k (by decide) (by decide)) hTargetRank)
  have hPos2 : 0 < (1327078 + 1492992 * k) := by omega
  have hMod2 : (1327078 + 1492992 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (1327078 + 1492992 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 1327078 1492992 k (by decide)] at hCompare2
  have hLeft0 : shortcutStep^[3] (32761 + 36864 * k) = (36857 + 41472 * k) := by
    exact triplingBudget_affine 3 32761 4608 36857 41472 36864 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[2] (147428 + 165888 * k) = (36857 + 41472 * k) := by
    exact triplingBudget_affine 2 147428 41472 36857 41472 165888 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[8] (16381 + 18432 * k) = (46655 + 52488 * k) := by
    exact triplingBudget_affine 8 16381 72 46655 52488 18432 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[11] (10616597 + 11943936 * k) = (46655 + 52488 * k) := by
    exact triplingBudget_affine 11 10616597 5832 46655 52488 11943936 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[8] (1179622 + 1327104 * k) = (373241 + 419904 * k) := by
    exact triplingBudget_affine 8 1179622 5184 373241 419904 1327104 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[5] (1327078 + 1492992 * k) = (373241 + 419904 * k) := by
    exact triplingBudget_affine 5 1327078 46656 373241 419904 1492992 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[11] (11943701 + 13436928 * k) = (52487 + 59049 * k) := by
    exact triplingBudget_affine 11 11943701 6561 52487 59049 13436928 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[12] (294848 + 331776 * k) = (52487 + 59049 * k) := by
    exact triplingBudget_affine 12 294848 81 52487 59049 331776 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 32761 36864 k (by decide)]
  calc
    P (32761 + 36864 * k) ↔ P (147428 + 165888 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (16381 + 18432 * k) := hCompare0.symm
    _ ↔ P (10616597 + 11943936 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (1179622 + 1327104 * k) := hCompare1.symm
    _ ↔ P (1327078 + 1492992 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (11943701 + 13436928 * k) := hCompare2
    _ ↔ P (294848 + 331776 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm

/-- The high-precision signed exit of the even shallow blocked branch. -/
theorem triplingAgreement_of_shallowEvenBand {P : ℕ → Prop} {W : ℕ → ℕ}
    (hcompat : TriplingRaisedWeightCompatible W) (hp : ∀ x, P x ↔ P (shortcutStep x))
    {b : ℕ} (hb : b % 36864 = 32761) (hprice : 1048576 * b ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  have he : 32761 + 36864 * (b / 36864) = b := by
    rw [← hb]
    exact Nat.mod_add_div b _
  have hchart := shallowEvenBandChart hp hcompat (b / 36864)
  rw [he] at hchart
  exact hchart hprice hbelow

#print axioms triplingAgreement_of_shallowEvenBand

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem shallowEvenDepthThreeChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hprice : 1048576 * (505 + 9216 * k) ≤ W (505 + 9216 * k))
    (hbelow : TriplingAgreementBelowWith W P (505 + 9216 * k)) : P (505 + 9216 * k) ↔ P (9 * (505 + 9216 * k) - 1) := by
  have hTargetRank : 1048576 * (505 + 9216 * k) ≤ W (505 + 9216 * k) := hprice
  have hRank4 : extendedTriplingWeight (2566 + 46656 * k) ≤ 1 * (2566 + 46656 * k) := by
    have hRule0 : (2566 + 46656 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 64 1099511627776 2566 46656 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (2566 + 46656 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 64 1099511627776 2566 46656 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (2566 + 46656 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 64 1099511627776 2566 46656 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (2566 + 46656 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 64 1099511627776 2566 46656 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (2566 + 46656 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 729 4782969 2566 46656 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (2566 + 46656 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 729 4782969 2566 46656 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (2566 + 46656 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 2566 46656 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (2566 + 46656 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 64 8192 2566 46656 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank4 : W (2566 + 46656 * k) ≤ 1 * (2566 + 46656 * k) := by
    have hOld : extendedTriplingWeight (2566 + 46656 * k) = (2566 + 46656 * k) :=
      le_antisymm (by simpa only [one_mul] using hRank4) (extendedTriplingWeight_ge _)
    have hFree : (2566 + 46656 * k) % 4 ≠ 1 ∨ (3 * (2566 + 46656 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 2566 46656 k 1
        (by decide) (by decide) (by decide))
    have hExit : (2566 + 46656 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 64 262144 2566 46656 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict4 : W (2566 + 46656 * k) < W (505 + 9216 * k) :=
    lt_of_le_of_lt hLiftRank4 (lt_of_lt_of_le
      (triplingBudget_scaledLt 2566 46656 505 9216 1 1048576 k (by decide) (by decide)) hTargetRank)
  have hPos4 : 0 < (2566 + 46656 * k) := by omega
  have hMod4 : (2566 + 46656 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare4 := hbelow (2566 + 46656 * k) hPos4 hMod4 hStrict4
  rw [triplingBudget_Q 2566 46656 k (by decide)] at hCompare4
  have hRank3 : extendedTriplingWeight (92386 + 1679616 * k) ≤ 1 * (92386 + 1679616 * k) := by
    have hRule0 : (92386 + 1679616 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 256 1099511627776 92386 1679616 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (92386 + 1679616 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 256 1099511627776 92386 1679616 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (92386 + 1679616 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 256 1099511627776 92386 1679616 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (92386 + 1679616 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 256 1099511627776 92386 1679616 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (92386 + 1679616 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 6561 4782969 92386 1679616 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (92386 + 1679616 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 6561 4782969 92386 1679616 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (92386 + 1679616 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 92386 1679616 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (92386 + 1679616 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 256 8192 92386 1679616 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank3 : W (92386 + 1679616 * k) ≤ 1 * (92386 + 1679616 * k) := by
    have hOld : extendedTriplingWeight (92386 + 1679616 * k) = (92386 + 1679616 * k) :=
      le_antisymm (by simpa only [one_mul] using hRank3) (extendedTriplingWeight_ge _)
    have hFree : (92386 + 1679616 * k) % 4 ≠ 1 ∨ (3 * (92386 + 1679616 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 92386 1679616 k 1
        (by decide) (by decide) (by decide))
    have hExit : (92386 + 1679616 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 256 262144 92386 1679616 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict3 : W (92386 + 1679616 * k) < W (505 + 9216 * k) :=
    lt_of_le_of_lt hLiftRank3 (lt_of_lt_of_le
      (triplingBudget_scaledLt 92386 1679616 505 9216 1 1048576 k (by decide) (by decide)) hTargetRank)
  have hPos3 : 0 < (92386 + 1679616 * k) := by omega
  have hMod3 : (92386 + 1679616 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare3 := hbelow (92386 + 1679616 * k) hPos3 hMod3 hStrict3
  rw [triplingBudget_Q 92386 1679616 k (by decide)] at hCompare3
  have hRank2 : extendedTriplingWeight (20530 + 373248 * k) ≤ 1 * (20530 + 373248 * k) := by
    have hRule0 : (20530 + 373248 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 512 1099511627776 20530 373248 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (20530 + 373248 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 512 1099511627776 20530 373248 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (20530 + 373248 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 512 1099511627776 20530 373248 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (20530 + 373248 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 512 1099511627776 20530 373248 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (20530 + 373248 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 729 4782969 20530 373248 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (20530 + 373248 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 729 4782969 20530 373248 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (20530 + 373248 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 20530 373248 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (20530 + 373248 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 512 8192 20530 373248 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank2 : W (20530 + 373248 * k) ≤ 1 * (20530 + 373248 * k) := by
    have hOld : extendedTriplingWeight (20530 + 373248 * k) = (20530 + 373248 * k) :=
      le_antisymm (by simpa only [one_mul] using hRank2) (extendedTriplingWeight_ge _)
    have hFree : (20530 + 373248 * k) % 4 ≠ 1 ∨ (3 * (20530 + 373248 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 20530 373248 k 1
        (by decide) (by decide) (by decide))
    have hExit : (20530 + 373248 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 512 262144 20530 373248 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict2 : W (20530 + 373248 * k) < W (505 + 9216 * k) :=
    lt_of_le_of_lt hLiftRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 20530 373248 505 9216 1 1048576 k (by decide) (by decide)) hTargetRank)
  have hPos2 : 0 < (20530 + 373248 * k) := by omega
  have hMod2 : (20530 + 373248 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (20530 + 373248 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 20530 373248 k (by decide)] at hCompare2
  have hRank1 : extendedTriplingWeight (1711 + 31104 * k) ≤ 1 * (1711 + 31104 * k) := by
    have hRule0 : (1711 + 31104 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 128 1099511627776 1711 31104 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (1711 + 31104 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 128 1099511627776 1711 31104 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (1711 + 31104 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 128 1099511627776 1711 31104 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (1711 + 31104 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 128 1099511627776 1711 31104 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (1711 + 31104 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 243 4782969 1711 31104 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (1711 + 31104 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 243 4782969 1711 31104 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (1711 + 31104 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 1711 31104 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (1711 + 31104 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 128 8192 1711 31104 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (1711 + 31104 * k) ≤ 1 * (1711 + 31104 * k) := by
    have hOld : extendedTriplingWeight (1711 + 31104 * k) = (1711 + 31104 * k) :=
      le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (1711 + 31104 * k) % 4 ≠ 1 ∨ (3 * (1711 + 31104 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 1711 31104 k 1
        (by decide) (by decide) (by decide))
    have hExit : (1711 + 31104 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 128 262144 1711 31104 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (1711 + 31104 * k) < W (505 + 9216 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 1711 31104 505 9216 1 1048576 k (by decide) (by decide)) hTargetRank)
  have hPos1 : 0 < (1711 + 31104 * k) := by omega
  have hMod1 : (1711 + 31104 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (1711 + 31104 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 1711 31104 k (by decide)] at hCompare1
  have hRank0 : extendedTriplingWeight (856 + 15552 * k) ≤ 1 * (856 + 15552 * k) := by
    have hRule0 : (856 + 15552 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 64 1099511627776 856 15552 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (856 + 15552 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 64 1099511627776 856 15552 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (856 + 15552 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 64 1099511627776 856 15552 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (856 + 15552 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 64 1099511627776 856 15552 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (856 + 15552 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 243 4782969 856 15552 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (856 + 15552 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 243 4782969 856 15552 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (856 + 15552 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 856 15552 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (856 + 15552 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 64 8192 856 15552 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (856 + 15552 * k) ≤ 1 * (856 + 15552 * k) := by
    have hOld : extendedTriplingWeight (856 + 15552 * k) = (856 + 15552 * k) :=
      le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (856 + 15552 * k) % 4 ≠ 1 ∨ (3 * (856 + 15552 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 856 15552 k 1
        (by decide) (by decide) (by decide))
    have hExit : (856 + 15552 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 64 262144 856 15552 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (856 + 15552 * k) < W (505 + 9216 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 856 15552 505 9216 1 1048576 k (by decide) (by decide)) hTargetRank)
  have hPos0 : 0 < (856 + 15552 * k) := by omega
  have hMod0 : (856 + 15552 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (856 + 15552 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 856 15552 k (by decide)] at hCompare0
  have hLeft0 : shortcutStep^[9] (505 + 9216 * k) = (722 + 13122 * k) := by
    exact triplingBudget_affine 9 505 18 722 13122 9216 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[5] (2566 + 46656 * k) = (722 + 13122 * k) := by
    exact triplingBudget_affine 5 2566 1458 722 13122 46656 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[6] (23093 + 419904 * k) = (3248 + 59049 * k) := by
    exact triplingBudget_affine 6 23093 6561 3248 59049 419904 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[8] (92386 + 1679616 * k) = (3248 + 59049 * k) := by
    exact triplingBudget_affine 8 92386 6561 3248 59049 1679616 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[7] (831473 + 15116544 * k) = (58463 + 1062882 * k) := by
    exact triplingBudget_affine 7 831473 118098 58463 1062882 15116544 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[8] (184769 + 3359232 * k) = (58463 + 1062882 * k) := by
    exact triplingBudget_affine 8 184769 13122 58463 1062882 3359232 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[2] (20530 + 373248 * k) = (15398 + 279936 * k) := by
    exact triplingBudget_affine 2 20530 93312 15398 279936 373248 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[0] (15398 + 279936 * k) = (15398 + 279936 * k) := by
    exact triplingBudget_affine 0 15398 279936 15398 279936 279936 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft8 : shortcutStep^[6] (1711 + 31104 * k) = (6500 + 118098 * k) := by
    exact triplingBudget_affine 6 1711 486 6500 118098 31104 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight8 : shortcutStep^[5] (7703 + 139968 * k) = (6500 + 118098 * k) := by
    exact triplingBudget_affine 5 7703 4374 6500 118098 139968 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft10 : shortcutStep^[3] (856 + 15552 * k) = (107 + 1944 * k) := by
    exact triplingBudget_affine 3 856 1944 107 1944 15552 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight10 : shortcutStep^[7] (4544 + 82944 * k) = (107 + 1944 * k) := by
    exact triplingBudget_affine 7 4544 648 107 1944 82944 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 505 9216 k (by decide)]
  calc
    P (505 + 9216 * k) ↔ P (2566 + 46656 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (23093 + 419904 * k) := hCompare4
    _ ↔ P (92386 + 1679616 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (831473 + 15116544 * k) := hCompare3
    _ ↔ P (184769 + 3359232 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (20530 + 373248 * k) := hCompare2.symm
    _ ↔ P (15398 + 279936 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm
    _ ↔ P (1711 + 31104 * k) := hCompare1.symm
    _ ↔ P (7703 + 139968 * k) := (triplingBudget_label hp hLeft8).trans (triplingBudget_label hp hRight8).symm
    _ ↔ P (856 + 15552 * k) := hCompare0.symm
    _ ↔ P (4544 + 82944 * k) := (triplingBudget_label hp hLeft10).trans (triplingBudget_label hp hRight10).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem shallowEvenDepthFourChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hprice : 1048576 * (5113 + 18432 * k) ≤ W (5113 + 18432 * k))
    (hbelow : TriplingAgreementBelowWith W P (5113 + 18432 * k)) : P (5113 + 18432 * k) ↔ P (9 * (5113 + 18432 * k) - 1) := by
  have hTargetRank : 1048576 * (5113 + 18432 * k) ≤ W (5113 + 18432 * k) := hprice
  have hLiftRank3 : W (1918 + 6912 * k) ≤ 1048576 * (1918 + 6912 * k) := hcompat.2.1 (1918 + 6912 * k)
  have hStrict3 : W (1918 + 6912 * k) < W (5113 + 18432 * k) :=
    lt_of_le_of_lt hLiftRank3 (lt_of_lt_of_le
      (triplingBudget_scaledLt 1918 6912 5113 18432 1048576 1048576 k (by decide) (by decide)) hTargetRank)
  have hPos3 : 0 < (1918 + 6912 * k) := by omega
  have hMod3 : (1918 + 6912 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare3 := hbelow (1918 + 6912 * k) hPos3 hMod3 hStrict3
  rw [triplingBudget_Q 1918 6912 k (by decide)] at hCompare3
  have hRank2 : extendedTriplingWeight (25912 + 93312 * k) ≤ 1 * (25912 + 93312 * k) := by
    have hRule0 : (25912 + 93312 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 128 1099511627776 25912 93312 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (25912 + 93312 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 128 1099511627776 25912 93312 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (25912 + 93312 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 128 1099511627776 25912 93312 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (25912 + 93312 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 128 1099511627776 25912 93312 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (25912 + 93312 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 729 4782969 25912 93312 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (25912 + 93312 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 729 4782969 25912 93312 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (25912 + 93312 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 25912 93312 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (25912 + 93312 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 128 8192 25912 93312 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank2 : W (25912 + 93312 * k) ≤ 1 * (25912 + 93312 * k) := by
    have hOld : extendedTriplingWeight (25912 + 93312 * k) = (25912 + 93312 * k) :=
      le_antisymm (by simpa only [one_mul] using hRank2) (extendedTriplingWeight_ge _)
    have hFree : (25912 + 93312 * k) % 4 ≠ 1 ∨ (3 * (25912 + 93312 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 25912 93312 k 1
        (by decide) (by decide) (by decide))
    have hExit : (25912 + 93312 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 128 262144 25912 93312 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict2 : W (25912 + 93312 * k) < W (5113 + 18432 * k) :=
    lt_of_le_of_lt hLiftRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 25912 93312 5113 18432 1 1048576 k (by decide) (by decide)) hTargetRank)
  have hPos2 : 0 < (25912 + 93312 * k) := by omega
  have hMod2 : (25912 + 93312 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (25912 + 93312 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 25912 93312 k (by decide)] at hCompare2
  have hRank1 : extendedTriplingWeight (15355 + 55296 * k) ≤ 1 * (15355 + 55296 * k) := by
    have hRule0 : (15355 + 55296 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 2048 1099511627776 15355 55296 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (15355 + 55296 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 2048 1099511627776 15355 55296 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (15355 + 55296 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 2048 1099511627776 15355 55296 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (15355 + 55296 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 2048 1099511627776 15355 55296 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (15355 + 55296 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 27 4782969 15355 55296 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (15355 + 55296 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 27 4782969 15355 55296 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (15355 + 55296 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 15355 55296 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (15355 + 55296 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 2048 8192 15355 55296 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (15355 + 55296 * k) ≤ 1 * (15355 + 55296 * k) := by
    have hOld : extendedTriplingWeight (15355 + 55296 * k) = (15355 + 55296 * k) :=
      le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (15355 + 55296 * k) % 4 ≠ 1 ∨ (3 * (15355 + 55296 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 15355 55296 k 1
        (by decide) (by decide) (by decide))
    have hExit : (15355 + 55296 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 2048 262144 15355 55296 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (15355 + 55296 * k) < W (5113 + 18432 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 15355 55296 5113 18432 1 1048576 k (by decide) (by decide)) hTargetRank)
  have hPos1 : 0 < (15355 + 55296 * k) := by omega
  have hMod1 : (15355 + 55296 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (15355 + 55296 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 15355 55296 k (by decide)] at hCompare1
  have hRank0 : extendedTriplingWeight (92134 + 331776 * k) ≤ 1 * (92134 + 331776 * k) := by
    have hRule0 : (92134 + 331776 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 4096 1099511627776 92134 331776 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (92134 + 331776 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 4096 1099511627776 92134 331776 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (92134 + 331776 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 4096 1099511627776 92134 331776 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (92134 + 331776 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 4096 1099511627776 92134 331776 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (92134 + 331776 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 81 4782969 92134 331776 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (92134 + 331776 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 81 4782969 92134 331776 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (92134 + 331776 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 92134 331776 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (92134 + 331776 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 4096 8192 92134 331776 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (92134 + 331776 * k) ≤ 1 * (92134 + 331776 * k) := by
    have hOld : extendedTriplingWeight (92134 + 331776 * k) = (92134 + 331776 * k) :=
      le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (92134 + 331776 * k) % 4 ≠ 1 ∨ (3 * (92134 + 331776 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 92134 331776 k 1
        (by decide) (by decide) (by decide))
    have hExit : (92134 + 331776 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 4096 262144 92134 331776 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (92134 + 331776 * k) < W (5113 + 18432 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 92134 331776 5113 18432 1 1048576 k (by decide) (by decide)) hTargetRank)
  have hPos0 : 0 < (92134 + 331776 * k) := by omega
  have hMod0 : (92134 + 331776 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (92134 + 331776 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 92134 331776 k (by decide)] at hCompare0
  have hLeft0 : shortcutStep^[6] (5113 + 18432 * k) = (6473 + 23328 * k) := by
    exact triplingBudget_affine 6 5113 288 6473 23328 18432 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[3] (17261 + 62208 * k) = (6473 + 23328 * k) := by
    exact triplingBudget_affine 3 17261 7776 6473 23328 62208 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[4] (1918 + 6912 * k) = (3239 + 11664 * k) := by
    exact triplingBudget_affine 4 1918 432 3239 11664 6912 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[3] (25912 + 93312 * k) = (3239 + 11664 * k) := by
    exact triplingBudget_affine 3 25912 11664 3239 11664 93312 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[5] (233207 + 839808 * k) = (196769 + 708588 * k) := by
    exact triplingBudget_affine 5 233207 26244 196769 708588 839808 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[9] (138194 + 497664 * k) = (196769 + 708588 * k) := by
    exact triplingBudget_affine 9 138194 972 196769 708588 497664 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[4] (15355 + 55296 * k) = (25913 + 93312 * k) := by
    exact triplingBudget_affine 4 15355 3456 25913 93312 55296 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[5] (92134 + 331776 * k) = (25913 + 93312 * k) := by
    exact triplingBudget_affine 5 92134 10368 25913 93312 331776 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft8 : shortcutStep^[11] (829205 + 2985984 * k) = (3644 + 13122 * k) := by
    exact triplingBudget_affine 11 829205 1458 3644 13122 2985984 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight8 : shortcutStep^[10] (46016 + 165888 * k) = (3644 + 13122 * k) := by
    exact triplingBudget_affine 10 46016 162 3644 13122 165888 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 5113 18432 k (by decide)]
  calc
    P (5113 + 18432 * k) ↔ P (17261 + 62208 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (1918 + 6912 * k) := hCompare3.symm
    _ ↔ P (25912 + 93312 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (233207 + 839808 * k) := hCompare2
    _ ↔ P (138194 + 497664 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (15355 + 55296 * k) := hCompare1.symm
    _ ↔ P (92134 + 331776 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm
    _ ↔ P (829205 + 2985984 * k) := hCompare0
    _ ↔ P (46016 + 165888 * k) := (triplingBudget_label hp hLeft8).trans (triplingBudget_label hp hRight8).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem shallowEvenDepthFiveChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hprice : 1048576 * (14329 + 36864 * k) ≤ W (14329 + 36864 * k))
    (hbelow : TriplingAgreementBelowWith W P (14329 + 36864 * k)) : P (14329 + 36864 * k) ↔ P (9 * (14329 + 36864 * k) - 1) := by
  have hTargetRank : 1048576 * (14329 + 36864 * k) ≤ W (14329 + 36864 * k) := hprice
  have hRank2 : extendedTriplingWeight (72550 + 186624 * k) ≤ 1 * (72550 + 186624 * k) := by
    have hRule0 : (72550 + 186624 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 256 1099511627776 72550 186624 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (72550 + 186624 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 256 1099511627776 72550 186624 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (72550 + 186624 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 256 1099511627776 72550 186624 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (72550 + 186624 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 256 1099511627776 72550 186624 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (72550 + 186624 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 729 4782969 72550 186624 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (72550 + 186624 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 729 4782969 72550 186624 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (72550 + 186624 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 72550 186624 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (72550 + 186624 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 256 8192 72550 186624 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank2 : W (72550 + 186624 * k) ≤ 1 * (72550 + 186624 * k) := by
    have hOld : extendedTriplingWeight (72550 + 186624 * k) = (72550 + 186624 * k) :=
      le_antisymm (by simpa only [one_mul] using hRank2) (extendedTriplingWeight_ge _)
    have hFree : (72550 + 186624 * k) % 4 ≠ 1 ∨ (3 * (72550 + 186624 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 72550 186624 k 1
        (by decide) (by decide) (by decide))
    have hExit : (72550 + 186624 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 256 262144 72550 186624 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict2 : W (72550 + 186624 * k) < W (14329 + 36864 * k) :=
    lt_of_le_of_lt hLiftRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 72550 186624 14329 36864 1 1048576 k (by decide) (by decide)) hTargetRank)
  have hPos2 : 0 < (72550 + 186624 * k) := by omega
  have hMod2 : (72550 + 186624 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (72550 + 186624 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 72550 186624 k (by decide)] at hCompare2
  have hRank1 : extendedTriplingWeight (48367 + 124416 * k) ≤ 1 * (48367 + 124416 * k) := by
    have hRule0 : (48367 + 124416 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 512 1099511627776 48367 124416 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (48367 + 124416 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 512 1099511627776 48367 124416 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (48367 + 124416 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 512 1099511627776 48367 124416 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (48367 + 124416 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 512 1099511627776 48367 124416 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (48367 + 124416 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 243 4782969 48367 124416 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (48367 + 124416 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 243 4782969 48367 124416 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (48367 + 124416 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 48367 124416 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (48367 + 124416 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 512 8192 48367 124416 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (48367 + 124416 * k) ≤ 1 * (48367 + 124416 * k) := by
    have hOld : extendedTriplingWeight (48367 + 124416 * k) = (48367 + 124416 * k) :=
      le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (48367 + 124416 * k) % 4 ≠ 1 ∨ (3 * (48367 + 124416 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 48367 124416 k 1
        (by decide) (by decide) (by decide))
    have hExit : (48367 + 124416 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 512 262144 48367 124416 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (48367 + 124416 * k) < W (14329 + 36864 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 48367 124416 14329 36864 1 1048576 k (by decide) (by decide)) hTargetRank)
  have hPos1 : 0 < (48367 + 124416 * k) := by omega
  have hMod1 : (48367 + 124416 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (48367 + 124416 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 48367 124416 k (by decide)] at hCompare1
  have hRank0 : extendedTriplingWeight (24184 + 62208 * k) ≤ 1 * (24184 + 62208 * k) := by
    have hRule0 : (24184 + 62208 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 256 1099511627776 24184 62208 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (24184 + 62208 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 256 1099511627776 24184 62208 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (24184 + 62208 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 256 1099511627776 24184 62208 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (24184 + 62208 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 256 1099511627776 24184 62208 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (24184 + 62208 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 243 4782969 24184 62208 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (24184 + 62208 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 243 4782969 24184 62208 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (24184 + 62208 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 24184 62208 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (24184 + 62208 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 256 8192 24184 62208 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (24184 + 62208 * k) ≤ 1 * (24184 + 62208 * k) := by
    have hOld : extendedTriplingWeight (24184 + 62208 * k) = (24184 + 62208 * k) :=
      le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (24184 + 62208 * k) % 4 ≠ 1 ∨ (3 * (24184 + 62208 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 24184 62208 k 1
        (by decide) (by decide) (by decide))
    have hExit : (24184 + 62208 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 256 262144 24184 62208 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (24184 + 62208 * k) < W (14329 + 36864 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 24184 62208 14329 36864 1 1048576 k (by decide) (by decide)) hTargetRank)
  have hPos0 : 0 < (24184 + 62208 * k) := by omega
  have hMod0 : (24184 + 62208 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (24184 + 62208 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 24184 62208 k (by decide)] at hCompare0
  have hLeft0 : shortcutStep^[9] (14329 + 36864 * k) = (20405 + 52488 * k) := by
    exact triplingBudget_affine 9 14329 72 20405 52488 36864 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[5] (72550 + 186624 * k) = (20405 + 52488 * k) := by
    exact triplingBudget_affine 5 72550 5832 20405 52488 186624 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[7] (652949 + 1679616 * k) = (45911 + 118098 * k) := by
    exact triplingBudget_affine 7 652949 13122 45911 118098 1679616 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[8] (435302 + 1119744 * k) = (45911 + 118098 * k) := by
    exact triplingBudget_affine 8 435302 4374 45911 118098 1119744 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[6] (48367 + 124416 * k) = (183647 + 472392 * k) := by
    exact triplingBudget_affine 6 48367 1944 183647 472392 124416 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[5] (217655 + 559872 * k) = (183647 + 472392 * k) := by
    exact triplingBudget_affine 5 217655 17496 183647 472392 559872 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[3] (24184 + 62208 * k) = (3023 + 7776 * k) := by
    exact triplingBudget_affine 3 24184 7776 3023 7776 62208 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[7] (128960 + 331776 * k) = (3023 + 7776 * k) := by
    exact triplingBudget_affine 7 128960 2592 3023 7776 331776 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 14329 36864 k (by decide)]
  calc
    P (14329 + 36864 * k) ↔ P (72550 + 186624 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (652949 + 1679616 * k) := hCompare2
    _ ↔ P (435302 + 1119744 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (48367 + 124416 * k) := hCompare1.symm
    _ ↔ P (217655 + 559872 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (24184 + 62208 * k) := hCompare0.symm
    _ ↔ P (128960 + 331776 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm

/-- Every even shallow exit with eight dividing its signed displacement has a certified descent. -/
theorem triplingAgreement_of_shallowEvenBandOfMod4608 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hcompat : TriplingRaisedWeightCompatible W) (hp : ∀ x, P x ↔ P (shortcutStep x))
    {b : ℕ} (hb : b % 4608 = 505) (hprice : 1048576 * b ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  let k := b / 4608
  have hform : b = 505 + 4608 * k := by
    have hd := Nat.mod_add_div b 4608
    rw [hb] at hd
    exact hd.symm
  by_cases h3 : k % 2 = 0
  · have hd := Nat.mod_add_div k 2
    have he : 505 + 9216 * (k / 2) = b := by omega
    have hc := shallowEvenDepthThreeChart hp hcompat (k / 2)
    rw [he] at hc
    exact hc hprice hbelow
  by_cases h4 : k % 4 = 1
  · have hd := Nat.mod_add_div k 4
    have he : 5113 + 18432 * (k / 4) = b := by omega
    have hc := shallowEvenDepthFourChart hp hcompat (k / 4)
    rw [he] at hc
    exact hc hprice hbelow
  by_cases h5 : k % 8 = 3
  · have hd := Nat.mod_add_div k 8
    have he : 14329 + 36864 * (k / 8) = b := by omega
    have hc := shallowEvenDepthFiveChart hp hcompat (k / 8)
    rw [he] at hc
    exact hc hprice hbelow
  have hodd : (k % 8) % 2 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]
    exact h3
  have hnotOne : (k % 8) % 4 ≠ 1 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)]
    exact h4
  have h7 : k % 8 = 7 := by omega
  have hd := Nat.mod_add_div k 8
  have he : 32761 + 36864 * (k / 8) = b := by omega
  have hb' : b % 36864 = 32761 := by
    rw [← he]
    simp
  exact triplingAgreement_of_shallowEvenBand hcompat hp hb' hprice hbelow

#print axioms triplingAgreement_of_shallowEvenBandOfMod4608

end CollatzConjecture
