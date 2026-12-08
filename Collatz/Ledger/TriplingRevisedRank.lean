import Collatz.Ledger.TriplingJointRank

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

/-! The joint weight with two extra dyadic charges for the paired returns. -/

def extendedTriplingWeight : ℕ → ℕ :=
  (fun n : ℕ => (if n % 8192 = 2031 then 1048576 else if n % 16 = 1 then 1048576 else if n % 4782969 = 1 then 1048576 else if n % 4782969 = 4782952 then 1048576 else if n % 1099511627776 = 1099511627759 then 1048576 else if n % 1099511627776 = 1099511627768 then 1048576 else if n % 1099511627776 = 1099511627775 then 1048576 else if n % 1099511627776 = 0 then 1048576 else 1) * n)

abbrev ExtendedTriplingAgreementBelow (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → c % 9 = 1 → extendedTriplingWeight c < extendedTriplingWeight b →
    (P c ↔ P (9 * c - 1))

theorem extendedTriplingWeight_ge (b : ℕ) : b ≤ extendedTriplingWeight b := by
  unfold extendedTriplingWeight
  split_ifs <;> omega

theorem extendedTriplingWeight_eq_joint {b : ℕ}
    (h16 : b % 16 ≠ 1) (h8192 : b % 8192 ≠ 2031) :
    extendedTriplingWeight b = jointTriplingWeight b := by
  simp only [extendedTriplingWeight, jointTriplingWeight, h16, h8192, ite_false]

/-- A rank increase that protects the cheap helpers in the existing charts. -/
def TriplingRaisedWeightCompatible (W : ℕ → ℕ) : Prop :=
  (∀ b, extendedTriplingWeight b ≤ W b) ∧
  (∀ b, W b ≤ 1048576 * b) ∧
  (∀ b, extendedTriplingWeight b = b → (b % 4 ≠ 1 ∨ (3 * b + 1) % 512 = 128) →
    b % 262144 ≠ 194543 → W b ≤ b)

abbrev TriplingAgreementBelowWith (W : ℕ → ℕ) (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → c % 9 = 1 → W c < W b → (P c ↔ P (9 * c - 1))

private theorem extendedTriplingWeight_compatible : TriplingRaisedWeightCompatible extendedTriplingWeight := by
  refine ⟨fun _ => le_rfl, ?_, fun _ he _ _ => he.le⟩
  intro b
  unfold extendedTriplingWeight
  split_ifs <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem jointTriplingZeroChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (4398046511104 + 9895604649984 * k)) :
    P (4398046511104 + 9895604649984 * k) ↔ P (9 * (4398046511104 + 9895604649984 * k) - 1) := by
  have hTargetRank : 1048576 * (4398046511104 + 9895604649984 * k) ≤ extendedTriplingWeight (4398046511104 + 9895604649984 * k) := by
    have hRule0 : (4398046511104 + 9895604649984 * k) % 1099511627776 = 0 := by
      rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
    have hRule1 : (4398046511104 + 9895604649984 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 4398046511104 9895604649984 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (4398046511104 + 9895604649984 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 4398046511104 9895604649984 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (4398046511104 + 9895604649984 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 4398046511104 9895604649984 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule6 : (4398046511104 + 9895604649984 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 4398046511104 9895604649984 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (4398046511104 + 9895604649984 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 4398046511104 9895604649984 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank0 : extendedTriplingWeight (68719476736 + 154618822656 * k) ≤ 1048576 * (68719476736 + 154618822656 * k) := by
    have hRule1 : (68719476736 + 154618822656 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 17179869184 1099511627776 68719476736 154618822656 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (68719476736 + 154618822656 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 17179869184 1099511627776 68719476736 154618822656 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (68719476736 + 154618822656 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 17179869184 1099511627776 68719476736 154618822656 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule6 : (68719476736 + 154618822656 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 68719476736 154618822656 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (68719476736 + 154618822656 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 68719476736 154618822656 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule1, hRule2, hRule3, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (68719476736 + 154618822656 * k) ≤ 1048576 * (68719476736 + 154618822656 * k) := by
    exact hcompat.2.1 _
  have hStrict0 : W (68719476736 + 154618822656 * k) < W (4398046511104 + 9895604649984 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 68719476736 154618822656 4398046511104 9895604649984 1048576 1048576 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (68719476736 + 154618822656 * k) := by omega
  have hMod0 : (68719476736 + 154618822656 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (68719476736 + 154618822656 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 68719476736 154618822656 k (by decide)] at hCompare0
  have hRank2 : extendedTriplingWeight (2594073385365391315 + 5836665117072162816 * k) ≤ 1 * (2594073385365391315 + 5836665117072162816 * k) := by
    have hRule0 : (2594073385365391315 + 5836665117072162816 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 2594073385365391315 5836665117072162816 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (2594073385365391315 + 5836665117072162816 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 2594073385365391315 5836665117072162816 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (2594073385365391315 + 5836665117072162816 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 2594073385365391315 5836665117072162816 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (2594073385365391315 + 5836665117072162816 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 2594073385365391315 5836665117072162816 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (2594073385365391315 + 5836665117072162816 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 81 4782969 2594073385365391315 5836665117072162816 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (2594073385365391315 + 5836665117072162816 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 81 4782969 2594073385365391315 5836665117072162816 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (2594073385365391315 + 5836665117072162816 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 2594073385365391315 5836665117072162816 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (2594073385365391315 + 5836665117072162816 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 2594073385365391315 5836665117072162816 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank2 : W (2594073385365391315 + 5836665117072162816 * k) ≤ 1 * (2594073385365391315 + 5836665117072162816 * k) := by
    have hOld : extendedTriplingWeight (2594073385365391315 + 5836665117072162816 * k) = (2594073385365391315 + 5836665117072162816 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank2) (extendedTriplingWeight_ge _)
    have hFree : (2594073385365391315 + 5836665117072162816 * k) % 4 ≠ 1 ∨ (3 * (2594073385365391315 + 5836665117072162816 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 2594073385365391315 5836665117072162816 k 1 (by decide) (by decide) (by decide))
    have hExit : (2594073385365391315 + 5836665117072162816 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 2594073385365391315 5836665117072162816 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict2 : W (2594073385365391315 + 5836665117072162816 * k) < W (4398046511104 + 9895604649984 * k) :=
    lt_of_le_of_lt hLiftRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 2594073385365391315 5836665117072162816 4398046511104 9895604649984 1 1048576 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos2 : 0 < (2594073385365391315 + 5836665117072162816 * k) := by omega
  have hMod2 : (2594073385365391315 + 5836665117072162816 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (2594073385365391315 + 5836665117072162816 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 2594073385365391315 5836665117072162816 k (by decide)] at hCompare2
  have hRank1 : extendedTriplingWeight (648518346341350408 + 1459166279268040704 * k) ≤ 1 * (648518346341350408 + 1459166279268040704 * k) := by
    have hRule0 : (648518346341350408 + 1459166279268040704 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341350408 1459166279268040704 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (648518346341350408 + 1459166279268040704 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341350408 1459166279268040704 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (648518346341350408 + 1459166279268040704 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341350408 1459166279268040704 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (648518346341350408 + 1459166279268040704 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341350408 1459166279268040704 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (648518346341350408 + 1459166279268040704 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 81 4782969 648518346341350408 1459166279268040704 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (648518346341350408 + 1459166279268040704 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 81 4782969 648518346341350408 1459166279268040704 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (648518346341350408 + 1459166279268040704 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 648518346341350408 1459166279268040704 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (648518346341350408 + 1459166279268040704 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 648518346341350408 1459166279268040704 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (648518346341350408 + 1459166279268040704 * k) ≤ 1 * (648518346341350408 + 1459166279268040704 * k) := by
    have hOld : extendedTriplingWeight (648518346341350408 + 1459166279268040704 * k) = (648518346341350408 + 1459166279268040704 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (648518346341350408 + 1459166279268040704 * k) % 4 ≠ 1 ∨ (3 * (648518346341350408 + 1459166279268040704 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 648518346341350408 1459166279268040704 k 1 (by decide) (by decide) (by decide))
    have hExit : (648518346341350408 + 1459166279268040704 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 648518346341350408 1459166279268040704 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (648518346341350408 + 1459166279268040704 * k) < W (4398046511104 + 9895604649984 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 648518346341350408 1459166279268040704 4398046511104 9895604649984 1 1048576 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos1 : 0 < (648518346341350408 + 1459166279268040704 * k) := by omega
  have hMod1 : (648518346341350408 + 1459166279268040704 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (648518346341350408 + 1459166279268040704 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 648518346341350408 1459166279268040704 k (by decide)] at hCompare1
  have hLeft0 : shortcutStep^[6] (4398046511104 + 9895604649984 * k) = (68719476736 + 154618822656 * k) := by
    exact triplingBudget_affine 6 4398046511104 154618822656 68719476736 154618822656 9895604649984 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[0] (68719476736 + 154618822656 * k) = (68719476736 + 154618822656 * k) := by
    exact triplingBudget_affine 0 68719476736 154618822656 68719476736 154618822656 154618822656 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[14] (618475290623 + 1391569403904 * k) = (180551034077183 + 406239826673664 * k) := by
    exact triplingBudget_affine 14 618475290623 84934656 180551034077183 406239826673664 1391569403904 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[36] (2594073385365391315 + 5836665117072162816 * k) = (180551034077183 + 406239826673664 * k) := by
    exact triplingBudget_affine 36 2594073385365391315 84934656 180551034077183 406239826673664 5836665117072162816 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[50] (23346660468288521834 + 52529986053649465344 * k) = (650717652052223 + 1464114717117504 * k) := by
    exact triplingBudget_affine 50 23346660468288521834 46656 650717652052223 1464114717117504 52529986053649465344 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[48] (5836665117072153671 + 13132496513412366336 * k) = (650717652052223 + 1464114717117504 * k) := by
    exact triplingBudget_affine 48 5836665117072153671 46656 650717652052223 1464114717117504 13132496513412366336 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[21] (648518346341350408 + 1459166279268040704 * k) = (676302730297343 + 1521681143169024 * k) := by
    exact triplingBudget_affine 21 648518346341350408 695784701952 676302730297343 1521681143169024 1459166279268040704 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[7] (39582418599935 + 89060441849856 * k) = (676302730297343 + 1521681143169024 * k) := by
    exact triplingBudget_affine 7 39582418599935 695784701952 676302730297343 1521681143169024 89060441849856 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 4398046511104 9895604649984 k (by decide)]
  calc
    P (4398046511104 + 9895604649984 * k) ↔ P (68719476736 + 154618822656 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (618475290623 + 1391569403904 * k) := hCompare0
    _ ↔ P (2594073385365391315 + 5836665117072162816 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (23346660468288521834 + 52529986053649465344 * k) := hCompare2
    _ ↔ P (5836665117072153671 + 13132496513412366336 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (648518346341350408 + 1459166279268040704 * k) := hCompare1.symm
    _ ↔ P (39582418599935 + 89060441849856 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem jointTriplingMinusEightChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (9895604649976 + 9895604649984 * k)) :
    P (9895604649976 + 9895604649984 * k) ↔ P (9 * (9895604649976 + 9895604649984 * k) - 1) := by
  have hTargetRank : 1048576 * (9895604649976 + 9895604649984 * k) ≤ extendedTriplingWeight (9895604649976 + 9895604649984 * k) := by
    have hRule0 : (9895604649976 + 9895604649984 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 9895604649976 9895604649984 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (9895604649976 + 9895604649984 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 9895604649976 9895604649984 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (9895604649976 + 9895604649984 * k) % 1099511627776 = 1099511627768 := by
      rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
    have hRule3 : (9895604649976 + 9895604649984 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 9895604649976 9895604649984 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule6 : (9895604649976 + 9895604649984 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 9895604649976 9895604649984 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (9895604649976 + 9895604649984 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 9895604649976 9895604649984 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank1 : extendedTriplingWeight (11399736556779733 + 11399736556781568 * k) ≤ 1 * (11399736556779733 + 11399736556781568 * k) := by
    have hRule0 : (11399736556779733 + 11399736556781568 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 11399736556779733 11399736556781568 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (11399736556779733 + 11399736556781568 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 11399736556779733 11399736556781568 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (11399736556779733 + 11399736556781568 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 11399736556779733 11399736556781568 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (11399736556779733 + 11399736556781568 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 11399736556779733 11399736556781568 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (11399736556779733 + 11399736556781568 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 81 4782969 11399736556779733 11399736556781568 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (11399736556779733 + 11399736556781568 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 81 4782969 11399736556779733 11399736556781568 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (11399736556779733 + 11399736556781568 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 11399736556779733 11399736556781568 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (11399736556779733 + 11399736556781568 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 11399736556779733 11399736556781568 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (11399736556779733 + 11399736556781568 * k) ≤ 1 * (11399736556779733 + 11399736556781568 * k) := by
    have hOld : extendedTriplingWeight (11399736556779733 + 11399736556781568 * k) = (11399736556779733 + 11399736556781568 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (11399736556779733 + 11399736556781568 * k) % 4 ≠ 1 ∨ (3 * (11399736556779733 + 11399736556781568 * k) + 1) % 512 = 128 := by
      apply Or.inr
      rw [show 3 * (11399736556779733 + 11399736556781568 * k) + 1 = (34199209670339200 + 34199209670344704 * k) by omega,
        triplingBudget_mod _ _ _ _ (by decide)] <;> decide
    have hExit : (11399736556779733 + 11399736556781568 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 11399736556779733 11399736556781568 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (11399736556779733 + 11399736556781568 * k) < W (9895604649976 + 9895604649984 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 11399736556779733 11399736556781568 9895604649976 9895604649984 1 1048576 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos1 : 0 < (11399736556779733 + 11399736556781568 * k) := by omega
  have hMod1 : (11399736556779733 + 11399736556781568 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (11399736556779733 + 11399736556781568 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 11399736556779733 11399736556781568 k (by decide)] at hCompare1
  have hRank0 : extendedTriplingWeight (75144747810754 + 75144747810816 * k) ≤ 1 * (75144747810754 + 75144747810816 * k) := by
    have hRule0 : (75144747810754 + 75144747810816 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 34359738368 1099511627776 75144747810754 75144747810816 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (75144747810754 + 75144747810816 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 34359738368 1099511627776 75144747810754 75144747810816 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (75144747810754 + 75144747810816 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 34359738368 1099511627776 75144747810754 75144747810816 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (75144747810754 + 75144747810816 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 34359738368 1099511627776 75144747810754 75144747810816 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (75144747810754 + 75144747810816 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 2187 4782969 75144747810754 75144747810816 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (75144747810754 + 75144747810816 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 2187 4782969 75144747810754 75144747810816 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (75144747810754 + 75144747810816 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 75144747810754 75144747810816 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (75144747810754 + 75144747810816 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 75144747810754 75144747810816 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (75144747810754 + 75144747810816 * k) ≤ 1 * (75144747810754 + 75144747810816 * k) := by
    have hOld : extendedTriplingWeight (75144747810754 + 75144747810816 * k) = (75144747810754 + 75144747810816 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (75144747810754 + 75144747810816 * k) % 4 ≠ 1 ∨ (3 * (75144747810754 + 75144747810816 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 75144747810754 75144747810816 k 1 (by decide) (by decide) (by decide))
    have hExit : (75144747810754 + 75144747810816 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 75144747810754 75144747810816 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (75144747810754 + 75144747810816 * k) < W (9895604649976 + 9895604649984 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 75144747810754 75144747810816 9895604649976 9895604649984 1 1048576 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (75144747810754 + 75144747810816 * k) := by omega
  have hMod0 : (75144747810754 + 75144747810816 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (75144747810754 + 75144747810816 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 75144747810754 75144747810816 k (by decide)] at hCompare0
  have hLeft0 : shortcutStep^[7] (9895604649976 + 9895604649984 * k) = (6262062317567 + 6262062317568 * k) := by
    exact triplingBudget_affine 7 9895604649976 77309411328 6262062317567 6262062317568 9895604649984 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[14] (11399736556779733 + 11399736556781568 * k) = (6262062317567 + 6262062317568 * k) := by
    exact triplingBudget_affine 14 11399736556779733 695784701952 6262062317567 6262062317568 11399736556781568 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[33] (102597629011017596 + 102597629011034112 * k) = (6347497291775 + 6347497291776 * k) := by
    exact triplingBudget_affine 33 102597629011017596 11943936 6347497291775 6347497291776 102597629011034112 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[21] (676302730296785 + 676302730297344 * k) = (6347497291775 + 6347497291776 * k) := by
    exact triplingBudget_affine 21 676302730296785 322486272 6347497291775 6347497291776 676302730297344 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[4] (75144747810754 + 75144747810816 * k) = (42268920643550 + 42268920643584 * k) := by
    exact triplingBudget_affine 4 75144747810754 4696546738176 42268920643550 42268920643584 75144747810816 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[9] (89060441849783 + 89060441849856 * k) = (42268920643550 + 42268920643584 * k) := by
    exact triplingBudget_affine 9 89060441849783 173946175488 42268920643550 42268920643584 89060441849856 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 9895604649976 9895604649984 k (by decide)]
  calc
    P (9895604649976 + 9895604649984 * k) ↔ P (11399736556779733 + 11399736556781568 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (102597629011017596 + 102597629011034112 * k) := hCompare1
    _ ↔ P (676302730296785 + 676302730297344 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (75144747810754 + 75144747810816 * k) := hCompare0.symm
    _ ↔ P (89060441849783 + 89060441849856 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem jointTriplingMinusSeventeenChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (9895604649967 + 9895604649984 * k)) :
    P (9895604649967 + 9895604649984 * k) ↔ P (9 * (9895604649967 + 9895604649984 * k) - 1) := by
  have hTargetRank : 1048576 * (9895604649967 + 9895604649984 * k) ≤ extendedTriplingWeight (9895604649967 + 9895604649984 * k) := by
    have hRule0 : (9895604649967 + 9895604649984 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 9895604649967 9895604649984 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (9895604649967 + 9895604649984 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 9895604649967 9895604649984 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (9895604649967 + 9895604649984 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 9895604649967 9895604649984 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (9895604649967 + 9895604649984 * k) % 1099511627776 = 1099511627759 := by
      rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
    have hRule6 : (9895604649967 + 9895604649984 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 9895604649967 9895604649984 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (9895604649967 + 9895604649984 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 9895604649967 9895604649984 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank0 : extendedTriplingWeight (37572373905346 + 37572373905408 * k) ≤ 1 * (37572373905346 + 37572373905408 * k) := by
    have hRule0 : (37572373905346 + 37572373905408 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 17179869184 1099511627776 37572373905346 37572373905408 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (37572373905346 + 37572373905408 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 17179869184 1099511627776 37572373905346 37572373905408 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (37572373905346 + 37572373905408 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 17179869184 1099511627776 37572373905346 37572373905408 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (37572373905346 + 37572373905408 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 17179869184 1099511627776 37572373905346 37572373905408 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (37572373905346 + 37572373905408 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 2187 4782969 37572373905346 37572373905408 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (37572373905346 + 37572373905408 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 2187 4782969 37572373905346 37572373905408 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (37572373905346 + 37572373905408 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 37572373905346 37572373905408 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (37572373905346 + 37572373905408 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 37572373905346 37572373905408 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (37572373905346 + 37572373905408 * k) ≤ 1 * (37572373905346 + 37572373905408 * k) := by
    have hOld : extendedTriplingWeight (37572373905346 + 37572373905408 * k) = (37572373905346 + 37572373905408 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (37572373905346 + 37572373905408 * k) % 4 ≠ 1 ∨ (3 * (37572373905346 + 37572373905408 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 37572373905346 37572373905408 k 1 (by decide) (by decide) (by decide))
    have hExit : (37572373905346 + 37572373905408 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 37572373905346 37572373905408 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (37572373905346 + 37572373905408 * k) < W (9895604649967 + 9895604649984 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 37572373905346 37572373905408 9895604649967 9895604649984 1 1048576 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (37572373905346 + 37572373905408 * k) := by omega
  have hMod0 : (37572373905346 + 37572373905408 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (37572373905346 + 37572373905408 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 37572373905346 37572373905408 k (by decide)] at hCompare0
  have hRank1 : extendedTriplingWeight (729583139634005971 + 729583139634020352 * k) ≤ 1 * (729583139634005971 + 729583139634020352 * k) := by
    have hRule0 : (729583139634005971 + 729583139634020352 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 729583139634005971 729583139634020352 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (729583139634005971 + 729583139634020352 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 729583139634005971 729583139634020352 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (729583139634005971 + 729583139634020352 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 729583139634005971 729583139634020352 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (729583139634005971 + 729583139634020352 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 729583139634005971 729583139634020352 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (729583139634005971 + 729583139634020352 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 81 4782969 729583139634005971 729583139634020352 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (729583139634005971 + 729583139634020352 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 81 4782969 729583139634005971 729583139634020352 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (729583139634005971 + 729583139634020352 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 729583139634005971 729583139634020352 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (729583139634005971 + 729583139634020352 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 729583139634005971 729583139634020352 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (729583139634005971 + 729583139634020352 * k) ≤ 1 * (729583139634005971 + 729583139634020352 * k) := by
    have hOld : extendedTriplingWeight (729583139634005971 + 729583139634020352 * k) = (729583139634005971 + 729583139634020352 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (729583139634005971 + 729583139634020352 * k) % 4 ≠ 1 ∨ (3 * (729583139634005971 + 729583139634020352 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 729583139634005971 729583139634020352 k 1 (by decide) (by decide) (by decide))
    have hExit : (729583139634005971 + 729583139634020352 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 729583139634005971 729583139634020352 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (729583139634005971 + 729583139634020352 * k) < W (9895604649967 + 9895604649984 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 729583139634005971 729583139634020352 9895604649967 9895604649984 1 1048576 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos1 : 0 < (729583139634005971 + 729583139634020352 * k) := by omega
  have hMod1 : (729583139634005971 + 729583139634020352 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (729583139634005971 + 729583139634020352 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 729583139634005971 729583139634020352 k (by decide)] at hCompare1
  have hLeft0 : shortcutStep^[10] (9895604649967 + 9895604649984 * k) = (21134460321758 + 21134460321792 * k) := by
    exact triplingBudget_affine 10 9895604649967 9663676416 21134460321758 21134460321792 9895604649984 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[4] (37572373905346 + 37572373905408 * k) = (21134460321758 + 21134460321792 * k) := by
    exact triplingBudget_affine 4 37572373905346 2348273369088 21134460321758 21134460321792 37572373905408 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[28] (338151365148113 + 338151365148672 * k) = (54226471004351 + 54226471004352 * k) := by
    exact triplingBudget_affine 28 338151365148113 1259712 54226471004351 54226471004352 338151365148672 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[47] (6566248256706053738 + 6566248256706183168 * k) = (54226471004351 + 54226471004352 * k) := by
    exact triplingBudget_affine 47 6566248256706053738 46656 54226471004351 54226471004352 6566248256706183168 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[36] (729583139634005971 + 729583139634020352 * k) = (50779978334207 + 50779978334208 * k) := by
    exact triplingBudget_affine 36 729583139634005971 10616832 50779978334207 50779978334208 729583139634020352 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[23] (89060441849702 + 89060441849856 * k) = (50779978334207 + 50779978334208 * k) := by
    exact triplingBudget_affine 23 89060441849702 10616832 50779978334207 50779978334208 89060441849856 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 9895604649967 9895604649984 k (by decide)]
  calc
    P (9895604649967 + 9895604649984 * k) ↔ P (37572373905346 + 37572373905408 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (338151365148113 + 338151365148672 * k) := hCompare0
    _ ↔ P (6566248256706053738 + 6566248256706183168 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (729583139634005971 + 729583139634020352 * k) := hCompare1.symm
    _ ↔ P (89060441849702 + 89060441849856 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem jointTriplingMinusOneChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (8796093022207 + 9895604649984 * k)) :
    P (8796093022207 + 9895604649984 * k) ↔ P (9 * (8796093022207 + 9895604649984 * k) - 1) := by
  have hTargetRank : 1048576 * (8796093022207 + 9895604649984 * k) ≤ extendedTriplingWeight (8796093022207 + 9895604649984 * k) := by
    have hRule0 : (8796093022207 + 9895604649984 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 8796093022207 9895604649984 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (8796093022207 + 9895604649984 * k) % 1099511627776 = 1099511627775 := by
      rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
    have hRule2 : (8796093022207 + 9895604649984 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 8796093022207 9895604649984 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (8796093022207 + 9895604649984 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 8796093022207 9895604649984 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule6 : (8796093022207 + 9895604649984 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 8796093022207 9895604649984 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (8796093022207 + 9895604649984 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 8796093022207 9895604649984 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank1 : extendedTriplingWeight (182395784908503253 + 205195258022068224 * k) ≤ 1 * (182395784908503253 + 205195258022068224 * k) := by
    have hRule0 : (182395784908503253 + 205195258022068224 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 182395784908503253 205195258022068224 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (182395784908503253 + 205195258022068224 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 182395784908503253 205195258022068224 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (182395784908503253 + 205195258022068224 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 182395784908503253 205195258022068224 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (182395784908503253 + 205195258022068224 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 182395784908503253 205195258022068224 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (182395784908503253 + 205195258022068224 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 729 4782969 182395784908503253 205195258022068224 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (182395784908503253 + 205195258022068224 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 729 4782969 182395784908503253 205195258022068224 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (182395784908503253 + 205195258022068224 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 182395784908503253 205195258022068224 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (182395784908503253 + 205195258022068224 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 182395784908503253 205195258022068224 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (182395784908503253 + 205195258022068224 * k) ≤ 1 * (182395784908503253 + 205195258022068224 * k) := by
    have hOld : extendedTriplingWeight (182395784908503253 + 205195258022068224 * k) = (182395784908503253 + 205195258022068224 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (182395784908503253 + 205195258022068224 * k) % 4 ≠ 1 ∨ (3 * (182395784908503253 + 205195258022068224 * k) + 1) % 512 = 128 := by
      apply Or.inr
      rw [show 3 * (182395784908503253 + 205195258022068224 * k) + 1 = (547187354725509760 + 615585774066204672 * k) by omega,
        triplingBudget_mod _ _ _ _ (by decide)] <;> decide
    have hExit : (182395784908503253 + 205195258022068224 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 182395784908503253 205195258022068224 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (182395784908503253 + 205195258022068224 * k) < W (8796093022207 + 9895604649984 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 182395784908503253 205195258022068224 8796093022207 9895604649984 1 1048576 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos1 : 0 < (182395784908503253 + 205195258022068224 * k) := by omega
  have hMod1 : (182395784908503253 + 205195258022068224 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (182395784908503253 + 205195258022068224 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 182395784908503253 205195258022068224 k (by decide)] at hCompare1
  have hRank0 : extendedTriplingWeight (338151365148646 + 380420285792256 * k) ≤ 1 * (338151365148646 + 380420285792256 * k) := by
    have hRule0 : (338151365148646 + 380420285792256 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 2147483648 1099511627776 338151365148646 380420285792256 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (338151365148646 + 380420285792256 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 2147483648 1099511627776 338151365148646 380420285792256 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (338151365148646 + 380420285792256 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 2147483648 1099511627776 338151365148646 380420285792256 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (338151365148646 + 380420285792256 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 2147483648 1099511627776 338151365148646 380420285792256 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (338151365148646 + 380420285792256 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 177147 4782969 338151365148646 380420285792256 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (338151365148646 + 380420285792256 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 177147 4782969 338151365148646 380420285792256 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (338151365148646 + 380420285792256 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 338151365148646 380420285792256 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (338151365148646 + 380420285792256 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 338151365148646 380420285792256 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (338151365148646 + 380420285792256 * k) ≤ 1 * (338151365148646 + 380420285792256 * k) := by
    have hOld : extendedTriplingWeight (338151365148646 + 380420285792256 * k) = (338151365148646 + 380420285792256 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (338151365148646 + 380420285792256 * k) % 4 ≠ 1 ∨ (3 * (338151365148646 + 380420285792256 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 338151365148646 380420285792256 k 1 (by decide) (by decide) (by decide))
    have hExit : (338151365148646 + 380420285792256 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 338151365148646 380420285792256 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (338151365148646 + 380420285792256 * k) < W (8796093022207 + 9895604649984 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 338151365148646 380420285792256 8796093022207 9895604649984 1 1048576 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (338151365148646 + 380420285792256 * k) := by omega
  have hMod0 : (338151365148646 + 380420285792256 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (338151365148646 + 380420285792256 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 338151365148646 380420285792256 k (by decide)] at hCompare0
  have hLeft0 : shortcutStep^[6] (8796093022207 + 9895604649984 * k) = (100192997081087 + 112717121716224 * k) := by
    exact triplingBudget_affine 6 8796093022207 154618822656 100192997081087 112717121716224 9895604649984 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[14] (182395784908503253 + 205195258022068224 * k) = (100192997081087 + 112717121716224 * k) := by
    exact triplingBudget_affine 14 182395784908503253 12524124635136 100192997081087 112717121716224 205195258022068224 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[33] (1641562064176529276 + 1846757322198614016 * k) = (101559956668415 + 114254951251968 * k) := by
    exact triplingBudget_affine 33 1641562064176529276 214990848 101559956668415 114254951251968 1846757322198614016 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[16] (3043362286337813 + 3423782572130304 * k) = (101559956668415 + 114254951251968 * k) := by
    exact triplingBudget_affine 16 3043362286337813 52242776064 101559956668415 114254951251968 3423782572130304 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[5] (338151365148646 + 380420285792256 * k) = (95105071448057 + 106993205379072 * k) := by
    exact triplingBudget_affine 5 338151365148646 11888133931008 95105071448057 106993205379072 380420285792256 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[14] (79164837199862 + 89060441849856 * k) = (95105071448057 + 106993205379072 * k) := by
    exact triplingBudget_affine 14 79164837199862 5435817984 95105071448057 106993205379072 89060441849856 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 8796093022207 9895604649984 k (by decide)]
  calc
    P (8796093022207 + 9895604649984 * k) ↔ P (182395784908503253 + 205195258022068224 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (1641562064176529276 + 1846757322198614016 * k) := hCompare1
    _ ↔ P (3043362286337813 + 3423782572130304 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (338151365148646 + 380420285792256 * k) := hCompare0.symm
    _ ↔ P (79164837199862 + 89060441849856 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem jointTriplingTernaryOneChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (4782970 + 4782969 * k)) :
    P (4782970 + 4782969 * k) ↔ P (9 * (4782970 + 4782969 * k) - 1) := by
  have hTargetRank : 1048576 * (4782970 + 4782969 * k) ≤ extendedTriplingWeight (4782970 + 4782969 * k) := by
    have hRule4 : (4782970 + 4782969 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 4782969 4782969 4782970 4782969 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (4782970 + 4782969 * k) % 4782969 = 1 := by
      rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
    simp only [extendedTriplingWeight, hRule4, hRule5, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank0 : extendedTriplingWeight (1019216044 + 1019215872 * k) ≤ 1 * (1019216044 + 1019215872 * k) := by
    have hRule0 : (1019216044 + 1019215872 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 4194304 1099511627776 1019216044 1019215872 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (1019216044 + 1019215872 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 4194304 1099511627776 1019216044 1019215872 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (1019216044 + 1019215872 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 4194304 1099511627776 1019216044 1019215872 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (1019216044 + 1019215872 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 4194304 1099511627776 1019216044 1019215872 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (1019216044 + 1019215872 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 243 4782969 1019216044 1019215872 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (1019216044 + 1019215872 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 243 4782969 1019216044 1019215872 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (1019216044 + 1019215872 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 1019216044 1019215872 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (1019216044 + 1019215872 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 1019216044 1019215872 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (1019216044 + 1019215872 * k) ≤ 1 * (1019216044 + 1019215872 * k) := by
    have hOld : extendedTriplingWeight (1019216044 + 1019215872 * k) = (1019216044 + 1019215872 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (1019216044 + 1019215872 * k) % 4 ≠ 1 ∨ (3 * (1019216044 + 1019215872 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 1019216044 1019215872 k 1 (by decide) (by decide) (by decide))
    have hExit : (1019216044 + 1019215872 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 1019216044 1019215872 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (1019216044 + 1019215872 * k) < W (4782970 + 4782969 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 1019216044 1019215872 4782970 4782969 1 1048576 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (1019216044 + 1019215872 * k) := by omega
  have hMod0 : (1019216044 + 1019215872 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (1019216044 + 1019215872 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 1019216044 1019215872 k (by decide)] at hCompare0
  have hLeft0 : shortcutStep^[0] (4782970 + 4782969 * k) = (4782970 + 4782969 * k) := by
    exact triplingBudget_affine 0 4782970 4782969 4782970 4782969 4782969 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[22] (1019216044 + 1019215872 * k) = (4782970 + 4782969 * k) := by
    exact triplingBudget_affine 22 1019216044 243 4782970 4782969 1019215872 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[22] (9172944395 + 9172942848 * k) = (43046729 + 43046721 * k) := by
    exact triplingBudget_affine 22 9172944395 2187 43046729 43046721 9172942848 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[0] (43046729 + 43046721 * k) = (43046729 + 43046721 * k) := by
    exact triplingBudget_affine 0 43046729 43046721 43046729 43046721 43046721 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 4782970 4782969 k (by decide)]
  calc
    P (4782970 + 4782969 * k) ↔ P (1019216044 + 1019215872 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (9172944395 + 9172942848 * k) := hCompare0
    _ ↔ P (43046729 + 43046721 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem jointTriplingTernaryExceptionalChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (768517892965 + 847288609443 * k)) :
    P (768517892965 + 847288609443 * k) ↔ P (9 * (768517892965 + 847288609443 * k) - 1) := by
  have hTargetRank : 1048576 * (768517892965 + 847288609443 * k) ≤ extendedTriplingWeight (768517892965 + 847288609443 * k) := by
    have hRule4 : (768517892965 + 847288609443 * k) % 4782969 = 4782952 := by
      rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
    have hRule5 : (768517892965 + 847288609443 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 4782969 4782969 768517892965 847288609443 k 1
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule4, hRule5, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank0 : extendedTriplingWeight (359836452856 + 396718580736 * k) ≤ 1048576 * (359836452856 + 396718580736 * k) := by
    have hRule0 : (359836452856 + 396718580736 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1024 1099511627776 359836452856 396718580736 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (359836452856 + 396718580736 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1024 1099511627776 359836452856 396718580736 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule3 : (359836452856 + 396718580736 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1024 1099511627776 359836452856 396718580736 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (359836452856 + 396718580736 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 4782969 4782969 359836452856 396718580736 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (359836452856 + 396718580736 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 4782969 4782969 359836452856 396718580736 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (359836452856 + 396718580736 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 359836452856 396718580736 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (359836452856 + 396718580736 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 1024 8192 359836452856 396718580736 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (359836452856 + 396718580736 * k) ≤ 1048576 * (359836452856 + 396718580736 * k) := by
    exact hcompat.2.1 _
  have hStrict0 : W (359836452856 + 396718580736 * k) < W (768517892965 + 847288609443 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 359836452856 396718580736 768517892965 847288609443 1048576 1048576 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (359836452856 + 396718580736 * k) := by omega
  have hMod0 : (359836452856 + 396718580736 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (359836452856 + 396718580736 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 359836452856 396718580736 k (by decide)] at hCompare0
  have hRank3 : extendedTriplingWeight (242342015533228 + 267181325549568 * k) ≤ 1 * (242342015533228 + 267181325549568 * k) := by
    have hRule0 : (242342015533228 + 267181325549568 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 242342015533228 267181325549568 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (242342015533228 + 267181325549568 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 242342015533228 267181325549568 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (242342015533228 + 267181325549568 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 242342015533228 267181325549568 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (242342015533228 + 267181325549568 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 242342015533228 267181325549568 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (242342015533228 + 267181325549568 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 243 4782969 242342015533228 267181325549568 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (242342015533228 + 267181325549568 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 243 4782969 242342015533228 267181325549568 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (242342015533228 + 267181325549568 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 242342015533228 267181325549568 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (242342015533228 + 267181325549568 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 242342015533228 267181325549568 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank3 : W (242342015533228 + 267181325549568 * k) ≤ 1 * (242342015533228 + 267181325549568 * k) := by
    have hOld : extendedTriplingWeight (242342015533228 + 267181325549568 * k) = (242342015533228 + 267181325549568 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank3) (extendedTriplingWeight_ge _)
    have hFree : (242342015533228 + 267181325549568 * k) % 4 ≠ 1 ∨ (3 * (242342015533228 + 267181325549568 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 242342015533228 267181325549568 k 1 (by decide) (by decide) (by decide))
    have hExit : (242342015533228 + 267181325549568 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 242342015533228 267181325549568 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict3 : W (242342015533228 + 267181325549568 * k) < W (768517892965 + 847288609443 * k) :=
    lt_of_le_of_lt hLiftRank3 (lt_of_lt_of_le
      (triplingBudget_scaledLt 242342015533228 267181325549568 768517892965 847288609443 1 1048576 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos3 : 0 < (242342015533228 + 267181325549568 * k) := by omega
  have hMod3 : (242342015533228 + 267181325549568 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare3 := hbelow (242342015533228 + 267181325549568 * k) hPos3 hMod3 hStrict3
  rw [triplingBudget_Q 242342015533228 267181325549568 k (by decide)] at hCompare3
  have hRank2 : extendedTriplingWeight (6823565328232 + 7522959753216 * k) ≤ 1 * (6823565328232 + 7522959753216 * k) := by
    have hRule0 : (6823565328232 + 7522959753216 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 524288 1099511627776 6823565328232 7522959753216 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (6823565328232 + 7522959753216 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 524288 1099511627776 6823565328232 7522959753216 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (6823565328232 + 7522959753216 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 524288 1099511627776 6823565328232 7522959753216 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (6823565328232 + 7522959753216 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 524288 1099511627776 6823565328232 7522959753216 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (6823565328232 + 7522959753216 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 4782969 4782969 6823565328232 7522959753216 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (6823565328232 + 7522959753216 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 4782969 4782969 6823565328232 7522959753216 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (6823565328232 + 7522959753216 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 6823565328232 7522959753216 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (6823565328232 + 7522959753216 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 6823565328232 7522959753216 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank2 : W (6823565328232 + 7522959753216 * k) ≤ 1 * (6823565328232 + 7522959753216 * k) := by
    have hOld : extendedTriplingWeight (6823565328232 + 7522959753216 * k) = (6823565328232 + 7522959753216 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank2) (extendedTriplingWeight_ge _)
    have hFree : (6823565328232 + 7522959753216 * k) % 4 ≠ 1 ∨ (3 * (6823565328232 + 7522959753216 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 6823565328232 7522959753216 k 1 (by decide) (by decide) (by decide))
    have hExit : (6823565328232 + 7522959753216 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 6823565328232 7522959753216 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict2 : W (6823565328232 + 7522959753216 * k) < W (768517892965 + 847288609443 * k) :=
    lt_of_le_of_lt hLiftRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 6823565328232 7522959753216 768517892965 847288609443 1 1048576 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos2 : 0 < (6823565328232 + 7522959753216 * k) := by omega
  have hMod2 : (6823565328232 + 7522959753216 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (6823565328232 + 7522959753216 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 6823565328232 7522959753216 k (by decide)] at hCompare2
  have hLeft0 : shortcutStep^[0] (768517892965 + 847288609443 * k) = (768517892965 + 847288609443 * k) := by
    exact triplingBudget_affine 0 768517892965 847288609443 768517892965 847288609443 847288609443 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[10] (3238528075703 + 3570467226624 * k) = (768517892965 + 847288609443 * k) := by
    exact triplingBudget_affine 10 3238528075703 3486784401 768517892965 847288609443 3570467226624 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[0] (359836452856 + 396718580736 * k) = (359836452856 + 396718580736 * k) := by
    exact triplingBudget_affine 0 359836452856 396718580736 359836452856 396718580736 396718580736 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[8] (10235347992341 + 11284439629824 * k) = (359836452856 + 396718580736 * k) := by
    exact triplingBudget_affine 8 10235347992341 44079842304 359836452856 396718580736 11284439629824 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft3 : shortcutStep^[0] (10235347992341 + 11284439629824 * k) = (10235347992341 + 11284439629824 * k) := by
    exact triplingBudget_affine 0 10235347992341 11284439629824 10235347992341 11284439629824 11284439629824 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight3 : shortcutStep^[22] (2181078139799051 + 2404631929946112 * k) = (10235347992341 + 11284439629824 * k) := by
    exact triplingBudget_affine 22 2181078139799051 573308928 10235347992341 11284439629824 2404631929946112 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft5 : shortcutStep^[22] (242342015533228 + 267181325549568 * k) = (1137260888038 + 1253826625536 * k) := by
    exact triplingBudget_affine 22 242342015533228 63700992 1137260888038 1253826625536 267181325549568 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight5 : shortcutStep^[0] (1137260888038 + 1253826625536 * k) = (1137260888038 + 1253826625536 * k) := by
    exact triplingBudget_affine 0 1137260888038 1253826625536 1137260888038 1253826625536 1253826625536 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[2] (1137260888038 + 1253826625536 * k) = (852945666029 + 940369969152 * k) := by
    exact triplingBudget_affine 2 1137260888038 313456656384 852945666029 940369969152 1253826625536 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[3] (6823565328232 + 7522959753216 * k) = (852945666029 + 940369969152 * k) := by
    exact triplingBudget_affine 3 6823565328232 940369969152 852945666029 940369969152 7522959753216 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft8 : shortcutStep^[19] (61412087954087 + 67706637778944 * k) = (6916661036684 + 7625597484987 * k) := by
    exact triplingBudget_affine 19 61412087954087 129140163 6916661036684 7625597484987 67706637778944 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight8 : shortcutStep^[0] (6916661036684 + 7625597484987 * k) = (6916661036684 + 7625597484987 * k) := by
    exact triplingBudget_affine 0 6916661036684 7625597484987 6916661036684 7625597484987 7625597484987 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 768517892965 847288609443 k (by decide)]
  calc
    P (768517892965 + 847288609443 * k) ↔ P (3238528075703 + 3570467226624 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (359836452856 + 396718580736 * k) := hCompare0.symm
    _ ↔ P (10235347992341 + 11284439629824 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (2181078139799051 + 2404631929946112 * k) := (triplingBudget_label hp hLeft3).trans (triplingBudget_label hp hRight3).symm
    _ ↔ P (242342015533228 + 267181325549568 * k) := hCompare3.symm
    _ ↔ P (1137260888038 + 1253826625536 * k) := (triplingBudget_label hp hLeft5).trans (triplingBudget_label hp hRight5).symm
    _ ↔ P (6823565328232 + 7522959753216 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm
    _ ↔ P (61412087954087 + 67706637778944 * k) := hCompare2
    _ ↔ P (6916661036684 + 7625597484987 * k) := (triplingBudget_label hp hLeft8).trans (triplingBudget_label hp hRight8).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem jointTriplingTernaryRegularChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ) (hv : (7077862 + 7077888 * k) % 4782969 ≠ 1)
    (hbelow : TriplingAgreementBelowWith W P (4782952 + 4782969 * k)) :
    P (4782952 + 4782969 * k) ↔ P (9 * (4782952 + 4782969 * k) - 1) := by
  have hTargetRank : 1048576 * (4782952 + 4782969 * k) ≤ extendedTriplingWeight (4782952 + 4782969 * k) := by
    have hRule4 : (4782952 + 4782969 * k) % 4782969 = 4782952 := by
      rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
    simp only [extendedTriplingWeight, hRule4, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank0 : extendedTriplingWeight (2239480 + 2239488 * k) ≤ 1048576 * (2239480 + 2239488 * k) := by
    have hRule0 : (2239480 + 2239488 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1024 1099511627776 2239480 2239488 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (2239480 + 2239488 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1024 1099511627776 2239480 2239488 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule3 : (2239480 + 2239488 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1024 1099511627776 2239480 2239488 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (2239480 + 2239488 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 2187 4782969 2239480 2239488 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (2239480 + 2239488 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 2239480 2239488 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (2239480 + 2239488 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 1024 8192 2239480 2239488 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule3, hRule4, hRule5, hRule6, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (2239480 + 2239488 * k) ≤ 1048576 * (2239480 + 2239488 * k) := by
    exact hcompat.2.1 _
  have hStrict0 : W (2239480 + 2239488 * k) < W (4782952 + 4782969 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 2239480 2239488 4782952 4782969 1048576 1048576 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (2239480 + 2239488 * k) := by omega
  have hMod0 : (2239480 + 2239488 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (2239480 + 2239488 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 2239480 2239488 k (by decide)] at hCompare0
  have hRank1 : extendedTriplingWeight (7077862 + 7077888 * k) ≤ 1 * (7077862 + 7077888 * k) := by
    have hRule0 : (7077862 + 7077888 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 262144 1099511627776 7077862 7077888 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (7077862 + 7077888 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 262144 1099511627776 7077862 7077888 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (7077862 + 7077888 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 262144 1099511627776 7077862 7077888 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (7077862 + 7077888 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 262144 1099511627776 7077862 7077888 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (7077862 + 7077888 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 27 4782969 7077862 7077888 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (7077862 + 7077888 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 7077862 7077888 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (7077862 + 7077888 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 7077862 7077888 k 2031
        (by decide) (by decide) (by decide)
    have hRegularOne := hv
    simp only [extendedTriplingWeight, hRegularOne, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (7077862 + 7077888 * k) ≤ 1 * (7077862 + 7077888 * k) := by
    have hOld : extendedTriplingWeight (7077862 + 7077888 * k) = (7077862 + 7077888 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (7077862 + 7077888 * k) % 4 ≠ 1 ∨ (3 * (7077862 + 7077888 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 7077862 7077888 k 1 (by decide) (by decide) (by decide))
    have hExit : (7077862 + 7077888 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 7077862 7077888 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (7077862 + 7077888 * k) < W (4782952 + 4782969 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 7077862 7077888 4782952 4782969 1 1048576 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos1 : 0 < (7077862 + 7077888 * k) := by omega
  have hMod1 : (7077862 + 7077888 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (7077862 + 7077888 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 7077862 7077888 k (by decide)] at hCompare1
  have hRank2 : extendedTriplingWeight (42467176 + 42467328 * k) ≤ 1 * (42467176 + 42467328 * k) := by
    have hRule0 : (42467176 + 42467328 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 524288 1099511627776 42467176 42467328 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (42467176 + 42467328 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 524288 1099511627776 42467176 42467328 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (42467176 + 42467328 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 524288 1099511627776 42467176 42467328 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (42467176 + 42467328 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 524288 1099511627776 42467176 42467328 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (42467176 + 42467328 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 81 4782969 42467176 42467328 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (42467176 + 42467328 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 42467176 42467328 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (42467176 + 42467328 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 42467176 42467328 k 2031
        (by decide) (by decide) (by decide)
    have hRegularOne : (42467176 + 42467328 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 81 4782969 42467176 42467328 k 1
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRegularOne, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank2 : W (42467176 + 42467328 * k) ≤ 1 * (42467176 + 42467328 * k) := by
    have hOld : extendedTriplingWeight (42467176 + 42467328 * k) = (42467176 + 42467328 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank2) (extendedTriplingWeight_ge _)
    have hFree : (42467176 + 42467328 * k) % 4 ≠ 1 ∨ (3 * (42467176 + 42467328 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 42467176 42467328 k 1 (by decide) (by decide) (by decide))
    have hExit : (42467176 + 42467328 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 42467176 42467328 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict2 : W (42467176 + 42467328 * k) < W (4782952 + 4782969 * k) :=
    lt_of_le_of_lt hLiftRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 42467176 42467328 4782952 4782969 1 1048576 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos2 : 0 < (42467176 + 42467328 * k) := by omega
  have hMod2 : (42467176 + 42467328 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (42467176 + 42467328 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 42467176 42467328 k (by decide)] at hCompare2
  have hLeft0 : shortcutStep^[0] (4782952 + 4782969 * k) = (4782952 + 4782969 * k) := by
    exact triplingBudget_affine 0 4782952 4782969 4782952 4782969 4782969 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[10] (20155319 + 20155392 * k) = (4782952 + 4782969 * k) := by
    exact triplingBudget_affine 10 20155319 19683 4782952 4782969 20155392 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[0] (2239480 + 2239488 * k) = (2239480 + 2239488 * k) := by
    exact triplingBudget_affine 0 2239480 2239488 2239480 2239488 2239488 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[8] (63700757 + 63700992 * k) = (2239480 + 2239488 * k) := by
    exact triplingBudget_affine 8 63700757 248832 2239480 2239488 63700992 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[2] (7077862 + 7077888 * k) = (5308397 + 5308416 * k) := by
    exact triplingBudget_affine 2 7077862 1769472 5308397 5308416 7077888 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[3] (42467176 + 42467328 * k) = (5308397 + 5308416 * k) := by
    exact triplingBudget_affine 3 42467176 5308416 5308397 5308416 42467328 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[19] (382204583 + 382205952 * k) = (43046567 + 43046721 * k) := by
    exact triplingBudget_affine 19 382204583 729 43046567 43046721 382205952 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[0] (43046567 + 43046721 * k) = (43046567 + 43046721 * k) := by
    exact triplingBudget_affine 0 43046567 43046721 43046567 43046721 43046721 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 4782952 4782969 k (by decide)]
  calc
    P (4782952 + 4782969 * k) ↔ P (20155319 + 20155392 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (2239480 + 2239488 * k) := hCompare0.symm
    _ ↔ P (63700757 + 63700992 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (7077862 + 7077888 * k) := hCompare1.symm
    _ ↔ P (42467176 + 42467328 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (382204583 + 382205952 * k) := hCompare2
    _ ↔ P (43046567 + 43046721 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem jointTriplingReserveMinus1835 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (648518346341349589 + 648518346341351424 * k)) :
    P (648518346341349589 + 648518346341351424 * k) ↔ P (9 * (648518346341349589 + 648518346341351424 * k) - 1) := by
  have hTargetRank : 1 * (648518346341349589 + 648518346341351424 * k) ≤ extendedTriplingWeight (648518346341349589 + 648518346341351424 * k) := by
    have hRule0 : (648518346341349589 + 648518346341351424 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341349589 648518346341351424 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (648518346341349589 + 648518346341351424 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341349589 648518346341351424 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (648518346341349589 + 648518346341351424 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341349589 648518346341351424 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (648518346341349589 + 648518346341351424 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341349589 648518346341351424 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule6 : (648518346341349589 + 648518346341351424 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 648518346341349589 648518346341351424 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (648518346341349589 + 648518346341351424 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 648518346341349589 648518346341351424 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank0 : extendedTriplingWeight (45598946227126246 + 45598946227126272 * k) ≤ 1 * (45598946227126246 + 45598946227126272 * k) := by
    have hRule0 : (45598946227126246 + 45598946227126272 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 45598946227126246 45598946227126272 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (45598946227126246 + 45598946227126272 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 45598946227126246 45598946227126272 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (45598946227126246 + 45598946227126272 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 45598946227126246 45598946227126272 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (45598946227126246 + 45598946227126272 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 45598946227126246 45598946227126272 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (45598946227126246 + 45598946227126272 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 81 4782969 45598946227126246 45598946227126272 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (45598946227126246 + 45598946227126272 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 81 4782969 45598946227126246 45598946227126272 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (45598946227126246 + 45598946227126272 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 45598946227126246 45598946227126272 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (45598946227126246 + 45598946227126272 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 45598946227126246 45598946227126272 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (45598946227126246 + 45598946227126272 * k) ≤ 1 * (45598946227126246 + 45598946227126272 * k) := by
    have hOld : extendedTriplingWeight (45598946227126246 + 45598946227126272 * k) = (45598946227126246 + 45598946227126272 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (45598946227126246 + 45598946227126272 * k) % 4 ≠ 1 ∨ (3 * (45598946227126246 + 45598946227126272 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 45598946227126246 45598946227126272 k 1 (by decide) (by decide) (by decide))
    have hExit : (45598946227126246 + 45598946227126272 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 45598946227126246 45598946227126272 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (45598946227126246 + 45598946227126272 * k) < W (648518346341349589 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 45598946227126246 45598946227126272 648518346341349589 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (45598946227126246 + 45598946227126272 * k) := by omega
  have hMod0 : (45598946227126246 + 45598946227126272 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (45598946227126246 + 45598946227126272 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 45598946227126246 45598946227126272 k (by decide)] at hCompare0
  have hRank1 : extendedTriplingWeight (51298814505517030 + 51298814505517056 * k) ≤ 1 * (51298814505517030 + 51298814505517056 * k) := by
    have hRule0 : (51298814505517030 + 51298814505517056 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 51298814505517030 51298814505517056 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (51298814505517030 + 51298814505517056 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 51298814505517030 51298814505517056 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (51298814505517030 + 51298814505517056 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 51298814505517030 51298814505517056 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (51298814505517030 + 51298814505517056 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 51298814505517030 51298814505517056 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (51298814505517030 + 51298814505517056 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 729 4782969 51298814505517030 51298814505517056 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (51298814505517030 + 51298814505517056 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 729 4782969 51298814505517030 51298814505517056 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (51298814505517030 + 51298814505517056 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 51298814505517030 51298814505517056 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (51298814505517030 + 51298814505517056 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 51298814505517030 51298814505517056 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (51298814505517030 + 51298814505517056 * k) ≤ 1 * (51298814505517030 + 51298814505517056 * k) := by
    have hOld : extendedTriplingWeight (51298814505517030 + 51298814505517056 * k) = (51298814505517030 + 51298814505517056 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (51298814505517030 + 51298814505517056 * k) % 4 ≠ 1 ∨ (3 * (51298814505517030 + 51298814505517056 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 51298814505517030 51298814505517056 k 1 (by decide) (by decide) (by decide))
    have hExit : (51298814505517030 + 51298814505517056 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 51298814505517030 51298814505517056 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (51298814505517030 + 51298814505517056 * k) < W (648518346341349589 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 51298814505517030 51298814505517056 648518346341349589 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos1 : 0 < (51298814505517030 + 51298814505517056 * k) := by omega
  have hMod1 : (51298814505517030 + 51298814505517056 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (51298814505517030 + 51298814505517056 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 51298814505517030 51298814505517056 k (by decide)] at hCompare1
  have hRank2 : extendedTriplingWeight (22799473113563110 + 22799473113563136 * k) ≤ 1 * (22799473113563110 + 22799473113563136 * k) := by
    have hRule0 : (22799473113563110 + 22799473113563136 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 22799473113563110 22799473113563136 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (22799473113563110 + 22799473113563136 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 22799473113563110 22799473113563136 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (22799473113563110 + 22799473113563136 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 22799473113563110 22799473113563136 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (22799473113563110 + 22799473113563136 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 22799473113563110 22799473113563136 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (22799473113563110 + 22799473113563136 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 81 4782969 22799473113563110 22799473113563136 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (22799473113563110 + 22799473113563136 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 81 4782969 22799473113563110 22799473113563136 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (22799473113563110 + 22799473113563136 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 22799473113563110 22799473113563136 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (22799473113563110 + 22799473113563136 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 22799473113563110 22799473113563136 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank2 : W (22799473113563110 + 22799473113563136 * k) ≤ 1 * (22799473113563110 + 22799473113563136 * k) := by
    have hOld : extendedTriplingWeight (22799473113563110 + 22799473113563136 * k) = (22799473113563110 + 22799473113563136 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank2) (extendedTriplingWeight_ge _)
    have hFree : (22799473113563110 + 22799473113563136 * k) % 4 ≠ 1 ∨ (3 * (22799473113563110 + 22799473113563136 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 22799473113563110 22799473113563136 k 1 (by decide) (by decide) (by decide))
    have hExit : (22799473113563110 + 22799473113563136 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 22799473113563110 22799473113563136 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict2 : W (22799473113563110 + 22799473113563136 * k) < W (648518346341349589 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 22799473113563110 22799473113563136 648518346341349589 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos2 : 0 < (22799473113563110 + 22799473113563136 * k) := by omega
  have hMod2 : (22799473113563110 + 22799473113563136 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (22799473113563110 + 22799473113563136 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 22799473113563110 22799473113563136 k (by decide)] at hCompare2
  have hRank3 : extendedTriplingWeight (25649407252758502 + 25649407252758528 * k) ≤ 1 * (25649407252758502 + 25649407252758528 * k) := by
    have hRule0 : (25649407252758502 + 25649407252758528 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 25649407252758502 25649407252758528 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (25649407252758502 + 25649407252758528 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 25649407252758502 25649407252758528 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (25649407252758502 + 25649407252758528 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 25649407252758502 25649407252758528 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (25649407252758502 + 25649407252758528 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 25649407252758502 25649407252758528 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (25649407252758502 + 25649407252758528 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 729 4782969 25649407252758502 25649407252758528 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (25649407252758502 + 25649407252758528 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 729 4782969 25649407252758502 25649407252758528 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (25649407252758502 + 25649407252758528 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 25649407252758502 25649407252758528 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (25649407252758502 + 25649407252758528 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 25649407252758502 25649407252758528 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank3 : W (25649407252758502 + 25649407252758528 * k) ≤ 1 * (25649407252758502 + 25649407252758528 * k) := by
    have hOld : extendedTriplingWeight (25649407252758502 + 25649407252758528 * k) = (25649407252758502 + 25649407252758528 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank3) (extendedTriplingWeight_ge _)
    have hFree : (25649407252758502 + 25649407252758528 * k) % 4 ≠ 1 ∨ (3 * (25649407252758502 + 25649407252758528 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 25649407252758502 25649407252758528 k 1 (by decide) (by decide) (by decide))
    have hExit : (25649407252758502 + 25649407252758528 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 25649407252758502 25649407252758528 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict3 : W (25649407252758502 + 25649407252758528 * k) < W (648518346341349589 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank3 (lt_of_lt_of_le
      (triplingBudget_scaledLt 25649407252758502 25649407252758528 648518346341349589 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos3 : 0 < (25649407252758502 + 25649407252758528 * k) := by omega
  have hMod3 : (25649407252758502 + 25649407252758528 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare3 := hbelow (25649407252758502 + 25649407252758528 * k) hPos3 hMod3 hStrict3
  rw [triplingBudget_Q 25649407252758502 25649407252758528 k (by decide)] at hCompare3
  have hRank4 : extendedTriplingWeight (11399736556781542 + 11399736556781568 * k) ≤ 1 * (11399736556781542 + 11399736556781568 * k) := by
    have hRule0 : (11399736556781542 + 11399736556781568 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 11399736556781542 11399736556781568 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (11399736556781542 + 11399736556781568 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 11399736556781542 11399736556781568 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (11399736556781542 + 11399736556781568 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 11399736556781542 11399736556781568 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (11399736556781542 + 11399736556781568 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 11399736556781542 11399736556781568 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (11399736556781542 + 11399736556781568 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 81 4782969 11399736556781542 11399736556781568 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (11399736556781542 + 11399736556781568 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 81 4782969 11399736556781542 11399736556781568 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (11399736556781542 + 11399736556781568 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 11399736556781542 11399736556781568 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (11399736556781542 + 11399736556781568 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 11399736556781542 11399736556781568 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank4 : W (11399736556781542 + 11399736556781568 * k) ≤ 1 * (11399736556781542 + 11399736556781568 * k) := by
    have hOld : extendedTriplingWeight (11399736556781542 + 11399736556781568 * k) = (11399736556781542 + 11399736556781568 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank4) (extendedTriplingWeight_ge _)
    have hFree : (11399736556781542 + 11399736556781568 * k) % 4 ≠ 1 ∨ (3 * (11399736556781542 + 11399736556781568 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 11399736556781542 11399736556781568 k 1 (by decide) (by decide) (by decide))
    have hExit : (11399736556781542 + 11399736556781568 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 11399736556781542 11399736556781568 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict4 : W (11399736556781542 + 11399736556781568 * k) < W (648518346341349589 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank4 (lt_of_lt_of_le
      (triplingBudget_scaledLt 11399736556781542 11399736556781568 648518346341349589 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos4 : 0 < (11399736556781542 + 11399736556781568 * k) := by omega
  have hMod4 : (11399736556781542 + 11399736556781568 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare4 := hbelow (11399736556781542 + 11399736556781568 * k) hPos4 hMod4 hStrict4
  rw [triplingBudget_Q 11399736556781542 11399736556781568 k (by decide)] at hCompare4
  have hRank5 : extendedTriplingWeight (20542695432781798 + 20542695432781824 * k) ≤ 1 * (20542695432781798 + 20542695432781824 * k) := by
    have hRule0 : (20542695432781798 + 20542695432781824 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 4294967296 1099511627776 20542695432781798 20542695432781824 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (20542695432781798 + 20542695432781824 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 4294967296 1099511627776 20542695432781798 20542695432781824 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (20542695432781798 + 20542695432781824 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 4294967296 1099511627776 20542695432781798 20542695432781824 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (20542695432781798 + 20542695432781824 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 4294967296 1099511627776 20542695432781798 20542695432781824 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (20542695432781798 + 20542695432781824 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 4782969 4782969 20542695432781798 20542695432781824 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (20542695432781798 + 20542695432781824 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 4782969 4782969 20542695432781798 20542695432781824 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (20542695432781798 + 20542695432781824 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 20542695432781798 20542695432781824 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (20542695432781798 + 20542695432781824 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 20542695432781798 20542695432781824 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank5 : W (20542695432781798 + 20542695432781824 * k) ≤ 1 * (20542695432781798 + 20542695432781824 * k) := by
    have hOld : extendedTriplingWeight (20542695432781798 + 20542695432781824 * k) = (20542695432781798 + 20542695432781824 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank5) (extendedTriplingWeight_ge _)
    have hFree : (20542695432781798 + 20542695432781824 * k) % 4 ≠ 1 ∨ (3 * (20542695432781798 + 20542695432781824 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 20542695432781798 20542695432781824 k 1 (by decide) (by decide) (by decide))
    have hExit : (20542695432781798 + 20542695432781824 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 20542695432781798 20542695432781824 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict5 : W (20542695432781798 + 20542695432781824 * k) < W (648518346341349589 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank5 (lt_of_lt_of_le
      (triplingBudget_scaledLt 20542695432781798 20542695432781824 648518346341349589 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos5 : 0 < (20542695432781798 + 20542695432781824 * k) := by omega
  have hMod5 : (20542695432781798 + 20542695432781824 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare5 := hbelow (20542695432781798 + 20542695432781824 * k) hPos5 hMod5 hStrict5
  rw [triplingBudget_Q 20542695432781798 20542695432781824 k (by decide)] at hCompare5
  have hLeft0 : shortcutStep^[18] (648518346341349589 + 648518346341351424 * k) = (1803473947459583 + 1803473947459584 * k) := by
    exact triplingBudget_affine 18 648518346341349589 2473901162496 1803473947459583 1803473947459584 648518346341351424 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[11] (410390516044136213 + 410390516044136448 * k) = (1803473947459583 + 1803473947459584 * k) := by
    exact triplingBudget_affine 11 410390516044136213 200385994162176 1803473947459583 1803473947459584 410390516044136448 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[8] (45598946227126246 + 45598946227126272 * k) = (14427791579676665 + 14427791579676672 * k) := by
    exact triplingBudget_affine 8 45598946227126246 178120883699712 14427791579676665 14427791579676672 45598946227126272 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[5] (51298814505517030 + 51298814505517056 * k) = (14427791579676665 + 14427791579676672 * k) := by
    exact triplingBudget_affine 5 51298814505517030 1603087953297408 14427791579676665 14427791579676672 51298814505517056 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[11] (461689330549653269 + 461689330549653504 * k) = (2028908190892031 + 2028908190892032 * k) := by
    exact triplingBudget_affine 11 461689330549653269 225434243432448 2028908190892031 2028908190892032 461689330549653504 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[13] (205195258022067989 + 205195258022068224 * k) = (2028908190892031 + 2028908190892032 * k) := by
    exact triplingBudget_affine 13 205195258022067989 25048249270272 2028908190892031 2028908190892032 205195258022068224 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[8] (22799473113563110 + 22799473113563136 * k) = (7213895789838329 + 7213895789838336 * k) := by
    exact triplingBudget_affine 8 22799473113563110 89060441849856 7213895789838329 7213895789838336 22799473113563136 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[5] (25649407252758502 + 25649407252758528 * k) = (7213895789838329 + 7213895789838336 * k) := by
    exact triplingBudget_affine 5 25649407252758502 801543976648704 7213895789838329 7213895789838336 25649407252758528 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft8 : shortcutStep^[11] (230844665274826517 + 230844665274826752 * k) = (1014454095446015 + 1014454095446016 * k) := by
    exact triplingBudget_affine 11 230844665274826517 112717121716224 1014454095446015 1014454095446016 230844665274826752 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight8 : shortcutStep^[13] (102597629011033877 + 102597629011034112 * k) = (1014454095446015 + 1014454095446016 * k) := by
    exact triplingBudget_affine 13 102597629011033877 12524124635136 1014454095446015 1014454095446016 102597629011034112 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft10 : shortcutStep^[20] (11399736556781542 + 11399736556781568 * k) = (5777633090469881 + 5777633090469888 * k) := by
    exact triplingBudget_affine 20 11399736556781542 10871635968 5777633090469881 5777633090469888 11399736556781568 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight10 : shortcutStep^[5] (20542695432781798 + 20542695432781824 * k) = (5777633090469881 + 5777633090469888 * k) := by
    exact triplingBudget_affine 5 20542695432781798 641959232274432 5777633090469881 5777633090469888 20542695432781824 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft12 : shortcutStep^[11] (184884258895036181 + 184884258895036416 * k) = (812479653347327 + 812479653347328 * k) := by
    exact triplingBudget_affine 11 184884258895036181 90275517038592 812479653347327 812479653347328 184884258895036416 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight12 : shortcutStep^[35] (5836665117072146300 + 5836665117072162816 * k) = (812479653347327 + 812479653347328 * k) := by
    exact triplingBudget_affine 35 5836665117072146300 169869312 812479653347327 812479653347328 5836665117072162816 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 648518346341349589 648518346341351424 k (by decide)]
  calc
    P (648518346341349589 + 648518346341351424 * k) ↔ P (410390516044136213 + 410390516044136448 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (45598946227126246 + 45598946227126272 * k) := hCompare0.symm
    _ ↔ P (51298814505517030 + 51298814505517056 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (461689330549653269 + 461689330549653504 * k) := hCompare1
    _ ↔ P (205195258022067989 + 205195258022068224 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (22799473113563110 + 22799473113563136 * k) := hCompare2.symm
    _ ↔ P (25649407252758502 + 25649407252758528 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm
    _ ↔ P (230844665274826517 + 230844665274826752 * k) := hCompare3
    _ ↔ P (102597629011033877 + 102597629011034112 * k) := (triplingBudget_label hp hLeft8).trans (triplingBudget_label hp hRight8).symm
    _ ↔ P (11399736556781542 + 11399736556781568 * k) := hCompare4.symm
    _ ↔ P (20542695432781798 + 20542695432781824 * k) := (triplingBudget_label hp hLeft10).trans (triplingBudget_label hp hRight10).symm
    _ ↔ P (184884258895036181 + 184884258895036416 * k) := hCompare5
    _ ↔ P (5836665117072146300 + 5836665117072162816 * k) := (triplingBudget_label hp hLeft12).trans (triplingBudget_label hp hRight12).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem jointTriplingReserveMinus1016 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (648518346341350408 + 648518346341351424 * k)) :
    P (648518346341350408 + 648518346341351424 * k) ↔ P (9 * (648518346341350408 + 648518346341351424 * k) - 1) := by
  have hTargetRank : 1 * (648518346341350408 + 648518346341351424 * k) ≤ extendedTriplingWeight (648518346341350408 + 648518346341351424 * k) := by
    have hRule0 : (648518346341350408 + 648518346341351424 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341350408 648518346341351424 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (648518346341350408 + 648518346341351424 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341350408 648518346341351424 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (648518346341350408 + 648518346341351424 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341350408 648518346341351424 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (648518346341350408 + 648518346341351424 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341350408 648518346341351424 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule6 : (648518346341350408 + 648518346341351424 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 648518346341350408 648518346341351424 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (648518346341350408 + 648518346341351424 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 648518346341350408 648518346341351424 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank0 : extendedTriplingWeight (11399736556781542 + 11399736556781568 * k) ≤ 1 * (11399736556781542 + 11399736556781568 * k) := by
    have hRule0 : (11399736556781542 + 11399736556781568 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 11399736556781542 11399736556781568 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (11399736556781542 + 11399736556781568 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 11399736556781542 11399736556781568 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (11399736556781542 + 11399736556781568 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 11399736556781542 11399736556781568 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (11399736556781542 + 11399736556781568 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 11399736556781542 11399736556781568 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (11399736556781542 + 11399736556781568 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 81 4782969 11399736556781542 11399736556781568 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (11399736556781542 + 11399736556781568 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 81 4782969 11399736556781542 11399736556781568 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (11399736556781542 + 11399736556781568 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 11399736556781542 11399736556781568 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (11399736556781542 + 11399736556781568 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 11399736556781542 11399736556781568 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (11399736556781542 + 11399736556781568 * k) ≤ 1 * (11399736556781542 + 11399736556781568 * k) := by
    have hOld : extendedTriplingWeight (11399736556781542 + 11399736556781568 * k) = (11399736556781542 + 11399736556781568 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (11399736556781542 + 11399736556781568 * k) % 4 ≠ 1 ∨ (3 * (11399736556781542 + 11399736556781568 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 11399736556781542 11399736556781568 k 1 (by decide) (by decide) (by decide))
    have hExit : (11399736556781542 + 11399736556781568 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 11399736556781542 11399736556781568 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (11399736556781542 + 11399736556781568 * k) < W (648518346341350408 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 11399736556781542 11399736556781568 648518346341350408 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (11399736556781542 + 11399736556781568 * k) := by omega
  have hMod0 : (11399736556781542 + 11399736556781568 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (11399736556781542 + 11399736556781568 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 11399736556781542 11399736556781568 k (by decide)] at hCompare0
  have hRank1 : extendedTriplingWeight (12824703626379238 + 12824703626379264 * k) ≤ 1 * (12824703626379238 + 12824703626379264 * k) := by
    have hRule0 : (12824703626379238 + 12824703626379264 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 12824703626379238 12824703626379264 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (12824703626379238 + 12824703626379264 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 12824703626379238 12824703626379264 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (12824703626379238 + 12824703626379264 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 12824703626379238 12824703626379264 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (12824703626379238 + 12824703626379264 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 12824703626379238 12824703626379264 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (12824703626379238 + 12824703626379264 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 729 4782969 12824703626379238 12824703626379264 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (12824703626379238 + 12824703626379264 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 729 4782969 12824703626379238 12824703626379264 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (12824703626379238 + 12824703626379264 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 12824703626379238 12824703626379264 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (12824703626379238 + 12824703626379264 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 12824703626379238 12824703626379264 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (12824703626379238 + 12824703626379264 * k) ≤ 1 * (12824703626379238 + 12824703626379264 * k) := by
    have hOld : extendedTriplingWeight (12824703626379238 + 12824703626379264 * k) = (12824703626379238 + 12824703626379264 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (12824703626379238 + 12824703626379264 * k) % 4 ≠ 1 ∨ (3 * (12824703626379238 + 12824703626379264 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 12824703626379238 12824703626379264 k 1 (by decide) (by decide) (by decide))
    have hExit : (12824703626379238 + 12824703626379264 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 12824703626379238 12824703626379264 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (12824703626379238 + 12824703626379264 * k) < W (648518346341350408 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 12824703626379238 12824703626379264 648518346341350408 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos1 : 0 < (12824703626379238 + 12824703626379264 * k) := by omega
  have hMod1 : (12824703626379238 + 12824703626379264 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (12824703626379238 + 12824703626379264 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 12824703626379238 12824703626379264 k (by decide)] at hCompare1
  have hRank2 : extendedTriplingWeight (5699868278390758 + 5699868278390784 * k) ≤ 1 * (5699868278390758 + 5699868278390784 * k) := by
    have hRule0 : (5699868278390758 + 5699868278390784 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 5699868278390758 5699868278390784 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (5699868278390758 + 5699868278390784 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 5699868278390758 5699868278390784 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (5699868278390758 + 5699868278390784 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 5699868278390758 5699868278390784 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (5699868278390758 + 5699868278390784 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 5699868278390758 5699868278390784 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (5699868278390758 + 5699868278390784 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 81 4782969 5699868278390758 5699868278390784 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (5699868278390758 + 5699868278390784 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 81 4782969 5699868278390758 5699868278390784 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (5699868278390758 + 5699868278390784 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 5699868278390758 5699868278390784 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (5699868278390758 + 5699868278390784 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 5699868278390758 5699868278390784 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank2 : W (5699868278390758 + 5699868278390784 * k) ≤ 1 * (5699868278390758 + 5699868278390784 * k) := by
    have hOld : extendedTriplingWeight (5699868278390758 + 5699868278390784 * k) = (5699868278390758 + 5699868278390784 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank2) (extendedTriplingWeight_ge _)
    have hFree : (5699868278390758 + 5699868278390784 * k) % 4 ≠ 1 ∨ (3 * (5699868278390758 + 5699868278390784 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 5699868278390758 5699868278390784 k 1 (by decide) (by decide) (by decide))
    have hExit : (5699868278390758 + 5699868278390784 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 5699868278390758 5699868278390784 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict2 : W (5699868278390758 + 5699868278390784 * k) < W (648518346341350408 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 5699868278390758 5699868278390784 648518346341350408 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos2 : 0 < (5699868278390758 + 5699868278390784 * k) := by omega
  have hMod2 : (5699868278390758 + 5699868278390784 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (5699868278390758 + 5699868278390784 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 5699868278390758 5699868278390784 k (by decide)] at hCompare2
  have hRank3 : extendedTriplingWeight (9130086859014118 + 9130086859014144 * k) ≤ 1 * (9130086859014118 + 9130086859014144 * k) := by
    have hRule0 : (9130086859014118 + 9130086859014144 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 17179869184 1099511627776 9130086859014118 9130086859014144 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (9130086859014118 + 9130086859014144 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 17179869184 1099511627776 9130086859014118 9130086859014144 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (9130086859014118 + 9130086859014144 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 17179869184 1099511627776 9130086859014118 9130086859014144 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (9130086859014118 + 9130086859014144 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 17179869184 1099511627776 9130086859014118 9130086859014144 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (9130086859014118 + 9130086859014144 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 531441 4782969 9130086859014118 9130086859014144 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (9130086859014118 + 9130086859014144 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 531441 4782969 9130086859014118 9130086859014144 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (9130086859014118 + 9130086859014144 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 9130086859014118 9130086859014144 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (9130086859014118 + 9130086859014144 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 9130086859014118 9130086859014144 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank3 : W (9130086859014118 + 9130086859014144 * k) ≤ 1 * (9130086859014118 + 9130086859014144 * k) := by
    have hOld : extendedTriplingWeight (9130086859014118 + 9130086859014144 * k) = (9130086859014118 + 9130086859014144 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank3) (extendedTriplingWeight_ge _)
    have hFree : (9130086859014118 + 9130086859014144 * k) % 4 ≠ 1 ∨ (3 * (9130086859014118 + 9130086859014144 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 9130086859014118 9130086859014144 k 1 (by decide) (by decide) (by decide))
    have hExit : (9130086859014118 + 9130086859014144 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 9130086859014118 9130086859014144 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict3 : W (9130086859014118 + 9130086859014144 * k) < W (648518346341350408 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank3 (lt_of_lt_of_le
      (triplingBudget_scaledLt 9130086859014118 9130086859014144 648518346341350408 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos3 : 0 < (9130086859014118 + 9130086859014144 * k) := by omega
  have hMod3 : (9130086859014118 + 9130086859014144 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare3 := hbelow (9130086859014118 + 9130086859014144 * k) hPos3 hMod3 hStrict3
  rw [triplingBudget_Q 9130086859014118 9130086859014144 k (by decide)] at hCompare3
  have hRank4 : extendedTriplingWeight (356241767399398 + 356241767399424 * k) ≤ 1 * (356241767399398 + 356241767399424 * k) := by
    have hRule0 : (356241767399398 + 356241767399424 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 356241767399398 356241767399424 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (356241767399398 + 356241767399424 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 356241767399398 356241767399424 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (356241767399398 + 356241767399424 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 356241767399398 356241767399424 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (356241767399398 + 356241767399424 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 356241767399398 356241767399424 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (356241767399398 + 356241767399424 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 81 4782969 356241767399398 356241767399424 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (356241767399398 + 356241767399424 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 81 4782969 356241767399398 356241767399424 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (356241767399398 + 356241767399424 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 356241767399398 356241767399424 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (356241767399398 + 356241767399424 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 356241767399398 356241767399424 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank4 : W (356241767399398 + 356241767399424 * k) ≤ 1 * (356241767399398 + 356241767399424 * k) := by
    have hOld : extendedTriplingWeight (356241767399398 + 356241767399424 * k) = (356241767399398 + 356241767399424 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank4) (extendedTriplingWeight_ge _)
    have hFree : (356241767399398 + 356241767399424 * k) % 4 ≠ 1 ∨ (3 * (356241767399398 + 356241767399424 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 356241767399398 356241767399424 k 1 (by decide) (by decide) (by decide))
    have hExit : (356241767399398 + 356241767399424 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 356241767399398 356241767399424 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict4 : W (356241767399398 + 356241767399424 * k) < W (648518346341350408 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank4 (lt_of_lt_of_le
      (triplingBudget_scaledLt 356241767399398 356241767399424 648518346341350408 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos4 : 0 < (356241767399398 + 356241767399424 * k) := by omega
  have hMod4 : (356241767399398 + 356241767399424 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare4 := hbelow (356241767399398 + 356241767399424 * k) hPos4 hMod4 hStrict4
  rw [triplingBudget_Q 356241767399398 356241767399424 k (by decide)] at hCompare4
  have hRank5 : extendedTriplingWeight (641959232274406 + 641959232274432 * k) ≤ 1 * (641959232274406 + 641959232274432 * k) := by
    have hRule0 : (641959232274406 + 641959232274432 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 134217728 1099511627776 641959232274406 641959232274432 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (641959232274406 + 641959232274432 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 134217728 1099511627776 641959232274406 641959232274432 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (641959232274406 + 641959232274432 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 134217728 1099511627776 641959232274406 641959232274432 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (641959232274406 + 641959232274432 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 134217728 1099511627776 641959232274406 641959232274432 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (641959232274406 + 641959232274432 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 4782969 4782969 641959232274406 641959232274432 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (641959232274406 + 641959232274432 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 4782969 4782969 641959232274406 641959232274432 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (641959232274406 + 641959232274432 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 641959232274406 641959232274432 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (641959232274406 + 641959232274432 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 641959232274406 641959232274432 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank5 : W (641959232274406 + 641959232274432 * k) ≤ 1 * (641959232274406 + 641959232274432 * k) := by
    have hOld : extendedTriplingWeight (641959232274406 + 641959232274432 * k) = (641959232274406 + 641959232274432 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank5) (extendedTriplingWeight_ge _)
    have hFree : (641959232274406 + 641959232274432 * k) % 4 ≠ 1 ∨ (3 * (641959232274406 + 641959232274432 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 641959232274406 641959232274432 k 1 (by decide) (by decide) (by decide))
    have hExit : (641959232274406 + 641959232274432 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 641959232274406 641959232274432 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict5 : W (641959232274406 + 641959232274432 * k) < W (648518346341350408 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank5 (lt_of_lt_of_le
      (triplingBudget_scaledLt 641959232274406 641959232274432 648518346341350408 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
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
  have hRight0 : shortcutStep^[12] (102597629011033877 + 102597629011034112 * k) = (676302730297343 + 676302730297344 * k) := by
    exact triplingBudget_affine 12 102597629011033877 25048249270272 676302730297343 676302730297344 102597629011034112 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[8] (11399736556781542 + 11399736556781568 * k) = (3606947894919161 + 3606947894919168 * k) := by
    exact triplingBudget_affine 8 11399736556781542 44530220924928 3606947894919161 3606947894919168 11399736556781568 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[5] (12824703626379238 + 12824703626379264 * k) = (3606947894919161 + 3606947894919168 * k) := by
    exact triplingBudget_affine 5 12824703626379238 400771988324352 3606947894919161 3606947894919168 12824703626379264 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[11] (115422332637413141 + 115422332637413376 * k) = (507227047723007 + 507227047723008 * k) := by
    exact triplingBudget_affine 11 115422332637413141 56358560858112 507227047723007 507227047723008 115422332637413376 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[13] (51298814505516821 + 51298814505517056 * k) = (507227047723007 + 507227047723008 * k) := by
    exact triplingBudget_affine 13 51298814505516821 6262062317568 507227047723007 507227047723008 51298814505517056 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[17] (5699868278390758 + 5699868278390784 * k) = (2567836929097721 + 2567836929097728 * k) := by
    exact triplingBudget_affine 17 5699868278390758 43486543872 2567836929097721 2567836929097728 5699868278390784 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[5] (9130086859014118 + 9130086859014144 * k) = (2567836929097721 + 2567836929097728 * k) := by
    exact triplingBudget_affine 5 9130086859014118 285315214344192 2567836929097721 2567836929097728 9130086859014144 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft8 : shortcutStep^[11] (82170781731127061 + 82170781731127296 * k) = (361102068154367 + 361102068154368 * k) := by
    exact triplingBudget_affine 11 82170781731127061 40122452017152 361102068154367 361102068154368 82170781731127296 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight8 : shortcutStep^[19] (3206175906594581 + 3206175906594816 * k) = (361102068154367 + 361102068154368 * k) := by
    exact triplingBudget_affine 19 3206175906594581 6115295232 361102068154367 361102068154368 3206175906594816 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft10 : shortcutStep^[20] (356241767399398 + 356241767399424 * k) = (180551034077177 + 180551034077184 * k) := by
    exact triplingBudget_affine 20 356241767399398 339738624 180551034077177 180551034077184 356241767399424 k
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
    P (648518346341350408 + 648518346341351424 * k) ↔ P (102597629011033877 + 102597629011034112 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (11399736556781542 + 11399736556781568 * k) := hCompare0.symm
    _ ↔ P (12824703626379238 + 12824703626379264 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (115422332637413141 + 115422332637413376 * k) := hCompare1
    _ ↔ P (51298814505516821 + 51298814505517056 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (5699868278390758 + 5699868278390784 * k) := hCompare2.symm
    _ ↔ P (9130086859014118 + 9130086859014144 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm
    _ ↔ P (82170781731127061 + 82170781731127296 * k) := hCompare3
    _ ↔ P (3206175906594581 + 3206175906594816 * k) := (triplingBudget_label hp hLeft8).trans (triplingBudget_label hp hRight8).symm
    _ ↔ P (356241767399398 + 356241767399424 * k) := hCompare4.symm
    _ ↔ P (641959232274406 + 641959232274432 * k) := (triplingBudget_label hp hLeft10).trans (triplingBudget_label hp hRight10).symm
    _ ↔ P (5777633090469653 + 5777633090469888 * k) := hCompare5
    _ ↔ P (5836665117072153671 + 5836665117072162816 * k) := (triplingBudget_label hp hLeft12).trans (triplingBudget_label hp hRight12).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem jointTriplingReserveMinus107 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (648518346341351317 + 648518346341351424 * k)) :
    P (648518346341351317 + 648518346341351424 * k) ↔ P (9 * (648518346341351317 + 648518346341351424 * k) - 1) := by
  have hTargetRank : 1 * (648518346341351317 + 648518346341351424 * k) ≤ extendedTriplingWeight (648518346341351317 + 648518346341351424 * k) := by
    have hRule0 : (648518346341351317 + 648518346341351424 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341351317 648518346341351424 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (648518346341351317 + 648518346341351424 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341351317 648518346341351424 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (648518346341351317 + 648518346341351424 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341351317 648518346341351424 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (648518346341351317 + 648518346341351424 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341351317 648518346341351424 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule6 : (648518346341351317 + 648518346341351424 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 648518346341351317 648518346341351424 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (648518346341351317 + 648518346341351424 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 648518346341351317 648518346341351424 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank0 : extendedTriplingWeight (205195258022068198 + 205195258022068224 * k) ≤ 1 * (205195258022068198 + 205195258022068224 * k) := by
    have hRule0 : (205195258022068198 + 205195258022068224 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 205195258022068198 205195258022068224 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (205195258022068198 + 205195258022068224 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 205195258022068198 205195258022068224 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (205195258022068198 + 205195258022068224 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 205195258022068198 205195258022068224 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (205195258022068198 + 205195258022068224 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 205195258022068198 205195258022068224 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (205195258022068198 + 205195258022068224 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 729 4782969 205195258022068198 205195258022068224 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (205195258022068198 + 205195258022068224 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 729 4782969 205195258022068198 205195258022068224 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (205195258022068198 + 205195258022068224 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 205195258022068198 205195258022068224 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (205195258022068198 + 205195258022068224 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 205195258022068198 205195258022068224 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (205195258022068198 + 205195258022068224 * k) ≤ 1 * (205195258022068198 + 205195258022068224 * k) := by
    have hOld : extendedTriplingWeight (205195258022068198 + 205195258022068224 * k) = (205195258022068198 + 205195258022068224 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (205195258022068198 + 205195258022068224 * k) % 4 ≠ 1 ∨ (3 * (205195258022068198 + 205195258022068224 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 205195258022068198 205195258022068224 k 1 (by decide) (by decide) (by decide))
    have hExit : (205195258022068198 + 205195258022068224 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 205195258022068198 205195258022068224 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (205195258022068198 + 205195258022068224 * k) < W (648518346341351317 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 205195258022068198 205195258022068224 648518346341351317 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (205195258022068198 + 205195258022068224 * k) := by omega
  have hMod0 : (205195258022068198 + 205195258022068224 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (205195258022068198 + 205195258022068224 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 205195258022068198 205195258022068224 k (by decide)] at hCompare0
  have hRank1 : extendedTriplingWeight (136796838681378790 + 136796838681378816 * k) ≤ 1 * (136796838681378790 + 136796838681378816 * k) := by
    have hRule0 : (136796838681378790 + 136796838681378816 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 136796838681378790 136796838681378816 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (136796838681378790 + 136796838681378816 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 136796838681378790 136796838681378816 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (136796838681378790 + 136796838681378816 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 136796838681378790 136796838681378816 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (136796838681378790 + 136796838681378816 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 136796838681378790 136796838681378816 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (136796838681378790 + 136796838681378816 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 243 4782969 136796838681378790 136796838681378816 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (136796838681378790 + 136796838681378816 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 243 4782969 136796838681378790 136796838681378816 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (136796838681378790 + 136796838681378816 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 136796838681378790 136796838681378816 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (136796838681378790 + 136796838681378816 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 136796838681378790 136796838681378816 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (136796838681378790 + 136796838681378816 * k) ≤ 1 * (136796838681378790 + 136796838681378816 * k) := by
    have hOld : extendedTriplingWeight (136796838681378790 + 136796838681378816 * k) = (136796838681378790 + 136796838681378816 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (136796838681378790 + 136796838681378816 * k) % 4 ≠ 1 ∨ (3 * (136796838681378790 + 136796838681378816 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 136796838681378790 136796838681378816 k 1 (by decide) (by decide) (by decide))
    have hExit : (136796838681378790 + 136796838681378816 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 136796838681378790 136796838681378816 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (136796838681378790 + 136796838681378816 * k) < W (648518346341351317 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 136796838681378790 136796838681378816 648518346341351317 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos1 : 0 < (136796838681378790 + 136796838681378816 * k) := by omega
  have hMod1 : (136796838681378790 + 136796838681378816 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (136796838681378790 + 136796838681378816 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 136796838681378790 136796838681378816 k (by decide)] at hCompare1
  have hLeft0 : shortcutStep^[13] (648518346341351317 + 648518346341351424 * k) = (57711166318706681 + 57711166318706688 * k) := by
    exact triplingBudget_affine 13 648518346341351317 79164837199872 57711166318706681 57711166318706688 648518346341351424 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[5] (205195258022068198 + 205195258022068224 * k) = (57711166318706681 + 57711166318706688 * k) := by
    exact triplingBudget_affine 5 205195258022068198 6412351813189632 57711166318706681 57711166318706688 205195258022068224 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[11] (1846757322198613781 + 1846757322198614016 * k) = (8115632763568127 + 8115632763568128 * k) := by
    exact triplingBudget_affine 11 1846757322198613781 901736973729792 8115632763568127 8115632763568128 1846757322198614016 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[12] (1231171548132409109 + 1231171548132409344 * k) = (8115632763568127 + 8115632763568128 * k) := by
    exact triplingBudget_affine 12 1231171548132409109 300578991243264 8115632763568127 8115632763568128 1231171548132409344 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[8] (136796838681378790 + 136796838681378816 * k) = (43283374739030009 + 43283374739030016 * k) := by
    exact triplingBudget_affine 8 136796838681378790 534362651099136 43283374739030009 43283374739030016 136796838681378816 k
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
    P (648518346341351317 + 648518346341351424 * k) ↔ P (205195258022068198 + 205195258022068224 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (1846757322198613781 + 1846757322198614016 * k) := hCompare0
    _ ↔ P (1231171548132409109 + 1231171548132409344 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (136796838681378790 + 136796838681378816 * k) := hCompare1.symm
    _ ↔ P (5836665117072161852 + 5836665117072162816 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem jointTriplingReserveMinus368 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (648518346341351056 + 648518346341351424 * k)) :
    P (648518346341351056 + 648518346341351424 * k) ↔ P (9 * (648518346341351056 + 648518346341351424 * k) - 1) := by
  have hTargetRank : 1 * (648518346341351056 + 648518346341351424 * k) ≤ extendedTriplingWeight (648518346341351056 + 648518346341351424 * k) := by
    have hRule0 : (648518346341351056 + 648518346341351424 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341351056 648518346341351424 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (648518346341351056 + 648518346341351424 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341351056 648518346341351424 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (648518346341351056 + 648518346341351424 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341351056 648518346341351424 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (648518346341351056 + 648518346341351424 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341351056 648518346341351424 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule6 : (648518346341351056 + 648518346341351424 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 648518346341351056 648518346341351424 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (648518346341351056 + 648518346341351424 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 648518346341351056 648518346341351424 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank0 : extendedTriplingWeight (115422332637413314 + 115422332637413376 * k) ≤ 1 * (115422332637413314 + 115422332637413376 * k) := by
    have hRule0 : (115422332637413314 + 115422332637413376 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 115422332637413314 115422332637413376 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (115422332637413314 + 115422332637413376 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 115422332637413314 115422332637413376 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (115422332637413314 + 115422332637413376 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 115422332637413314 115422332637413376 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (115422332637413314 + 115422332637413376 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 115422332637413314 115422332637413376 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (115422332637413314 + 115422332637413376 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 6561 4782969 115422332637413314 115422332637413376 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (115422332637413314 + 115422332637413376 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 6561 4782969 115422332637413314 115422332637413376 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (115422332637413314 + 115422332637413376 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 115422332637413314 115422332637413376 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (115422332637413314 + 115422332637413376 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 115422332637413314 115422332637413376 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (115422332637413314 + 115422332637413376 * k) ≤ 1 * (115422332637413314 + 115422332637413376 * k) := by
    have hOld : extendedTriplingWeight (115422332637413314 + 115422332637413376 * k) = (115422332637413314 + 115422332637413376 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (115422332637413314 + 115422332637413376 * k) % 4 ≠ 1 ∨ (3 * (115422332637413314 + 115422332637413376 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 115422332637413314 115422332637413376 k 1 (by decide) (by decide) (by decide))
    have hExit : (115422332637413314 + 115422332637413376 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 115422332637413314 115422332637413376 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (115422332637413314 + 115422332637413376 * k) < W (648518346341351056 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 115422332637413314 115422332637413376 648518346341351056 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (115422332637413314 + 115422332637413376 * k) := by omega
  have hMod0 : (115422332637413314 + 115422332637413376 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (115422332637413314 + 115422332637413376 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 115422332637413314 115422332637413376 k (by decide)] at hCompare0
  have hRank1 : extendedTriplingWeight (2849934139195366 + 2849934139195392 * k) ≤ 1 * (2849934139195366 + 2849934139195392 * k) := by
    have hRule0 : (2849934139195366 + 2849934139195392 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 2849934139195366 2849934139195392 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (2849934139195366 + 2849934139195392 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 2849934139195366 2849934139195392 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (2849934139195366 + 2849934139195392 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 2849934139195366 2849934139195392 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (2849934139195366 + 2849934139195392 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 2849934139195366 2849934139195392 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (2849934139195366 + 2849934139195392 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 81 4782969 2849934139195366 2849934139195392 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (2849934139195366 + 2849934139195392 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 81 4782969 2849934139195366 2849934139195392 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (2849934139195366 + 2849934139195392 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 2849934139195366 2849934139195392 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (2849934139195366 + 2849934139195392 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 2849934139195366 2849934139195392 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (2849934139195366 + 2849934139195392 * k) ≤ 1 * (2849934139195366 + 2849934139195392 * k) := by
    have hOld : extendedTriplingWeight (2849934139195366 + 2849934139195392 * k) = (2849934139195366 + 2849934139195392 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (2849934139195366 + 2849934139195392 * k) % 4 ≠ 1 ∨ (3 * (2849934139195366 + 2849934139195392 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 2849934139195366 2849934139195392 k 1 (by decide) (by decide) (by decide))
    have hExit : (2849934139195366 + 2849934139195392 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 2849934139195366 2849934139195392 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (2849934139195366 + 2849934139195392 * k) < W (648518346341351056 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 2849934139195366 2849934139195392 648518346341351056 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos1 : 0 < (2849934139195366 + 2849934139195392 * k) := by omega
  have hMod1 : (2849934139195366 + 2849934139195392 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (2849934139195366 + 2849934139195392 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 2849934139195366 2849934139195392 k (by decide)] at hCompare1
  have hRank2 : extendedTriplingWeight (4057816381784038 + 4057816381784064 * k) ≤ 1 * (4057816381784038 + 4057816381784064 * k) := by
    have hRule0 : (4057816381784038 + 4057816381784064 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 68719476736 1099511627776 4057816381784038 4057816381784064 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (4057816381784038 + 4057816381784064 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 68719476736 1099511627776 4057816381784038 4057816381784064 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (4057816381784038 + 4057816381784064 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 68719476736 1099511627776 4057816381784038 4057816381784064 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (4057816381784038 + 4057816381784064 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 68719476736 1099511627776 4057816381784038 4057816381784064 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (4057816381784038 + 4057816381784064 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 59049 4782969 4057816381784038 4057816381784064 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (4057816381784038 + 4057816381784064 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 59049 4782969 4057816381784038 4057816381784064 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (4057816381784038 + 4057816381784064 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 4057816381784038 4057816381784064 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (4057816381784038 + 4057816381784064 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 4057816381784038 4057816381784064 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank2 : W (4057816381784038 + 4057816381784064 * k) ≤ 1 * (4057816381784038 + 4057816381784064 * k) := by
    have hOld : extendedTriplingWeight (4057816381784038 + 4057816381784064 * k) = (4057816381784038 + 4057816381784064 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank2) (extendedTriplingWeight_ge _)
    have hFree : (4057816381784038 + 4057816381784064 * k) % 4 ≠ 1 ∨ (3 * (4057816381784038 + 4057816381784064 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 4057816381784038 4057816381784064 k 1 (by decide) (by decide) (by decide))
    have hExit : (4057816381784038 + 4057816381784064 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 4057816381784038 4057816381784064 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict2 : W (4057816381784038 + 4057816381784064 * k) < W (648518346341351056 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 4057816381784038 4057816381784064 648518346341351056 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos2 : 0 < (4057816381784038 + 4057816381784064 * k) := by omega
  have hMod2 : (4057816381784038 + 4057816381784064 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (4057816381784038 + 4057816381784064 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 4057816381784038 4057816381784064 k (by decide)] at hCompare2
  have hRank3 : extendedTriplingWeight (109561042308169666 + 109561042308169728 * k) ≤ 1 * (109561042308169666 + 109561042308169728 * k) := by
    have hRule0 : (109561042308169666 + 109561042308169728 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 68719476736 1099511627776 109561042308169666 109561042308169728 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (109561042308169666 + 109561042308169728 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 68719476736 1099511627776 109561042308169666 109561042308169728 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (109561042308169666 + 109561042308169728 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 68719476736 1099511627776 109561042308169666 109561042308169728 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (109561042308169666 + 109561042308169728 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 68719476736 1099511627776 109561042308169666 109561042308169728 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (109561042308169666 + 109561042308169728 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 1594323 4782969 109561042308169666 109561042308169728 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (109561042308169666 + 109561042308169728 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 1594323 4782969 109561042308169666 109561042308169728 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (109561042308169666 + 109561042308169728 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 109561042308169666 109561042308169728 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (109561042308169666 + 109561042308169728 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 109561042308169666 109561042308169728 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank3 : W (109561042308169666 + 109561042308169728 * k) ≤ 1 * (109561042308169666 + 109561042308169728 * k) := by
    have hOld : extendedTriplingWeight (109561042308169666 + 109561042308169728 * k) = (109561042308169666 + 109561042308169728 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank3) (extendedTriplingWeight_ge _)
    have hFree : (109561042308169666 + 109561042308169728 * k) % 4 ≠ 1 ∨ (3 * (109561042308169666 + 109561042308169728 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 109561042308169666 109561042308169728 k 1 (by decide) (by decide) (by decide))
    have hExit : (109561042308169666 + 109561042308169728 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 109561042308169666 109561042308169728 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict3 : W (109561042308169666 + 109561042308169728 * k) < W (648518346341351056 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank3 (lt_of_lt_of_le
      (triplingBudget_scaledLt 109561042308169666 109561042308169728 648518346341351056 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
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
  have hRight2 : shortcutStep^[18] (25649407252758293 + 25649407252758528 * k) = (1925877696823295 + 1925877696823296 * k) := by
    exact triplingBudget_affine 18 25649407252758293 97844723712 1925877696823295 1925877696823296 25649407252758528 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[14] (2849934139195366 + 2849934139195392 * k) = (1141260857376761 + 1141260857376768 * k) := by
    exact triplingBudget_affine 14 2849934139195366 173946175488 1141260857376761 1141260857376768 2849934139195392 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[5] (4057816381784038 + 4057816381784064 * k) = (1141260857376761 + 1141260857376768 * k) := by
    exact triplingBudget_affine 5 4057816381784038 126806761930752 1141260857376761 1141260857376768 4057816381784064 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[17] (36520347436056341 + 36520347436056576 * k) = (1828079220031487 + 1828079220031488 * k) := by
    exact triplingBudget_affine 17 36520347436056341 278628139008 1828079220031487 1828079220031488 36520347436056576 k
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
    _ ↔ P (25649407252758293 + 25649407252758528 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (2849934139195366 + 2849934139195392 * k) := hCompare1.symm
    _ ↔ P (4057816381784038 + 4057816381784064 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (36520347436056341 + 36520347436056576 * k) := hCompare2
    _ ↔ P (986049380773526993 + 986049380773527552 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm
    _ ↔ P (109561042308169666 + 109561042308169728 * k) := hCompare3.symm
    _ ↔ P (5836665117072159503 + 5836665117072162816 * k) := (triplingBudget_label hp hLeft8).trans (triplingBudget_label hp hRight8).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem jointTriplingReserveMinus14381 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (648518346341337043 + 648518346341351424 * k)) :
    P (648518346341337043 + 648518346341351424 * k) ↔ P (9 * (648518346341337043 + 648518346341351424 * k) - 1) := by
  have hTargetRank : 1 * (648518346341337043 + 648518346341351424 * k) ≤ extendedTriplingWeight (648518346341337043 + 648518346341351424 * k) := by
    have hRule0 : (648518346341337043 + 648518346341351424 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341337043 648518346341351424 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (648518346341337043 + 648518346341351424 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341337043 648518346341351424 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (648518346341337043 + 648518346341351424 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341337043 648518346341351424 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (648518346341337043 + 648518346341351424 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 648518346341337043 648518346341351424 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule6 : (648518346341337043 + 648518346341351424 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 648518346341337043 648518346341351424 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (648518346341337043 + 648518346341351424 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 648518346341337043 648518346341351424 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank0 : extendedTriplingWeight (44530220924902 + 44530220924928 * k) ≤ 1 * (44530220924902 + 44530220924928 * k) := by
    have hRule0 : (44530220924902 + 44530220924928 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 549755813888 1099511627776 44530220924902 44530220924928 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (44530220924902 + 44530220924928 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 549755813888 1099511627776 44530220924902 44530220924928 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (44530220924902 + 44530220924928 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 549755813888 1099511627776 44530220924902 44530220924928 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (44530220924902 + 44530220924928 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 549755813888 1099511627776 44530220924902 44530220924928 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (44530220924902 + 44530220924928 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 81 4782969 44530220924902 44530220924928 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (44530220924902 + 44530220924928 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 81 4782969 44530220924902 44530220924928 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (44530220924902 + 44530220924928 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 44530220924902 44530220924928 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (44530220924902 + 44530220924928 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 44530220924902 44530220924928 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (44530220924902 + 44530220924928 * k) ≤ 1 * (44530220924902 + 44530220924928 * k) := by
    have hOld : extendedTriplingWeight (44530220924902 + 44530220924928 * k) = (44530220924902 + 44530220924928 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (44530220924902 + 44530220924928 * k) % 4 ≠ 1 ∨ (3 * (44530220924902 + 44530220924928 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 44530220924902 44530220924928 k 1 (by decide) (by decide) (by decide))
    have hExit : (44530220924902 + 44530220924928 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 44530220924902 44530220924928 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (44530220924902 + 44530220924928 * k) < W (648518346341337043 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 44530220924902 44530220924928 648518346341337043 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (44530220924902 + 44530220924928 * k) := by omega
  have hMod0 : (44530220924902 + 44530220924928 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (44530220924902 + 44530220924928 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 44530220924902 44530220924928 k (by decide)] at hCompare0
  have hRank1 : extendedTriplingWeight (50096498540518 + 50096498540544 * k) ≤ 1 * (50096498540518 + 50096498540544 * k) := by
    have hRule0 : (50096498540518 + 50096498540544 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 68719476736 1099511627776 50096498540518 50096498540544 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (50096498540518 + 50096498540544 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 68719476736 1099511627776 50096498540518 50096498540544 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (50096498540518 + 50096498540544 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 68719476736 1099511627776 50096498540518 50096498540544 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (50096498540518 + 50096498540544 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 68719476736 1099511627776 50096498540518 50096498540544 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (50096498540518 + 50096498540544 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 729 4782969 50096498540518 50096498540544 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (50096498540518 + 50096498540544 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 729 4782969 50096498540518 50096498540544 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (50096498540518 + 50096498540544 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 50096498540518 50096498540544 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (50096498540518 + 50096498540544 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 50096498540518 50096498540544 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (50096498540518 + 50096498540544 * k) ≤ 1 * (50096498540518 + 50096498540544 * k) := by
    have hOld : extendedTriplingWeight (50096498540518 + 50096498540544 * k) = (50096498540518 + 50096498540544 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (50096498540518 + 50096498540544 * k) % 4 ≠ 1 ∨ (3 * (50096498540518 + 50096498540544 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 50096498540518 50096498540544 k 1 (by decide) (by decide) (by decide))
    have hExit : (50096498540518 + 50096498540544 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 50096498540518 50096498540544 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (50096498540518 + 50096498540544 * k) < W (648518346341337043 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 50096498540518 50096498540544 648518346341337043 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos1 : 0 < (50096498540518 + 50096498540544 * k) := by omega
  have hMod1 : (50096498540518 + 50096498540544 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (50096498540518 + 50096498540544 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 50096498540518 50096498540544 k (by decide)] at hCompare1
  have hRank2 : extendedTriplingWeight (22265110462438 + 22265110462464 * k) ≤ 1 * (22265110462438 + 22265110462464 * k) := by
    have hRule0 : (22265110462438 + 22265110462464 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 274877906944 1099511627776 22265110462438 22265110462464 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (22265110462438 + 22265110462464 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 274877906944 1099511627776 22265110462438 22265110462464 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (22265110462438 + 22265110462464 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 274877906944 1099511627776 22265110462438 22265110462464 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (22265110462438 + 22265110462464 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 274877906944 1099511627776 22265110462438 22265110462464 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (22265110462438 + 22265110462464 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 81 4782969 22265110462438 22265110462464 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (22265110462438 + 22265110462464 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 81 4782969 22265110462438 22265110462464 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (22265110462438 + 22265110462464 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 22265110462438 22265110462464 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (22265110462438 + 22265110462464 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 22265110462438 22265110462464 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank2 : W (22265110462438 + 22265110462464 * k) ≤ 1 * (22265110462438 + 22265110462464 * k) := by
    have hOld : extendedTriplingWeight (22265110462438 + 22265110462464 * k) = (22265110462438 + 22265110462464 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank2) (extendedTriplingWeight_ge _)
    have hFree : (22265110462438 + 22265110462464 * k) % 4 ≠ 1 ∨ (3 * (22265110462438 + 22265110462464 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 22265110462438 22265110462464 k 1 (by decide) (by decide) (by decide))
    have hExit : (22265110462438 + 22265110462464 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 22265110462438 22265110462464 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict2 : W (22265110462438 + 22265110462464 * k) < W (648518346341337043 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 22265110462438 22265110462464 648518346341337043 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos2 : 0 < (22265110462438 + 22265110462464 * k) := by omega
  have hMod2 : (22265110462438 + 22265110462464 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare2 := hbelow (22265110462438 + 22265110462464 * k) hPos2 hMod2 hStrict2
  rw [triplingBudget_Q 22265110462438 22265110462464 k (by decide)] at hCompare2
  have hRank3 : extendedTriplingWeight (31701690482662 + 31701690482688 * k) ≤ 1 * (31701690482662 + 31701690482688 * k) := by
    have hRule0 : (31701690482662 + 31701690482688 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 536870912 1099511627776 31701690482662 31701690482688 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (31701690482662 + 31701690482688 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 536870912 1099511627776 31701690482662 31701690482688 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (31701690482662 + 31701690482688 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 536870912 1099511627776 31701690482662 31701690482688 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (31701690482662 + 31701690482688 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 536870912 1099511627776 31701690482662 31701690482688 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (31701690482662 + 31701690482688 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 59049 4782969 31701690482662 31701690482688 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (31701690482662 + 31701690482688 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 59049 4782969 31701690482662 31701690482688 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (31701690482662 + 31701690482688 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 31701690482662 31701690482688 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (31701690482662 + 31701690482688 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 31701690482662 31701690482688 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank3 : W (31701690482662 + 31701690482688 * k) ≤ 1 * (31701690482662 + 31701690482688 * k) := by
    have hOld : extendedTriplingWeight (31701690482662 + 31701690482688 * k) = (31701690482662 + 31701690482688 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank3) (extendedTriplingWeight_ge _)
    have hFree : (31701690482662 + 31701690482688 * k) % 4 ≠ 1 ∨ (3 * (31701690482662 + 31701690482688 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 31701690482662 31701690482688 k 1 (by decide) (by decide) (by decide))
    have hExit : (31701690482662 + 31701690482688 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 31701690482662 31701690482688 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict3 : W (31701690482662 + 31701690482688 * k) < W (648518346341337043 + 648518346341351424 * k) :=
    lt_of_le_of_lt hLiftRank3 (lt_of_lt_of_le
      (triplingBudget_scaledLt 31701690482662 31701690482688 648518346341337043 648518346341351424 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos3 : 0 < (31701690482662 + 31701690482688 * k) := by omega
  have hMod3 : (31701690482662 + 31701690482688 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare3 := hbelow (31701690482662 + 31701690482688 * k) hPos3 hMod3 hStrict3
  rw [triplingBudget_Q 31701690482662 31701690482688 k (by decide)] at hCompare3
  have hLeft0 : shortcutStep^[36] (648518346341337043 + 648518346341351424 * k) = (45137758519295 + 45137758519296 * k) := by
    exact triplingBudget_affine 36 648518346341337043 9437184 45137758519295 45137758519296 648518346341351424 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[19] (400771988324117 + 400771988324352 * k) = (45137758519295 + 45137758519296 * k) := by
    exact triplingBudget_affine 19 400771988324117 764411904 45137758519295 45137758519296 400771988324352 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[8] (44530220924902 + 44530220924928 * k) = (14089640214521 + 14089640214528 * k) := by
    exact triplingBudget_affine 8 44530220924902 173946175488 14089640214521 14089640214528 44530220924928 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[5] (50096498540518 + 50096498540544 * k) = (14089640214521 + 14089640214528 * k) := by
    exact triplingBudget_affine 5 50096498540518 1565515579392 14089640214521 14089640214528 50096498540544 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[11] (450868486864661 + 450868486864896 * k) = (1981355655167 + 1981355655168 * k) := by
    exact triplingBudget_affine 11 450868486864661 220150628352 1981355655167 1981355655168 450868486864896 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[13] (200385994161941 + 200385994162176 * k) = (1981355655167 + 1981355655168 * k) := by
    exact triplingBudget_affine 13 200385994161941 24461180928 1981355655167 1981355655168 200385994162176 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft6 : shortcutStep^[14] (22265110462438 + 22265110462464 * k) = (8916100448249 + 8916100448256 * k) := by
    exact triplingBudget_affine 14 22265110462438 1358954496 8916100448249 8916100448256 22265110462464 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight6 : shortcutStep^[5] (31701690482662 + 31701690482688 * k) = (8916100448249 + 8916100448256 * k) := by
    exact triplingBudget_affine 5 31701690482662 990677827584 8916100448249 8916100448256 31701690482688 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft8 : shortcutStep^[20] (285315214343957 + 285315214344192 * k) = (48201307559423 + 48201307559424 * k) := by
    exact triplingBudget_affine 20 285315214343957 272097792 48201307559423 48201307559424 285315214344192 k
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
    P (648518346341337043 + 648518346341351424 * k) ↔ P (400771988324117 + 400771988324352 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (44530220924902 + 44530220924928 * k) := hCompare0.symm
    _ ↔ P (50096498540518 + 50096498540544 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (450868486864661 + 450868486864896 * k) := hCompare1
    _ ↔ P (200385994161941 + 200385994162176 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm
    _ ↔ P (22265110462438 + 22265110462464 * k) := hCompare2.symm
    _ ↔ P (31701690482662 + 31701690482688 * k) := (triplingBudget_label hp hLeft6).trans (triplingBudget_label hp hRight6).symm
    _ ↔ P (285315214343957 + 285315214344192 * k) := hCompare3
    _ ↔ P (5836665117072033386 + 5836665117072162816 * k) := (triplingBudget_label hp hLeft8).trans (triplingBudget_label hp hRight8).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem jointTriplingReserveMinus62 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (9895604649922 + 9895604649984 * k)) :
    P (9895604649922 + 9895604649984 * k) ↔ P (9 * (9895604649922 + 9895604649984 * k) - 1) := by
  have hTargetRank : 1 * (9895604649922 + 9895604649984 * k) ≤ extendedTriplingWeight (9895604649922 + 9895604649984 * k) := by
    have hRule0 : (9895604649922 + 9895604649984 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 9895604649922 9895604649984 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (9895604649922 + 9895604649984 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 9895604649922 9895604649984 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (9895604649922 + 9895604649984 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 9895604649922 9895604649984 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (9895604649922 + 9895604649984 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1099511627776 1099511627776 9895604649922 9895604649984 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule6 : (9895604649922 + 9895604649984 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 9895604649922 9895604649984 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (9895604649922 + 9895604649984 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 9895604649922 9895604649984 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank0 : extendedTriplingWeight (9393093476299 + 9393093476352 * k) ≤ 1 * (9393093476299 + 9393093476352 * k) := by
    have hRule0 : (9393093476299 + 9393093476352 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 4294967296 1099511627776 9393093476299 9393093476352 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (9393093476299 + 9393093476352 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 4294967296 1099511627776 9393093476299 9393093476352 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (9393093476299 + 9393093476352 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 4294967296 1099511627776 9393093476299 9393093476352 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (9393093476299 + 9393093476352 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 4294967296 1099511627776 9393093476299 9393093476352 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (9393093476299 + 9393093476352 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 2187 4782969 9393093476299 9393093476352 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (9393093476299 + 9393093476352 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 2187 4782969 9393093476299 9393093476352 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (9393093476299 + 9393093476352 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 9393093476299 9393093476352 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (9393093476299 + 9393093476352 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 9393093476299 9393093476352 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (9393093476299 + 9393093476352 * k) ≤ 1 * (9393093476299 + 9393093476352 * k) := by
    have hOld : extendedTriplingWeight (9393093476299 + 9393093476352 * k) = (9393093476299 + 9393093476352 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (9393093476299 + 9393093476352 * k) % 4 ≠ 1 ∨ (3 * (9393093476299 + 9393093476352 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 9393093476299 9393093476352 k 1 (by decide) (by decide) (by decide))
    have hExit : (9393093476299 + 9393093476352 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 9393093476299 9393093476352 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (9393093476299 + 9393093476352 * k) < W (9895604649922 + 9895604649984 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 9393093476299 9393093476352 9895604649922 9895604649984 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (9393093476299 + 9393093476352 * k) := by omega
  have hMod0 : (9393093476299 + 9393093476352 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (9393093476299 + 9393093476352 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 9393093476299 9393093476352 k (by decide)] at hCompare0
  have hRank1 : extendedTriplingWeight (7044820107238 + 7044820107264 * k) ≤ 1 * (7044820107238 + 7044820107264 * k) := by
    have hRule0 : (7044820107238 + 7044820107264 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 1073741824 1099511627776 7044820107238 7044820107264 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (7044820107238 + 7044820107264 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 1073741824 1099511627776 7044820107238 7044820107264 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (7044820107238 + 7044820107264 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 1073741824 1099511627776 7044820107238 7044820107264 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (7044820107238 + 7044820107264 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 1073741824 1099511627776 7044820107238 7044820107264 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (7044820107238 + 7044820107264 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 6561 4782969 7044820107238 7044820107264 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (7044820107238 + 7044820107264 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 6561 4782969 7044820107238 7044820107264 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (7044820107238 + 7044820107264 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 7044820107238 7044820107264 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (7044820107238 + 7044820107264 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 7044820107238 7044820107264 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (7044820107238 + 7044820107264 * k) ≤ 1 * (7044820107238 + 7044820107264 * k) := by
    have hOld : extendedTriplingWeight (7044820107238 + 7044820107264 * k) = (7044820107238 + 7044820107264 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (7044820107238 + 7044820107264 * k) % 4 ≠ 1 ∨ (3 * (7044820107238 + 7044820107264 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 7044820107238 7044820107264 k 1 (by decide) (by decide) (by decide))
    have hExit : (7044820107238 + 7044820107264 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 7044820107238 7044820107264 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (7044820107238 + 7044820107264 * k) < W (9895604649922 + 9895604649984 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 7044820107238 7044820107264 9895604649922 9895604649984 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos1 : 0 < (7044820107238 + 7044820107264 * k) := by omega
  have hMod1 : (7044820107238 + 7044820107264 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (7044820107238 + 7044820107264 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 7044820107238 7044820107264 k (by decide)] at hCompare1
  have hRank2 : extendedTriplingWeight (6262062317542 + 6262062317568 * k) ≤ 1 * (6262062317542 + 6262062317568 * k) := by
    have hRule0 : (6262062317542 + 6262062317568 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 8589934592 1099511627776 6262062317542 6262062317568 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (6262062317542 + 6262062317568 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 8589934592 1099511627776 6262062317542 6262062317568 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (6262062317542 + 6262062317568 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 8589934592 1099511627776 6262062317542 6262062317568 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (6262062317542 + 6262062317568 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 8589934592 1099511627776 6262062317542 6262062317568 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (6262062317542 + 6262062317568 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 729 4782969 6262062317542 6262062317568 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (6262062317542 + 6262062317568 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 729 4782969 6262062317542 6262062317568 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (6262062317542 + 6262062317568 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 6262062317542 6262062317568 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (6262062317542 + 6262062317568 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 6262062317542 6262062317568 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank2 : W (6262062317542 + 6262062317568 * k) ≤ 1 * (6262062317542 + 6262062317568 * k) := by
    have hOld : extendedTriplingWeight (6262062317542 + 6262062317568 * k) = (6262062317542 + 6262062317568 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank2) (extendedTriplingWeight_ge _)
    have hFree : (6262062317542 + 6262062317568 * k) % 4 ≠ 1 ∨ (3 * (6262062317542 + 6262062317568 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 6262062317542 6262062317568 k 1 (by decide) (by decide) (by decide))
    have hExit : (6262062317542 + 6262062317568 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 262144 262144 6262062317542 6262062317568 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict2 : W (6262062317542 + 6262062317568 * k) < W (9895604649922 + 9895604649984 * k) :=
    lt_of_le_of_lt hLiftRank2 (lt_of_lt_of_le
      (triplingBudget_scaledLt 6262062317542 6262062317568 9895604649922 9895604649984 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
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
private theorem extendedTriplingPositiveChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (145 + 144 * k)) :
    P (145 + 144 * k) ↔ P (9 * (145 + 144 * k) - 1) := by
  have hTargetRank : 1048576 * (145 + 144 * k) ≤ extendedTriplingWeight (145 + 144 * k) := by
    have hRule0 : (145 + 144 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 16 1099511627776 145 144 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (145 + 144 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 16 1099511627776 145 144 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (145 + 144 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 16 1099511627776 145 144 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (145 + 144 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 16 1099511627776 145 144 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule6 : (145 + 144 * k) % 16 = 1 := by
      rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
    have hRule7 : (145 + 144 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 16 8192 145 144 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank0 : extendedTriplingWeight (109 + 108 * k) ≤ 1048576 * (109 + 108 * k) := by
    have hRule0 : (109 + 108 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 4 1099511627776 109 108 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (109 + 108 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 4 1099511627776 109 108 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (109 + 108 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 4 1099511627776 109 108 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (109 + 108 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 4 1099511627776 109 108 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (109 + 108 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 27 4782969 109 108 k 4782952
        (by decide) (by decide) (by decide)
    have hRule7 : (109 + 108 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 4 8192 109 108 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (109 + 108 * k) ≤ 1048576 * (109 + 108 * k) := by
    exact hcompat.2.1 _
  have hStrict0 : W (109 + 108 * k) < W (145 + 144 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 109 108 145 144 1048576 1048576 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (109 + 108 * k) := by omega
  have hMod0 : (109 + 108 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (109 + 108 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 109 108 k (by decide)] at hCompare0
  have hLeft0 : shortcutStep^[2] (145 + 144 * k) = (109 + 108 * k) := by
    exact triplingBudget_affine 2 145 36 109 108 144 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[0] (109 + 108 * k) = (109 + 108 * k) := by
    exact triplingBudget_affine 0 109 108 109 108 108 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[2] (980 + 972 * k) = (245 + 243 * k) := by
    exact triplingBudget_affine 2 980 243 245 243 972 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[4] (1304 + 1296 * k) = (245 + 243 * k) := by
    exact triplingBudget_affine 4 1304 81 245 243 1296 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 145 144 k (by decide)]
  calc
    P (145 + 144 * k) ↔ P (109 + 108 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (980 + 972 * k) := hCompare0
    _ ↔ P (1304 + 1296 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem extendedTriplingSeventeenChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (18415 + 73728 * k)) :
    P (18415 + 73728 * k) ↔ P (9 * (18415 + 73728 * k) - 1) := by
  have hTargetRank : 1048576 * (18415 + 73728 * k) ≤ extendedTriplingWeight (18415 + 73728 * k) := by
    have hRule0 : (18415 + 73728 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 8192 1099511627776 18415 73728 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (18415 + 73728 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 8192 1099511627776 18415 73728 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (18415 + 73728 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 8192 1099511627776 18415 73728 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (18415 + 73728 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 8192 1099511627776 18415 73728 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule6 : (18415 + 73728 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 18415 73728 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (18415 + 73728 * k) % 8192 = 2031 := by
      rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank0 : extendedTriplingWeight (1639 + 6561 * k) ≤ 1048576 * (1639 + 6561 * k) := by
    have hRule4 : (1639 + 6561 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 6561 4782969 1639 6561 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (1639 + 6561 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 6561 4782969 1639 6561 k 1
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule4, hRule5, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (1639 + 6561 * k) ≤ 1048576 * (1639 + 6561 * k) := by
    exact hcompat.2.1 _
  have hStrict0 : W (1639 + 6561 * k) < W (18415 + 73728 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 1639 6561 18415 73728 1048576 1048576 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (1639 + 6561 * k) := by omega
  have hMod0 : (1639 + 6561 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (1639 + 6561 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 1639 6561 k (by decide)] at hCompare0
  have hLeft0 : shortcutStep^[13] (18415 + 73728 * k) = (14750 + 59049 * k) := by
    exact triplingBudget_affine 13 18415 9 14750 59049 73728 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[0] (14750 + 59049 * k) = (14750 + 59049 * k) := by
    exact triplingBudget_affine 0 14750 59049 14750 59049 59049 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[0] (1639 + 6561 * k) = (1639 + 6561 * k) := by
    exact triplingBudget_affine 0 1639 6561 1639 6561 6561 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[13] (165734 + 663552 * k) = (1639 + 6561 * k) := by
    exact triplingBudget_affine 13 165734 81 1639 6561 663552 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 18415 73728 k (by decide)]
  calc
    P (18415 + 73728 * k) ↔ P (14750 + 59049 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (1639 + 6561 * k) := hCompare0.symm
    _ ↔ P (165734 + 663552 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem extendedTriplingTwentySixChart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    (k : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (20053990 + 301989888 * k)) :
    P (20053990 + 301989888 * k) ↔ P (9 * (20053990 + 301989888 * k) - 1) := by
  have hTargetRank : 1 * (20053990 + 301989888 * k) ≤ extendedTriplingWeight (20053990 + 301989888 * k) := by
    have hRule0 : (20053990 + 301989888 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 33554432 1099511627776 20053990 301989888 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (20053990 + 301989888 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 33554432 1099511627776 20053990 301989888 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (20053990 + 301989888 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 33554432 1099511627776 20053990 301989888 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (20053990 + 301989888 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 33554432 1099511627776 20053990 301989888 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule6 : (20053990 + 301989888 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 20053990 301989888 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (20053990 + 301989888 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 20053990 301989888 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hRank0 : extendedTriplingWeight (3387934 + 51018336 * k) ≤ 1 * (3387934 + 51018336 * k) := by
    have hRule0 : (3387934 + 51018336 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 32 1099511627776 3387934 51018336 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (3387934 + 51018336 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 32 1099511627776 3387934 51018336 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (3387934 + 51018336 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 32 1099511627776 3387934 51018336 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (3387934 + 51018336 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 32 1099511627776 3387934 51018336 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (3387934 + 51018336 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 1594323 4782969 3387934 51018336 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (3387934 + 51018336 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 1594323 4782969 3387934 51018336 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (3387934 + 51018336 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 3387934 51018336 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (3387934 + 51018336 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 32 8192 3387934 51018336 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank0 : W (3387934 + 51018336 * k) ≤ 1 * (3387934 + 51018336 * k) := by
    have hOld : extendedTriplingWeight (3387934 + 51018336 * k) = (3387934 + 51018336 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank0) (extendedTriplingWeight_ge _)
    have hFree : (3387934 + 51018336 * k) % 4 ≠ 1 ∨ (3 * (3387934 + 51018336 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 3387934 51018336 k 1 (by decide) (by decide) (by decide))
    have hExit : (3387934 + 51018336 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 32 262144 3387934 51018336 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict0 : W (3387934 + 51018336 * k) < W (20053990 + 301989888 * k) :=
    lt_of_le_of_lt hLiftRank0 (lt_of_lt_of_le
      (triplingBudget_scaledLt 3387934 51018336 20053990 301989888 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos0 : 0 < (3387934 + 51018336 * k) := by omega
  have hMod0 : (3387934 + 51018336 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare0 := hbelow (3387934 + 51018336 * k) hPos0 hMod0 hStrict0
  rw [triplingBudget_Q 3387934 51018336 k (by decide)] at hCompare0
  have hRank1 : extendedTriplingWeight (10707544 + 161243136 * k) ≤ 1 * (10707544 + 161243136 * k) := by
    have hRule0 : (10707544 + 161243136 * k) % 1099511627776 ≠ 0 :=
      triplingBudget_ruleNever 8192 1099511627776 10707544 161243136 k 0
        (by decide) (by decide) (by decide)
    have hRule1 : (10707544 + 161243136 * k) % 1099511627776 ≠ 1099511627775 :=
      triplingBudget_ruleNever 8192 1099511627776 10707544 161243136 k 1099511627775
        (by decide) (by decide) (by decide)
    have hRule2 : (10707544 + 161243136 * k) % 1099511627776 ≠ 1099511627768 :=
      triplingBudget_ruleNever 8192 1099511627776 10707544 161243136 k 1099511627768
        (by decide) (by decide) (by decide)
    have hRule3 : (10707544 + 161243136 * k) % 1099511627776 ≠ 1099511627759 :=
      triplingBudget_ruleNever 8192 1099511627776 10707544 161243136 k 1099511627759
        (by decide) (by decide) (by decide)
    have hRule4 : (10707544 + 161243136 * k) % 4782969 ≠ 4782952 :=
      triplingBudget_ruleNever 19683 4782969 10707544 161243136 k 4782952
        (by decide) (by decide) (by decide)
    have hRule5 : (10707544 + 161243136 * k) % 4782969 ≠ 1 :=
      triplingBudget_ruleNever 19683 4782969 10707544 161243136 k 1
        (by decide) (by decide) (by decide)
    have hRule6 : (10707544 + 161243136 * k) % 16 ≠ 1 :=
      triplingBudget_ruleNever 16 16 10707544 161243136 k 1
        (by decide) (by decide) (by decide)
    have hRule7 : (10707544 + 161243136 * k) % 8192 ≠ 2031 :=
      triplingBudget_ruleNever 8192 8192 10707544 161243136 k 2031
        (by decide) (by decide) (by decide)
    simp only [extendedTriplingWeight, hRule0, hRule1, hRule2, hRule3, hRule4, hRule5, hRule6, hRule7, ite_true, ite_false] <;> first
    | omega
    | split_ifs <;> omega
  have hLiftRank1 : W (10707544 + 161243136 * k) ≤ 1 * (10707544 + 161243136 * k) := by
    have hOld : extendedTriplingWeight (10707544 + 161243136 * k) = (10707544 + 161243136 * k) := by
      exact le_antisymm (by simpa only [one_mul] using hRank1) (extendedTriplingWeight_ge _)
    have hFree : (10707544 + 161243136 * k) % 4 ≠ 1 ∨ (3 * (10707544 + 161243136 * k) + 1) % 512 = 128 := by
      exact Or.inl (triplingBudget_ruleNever 4 4 10707544 161243136 k 1 (by decide) (by decide) (by decide))
    have hExit : (10707544 + 161243136 * k) % 262144 ≠ 194543 :=
      triplingBudget_ruleNever 8192 262144 10707544 161243136 k 194543
        (by decide) (by decide) (by decide)
    simpa only [one_mul] using hcompat.2.2 _ hOld hFree hExit
  have hStrict1 : W (10707544 + 161243136 * k) < W (20053990 + 301989888 * k) :=
    lt_of_le_of_lt hLiftRank1 (lt_of_lt_of_le
      (triplingBudget_scaledLt 10707544 161243136 20053990 301989888 1 1 k (by decide) (by decide)) (hTargetRank.trans (hcompat.1 _)))
  have hPos1 : 0 < (10707544 + 161243136 * k) := by omega
  have hMod1 : (10707544 + 161243136 * k) % 9 = 1 := by
    rw [triplingBudget_mod _ _ _ _ (by decide)] <;> decide
  have hCompare1 := hbelow (10707544 + 161243136 * k) hPos1 hMod1 hStrict1
  rw [triplingBudget_Q 10707544 161243136 k (by decide)] at hCompare1
  have hLeft0 : shortcutStep^[20] (20053990 + 301989888 * k) = (3387934 + 51018336 * k) := by
    exact triplingBudget_affine 20 20053990 288 3387934 51018336 301989888 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight0 : shortcutStep^[0] (3387934 + 51018336 * k) = (3387934 + 51018336 * k) := by
    exact triplingBudget_affine 0 3387934 51018336 3387934 51018336 51018336 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft2 : shortcutStep^[0] (30491405 + 459165024 * k) = (30491405 + 459165024 * k) := by
    exact triplingBudget_affine 0 30491405 459165024 30491405 459165024 459165024 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight2 : shortcutStep^[8] (96367895 + 1451188224 * k) = (30491405 + 459165024 * k) := by
    exact triplingBudget_affine 8 96367895 5668704 30491405 459165024 1451188224 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hLeft4 : shortcutStep^[7] (10707544 + 161243136 * k) = (2258624 + 34012224 * k) := by
    exact triplingBudget_affine 7 10707544 1259712 2258624 34012224 161243136 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hRight4 : shortcutStep^[19] (180485909 + 2717908992 * k) = (2258624 + 34012224 * k) := by
    exact triplingBudget_affine 19 180485909 5184 2258624 34012224 2717908992 k
      (by decide)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  rw [triplingBudget_Q 20053990 301989888 k (by decide)]
  calc
    P (20053990 + 301989888 * k) ↔ P (3387934 + 51018336 * k) := (triplingBudget_label hp hLeft0).trans (triplingBudget_label hp hRight0).symm
    _ ↔ P (30491405 + 459165024 * k) := hCompare0
    _ ↔ P (96367895 + 1451188224 * k) := (triplingBudget_label hp hLeft2).trans (triplingBudget_label hp hRight2).symm
    _ ↔ P (10707544 + 161243136 * k) := hCompare1.symm
    _ ↔ P (180485909 + 2717908992 * k) := (triplingBudget_label hp hLeft4).trans (triplingBudget_label hp hRight4).symm

private theorem jointTripling_atChartBase {P : ℕ → Prop} {W : ℕ → ℕ} {a b : ℕ} (h : a = b)
    (hc : TriplingAgreementBelowWith W P a → (P a ↔ P (9 * a - 1)))
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  subst b
  exact hc hbelow

private theorem jointTripling_dyadicChart {b d a : ℕ} (h9 : b % 9 = 1)
    (hd : 2 ^ 40 ∣ b + d) (ha : a < 9895604649984)
    (ha9 : a % 9 = 1) (had : 2 ^ 40 ∣ a + d) :
    a + 9895604649984 * (b / 9895604649984) = b := by
  have hshift : Nat.ModEq (2 ^ 40) (b + d) (a + d) :=
    (Nat.mod_eq_zero_of_dvd hd).trans (Nat.mod_eq_zero_of_dvd had).symm
  have hmod : Nat.ModEq (9 * 2 ^ 40) b a :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp
      ⟨h9.trans ha9.symm, Nat.ModEq.add_right_cancel' d hshift⟩
  change b % 9895604649984 = a % 9895604649984 at hmod
  rw [Nat.mod_eq_of_lt ha] at hmod
  rw [← hmod]
  exact Nat.mod_add_div b 9895604649984

private theorem jointTripling_exceptionalCofactor (k : ℕ)
    (h : (7077862 + 7077888 * k) % 4782969 = 1) :
    (k + 1) % 177147 = 160678 := by
  let q := (7077862 + 7077888 * k) / 4782969
  have hsum := Nat.mod_add_div (7077862 + 7077888 * k) 4782969
  rw [h] at hsum
  have hlin : 262144 * (k + 1) = 1 + 177147 * q := by dsimp [q]; omega
  have hmod : Nat.ModEq 177147 (262144 * (k + 1)) 1 := by
    change (262144 * (k + 1)) % 177147 = 1 % 177147
    rw [hlin, triplingBudget_mod _ _ _ _ (by decide)]
  have hinv : Nat.ModEq 177147 (262144 * 160678) 1 := by decide
  have hcancel : Nat.ModEq 177147 ((262144 * 160678) * (k + 1)) (k + 1) := by
    simpa only [one_mul] using hinv.mul (Nat.ModEq.refl (k + 1))
  have hprod : Nat.ModEq 177147 ((262144 * (k + 1)) * 160678) 160678 := by
    simpa only [one_mul] using hmod.mul (Nat.ModEq.refl 160678)
  rw [show (262144 * 160678) * (k + 1) = (262144 * (k + 1)) * 160678 by ring] at hcancel
  change Nat.ModEq 177147 (k + 1) 160678
  exact hcancel.symm.trans hprod

/-- The six charged families descend under the same weight. -/
private theorem triplingAgreement_of_extendedJointCharged {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {W : ℕ → ℕ}
    (hcompat : TriplingRaisedWeightCompatible W) {b : ℕ} (hb9 : b % 9 = 1)
    (hcharged : JointTriplingCharged b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  rcases hcharged with (h | h | h | h) | h | h
  · have he := jointTripling_dyadicChart (d := 0) (a := 4398046511104)
      hb9 (by simpa only [Nat.add_zero] using h) (by decide) (by decide) (by decide)
    exact jointTripling_atChartBase he (jointTriplingZeroChart hp hcompat _) hbelow
  · have he := jointTripling_dyadicChart (a := 9895604649976)
      hb9 h (by decide) (by decide) (by decide)
    exact jointTripling_atChartBase he (jointTriplingMinusEightChart hp hcompat _) hbelow
  · have he := jointTripling_dyadicChart (a := 9895604649967)
      hb9 h (by decide) (by decide) (by decide)
    exact jointTripling_atChartBase he (jointTriplingMinusSeventeenChart hp hcompat _) hbelow
  · have he := jointTripling_dyadicChart (a := 8796093022207)
      hb9 h (by decide) (by decide) (by decide)
    exact jointTripling_atChartBase he (jointTriplingMinusOneChart hp hcompat _) hbelow
  · by_cases hb1 : b = 1
    · subst b
      change P 1 ↔ P 8
      exact (triplingBudget_label hp (n := 3) (a := 8) (x := 1) (by decide)).symm
    · have hdiv := Nat.mod_add_div b 4782969
      rw [h] at hdiv
      have he : 4782970 + 4782969 * (b / 4782969 - 1) = b := by omega
      exact jointTripling_atChartBase he (jointTriplingTernaryOneChart hp hcompat _) hbelow
  · let k := b / 4782969
    have he : 4782952 + 4782969 * k = b := by
      dsimp [k]
      rw [← h]
      exact Nat.mod_add_div b 4782969
    refine jointTripling_atChartBase he ?_ hbelow
    by_cases hv : (7077862 + 7077888 * k) % 4782969 = 1
    · let j := (k + 1) / 177147
      have hs := Nat.mod_add_div (k + 1) 177147
      rw [jointTripling_exceptionalCofactor k hv] at hs
      have hbase : 768517892965 + 847288609443 * j = 4782952 + 4782969 * k := by
        dsimp [j]
        omega
      exact jointTripling_atChartBase hbase (jointTriplingTernaryExceptionalChart hp hcompat j)
    · exact jointTriplingTernaryRegularChart hp hcompat k hv

/-- The progressions discharged by the earlier weight also descend under the joint weight. -/
private theorem triplingAgreement_of_extendedBudgetProgression {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {W : ℕ → ℕ}
    (hcompat : TriplingRaisedWeightCompatible W) {b : ℕ}
    (hb9 : b % 9 = 1) (hreserve : TriplingBudgetProgression b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  rcases hreserve with h | h | h | h | h | h | h | h
  · have he : 648518346341349589 + 648518346341351424 * (b / 648518346341351424) = b := by
      rw [← h]
      exact Nat.mod_add_div b _
    exact jointTripling_atChartBase he (jointTriplingReserveMinus1835 hp hcompat _) hbelow
  · have he : 648518346341350408 + 648518346341351424 * (b / 648518346341351424) = b := by
      rw [← h]
      exact Nat.mod_add_div b _
    exact jointTripling_atChartBase he (jointTriplingReserveMinus1016 hp hcompat _) hbelow
  · have he : 648518346341351317 + 648518346341351424 * (b / 648518346341351424) = b := by
      rw [← h]
      exact Nat.mod_add_div b _
    exact jointTripling_atChartBase he (jointTriplingReserveMinus107 hp hcompat _) hbelow
  · have he : 648518346341351056 + 648518346341351424 * (b / 648518346341351424) = b := by
      rw [← h]
      exact Nat.mod_add_div b _
    exact jointTripling_atChartBase he (jointTriplingReserveMinus368 hp hcompat _) hbelow
  · have he : 648518346341337043 + 648518346341351424 * (b / 648518346341351424) = b := by
      rw [← h]
      exact Nat.mod_add_div b _
    exact jointTripling_atChartBase he (jointTriplingReserveMinus14381 hp hcompat _) hbelow
  · have he : 9895604649922 + 9895604649984 * (b / 9895604649984) = b := by
      rw [← h]
      exact Nat.mod_add_div b _
    exact jointTripling_atChartBase he (jointTriplingReserveMinus62 hp hcompat _) hbelow
  · have hm := Nat.mod_mod_of_dvd b (show 4782969 ∣ 93703341895520256 by decide)
    rw [h] at hm
    exact triplingAgreement_of_extendedJointCharged hp hcompat hb9 (Or.inr (Or.inr hm.symm)) hbelow
  · have hm := Nat.mod_mod_of_dvd b (show 4782969 ∣ 4033621615344071609880576 by decide)
    rw [h] at hm
    exact triplingAgreement_of_extendedJointCharged hp hcompat hb9 (Or.inr (Or.inr hm.symm)) hbelow

/-- All charged and reserved families used by the extended induction. -/
def ExtendedTriplingCovered (b : ℕ) : Prop :=
  JointTriplingCharged b ∨ TriplingBudgetProgression b ∨ b % 144 = 1 ∨
    b % 73728 = 18415 ∨ b % 301989888 = 20053990

/-- The original chart paths survive any compatible weight increase. -/
theorem triplingAgreement_of_compatibleCoverage {P : ℕ → Prop} {W : ℕ → ℕ}
    (hcompat : TriplingRaisedWeightCompatible W)
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ} (hb9 : b % 9 = 1)
    (hcovered : ExtendedTriplingCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  rcases hcovered with h | h | h | h | h
  · exact triplingAgreement_of_extendedJointCharged hp hcompat hb9 h hbelow
  · exact triplingAgreement_of_extendedBudgetProgression hp hcompat hb9 h hbelow
  · by_cases hb1 : b = 1
    · subst b
      change P 1 ↔ P 8
      exact (triplingBudget_label hp (n := 3) (a := 8) (x := 1) (by decide)).symm
    · have hdiv := Nat.mod_add_div b 144
      rw [h] at hdiv
      have he : 145 + 144 * (b / 144 - 1) = b := by omega
      exact jointTripling_atChartBase he (extendedTriplingPositiveChart hp hcompat _) hbelow
  · have he : 18415 + 73728 * (b / 73728) = b := by
      rw [← h]
      exact Nat.mod_add_div b 73728
    exact jointTripling_atChartBase he (extendedTriplingSeventeenChart hp hcompat _) hbelow
  · have he : 20053990 + 301989888 * (b / 301989888) = b := by
      rw [← h]
      exact Nat.mod_add_div b 301989888
    exact jointTripling_atChartBase he (extendedTriplingTwentySixChart hp hcompat _) hbelow

/-- The original certificates and the two extra paired returns descend under one order. -/
theorem triplingAgreement_of_extendedCoverage {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ} (hb9 : b % 9 = 1)
    (hcovered : ExtendedTriplingCovered b) (hbelow : ExtendedTriplingAgreementBelow P b) :
    P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_compatibleCoverage extendedTriplingWeight_compatible hp hb9 hcovered hbelow

/-- Weighted induction with any compatible increase uses the same earlier charts. -/
theorem triplingAgreement_of_compatibleComplement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hcompat : TriplingRaisedWeightCompatible W)
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ ExtendedTriplingCovered b →
      TriplingAgreementBelowWith W P b → (P b ↔ P (9 * b - 1)))
    {b : ℕ} (hb : 0 < b) (hb9 : b % 9 = 1) : P b ↔ P (9 * b - 1) := by
  have all : ∀ k c : ℕ, W c = k → 0 < c → c % 9 = 1 → (P c ↔ P (9 * c - 1)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro c hweight hc hc9
      have hbelow : TriplingAgreementBelowWith W P c := by
        intro d hd hd9 hlt
        exact ih (W d) (hweight ▸ hlt) d rfl hd hd9
      by_cases hcovered : ExtendedTriplingCovered c
      · exact triplingAgreement_of_compatibleCoverage hcompat hp hc9 hcovered hbelow
      · exact hs c hc hc9 hcovered hbelow
  exact all (W b) b rfl hb hb9

/-- A descent on the remaining complement would settle every admissible comparison. -/
theorem triplingAgreement_of_extendedComplement {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ ExtendedTriplingCovered b →
      ExtendedTriplingAgreementBelow P b → (P b ↔ P (9 * b - 1)))
    {b : ℕ} (hb : 0 < b) (hb9 : b % 9 = 1) : P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_compatibleComplement extendedTriplingWeight_compatible hp hs hb hb9

/-- The remaining extended-rank step implies the official conjecture. -/
theorem collatz_of_extendedTriplingComplement
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ ExtendedTriplingCovered b →
      ExtendedTriplingAgreementBelow ReachesOne b → (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply collatz_of_shallow_weighted_tripling ?_ n hn
  intro b hb hb9 _ _
  exact triplingAgreement_of_extendedComplement hp hs hb hb9

#print axioms triplingAgreement_of_compatibleCoverage
#print axioms triplingAgreement_of_compatibleComplement
#print axioms triplingAgreement_of_extendedCoverage
#print axioms triplingAgreement_of_extendedComplement
#print axioms collatz_of_extendedTriplingComplement

end CollatzConjecture
