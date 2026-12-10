import Collatz.Community.Routes.TriplingDescent

/-!
# Wallet collapse on the deep band of the tripling descent

On the deep band `JointBranch k 2` (binary depth `5 ≤ d ≤ 39`, any ordering `k`) every base outside
`TriplingShallowAdaptiveCovered` has `extendedTriplingWeight b = b`. Hence every compatible raised weight `W`
(in particular `shallowAdaptiveTriplingWeight`) satisfies `W b = b` there, and the charged-class
funding premise `152 * b ≤ W b` is false on the whole band.
-/

namespace CollatzConjecture.TriplingDeepBandWallet

/-- Restatement of the foreign weight by `rfl` (no foreign equation lemma is generated). -/
private theorem extended_apply (n : ℕ) : extendedTriplingWeight n =
    (if n % 8192 = 2031 then 1048576 else if n % 16 = 1 then 1048576
      else if n % 4782969 = 1 then 1048576 else if n % 4782969 = 4782952 then 1048576
      else if n % 1099511627776 = 1099511627759 then 1048576
      else if n % 1099511627776 = 1099511627768 then 1048576
      else if n % 1099511627776 = 1099511627775 then 1048576
      else if n % 1099511627776 = 0 then 1048576 else 1) * n := rfl

/-- The dyadic shape of the deep band: `32 ∣ b` and `2^40 ∤ b`. -/
theorem deep_band_dyadic {k b : ℕ} (hbr : Routes.TriplingDescent.JointBranch k 2 b) :
    b % 32 = 0 ∧ b % 1099511627776 ≠ 0 := by
  obtain ⟨d, u, g, v, s, t, a, z, hP, -, -, -, -, -, -, -, hj⟩ := hbr
  have hd : 5 ≤ d := by
    rcases hj with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · omega
    · exact h
  have hd39 : d ≤ 39 := hP.depth_le
  have hb : b = 2 ^ d * u := hP.base
  have hu : u % 2 = 1 := Nat.odd_iff.mp hP.odd_u
  refine ⟨?_, ?_⟩
  · have h5 : (2 : ℕ) ^ 5 ∣ 2 ^ d := Nat.pow_dvd_pow 2 hd
    have h32 : (2 : ℕ) ^ 5 ∣ b := hb ▸ dvd_mul_of_dvd_left h5 u
    simpa using Nat.mod_eq_zero_of_dvd h32
  · intro h0
    have hdvd : (2 : ℕ) ^ d * 2 ^ (40 - d) ∣ 2 ^ d * u := by
      rw [← pow_add, show d + (40 - d) = 40 by omega, ← hb]
      exact Nat.dvd_of_mod_eq_zero (by simpa using h0)
    have h2 : (2 : ℕ) ^ (40 - d) ∣ u :=
      (mul_dvd_mul_iff_left (pow_ne_zero d (by norm_num : (2 : ℕ) ≠ 0))).mp hdvd
    have h2' : (2 : ℕ) ∣ u := (dvd_pow_self 2 (by omega : 40 - d ≠ 0)).trans h2
    omega

/-- On the deep band (any ordering `k`) outside the shallow adaptive coverage, the extended weight is
the identity. -/
theorem extended_eq_self {k b : ℕ} (hcov : ¬ TriplingShallowAdaptiveCovered b)
    (hbr : Routes.TriplingDescent.JointBranch k 2 b) : extendedTriplingWeight b = b := by
  obtain ⟨h32, h40⟩ := deep_band_dyadic hbr
  have t1 : b % 4782969 ≠ 1 := fun h => hcov (Or.inl (Or.inl (Or.inr (Or.inl h))))
  have t2 : b % 4782969 ≠ 4782952 := fun h => hcov (Or.inl (Or.inl (Or.inr (Or.inr h))))
  have r1 : b % 8192 ≠ 2031 := by omega
  have r2 : b % 16 ≠ 1 := by omega
  have r3 : b % 1099511627776 ≠ 1099511627759 := by omega
  have r4 : b % 1099511627776 ≠ 1099511627768 := by omega
  have r5 : b % 1099511627776 ≠ 1099511627775 := by omega
  rw [extended_apply, if_neg r1, if_neg r2, if_neg t1, if_neg t2, if_neg r3, if_neg r4,
    if_neg r5, if_neg h40, one_mul]

/-- Every compatible raised weight is the identity on the uncovered deep band, for all three orderings
`k` (upper first, tied, lower first). -/
theorem compatible_eq_self {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {k b : ℕ}
    (hcov : ¬ TriplingShallowAdaptiveCovered b)
    (hbr : Routes.TriplingDescent.JointBranch k 2 b) : W b = b := by
  have he := extended_eq_self hcov hbr
  obtain ⟨h32, -⟩ := deep_band_dyadic hbr
  refine le_antisymm (hw.2.2 b he (Or.inl (by omega)) (by omega)) ?_
  calc b = extendedTriplingWeight b := he.symm
    _ ≤ W b := hw.1 b

/-- The route weight collapses to the identity on the uncovered deep band. -/
theorem wallet_eq_self {b : ℕ} (hcov : ¬ TriplingShallowAdaptiveCovered b)
    (hbr : Routes.TriplingDescent.JointBranch 0 2 b) : shallowAdaptiveTriplingWeight b = b :=
  compatible_eq_self shallowAdaptiveTriplingWeight_compatible hcov hbr

/-- No compatible raised weight funds a `152 * b` price on the uncovered deep band. -/
theorem no_funding {W : ℕ → ℕ} {b : ℕ} (hw : TriplingRaisedWeightCompatible W)
    (hcov : ¬ TriplingShallowAdaptiveCovered b)
    (hbr : Routes.TriplingDescent.JointBranch 0 2 b) (pos : 0 < b) : ¬ (152 * b ≤ W b) := by
  rw [compatible_eq_self hw hcov hbr]
  omega

/-- The same collapse for every ordering `k` of the deep band. -/
theorem no_funding_any_order {W : ℕ → ℕ} {k b : ℕ} (hw : TriplingRaisedWeightCompatible W)
    (hcov : ¬ TriplingShallowAdaptiveCovered b)
    (hbr : Routes.TriplingDescent.JointBranch k 2 b) (pos : 0 < b) : ¬ (152 * b ≤ W b) := by
  rw [compatible_eq_self hw hcov hbr]
  omega

#print axioms deep_band_dyadic
#print axioms extended_eq_self
#print axioms compatible_eq_self
#print axioms wallet_eq_self
#print axioms no_funding
#print axioms no_funding_any_order

end CollatzConjecture.TriplingDeepBandWallet
