import Collatz.Ledger.CycleCertificates

/-!
# Actual normalized prefix residues and complementary arcs

The inverse of three is a unit, including over composite residue rings.
The identities below do not assume integral phases or primitive words.
-/

namespace CollatzConjecture.ArcPrefixResidues

universe u

variable {R : Type u} [CommRing R]

/-- Normalize a word numerator by the inverse of the ternary multiplier. -/
def prefixValue (three : Rˣ) (w : List ℕ) : R :=
  ((three⁻¹ : Rˣ) : R) ^ w.length * (wordNumerator w : R)

@[simp] theorem prefixValue_nil (three : Rˣ) : prefixValue three [] = 0 := by
  simp [prefixValue, wordNumerator]

theorem inverse_three_pow_cancel (three : Rˣ) (hthree : (three : R) = 3) (n : ℕ) :
    ((three⁻¹ : Rˣ) : R) ^ n * (3 : R) ^ n = 1 := by
  rw [← mul_pow, ← hthree, Units.inv_mul]
  simp

/-- The normalized difference across an appended arc. -/
theorem append_delta (three : Rˣ) (hthree : (three : R) = 3) (p u : List ℕ) :
    prefixValue three (p ++ u) - prefixValue three p =
      (2 : R) ^ p.sum * ((three⁻¹ : Rˣ) : R) ^ (p.length + u.length) *
        (wordNumerator u : R) := by
  simp only [prefixValue, wordNumerator_append, List.length_append,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  linear_combination
    (((three⁻¹ : Rˣ) : R) ^ p.length * (wordNumerator p : R)) *
      inverse_three_pow_cancel three hthree u.length

theorem append_singleton_delta (three : Rˣ) (hthree : (three : R) = 3)
    (p : List ℕ) (a : ℕ) :
    prefixValue three (p ++ [a]) - prefixValue three p =
      (2 : R) ^ p.sum * ((three⁻¹ : Rˣ) : R) ^ (p.length + 1) := by
  simpa [wordNumerator] using append_delta three hthree p [a]

/-- The total minus the forward increment is a multiple of the complementary numerator. -/
theorem complementary_delta (three : Rˣ) (hthree : (three : R) = 3)
    (p u v : List ℕ)
    (hcycle : (2 : R) ^ (p ++ u ++ v).sum = (3 : R) ^ (p ++ u ++ v).length) :
    prefixValue three (p ++ u ++ v) -
        (prefixValue three (p ++ u) - prefixValue three p) =
      (2 : R) ^ (p.sum + u.sum) *
        ((three⁻¹ : Rˣ) : R) ^ ((p ++ u ++ v).length + p.length) *
        (wordNumerator (v ++ p) : R) := by
  have hleft :
      prefixValue three (p ++ u ++ v) -
          (prefixValue three (p ++ u) - prefixValue three p) =
        prefixValue three p +
          (2 : R) ^ (p.sum + u.sum) *
            ((three⁻¹ : Rˣ) : R) ^ (p ++ u ++ v).length *
            (wordNumerator v : R) := by
    have ht := append_delta three hthree (p ++ u) v
    simp only [List.append_assoc, List.length_append, List.sum_append, Nat.add_assoc] at ht ⊢
    linear_combination ht
  have hperiod := inverse_three_pow_cancel three hthree (p ++ u ++ v).length
  rw [← hcycle] at hperiod
  have hcycle_inv :
      ((three⁻¹ : Rˣ) : R) ^ (p ++ u ++ v).length *
          (2 : R) ^ (p.sum + u.sum) * (2 : R) ^ v.sum = 1 := by
    convert hperiod using 1
    simp only [List.sum_append, pow_add]
    ring
  have hc := inverse_three_pow_cancel three hthree p.length
  have hright :
      (2 : R) ^ (p.sum + u.sum) *
          ((three⁻¹ : Rˣ) : R) ^ ((p ++ u ++ v).length + p.length) *
          (wordNumerator (v ++ p) : R) =
        prefixValue three p +
          (2 : R) ^ (p.sum + u.sum) *
            ((three⁻¹ : Rˣ) : R) ^ (p ++ u ++ v).length *
            (wordNumerator v : R) := by
    simp only [prefixValue, wordNumerator_append, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, pow_add]
    simp only [pow_add] at hcycle_inv
    linear_combination
      ((2 : R) ^ p.sum * (2 : R) ^ u.sum *
        ((three⁻¹ : Rˣ) : R) ^ (p ++ u ++ v).length * (wordNumerator v : R)) * hc +
      (((three⁻¹ : Rˣ) : R) ^ p.length * (wordNumerator p : R)) * hcycle_inv
  exact hleft.trans hright.symm


theorem modulus_coprime_two {w : List ℕ} {m : ℕ}
    (hd : 0 < cycleDenominator w) (hm : m ∣ cycleDenominatorNat w) :
    Nat.Coprime 2 m :=
  (cycleDenominatorNat_coprime_two w hd).coprime_dvd_right hm

theorem modulus_coprime_three {w : List ℕ} {m : ℕ}
    (hd : 0 < cycleDenominator w) (hm : m ∣ cycleDenominatorNat w) :
    Nat.Coprime 3 m :=
  (cycleDenominatorNat_coprime_three w hd).coprime_dvd_right hm

theorem multiplier_closure {w : List ℕ} {m : ℕ}
    (hd : 0 < cycleDenominator w) (hm : m ∣ cycleDenominatorNat w) :
    (2 : ZMod m) ^ w.sum = (3 : ZMod m) ^ w.length := by
  have hz := (ZMod.natCast_eq_zero_iff (cycleDenominatorNat w) m).mpr hm
  have h := congrArg (fun n : ℕ => (n : ZMod m)) (cycleDenominatorNat_add w hd)
  push_cast at h
  rw [hz, zero_add] at h
  exact h.symm


/-- The source note's normalized cumulative residue, constructed using the
actual unit represented by three modulo the given modulus. -/
def prefixResidue {m : ℕ} (hthree : Nat.Coprime 3 m) (w : List ℕ) : ZMod m :=
  prefixValue (ZMod.unitOfCoprime 3 hthree) w

theorem prefixResidue_nil {m : ℕ} (hthree : Nat.Coprime 3 m) :
    prefixResidue hthree [] = 0 := by
  simp [prefixResidue, prefixValue, wordNumerator]

theorem prefixResidue_append_delta {m : ℕ} (hthree : Nat.Coprime 3 m)
    (p u : List ℕ) :
    prefixResidue hthree (p ++ u) - prefixResidue hthree p =
      (2 : ZMod m) ^ p.sum *
        (((ZMod.unitOfCoprime 3 hthree)⁻¹ : (ZMod m)ˣ) : ZMod m) ^
          (p.length + u.length) * (wordNumerator u : ZMod m) := by
  exact append_delta (ZMod.unitOfCoprime 3 hthree)
    (ZMod.coe_unitOfCoprime 3 hthree) p u

theorem prefixResidue_append_singleton {m : ℕ} (hthree : Nat.Coprime 3 m)
    (p : List ℕ) (a : ℕ) :
    prefixResidue hthree (p ++ [a]) - prefixResidue hthree p =
      (2 : ZMod m) ^ p.sum *
        (((ZMod.unitOfCoprime 3 hthree)⁻¹ : (ZMod m)ˣ) : ZMod m) ^
          (p.length + 1) := by
  simpa [wordNumerator] using prefixResidue_append_delta hthree p [a]

theorem prefixResidue_delta_eq_zero_iff {m : ℕ}
    (htwo : Nat.Coprime 2 m) (hthree : Nat.Coprime 3 m) (p u : List ℕ) :
    prefixResidue hthree (p ++ u) - prefixResidue hthree p = 0 ↔
      m ∣ wordNumerator u := by
  have hunit2 : IsUnit (2 : ZMod m) := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
      (ZMod.unitOfCoprime 2 htwo).isUnit
  have hunit3 : IsUnit
      ((((ZMod.unitOfCoprime 3 hthree)⁻¹ : (ZMod m)ˣ) : ZMod m)) :=
    Units.isUnit _
  rw [prefixResidue_append_delta,
    ((hunit2.pow p.sum).mul (hunit3.pow (p.length + u.length))).mul_right_eq_zero,
    ZMod.natCast_eq_zero_iff]

theorem prefixResidue_complementary_delta {m : ℕ}
    (hthree : Nat.Coprime 3 m) (p u v : List ℕ)
    (hd : 0 < cycleDenominator (p ++ u ++ v))
    (hm : m ∣ cycleDenominatorNat (p ++ u ++ v)) :
    prefixResidue hthree (p ++ u ++ v) -
        (prefixResidue hthree (p ++ u) - prefixResidue hthree p) =
      (2 : ZMod m) ^ (p.sum + u.sum) *
        (((ZMod.unitOfCoprime 3 hthree)⁻¹ : (ZMod m)ˣ) : ZMod m) ^
          ((p ++ u ++ v).length + p.length) *
        (wordNumerator (v ++ p) : ZMod m) := by
  exact complementary_delta (ZMod.unitOfCoprime 3 hthree)
    (ZMod.coe_unitOfCoprime 3 hthree) p u v (multiplier_closure hd hm)

theorem prefixResidue_delta_eq_total_iff {m : ℕ}
    (hthree : Nat.Coprime 3 m) (p u v : List ℕ)
    (hd : 0 < cycleDenominator (p ++ u ++ v))
    (hm : m ∣ cycleDenominatorNat (p ++ u ++ v)) :
    prefixResidue hthree (p ++ u) - prefixResidue hthree p =
        prefixResidue hthree (p ++ u ++ v) ↔ m ∣ wordNumerator (v ++ p) := by
  have htwo := modulus_coprime_two hd hm
  have hunit2 : IsUnit (2 : ZMod m) := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
      (ZMod.unitOfCoprime 2 htwo).isUnit
  have hunit3 : IsUnit
      ((((ZMod.unitOfCoprime 3 hthree)⁻¹ : (ZMod m)ˣ) : ZMod m)) :=
    Units.isUnit _
  rw [eq_comm, ← sub_eq_zero, prefixResidue_complementary_delta hthree p u v hd hm,
    ((hunit2.pow (p.sum + u.sum)).mul
      (hunit3.pow ((p ++ u ++ v).length + p.length))).mul_right_eq_zero,
    ZMod.natCast_eq_zero_iff]

theorem prefixResidue_collision_iff_complementary_mismatch {m : ℕ}
    (hthree : Nat.Coprime 3 m) (p u v : List ℕ)
    (hd : 0 < cycleDenominator (p ++ u ++ v))
    (hm : m ∣ cycleDenominatorNat (p ++ u ++ v))
    (htau : prefixResidue hthree (p ++ u ++ v) ≠ 0) :
    ((prefixResidue hthree (p ++ u) - prefixResidue hthree p = 0) ∨
      (prefixResidue hthree (p ++ u) - prefixResidue hthree p =
        prefixResidue hthree (p ++ u ++ v))) ↔
      ¬ (m ∣ wordNumerator u ↔ m ∣ wordNumerator (v ++ p)) := by
  have hzero := prefixResidue_delta_eq_zero_iff (modulus_coprime_two hd hm)
    hthree p u
  have htotal := prefixResidue_delta_eq_total_iff hthree p u v hd hm
  have hne : ¬ ((m ∣ wordNumerator u) ∧ (m ∣ wordNumerator (v ++ p))) := by
    rintro ⟨hu, hv⟩
    apply htau
    exact ((htotal.mpr hv).symm).trans (hzero.mpr hu)
  rw [hzero, htotal]
  tauto

#print axioms prefixValue_nil
#print axioms inverse_three_pow_cancel
#print axioms append_delta
#print axioms append_singleton_delta
#print axioms complementary_delta
#print axioms modulus_coprime_two
#print axioms modulus_coprime_three
#print axioms multiplier_closure
#print axioms prefixResidue_nil
#print axioms prefixResidue_append_delta
#print axioms prefixResidue_append_singleton
#print axioms prefixResidue_delta_eq_zero_iff
#print axioms prefixResidue_complementary_delta
#print axioms prefixResidue_delta_eq_total_iff
#print axioms prefixResidue_collision_iff_complementary_mismatch

end CollatzConjecture.ArcPrefixResidues
