import Mathlib
import Collatz.Community.Ledger.DistinguishedCycleUnit

/-!
# Finite signed two-rank modular obstruction
The displacement is positive for the numerical bound. No primality, field,
or coprimality hypothesis is required for the arithmetic implication.
-/

namespace CollatzConjecture.TwoRankObstruction

/-- Raising the two congruences in opposite orders eliminates the common root. -/
theorem commute_power_congruence {g : ℕ} {z b ε : ℤ} {k a : ℕ}
    (hk : Int.ModEq (g : ℤ) (z ^ k) b)
    (ha : Int.ModEq (g : ℤ) (z ^ a) ε) :
    Int.ModEq (g : ℤ) (b ^ a) (ε ^ k) := by
  have h₁ := Int.ModEq.pow a hk
  have h₂ := Int.ModEq.pow k ha
  rw [← pow_mul] at h₁ h₂
  rw [Nat.mul_comm k a] at h₁
  exact h₁.symm.trans h₂

/-- Signed simultaneous powers give two exact divisibilities. -/
theorem signed_power_divisibilities {g k s a : ℕ} {z ε : ℤ}
    (hk : Int.ModEq (g : ℤ) (z ^ k) 2)
    (hs : Int.ModEq (g : ℤ) (z ^ s) 3)
    (ha : Int.ModEq (g : ℤ) (z ^ a) ε) :
    ((g : ℤ) ∣ (2 : ℤ) ^ a - ε ^ k) ∧
      ((g : ℤ) ∣ (3 : ℤ) ^ a - ε ^ s) := by
  exact ⟨Int.modEq_iff_dvd.mp (commute_power_congruence hk ha).symm,
    Int.modEq_iff_dvd.mp (commute_power_congruence hs ha).symm⟩

theorem signed_power_gcd {g k s a : ℕ} {z ε : ℤ}
    (hk : Int.ModEq (g : ℤ) (z ^ k) 2)
    (hs : Int.ModEq (g : ℤ) (z ^ s) 3)
    (ha : Int.ModEq (g : ℤ) (z ^ a) ε) :
    g ∣ Int.gcd ((2 : ℤ) ^ a - ε ^ k) ((3 : ℤ) ^ a - ε ^ s) := by
  obtain ⟨h₂, h₃⟩ := signed_power_divisibilities hk hs ha
  rw [Int.gcd_def]
  exact Nat.dvd_gcd (Int.natCast_dvd.mp h₂) (Int.natCast_dvd.mp h₃)

/-- Powers of an integer sign are again signs. -/
theorem sign_pow {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (k : ℕ) :
    ε ^ k = 1 ∨ ε ^ k = -1 := by
  rcases hε with rfl | rfl
  · simp
  · exact neg_one_pow_eq_or ℤ k

/-- The size bound needs only the first signed power divisibility.
Positive displacement excludes the zero difference at a=0. -/
theorem size_bound_of_signed_divisor {g k a : ℕ} {ε : ℤ}
    (ha : 0 < a) (hε : ε = 1 ∨ ε = -1)
    (hdiv : (g : ℤ) ∣ (2 : ℤ) ^ a - ε ^ k) :
    g ≤ 2 ^ a + 1 := by
  have hsign := sign_pow hε k
  have hpow : (2 : ℤ) ≤ 2 ^ a := by
    calc
      (2 : ℤ) = 2 ^ (1 : ℕ) := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
  have hnonzero : (2 : ℤ) ^ a - ε ^ k ≠ 0 := by
    rcases hsign with h | h <;> rw [h] <;> omega
  have hle : g ≤ ((2 : ℤ) ^ a - ε ^ k).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_le_of_dvd_ne_zero hdiv hnonzero
  have hsignabs : (ε ^ k).natAbs = 1 := by
    rcases sign_pow hε k with h | h <;> rw [h] <;> norm_num
  calc
    g ≤ ((2 : ℤ) ^ a - ε ^ k).natAbs := hle
    _ ≤ ((2 : ℤ) ^ a).natAbs + (ε ^ k).natAbs :=
      Int.natAbs_sub_le _ _
    _ = 2 ^ a + 1 := by simp [Int.natAbs_pow, hsignabs]

/-- The sign disappears after doubling the displacement. -/
theorem doubled_power_gcd {g k s a : ℕ} {z ε : ℤ}
    (hε : ε = 1 ∨ ε = -1)
    (hk : Int.ModEq (g : ℤ) (z ^ k) 2)
    (hs : Int.ModEq (g : ℤ) (z ^ s) 3)
    (ha : Int.ModEq (g : ℤ) (z ^ a) ε) :
    g ∣ Nat.gcd (2 ^ (2 * a) - 1) (3 ^ (2 * a) - 1) := by
  have hε₂ : ε ^ (2 : ℕ) = 1 := by rcases hε with rfl | rfl <;> norm_num
  have ha₂ : Int.ModEq (g : ℤ) (z ^ (2 * a)) 1 := by
    have h := Int.ModEq.pow 2 ha
    rw [← pow_mul, Nat.mul_comm a 2, hε₂] at h
    exact h
  obtain ⟨h₂, h₃⟩ := signed_power_divisibilities hk hs ha₂
  simp only [one_pow] at h₂ h₃
  have hcast₂ : ((2 ^ (2 * a) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (2 * a) - 1 := by
    rw [Int.natCast_sub (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) (2 * a)))]
    norm_num
  have hcast₃ : ((3 ^ (2 * a) - 1 : ℕ) : ℤ) = (3 : ℤ) ^ (2 * a) - 1 := by
    rw [Int.natCast_sub (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (3 : ℕ)) (2 * a)))]
    norm_num
  rw [← hcast₂] at h₂
  rw [← hcast₃] at h₃
  exact Nat.dvd_gcd (Int.natCast_dvd_natCast.mp h₂) (Int.natCast_dvd_natCast.mp h₃)

/-- All finite conclusions of the signed two-rank restriction. -/
def Conclusion (g k s a : ℕ) (ε : ℤ) : Prop :=
  ((g : ℤ) ∣ (2 : ℤ) ^ a - ε ^ k) ∧
  ((g : ℤ) ∣ (3 : ℤ) ^ a - ε ^ s) ∧
  g ∣ Int.gcd ((2 : ℤ) ^ a - ε ^ k) ((3 : ℤ) ^ a - ε ^ s) ∧
  g ≤ 2 ^ a + 1 ∧
  g ∣ Nat.gcd (2 ^ (2 * a) - 1) (3 ^ (2 * a) - 1)

/-- Congruence form, valid also at composite and unit moduli. -/
theorem obstruction_of_modEq {g k s a : ℕ} {z ε : ℤ}
    (ha : 0 < a) (hε : ε = 1 ∨ ε = -1)
    (hk : Int.ModEq (g : ℤ) (z ^ k) 2)
    (hs : Int.ModEq (g : ℤ) (z ^ s) 3)
    (hz : Int.ModEq (g : ℤ) (z ^ a) ε) :
    Conclusion g k s a ε := by
  obtain ⟨h₂, h₃⟩ := signed_power_divisibilities hk hs hz
  exact ⟨h₂, h₃, signed_power_gcd hk hs hz,
    size_bound_of_signed_divisor ha hε h₂, doubled_power_gcd hε hk hs hz⟩

/-- The original signed integer divisibility formulation. -/
theorem obstruction_of_divisibility {g k s a : ℕ} {z ε : ℤ}
    (ha : 0 < a) (hε : ε = 1 ∨ ε = -1)
    (hk : (g : ℤ) ∣ z ^ k - 2)
    (hs : (g : ℤ) ∣ z ^ s - 3)
    (hz : (g : ℤ) ∣ z ^ a - ε) :
    Conclusion g k s a ε := by
  exact obstruction_of_modEq ha hε
    (Int.modEq_iff_dvd.mpr hk).symm
    (Int.modEq_iff_dvd.mpr hs).symm
    (Int.modEq_iff_dvd.mpr hz).symm

/-- A ring-residue version; neither the residue nor the modulus is assumed prime. -/
theorem obstruction_of_modular_powers {g k s a : ℕ} (z : ZMod g) {ε : ℤ}
    (ha : 0 < a) (hε : ε = 1 ∨ ε = -1)
    (hk : z ^ k = 2) (hs : z ^ s = 3) (hz : z ^ a = (ε : ZMod g)) :
    Conclusion g k s a ε := by
  obtain ⟨Z, hZ⟩ := ZMod.intCast_surjective z
  have hK : Int.ModEq (g : ℤ) (Z ^ k) 2 := by
    apply (ZMod.intCast_eq_intCast_iff (Z ^ k) 2 g).mp
    simpa only [Int.cast_pow, Int.cast_ofNat, hZ] using hk
  have hS : Int.ModEq (g : ℤ) (Z ^ s) 3 := by
    apply (ZMod.intCast_eq_intCast_iff (Z ^ s) 3 g).mp
    simpa only [Int.cast_pow, Int.cast_ofNat, hZ] using hs
  have hA : Int.ModEq (g : ℤ) (Z ^ a) ε := by
    apply (ZMod.intCast_eq_intCast_iff (Z ^ a) ε g).mp
    simpa only [Int.cast_pow, hZ] using hz
  exact obstruction_of_modEq ha hε hK hS hA

/-- Direct compatibility with the unit-valued distinguished-root API. -/
theorem obstruction_of_unit_powers {g k s a : ℕ} (z : (ZMod g)ˣ) {ε : ℤ}
    (ha : 0 < a) (hε : ε = 1 ∨ ε = -1)
    (hk : (z : ZMod g) ^ k = 2) (hs : (z : ZMod g) ^ s = 3)
    (hz : (z : ZMod g) ^ a = (ε : ZMod g)) :
    Conclusion g k s a ε :=
  obstruction_of_modular_powers (z : ZMod g) ha hε hk hs hz

/-- The actual cycle-word powers are derived from the previously checked
distinguished-unit construction, rather than introduced as unexplained inputs. -/
theorem exists_cycle_unit_with_obstruction (w : List ℕ)
    (hd : 0 < cycleDenominator w) (hcop : Nat.Coprime w.length w.sum) :
    ∃ z : (ZMod (cycleDenominatorNat w))ˣ,
      (z : ZMod (cycleDenominatorNat w)) ^ w.length = 2 ∧
      (z : ZMod (cycleDenominatorNat w)) ^ w.sum = 3 ∧
      ∀ (a : ℕ) (ε : ℤ), 0 < a → (ε = 1 ∨ ε = -1) →
        (z : ZMod (cycleDenominatorNat w)) ^ a = (ε : ZMod (cycleDenominatorNat w)) →
        Conclusion (cycleDenominatorNat w) w.length w.sum a ε := by
  obtain ⟨z, hz, _⟩ := DistinguishedCycleUnit.existsUnique_cycle_unit w hd hcop
  refine ⟨z, hz.1, hz.2, ?_⟩
  intro a ε ha hε hshift
  exact obstruction_of_unit_powers z ha hε hz.1 hz.2 hshift

/-- Positive displacement is essential for the numerical conclusion. -/
theorem zero_displacement_counterexample :
    ((5 : ℤ) ∣ (3 : ℤ) ^ (3 : ℕ) - 2) ∧
    ((5 : ℤ) ∣ (3 : ℤ) ^ (5 : ℕ) - 3) ∧
    ((5 : ℤ) ∣ (3 : ℤ) ^ (0 : ℕ) - 1) ∧
    ¬((5 : ℕ) ≤ 2 ^ (0 : ℕ) + 1) := by
  norm_num

end CollatzConjecture.TwoRankObstruction
