import Collatz.Ledger.CycleFormula

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace CollatzConjecture.Mod35Shape

/-- Reduction modulo the common twelve-step multiplicative period. -/
theorem pow_mod_twelve (a e : ℕ) (hperiod : a ^ 12 % 35 = 1) :
    a ^ e % 35 = a ^ (e % 12) % 35 := by
  have hp : (a ^ 12) ^ (e / 12) % 35 = 1 := by
    rw [Nat.pow_mod, hperiod]
    simp
  calc
    a ^ e % 35 = (a ^ (e % 12) * (a ^ 12) ^ (e / 12)) % 35 := by
      congr 1
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ = a ^ (e % 12) % 35 := by
      rw [Nat.mul_mod, hp]
      simp

private theorem residue_table :
    ∀ s k : Fin 12,
      (2 : ℕ) ^ s.val % 35 = (3 : ℕ) ^ k.val % 35 ↔
        s.val % 4 = (3 * k.val) % 4 ∧ (2 * s.val) % 6 = k.val % 6 := by
  decide

/-- The full mod35 compatibility condition consists of these two phase equations. -/
theorem modEq_iff (s k : ℕ) :
    Nat.ModEq 35 (2 ^ s) (3 ^ k) ↔
      Nat.ModEq 4 s (3 * k) ∧ Nat.ModEq 6 (2 * s) k := by
  change 2 ^ s % 35 = 3 ^ k % 35 ↔ s % 4 = (3 * k) % 4 ∧ (2 * s) % 6 = k % 6
  rw [pow_mod_twelve 2 s (by decide), pow_mod_twelve 3 k (by decide)]
  have ht := residue_table ⟨s % 12, Nat.mod_lt _ (by decide)⟩
    ⟨k % 12, Nat.mod_lt _ (by decide)⟩
  change (2 : ℕ) ^ (s % 12) % 35 = (3 : ℕ) ^ (k % 12) % 35 ↔
    (s % 12) % 4 = (3 * (k % 12)) % 4 ∧
      (2 * (s % 12)) % 6 = (k % 12) % 6 at ht
  have hs4 : (s % 12) % 4 = s % 4 := Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 12)
  have hk4 : (k % 12) % 4 = k % 4 := Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 12)
  have hs6 : (s % 12) % 6 = s % 6 := Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 12)
  have hk6 : (k % 12) % 6 = k % 6 := Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 12)
  have hk3 : (3 * (k % 12)) % 4 = (3 * k) % 4 := by
    calc
      _ = (3 % 4 * ((k % 12) % 4)) % 4 := Nat.mul_mod _ _ _
      _ = (3 % 4 * (k % 4)) % 4 := by rw [hk4]
      _ = _ := (Nat.mul_mod _ _ _).symm
  have hs2 : (2 * (s % 12)) % 6 = (2 * s) % 6 := by
    calc
      _ = (2 % 6 * ((s % 12) % 6)) % 6 := Nat.mul_mod _ _ _
      _ = (2 % 6 * (s % 6)) % 6 := by rw [hs6]
      _ = _ := (Nat.mul_mod _ _ _).symm
  rw [hs4, hk3, hs2, hk6] at ht
  exact ht

theorem even_of_modEq {s k : ℕ} (h : Nat.ModEq 35 (2 ^ s) (3 ^ k)) :
    Even k ∧ Even s := by
  have hp := (modEq_iff s k).mp h
  change s % 4 = (3 * k) % 4 ∧ (2 * s) % 6 = k % 6 at hp
  constructor <;> rw [Nat.even_iff] <;> omega

theorem not_modEq_of_coprime {s k : ℕ} (hc : Nat.Coprime k s) :
    ¬ Nat.ModEq 35 (2 ^ s) (3 ^ k) := by
  intro h
  obtain ⟨hk, hs⟩ := even_of_modEq h
  obtain ⟨a, ha⟩ := hk
  obtain ⟨b, hb⟩ := hs
  have htwo : 2 ∣ Nat.gcd k s :=
    Nat.dvd_gcd ⟨a, by omega⟩ ⟨b, by omega⟩
  have hgcd : Nat.gcd k s = 1 := hc
  rw [hgcd] at htwo
  norm_num at htwo

theorem not_dvd_sub_of_coprime {s k : ℕ} (hc : Nat.Coprime k s)
    (hsize : 3 ^ k ≤ 2 ^ s) : ¬ 35 ∣ 2 ^ s - 3 ^ k := by
  rintro ⟨t, ht⟩
  apply not_modEq_of_coprime hc
  change 2 ^ s % 35 = 3 ^ k % 35
  omega

/-- The obstruction applies to the ledger's actual natural cycle denominator. -/
theorem cycleDenominatorNat_not_dvd_of_coprime (w : List ℕ)
    (hd : 0 < cycleDenominator w) (hc : Nat.Coprime w.length w.sum) :
    ¬ 35 ∣ cycleDenominatorNat w := by
  have hsum := cycleDenominatorNat_add w hd
  change ¬ 35 ∣ 2 ^ w.sum - 3 ^ w.length
  exact not_dvd_sub_of_coprime hc (by omega)

/-- For the explicit shape (k,s)=(11g,19g), compatibility is exactly parity of g. -/
theorem family_modEq_iff (g : ℕ) :
    Nat.ModEq 35 (2 ^ (19 * g)) (3 ^ (11 * g)) ↔ Even g := by
  constructor
  · intro h
    have hk := (even_of_modEq h).1
    rw [Nat.even_iff] at hk ⊢
    omega
  · rintro ⟨t, ht⟩
    apply (modEq_iff (19 * g) (11 * g)).2
    change (19 * g) % 4 = (3 * (11 * g)) % 4 ∧
      (2 * (19 * g)) % 6 = (11 * g) % 6
    constructor <;> omega

theorem gcd_family (g : ℕ) : Nat.gcd (11 * g) (19 * g) = g := by
  rw [Nat.gcd_mul_right]
  norm_num

theorem family_power_growth (g : ℕ) (hg : 0 < g) :
    3 ^ (11 * g) < 2 ^ (19 * g) := by
  have hp (t : ℕ) : ((3 : ℕ) ^ 11) ^ (t + 1) < ((2 : ℕ) ^ 19) ^ (t + 1) := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      calc
        ((3 : ℕ) ^ 11) ^ ((t + 1) + 1) =
            ((3 : ℕ) ^ 11) ^ (t + 1) * (3 : ℕ) ^ 11 := by rw [pow_succ]
        _ < ((2 : ℕ) ^ 19) ^ (t + 1) * (3 : ℕ) ^ 11 :=
          Nat.mul_lt_mul_of_pos_right ih (by decide)
        _ ≤ ((2 : ℕ) ^ 19) ^ (t + 1) * (2 : ℕ) ^ 19 :=
          Nat.mul_le_mul_left _ (by decide)
        _ = ((2 : ℕ) ^ 19) ^ ((t + 1) + 1) := (pow_succ _ _).symm
  cases g with
  | zero => omega
  | succ g => simpa only [← pow_mul] using hp g

theorem family_dvd (g : ℕ) (hg : Even g) :
    35 ∣ 2 ^ (19 * g) - 3 ^ (11 * g) := by
  have hmod := (family_modEq_iff g).mpr hg
  change 2 ^ (19 * g) % 35 = 3 ^ (11 * g) % 35 at hmod
  apply Nat.dvd_of_mod_eq_zero
  omega

/-- Positive even gcd shapes are compatible with the exponent range and positive
 denominator. This asserts arithmetic shapes, not integral roots or cycle words. -/
theorem positive_family (g : ℕ) (hg : 0 < g) (heven : Even g) :
    Nat.gcd (11 * g) (19 * g) = g ∧
      11 * g < 19 * g ∧ 19 * g < 2 * (11 * g) ∧
      3 ^ (11 * g) < 2 ^ (19 * g) ∧
      35 ∣ 2 ^ (19 * g) - 3 ^ (11 * g) := by
  exact ⟨gcd_family g, by omega, by omega, family_power_growth g hg, family_dvd g heven⟩

/-- With a prescribed positive gcd g, such finite exponent shapes exist
exactly when g is even. No valuation or near-critical claim is included. -/
theorem exists_shape_iff_even (g : ℕ) (hg : 0 < g) :
    (∃ k s : ℕ, Nat.gcd k s = g ∧ k < s ∧ s < 2 * k ∧
      3 ^ k < 2 ^ s ∧ 35 ∣ 2 ^ s - 3 ^ k) ↔ Even g := by
  constructor
  · rintro ⟨k, s, hgcd, _, _, hpow, hdiv⟩
    have hmod : Nat.ModEq 35 (2 ^ s) (3 ^ k) := by
      change 2 ^ s % 35 = 3 ^ k % 35
      obtain ⟨t, ht⟩ := hdiv
      omega
    obtain ⟨hk, hs⟩ := even_of_modEq hmod
    obtain ⟨a, ha⟩ := hk
    obtain ⟨b, hb⟩ := hs
    have htwo : 2 ∣ Nat.gcd k s :=
      Nat.dvd_gcd ⟨a, by omega⟩ ⟨b, by omega⟩
    rw [hgcd] at htwo
    obtain ⟨t, ht⟩ := htwo
    exact ⟨t, by omega⟩
  · intro heven
    exact ⟨11 * g, 19 * g, positive_family g hg heven⟩

end CollatzConjecture.Mod35Shape

namespace CollatzConjecture.Mod35Shape

private theorem inverse_witness_pow_twelve :
    ∀ z w : ZMod 35, z * w = 1 → z ^ 12 = 1 := by
  decide

theorem unit_value_pow_twelve (z : (ZMod 35)ˣ) :
    (z : ZMod 35) ^ 12 = 1 :=
  inverse_witness_pow_twelve (z : ZMod 35) z.inv z.val_inv

theorem unit_pow_twelve (z : (ZMod 35)ˣ) : z ^ 12 = 1 := by
  apply Units.ext
  simpa using unit_value_pow_twelve z

private theorem residue_pow_reduce (z : ZMod 35) (hz : z ^ 12 = 1) (a : ℕ) :
    z ^ a = z ^ (a % 12) := by
  calc
    z ^ a = z ^ (a % 12 + 12 * (a / 12)) := congrArg (fun j => z ^ j) (by omega)
    _ = z ^ (a % 12) := by rw [pow_add, pow_mul, hz, one_pow, mul_one]

private theorem no_joint_two_three_finite :
    ∀ z : ZMod 35, ∀ a b : Fin 12, ¬(z ^ a.val = 2 ∧ z ^ b.val = 3) := by
  decide

private theorem no_joint_eight_twentyseven_finite :
    ∀ z : ZMod 35, ∀ a b : Fin 12, ¬(z ^ a.val = 8 ∧ z ^ b.val = 27) := by
  decide

theorem no_joint_generator_two_three (z : (ZMod 35)ˣ) (a b : ℕ) :
    ¬((z : ZMod 35) ^ a = 2 ∧ (z : ZMod 35) ^ b = 3) := by
  intro h
  have h12 := unit_value_pow_twelve z
  have ha : (z : ZMod 35) ^ (a % 12) = 2 :=
    (residue_pow_reduce (z : ZMod 35) h12 a).symm.trans h.1
  have hb : (z : ZMod 35) ^ (b % 12) = 3 :=
    (residue_pow_reduce (z : ZMod 35) h12 b).symm.trans h.2
  exact no_joint_two_three_finite (z : ZMod 35)
    ⟨a % 12, Nat.mod_lt _ (by decide)⟩ ⟨b % 12, Nat.mod_lt _ (by decide)⟩ ⟨ha, hb⟩

theorem no_joint_generator_eight_twentyseven (z : (ZMod 35)ˣ) (a b : ℕ) :
    ¬((z : ZMod 35) ^ a = 8 ∧ (z : ZMod 35) ^ b = 27) := by
  intro h
  have h12 := unit_value_pow_twelve z
  have ha : (z : ZMod 35) ^ (a % 12) = 8 :=
    (residue_pow_reduce (z : ZMod 35) h12 a).symm.trans h.1
  have hb : (z : ZMod 35) ^ (b % 12) = 27 :=
    (residue_pow_reduce (z : ZMod 35) h12 b).symm.trans h.2
  exact no_joint_eight_twentyseven_finite (z : ZMod 35)
    ⟨a % 12, Nat.mod_lt _ (by decide)⟩ ⟨b % 12, Nat.mod_lt _ (by decide)⟩ ⟨ha, hb⟩

def generatorFour : (ZMod 35)ˣ :=
  ⟨4, 9, by decide, by decide⟩

def generatorSixteen : (ZMod 35)ˣ :=
  ⟨16, 11, by decide, by decide⟩

theorem four_generator_certificate :
    (generatorFour : ZMod 35) ^ 1 = (2 : ZMod 35) ^ 2 ∧
      (generatorFour : ZMod 35) ^ 5 = (3 : ZMod 35) ^ 2 ∧
      (generatorFour : ZMod 35) ^ 6 = 1 ∧
      ∀ j : Fin 6, 0 < j.val → (generatorFour : ZMod 35) ^ j.val ≠ 1 := by
  decide

theorem sixteen_generator_certificate :
    (generatorSixteen : ZMod 35) ^ 1 = (2 : ZMod 35) ^ 4 ∧
      (generatorSixteen : ZMod 35) ^ 2 = (3 : ZMod 35) ^ 4 ∧
      (generatorSixteen : ZMod 35) ^ 3 = 1 ∧
      ∀ j : Fin 3, 0 < j.val → (generatorSixteen : ZMod 35) ^ j.val ≠ 1 := by
  decide

theorem two_minimal_period_twelve :
    (2 : ZMod 35) ^ 12 = 1 ∧
      ∀ j : Fin 12, 0 < j.val → (2 : ZMod 35) ^ j.val ≠ 1 := by
  decide

theorem eight_minimal_period_four :
    (8 : ZMod 35) ^ 4 = 1 ∧
      ∀ j : Fin 4, 0 < j.val → (8 : ZMod 35) ^ j.val ≠ 1 := by
  decide

end CollatzConjecture.Mod35Shape
