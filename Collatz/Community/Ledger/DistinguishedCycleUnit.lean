import Mathlib
import Collatz.Ledger.CycleFormula

/-!
# Distinguished units for coprime cycle shape

Audit N03 of norm-comparison.md: a Bezout combination of the units 2 and 3
is the unique simultaneous root associated to a coprime length and exponent sum.
No prime-modulus, field, or torsion hypothesis is used.
-/

namespace CollatzConjecture.DistinguishedCycleUnit

section Group
variable {G : Type*} [CommGroup G]

/-- The first simultaneous power identity for an arbitrary Bezout pair. -/
theorem bezout_first_power (a b : G) (k s : ℕ) (u v : ℤ)
    (hbez : (k : ℤ) * u + (s : ℤ) * v = 1) (hrel : a ^ s = b ^ k) :
    (a ^ u * b ^ v) ^ k = a := by
  have hrel' : a ^ (s : ℤ) = b ^ (k : ℤ) := by simpa using hrel
  calc
    (a ^ u * b ^ v) ^ k =
        a ^ ((k : ℤ) * u) * (b ^ (k : ℤ)) ^ v := by
      rw [mul_pow]
      simp only [← zpow_natCast, ← zpow_mul]
      congr 1 <;> congr 1 <;> ring
    _ = a ^ ((k : ℤ) * u) * (a ^ (s : ℤ)) ^ v := by rw [← hrel']
    _ = a ^ ((k : ℤ) * u + (s : ℤ) * v) := by rw [← zpow_mul, zpow_add]
    _ = a := by rw [hbez, zpow_one]

/-- The second simultaneous power identity for the same Bezout pair. -/
theorem bezout_second_power (a b : G) (k s : ℕ) (u v : ℤ)
    (hbez : (k : ℤ) * u + (s : ℤ) * v = 1) (hrel : a ^ s = b ^ k) :
    (a ^ u * b ^ v) ^ s = b := by
  have hrel' : a ^ (s : ℤ) = b ^ (k : ℤ) := by simpa using hrel
  calc
    (a ^ u * b ^ v) ^ s =
        (a ^ (s : ℤ)) ^ u * b ^ ((s : ℤ) * v) := by
      rw [mul_pow]
      simp only [← zpow_natCast, ← zpow_mul]
      congr 1 <;> congr 1 <;> ring
    _ = (b ^ (k : ℤ)) ^ u * b ^ ((s : ℤ) * v) := by rw [hrel']
    _ = b ^ ((k : ℤ) * u + (s : ℤ) * v) := by rw [← zpow_mul, zpow_add]
    _ = b := by rw [hbez, zpow_one]

/-- Every simultaneous root is the explicit Bezout combination. -/
theorem eq_bezout_of_powers (a b z : G) (k s : ℕ) (u v : ℤ)
    (hbez : (k : ℤ) * u + (s : ℤ) * v = 1)
    (hk : z ^ k = a) (hs : z ^ s = b) :
    z = a ^ u * b ^ v := by
  calc
    z = z ^ ((k : ℤ) * u + (s : ℤ) * v) := by rw [hbez, zpow_one]
    _ = (z ^ k) ^ u * (z ^ s) ^ v := by
      rw [zpow_add, zpow_mul, zpow_mul]
      simp only [zpow_natCast]
    _ = a ^ u * b ^ v := by rw [hk, hs]

/-- Coprime shape exponents give a unique simultaneous root in any commutative group. -/
theorem existsUnique_root (a b : G) (k s : ℕ) (hcop : Nat.Coprime k s)
    (hrel : a ^ s = b ^ k) :
    ∃! z : G, z ^ k = a ∧ z ^ s = b := by
  let u := Nat.gcdA k s
  let v := Nat.gcdB k s
  have hbez : (k : ℤ) * u + (s : ℤ) * v = 1 := by
    have h := (Nat.gcd_eq_gcd_ab k s).symm
    rw [show k.gcd s = 1 from hcop] at h
    exact h
  refine ⟨a ^ u * b ^ v,
    ⟨bezout_first_power a b k s u v hbez hrel,
      bezout_second_power a b k s u v hbez hrel⟩, ?_⟩
  intro z hz
  exact eq_bezout_of_powers a b z k s u v hbez hz.1 hz.2

end Group

#print axioms bezout_first_power
#print axioms bezout_second_power
#print axioms eq_bezout_of_powers
#print axioms existsUnique_root

/-- The modular version needs only two units satisfying the shape relation. -/
theorem existsUnique_modular_unit (D a b k s : ℕ)
    (ha : Nat.Coprime a D) (hb : Nat.Coprime b D)
    (hcop : Nat.Coprime k s) (hrel : (a : ZMod D) ^ s = (b : ZMod D) ^ k) :
    ∃! z : (ZMod D)ˣ,
      (z : ZMod D) ^ k = (a : ZMod D) ∧
      (z : ZMod D) ^ s = (b : ZMod D) := by
  let A : (ZMod D)ˣ := ((ZMod.isUnit_iff_coprime a D).mpr ha).unit
  let B : (ZMod D)ˣ := ((ZMod.isUnit_iff_coprime b D).mpr hb).unit
  have hA : (A : ZMod D) = (a : ZMod D) := IsUnit.unit_spec _
  have hB : (B : ZMod D) = (b : ZMod D) := IsUnit.unit_spec _
  have hrelU : A ^ s = B ^ k := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, hA, hB] using hrel
  obtain ⟨z, hz, huniq⟩ := existsUnique_root A B k s hcop hrelU
  refine ⟨z, ?_, ?_⟩
  · constructor
    · have h := congrArg (fun x : (ZMod D)ˣ => (x : ZMod D)) hz.1
      simpa only [Units.val_pow_eq_pow_val, hA] using h
    · have h := congrArg (fun x : (ZMod D)ˣ => (x : ZMod D)) hz.2
      simpa only [Units.val_pow_eq_pow_val, hB] using h
  · intro y hy
    apply huniq
    constructor
    · apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, hA] using hy.1
    · apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, hB] using hy.2

/-- The exact ledger denominator identity supplies the modular shape relation. -/
theorem cycle_modular_power_relation (w : List ℕ) (hd : 0 < cycleDenominator w) :
    (2 : ZMod (cycleDenominatorNat w)) ^ w.sum =
      (3 : ZMod (cycleDenominatorNat w)) ^ w.length := by
  have h := congrArg (fun n : ℕ => (n : ZMod (cycleDenominatorNat w)))
    (cycleDenominatorNat_add w hd)
  simpa using h.symm

/-- Audited claim N03 for every actual positive-denominator coprime cycle word. -/
theorem existsUnique_cycle_unit (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hcop : Nat.Coprime w.length w.sum) :
    ∃! z : (ZMod (cycleDenominatorNat w))ˣ,
      (z : ZMod (cycleDenominatorNat w)) ^ w.length = 2 ∧
      (z : ZMod (cycleDenominatorNat w)) ^ w.sum = 3 := by
  exact existsUnique_modular_unit (cycleDenominatorNat w) 2 3 w.length w.sum
    (cycleDenominatorNat_coprime_two w hd)
    (cycleDenominatorNat_coprime_three w hd) hcop (cycle_modular_power_relation w hd)

#print axioms existsUnique_modular_unit
#print axioms cycle_modular_power_relation
#print axioms existsUnique_cycle_unit


end CollatzConjecture.DistinguishedCycleUnit
