import Collatz.Community.Ledger.OneFamilyCashBelowOne
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement

namespace CollatzConjecture.OneFamilyCashClockProgression
open Function
open CollatzConjecture.OneFamilyCashBelowOne (signed_divisor)

private def twoUnit (m : ℕ) : (ZMod (3^m))ˣ :=
  ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 3).pow_right _)

private theorem two_pow_one_iff {m d : ℕ} (depth : 0<m) :
    twoUnit m ^ d = 1 ↔ 2*3^(m-1) ∣ d := by
  have unit : twoUnit m ^ d = 1 ↔ (2 : ZMod (3^m))^d = 1 := by
    rw [Units.ext_iff]
    simp [twoUnit, ZMod.coe_unitOfCoprime]
  have eq : (2 : ZMod (3^m))^d = 1 ↔ 3^m ∣ 2^d-1 := by
    rw [← Nat.cast_two, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (by positivity : 0<(2:ℕ)^d)))
  rw [unit,eq]
  by_cases zero : d=0
  · subst d
    simp
  rw [signed_divisor (Nat.pos_of_ne_zero zero) depth]
  constructor
  · rintro ⟨n,_,rfl,divides⟩
    exact Nat.mul_dvd_mul_left 2 divides
  · rintro ⟨n,rfl⟩
    rw [Nat.mul_assoc] at zero
    have pos : 0<3^(m-1)*n := Nat.pos_of_ne_zero (by
      intro h
      exact zero (by rw [h,Nat.mul_zero]))
    refine ⟨3^(m-1)*n, pos, by ring, ?_⟩
    exact dvd_mul_right _ _

theorem two_has_full_order {m : ℕ} (depth : 0<m) :
    orderOf (twoUnit m) = 2*3^(m-1) := by
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_iff_pow_eq_one.mpr ((two_pow_one_iff depth).mpr dvd_rfl)
  · exact (two_pow_one_iff depth).mp (pow_orderOf_eq_one _)

/-- Every unit target modulo `3^m` has one clock class for repeated powers of two. -/
theorem unit_clock_class {m : ℕ} (depth : 0<m) (b : (ZMod (3^m))ˣ) :
    ∃ k < 2*3^(m-1), ∀ d, twoUnit m ^ d = b ↔ d ≡ k [MOD 2*3^(m-1)] := by
  let _ : NeZero (3^m) := ⟨by positivity⟩
  let period := 2*3^(m-1)
  let f : Fin period → (ZMod (3^m))ˣ := fun i => twoUnit m ^ i.val
  have inj : Injective f := by
    intro i j eq
    have modEq := (pow_eq_pow_iff_modEq.mp eq)
    rw [two_has_full_order depth] at modEq
    exact Fin.ext (modEq.eq_of_lt_of_lt i.isLt j.isLt)
  have cards : Fintype.card (Fin period) = Fintype.card (ZMod (3^m))ˣ := by
    rw [Fintype.card_fin, ZMod.card_units_eq_totient, Nat.totient_prime_pow (by decide) depth]
    dsimp [period]
    omega
  obtain ⟨k,hk⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,cards⟩).surjective b
  refine ⟨k.val,k.isLt,?_⟩
  intro d
  rw [← hk]
  change twoUnit m ^ d = twoUnit m ^ k.val ↔ _
  rw [pow_eq_pow_iff_modEq,two_has_full_order depth]

/-- The literal signed-cutoff divisibility gives an exact clock progression
for every ternary depth, with no bound on the number of odd steps. -/
theorem signed_gain_clock_class {m G : ℕ} (depth : 0<m) (unitGain : Nat.Coprime G (3^m)) :
    ∃ k < 2*3^(m-1), ∀ d, 3^m ∣ G*2^d+1 ↔ d ≡ k [MOD 2*3^(m-1)] := by
  let a := ZMod.unitOfCoprime G unitGain
  let negOne : (ZMod (3^m))ˣ := ⟨-1,-1,by simp,by simp⟩
  obtain ⟨k,hk,h⟩ := unit_clock_class depth (a⁻¹*negOne)
  refine ⟨k,hk,?_⟩
  intro d
  rw [←h d]
  have mul_iff : a * twoUnit m ^ d = negOne ↔ twoUnit m ^ d = a⁻¹ * negOne := by
    constructor
    · intro h
      rw [← h,←mul_assoc,inv_mul_cancel,one_mul]
    · intro h
      rw [h,←mul_assoc,mul_inv_cancel,one_mul]
  rw [←mul_iff]
  symm
  rw [Units.ext_iff]
  change (a : ZMod (3^m)) * ((twoUnit m : (ZMod (3^m))ˣ) : ZMod (3^m))^d = -1 ↔ _
  rw [←add_eq_zero_iff_eq_neg]
  simp only [a,twoUnit,ZMod.coe_unitOfCoprime]
  have cast_eq : ((G*2^d+1 : ℕ) : ZMod (3^m)) = (G : ZMod (3^m))*((2 : ℕ) : ZMod (3^m))^d+1 := by
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
  rw [←cast_eq]
  exact ZMod.natCast_eq_zero_iff _ _

#print axioms two_has_full_order
#print axioms unit_clock_class
#print axioms signed_gain_clock_class
end CollatzConjecture.OneFamilyCashClockProgression
