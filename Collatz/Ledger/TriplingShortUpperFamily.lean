import Collatz.Ledger.TriplingFiniteUpperComplement

namespace CollatzConjecture

/-- The cofactor stride preserves the admissible residue and the exact upper halving depth. -/
def triplingUpperFamilyStride (g : ℕ) : ℕ := 9 * 2 ^ (g + 1)

/-- A single exact seed propagates through the entire congruence family selected by its profile. -/
theorem triplingShortUpperFamily_lift {b d u g v : ℕ}
    (seed : TriplingFiniteUpperParameters b d u g v) (hb9 : b % 9 = 1) (k : ℕ) :
    (b + 2 ^ d * triplingUpperFamilyStride g * k) % 9 = 1 ∧
      TriplingFiniteUpperParameters
        (b + 2 ^ d * triplingUpperFamilyStride g * k) d
        (u + triplingUpperFamilyStride g * k) g
        (v + 18 * 3 ^ (triplingFiniteUpperPhase d u) * k) := by
  let m := triplingUpperFamilyStride g
  let D := triplingFiniteUpperPhase d u
  change (b + 2 ^ d * m * k) % 9 = 1 ∧
    TriplingFiniteUpperParameters (b + 2 ^ d * m * k) d (u + m * k) g (v + 18 * 3 ^ D * k)
  have h9 : 9 ∣ 2 ^ d * m * k := ⟨2 ^ d * 2 ^ (g + 1) * k, by dsimp [m, triplingUpperFamilyStride]; ring⟩
  have h4pow : 4 ∣ (2 : ℕ) ^ (g + 1) := by
    change (2 : ℕ) ^ 2 ∣ 2 ^ (g + 1)
    exact pow_dvd_pow 2 (by have := seed.halving_ge; omega)
  have h4 : 4 ∣ m * k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h4pow 9) k
  have h2 : 2 ∣ m * k := (by decide : (2 : ℕ) ∣ 4).trans h4
  have hu4 : (u + m * k) % 4 = u % 4 := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h4, add_zero, Nat.mod_mod]
  have hphase : triplingFiniteUpperPhase d (u + m * k) = D := by
    have hx4 : (3 ^ d * (u + m * k)) % 4 = (3 ^ d * u) % 4 := by
      rw [Nat.mul_mod (3 ^ d) (u + m * k) 4, hu4, ← Nat.mul_mod]
    simpa only [triplingFiniteUpperPhase, D, hx4]
  refine ⟨?_, ⟨seed.depth_le, ?_, ?_, seed.halving_ge, ?_, ?_⟩⟩
  · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h9, add_zero, Nat.mod_mod, hb9]
  · rw [seed.base]
    ring
  · rw [Nat.odd_iff, Nat.add_mod, Nat.mod_eq_zero_of_dvd h2, add_zero, Nat.mod_mod]
    exact Nat.odd_iff.mp seed.odd_u
  · rw [Nat.odd_iff, show 18 * 3 ^ D * k = 2 * (9 * 3 ^ D * k) by ring]
    have := Nat.odd_iff.mp seed.odd_v
    omega
  · rw [hphase]
    calc
      3 ^ D * (u + m * k) = 3 ^ D * u + 3 ^ D * (m * k) := by ring
      _ = (1 + 2 ^ g * v) + 3 ^ D * (m * k) := by rw [seed.upper]
      _ = 1 + 2 ^ g * (v + 18 * 3 ^ D * k) := by
        dsimp [m, triplingUpperFamilyStride]
        rw [pow_succ 2 g]
        ring

/-- A paid comparison joining the two normalized labels proves agreement at this base. -/
theorem triplingAgreement_of_shortUpperFamilyBudget {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b d u g v c : ℕ}
    (h : TriplingFiniteUpperParameters b d u g v)
    (hc : 0 < c) (hc9 : c % 9 = 1) (hcost : W c < W b)
    (hleft : P u ↔ P c) (hright : P (9 * c - 1) ↔ P v)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) :=
  (triplingFiniteUpper_comparison hp h).mpr (hleft.trans ((hbelow c hc hc9 hcost).trans hright))

#print axioms triplingShortUpperFamily_lift
#print axioms triplingAgreement_of_shortUpperFamilyBudget

end CollatzConjecture
