import Collatz.Community.Ledger.TriplingBareNegativeOne48

namespace CollatzConjecture.NegativeFloorBinarySection

open private halves minus_run from Collatz.Community.Ledger.TriplingBareNegativeOne48

/-- The normalized negative floor on every ternary unit at grade `G` and above. -/
def Floor (P : ℕ → Prop) (G : ℕ) : Prop :=
  ∀ s u : ℕ, 0 < u → ¬ 3 ∣ u → (P (3 ^ (G + s) * u - 1) ↔ P u)

/-- The binary section with `G` trailing ones and the next `L` digits zero. -/
def column (P : ℕ → Prop) (G L n : ℕ) : Prop :=
  P (2 ^ (G + L) * n + (2 ^ G - 1))

/-- The floor identifies `P x` with one value of the binary column after a dyadic shift. -/
theorem section_relay {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) {G L k x : ℕ}
    (floor : Floor P G) (_hx : 0 < x) (hL : L ≤ k) (hd : 3 ^ G ∣ 2 ^ k * x + 1) :
    P x ↔ column P G L (2 ^ (k - L) * x) := by
  obtain ⟨v, hv⟩ := hd
  have hv0 : v ≠ 0 := fun hz => by simp [hz] at hv
  have hfinite : FiniteMultiplicity (3 : ℕ) v :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero hv0⟩
  obtain ⟨u, hfactor, hu⟩ := hfinite.exists_eq_pow_mul_and_not_dvd
  let s := multiplicity (3 : ℕ) v
  change v = 3 ^ s * u at hfactor
  have hu0 : 0 < u := Nat.pos_of_ne_zero (fun h => hu (by simp [h]))
  have hunit : 2 ^ k * x + 1 = 3 ^ (G + s) * u := by
    rw [hv, hfactor, pow_add, mul_assoc]
  have hleft : P (2 ^ k * x) ↔ P u := by
    simpa only [← hunit, Nat.add_sub_cancel] using floor s u hu0 hu
  have hright : P (3 ^ G * (2 ^ k * x + 1) - 1) ↔ P u := by
    rw [hunit, ← mul_assoc, ← pow_add]
    exact floor (G + s) u hu0 hu
  have hcolumn : 2 ^ (G + L) * (2 ^ (k - L) * x) + (2 ^ G - 1) =
      2 ^ G * (2 ^ k * x + 1) - 1 := by
    rw [← mul_assoc, ← pow_add, Nat.add_assoc, Nat.add_sub_of_le hL, pow_add, mul_assoc, mul_add,
      mul_one]
    have hG : 0 < (2 : ℕ) ^ G := by positivity
    omega
  rw [column, hcolumn]
  have hp_all (n : ℕ) : P n ↔ P (shortcutStep n) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h, shortcutStep]
    · exact hp n h
  exact (halves hp_all k x).symm.trans
    (hleft.trans (hright.symm.trans (minus_run hp_all G _ (Nat.zero_lt_succ _)).symm))

end CollatzConjecture.NegativeFloorBinarySection
