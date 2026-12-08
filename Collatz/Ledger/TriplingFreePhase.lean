import Collatz.Ledger.GapTwoDyadicAdaptive

namespace CollatzConjecture

open Function

private theorem triplingFreePhase_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n a x : ℕ} (h : shortcutStep^[n] a = x) : P a ↔ P x := by
  subst x
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The base from the two-step lower return is admissible and strictly smaller. -/
theorem triplingFreePhase_smallerBase {b c : ℕ} (hb : 1 < b) (hb9 : b % 9 = 1)
    (hc : 3 * b + 1 = 4 * c) : 0 < c ∧ c % 9 = 1 ∧ c < b := by
  omega

/-- When the normalized odd cofactor has the free phase, the original comparison
follows from the single comparison at the two-step lower return. -/
theorem triplingAgreement_of_freePhase {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b g u : ℕ}
    (hshape : 3 * b + 1 = 4 * (2 ^ g * u)) (hu : Odd u) (hphase : (3 ^ g * u) % 4 = 1)
    (hcompare : P (2 ^ g * u) ↔ P (9 * (2 ^ g * u) - 1)) :
    P b ↔ P (9 * b - 1) := by
  let k := b / 4
  have hb : b = 1 + 4 * k := by dsimp [k]; omega
  have hlo : shortcutStep^[2] b = 2 ^ g * u := by
    rw [show b = 1 + 2 ^ 2 * k by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide]
    omega
  have hhi : shortcutStep^[2] (9 * b - 1) = 3 * (2 ^ g * u) - 1 := by
    rw [show 9 * b - 1 = 8 + 2 ^ 2 * (9 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 8 = 2 by decide, show shortcutSlope 2 8 = 1 by decide]
    omega
  have hshift (q : ℕ) (hq : 0 < q) : P (q * (2 ^ g * u) - 1) ↔ P (q * (3 ^ g * u) - 1) := by
    rw [show q * (2 ^ g * u) = 2 ^ g * (q * u) by ring,
      show q * (3 ^ g * u) = 3 ^ g * (q * u) by ring]
    exact triplingFreePhase_label hp (adaptive_odd_shift g (q * u) (Nat.mul_pos hq hu.pos))
  have hmod : (3 * (3 ^ g * u)) % 4 = 3 := by omega
  have hfree := adaptive_free_phase hp hmod
  rw [show 3 * (3 * (3 ^ g * u)) = 9 * (3 ^ g * u) by ring] at hfree
  calc
    P b ↔ P (2 ^ g * u) := triplingFreePhase_label hp hlo
    _ ↔ P (9 * (2 ^ g * u) - 1) := hcompare
    _ ↔ P (9 * (3 ^ g * u) - 1) := hshift 9 (by decide)
    _ ↔ P (3 * (3 ^ g * u) - 1) := hfree.symm
    _ ↔ P (3 * (2 ^ g * u) - 1) := (hshift 3 (by decide)).symm
    _ ↔ P (9 * b - 1) := (triplingFreePhase_label hp hhi).symm

/-- The fixed residues that exclude the actual free phase. -/
theorem triplingFreePhase_guard_residues {b : ℕ}
    (h : ∃ g u : ℕ, 3 * b + 1 = 4 * (2 ^ g * u) ∧ Odd u ∧ (3 ^ g * u) % 4 = 1) :
    b % 4 = 1 ∧ (3 * b + 1) % 512 ≠ 128 := by
  obtain ⟨g, u, hshape, hu, hphase⟩ := h
  refine ⟨by omega, ?_⟩
  intro hmod
  let q := (3 * b + 1) / 512
  have hsum := Nat.mod_add_div (3 * b + 1) 512
  rw [hmod] at hsum
  have hfac : (2 : ℕ) ^ g * u = 2 ^ 5 * (1 + 4 * q) := by
    change (2 : ℕ) ^ g * u = 32 * (1 + 4 * q)
    dsimp [q]
    omega
  have hodd : Odd (1 + 4 * q) := Nat.odd_iff.mpr (by omega)
  have hge : 5 ≤ g := by
    by_contra! hlt
    exact (adaptive_not_dvd_of_short hlt hu) ⟨1 + 4 * q, hfac⟩
  have hle : g ≤ 5 := by
    by_contra! hgt
    exact (adaptive_not_dvd_of_short hgt hodd) ⟨u, hfac.symm⟩
  have hg : g = 5 := le_antisymm hle hge
  subst g
  norm_num at hphase hfac
  omega

#print axioms triplingFreePhase_smallerBase
#print axioms triplingAgreement_of_freePhase
#print axioms triplingFreePhase_guard_residues

end CollatzConjecture
