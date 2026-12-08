import Collatz.Ledger.TriplingContractingComparison

namespace CollatzConjecture

open Function

set_option maxRecDepth 11000
set_option maxHeartbeats 2200000

private theorem mixedStable_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem mixedStable_align (u : ℕ) : 27 * u + 20 = 3 * (9 * u + 8) - 4 := by
  omega

/-- The same helper as the stable even exit joins the mixed labels after
sixteen steps on each arm. The slope changes by exact parity replay. -/
theorem triplingMixedStable_landing {x c : ℕ} (hshape : x % 4 = 3)
    (hdiv : 243 ∣ 5 * x - 1) (hc : 243 * c + 4346 = 16384 * x) :
    shortcutStep^[16] c = 9 * (x / 4) + 8 ∧
      shortcutStep^[16] (9 * c - 1) = 27 * (x / 4) + 20 := by
  let u := x / 4
  have hx : x = 4 * u + 3 := by dsimp [u]; omega
  have hzero : (20 * u + 14) % 243 = 0 := by
    have h := Nat.dvd_iff_mod_eq_zero.mp hdiv
    rw [hx] at h
    simpa only [show 5 * (4 * u + 3) - 1 = 20 * u + 14 by omega] using h
  have hm : Nat.ModEq 243 (20 * u) (20 * 218) := by
    change 20 * u % 243 = (20 * 218) % 243
    omega
  have hres := Nat.ModEq.cancel_left_of_coprime (by decide) hm
  change u % 243 = 218 at hres
  let j := u / 243
  have hu : u = 218 + 243 * j := by dsimp [j]; omega
  have hseed : c = 58978 + 2 ^ 16 * j := by omega
  have hupper : 9 * c - 1 = 530801 + 2 ^ 16 * (9 * j) := by omega
  change shortcutStep^[16] c = 9 * u + 8 ∧ shortcutStep^[16] (9 * c - 1) = 27 * u + 20
  constructor
  · rw [hseed, shortcutIterate_add_pow, show shortcutStep^[16] 58978 = 1970 by decide,
      show shortcutSlope 16 58978 = 2187 by decide, hu]
    omega
  · rw [hupper, shortcutIterate_add_pow, show shortcutStep^[16] 530801 = 5906 by decide,
      show shortcutSlope 16 530801 = 729 by decide, hu]
    omega

/-- Under the original strict price, the mixed terminal needs no additional
halvings of its excess. -/
theorem triplingAgreement_of_mixedStableContact {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b x c : ℕ} (hshape : x % 4 = 3)
    (hdiv : 243 ∣ 5 * x - 1) (hc : 243 * c + 4346 = 16384 * x)
    (hcpos : 0 < c) (hc9 : c % 9 = 1) (hprice : W c < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P x ↔ P (9 * x - 1) := by
  obtain ⟨hl, hr⟩ := triplingMixedStable_landing hshape hdiv hc
  have hleft : P c ↔ P (9 * (x / 4) + 8) := mixedStable_label hp (k := 16) hl
  have hright : P (9 * c - 1) ↔ P (27 * (x / 4) + 20) := mixedStable_label hp (k := 16) hr
  have h : P (9 * (x / 4) + 8) ↔ P (27 * (x / 4) + 20) :=
    hleft.symm.trans ((hbelow c hcpos hc9 hprice).trans hright)
  have hx : x = 4 * (x / 4) + 3 := by omega
  rw [mixedStable_align] at h
  have hresult : P (4 * (x / 4) + 3) ↔ P (9 * (4 * (x / 4) + 3) - 1) :=
    (triplingAgreement_iff_contractingMixedExit hp (x / 4)).mpr h
  rw [← hx] at hresult
  exact hresult

#print axioms triplingMixedStable_landing
#print axioms triplingAgreement_of_mixedStableContact

end CollatzConjecture
