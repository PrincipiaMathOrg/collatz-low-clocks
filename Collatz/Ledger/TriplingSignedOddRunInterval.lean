import Collatz.Community.Ledger.TriplingCrossClockSignedFold
import Collatz.Ledger.TriplingOrdinaryOddRunInterval

namespace CollatzConjecture

open Function

private theorem signedOddRun_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {i a x : ℕ}
    (h : shortcutStep^[i] a = x) : P a ↔ P x := by
  subst x
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem triplingAgreement_of_signedOddRunVisits {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D g u v m x donor : ℕ} (hb : b = 2 ^ d * u) (hg : 2 ≤ g) (hphase : D = d + 2 ∨ D = d + 3)
    (hu : 0 < u) (hphysical : 3 ^ D * u = 1 + 2 ^ g * v) (hupperLabel : P v ↔ P donor)
    (hlowerReplay : shortcutStep^[m] u = x) (hx : 0 < x) (hdonor : 0 < donor)
    (hlower : 38 * x < W b) (hupper : 38 * donor < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  subst b
  have lower := (signedOddRun_label hp (shortcutFork_halvings d u)).trans
    (signedOddRun_label hp hlowerReplay)
  have upper := (triplingUpperHalving_upperLabel hp hu hg hphase hphysical).trans hupperLabel
  have left := TriplingInitialInterval38.initial_interval hp hW hbelow hx hlower
  have right := TriplingInitialInterval38.initial_interval hp hW hbelow hdonor hupper
  exact lower.trans (left.trans (right.symm.trans upper.symm))

/-- Apply a signed-fold certificate to the even run inside the upper orbit,
with the same parent allowance on both interval visits. -/
theorem triplingAgreement_of_signedOddRunInterval {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {cert : TriplingCrossClockSignedFold.Certificate} {b d D g u v a p H w z m x : ℕ}
    (hcert : cert.Valid H p) (hb : b = 2 ^ d * u) (hg : 2 ≤ g) (hphase : D = d + 2 ∨ D = d + 3)
    (hu : 0 < u) (hw : 0 < w) (hz : Odd z) (hphysical : 3 ^ D * u = 1 + 2 ^ g * v)
    (hrun : v + 1 = 2 ^ (a + p) * w) (hhalf : 3 ^ (a + p) * w = 1 + 2 ^ H * z)
    (hvisit : shortcutStep^[m] u = x) (hx : 0 < x) (hdonor : 0 < 2 ^ a * w - 1)
    (hlower : 38 * x < W b) (hupper : 38 * (2 ^ a * w - 1) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  have fold := TriplingCrossClockSignedFold.signedSite hp hcert hw hz hhalf
  exact triplingAgreement_of_signedOddRunVisits hp hW hb hg hphase hu hphysical
    ((triplingOrdinaryOddRun_label hp hrun hhalf).trans fold.symm) hvisit hx hdonor hlower hupper hbelow

/-- The upper signed price has a coefficient bound independent of the length
of the initial odd run. -/
theorem triplingSignedOddRunInterval_price_of_coefficient
    {d D g u v a p w : ℕ} (hu : 0 < u) (hw : 0 < w)
    (hphysical : 3 ^ D * u = 1 + 2 ^ g * v) (hrun : v + 1 = 2 ^ (a + p) * w)
    (hfit : 38 * (3 ^ D + (2 ^ g - 1)) ≤ 2 ^ (d + g + p)) :
    38 * (2 ^ a * w - 1) < 2 ^ d * u := by
  let c := 2 ^ a * w
  have hc : 0 < c := by dsimp [c]; positivity
  have hfactor : (2 : ℕ) ^ (g + p) * 2 ^ a = 2 ^ g * 2 ^ (a + p) := by
    rw [← pow_add, ← pow_add, show g + p + a = g + (a + p) by omega]
  have hscale : 2 ^ (g + p) * c = 3 ^ D * u + (2 ^ g - 1) := calc
    _ = (2 ^ (g + p) * 2 ^ a) * w := by dsimp [c]; ring
    _ = 2 ^ g * (v + 1) := by rw [hfactor, hrun]; ring
    _ = _ := by
      rw [Nat.mul_add, hphysical]
      have hh : 0 < (2 : ℕ) ^ g := by positivity
      omega
  have hconstant := Nat.le_mul_of_pos_right (2 ^ g - 1) hu
  have hb : 3 ^ D * u + (2 ^ g - 1) ≤ (3 ^ D + (2 ^ g - 1)) * u := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left hconstant _
  change 38 * (c - 1) < 2 ^ d * u
  apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ (g + p))
  calc
    _ < 2 ^ (g + p) * (38 * c) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) (by decide)) (by positivity)
    _ = 38 * (2 ^ (g + p) * c) := by ring
    _ ≤ 38 * ((3 ^ D + (2 ^ g - 1)) * u) := by rw [hscale]; exact Nat.mul_le_mul_left _ hb
    _ = (38 * (3 ^ D + (2 ^ g - 1))) * u := by ring
    _ ≤ 2 ^ (d + g + p) * u := Nat.mul_le_mul_right _ hfit
    _ = _ := by rw [show d + g + p = d + (g + p) by omega, pow_add]; ring

def TriplingSignedOddRunIntervalCovered (b : ℕ) : Prop :=
  ∃ (cert : TriplingCrossClockSignedFold.Certificate) (d D g u v a p H w z m x : ℕ),
    cert.Valid H p ∧ b = 2 ^ d * u ∧ 2 ≤ g ∧ (D = d + 2 ∨ D = d + 3) ∧ 0 < u ∧ 0 < w ∧ Odd z ∧
    3 ^ D * u = 1 + 2 ^ g * v ∧ v + 1 = 2 ^ (a + p) * w ∧ 3 ^ (a + p) * w = 1 + 2 ^ H * z ∧
    shortcutStep^[m] u = x ∧ 0 < x ∧ 0 < 2 ^ a * w - 1 ∧ 38 * x < b ∧ 38 * (2 ^ a * w - 1) < b

theorem triplingAgreement_of_signedOddRunIntervalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingSignedOddRunIntervalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨cert, d, D, g, u, v, a, p, H, w, z, m, x, hcert, hb, hg, hphase, hu, hw, hz, hphysical,
    hrun, hhalf, hvisit, hx, hdonor, hlower, hupper⟩ := h
  have hmin := (extendedTriplingWeight_ge b).trans (hW.1 b)
  exact triplingAgreement_of_signedOddRunInterval hp hW hcert hb hg hphase hu hw hz hphysical hrun hhalf hvisit
    hx hdonor (hlower.trans_le hmin) (hupper.trans_le hmin) hbelow

#print axioms triplingAgreement_of_signedOddRunVisits
#print axioms triplingAgreement_of_signedOddRunInterval
#print axioms triplingSignedOddRunInterval_price_of_coefficient
#print axioms triplingAgreement_of_signedOddRunIntervalCovered

end CollatzConjecture
