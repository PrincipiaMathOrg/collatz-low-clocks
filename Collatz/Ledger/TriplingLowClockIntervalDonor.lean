import Collatz.Community.Ledger.TriplingInitialInterval64
import Collatz.Ledger.TriplingUpperHalvingReturn

namespace CollatzConjecture

open Function

private theorem lowClockIntervalLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {i a x : ℕ} (h : shortcutStep^[i] a = x) : P a ↔ P x := by
  subst x
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Sufficient divisibility and slope conditions for the ordinary upper donor after
`k` secondary halvings and `r` inverse odd shortcuts. -/
def TriplingLowClockIntervalFits (C d D g k r : ℕ) : Prop :=
  r ≤ D + 1 ∧ 3 ^ r ∣ (2 ^ (g + k + 1) + (2 ^ g - 3)) ∧
    C * 2 ^ r * (3 ^ (D + 1) + (2 ^ g - 3)) < 3 ^ r * 2 ^ (d + g + k + 1)

instance (C d D g k r : ℕ) : Decidable (TriplingLowClockIntervalFits C d D g k r) := by
  unfold TriplingLowClockIntervalFits
  infer_instance

private theorem lowClockInterval_scaled {D g k u v y : ℕ} (hg : 2 ≤ g)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hsteps : 3 * v + 1 = 2 ^ (k + 1) * y) :
    2 ^ (g + k + 1) * y = 3 ^ (D + 1) * u + (2 ^ g - 3) := by
  have hpow : 3 ≤ (2 : ℕ) ^ g :=
    (show 3 ≤ (2 : ℕ) ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) hg)
  calc
    2 ^ (g + k + 1) * y = 2 ^ g * (2 ^ (k + 1) * y) := by
      rw [show g + k + 1 = g + (k + 1) by omega, pow_add, mul_assoc]
    _ = 2 ^ g * (3 * v + 1) := by rw [hsteps]
    _ = 3 * (1 + 2 ^ g * v) + (2 ^ g - 3) := by
      rw [show 2 ^ g * (3 * v + 1) = 3 * (2 ^ g * v) + 2 ^ g by ring]
      rw [show 3 * (1 + 2 ^ g * v) = 3 * (2 ^ g * v) + 3 by ring]
      omega
    _ = 3 ^ (D + 1) * u + (2 ^ g - 3) := by rw [← hshape, pow_succ]; ring

/-- Two ordinary donors suffice under any ranked interval whose multiplier is `C`.
The upper donor may take a forced odd inverse suffix before entering the interval. -/
theorem triplingAgreement_of_ordinarySecondaryInterval {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {C d D g k r u v y : ℕ}
    (hinterval : ∀ n, 0 < n → C * n < 2 ^ d * u → (P n ↔ P 1))
    (hdepth : C < 2 ^ d) (hg : 2 ≤ g) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hsteps : 3 * v + 1 = 2 ^ (k + 1) * y)
    (hfit : TriplingLowClockIntervalFits C d D g k r) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    by_contra! h
    simp [show u = 0 by omega] at hshape <;> omega
  have hy : 0 < y := by
    by_contra! h
    simp [show y = 0 by omega] at hsteps
  obtain ⟨hr, hconstant, hprice⟩ := hfit
  have hscaled := lowClockInterval_scaled hg hshape hsteps
  have hterm : (3 : ℕ) ^ r ∣ 3 ^ (D + 1) * u := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hr
    exact ⟨3 ^ j * u, by rw [hj, pow_add, mul_assoc]⟩
  have hmul : (3 : ℕ) ^ r ∣ 2 ^ (g + k + 1) * (y + 1) := by
    rw [mul_add, mul_one, hscaled, add_assoc, add_comm (2 ^ g - 3) (2 ^ (g + k + 1))]
    exact dvd_add hterm hconstant
  obtain ⟨z, hzshape⟩ :=
    (((by decide : Nat.Coprime 3 2).pow_left r).pow_right (g + k + 1)).dvd_of_dvd_mul_left hmul
  have hz : 0 < z := by
    by_contra! h
    simp [show z = 0 by omega] at hzshape
  let n := 2 ^ r * z - 1
  have hn : 0 < n := by
    by_cases h : r = 0
    · subst r
      simp only [pow_zero, one_mul] at hzshape ⊢
      dsimp [n]
      omega
    · have hr1 : 1 ≤ r := by omega
      have hp2 : 2 ≤ (2 : ℕ) ^ r := by
        simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hr1)
      have hm : 2 ≤ 2 ^ r * z := hp2.trans
        (by simpa only [mul_one] using Nat.mul_le_mul_left (2 ^ r) (show 1 ≤ z by omega))
      dsimp [n]
      omega
  have hnAdd : n + 1 = 2 ^ r * z := by
    dsimp [n]
    have hpos : 0 < (2 : ℕ) ^ r * z := by positivity
    omega
  have hdivBound : 3 ^ r * n ≤ 2 ^ r * y := by
    have hpow : (2 : ℕ) ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
    have heq : 3 ^ r * n + 3 ^ r = 2 ^ r * y + 2 ^ r := by
      calc
        3 ^ r * n + 3 ^ r = 3 ^ r * (n + 1) := by ring
        _ = 3 ^ r * (2 ^ r * z) := by rw [hnAdd]
        _ = 2 ^ r * (3 ^ r * z) := by ac_rfl
        _ = 2 ^ r * (y + 1) := by rw [← hzshape]
        _ = 2 ^ r * y + 2 ^ r := by ring
    omega
  have hcoeff : 2 ^ (g + k + 1) * y ≤ (3 ^ (D + 1) + (2 ^ g - 3)) * u := by
    rw [hscaled, add_mul]
    exact Nat.add_le_add_left
      (by simpa only [mul_one] using Nat.mul_le_mul_left (2 ^ g - 3) (show 1 ≤ u by omega)) _
  have hnBudget : C * n < 2 ^ d * u := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ (g + k + 1) * 3 ^ r)
    calc
      (2 ^ (g + k + 1) * 3 ^ r) * (C * n) =
          (C * 2 ^ (g + k + 1)) * (3 ^ r * n) := by ac_rfl
      _ ≤ (C * 2 ^ (g + k + 1)) * (2 ^ r * y) := Nat.mul_le_mul_left _ hdivBound
      _ = (C * 2 ^ r) * (2 ^ (g + k + 1) * y) := by ac_rfl
      _ ≤ (C * 2 ^ r) * ((3 ^ (D + 1) + (2 ^ g - 3)) * u) := Nat.mul_le_mul_left _ hcoeff
      _ = (C * 2 ^ r * (3 ^ (D + 1) + (2 ^ g - 3))) * u := by ac_rfl
      _ < (3 ^ r * 2 ^ (d + g + k + 1)) * u := Nat.mul_lt_mul_of_pos_right hprice hu
      _ = (2 ^ (g + k + 1) * 3 ^ r) * (2 ^ d * u) := by
        rw [show d + g + k + 1 = d + (g + k + 1) by omega, pow_add]
        ac_rfl
  have hleft := (lowClockIntervalLabel hp (shortcutFork_halvings d u)).trans
    (hinterval u hu (Nat.mul_lt_mul_of_pos_right hdepth hu))
  have hvStep : shortcutStep v = 2 ^ k * y := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
    rw [pow_succ, show ((2 : ℕ) ^ k * 2) * y = 2 * (2 ^ k * y) by ring] at hsteps
    omega
  have hyFromV : P v ↔ P y := (hp v).trans (by
    rw [hvStep]
    exact lowClockIntervalLabel hp (shortcutFork_halvings k y))
  have hright := (triplingUpperHalving_upperLabel hp hu hg hphase hshape).trans hyFromV
  have hnLabel : P n ↔ P y := by
    have h := lowClockIntervalLabel hp (adaptive_odd_shift r z hz)
    rwa [show 3 ^ r * z - 1 = y by omega] at h
  exact hleft.trans ((hright.trans (hnLabel.symm.trans (hinterval n hn hnBudget))).symm)

theorem triplingAgreement_of_lowClockInterval64Fit {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D g k r u v y : ℕ} (hd : 7 ≤ d) (hg : 2 ≤ g)
    (hphase : D = d + 2 ∨ D = d + 3) (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hsteps : 3 * v + 1 = 2 ^ (k + 1) * y)
    (hfit : TriplingLowClockIntervalFits 64 d D g k r)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hWb := (extendedTriplingWeight_ge (2 ^ d * u)).trans (hW.1 (2 ^ d * u))
  apply triplingAgreement_of_ordinarySecondaryInterval hp
    (fun n hn hsmall => TriplingInitialInterval64.initial_interval hp hW hbelow hn
      (hsmall.trans_le hWb)) ?_ hg hphase hv hshape hsteps hfit
  exact (show 64 < (2 : ℕ) ^ 7 by decide).trans_le (Nat.pow_le_pow_right (by decide) hd)

def triplingLowClockInterval64Width (g : ℕ) : ℕ := if g = 4 then 30 else 32

def triplingLowClockInterval64Odds (g : ℕ) : ℕ := if g = 3 then 0 else 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem interval64_checked : ∀ (d : Fin 33) (δ : Fin 2) (g : Fin 3),
    TriplingLowClockIntervalFits 64 (d.val + 7) (d.val + 7 + 2 + δ.val) (g.val + 2)
      (triplingLowClockInterval64Width (g.val + 2)) (triplingLowClockInterval64Odds (g.val + 2)) := by
  decide

theorem triplingLowClockInterval64_fits {d δ g : ℕ} (hd : 7 ≤ d) (hd' : d < 40)
    (hδ : δ < 2) (hg : 2 ≤ g) (hg' : g ≤ 4) :
    TriplingLowClockIntervalFits 64 d (d + 2 + δ) g
      (triplingLowClockInterval64Width g) (triplingLowClockInterval64Odds g) := by
  have h := interval64_checked ⟨d - 7, by omega⟩ ⟨δ, hδ⟩ ⟨g - 2, by omega⟩
  change TriplingLowClockIntervalFits 64 (d - 7 + 7) (d - 7 + 7 + 2 + δ) (g - 2 + 2)
    (triplingLowClockInterval64Width (g - 2 + 2)) (triplingLowClockInterval64Odds (g - 2 + 2)) at h
  rwa [Nat.sub_add_cancel hd, Nat.sub_add_cancel hg] at h

theorem triplingAgreement_of_lowClockInterval64Width {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d δ g s u v w : ℕ} (hd : 7 ≤ d) (hd' : d < 40) (hδ : δ < 2) (hg : 2 ≤ g) (hg' : g ≤ 4)
    (hv : Odd v) (hshape : 3 ^ (d + 2 + δ) * u = 1 + 2 ^ g * v)
    (hsteps : 3 * v + 1 = 2 ^ (s + 1) * w) (hs : triplingLowClockInterval64Width g ≤ s)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hs
  have hsteps' : 3 * v + 1 = 2 ^ (triplingLowClockInterval64Width g + 1) * (2 ^ l * w) := by
    rw [hsteps, hl, show triplingLowClockInterval64Width g + l + 1 =
      (triplingLowClockInterval64Width g + 1) + l by omega, pow_add, mul_assoc]
  have hphase : d + 2 + δ = d + 2 ∨ d + 2 + δ = d + 3 := by omega
  exact triplingAgreement_of_lowClockInterval64Fit hp hW hd hg hphase hv hshape hsteps'
    (triplingLowClockInterval64_fits hd hd' hδ hg hg') hbelow

set_option maxRecDepth 10000 in
private theorem interval38_clockThree_checked : ∀ (d : Fin 33) (δ : Fin 2),
    TriplingLowClockIntervalFits 38 (d.val + 7) (d.val + 7 + 2 + δ.val) 3 30 1 := by
  decide

theorem triplingLowClockInterval38_clockThreeFits {d δ : ℕ} (hd : 7 ≤ d) (hd' : d < 40)
    (hδ : δ < 2) : TriplingLowClockIntervalFits 38 d (d + 2 + δ) 3 30 1 := by
  have h := interval38_clockThree_checked ⟨d - 7, by omega⟩ ⟨δ, hδ⟩
  change TriplingLowClockIntervalFits 38 (d - 7 + 7) (d - 7 + 7 + 2 + δ) 3 30 1 at h
  rwa [Nat.sub_add_cancel hd] at h

#print axioms triplingAgreement_of_ordinarySecondaryInterval
#print axioms triplingAgreement_of_lowClockInterval64Fit
#print axioms triplingLowClockInterval64_fits
#print axioms triplingAgreement_of_lowClockInterval64Width
#print axioms triplingLowClockInterval38_clockThreeFits

end CollatzConjecture
