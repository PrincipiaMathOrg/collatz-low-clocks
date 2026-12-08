import Collatz.Ledger.TriplingUpperHalvingDepthZero

namespace CollatzConjecture

open Function

private theorem lowerPositiveLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i x y : ℕ} (h : shortcutStep^[i] x = y) : P x ↔ P y := by
  subst y
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem lowerPositiveLift {x r l k e E p t : ℕ}
    (hx : x = r + 2 ^ (l + 2 * (k + 2) + e) * (p * t))
    (hl : shortcutStep^[l] r = 1) (hsl : shortcutSlope l r * p = 3 ^ E) :
    shortcutStep^[l] x = 1 + 4 ^ (k + 2) * (2 ^ e * (3 ^ E * t)) := by
  have h2 : 2 ^ (l + 2 * (k + 2) + e) * (p * t) =
      2 ^ l * (p * (4 ^ (k + 2) * (2 ^ e * t))) := by
    rw [pow_add, pow_add, pow_mul]
    ring
  rw [hx, h2, shortcutIterate_add_pow, hl, ← mul_assoc, hsl]
  ring

/-- Actual finite replays into the positive cycle can share a label even at different clocks. -/
theorem triplingLabels_of_positiveExitProfilesWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x y r R l m j k e e' E E' p q t : ℕ}
    (hj : 0 < j) (hk : 0 < k) (he : e ≤ 1) (he' : e' ≤ 1) (ht : Odd t)
    (hx : x = r + 2 ^ (l + 2 * (k + 2) + e) * (p * t))
    (hy : y = R + 2 ^ (m + 2 * (j + 2) + e') * (q * t))
    (hl : shortcutStep^[l] r = 1) (hr : shortcutStep^[m] R = 1)
    (hsl : shortcutSlope l r * p = 3 ^ E) (hsr : shortcutSlope m R * q = 3 ^ E')
    (hbudget : 1048576 * (1 + 24 * (3 ^ max (k + E) (j + E') * t)) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P y := by
  have hlift := lowerPositiveLabel hp (lowerPositiveLift hx hl hsl)
  have hrift := lowerPositiveLabel hp (lowerPositiveLift hy hr hsr)
  have hmid := triplingMixedPositiveEndpointsWith hp hW hj hk he he' ht hbudget hbelow
  exact hlift.trans (hmid.trans hrift.symm)

/-- The maximal adjusted phase exponent fits the cap from lower precision 510 onward. -/
theorem triplingLowerPositive_phaseBudget {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b s J t : ℕ} (hs : 510 ≤ s) (hJ : J ≤ s / 2 + 38)
    (ht : 0 < t) (hb : 2 ^ s * t < b) :
    1048576 * (1 + 24 * (3 ^ J * t)) < W b := by
  let K := s / 2
  have hK : 255 ≤ K := by dsimp [K]; omega
  have hpow : 2 ^ 85 * 3 ^ K ≤ 4 ^ K := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hK
    have hab : 2 ^ 85 * 3 ^ 255 ≤ (4 : ℕ) ^ 255 := by
      rw [show 255 = 3 * 85 by decide]
      simp only [pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _
    rw [hr, pow_add, pow_add]
    calc
      _ = (2 ^ 85 * 3 ^ 255) * 3 ^ r := by rw [mul_assoc]
      _ ≤ 4 ^ 255 * 4 ^ r := Nat.mul_le_mul hab (Nat.pow_le_pow_left (by decide) r)
  have hq : 0 < 3 ^ J * t := by positivity
  have h25 : 1 + 24 * (3 ^ J * t) ≤ 25 * (3 ^ J * t) := by omega
  have hJpow : 3 ^ J ≤ (3 : ℕ) ^ (K + 38) := Nat.pow_le_pow_right (by decide) hJ
  have hKpow : 4 ^ K ≤ 2 ^ s := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [K]; omega)
  have hconst : 1048576 * 25 * 3 ^ 38 ≤ (2 : ℕ) ^ 85 := by decide
  have hh : 1048576 * (1 + 24 * (3 ^ J * t)) < b := by
    calc
      _ ≤ 1048576 * (25 * (3 ^ J * t)) := Nat.mul_le_mul_left _ h25
      _ = (1048576 * 25) * (3 ^ J * t) := by ring
      _ ≤ (1048576 * 25) * (3 ^ (K + 38) * t) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hJpow)
      _ = (1048576 * 25 * 3 ^ 38) * (3 ^ K * t) := by rw [pow_add]; ring
      _ ≤ (2 ^ 85 * 3 ^ K) * t := by
        simpa only [mul_assoc] using Nat.mul_le_mul_right (3 ^ K * t) hconst
      _ ≤ 2 ^ s * t := Nat.mul_le_mul_right _ (hpow.trans hKpow)
      _ < b := hb
  exact hh.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))

/-- The normalized upper reference associated to a lower residue with a long positive replay. -/
structure TriplingLowerPositiveUpperProfile (D : ℕ) where
  a : ℕ
  seed : ℕ
  clock : ℕ
  odds : ℕ
  factor : 3 ^ D = 1 + 2 ^ a * seed
  seed_pos : 0 < seed
  a_min : 2 ≤ a
  a_max : a ≤ 7
  clock_max : clock ≤ 300
  gap : 2 * (D + odds) ≤ a + clock + 79
  destination : shortcutStep^[clock] seed = 1
  slope : shortcutSlope clock seed = 3 ^ odds

private theorem lowerPositiveLowerSeed {δ : ℕ} (hδ : δ ≤ 1) :
    shortcutStep^[5 * δ] (3 ^ δ) = 1 ∧ shortcutSlope (5 * δ) (3 ^ δ) = 3 ^ (2 * δ) := by
  have he : δ = 0 ∨ δ = 1 := by omega
  rcases he with rfl | rfl <;> decide

/-- The long lower replay closes the resonant upper run when its two reference profiles fit. -/
theorem triplingAgreement_of_lowerPositiveRunWithProfile {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D δ u s t : ℕ} (profile : TriplingLowerPositiveUpperProfile (D + δ))
    (hδ : δ ≤ 1) (hphase : D = d + 2 ∨ D = d + 3) (hb : b = 2 ^ d * u)
    (hu : u = 3 ^ δ + 2 ^ s * t) (ht : Odd t) (hs : 510 ≤ s)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  let H := s - 5 * δ
  let I := s - profile.a - profile.clock
  let k := H / 2 - 2
  let j := I / 2 - 2
  let e := H % 2
  let e' := I % 2
  let v := profile.seed + 2 ^ (s - profile.a) * (3 ^ D * t)
  have hsa : profile.a ≤ s := profile.a_max.trans (by omega)
  have hsac : profile.a + profile.clock ≤ s := by
    have ha := profile.a_max
    have hc := profile.clock_max
    omega
  have hux : s = 5 * δ + (2 * (k + 2) + e) := by dsimp [H, k, e]; omega
  have hvx : s - profile.a = profile.clock + (2 * (j + 2) + e') := by
    have ha := profile.a_max
    have hc := profile.clock_max
    dsimp [I, j, e']; omega
  have hj : 0 < j := by
    have ha := profile.a_max
    have hc := profile.clock_max
    dsimp [I, j]; omega
  have hk : 0 < k := by dsimp [H, k]; omega
  have he : e ≤ 1 := by dsimp [e]; omega
  have he' : e' ≤ 1 := by dsimp [e']; omega
  have hkJ : k + 2 * δ ≤ s / 2 + 38 := by dsimp [H, k]; omega
  have hjJ : j + (D + profile.odds) ≤ s / 2 + 38 := by
    have hx := profile.gap
    dsimp [I, j]; omega
  have hJ := max_le hkJ hjJ
  have htp := ht.pos
  have hup : 0 < u := by rw [hu]; positivity
  have hsize : 2 ^ s * t < b := by
    have hlt : 2 ^ s * t < u := by
      rw [hu]
      have hp : 0 < (3 : ℕ) ^ δ := by positivity
      omega
    have hpow : 1 ≤ (2 : ℕ) ^ d := Nat.succ_le_of_lt (by positivity)
    exact hlt.trans_le (by rw [hb]; simpa using Nat.mul_le_mul_right u hpow)
  have hbudget := triplingLowerPositive_phaseBudget hW hs hJ htp hsize
  have hLower := lowerPositiveLowerSeed hδ
  have hu' : u = 3 ^ δ + 2 ^ (5 * δ + 2 * (k + 2) + e) * (1 * t) := by
    rw [show 5 * δ + 2 * (k + 2) + e = s by omega, one_mul]
    exact hu
  have hv' : v = profile.seed + 2 ^ (profile.clock + 2 * (j + 2) + e') * (3 ^ D * t) := by
    rw [show profile.clock + 2 * (j + 2) + e' = s - profile.a by omega]
  have hvshape : 3 ^ D * u = 1 + 2 ^ profile.a * v := by
    rw [hu, mul_add, ← pow_add, profile.factor]
    dsimp [v]
    rw [show (2 : ℕ) ^ s = 2 ^ profile.a * 2 ^ (s - profile.a) by
      rw [← pow_add, Nat.add_sub_of_le hsa]]
    ring
  have hl : P b ↔ P u := by rw [hb]; exact lowerPositiveLabel hp (shortcutFork_halvings d u)
  have hr : P (9 * b - 1) ↔ P v := by
    rw [hb]
    exact triplingUpperHalving_upperLabel hp hup profile.a_min hphase hvshape
  have hmid := triplingLabels_of_positiveExitProfilesWith hp hW (E := 2 * δ) (E' := D + profile.odds)
    hj hk he he' ht hu' hv'
    hLower.1 profile.destination (by simpa using hLower.2)
    (by rw [profile.slope, pow_add]; ring) hbudget hbelow
  exact hl.trans (hmid.trans hr.symm)

#print axioms triplingLabels_of_positiveExitProfilesWith
#print axioms triplingLowerPositive_phaseBudget
#print axioms triplingAgreement_of_lowerPositiveRunWithProfile

end CollatzConjecture
