import Collatz.Ledger.TriplingFiniteUpperComplement
import Collatz.Ledger.TriplingUpperHalvingDepthZero
import Collatz.Ledger.TriplingCrossDepthUpper

namespace CollatzConjecture

open Function

private theorem depthZeroReturn_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n a b : ℕ} (h : shortcutStep^[n] a = b) : P a ↔ P b := by
  subst b
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem depthZeroReturn_clock_le {D : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 42) :
    triplingUpperHalvingClock D ≤ 89 := by
  interval_cases D <;> decide

private theorem depthZeroReturn_lowerLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {D t E u g v k e : ℕ} (profile : TriplingUpperHalvingLanding D t E)
    (hu : 3 ^ D * u = 1 + 2 ^ g * v) (hg : g = t + (2 * (k + 2) + e)) :
    P u ↔ P (1 + 4 ^ (k + 2) * (2 ^ e * (3 ^ E * v))) := by
  rw [hg] at hu
  have he := triplingUpperHalving_lift profile hu
  have hpow : (2 : ℕ) ^ (2 * (k + 2) + e) = 4 ^ (k + 2) * 2 ^ e := by
    rw [pow_add, pow_mul]
    rfl
  rw [hpow] at he
  simpa only [Nat.mul_assoc] using depthZeroReturn_label hp he

/-- A bounded depth-zero helper pays for both upper phases and the independent lower replays. -/
theorem triplingAgreement_of_depthZeroUpperHelper {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b d u g v L c : ℕ} (h : TriplingFiniteUpperParameters b d u g v)
    (hg : 720 ≤ g) (hL : 108 ≤ L) (hLmax : L ≤ 161)
    (hc : 9 * c = 1 + 2 ^ (g - L) * v) (hc9 : c % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  let D := triplingFiniteUpperPhase d u
  let t := triplingUpperHalvingClock D
  let E := triplingUpperHalvingExcess D
  have hphase : D = d + 2 ∨ D = d + 3 := by
    dsimp [D, triplingFiniteUpperPhase]
    split_ifs <;> simp
  have hlo : 2 ≤ D := by rcases hphase with hD | hD <;> omega
  have hhi : D ≤ 42 := by have := h.depth_le; rcases hphase with hD | hD <;> omega
  obtain ⟨profile⟩ := triplingUpperHalving_landing hlo hhi
  obtain ⟨profile₂⟩ := triplingUpperHalving_landing (D := 2) (by decide) (by decide)
  have profile₀ : TriplingUpperHalvingLanding 2 3 0 := profile₂
  have ht : t ≤ 89 := depthZeroReturn_clock_le hlo hhi
  have hE : E ≤ 5 := triplingUpperHalving_excess_le hlo hhi
  let k := (g - t) / 2 - 2
  let e := (g - t) % 2
  let j := (g - L - 3) / 2 - 2
  let e' := (g - L - 3) % 2
  have hkg : g = t + (2 * (k + 2) + e) := by dsimp only [k, e]; omega
  have hjg : g - L = 3 + (2 * (j + 2) + e') := by dsimp only [j, e']; omega
  have hk : 0 < k := by dsimp only [k]; omega
  have hj : 0 < j := by dsimp only [j]; omega
  have he : e ≤ 1 := by dsimp only [e]; omega
  have he' : e' ≤ 1 := by dsimp only [e']; omega
  have hJ : max (k + E) j ≤ g / 2 + 5 := by
    rw [max_le_iff]
    dsimp only [k, j]
    omega
  have hU : 3 ^ D * u = 1 + 2 ^ g * v := h.upper
  have hub : u ≤ b := by
    rw [h.base]
    exact Nat.le_mul_of_pos_left u (by positivity)
  have hsize : 2 ^ g * v < 3 ^ D * b :=
    (show 2 ^ g * v < 3 ^ D * u by omega).trans_le (Nat.mul_le_mul_left _ hub)
  have hcap := triplingUpperHalving_depthZeroPositiveBudget hW hhi hg hJ h.odd_v.pos hsize
  have hsmall := triplingUpperHalving_depthZeroHelperBudget hW hhi hL (by omega)
    h.odd_v.pos hc hsize
  have hcpos : 0 < c := by omega
  have hbl : P b ↔ P u := by
    rw [h.base]
    exact depthZeroReturn_label hp (shortcutFork_halvings d u)
  have hlu : P (9 * b - 1) ↔ P v := by
    rw [h.base]
    exact triplingUpperHalving_upperLabel hp h.odd_u.pos h.halving_ge hphase hU
  have hcu : P (9 * c - 1) ↔ P v := by
    have heq : 9 * c - 1 = 2 ^ (g - L) * v := by omega
    rw [heq]
    exact depthZeroReturn_label hp (shortcutFork_halvings (g - L) v)
  have hlb := hbl.trans (depthZeroReturn_lowerLabel hp profile hU hkg)
  have hlc := depthZeroReturn_lowerLabel hp profile₀
    (show (3 : ℕ) ^ 2 * c = 1 + 2 ^ (g - L) * v from hc) hjg
  exact triplingAgreement_of_mixedUpperHalvingEndpoints hp hW hj hk he he'
    h.odd_v hcpos hc9 hsmall (by simpa only [Nat.add_zero] using hcap)
    hbelow hlb hlc (hcu.trans hlu.symm)

/-- Every shallow upper run of length at least 720 gives a strict descent. -/
theorem triplingAgreement_of_depthZeroUpperCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b d u g v : ℕ} (h : TriplingFiniteUpperParameters b d u g v) (hb9 : b % 9 = 1)
    (hg : 720 ≤ g) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  have hphase : triplingFiniteUpperPhase d u = d + 2 ∨ triplingFiniteUpperPhase d u = d + 3 := by
    unfold triplingFiniteUpperPhase
    split_ifs <;> simp
  obtain ⟨L, c, hc⟩ := triplingCrossDepthUpper_helper hW h.depth_le hphase h.base hb9 hg h.odd_v h.upper
  exact triplingAgreement_of_depthZeroUpperHelper hp hW h hg hc.drop_min hc.drop_max hc.upper
    hc.admissible hbelow

/-- The remaining upper profiles are short for both verified replay constructions. -/
def TriplingDepthZeroUpperRemaining (b : ℕ) : Prop :=
  ∃ d u g v : ℕ, TriplingFiniteUpperParameters b d u g v ∧
    g < triplingFiniteUpperThreshold (triplingFiniteUpperPhase d u) ∧ g < 720

theorem collatz_of_depthZeroUpperComplement
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingDepthZeroUpperRemaining b →
      TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply collatz_of_finiteUpperTriplingComplement ?_ n hn
  intro b hb hb9 hcovered hshort hbelow
  obtain ⟨d, u, g, v, h, hthreshold⟩ := hshort
  by_cases hg : 720 ≤ g
  · exact triplingAgreement_of_depthZeroUpperCovered hp shallowAdaptiveTriplingWeight_compatible h hb9 hg hbelow
  · exact hs b hb hb9 hcovered ⟨d, u, g, v, h, hthreshold, by omega⟩ hbelow

#print axioms triplingAgreement_of_depthZeroUpperHelper
#print axioms triplingAgreement_of_depthZeroUpperCovered
#print axioms collatz_of_depthZeroUpperComplement

end CollatzConjecture
