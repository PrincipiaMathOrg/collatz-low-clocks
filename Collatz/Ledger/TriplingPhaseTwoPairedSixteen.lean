import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Ledger.TriplingUpperHalvingReturn

namespace CollatzConjecture

open Function

private theorem pairedSixteen_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i a x : ℕ} (h : shortcutStep^[i] a = x) : P a ↔ P x := by
  subst x
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The signed site reaches the physical upper cofactor for every upper
clock at least two, even when no short signed-fold certificate is available. -/
theorem triplingAgreement_iff_physicalAdjacentUpperSite {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {D g u v : ℕ} (hD : 1 ≤ D) (hg : 2 ≤ g)
    (hu : 0 < u) (hphysical : 3 ^ D * u = 1 + 2 ^ g * v) :
    P (2 ^ (D - 1) * u - 1) ↔ P v := by
  let A := 3 ^ (D - 1) * u
  let x := 2 ^ (g - 2) * v
  have h3 : (3 : ℕ) ^ D = 3 * 3 ^ (D - 1) := by
    conv_lhs => rw [show D = D - 1 + 1 by omega, pow_succ']
  have h2 : (2 : ℕ) ^ g = 4 * 2 ^ (g - 2) := by
    conv_lhs => rw [show g = 2 + (g - 2) by omega, pow_add]
    rfl
  have hA : 3 * A = 1 + 4 * x := by
    simpa only [A, x, h3, h2, mul_assoc] using hphysical
  let j := (A - 1) / 2
  have hj : A - 1 = 2 ^ 1 * j := by dsimp only [j]; norm_num; omega
  have hodd : Odd j := by rw [Nat.odd_iff]; dsimp only [j]; omega
  have hstep : shortcutStep j = x := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
    dsimp only [j]
    omega
  have hhalf : shortcutStep^[1] (A - 1) = j := by rw [hj]; exact shortcutFork_halvings 1 j
  have hmark := hp j
  rw [hstep] at hmark
  exact (pairedSixteen_label hp (adaptive_odd_shift (D - 1) u hu)).trans
    ((pairedSixteen_label hp hhalf).trans (hmark.trans
      (pairedSixteen_label hp (shortcutFork_halvings (g - 2) v))))

/-- A funded helper whose two arms reach `2b` and `2b−1` proves the
whole parent comparison at phase `D=d+2`, with no condition on the two replay clocks. -/
theorem triplingAgreement_of_fundedPhaseTwoAdjacency {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {d g u v c l r : ℕ}
    (hu : 0 < u) (hg : 2 ≤ g) (hphysical : 3 ^ (d + 2) * u = 1 + 2 ^ g * v)
    (hc : 0 < c) (hc9 : c % 9 = 1) (hprice : W c < W (2 ^ d * u))
    (hl : shortcutStep^[l] c = 2 * (2 ^ d * u))
    (hr : shortcutStep^[r] (9 * c - 1) = 2 * (2 ^ d * u) - 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hsite := triplingAgreement_iff_physicalAdjacentUpperSite hp (by omega : 1 ≤ d + 2) hg hu hphysical
  rw [show d + 2 - 1 = d + 1 by omega, pow_succ', mul_assoc] at hsite
  have hparent := triplingUpperHalving_upperLabel hp hu hg (Or.inl rfl) hphysical
  have hfirst := pairedSixteen_label hp (shortcutFork_halvings 1 (2 ^ d * u))
  change P (2 * (2 ^ d * u)) ↔ P (2 ^ d * u) at hfirst
  exact hfirst.symm.trans ((pairedSixteen_label hp hl).symm.trans
    ((hbelow c hc hc9 hprice).trans ((pairedSixteen_label hp hr).trans (hsite.trans hparent.symm))))

/-- The two sixteen-step words have odds counts eleven and nine. Their
common slope reaches the larger signed site used at the low clocks. -/
theorem triplingPhaseTwo_pairedSixteenSteps (k : ℕ) :
    let b := 361387 + 1594323 * k
    let c := 267391 + 1179648 * k
    shortcutStep^[16] c = 2 * b ∧ shortcutStep^[16] (9 * c - 1) = 2 * b - 1 := by
  dsimp only
  constructor
  · rw [show 267391 + 1179648 * k = 267391 + 2 ^ 16 * (18 * k) by norm_num; ring,
      shortcutIterate_add_pow, show shortcutStep^[16] 267391 = 722774 by decide,
      show shortcutSlope 16 267391 = 177147 by decide]
    omega
  · rw [show 9 * (267391 + 1179648 * k) - 1 = 2406518 + 2 ^ 16 * (162 * k) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[16] 2406518 = 722773 by decide,
      show shortcutSlope 16 2406518 = 19683 by decide]
    omega

private theorem pairedSixteen_light {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (hbin : c % 65536 = 5247) (h1 : c % 4782969 ≠ 1) (h17 : c % 4782969 ≠ 4782952) :
    W c ≤ c := by
  have avoid {m r : ℕ} (hd : 65536 ∣ m) (h : r % 65536 ≠ 5247) : c % m ≠ r := by
    intro he
    apply h
    exact (congrArg (fun n => n % 65536) he).symm.trans ((Nat.mod_mod_of_dvd c hd).trans hbin)
  have h4 : c % 4 ≠ 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 65536), hbin]; decide
  have h16 : c % 16 ≠ 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 16 ∣ 65536), hbin]; decide
  have h8192 : c % 8192 ≠ 2031 := by rw [← Nat.mod_mod_of_dvd c (by decide : 8192 ∣ 65536), hbin]; decide
  apply hW.2.2 c _ (Or.inl h4) (avoid (by decide) (by decide))
  simp only [extendedTriplingWeight, h8192, h16, h1, h17,
    avoid (by decide : 65536 ∣ 1099511627776) (by decide : 1099511627759 % 65536 ≠ 5247),
    avoid (by decide : 65536 ∣ 1099511627776) (by decide : 1099511627768 % 65536 ≠ 5247),
    avoid (by decide : 65536 ∣ 1099511627776) (by decide : 1099511627775 % 65536 ≠ 5247),
    avoid (by decide : 65536 ∣ 1099511627776) (by decide : 0 % 65536 ≠ 5247), ite_false, one_mul]

def TriplingPhaseTwoPairedSixteenCovered (b : ℕ) : Prop :=
  ∃ d g u v k : ℕ, b = 2 ^ d * u ∧ b = 361387 + 1594323 * k ∧ 0 < u ∧ 2 ≤ g ∧
    3 ^ (d + 2) * u = 1 + 2 ^ g * v ∧
    (267391 + 1179648 * k) % 4782969 ≠ 1 ∧ (267391 + 1179648 * k) % 4782969 ≠ 4782952

theorem triplingAgreement_of_phaseTwoPairedSixteenCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingPhaseTwoPairedSixteenCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, g, u, v, k, rfl, hb, hu, hg, hphysical, h1, h17⟩ := h
  let c := 267391 + 1179648 * k
  have hbin : c % 65536 = 5247 := by dsimp only [c]; omega
  have huC : 0 < c := by dsimp only [c]; omega
  have hc9 : c % 9 = 1 := by dsimp only [c]; omega
  have hraw : c < 2 ^ d * u := by rw [hb]; dsimp only [c]; omega
  have hprice := (pairedSixteen_light hW hbin h1 h17).trans_lt
    (hraw.trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _)))
  obtain ⟨hl, hr⟩ := triplingPhaseTwo_pairedSixteenSteps k
  change shortcutStep^[16] c = 2 * (361387 + 1594323 * k) at hl
  change shortcutStep^[16] (9 * c - 1) = 2 * (361387 + 1594323 * k) - 1 at hr
  rw [← hb] at hl hr
  exact triplingAgreement_of_fundedPhaseTwoAdjacency hp hu hg hphysical huC hc9 hprice hl hr hbelow

#print axioms triplingAgreement_iff_physicalAdjacentUpperSite
#print axioms triplingAgreement_of_fundedPhaseTwoAdjacency
#print axioms triplingPhaseTwo_pairedSixteenSteps
#print axioms triplingAgreement_of_phaseTwoPairedSixteenCovered

end CollatzConjecture
