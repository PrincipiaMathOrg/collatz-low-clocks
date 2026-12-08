import Collatz.Ledger.TriplingPositiveTailSync

namespace CollatzConjecture

open Function

private theorem lowGap_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {i x y : ℕ} (h : shortcutStep^[i] x = y) : P x ↔ P y := by
  subst y
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- When the even gap-two base is two modulo eight, a quarter-step reaches an ordinary comparison. -/
theorem triplingGapTwo_iff_evenQuarter {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {w c : ℕ} (hw : w % 8 = 2) (hc : 3 * w + 2 = 8 * c) :
    (P w ↔ P (9 * w + 2)) ↔ (P c ↔ P (9 * c - 1)) := by
  let q := w / 8
  let n := 4 * q + 1
  have hwn : w = 2 * n := by dsimp only [n, q]; omega
  have hleft : shortcutStep^[1] w = n := by
    rw [hwn, show (2 : ℕ) = 2 ^ 1 by decide, shortcutFork_halvings]
  have hright : shortcutStep^[1] (9 * w + 2) = 9 * n + 1 := by
    rw [show 9 * w + 2 = 2 ^ 1 * (9 * n + 1) by omega, shortcutFork_halvings]
  have hodd : (3 * n) % 2 ≠ 0 := by dsimp only [n]; omega
  have heven : (9 * n + 1) % 2 = 0 := by dsimp only [n]; omega
  have hlink : shortcutStep (9 * n + 1) = shortcutStep (3 * n) := by
    simp only [shortcutStep, Nat.even_iff, ite_eq_left heven, ite_eq_right hodd]
    omega
  have hlinkP := hp (9 * n + 1)
  rw [hlink] at hlinkP
  have hc' : c = 1 + 3 * q := by dsimp only [n] at hwn; omega
  have hL : shortcutStep^[2] n = c := by
    rw [show n = 1 + 2 ^ 2 * q by dsimp only [n]; omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide, hc']
  have hR : shortcutStep^[2] (3 * n) = 9 * c - 1 := by
    rw [show 3 * n = 3 + 2 ^ 2 * (3 * q) by dsimp only [n]; omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 3 = 8 by decide, show shortcutSlope 2 3 = 9 by decide, hc']
    omega
  exact iff_congr ((lowGap_label hp hleft).trans (lowGap_label hp hL))
    ((lowGap_label hp hright).trans (hlinkP.trans ((hp (3 * n)).symm.trans (lowGap_label hp hR))))

/-- At the G=10 returns the quarter helper has a fixed ternary residue. -/
theorem triplingG10_evenQuarterResidue {j v w c : ℕ} (hj : 1 ≤ j)
    (hz : 3 ^ (j + 2) * v = 4 * w + 1) (hc : 3 * w + 2 = 8 * c) : c % 81 = 28 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [show i + 1 + 2 = i + 3 by omega, pow_add,
    show (3 : ℕ) ^ 3 = 27 by decide, mul_assoc, mul_left_comm (3 ^ i) 27 v] at hz
  have hscaled : 32 * c = 81 * (3 ^ i * v) + 5 := by omega
  have hm : Nat.ModEq 81 (32 * c) (32 * 28) := by
    change (32 * c) % 81 = 5
    rw [hscaled]
    omega
  exact hm.cancel_left_of_coprime (by decide : Nat.Coprime 81 32)

/-- The exact affine price can be compared uniformly in the positive odd cofactor. -/
theorem triplingG10_evenQuarterPrice {b j v w c : ℕ} (hv : 0 < v)
    (hb : 9 * b + 115 = 1024 * (2 ^ j * v)) (hz : 3 ^ (j + 2) * v = 4 * w + 1)
    (hc : 3 * w + 2 = 8 * c) (hrate : 243 * 3 ^ j + 3725 < 32768 * 2 ^ j) : c < b := by
  have hs : 32 * c = 27 * (3 ^ j * v) + 5 := by
    rw [pow_add, show (3 : ℕ) ^ 2 = 9 by decide, mul_assoc, mul_left_comm (3 ^ j) 9 v] at hz
    omega
  have hmul : 243 * (3 ^ j * v) + 3725 * v < 32768 * (2 ^ j * v) := by
    simpa only [add_mul, mul_assoc] using Nat.mul_lt_mul_of_pos_right hrate hv
  have hv' : 3725 ≤ 3725 * v := by
    simpa only [mul_one] using Nat.mul_le_mul_left 3725 hv
  omega

theorem triplingG10_evenQuarterRate {j : ℕ} (hj : 1 ≤ j) (hmax : j ≤ 12) :
    243 * 3 ^ j + 3725 < 32768 * 2 ^ j := by
  interval_cases j <;> decide

/-- The two exact G=10 clocks expose a gap-two pair in the blocked odd phase. -/
theorem triplingG10_gapTwo_iff {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {b j v w : ℕ} (hb : b % 18432 = 5221) (hv : Odd v)
    (hS : 9 * b + 115 = 1024 * (2 ^ j * v))
    (hz : 3 ^ (j + 2) * v = 4 * w + 1) :
    (P b ↔ P (9 * b - 1)) ↔ (P w ↔ P (9 * w + 2)) := by
  let k := b / 18432
  let X := 413 + 1458 * k
  have hb' : b = 5221 + 18432 * k := by
    simpa only [k, hb] using (Nat.mod_add_div b 18432).symm
  have hsum : 2 ^ j * v = 46 + 162 * k := by rw [hb'] at hS; omega
  have hX : X + 1 = 2 ^ j * (9 * v) := by
    rw [show (2 : ℕ) ^ j * (9 * v) = 9 * (2 ^ j * v) by ring, hsum]
    dsimp only [X]
    omega
  have hL : shortcutStep^[9] b = 1 + 2 * X := by
    rw [hb', show 18432 * k = 2 ^ 9 * (36 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[9] 5221 = 827 by decide, show shortcutSlope 9 5221 = 81 by decide]
    dsimp only [X]
    omega
  have hR : shortcutStep^[10] (9 * b - 1) = X := by
    rw [show 9 * b - 1 = 46988 + 2 ^ 10 * (162 * k) by rw [hb']; omega,
      shortcutIterate_add_pow, show shortcutStep^[10] 46988 = 413 by decide,
      show shortcutSlope 10 46988 = 9 by decide]
    dsimp only [X]
    omega
  have hZ : 3 ^ j * (9 * v) = 4 * w + 1 := by
    simpa only [pow_add, mul_assoc, show (3 : ℕ) ^ 2 = 9 by decide] using hz
  calc
    (P b ↔ P (9 * b - 1)) ↔ (P X ↔ P (1 + 2 * X)) :=
      (iff_congr (lowGap_label hp hL) (lowGap_label hp hR)).trans iff_comm
    _ ↔ (P w ↔ P (9 * w + 2)) := by
      have h := triplingPositiveTail_oddRunSplit hp hX ((by decide : Odd (9 : ℕ)).mul hv)
      dsimp only at h
      rw [hZ, show (4 * w + 1) % 4 = 1 by omega, show (4 * w + 1) / 4 = w by omega] at h
      simpa using h

/-- Any strictly cheaper quarter-step helper suffices, for any comparison rank. -/
theorem triplingAgreement_of_G10PaidEvenQuarter {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {W : ℕ → ℕ} {b j v w c : ℕ}
    (hb : b % 18432 = 5221) (hj : 1 ≤ j) (hv : Odd v)
    (hS : 9 * b + 115 = 1024 * (2 ^ j * v)) (hz : 3 ^ (j + 2) * v = 4 * w + 1)
    (hw : w % 8 = 2) (hc : 3 * w + 2 = 8 * c) (hprice : W c < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  have h81 := triplingG10_evenQuarterResidue hj hz hc
  exact (triplingG10_gapTwo_iff hp hb hv hS hz).mpr
    ((triplingGapTwo_iff_evenQuarter hp hw hc).mpr (hbelow c (by omega) (by omega) hprice))

/-- The current compatible ranks preserve the helper's numerical cost under these exact guards. -/
def TriplingG10LowGapHelperProtected (c : ℕ) : Prop :=
  extendedTriplingWeight c = c ∧ (c % 4 ≠ 1 ∨ (3 * c + 1) % 512 = 128) ∧
    c % 262144 ≠ 194543

private theorem lowGap_avoid {c m d r : ℕ} (hd : d ∣ m) (h : c % d ≠ r % d) : c % m ≠ r := by
  intro he
  apply h
  rw [← Nat.mod_mod_of_dvd c hd, he]

theorem triplingG10LowGapHelperProtected_of_smallResidues {c : ℕ} (h81 : c % 81 = 28)
    (h0 : c % 32 ≠ 0) (h31 : c % 32 ≠ 31) (h24 : c % 32 ≠ 24) (h15 : c % 32 ≠ 15)
    (h4 : c % 4 ≠ 1 ∨ (3 * c + 1) % 512 = 128) : TriplingG10LowGapHelperProtected c := by
  have h16 : c % 16 ≠ 1 := by rcases h4 with h | h <;> omega
  have h8192 : c % 8192 ≠ 2031 := lowGap_avoid (by decide : 32 ∣ 8192) h15
  have h262144 : c % 262144 ≠ 194543 := lowGap_avoid (by decide : 32 ∣ 262144) h15
  have hZ : c % 1099511627776 ≠ 0 := lowGap_avoid (by decide : 32 ∣ 1099511627776) h0
  have hO : c % 1099511627776 ≠ 1099511627775 := lowGap_avoid (by decide : 32 ∣ 1099511627776) h31
  have hE : c % 1099511627776 ≠ 1099511627768 := lowGap_avoid (by decide : 32 ∣ 1099511627776) h24
  have hS : c % 1099511627776 ≠ 1099511627759 := lowGap_avoid (by decide : 32 ∣ 1099511627776) h15
  have hU : c % 4782969 ≠ 1 := lowGap_avoid (by decide : 81 ∣ 4782969) (by omega)
  have hV : c % 4782969 ≠ 4782952 := lowGap_avoid (by decide : 81 ∣ 4782969) (by omega)
  exact ⟨by simp [extendedTriplingWeight, h16, h8192, hZ, hO, hE, hS, hU, hV], h4, h262144⟩

/-- Rank-compatible coverage allows either the protected helper price or the full rank cap. -/
def TriplingG10LowGapCovered (b : ℕ) : Prop :=
  b % 18432 = 5221 ∧ ∃ j v w c, 1 ≤ j ∧ Odd v ∧
    9 * b + 115 = 1024 * (2 ^ j * v) ∧ 3 ^ (j + 2) * v = 4 * w + 1 ∧
    w % 8 = 2 ∧ 3 * w + 2 = 8 * c ∧
    ((TriplingG10LowGapHelperProtected c ∧ c < extendedTriplingWeight b) ∨
      1048576 * c < extendedTriplingWeight b)

theorem triplingAgreement_of_G10LowGapCovered {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {W : ℕ → ℕ} (hcompat : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb : TriplingG10LowGapCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨hb, j, v, w, c, hj, hv, hS, hz, hw, hc, hpays⟩ := hb
  apply triplingAgreement_of_G10PaidEvenQuarter hp hb hj hv hS hz hw hc _ hbelow
  apply lt_of_lt_of_le _ (hcompat.1 b)
  rcases hpays with ⟨⟨he, hf, hg⟩, hcheap⟩ | hcap
  · exact lt_of_le_of_lt (hcompat.2.2 c he hf hg) hcheap
  · exact lt_of_le_of_lt (hcompat.2.1 c) hcap

/-- The branch with a single extra odd step includes this whole progression. -/
theorem triplingG10LowGapCovered_mod509607936 {b : ℕ} (hb : b % 509607936 = 2733157) :
    TriplingG10LowGapCovered b := by
  let k := b / 509607936
  have hb' : b = 2733157 + 509607936 * k := by
    simpa only [k, hb] using (Nat.mod_add_div b 509607936).symm
  let v := 12011 + 2239488 * k
  let w := 81074 + 15116544 * k
  let c := 30403 + 5668704 * k
  have hv : Odd v := by rw [Nat.odd_iff]; dsimp only [v]; omega
  have hS : 9 * b + 115 = 1024 * (2 ^ (1 : ℕ) * v) := by rw [hb']; dsimp only [v]; omega
  have hz : 3 ^ (1 + 2 : ℕ) * v = 4 * w + 1 := by dsimp only [v, w]; omega
  have hc : 3 * w + 2 = 8 * c := by dsimp only [w, c]; omega
  have h81 := triplingG10_evenQuarterResidue (by decide : 1 ≤ (1 : ℕ)) hz hc
  have h32 : c % 32 = 3 := by dsimp only [c]; omega
  have hguard := triplingG10LowGapHelperProtected_of_smallResidues h81
    (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
  refine ⟨by omega, 1, v, w, c, by decide, hv, hS, hz, ?_, hc, Or.inl ⟨hguard, ?_⟩⟩
  · dsimp only [w]
    omega
  · exact (triplingG10_evenQuarterPrice hv.pos hS hz hc (triplingG10_evenQuarterRate (by decide) (by decide))).trans_le
      (extendedTriplingWeight_ge b)

#print axioms triplingGapTwo_iff_evenQuarter
#print axioms triplingG10_evenQuarterResidue
#print axioms triplingG10_evenQuarterPrice
#print axioms triplingG10_evenQuarterRate
#print axioms triplingG10_gapTwo_iff
#print axioms triplingG10LowGapHelperProtected_of_smallResidues
#print axioms triplingAgreement_of_G10PaidEvenQuarter
#print axioms triplingAgreement_of_G10LowGapCovered
#print axioms triplingG10LowGapCovered_mod509607936

end CollatzConjecture
