import Collatz.Ledger.TriplingAdjacentNineteenRational
import Collatz.Ledger.TriplingAdjacentStableContracting
import Collatz.Ledger.TriplingClockFortyFiveShallow

namespace CollatzConjecture

open Function

/-- The even and mixed terminals share a protected rational helper.
The quotient guard removes the possible charge at the ternary class one. -/
theorem triplingContractingStableHelper {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {x b q : ℕ} (hx : 0 < x) (hternary : 5 * x - 1 = 6561 * q)
    (hq : q % 9 ≠ 7) (hbudget : 16384 * x ≤ 243 * b) :
    ∃ c, 0 < c ∧ c % 9 = 1 ∧ W c < W b ∧ 243 * c + 4346 = 16384 * x := by
  let t := q / 5
  have hqform : q = 4 + 5 * t := by dsimp only [t]; omega
  have hxform : x = 5249 + 6561 * t := by omega
  let c := 353890 + 442368 * t
  have hc : 0 < c := by dsimp only [c]; omega
  have hshape : 243 * c + 4346 = 16384 * x := by dsimp only [c]; omega
  have hfactor : 5 * c + 22 = 27 * (16384 * q) := by dsimp only [c]; omega
  have hc27 : c % 27 = 1 := by dsimp only [c]; omega
  have hc8 : c % 8 = 2 := by dsimp only [c]; omega
  have hc9 : c % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 27), hc27]
  have hc2 : c % 2 = 0 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 8), hc8]
  have avoid {m r : ℕ} (hd : 8 ∣ m) (hr : r % 8 ≠ 2) : c % m ≠ r := by
    intro h
    apply hr
    rw [← h, Nat.mod_mod_of_dvd c hd, hc8]
  have hc1 : c % 243 ≠ 1 := by
    intro h
    have hcform : c = 1 + 243 * (c / 243) := by clear * - h; omega
    have hqeq : 16384 * q = 1 + 45 * (c / 243) := by clear * - hfactor hcform; omega
    have hm : Nat.ModEq 9 (16384 * q) (16384 * 7) := by
      change (16384 * q) % 9 = (16384 * 7) % 9
      rw [hqeq, Nat.add_mod, Nat.mul_mod, show (45 : ℕ) % 9 = 0 by decide, zero_mul]
      decide
    exact hq (Nat.ModEq.cancel_left_of_coprime (by decide) hm)
  have hc17 : c % 243 ≠ 226 := by
    intro h
    have hm := Nat.mod_mod_of_dvd c (by decide : 27 ∣ 243)
    rw [h, hc27] at hm
    contradiction
  have hw := triplingEvenHelper_weight_of_residues hW hc2
    (avoid (by decide) (by decide)) (avoid (by decide) (by decide)) hc1 hc17
  have hprice : W c < W b := by
    rw [hw]
    exact lt_of_lt_of_le (by omega) ((extendedTriplingWeight_ge b).trans (hW.1 b))
  exact ⟨c, hc, hc9, hprice, hshape⟩

/-- Both even labels reach a common pair of zero and minus-one phases. -/
theorem triplingAgreement_of_evenStableRationalHelper {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {x b c : ℕ} (hx : 0 < x) (heven : Even x)
    (hc : 0 < c) (hc9 : c % 9 = 1) (hprice : W c < W b)
    (hshape : 243 * c + 4346 = 16384 * x) (hbelow : TriplingAgreementBelowWith W P b) :
    P x ↔ P (9 * x - 1) := by
  obtain ⟨y, hy⟩ := heven
  have hxy : x = 2 * y := by simpa only [two_mul] using hy
  have hypos : 0 < y := by clear * - hx hxy; omega
  have hshapeY : 243 * c + 4346 = 32768 * y := hshape.trans (by rw [hxy]; ring)
  have hbridge := triplingAgreement_of_zeroMinusOneRationalLift hp
    (M := 5) (S := 15) (A := 4346) (L := 12) (R := 12) (E := 0)
    hypos hc (by decide) hc9 hprice hshapeY (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hbelow
  change P y ↔ P (27 * y - 1) at hbridge
  have hleft : shortcutStep x = y := by
    rw [hxy]
    simpa only [pow_one, iterate_one] using shortcutFork_halvings 1 y
  have hright : shortcutStep (9 * x - 1) = 27 * y - 1 := by
    have h := adaptive_odd_shift 1 (9 * y) (by positivity)
    have he : 2 ^ 1 * (9 * y) = 9 * x := by rw [hxy, pow_one]; ring
    rw [he, show 3 ^ 1 * (9 * y) = 27 * y by rw [pow_one]; ring] at h
    simpa only [iterate_one] using h
  have hl := hp x
  have hr := hp (9 * x - 1)
  rw [hleft] at hl
  rw [hright] at hr
  exact hl.trans (hbridge.trans hr.symm)

def TriplingContractingStableRationalCovered (exit : ℕ → Prop) (b x : ℕ) : Prop :=
  ∃ r q : ℕ, 0 < x ∧ 8 ^ r ∣ 5 * x - 1 ∧
    let y := triplingContractingStep^[r] x
    exit y ∧ 5 * y - 1 = 6561 * q ∧ q % 9 ≠ 7 ∧ 16384 * y ≤ 243 * b

theorem triplingAgreement_of_contractingStableRationalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {exit : ℕ → Prop} {b x : ℕ} (h : TriplingContractingStableRationalCovered exit b x)
    (hterminal : ∀ {y c : ℕ}, 0 < y → exit y → 6561 ∣ 5 * y - 1 → 16384 * y ≤ 243 * b →
      0 < c → c % 9 = 1 → W c < W b → 243 * c + 4346 = 16384 * y → (P y ↔ P (9 * y - 1))) :
    P x ↔ P (9 * x - 1) := by
  obtain ⟨r, q, hx, hdiv, hexit, hternary, hq, hbudget⟩ := h
  have hy := (triplingContractingStep_iterateMetric hx hdiv).1
  obtain ⟨c, hc, hc9, hprice, hshape⟩ := triplingContractingStableHelper hW hy hternary hq hbudget
  exact (triplingAgreement_iff_contractingSteps hp hx hdiv).mpr
    (hterminal hy hexit ⟨q, hternary⟩ hbudget hc hc9 hprice hshape)

private theorem contractingStableEven_budgetSix {x y b : ℕ} (hy : 0 < y) (hxb : x ≤ b)
    (hmetric : 262144 * (5 * y - 1) = 729 * (5 * x - 1)) : 16384 * y ≤ 243 * b := by
  have hY : 4 * y ≤ 5 * y - 1 := by clear * - hy; omega
  have hX : 5 * x - 1 ≤ 5 * b := (Nat.sub_le _ _).trans (Nat.mul_le_mul_left 5 hxb)
  have hfund : 262144 * (4 * y) ≤ 729 * (5 * b) := calc
    _ ≤ 262144 * (5 * y - 1) := Nat.mul_le_mul_left _ hY
    _ = 729 * (5 * x - 1) := hmetric
    _ ≤ _ := Nat.mul_le_mul_left _ hX
  have hscaled : 64 * (16384 * y) ≤ 64 * (243 * b) := calc
    _ = 262144 * (4 * y) := by ring
    _ ≤ 729 * (5 * b) := hfund
    _ = 3645 * b := by ring
    _ ≤ (64 * 243) * b := Nat.mul_le_mul_right b (by decide)
    _ = _ := Nat.mul_assoc _ _ _
  exact Nat.le_of_mul_le_mul_left hscaled (by decide)

private theorem contractingStableEven_budget {x b r : ℕ} (hx : 0 < x) (hxb : x ≤ b)
    (hdiv : 8 ^ r ∣ 5 * x - 1) (hr : 6 ≤ r) :
    16384 * (triplingContractingStep^[r] x) ≤ 243 * b := by
  obtain ⟨hy, hbound, hmetric⟩ := triplingContractingStep_iterateMetric hx hdiv
  by_cases h6 : r = 6
  · subst r
    exact contractingStableEven_budgetSix hy hxb hmetric
  · have h7 : 7 ≤ r := by omega
    have hp : (128 : ℕ) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h7
    let y := triplingContractingStep^[r] x
    have h128 : 128 * y ≤ b := (Nat.mul_le_mul_right y hp).trans (hbound.trans hxb)
    calc
      16384 * y = 128 * (128 * y) := by ring
      _ ≤ 128 * b := Nat.mul_le_mul_left 128 h128
      _ ≤ 243 * b := Nat.mul_le_mul_right b (by decide)

/-- At depth eight only one quotient residue can obstruct the raw even
budget. A ninth ternary digit removes that obstruction. -/
theorem triplingContractingStableRationalCovered_of_initial {exit : ℕ → Prop} {x b r s p : ℕ} (hx : 0 < x)
    (hxb : x ≤ b) (hdiv : 8 ^ r ∣ 5 * x - 1) (hr : 6 ≤ r) (hst : 8 ≤ r + s)
    (hinit : 5 * x - 1 = 3 ^ s * p)
    (hquotient : r + s = 8 → (8 ^ r * 7) % 9 ≠ p % 9)
    (hexit : exit (triplingContractingStep^[r] x)) : TriplingContractingStableRationalCovered exit b x := by
  let y := triplingContractingStep^[r] x
  have hdvd := triplingContractingStep_iterateTernary hx hdiv (show 3 ^ s ∣ 5 * x - 1 from ⟨p, hinit⟩)
  have hmetric := (triplingContractingStep_iterateMetric hx hdiv).2.2
  have hbudget := contractingStableEven_budget hx hxb hdiv hr
  by_cases he : r + s = 8
  · rw [he] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    change 5 * y - 1 = 6561 * q at hq
    have hacc : 8 ^ r * q = p := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6561)
      calc
        6561 * (8 ^ r * q) = 8 ^ r * (5 * y - 1) := by rw [hq]; ring
        _ = 3 ^ r * (5 * x - 1) := hmetric
        _ = 6561 * p := by rw [hinit, ← mul_assoc, ← pow_add, he, show (3 : ℕ) ^ 8 = 6561 by decide]
    have hq7 : q % 9 ≠ 7 := by
      intro h
      apply hquotient he
      rw [← hacc, Nat.mul_mod (8 ^ r) 7 9, Nat.mul_mod (8 ^ r) q 9, h]
    exact ⟨r, q, hx, hdiv, hexit, hq, hq7, hbudget⟩
  · have h9 : 9 ≤ r + s := by omega
    obtain ⟨j, hj⟩ := (Nat.pow_dvd_pow 3 h9).trans hdvd
    change 5 * y - 1 = 19683 * j at hj
    have hq : 5 * y - 1 = 6561 * (3 * j) := by omega
    have hq7 : (3 * j) % 9 ≠ 7 := by omega
    exact ⟨r, 3 * j, hx, hdiv, hexit, hq, hq7, hbudget⟩

theorem triplingContractingStableRationalCovered_clockTwo (k : ℕ) {exit : ℕ → Prop} {r : ℕ}
    (hr : 7 ≤ r) (hdiv : 8 ^ r ∣ 5 * (14 + 27 * k) - 1)
    (hexit : exit (triplingContractingStep^[r] (14 + 27 * k))) :
    TriplingContractingStableRationalCovered exit (37 + 72 * k) (14 + 27 * k) := by
  apply triplingContractingStableRationalCovered_of_initial
    (s := 1) (p := 23 + 45 * k) (by omega) (by omega) hdiv (by omega) (by omega)
    (by omega) _ hexit
  intro he
  have h : r = 7 := by omega
  rw [h]
  norm_num
  omega

theorem triplingContractingStableRationalCovered_clockFour (k : ℕ) {exit : ℕ → Prop} {r : ℕ}
    (hr : 7 ≤ r) (hdiv : 8 ^ r ∣ 5 * (62 + 243 * k) - 1)
    (hexit : exit (triplingContractingStep^[r] (62 + 243 * k))) :
    TriplingContractingStableRationalCovered exit (73 + 288 * k) (62 + 243 * k) := by
  apply triplingContractingStableRationalCovered_of_initial
    (s := 1) (p := 103 + 405 * k) (by omega) (by omega) hdiv (by omega) (by omega)
    (by omega) _ hexit
  intro he
  have h : r = 7 := by omega
  rw [h]
  norm_num
  omega

theorem triplingContractingStableRationalCovered_phaseSix {exit : ℕ → Prop} {d u v z r : ℕ}
    (hd : d = 3 ∨ d = 4) (hshape : 729 * u = 1 + 8 * v) (hv : Odd v)
    (hTv : shortcutStep v = 8 * (6 * z + 1)) (hz : Odd z)
    (hr : 6 ≤ r) (hdiv : 8 ^ r ∣ 5 * shortcutStep z - 1)
    (hexit : exit (triplingContractingStep^[r] (shortcutStep z))) :
    TriplingContractingStableRationalCovered exit (2 ^ d * u) (shortcutStep z) := by
  let x := shortcutStep z
  have hv2 := Nat.odd_iff.mp hv
  have hz2 := Nat.odd_iff.mp hz
  simp only [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)] at hTv
  have hx := show x = (3 * z + 1) / 2 by
    simp only [x, shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hz)]
  have hvform : v = 32 * z + 5 := by clear * - hv2 hTv; omega
  have hzform : 2 * x = 3 * z + 1 := by clear * - hz2 hx; omega
  have huform : 729 * u = 256 * z + 41 := by clear * - hshape hvform; omega
  have hlin : 2187 * u + 133 = 512 * x := by clear * - huform hzform; omega
  have hu : 0 < u := by clear * - huform; omega
  have hxpos : 0 < x := by clear * - hzform; omega
  have hxb : x ≤ 2 ^ d * u := by
    have h : x ≤ 8 * u := by clear * - hu hlin; omega
    have hpow : (8 : ℕ) ≤ 2 ^ d := by rcases hd with rfl | rfl <;> decide
    exact h.trans (Nat.mul_le_mul_right u hpow)
  have hmod : Nat.ModEq 81 (512 * x) (512 * 2) := by
    change (512 * x) % 81 = (512 * 2) % 81
    rw [← hlin, Nat.add_mod, Nat.mul_mod, show (2187 : ℕ) % 81 = 0 by decide, zero_mul]
    decide
  have hx81 := Nat.ModEq.cancel_left_of_coprime (by decide) hmod
  change x % 81 = 2 at hx81
  have hsource : 5 * x - 1 = 9 * (1 + 45 * (x / 81)) := by clear * - hx81; omega
  have hq : r + 2 = 8 → (8 ^ r * 7) % 9 ≠ (1 + 45 * (x / 81)) % 9 := by
    clear * - r x
    intro he
    have h : r = 6 := by omega
    rw [h]
    norm_num
    omega
  exact triplingContractingStableRationalCovered_of_initial (exit := exit) (x := x)
    (s := 2) (p := 1 + 45 * (x / 81)) hxpos hxb hdiv hr (by clear * - hr; omega) hsource hq hexit

def TriplingLowClockEvenStableCovered (b : ℕ) : Prop :=
  TriplingLowClockContractingEntry (TriplingContractingStableRationalCovered Even) b

theorem triplingAgreement_of_lowClockEvenStableCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hadm : b % 9 = 1) (h : TriplingLowClockEvenStableCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_lowClockContractingEntry hp hW
    (fun ht hb => triplingAgreement_of_contractingStableRationalCovered hp hW ht
      (fun hy he _ _ hc hc9 hprice hshape =>
        triplingAgreement_of_evenStableRationalHelper hp hy he hc hc9 hprice hshape hb))
    hadm h hbelow

#print axioms triplingContractingStableHelper
#print axioms triplingAgreement_of_evenStableRationalHelper
#print axioms triplingAgreement_of_contractingStableRationalCovered
#print axioms triplingContractingStableRationalCovered_of_initial
#print axioms triplingContractingStableRationalCovered_clockTwo
#print axioms triplingContractingStableRationalCovered_clockFour
#print axioms triplingContractingStableRationalCovered_phaseSix
#print axioms triplingAgreement_of_lowClockEvenStableCovered

end CollatzConjecture
