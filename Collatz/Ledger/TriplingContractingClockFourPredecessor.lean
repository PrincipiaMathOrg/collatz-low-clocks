import Collatz.Ledger.TriplingContractingComparison
import Collatz.Ledger.TriplingClockFortyFiveShallow

namespace CollatzConjecture

open Function

private theorem clockFourPredecessorLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem predecessor_ternaryOne_contacts (j : ℕ) :
    let H := 1019216044 + 1019215872 * j
    let C := 4782970 + 4782969 * j
    shortcutStep^[22] H = C ∧ shortcutStep^[22] (9 * H - 1) = 9 * C - 1 := by
  dsimp only
  constructor
  · rw [show 1019216044 + 1019215872 * j = 1019216044 + 2 ^ 22 * (243 * j) by ring,
      shortcutIterate_add_pow, show shortcutStep^[22] 1019216044 = 4782970 by decide,
      show shortcutSlope 22 1019216044 = 19683 by decide]
    ring
  · rw [show 9 * (1019216044 + 1019215872 * j) - 1 = 9172944395 + 2 ^ 22 * (2187 * j) by omega,
      shortcutIterate_add_pow, show shortcutStep^[22] 9172944395 = 43046729 by decide,
      show shortcutSlope 22 9172944395 = 19683 by decide]
    omega

/-- The light helper in the ternary-one chart only needs an allowance in
the original target's weight. -/
theorem triplingTernaryOneReturn_of_weightBudget {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b C : ℕ} (hC : 1 < C) (hres : C % 4782969 = 1) (hbudget : 214 * C ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P C ↔ P (9 * C - 1) := by
  let j := C / 4782969 - 1
  let H := 1019216044 + 1019215872 * j
  have hform : C = 4782970 + 4782969 * j := by clear * - hC hres; dsimp only [j]; omega
  have hpos : 0 < H := by clear * - j; dsimp only [H]; omega
  have h16 : H % 16 = 12 := by
    have hz : (1019215872 * j) % 16 = 0 := Nat.mod_eq_zero_of_dvd
      ((by decide : 16 ∣ 1019215872).trans (dvd_mul_right _ _))
    dsimp only [H]
    rw [Nat.add_mod, hz] <;> decide
  have h243 : H % 243 = 172 := by
    have hz : (1019215872 * j) % 243 = 0 := Nat.mod_eq_zero_of_dvd
      ((by decide : 243 ∣ 1019215872).trans (dvd_mul_right _ _))
    dsimp only [H]
    rw [Nat.add_mod, hz] <;> decide
  have h2 : H % 2 = 0 := by rw [← Nat.mod_mod_of_dvd H (by decide : 2 ∣ 16), h16]
  have h9 : H % 9 = 1 := by rw [← Nat.mod_mod_of_dvd H (by decide : 9 ∣ 243), h243]
  have hW_H := triplingEvenHelper_weight_of_residues hW h2
    (by rw [h16]; decide) (by rw [h16]; decide) (by rw [h243]; decide) (by rw [h243]; decide)
  have hsize : H < 214 * C := by
    rw [hform, mul_add, ← mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le (by decide) (Nat.mul_le_mul_right j (by decide))
  have hprice : W H < W b := by rw [hW_H]; exact hsize.trans_le hbudget
  have hpay := hbelow H hpos h9 hprice
  obtain ⟨hl, hr⟩ := predecessor_ternaryOne_contacts j
  rw [← hform] at hl hr
  exact (clockFourPredecessorLabel hp hl).symm.trans
    (hpay.trans (clockFourPredecessorLabel hp hr))

/-- The doubled odd predecessor has the original lower contact and the
upper contact after two contractions. -/
theorem triplingDoublePredecessor_landings {x c : ℕ} (h64 : x % 64 = 13)
    (hc : 3 * c + 2 = 4 * x) :
    shortcutStep^[2] c = x ∧ shortcutStep^[6] x = triplingContractingStep^[2] x ∧
      shortcutStep^[8] (9 * c - 1) = 9 * triplingContractingStep^[2] x - 1 := by
  let j := x / 192
  have hx : x = 77 + 192 * j := by dsimp only [j]; omega
  have hcform : c = 102 + 256 * j := by omega
  have hy : triplingContractingStep^[2] x = 11 + 27 * j := by
    change (3 * ((3 * x + 1) / 8) + 1) / 8 = 11 + 27 * j
    rw [hx]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [show c = 102 + 2 ^ 2 * (64 * j) by rw [hcform]; ring, shortcutIterate_add_pow,
      show shortcutStep^[2] 102 = 77 by decide, show shortcutSlope 2 102 = 3 by decide, hx]
    ring
  · rw [hy, show x = 77 + 2 ^ 6 * (3 * j) by rw [hx]; ring, shortcutIterate_add_pow,
      show shortcutStep^[6] 77 = 11 by decide, show shortcutSlope 6 77 = 9 by decide]
    ring
  · rw [hy, show 9 * c - 1 = 917 + 2 ^ 8 * (9 * j) by rw [hcform]; omega, shortcutIterate_add_pow,
      show shortcutStep^[8] 917 = 98 by decide, show shortcutSlope 8 917 = 27 by decide]
    omega

theorem triplingAgreement_of_doublePredecessor {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {x c : ℕ} (hx : 0 < x) (h64 : x % 64 = 13)
    (hc : 3 * c + 2 = 4 * x) (hpay : P c ↔ P (9 * c - 1)) : P x ↔ P (9 * x - 1) := by
  obtain ⟨hl, hxland, hr⟩ := triplingDoublePredecessor_landings h64 hc
  have hdiv : 8 ^ 2 ∣ 5 * x - 1 := ⟨1 + 5 * (x / 64), by clear * - h64; omega⟩
  exact (triplingAgreement_iff_contractingSteps hp hx hdiv).mpr
    ((clockFourPredecessorLabel hp hxland).symm.trans
      ((clockFourPredecessorLabel hp hl).symm.trans (hpay.trans (clockFourPredecessorLabel hp hr))))

private theorem clockFourPredecessor_unit {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h8 : c % 8 = 6) (h81 : c % 81 = 1) (h1 : c % 4782969 ≠ 1) : W c = c := by
  have avoid {m r : ℕ} (hm : 8 ∣ m) (hr : r % 8 ≠ 6) : c % m ≠ r := by
    intro he
    apply hr
    rw [← he, Nat.mod_mod_of_dvd c hm, h8]
  have h4 : c % 4 ≠ 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 8), h8]; decide
  have h17 : c % 4782969 ≠ 4782952 := by
    intro he
    have h := Nat.mod_mod_of_dvd c (by decide : 81 ∣ 4782969)
    rw [he, h81] at h
    contradiction
  have hbase : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, avoid (m := 8192) (r := 2031) (by decide) (by decide),
      avoid (m := 16) (r := 1) (by decide) (by decide), h1, h17,
      avoid (m := 1099511627776) (r := 1099511627759) (by decide) (by decide),
      avoid (m := 1099511627776) (r := 1099511627768) (by decide) (by decide),
      avoid (m := 1099511627776) (r := 1099511627775) (by decide) (by decide),
      avoid (m := 1099511627776) (r := 0) (by decide) (by decide), ite_false, one_mul]
  exact le_antisymm (hW.2.2 c hbase (Or.inl h4) (avoid (by decide) (by decide)))
    ((extendedTriplingWeight_ge c).trans (hW.1 c))

def TriplingClockFourPredecessorCoveredWith (W : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ k : ℕ, b = 73 + 288 * k ∧ k % 64 = 53 ∧ 1048576 * b ≤ W b

theorem triplingClockFourPredecessorCoveredWith_iff_mod {W : ℕ → ℕ} {b : ℕ} :
    TriplingClockFourPredecessorCoveredWith W b ↔ b % 18432 = 15337 ∧ 1048576 * b ≤ W b := by
  constructor
  · rintro ⟨k, rfl, hk, hfull⟩
    exact ⟨by omega, hfull⟩
  · rintro ⟨hb, hfull⟩
    exact ⟨53 + 64 * (b / 18432), by omega, by omega, hfull⟩

private theorem clockFourPredecessor_pay {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {k : ℕ} (hk : k % 64 = 53) (hfull : 1048576 * (73 + 288 * k) ≤ W (73 + 288 * k))
    (hbelow : TriplingAgreementBelowWith W P (73 + 288 * k)) :
    P (82 + 324 * k) ↔ P (9 * (82 + 324 * k) - 1) := by
  let c := 82 + 324 * k
  let b := 73 + 288 * k
  have hc : 1 < c := by dsimp only [c]; omega
  have hsize : c < 2 * b := by dsimp only [c, b]; omega
  have h81 : c % 81 = 1 := by dsimp only [c]; omega
  have h8 : c % 8 = 6 := by clear * - hk; dsimp only [c]; omega
  by_cases h1 : c % 4782969 = 1
  · have hbudget : 214 * c ≤ 1048576 * b := by clear * - hsize; omega
    exact triplingTernaryOneReturn_of_weightBudget hp hW hc h1 (hbudget.trans hfull) hbelow
  · have h9 : c % 9 = 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 81), h81]
    have hw := clockFourPredecessor_unit hW h8 h81 h1
    have hprice : W c < W b := by
      rw [hw]
      exact (hsize.trans_le (Nat.mul_le_mul_right b (by decide : 2 ≤ 1048576))).trans_le hfull
    exact hbelow c (by omega) h9 hprice

/-- Two contracted steps suffice at the full-charge clock-four entry,
including the ternary charge on its doubled predecessor. -/
theorem triplingAgreement_of_clockFourPredecessorCoveredWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClockFourPredecessorCoveredWith W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨k, rfl, hk, hfull⟩ := h
  have hprice : W (55 + 216 * k) < W (73 + 288 * k) :=
    (hW.2.1 _).trans_lt ((Nat.mul_lt_mul_of_pos_left (by omega) (by decide)).trans_le hfull)
  have hpay := clockFourPredecessor_pay hp hW hk hfull hbelow
  have hx64 : (62 + 243 * k) % 64 = 13 := by clear * - hk; omega
  have hcx : 3 * (82 + 324 * k) + 2 = 4 * (62 + 243 * k) := by ring
  have hx : 0 < 62 + 243 * k := by omega
  exact triplingAgreement_of_contractingClockFourDepthZero hp k hprice
    (triplingAgreement_of_doublePredecessor hp hx hx64 hcx hpay) hbelow

#print axioms triplingTernaryOneReturn_of_weightBudget
#print axioms triplingDoublePredecessor_landings
#print axioms triplingAgreement_of_doublePredecessor
#print axioms triplingClockFourPredecessorCoveredWith_iff_mod
#print axioms triplingAgreement_of_clockFourPredecessorCoveredWith

end CollatzConjecture
