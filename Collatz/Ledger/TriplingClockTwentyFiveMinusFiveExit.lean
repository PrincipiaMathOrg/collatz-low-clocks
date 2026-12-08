import Collatz.Ledger.TriplingClockTwentyFiveCheapReturn
import Collatz.Ledger.TriplingClockThirtySixReturn
import Collatz.Ledger.TriplingG2G4OddRun
import Collatz.Ledger.SignedFiveAdaptive

namespace CollatzConjecture

open Function

set_option maxHeartbeats 200000
set_option maxRecDepth 11000

private theorem clock25MinusFiveExit_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y k : ℕ}
    (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock25MinusFiveExit_avoid {c m n r : ℕ} (hd : m ∣ n)
    (hm : c % m ≠ r % m) : c % n ≠ r := by
  intro he
  apply hm
  rw [← Nat.mod_mod_of_dvd c hd, he]

private theorem clock25MinusFiveExit_light {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h32 : c % 32 = 11 ∨ c % 32 = 19) (h81 : c % 81 = 37 ∨ c % 81 = 10) : W c = c := by
  have h32avoid {n r : ℕ} (hd : 32 ∣ n) (hr : r % 32 ≠ 11) (hs : r % 32 ≠ 19) : c % n ≠ r :=
    clock25MinusFiveExit_avoid hd (by
      rcases h32 with h | h
      · rw [h]; exact hr.symm
      · rw [h]; exact hs.symm)
  have h81avoid {n r : ℕ} (hd : 81 ∣ n) (hr : r % 81 ≠ 37) (hs : r % 81 ≠ 10) : c % n ≠ r :=
    clock25MinusFiveExit_avoid hd (by
      rcases h81 with h | h
      · rw [h]; exact hr.symm
      · rw [h]; exact hs.symm)
  have h4 : c % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 32)]
    rcases h32 with h | h <;> rw [h] <;> decide
  have h16 : c % 16 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 16 ∣ 32)]
    rcases h32 with h | h <;> rw [h] <;> decide
  have he : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h16,
      h32avoid (n := 8192) (r := 2031) (by decide) (by decide) (by decide),
      h81avoid (n := 4782969) (r := 1) (by decide) (by decide) (by decide),
      h81avoid (n := 4782969) (r := 4782952) (by decide) (by decide) (by decide),
      h32avoid (n := 1099511627776) (r := 1099511627759) (by decide) (by decide) (by decide),
      h32avoid (n := 1099511627776) (r := 1099511627768) (by decide) (by decide) (by decide),
      h32avoid (n := 1099511627776) (r := 1099511627775) (by decide) (by decide) (by decide),
      h32avoid (n := 1099511627776) (r := 0) (by decide) (by decide) (by decide), ite_false, one_mul]
  exact le_antisymm (hW.2.2 c he (Or.inl h4)
    (h32avoid (n := 262144) (r := 194543) (by decide) (by decide) (by decide)))
    (by simpa only [he] using hW.1 c)

/-- The lower reference gives `2*z`. The upper reference is the free neighbor
of the original negative-one phase. -/
theorem triplingClockTwentyFiveMinusFive_rightOfProtectedEntry
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {b z h a : ℕ} (ha : 0 < a) (hh : 1 ≤ h)
    (hz : z = 2 ^ h * a) (hr : z % 2187 = 442) (hphase : (3 ^ h * a) % 4 = 3)
    (hprice : (32 * z - 23) / 27 < b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 * z - 1) ↔ P z := by
  have hz2 : z % 2 = 0 := Nat.mod_eq_zero_of_dvd
    (hz ▸ (pow_dvd_pow 2 hh).trans (dvd_mul_right _ _))
  let j := z / 4374
  have hZ : z = 442 + 4374 * j := by dsimp [j]; omega
  let c := (32 * z - 23) / 27
  have hC : c = 523 + 5184 * j := by dsimp only [c]; rw [hZ]; omega
  have hC9 : c % 9 = 1 := by rw [hC]; omega
  have hc := hbelow c (by omega) hC9 (by
    rw [clock25MinusFiveExit_light hW (Or.inl (by rw [hC]; omega)) (Or.inl (by rw [hC]; omega))]
    exact hprice.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hL : shortcutStep^[4] c = 2 * z := by
    rw [hC, show 523 + 5184 * j = 523 + 2 ^ 4 * (324 * j) by ring,
      shortcutIterate_add_pow, show shortcutStep^[4] 523 = 884 by decide,
      show shortcutSlope 4 523 = 27 by decide, hZ]
    ring
  have hR : shortcutStep^[6] (9 * c - 1) = 3 * z / 2 - 1 := by
    rw [hC, show 9 * (523 + 5184 * j) - 1 = 4706 + 2 ^ 6 * (729 * j) by omega,
      shortcutIterate_add_pow, show shortcutStep^[6] 4706 = 662 by decide,
      show shortcutSlope 6 4706 = 9 by decide, hZ]
    omega
  have hZshift : 3 * z / 2 - 1 = 2 ^ (h - 1) * (3 * a) - 1 := by
    have hPow : (2 : ℕ) ^ h = 2 ^ (h - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hh]
    have hmul : 3 * z = 2 * (2 ^ (h - 1) * (3 * a)) := by
      rw [hz, hPow]
      ring
    rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < (2 : ℕ))]
  have hrLabel : P (9 * c - 1) ↔ P (3 ^ h * a - 1) := by
    refine (clock25MinusFiveExit_label hp hR).trans ?_
    rw [hZshift]
    have he := adaptive_odd_shift (h - 1) (3 * a) (by positivity)
    rw [show 3 ^ (h - 1) * (3 * a) = 3 ^ h * a by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hh]] at he
    exact clock25MinusFiveExit_label hp he
  have hY : P (3 * z - 1) ↔ P (3 * (3 ^ h * a) - 1) := by
    rw [hz, show 3 * (2 ^ h * a) = 2 ^ h * (3 * a) by ring]
    have he := adaptive_odd_shift h (3 * a) (by positivity)
    rw [show 3 ^ h * (3 * a) = 3 * (3 ^ h * a) by ring] at he
    exact clock25MinusFiveExit_label hp he
  exact hY.trans ((adaptive_free_phase hp hphase).symm.trans
    (hrLabel.symm.trans (hc.symm.trans ((clock25MinusFiveExit_label hp hL).trans
      (clock25MinusFiveExit_label hp (shortcutFork_halvings 1 z))))))

/-- The exact terminal guard after the complete minus-five periods. -/
def TriplingClockTwentyFiveMinusFiveOrdinaryExit (N : ℕ) : Prop :=
  ∃ s t : ℕ, 0 < t ∧ N + 3 = 16 * (2 ^ s * t) ∧ (3 ^ s * t) % 4 = 1

theorem triplingClockTwentyFiveMinusFive_ordinaryExitOfMod64 {N : ℕ} (h : N % 64 = 13) :
    TriplingClockTwentyFiveMinusFiveOrdinaryExit N := by
  refine ⟨0, (N + 3) / 16, by omega, ?_, ?_⟩
  · simp only [pow_zero, one_mul]; omega
  · simp only [pow_zero, one_mul]; omega

/-- The terminal guard joins the two indicated donors with free shortcuts. -/
theorem triplingClockTwentyFiveMinusFive_ordinaryExit
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {N r : ℕ} (hr : r = 0 ∨ r = 1) (hexit : TriplingClockTwentyFiveMinusFiveOrdinaryExit N) :
    P (2 ^ r * N - 5) ↔ P (N - 1) := by
  obtain ⟨s, t, ht, hN, hphase⟩ := hexit
  have h8 : N + 3 = 8 * (2 ^ (s + 1) * t) := by rw [hN, pow_succ]; ring
  have h4 : N + 3 = 4 * (2 ^ (s + 2) * t) := by rw [hN, pow_add]; ring
  have hleft : N - 5 = 2 ^ 3 * (2 ^ (s + 1) * t - 1) := by norm_num; omega
  have hright : N - 1 = 2 ^ 2 * (2 ^ (s + 2) * t - 1) := by norm_num; omega
  have hF : (3 ^ (s + 1) * t) % 4 = 3 := by
    rw [show 3 ^ (s + 1) * t = 3 * (3 ^ s * t) by rw [pow_succ]; ring]
    omega
  have hfree := adaptive_free_phase hp hF
  rw [show 3 * (3 ^ (s + 1) * t) = 3 ^ (s + 2) * t by
    rw [show s + 2 = s + 1 + 1 by omega, pow_succ]; ring] at hfree
  have hL : P (2 ^ r * N - 5) ↔ P (3 ^ (s + 1) * t - 1) := by
    rcases hr with rfl | rfl
    · rw [pow_zero, one_mul, hleft]
      exact (clock25MinusFiveExit_label hp (shortcutFork_halvings 3 _)).trans
        (clock25MinusFiveExit_label hp (adaptive_odd_shift _ _ ht))
    · have hodd : ¬ Even (2 * N - 5) := by rw [Nat.even_iff]; omega
      have hstep : shortcutStep (2 * N - 5) = 3 * N - 7 := by
        rw [shortcutStep, ite_eq_right hodd]; omega
      have hward : 3 * N - 7 = 2 ^ 4 * (2 ^ s * (3 * t) - 1) := by
        rw [show 2 ^ s * (3 * t) = 3 * (2 ^ s * t) by ring]
        norm_num
        omega
      rw [pow_one]
      calc
        P (2 * N - 5) ↔ P (3 * N - 7) := clock25MinusFiveExit_label hp (k := 1) hstep
        _ ↔ P (2 ^ s * (3 * t) - 1) := by rw [hward]; exact clock25MinusFiveExit_label hp (shortcutFork_halvings 4 _)
        _ ↔ P (3 ^ (s + 1) * t - 1) := by
          rw [pow_succ, mul_assoc]
          exact clock25MinusFiveExit_label hp (adaptive_odd_shift _ _ (by positivity))
  have hR : P (N - 1) ↔ P (3 ^ (s + 2) * t - 1) := by
    rw [hright]
    exact (clock25MinusFiveExit_label hp (shortcutFork_halvings 2 _)).trans
      (clock25MinusFiveExit_label hp (adaptive_odd_shift _ _ ht))
  exact hL.trans (hfree.trans hR.symm)

/-- An adjustable rational entry reaches the target phase after the priced window. -/
theorem triplingClockTwentyFiveMinusFive_phaseOfRationalEntry
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {b h a k j : ℕ} (ha : 0 < a)
    (hres : (2 ^ (8 + k) * a) % 243 = 181) (hprice : 2 ^ (8 + k) * a ≤ 9 * b)
    (hwindow : TriplingOddRunWindowBudget b (4 + k) j a)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 ^ h * a) ↔ P (3 ^ j * a - 1) := by
  have hentry := triplingNegativePhase_of_rationalEntry hp hW hres hprice hbelow
  have hwindow' : P (3 ^ (4 + k) * a - 1) ↔ P (3 ^ j * a - 1) := by
    rcases le_total (4 + k) j with hk | hj
    · exact triplingNegativePhase_lightWindow hp hW hk ha (by
        simpa only [TriplingOddRunWindowBudget, min_eq_left hk, max_eq_right hk] using hwindow) hbelow
    · exact (triplingNegativePhase_lightWindow hp hW hj ha (by
        simpa only [TriplingOddRunWindowBudget, min_eq_right hj, max_eq_left hj, eq_comm] using hwindow) hbelow).symm
  exact (clock25MinusFiveExit_label hp (shortcutFork_halvings h a)).trans (hentry.trans hwindow')

/-- A short protected entry chooses negative phase `h - 9` directly. -/
theorem triplingClockTwentyFiveMinusFive_smallPhaseEntry
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {b h a : ℕ} (ha : 0 < a) (hh : 9 ≤ h)
    (hres : (2 ^ h * a) % 2187 = 442) (hprice : ((2 ^ h * a) / 16 - 31) / 27 < b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 ^ h * a) ↔ P (3 ^ (h - 9) * a - 1) := by
  let z := 2 ^ h * a
  let w := z / 16
  let A := 2 ^ (h - 9) * a
  have hz : z = 512 * A := by
    dsimp only [z, A]
    rw [show (512 : ℕ) * (2 ^ (h - 9) * a) = (2 ^ (h - 9) * 2 ^ 9) * a by ring,
      ← pow_add, Nat.sub_add_cancel hh]
  have hw : w = 32 * A := by dsimp only [w]; rw [hz]; omega
  have hwz : 16 * w = z := by rw [hw, hz]; ring
  have hwres : w % 2187 = 301 := by
    have he : Nat.ModEq 2187 (16 * w) (16 * 301) := by
      rw [hwz]
      exact hres.trans (by decide : 442 = (16 * 301 : ℕ) % 2187)
    exact he.cancel_left_of_coprime (by decide : Nat.Coprime 2187 16)
  let k := A / 2187
  have hAres : A % 2187 = 1718 := by
    have he : Nat.ModEq 2187 (32 * A) (32 * 1718) := by
      rw [← hw]
      exact hwres.trans (by decide : 301 = (32 * 1718 : ℕ) % 2187)
    exact he.cancel_left_of_coprime (by decide : Nat.Coprime 2187 32)
  have hA : A = 1718 + 2187 * k := by
    rw [← hAres]
    exact (Nat.mod_add_div _ _).symm
  have hwform : w = 54976 + 69984 * k := by rw [hw, hA]; ring
  let c := (w - 31) / 27
  have hC : c = 2035 + 2592 * k := by dsimp only [c]; rw [hwform]; omega
  have hc9 : c % 9 = 1 := by rw [hC]; omega
  have hc := hbelow c (by omega) hc9 (by
    rw [clock25MinusFiveExit_light hW (Or.inr (by rw [hC]; omega)) (Or.inr (by rw [hC]; omega))]
    exact hprice.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hL : shortcutStep^[5] c = A := by
    rw [hC, show 2035 + 2592 * k = 2035 + 2 ^ 5 * (81 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[5] 2035 = 1718 by decide,
      show shortcutSlope 5 2035 = 27 by decide, hA]
    ring
  have hR : shortcutStep^[5] (9 * c - 1) = A - 1 := by
    rw [hC, show 9 * (2035 + 2592 * k) - 1 = 18314 + 2 ^ 5 * (729 * k) by omega,
      shortcutIterate_add_pow, show shortcutStep^[5] 18314 = 1717 by decide,
      show shortcutSlope 5 18314 = 3 by decide, hA]
    omega
  have hza := clock25MinusFiveExit_label hp (shortcutFork_halvings 9 A)
  have hz' : (2 : ℕ) ^ 9 * A = z := by simpa only [show (2 : ℕ) ^ 9 = 512 by decide] using hz.symm
  rw [hz'] at hza
  exact hza.trans ((clock25MinusFiveExit_label hp hL).symm.trans (hc.trans
    ((clock25MinusFiveExit_label hp hR).trans (clock25MinusFiveExit_label hp (adaptive_odd_shift _ _ ha)))))

/-- The forced residue uses the short entry and the protected phase window. -/
theorem triplingClockTwentyFiveMinusFive_phaseOfForcedResidue
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {b h a j : ℕ} (ha : 0 < a)
    (hres : (2 ^ h * a) % 2187 = 442) (hj : 10 ≤ j) (hmax : j + 9 ≤ h)
    (hbudget : 3 * (2 ^ h * a) ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 ^ h * a) ↔ P (3 ^ j * a - 1) := by
  have hz : 0 < 2 ^ h * a := by positivity
  have hentry := triplingClockTwentyFiveMinusFive_smallPhaseEntry hp hW ha (by omega : 9 ≤ h) hres
    (by omega : ((2 ^ h * a) / 16 - 31) / 27 < b) hbelow
  have hjmax : (h - 9) - 1 + 10 ≤ h := by omega
  have hpow : 2 ^ ((h - 9) - 1) * 2 ^ 10 ≤ 2 ^ h := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hjmax
  have hcost : 1458 * 2 ^ ((h - 9) - 1) * a < b := by
    calc
      1458 * 2 ^ ((h - 9) - 1) * a ≤ (2 * 2 ^ 10) * 2 ^ ((h - 9) - 1) * a :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = 2 * ((2 ^ ((h - 9) - 1) * 2 ^ 10) * a) := by ring
      _ ≤ 2 * (2 ^ h * a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
      _ < b := by omega
  exact hentry.trans ((triplingNegativePhase_lightWindow hp hW (show j ≤ h - 9 by omega) ha
    (Or.inr ⟨hj, hcost⟩) hbelow).symm)

private theorem clock25MinusFiveExit_modFourPow {q : ℕ} : (3 ^ (2 * q) : ℕ) % 4 = 1 := by
  rw [pow_mul, Nat.pow_mod, show (3 ^ 2 : ℕ) % 4 = 1 by decide, one_pow]
  decide

/-- Every sufficiently deep complete signed replay satisfying the ordinary
exit guard and the indicated phase reduces to the paid minus-one band. -/
theorem triplingClockTwentyFiveMinusFive_cofactorOfOrdinaryExit
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {b v h q a : ℕ} (hh : 39 ≤ h) (hho : Odd h)
    (hdepth : h = 3 * q ∨ h = 3 * q + 1) (ha : 0 < a)
    (hv : v + 5 = 9 * (2 ^ h * a)) (hres : (2 ^ h * a) % 2187 = 442)
    (hguard : TriplingClockTwentyFiveMinusFiveOrdinaryExit (3 ^ (2 * q + 2) * a))
    (hbudget : 3 * v ≤ 8 * b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((v + 2) / 3) := by
  let z := 2 ^ h * a
  let N := 3 ^ (2 * q + 2) * a
  change v + 5 = 9 * z at hv
  change z % 2187 = 442 at hres
  change TriplingClockTwentyFiveMinusFiveOrdinaryExit N at hguard
  have hz8 : 8 ≤ z := by
    have he : (2 : ℕ) ^ 3 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
    exact he.trans (by dsimp [z]; calc
      2 ^ h = 2 ^ h * 1 := by simp
      _ ≤ 2 ^ h * a := Nat.mul_le_mul_left _ ha)
  have hzb : 3 * z ≤ b := by omega
  have hY : (v + 2) / 3 = 3 * z - 1 := by omega
  have hN4 : N % 4 = 1 := by obtain ⟨s, t, _, hs, _⟩ := hguard; omega
  have ha4 : a % 4 = 1 := by
    dsimp only [N] at hN4
    rw [show 2 * q + 2 = 2 * (q + 1) by omega, Nat.mul_mod, clock25MinusFiveExit_modFourPow,
      one_mul, Nat.mod_mod] at hN4
    exact hN4
  have hh2 := Nat.odd_iff.mp hho
  have hphase : (3 ^ h * a) % 4 = 3 := by
    have hhfac : h = 2 * (h / 2) + 1 := by omega
    have hPow : (3 : ℕ) ^ h = 3 ^ (2 * (h / 2)) * 3 := by rw [← pow_succ, ← hhfac]
    rw [hPow, Nat.mul_mod, Nat.mul_mod (3 ^ (2 * (h / 2))) 3,
      clock25MinusFiveExit_modFourPow, ha4]
  have hright := triplingClockTwentyFiveMinusFive_rightOfProtectedEntry hp hW ha
    (by omega : 1 ≤ h) rfl hres hphase (by omega : (32 * z - 23) / 27 < b) hbelow
  have hmid := triplingClockTwentyFiveMinusFive_phaseOfForcedResidue hp hW ha hres
    (by omega : 10 ≤ 2 * q + 2) (by omega : 2 * q + 2 + 9 ≤ h) hzb hbelow
  have hleft {r : ℕ} (hr : r = 0 ∨ r = 1) (hd : h = 3 * q + r) : P v ↔ P (N - 1) := by
    have hshift : 9 * z = 2 ^ (3 * q) * (2 ^ r * (9 * a)) := by dsimp only [z]; rw [hd, pow_add]; ring
    have hform : v = 2 ^ (3 * q) * (2 ^ r * (9 * a)) - 5 := by rw [← hshift]; omega
    have he : shortcutStep^[3 * q] v = 2 ^ r * N - 5 := by
      rw [hform, shortcut_signedFive_periods_of_positive (by omega) (by positivity),
        show 3 ^ (2 * q) * (2 ^ r * (9 * a)) = 2 ^ r * N by
          dsimp only [N]
          rw [pow_add, show (3 : ℕ) ^ 2 = 9 by decide]
          ring]
    exact (clock25MinusFiveExit_label hp he).trans (triplingClockTwentyFiveMinusFive_ordinaryExit hp hr hguard)
  have hleft' : P v ↔ P (N - 1) := by
    rcases hdepth with hl | hr
    · exact hleft (Or.inl rfl) (by omega : h = 3 * q + 0)
    · exact hleft (Or.inr rfl) hr
  rw [hY]
  exact hleft'.trans (hmid.symm.trans hright.symm)

/-- Compose the protected ordinary exit with the cheap suffix and eighteen-bit drop. -/
theorem triplingAgreement_of_clockTwentyFiveMinusFiveOrdinaryExit
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {d D u v h q a : ℕ}
    (hd : 19 ≤ d) (hDlo : 25 ≤ D) (hDhi : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (hh : 39 ≤ h) (hho : Odd h) (hdepth : h = 3 * q ∨ h = 3 * q + 1) (ha : 0 < a)
    (hfac : v + 5 = 9 * (2 ^ h * a))
    (hexit : TriplingClockTwentyFiveMinusFiveOrdinaryExit (3 ^ (2 * q + 2) * a))
    (hbudget : 3 * v ≤ 8 * (2 ^ d * u)) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hvSmall : v % 39366 = 3973 :=
    triplingUpperCofactorResidue (m := 9) (r := 3973) (by omega) (by decide) hshape hv (by decide)
  have hres : (2 ^ h * a) % 2187 = 442 := by omega
  have hreturn := triplingClockTwentyFiveMinusFive_cofactorOfOrdinaryExit hp hW
    hh hho hdepth ha hfac hres hexit hbudget hbelow
  have hvLarge : v % 1694577218886 = 1576830288847 :=
    triplingUpperCofactorResidue (m := 25) (r := 1576830288847) hDlo (by decide) hshape hv (by decide)
  have hprice : (65536 * v - 106219) / 177147 < 2 ^ d * u := by omega
  have hsuffix := triplingAgreement_of_clockTwentyFiveCheapTail hp hW hvLarge hprice hbelow
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW hd hDhi hphase (by decide) hshape hadm
    (hsuffix.trans hreturn.symm) hbelow

#print axioms triplingClockTwentyFiveMinusFive_rightOfProtectedEntry
#print axioms triplingClockTwentyFiveMinusFive_ordinaryExit
#print axioms triplingClockTwentyFiveMinusFive_phaseOfRationalEntry
#print axioms triplingClockTwentyFiveMinusFive_smallPhaseEntry
#print axioms triplingClockTwentyFiveMinusFive_phaseOfForcedResidue
#print axioms triplingClockTwentyFiveMinusFive_cofactorOfOrdinaryExit
#print axioms triplingAgreement_of_clockTwentyFiveMinusFiveOrdinaryExit

end CollatzConjecture
