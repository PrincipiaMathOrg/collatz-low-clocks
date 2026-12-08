import Collatz.Ledger.TriplingContractingComparison
import Collatz.Ledger.TriplingClockTwentyFivePhaseFortyTwoR3

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1400000

private theorem contractingPredecessor_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k a b : ℕ} (h : shortcutStep^[k] a = b) : P a ↔ P b := by
  subst b
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem contractingPredecessor_coordinates {x c : ℕ} (hdiv : 64 ∣ 5 * x - 1)
    (hshape : 3 * c + 1 = 2 * x) : x % 64 = 13 ∧ c % 16 = 3 := by
  obtain ⟨j, hj⟩ := hdiv
  omega

/-- One affordable odd predecessor replaces every terminal below the first
two simultaneous contractions. The upper arms have a common iterate. -/
theorem triplingAgreement_of_contractingOddPredecessor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b x c : ℕ}
    (hdiv : 64 ∣ 5 * x - 1) (hshape : 3 * c + 1 = 2 * x) (hc : 0 < c)
    (h9 : c % 9 = 1) (hprice : W c < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P x ↔ P (9 * x - 1) := by
  obtain ⟨hx64, hc16⟩ := contractingPredecessor_coordinates hdiv hshape
  let j := x / 64
  have hx : x = 13 + 64 * j := by dsimp only [j]; omega
  have hqc : 9 * c - 1 = 74 + 2 ^ 7 * (3 * j) := by omega
  have hqx : 9 * x - 1 = 116 + 2 ^ 6 * (9 * j) := by omega
  have hmerge : shortcutStep^[7] (9 * c - 1) = shortcutStep^[6] (9 * x - 1) := by
    rw [hqc, hqx, shortcutIterate_add_pow, shortcutIterate_add_pow,
      show shortcutStep^[7] 74 = 17 by decide, show shortcutStep^[6] 116 = 17 by decide,
      show shortcutSlope 7 74 = 27 by decide, show shortcutSlope 6 116 = 9 by decide]
    ring
  have hodd : Odd c := Nat.odd_iff.mpr (by omega)
  have hstep : shortcutStep c = x := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hodd), hshape]
    omega
  have hpstep := hp c
  rw [hstep] at hpstep
  have hright : P (9 * x - 1) ↔ P (shortcutStep^[6] (9 * x - 1)) :=
    contractingPredecessor_label hp (k := 6) rfl
  exact hpstep.symm.trans ((hbelow c hc h9 hprice).trans
    ((contractingPredecessor_label hp hmerge).trans hright.symm))

def TriplingContractingPredecessorCovered (b x : ℕ) : Prop :=
  64 ∣ 5 * x - 1 ∧ x ≤ b ∧ x % 27 = 2 ∧ x % 243 ≠ 2 ∧ x % 243 ≠ 218

theorem triplingAgreement_of_contractingPredecessorCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (h : TriplingContractingPredecessorCovered b x)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (9 * x - 1) := by
  obtain ⟨hdiv, hxb, hx27, hx2, hx218⟩ := h
  let c := 1 + 18 * (x / 27)
  have hshape : 3 * c + 1 = 2 * x := by dsimp only [c]; omega
  obtain ⟨_, hc16⟩ := contractingPredecessor_coordinates hdiv hshape
  have hc1 : c % 81 ≠ 1 := by omega
  have hc17 : c % 81 ≠ 64 := by omega
  have avoid (m r : ℕ) (hm : 16 ∣ m) (hr : r % 16 ≠ 3) : c % m ≠ r := by
    intro h
    have he := Nat.mod_mod_of_dvd c hm
    rw [h, hc16] at he
    exact hr he
  have hprotect : TriplingClockTwentyFiveReverseEntryProtected c :=
    ⟨Or.inl (by omega), avoid 8192 2031 (by decide) (by decide),
      avoid 262144 194543 (by decide) (by decide), avoid (2 ^ 40) 0 (by decide) (by decide),
      avoid (2 ^ 40) 1099511627775 (by decide) (by decide),
      avoid (2 ^ 40) 1099511627768 (by decide) (by decide),
      avoid (2 ^ 40) 1099511627759 (by decide) (by decide)⟩
  have hWc := triplingClockTwentyFiveReverseEntry_weight hW hc1 hc17 hprotect
  have hright : W c < W b := by
    rw [hWc]
    exact (show c < b by dsimp only [c] at hshape ⊢; omega).trans_le
      ((extendedTriplingWeight_ge b).trans (hW.1 b))
  exact triplingAgreement_of_contractingOddPredecessor hp hdiv hshape (by dsimp [c]; omega)
    (by dsimp [c]; omega) hright hbelow

private theorem contractingPredecessor_phaseSix_coordinates {u v z : ℕ}
    (hshape : 729 * u = 1 + 8 * v) (hv : Odd v)
    (hTv : shortcutStep v = 8 * (6 * z + 1)) (hz : Odd z) :
    0 < u ∧ 2187 * u + 133 = 512 * shortcutStep z := by
  have hv2 := Nat.odd_iff.mp hv
  have hz2 := Nat.odd_iff.mp hz
  simp only [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)] at hTv
  have hx : shortcutStep z = (3 * z + 1) / 2 := by
    simp only [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hz)]
  have hvform : v = 32 * z + 5 := by clear * - hv2 hTv; omega
  have hzform : 2 * shortcutStep z = 3 * z + 1 := by clear * - hz2 hx; omega
  have huform : 729 * u = 256 * z + 41 := by clear * - hshape hvform; omega
  clear * - huform hzform
  omega

private theorem contractingPredecessor_phaseSix_of_coordinates {d u x : ℕ}
    (hd : d = 3 ∨ d = 4) (hu : 0 < u) (hlin : 2187 * u + 133 = 512 * x)
    (hdiv : 64 ∣ 5 * x - 1) : TriplingContractingPredecessorCovered (2 ^ d * u) x := by
  have hxb : x ≤ 8 * u := by clear * - hlin hu; omega
  have hd8 : (8 : ℕ) ≤ 2 ^ d := by rcases hd with rfl | rfl <;> decide
  have hm : Nat.ModEq 243 (512 * x) (512 * 164) := by
    change (512 * x) % 243 = (512 * 164) % 243
    rw [← hlin, Nat.add_mod, Nat.mul_mod, show (2187 : ℕ) % 243 = 0 by decide, zero_mul]
    decide
  have hm' := Nat.ModEq.cancel_left_of_coprime (by decide) hm
  change x % 243 = 164 at hm'
  have h27 := Nat.mod_mod_of_dvd x (by decide : 27 ∣ 243)
  rw [hm'] at h27
  exact ⟨hdiv, hxb.trans (Nat.mul_le_mul_right u hd8), by omega, by omega, by omega⟩

/-- Both phase-six clock-three relay depths give the protected ternary
residue automatically. Only the initial two contractions are needed. -/
theorem triplingContractingPredecessorCovered_phaseSix {d u v z : ℕ}
    (hd : d = 3 ∨ d = 4) (hshape : 729 * u = 1 + 8 * v) (hv : Odd v)
    (hTv : shortcutStep v = 8 * (6 * z + 1)) (hz : Odd z)
    (hdiv : 64 ∣ 5 * shortcutStep z - 1) :
    TriplingContractingPredecessorCovered (2 ^ d * u) (shortcutStep z) := by
  obtain ⟨hu, hlin⟩ := contractingPredecessor_phaseSix_coordinates hshape hv hTv hz
  exact contractingPredecessor_phaseSix_of_coordinates hd hu hlin hdiv

def TriplingClockTwoPredecessorCoveredWith (W : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ j : ℕ, b = 397 + 576 * j ∧ 64 ∣ 5 * (56 + 81 * j) - 1 ∧ 1048576 * b ≤ W b

/-- At clock two the first ordinary contraction changes the ternary class.
The predecessor of that smaller return can be paid under the full parent charge. -/
theorem triplingAgreement_of_clockTwoPredecessorCoveredWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClockTwoPredecessorCoveredWith W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨j, rfl, hdiv, hcharge⟩ := h
  let c := 37 + 54 * j
  have hprice : W c < W (397 + 576 * j) := by
    apply (hW.2.1 c).trans_lt
    exact (Nat.mul_lt_mul_of_pos_left (show c < 397 + 576 * j by dsimp [c]; omega) (by decide)).trans_le hcharge
  have hshort := triplingAgreement_of_contractingOddPredecessor hp hdiv
    (show 3 * c + 1 = 2 * (56 + 81 * j) by dsimp [c]; omega)
    (by dsimp [c]; omega) (by dsimp [c]; omega) hprice hbelow
  have hentry := triplingAgreement_iff_contractingClockTwoDepthZero hp (5 + 8 * j)
  have hstep := triplingAgreement_iff_contractingStep hp (x := 149 + 216 * j) (by omega)
  have ht : triplingContractingStep (149 + 216 * j) = 56 + 81 * j := by
    unfold triplingContractingStep
    omega
  rw [ht] at hstep
  rw [show 37 + 72 * (5 + 8 * j) = 397 + 576 * j by ring,
    show 14 + 27 * (5 + 8 * j) = 149 + 216 * j by ring] at hentry
  exact hentry.mpr (hstep.mpr hshort)

#print axioms triplingAgreement_of_contractingOddPredecessor
#print axioms triplingAgreement_of_contractingPredecessorCovered
#print axioms triplingContractingPredecessorCovered_phaseSix
#print axioms triplingAgreement_of_clockTwoPredecessorCoveredWith

end CollatzConjecture
