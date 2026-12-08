import Collatz.Ledger.TriplingUpperHalvingReturn
import Collatz.Ledger.TriplingClockTwentyFivePhaseFortyTwoR3

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

private theorem phaseSixRelay_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem phaseSixRelay_protected {c : ℕ} (hc : c % 16 = 11 ∨ c % 16 = 14) :
    TriplingClockTwentyFiveReverseEntryProtected c := by
  have avoid {m r : ℕ} (hm : 16 ∣ m) (hr11 : r % 16 ≠ 11) (hr14 : r % 16 ≠ 14) :
      c % m ≠ r := by
    intro he
    have h := Nat.mod_mod_of_dvd c hm
    rw [he] at h
    rcases hc with hc | hc
    · exact hr11 (h.trans hc)
    · exact hr14 (h.trans hc)
  have h4 : c % 4 ≠ 1 := by
    have h := Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16)
    rcases hc with hc | hc <;> rw [hc] at h <;> omega
  exact ⟨Or.inl h4, avoid (by decide) (by decide) (by decide),
    avoid (by decide) (by decide) (by decide), avoid (by decide) (by decide) (by decide),
    avoid (by decide) (by decide) (by decide), avoid (by decide) (by decide) (by decide),
    avoid (by decide) (by decide) (by decide)⟩

/-- Two protected comparisons join a clock-three phase-six lower landing to its upper exit. -/
theorem triplingAgreement_of_phaseSixRelay {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b y : ℕ} (h16 : y % 16 = 14) (h81 : y % 81 = 10 ∨ y % 81 = 28)
    (hprice : 2 * y ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P y ↔ P (243 * y - 106) := by
  let a := y / 16
  let c := 2 * y - 1
  have hy : y = 14 + 16 * a := by omega
  have hc : c = 27 + 32 * a := by dsimp only [c]; omega
  have hc16 : c % 16 = 11 := by omega
  have hypos : 0 < y := by omega
  have hcpos : 0 < c := by omega
  have hmodY := Nat.mod_mod_of_dvd y (by decide : 9 ∣ 81)
  have hmodC := Nat.mod_mod_of_dvd c (by decide : 9 ∣ 81)
  have hc81 : c % 81 = 19 ∨ c % 81 = 55 := by
    dsimp only [c]
    omega
  have hWy : W y = y := triplingClockTwentyFiveReverseEntry_weight hW
    (by omega) (by omega) (phaseSixRelay_protected (Or.inr h16))
  have hWc : W c = c := triplingClockTwentyFiveReverseEntry_weight hW
    (by omega) (by omega) (phaseSixRelay_protected (Or.inl hc16))
  have hWb : b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hpayY := hbelow y hypos (by omega) (by rw [hWy]; exact (by omega : y < b).trans_le hWb)
  have hpayC := hbelow c hcpos (by omega) (by rw [hWc]; exact (by dsimp only [c]; omega : c < b).trans_le hWb)
  have hY : shortcutStep^[3] (9 * y - 1) = 47 + 54 * a := by
    rw [show 9 * y - 1 = 125 + 2 ^ 3 * (18 * a) by omega, shortcutIterate_add_pow,
      show shortcutStep^[3] 125 = 47 by decide, show shortcutSlope 3 125 = 3 by decide]
    ring
  have hC : shortcutStep^[4] c = 47 + 54 * a := by
    rw [show c = 27 + 2 ^ 4 * (2 * a) by omega, shortcutIterate_add_pow,
      show shortcutStep^[4] 27 = 47 by decide, show shortcutSlope 4 27 = 27 by decide]
    ring
  have hU : shortcutStep^[5] (9 * c - 1) = 206 + 243 * a := by
    rw [show 9 * c - 1 = 242 + 2 ^ 5 * (9 * a) by omega, shortcutIterate_add_pow,
      show shortcutStep^[5] 242 = 206 by decide, show shortcutSlope 5 242 = 27 by decide]
    ring
  have hR : shortcutStep^[4] (243 * y - 106) = 206 + 243 * a := by
    rw [show 243 * y - 106 = 2 ^ 4 * (206 + 243 * a) by omega]
    exact shortcutFork_halvings 4 _
  exact hpayY.trans ((phaseSixRelay_label hp hY).trans ((phaseSixRelay_label hp hC).symm.trans
    (hpayC.trans ((phaseSixRelay_label hp hU).trans (phaseSixRelay_label hp hR).symm))))

def TriplingPhaseSixRelayCovered (b : ℕ) : Prop :=
  ∃ d u v : ℕ, b = 2 ^ d * u ∧ (d = 3 ∨ d = 4) ∧
    3 ^ 6 * u = 1 + 2 ^ 3 * v ∧ Odd v ∧ 16 ∣ shortcutStep v

private theorem phaseSixRelay_ternary {d j : ℕ} (hd : d = 3 ∨ d = 4)
    (hadm : (2 ^ d * (1 + 16 * j)) % 9 = 1) :
    (1 + 9 * j) % 81 = 10 ∨ (1 + 9 * j) % 81 = 28 := by
  have hlt := Nat.mod_lt j (by decide : 0 < 9)
  have hx : 1 + 9 * j = (1 + 9 * (j % 9)) + 81 * (j / 9) := by omega
  have hzero : (81 * (j / 9)) % 81 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
  have he : (1 + 9 * j) % 81 = 1 + 9 * (j % 9) := by
    rw [hx, Nat.add_mod, hzero, Nat.add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [he]
  rcases hd with rfl | rfl
  · have hsmall : (8 + 128 * j) % 9 = 1 := by
      rw [show 8 + 128 * j = 2 ^ 3 * (1 + 16 * j) by ring]
      exact hadm
    rw [Nat.add_mod, Nat.mul_mod 128 j 9] at hsmall
    norm_num at hsmall
    omega
  · have hsmall : (16 + 256 * j) % 9 = 1 := by
      rw [show 16 + 256 * j = 2 ^ 4 * (1 + 16 * j) by ring]
      exact hadm
    rw [Nat.add_mod, Nat.mul_mod 256 j 9] at hsmall
    norm_num at hsmall
    omega

/-- The clock-three phase-six residual must have fewer than four halvings at the upper exit. -/
theorem triplingAgreement_of_phaseSixRelayCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hadm : b % 9 = 1) (h : TriplingPhaseSixRelayCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, v, rfl, hd, hshape, hv, hdiv⟩ := h
  let j := u / 16
  let y := 1 + 9 * j
  have hvo := Nat.odd_iff.mp hv
  have hu : u = 1 + 16 * j := by omega
  have hupos : 0 < u := by omega
  have hleft : shortcutStep^[4] u = y := by
    rw [show u = 1 + 2 ^ 4 * j by omega, shortcutIterate_add_pow,
      show shortcutStep^[4] 1 = 1 by decide, show shortcutSlope 4 1 = 9 by decide]
  have hstep : shortcutStep v = 243 * y - 106 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
    dsimp only [y]
    omega
  have h16 : y % 16 = 14 := by
    have h := Nat.mod_eq_zero_of_dvd hdiv
    rw [hstep] at h
    have hy : 106 ≤ 243 * y := by dsimp only [y]; omega
    omega
  have h81 : y % 81 = 10 ∨ y % 81 = 28 := by
    refine phaseSixRelay_ternary hd ?_
    simpa only [← hu] using hadm
  have hbase : 8 * u ≤ 2 ^ d * u := by
    change 2 ^ 3 * u ≤ 2 ^ d * u
    exact Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) (by omega))
  have hprice : 2 * y ≤ 2 ^ d * u :=
    (show 2 * y ≤ 8 * u by dsimp only [y]; omega).trans hbase
  have hphase : 6 = d + 2 ∨ 6 = d + 3 := by omega
  have hupper := triplingUpperHalving_upperLabel hp hupos (by decide : 2 ≤ 3) hphase hshape
  have hjoin := triplingAgreement_of_phaseSixRelay hp hW h16 h81 hprice hbelow
  rw [← hstep] at hjoin
  exact (phaseSixRelay_label hp (shortcutFork_halvings d u)).trans
    ((phaseSixRelay_label hp hleft).trans (hjoin.trans ((hp v).symm.trans hupper.symm)))

#print axioms triplingAgreement_of_phaseSixRelay
#print axioms triplingAgreement_of_phaseSixRelayCovered

end CollatzConjecture
