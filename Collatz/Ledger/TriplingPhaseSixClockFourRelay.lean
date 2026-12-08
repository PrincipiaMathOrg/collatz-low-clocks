import Collatz.Ledger.TriplingAffineCofactorCharts
import Collatz.Ledger.TriplingRationalFiveCycle
import Collatz.Ledger.TriplingUpperHalvingReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 600

private theorem clockFourPhaseSix_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

def triplingPhaseSixClockFourResidue (d s : ℕ) : ℕ :=
  if s = 11 then (if d = 3 then 20599 else 24973)
  else if s = 12 then (if d = 3 then 20141 else 2645)
  else (if d = 3 then 229 else 30847)

private def clockFourPhaseSixFamily (d s : ℕ) : TriplingAffineCofactorFamily :=
  ⟨39366, triplingPhaseSixClockFourResidue d s, 208, 1, 0, 9 * 2 ^ (s - 11), 1⟩

private def clockFourPhaseSixChart (d s : ℕ) : TriplingAffineCofactorChart :=
  if s = 11 then
    ⟨0, 0, [⟨if d = 3 then 195310 else 236782, 9, 0, 0, false, 1, 9, false⟩], (8, 0)⟩
  else if s = 12 then
    ⟨0, 0, [⟨if d = 3 then 3055510 else 401302, 13, 0, 0, false, 1, 13, false⟩,
      ⟨if d = 3 then 143227 else 18811, 7, 1, 0, true, 10, 4, false⟩,
      ⟨if d = 3 then 12222012 else 1605180, 15, 0, 1, false, 0, 8, false⟩,
      ⟨if d = 3 then 381934 else 50158, 10, 0, 0, false, 15, 10, false⟩], (8, 0)⟩
  else
    ⟨0, 0, [⟨if d = 3 then 69507 else 9359235, 14, 0, 2, false, 1, 14, false⟩,
      ⟨if d = 3 then 8686 else 1169902, 11, 0, 0, false, 14, 11, false⟩], (8, 0)⟩

private theorem clockFourPhaseSix_checked {d s : ℕ} (hd : d = 3 ∨ d = 4)
    (hs : s = 11 ∨ s = 12 ∨ s = 13) :
    (clockFourPhaseSixChart d s).checked (clockFourPhaseSixFamily d s) = true := by
  rcases hd with rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> decide +kernel

/-- The same signed affine path at both depths handles each short ordinary exit. -/
theorem triplingAgreement_of_clockFourPhaseSixCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d s w : ℕ} (hd : d = 3 ∨ d = 4) (hs : s = 11 ∨ s = 12 ∨ s = 13)
    (hres : w % 39366 = triplingPhaseSixClockFourResidue d s) (hprice : 208 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P w ↔ P (1 + 9 * 2 ^ (s - 11) * w) := by
  have hi : (clockFourPhaseSixChart d s).index =
      (w / 39366) % 2 ^ (clockFourPhaseSixChart d s).precision := by
    rcases hs with rfl | rfl | rfl <;> simp [clockFourPhaseSixChart, Nat.mod_one]
  have h := triplingAgreement_of_affineCofactorChart hp hW (clockFourPhaseSix_checked hd hs)
    hres hi hprice hbelow
  simpa only [clockFourPhaseSixFamily, one_mul, add_zero, Nat.add_comm] using h

private theorem clockFourPhaseSix_oddPartMod {u d : ℕ} (hd : d = 3 ∨ d = 4)
    (hadm : (2 ^ d * u) % 9 = 1) : u % 9 = if d = 3 then 8 else 4 := by
  rcases hd with rfl | rfl
  · change 8 * u % 9 = 1 at hadm
    rw [Nat.mul_mod 8 u 9] at hadm
    norm_num at hadm ⊢
    have := Nat.mod_lt u (by decide : 0 < 9)
    omega
  · change 16 * u % 9 = 1 at hadm
    rw [Nat.mul_mod 16 u 9] at hadm
    norm_num at hadm ⊢
    have := Nat.mod_lt u (by decide : 0 < 9)
    omega

private theorem clockFourPhaseSix_unitMod {u w e a j r : ℕ}
    (hu : u % 9 = a) (hshape : 2 ^ e * w = 2187 * u + 13)
    (hi : (j * 2 ^ e) % 19683 = 1) (hr : (j * (2187 * a + 13)) % 19683 = r) : w % 19683 = r := by
  have he : 2187 * u + 13 = (2187 * a + 13) + 19683 * (u / 9) := by omega
  have hz : (19683 * (u / 9)) % 19683 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
  have hmod : (2187 * u + 13) % 19683 = (2187 * a + 13) % 19683 := by
    rw [he, Nat.add_mod, hz, Nat.add_zero, Nat.mod_mod]
  calc
    w % 19683 = ((j * 2 ^ e) * w) % 19683 := by
      rw [Nat.mul_mod (j * 2 ^ e) w 19683, hi, one_mul, Nat.mod_mod]
    _ = (j * (2187 * u + 13)) % 19683 := by rw [mul_assoc, hshape]
    _ = (j * (2187 * a + 13)) % 19683 := by
      rw [Nat.mul_mod j (2187 * u + 13) 19683, hmod, ← Nat.mul_mod]
    _ = r := hr

private theorem clockFourPhaseSix_oddMod {w r : ℕ} (hw : Odd w) (hr : Odd r)
    (hlt : r < 39366) (h : w % 19683 = r % 19683) : w % 39366 = r := by
  have hparity : w ≡ r [MOD 2] := (Nat.odd_iff.mp hw).trans (Nat.odd_iff.mp hr).symm
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 19683)).mp ⟨hparity, h⟩
  exact Eq.trans hboth (Nat.mod_eq_of_lt hlt)

private theorem clockFourPhaseSix_forcedResidue {d s u w : ℕ} (hd : d = 3 ∨ d = 4)
    (hs : s = 11 ∨ s = 12 ∨ s = 13) (hadm : (2 ^ d * u) % 9 = 1) (hw : Odd w)
    (hshape : 2 ^ (s + 5) * w = 2187 * u + 13) :
    w % 39366 = triplingPhaseSixClockFourResidue d s := by
  have hu := clockFourPhaseSix_oddPartMod hd hadm
  rcases hd with rfl | rfl <;> rcases hs with rfl | rfl | rfl
  · apply clockFourPhaseSix_oddMod hw (by decide) (by decide)
    exact clockFourPhaseSix_unitMod (j := 12856) hu hshape (by decide) (by decide)
  · apply clockFourPhaseSix_oddMod hw (by decide) (by decide)
    exact clockFourPhaseSix_unitMod (j := 6428) hu hshape (by decide) (by decide)
  · apply clockFourPhaseSix_oddMod hw (by decide) (by decide)
    exact clockFourPhaseSix_unitMod (j := 3214) hu hshape (by decide) (by decide)
  · apply clockFourPhaseSix_oddMod hw (by decide) (by decide)
    exact clockFourPhaseSix_unitMod (j := 12856) hu hshape (by decide) (by decide)
  · apply clockFourPhaseSix_oddMod hw (by decide) (by decide)
    exact clockFourPhaseSix_unitMod (j := 6428) hu hshape (by decide) (by decide)
  · apply clockFourPhaseSix_oddMod hw (by decide) (by decide)
    exact clockFourPhaseSix_unitMod (j := 3214) hu hshape (by decide) (by decide)

private theorem clockFourPhaseSix_cost {d s u w : ℕ} (hd : 3 ≤ d) (hs : 11 ≤ s)
    (hw : 0 < w) (hshape : 2 ^ (s + 5) * w = 2187 * u + 13) : 208 * w ≤ 2 ^ d * u := by
  have hpow : (2 : ℕ) ^ 16 ≤ 2 ^ (s + 5) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsize : 65536 * w ≤ 2187 * u + 13 := by
    rw [← hshape]
    exact Nat.mul_le_mul_right _ hpow
  have hbase : 8 * u ≤ 2 ^ d * u := by
    change 2 ^ 3 * u ≤ 2 ^ d * u
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd)
  exact (show 208 * w ≤ 8 * u by omega).trans hbase

private theorem clockFourPhaseSix_positiveReplay {s y w : ℕ} (hs : 11 ≤ s)
    (h : 81 * y = 73 + 2 ^ s * w) : shortcutStep^[11] y = 1 + 9 * 2 ^ (s - 11) * w := by
  have hcast : (81 : ℤ) * (y : ℤ) = 73 + 2 ^ (11 + (s - 11)) * (w : ℤ) := by
    rw [Nat.add_sub_of_le hs]
    exact_mod_cast h
  have hslope := shortcutRational_lift_numerator (by decide : (81 : ℤ) % 2 = 1) hcast
    (by decide : (shortcutRationalNumeratorStep 81)^[11] 73 = 81)
    (by decide : shortcutRationalOddCount 81 11 73 = 6)
  have he : (81 : ℤ) * (shortcutStep^[11] y : ℤ) =
      (81 : ℤ) * (1 + 9 * 2 ^ (s - 11) * (w : ℤ)) := by rw [hslope]; norm_num; ring
  exact_mod_cast mul_left_cancel₀ (by decide : (81 : ℤ) ≠ 0) he

def TriplingPhaseSixClockFourRelayCovered (b : ℕ) : Prop :=
  ∃ d u v s w : ℕ, b = 2 ^ d * u ∧ (d = 3 ∨ d = 4) ∧
    3 ^ 6 * u = 1 + 2 ^ 4 * v ∧ Odd v ∧ (s = 11 ∨ s = 12 ∨ s = 13) ∧ Odd w ∧ shortcutStep v = 2 ^ s * w

/-- Close both phase-six depths at clock four when the first exit has eleven through thirteen halvings. -/
theorem triplingAgreement_of_phaseSixClockFourRelayCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hadm : b % 9 = 1) (h : TriplingPhaseSixClockFourRelayCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, v, s, w, rfl, hd, hshape, hv, hs, hw, hsteps⟩ := h
  let j := u / 32
  let y := 22 + 27 * j
  have hvo := Nat.odd_iff.mp hv
  have hu : u = 25 + 32 * j := by omega
  have hupos : 0 < u := by omega
  have hleft : shortcutStep^[5] u = y := by
    rw [show u = 25 + 2 ^ 5 * j by omega, shortcutIterate_add_pow,
      show shortcutStep^[5] 25 = 22 by decide, show shortcutSlope 5 25 = 27 by decide]
  have hstep : shortcutStep v = (3 * v + 1) / 2 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
  have hY : 81 * y = 73 + 2 ^ s * w := by
    rw [← hsteps, hstep]
    dsimp only [y]
    omega
  have huY : 27 * u + 29 = 32 * y := by rw [hu]; dsimp only [y]; ring
  have hscaled : 2 ^ (s + 5) * w = 2187 * u + 13 := by
    rw [show 2 ^ (s + 5) * w = 32 * (2 ^ s * w) by rw [pow_add]; ring]
    apply Nat.add_right_cancel (m := 2336)
    calc
      _ = 32 * (73 + 2 ^ s * w) := by ring
      _ = 32 * (81 * y) := by rw [hY]
      _ = 81 * (27 * u + 29) := by rw [huY]; ring
      _ = _ := by ring
  have hres := clockFourPhaseSix_forcedResidue hd hs hadm hw hscaled
  have hprice := clockFourPhaseSix_cost (by omega : 3 ≤ d) (by omega : 11 ≤ s) hw.pos hscaled
  have hcmp := triplingAgreement_of_clockFourPhaseSixCofactor hp hW hd hs hres hprice hbelow
  have hland := clockFourPhaseSix_positiveReplay (by omega : 11 ≤ s) hY
  have hphase : 6 = d + 2 ∨ 6 = d + 3 := by omega
  have hupper := triplingUpperHalving_upperLabel hp hupos (by decide : 2 ≤ 4) hphase hshape
  exact (clockFourPhaseSix_label hp (shortcutFork_halvings d u)).trans
    ((clockFourPhaseSix_label hp hleft).trans ((clockFourPhaseSix_label hp hland).trans (hcmp.symm.trans
      ((clockFourPhaseSix_label hp (shortcutFork_halvings s w)).symm.trans
        ((clockFourPhaseSix_label hp (k := 1) hsteps).symm.trans hupper.symm)))))

#print axioms triplingAgreement_of_clockFourPhaseSixCofactor
#print axioms triplingAgreement_of_phaseSixClockFourRelayCovered

end CollatzConjecture
