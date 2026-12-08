import Collatz.Ledger.TriplingClockFiftyThreeHigh

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private structure Clock53ShortRow where
  residue : ℕ
  endClocks : ℕ × ℕ
  path : List EarlySignedStep

private def clock53ShortRow : ℕ → Clock53ShortRow
  | 1 => ⟨1889981, (11, 2),
      [⟨226541862, 19, 0, 2, false, 2, 19, true⟩,
        ⟨35839630, 10, 4, 0, false, 19, 10, true⟩,
        ⟨71679259, 11, 4, 0, false, 10, 11, true⟩]⟩
  | 2 => ⟨147829, (8, 3),
      [⟨35438878, 20, 0, 0, true, 3, 20, true⟩,
        ⟨18922078, 8, 7, 0, false, 20, 8, true⟩]⟩
  | 3 => ⟨2465399, (15, 4),
      [⟨124670053, 13, 3, 0, false, 4, 13, true⟩,
        ⟨13148794, 5, 6, 0, false, 13, 5, true⟩,
        ⟨1893426328, 9, 8, 0, false, 5, 9, true⟩,
        ⟨4488121666, 15, 5, 0, true, 9, 15, true⟩]⟩
  | 4 => ⟨2029861, (15, 5),
      [⟨205291621, 14, 3, 0, false, 5, 14, true⟩,
        ⟨1231749685, 15, 4, 0, false, 14, 15, true⟩]⟩
  | 5 => ⟨217769, (16, 6),
      [⟨44048485, 15, 3, 0, false, 6, 15, true⟩,
        ⟨264290869, 16, 4, 0, false, 15, 16, true⟩]⟩
  | 6 => ⟨2500369, (17, 7),
      [⟨1011507301, 16, 3, 0, false, 7, 16, true⟩,
        ⟨6069043765, 17, 4, 0, false, 16, 17, true⟩]⟩
  | 7 => ⟨453023, (9, 8),
      [⟨366534757, 17, 3, 0, false, 8, 17, true⟩,
        ⟨38657962, 9, 6, 0, false, 17, 9, true⟩]⟩
  | 8 => ⟨1023673, (7, 9),
      [⟨1656479845, 18, 3, 0, false, 9, 18, true⟩,
        ⟨21838357, 7, 6, 0, false, 18, 7, true⟩]⟩
  | 9 => ⟨2903321, (8, 10),
      [⟨9396150373, 19, 3, 0, false, 10, 19, true⟩,
        ⟨123875029, 8, 6, 0, false, 19, 8, true⟩]⟩
  | 10 => ⟨654499, (9, 11),
      [⟨4236370021, 20, 3, 0, false, 11, 20, true⟩,
        ⟨55850581, 9, 6, 0, false, 20, 9, true⟩]⟩
  | 11 => ⟨1124411, (12, 12),
      [⟨4093855516, 16, 5, 0, false, 12, 16, true⟩,
        ⟨994806890389, 16, 10, 0, false, 16, 16, true⟩,
        ⟨186526291942, 12, 11, 0, false, 16, 12, true⟩]⟩
  | _ => ⟨0, (0, 0), []⟩

private def clock53ShortStart (s : ℕ) : EarlySignedAffine :=
  ⟨1 + 2 ^ s * (clock53ShortRow s).residue, 2 ^ s * 3188646⟩

private def clock53ShortTarget (s : ℕ) : EarlySignedAffine :=
  ⟨27 * (clock53ShortStart s).seed - 56, 27 * (clock53ShortStart s).stride⟩

private def clock53ShortBudget (s : ℕ) : EarlySignedAffine :=
  ⟨2 ^ 25 * (clock53ShortTarget s).seed, 2 ^ 25 * (clock53ShortTarget s).stride⟩

private theorem clock53ShortRowsChecked {s : ℕ} (hs : 1 ≤ s) (hmax : s ≤ 11) :
    let r := (clock53ShortRow s).residue
    (1 + 2 ^ s * r) % 1594323 = 591317 ∧ Odd r ∧ r < 3188646 ∧
    56 ≤ 27 * (clock53ShortStart s).seed ∧
    earlySignedCheck (clock53ShortBudget s) (clock53ShortTarget s) 0 (clock53ShortRow s).endClocks
      (clock53ShortStart s) (clock53ShortRow s).path = true := by
  interval_cases s <;> decide

/-- The eleven shorter binary widths each have an exact path for every
cofactor in the forced ternary residue. -/
theorem triplingClock53_shortCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w v s t : ℕ} (hs : 1 ≤ s) (hmax : s ≤ 11)
    (hw : w = 1 + 2 ^ s * t) (ht : Odd t) (hres : w % 1594323 = 591317)
    (hv : v + 56 = 27 * w) (hraw : 2 ^ 25 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P w ↔ P v := by
  let r := (clock53ShortRow s).residue
  obtain ⟨hr, hor, hrl, hposit, hchart⟩ := clock53ShortRowsChecked hs hmax
  have hm : Nat.ModEq 1594323 (1 + 2 ^ s * t) (1 + 2 ^ s * r) := by
    change (1 + 2 ^ s * t) % 1594323 = (1 + 2 ^ s * r) % 1594323
    rw [← hw, hres, hr]
  have ht3 := (Nat.ModEq.add_left_cancel' 1 hm).cancel_left_of_coprime
    ((by decide : Nat.Coprime 1594323 2).pow_right s)
  have ht2 : Nat.ModEq 2 t r := (Nat.odd_iff.mp ht).trans (Nat.odd_iff.mp hor).symm
  have htres := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 2 1594323)).mp ⟨ht2, ht3⟩
  change t % 3188646 = r % 3188646 at htres
  rw [Nat.mod_eq_of_lt hrl] at htres
  change t % 3188646 = r at htres
  let j := t / 3188646
  have htshape : t = r + 3188646 * j := by
    rw [← htres]
    exact (Nat.mod_add_div _ _).symm
  have hstart : (clock53ShortStart s).value j = w := by
    change 1 + 2 ^ s * r + (2 ^ s * 3188646) * j = w
    rw [hw, htshape]
    ring
  have htarg : (clock53ShortTarget s).value j = v := by
    have htarg' : (clock53ShortTarget s).value j + 56 = 27 * (clock53ShortStart s).value j := by
      simp only [clock53ShortTarget, EarlySignedAffine.value]
      rw [Nat.add_right_comm _ _ 56, Nat.sub_add_cancel hposit, mul_add, ← mul_assoc 27]
    rw [hstart, ← hv] at htarg'
    exact Nat.add_right_cancel htarg'
  have hbudget : (clock53ShortBudget s).value j ≤ b := by
    have hval : (clock53ShortBudget s).value j = 2 ^ 25 * (clock53ShortTarget s).value j := by
      simp only [clock53ShortBudget, EarlySignedAffine.value]
      ring
    rwa [hval, htarg]
  have hcmp := earlySignedCheck_sound hp hW hchart j hbudget hbelow
  rwa [hstart, htarg] at hcmp

private theorem clock53ShortWidth {w v : ℕ} (hv : Odd v)
    (hvw : v + 56 = 27 * w) (hres : w % 1594323 = 591317) (hnot : ¬ 2 ^ 12 ∣ v + 29) :
    ∃ s t, 1 ≤ s ∧ s ≤ 11 ∧ w = 1 + 2 ^ s * t ∧ Odd t := by
  have hlarge : 591317 ≤ w := hres ▸ Nat.mod_le w 1594323
  obtain ⟨s, t, hs, ht⟩ := adaptive_exists_odd_part (w - 1) (by omega)
  have hw : w = 1 + 2 ^ s * t := by omega
  have hlo : 1 ≤ s := by
    by_contra hn
    have hh : s = 0 := by omega
    rw [hh, pow_zero, one_mul] at hw
    have hv' := Nat.odd_iff.mp hv
    have ht' := Nat.odd_iff.mp ht
    clear hnot hres hlarge hs hn hh hv ht
    omega
  have hhi : s ≤ 11 := by
    by_contra hn
    apply hnot
    rw [triplingClock53_cofactorRelation hvw, hs]
    exact (Nat.pow_dvd_pow 2 (show 12 ≤ s from lt_of_not_ge hn)).trans
      ((dvd_mul_right (2 ^ s) t).trans (dvd_mul_left (2 ^ s * t) 27))
  exact ⟨s, t, hlo, hhi, hw, ht⟩

/-- All cofactors of the funded depth drop and of the direct phase-26
reference give agreement at clock 53. -/
theorem triplingAgreement_of_clockFiftyThreeReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 53 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  by_cases hh : 2 ^ 12 ∣ v + 29
  · exact triplingAgreement_of_clockFiftyThreeHigh hp hW hguard hmax hphase hshape hv hh hadm hbelow
  · refine triplingAgreement_of_clockFiftyThreeWithCofactor hp hW
      hguard hmax hphase hshape hv ?_ hadm hbelow
    intro w hvw hres hraw
    obtain ⟨s, t, hs, hmaxS, hw, ht⟩ := clock53ShortWidth hv hvw hres hh
    exact triplingClock53_shortCofactor hp hW hs hmaxS hw ht hres hvw hraw hbelow

#print axioms triplingClock53_shortCofactor
#print axioms triplingAgreement_of_clockFiftyThreeReturn

end CollatzConjecture
