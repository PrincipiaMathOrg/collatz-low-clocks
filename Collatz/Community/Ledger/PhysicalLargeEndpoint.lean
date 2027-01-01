import Collatz.Community.Ledger.OriginalMeetingClockDichotomy
import Collatz.Ledger.ProtectedShortcutClocks

import Collatz.Community.Ledger.ThreePhysicalFirstMeetings

namespace CollatzConjecture.PhysicalLargeEndpoint

open Function

private theorem small_period {d z : ℕ} (hd : 0 < d) (hz : 0 < z)
    (per : shortcutStep^[d] z = z) : z < 3^d := by
  obtain ⟨c, cap, affine⟩ := OriginalMeetingClockDichotomy.intercept d z
  rw [per] at affine
  have lo : shortcutSlope d z ≤ 2^d := Nat.le_of_mul_le_mul_right (by omega) hz
  have so : Odd (shortcutSlope d z) := by rw [shortcutSlope_eq_three_pow]; exact (by decide : Odd (3:ℕ)).pow
  have ev : Even ((2:ℕ)^d) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have diff : shortcutSlope d z ≠ 2^d := by intro eq; rw [eq] at so; exact (Nat.not_even_iff_odd.mpr so) ev
  have hmul := Nat.mul_le_mul_right z (show shortcutSlope d z+1 ≤ 2^d by omega)
  rw [Nat.add_mul,one_mul] at hmul
  have hpos := Nat.two_pow_pos d
  omega

/-- Two different time offsets ending at the same corner make the corner periodic. -/
private theorem lag_period {x y i j F : ℕ} (ij : i ≤ j) (jF : j ≤ F)
    (first : shortcutStep^[i] x = shortcutStep^[j] y)
    (last : shortcutStep^[F] x = shortcutStep^[F] y) :
    shortcutStep^[j-i] (shortcutStep^[F] x) = shortcutStep^[F] x := by
  have splitAt (a b z : ℕ) (ab : a ≤ b) : shortcutStep^[b] z = shortcutStep^[b-a] (shortcutStep^[a] z) := by rw [←iterate_add_apply,Nat.sub_add_cancel ab]
  calc
    _ = shortcutStep^[j-i] (shortcutStep^[F-j] (shortcutStep^[j] y)) := by rw [←splitAt j F y jF, ←last]
    _ = shortcutStep^[F-i] (shortcutStep^[i] x) := by rw [←iterate_add_apply, ←first, show j-i+(F-j) = F-i by omega]
    _ = _ := (splitAt i F x (ij.trans jF)).symm

/-- At a final endpoint at least `3^(F+1)`, an inequality one tick earlier ensures
that the final equal-clock meeting is unique in the full independent-clock square. -/
theorem first_of_large {B F : ℕ}
    (final : shortcutStep^[F+1] B = shortcutStep^[F+1] (9*B-1))
    (prior : shortcutStep^[F] B ≠ shortcutStep^[F] (9*B-1))
    (large : 3^(F+1) ≤ shortcutStep^[F+1] B) : ThreePhysicalFirstMeetings.First B (F+1) := by
  refine ⟨final, ?_⟩
  intro i j hi hj meet
  let z := shortcutStep^[F+1] B
  have hz : 0 < z := (by positivity : 0 < (3:ℕ)^(F+1)).trans_le large
  have noPeriod {d : ℕ} (hd : 0 < d) (hs : d ≤ F+1) (h : shortcutStep^[d] z = z) : False := (not_lt_of_ge large) ((small_period hd hz h).trans_le (Nat.pow_le_pow_right (by decide) hs))
  have eq : i = j := by
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (noPeriod (d := j-i) (by omega) (by omega) (lag_period lt.le hj meet final)).elim
    · exact eq
    · have loop := lag_period gt.le hi meet.symm final.symm
      rw [←final] at loop
      exact (noPeriod (d := i-j) (by omega) (by omega) loop).elim
  subst j
  have corner : i = F+1 := by
    by_contra ne
    have le : i ≤ F := by omega
    apply prior
    calc
      _ = shortcutStep^[F-i] (shortcutStep^[i] B) := by rw [←iterate_add_apply,Nat.sub_add_cancel le]
      _ = _ := by rw [meet,←iterate_add_apply,Nat.sub_add_cancel le]
  exact ⟨corner,corner⟩

#print axioms first_of_large

end CollatzConjecture.PhysicalLargeEndpoint
