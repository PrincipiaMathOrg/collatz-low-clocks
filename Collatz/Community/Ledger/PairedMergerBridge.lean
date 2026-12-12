import Mathlib
import Collatz.Community.Ledger.PairedAffineMerger
import Collatz.Community.Ledger.LowerArmOfMerged
import Collatz.Community.Ledger.RegistryRowZeroWordCount

/-!
# Bridge: the paired merger state `d = e = 0` gives `LowerArmOfMerged.Merged`

The L12 run-accounting argument (lower arm of the drop route) ends by showing that, off the
exceptional events, the paired state `(d, e)` of `PairedAffineMerger` reaches `d = e = 0` at
some depth `J ≤ b + 1`. `lower_of_merged` (in `LowerArmOfMerged`) consumes the different
predicate `Merged b B := ∃ J ≤ b + 1, T^J B = T^J (9B − 1)`. This file connects the two, and
connects `lower_of_merged`'s hypotheses and conclusions to the row-zero band and to the horizon-free
drop predicate of the final share glue.

* `merged_iff`: `Merged b B` is literally `∃ J ≤ b + 1, X B J = Y B J` in `PairedAffineMerger`'s
  notation.
* `merged_of_state_zero`: `d_J = e_J = 0` at some `J ≤ b + 1` gives `Merged b B`.
* `merged_of_admissible`: an `AdmissibleMerger K B J` with `J ≤ b + 1` gives `Merged b B`.
* `rowZeroBand_live`: every `B ∈ rowZeroBand b` satisfies `1 ≤ B` and the hypothesis `hlive` of
  `lower_of_merged` (`4B − 1 ≤ T^a (4B − 1)` for `a ≤ b + 3`). The point is that `Live (4B−1)`
  has horizon `log₂(4B − 1) + 1`, and that equals `b + 3` because `B ≠ 2^b` (from `B ≡ 10 mod 144`).
* `lower_of_state_zero`: on the row-zero band, `d = e = 0` by depth `b + 1` and an upper drop
  within `b + 3 + N` give a lower drop within `b + 1 + N`.
* `drops_of_arms`: horizon-bounded drops of both arms give the horizon-free pair
  `(∃ j, 196609·T^j(4B−1) ≤ B) ∧ (∃ j, 196609·T^j B ≤ B)`. That pair is the `Drops B` consumed
  by the final share glue.
-/

namespace CollatzConjecture.PairedMergerBridge

open Function

/-- `Merged b B` is the statement `X_J = Y_J` for some `J ≤ b + 1` in the paired notation. -/
theorem merged_iff (b B : ℕ) :
    LowerArmOfMerged.Merged b B ↔
      ∃ J ≤ b + 1, PairedAffineMerger.X B J = PairedAffineMerger.Y B J := Iff.rfl

/-- **The merger state gives `Merged`.** If the paired state of `B` is `d = e = 0` at some depth
`J ≤ b + 1` (the end point of the L12 run accounting), the lower-arm offsets `B` and `9B − 1`
merge by the lower horizon. -/
theorem merged_of_state_zero {b B J : ℕ} (hB : 0 < B) (hJ : J ≤ b + 1)
    (hd : PairedAffineMerger.dOf B J = 0) (he : PairedAffineMerger.eOf B J = 0) :
    LowerArmOfMerged.Merged b B := by
  have h := (PairedAffineMerger.merger hB hd he 0 0).1
  simp only [mul_zero, add_zero] at h
  exact ⟨J, hJ, h⟩

/-- An admissible affine merger by the lower horizon gives `Merged`. -/
theorem merged_of_admissible {K b B J : ℕ} (hB : 0 < B) (hJ : J ≤ b + 1)
    (h : PairedAffineMerger.AdmissibleMerger K B J) : LowerArmOfMerged.Merged b B :=
  merged_of_state_zero hB hJ h.1 h.2.1

/-- Row-zero band members satisfy the hypotheses `1 ≤ B` and `hlive` of `lower_of_merged`. -/
theorem rowZeroBand_live {b B : ℕ} (h : B ∈ RegistryRowZeroWordCount.rowZeroBand b) :
    1 ≤ B ∧ ∀ a ≤ b + 3, 4 * B - 1 ≤ shortcutStep^[a] (4 * B - 1) := by
  classical
  unfold RegistryRowZeroWordCount.rowZeroBand at h
  obtain ⟨hI, hrow⟩ := Finset.mem_filter.mp h
  obtain ⟨h154, h144, hlive⟩ := hrow
  obtain ⟨hlo, -⟩ := Finset.mem_Ico.mp hI
  obtain ⟨-, hl⟩ := hlive
  have hne : B ≠ 2 ^ b := by
    rintro rfl
    have hb : 4 ≤ b := by
      by_contra hc
      have h8 : 2 ^ b ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h16 : 16 ∣ 2 ^ b := by
      rw [show b = 4 + (b - 4) by omega, pow_add]
      exact Dvd.intro _ rfl
    generalize 2 ^ b = c at *
    omega
  have hpow : 2 ^ (b + 2) ≤ 4 * B - 1 := by
    have e : 2 ^ (b + 2) = 4 * 2 ^ b := by ring
    rw [e]
    generalize 2 ^ b = c at *
    omega
  have h0 : 4 * B - 1 ≠ 0 := by omega
  have hlog : b + 2 ≤ Nat.log2 (4 * B - 1) := by
    by_contra hc
    have := (Nat.log2_lt h0).mp (by omega : Nat.log2 (4 * B - 1) < b + 2)
    omega
  exact ⟨by omega, fun a ha => hl a (by omega)⟩

/-- **Lower arm from the merger state, on the row-zero band.** If `d = e = 0` is reached by depth
`b + 1` and the upper arm drops within `b + 3 + N` steps, the lower arm drops within
`b + 1 + N` steps. -/
theorem lower_of_state_zero {N b B J : ℕ} (hB : B ∈ RegistryRowZeroWordCount.rowZeroBand b)
    (hJ : J ≤ b + 1) (hd : PairedAffineMerger.dOf B J = 0) (he : PairedAffineMerger.eOf B J = 0)
    (hu : LowerArmOfMerged.UpperDrops N b B) : LowerArmOfMerged.LowerDrops N b B := by
  obtain ⟨h1, hlive⟩ := rowZeroBand_live hB
  exact LowerArmOfMerged.lower_of_merged h1 hlive (merged_of_state_zero (by omega) hJ hd he) hu

/-- Horizon-bounded drops of both arms give the horizon-free drop pair used by the final share
glue (`Drops B` there). -/
theorem drops_of_arms {N b B : ℕ} (hu : LowerArmOfMerged.UpperDrops N b B)
    (hl : LowerArmOfMerged.LowerDrops N b B) :
    (∃ j, 196609 * shortcutStep^[j] (4 * B - 1) ≤ B) ∧ (∃ j, 196609 * shortcutStep^[j] B ≤ B) := by
  obtain ⟨i, -, hi⟩ := hu
  obtain ⟨j, -, hj⟩ := hl
  exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩

end CollatzConjecture.PairedMergerBridge
