import Collatz.Ledger.ShortcutHeightCap
import Mathlib.Data.Nat.Log

/-! Counting possible sources for a pure odd run on any finite height interval. -/

namespace CollatzConjecture

open Function

private theorem allOddSource_binary_dvd {f n : ℕ} (h : AllOddShortcutPrefix f n) : 2 ^ f ∣ n + 1 := by
  have hcop := ((by decide : Nat.Coprime 2 3).pow_left f).pow_right f
  apply hcop.dvd_of_dvd_mul_left
  rw [← shortcutIterate_add_one_of_allOdd h]
  exact dvd_mul_right _ _

/-- At a fixed odd-run length, the sources inject both into their target set
and into an interval of shifted binary quotients. -/
theorem shortcut_allOddSource_card_le {f L U : ℕ} {A B : Finset ℕ}
    (hrun : ∀ n ∈ A, AllOddShortcutPrefix f n)
    (hheight : ∀ n ∈ A, L ≤ n ∧ n ≤ U)
    (htarget : ∀ n ∈ A, shortcutStep^[f] n ∈ B) :
    A.card ≤ min B.card ((U + 1) / 2 ^ f - L / 2 ^ f) := by
  refine le_min ?_ ?_
  · apply Finset.card_le_card_of_injOn (shortcutStep^[f]) htarget
    intro x hx y hy hxy
    have h := (shortcutIterate_add_one_of_allOdd (hrun x hx)).symm.trans
      ((congrArg (fun v : ℕ => 2 ^ f * (v + 1)) hxy).trans
        (shortcutIterate_add_one_of_allOdd (hrun y hy)))
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (by positivity) h)
  · have hpow : 0 < (2 : ℕ) ^ f := by positivity
    have hquot (n : ℕ) (hn : n ∈ A) : (n + 1) / 2 ^ f * 2 ^ f = n + 1 :=
      Nat.div_mul_cancel (allOddSource_binary_dvd (hrun n hn))
    rw [← Nat.card_Ioc (L / 2 ^ f) ((U + 1) / 2 ^ f)]
    apply Finset.card_le_card_of_injOn (fun n : ℕ => (n + 1) / 2 ^ f)
    · intro n hn
      obtain ⟨hl, hu⟩ := hheight n hn
      apply Finset.mem_Ioc.mpr
      exact ⟨(Nat.div_lt_iff_lt_mul hpow).mpr (by rw [hquot n hn]; omega),
        Nat.div_le_div_right (by omega)⟩
    · intro x hx y hy hxy
      exact Nat.add_right_cancel ((hquot x hx).symm.trans
        ((congrArg (fun q : ℕ => q * 2 ^ f) hxy).trans (hquot y hy)))

/-- A run of any length from a bounded source already has a finite clock
cap, even when its endpoint ranges over an infinite reference orbit. -/
theorem shortcut_allOddSource_clock_le {f n U : ℕ}
    (hrun : AllOddShortcutPrefix f n) (hheight : n ≤ U) :
    f ≤ Nat.log 2 (U + 1) := by
  have hdvd := allOddSource_binary_dvd hrun
  have hpow := (Nat.le_of_dvd (by omega : 0 < n + 1) hdvd).trans
    (Nat.succ_le_succ hheight)
  exact Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) hpow

/-- One pure odd run of arbitrary length into finite target windows.
The exact bound sums only over the lengths that can occur below `U`. -/
theorem shortcut_allOddSource_card_le_sum {L U : ℕ} {A : Finset ℕ} (B : ℕ → Finset ℕ)
    (hheight : ∀ n ∈ A, L ≤ n ∧ n ≤ U)
    (hcover : ∀ n ∈ A, ∃ f, AllOddShortcutPrefix f n ∧ shortcutStep^[f] n ∈ B f) :
    A.card ≤ ∑ f ∈ Finset.range (Nat.log 2 (U + 1) + 1),
      min (B f).card ((U + 1) / 2 ^ f - L / 2 ^ f) := by
  classical
  have hchoice (n : ℕ) : ∃ f, ∀ hn : n ∈ A,
      AllOddShortcutPrefix f n ∧ shortcutStep^[f] n ∈ B f := by
    by_cases hn : n ∈ A
    · obtain ⟨f, h⟩ := hcover n hn
      exact ⟨f, fun _ => h⟩
    · exact ⟨0, fun hm => (hn hm).elim⟩
  choose clock hclock using hchoice
  rw [Finset.card_eq_sum_card_fiberwise (f := clock)
    (t := Finset.range (Nat.log 2 (U + 1) + 1)) (fun n hn => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (shortcut_allOddSource_clock_le (hclock n hn).1 (hheight n hn).2)))]
  apply Finset.sum_le_sum
  intro f _
  apply shortcut_allOddSource_card_le
  · intro n hn
    obtain ⟨hnA, hf⟩ := Finset.mem_filter.mp hn
    rw [← hf]
    exact (hclock n hnA).1
  · intro n hn
    exact hheight n (Finset.mem_filter.mp hn).1
  · intro n hn
    obtain ⟨hnA, hf⟩ := Finset.mem_filter.mp hn
    rw [← hf]
    exact (hclock n hnA).2

/-- A source at shifted height at most `2 * 2^L` cannot exceed shifted
height `2 * 3^L` before its first `L` shortcut inputs. -/
theorem shortcut_early_shiftedHeight_le_of_dyadicBound {n t L : ℕ}
    (hn : n + 1 ≤ 2 * 2 ^ L) (ht : t ≤ L) :
    shortcutStep^[t] n + 1 ≤ 2 * 3 ^ L := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ t)
  have htwo : (2 : ℕ) ^ L = 2 ^ (L - t) * 2 ^ t := by
    rw [← pow_add, Nat.sub_add_cancel ht]
  have hthree : (3 : ℕ) ^ L = 3 ^ (L - t) * 3 ^ t := by
    rw [← pow_add, Nat.sub_add_cancel ht]
  calc
    2 ^ t * (shortcutStep^[t] n + 1) ≤ shortcutSlope t n * n + 3 ^ t :=
      (shortcutIterate_add_one_bounds t n).2
    _ ≤ 3 ^ t * n + 3 ^ t := Nat.add_le_add_right
      (Nat.mul_le_mul_right n (shortcutSlope_le_three_pow t n)) _
    _ = 3 ^ t * (n + 1) := by ring
    _ ≤ 3 ^ t * (2 * 2 ^ L) := Nat.mul_le_mul_left _ hn
    _ = 3 ^ t * (2 * (2 ^ (L - t) * 2 ^ t)) := by rw [htwo]
    _ ≤ 3 ^ t * (2 * (3 ^ (L - t) * 2 ^ t)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 3) _)))
    _ = 2 ^ t * (2 * 3 ^ L) := by rw [hthree]; ring

/-- One complete shifted source interval contains at most one source for
each possible shortcut parity word of the corresponding length. -/
theorem shortcut_shiftedDyadicSources_card_le_words {L : ℕ} {A : Finset ℕ}
    (W : Finset (Fin L → Bool))
    (hheight : ∀ n ∈ A, 2 ^ L ≤ n + 1 ∧ n + 1 < 2 * 2 ^ L)
    (hwords : ∀ n ∈ A, shortcutParityWord L n ∈ W) : A.card ≤ W.card := by
  apply Finset.card_le_card_of_injOn (shortcutParityWord L) hwords
  intro x hx y hy hxy
  have hmod := shortcut_modEq_of_agreeing_parity (h := L) (x := x) (y := y) (fun j hj => by
    have hbit := congrFun hxy ⟨j, hj⟩
    simpa [shortcutParityWord] using hbit)
  have hmod' := hmod.add_right 1
  have hr (n : ℕ) (hn : n ∈ A) : (n + 1) % 2 ^ L = n + 1 - 2 ^ L := by
    obtain ⟨hl, hu⟩ := hheight n hn
    have hlt : n + 1 - 2 ^ L < 2 ^ L := by omega
    have he : n + 1 = (n + 1 - 2 ^ L) + 2 ^ L := (Nat.sub_add_cancel hl).symm
    calc
      (n + 1) % 2 ^ L = ((n + 1 - 2 ^ L) + 2 ^ L) % 2 ^ L := congrArg (· % 2 ^ L) he
      _ = n + 1 - 2 ^ L := by simp [Nat.mod_eq_of_lt hlt]
  change (x + 1) % 2 ^ L = (y + 1) % 2 ^ L at hmod'
  rw [hr x hx, hr y hy] at hmod'
  have hxl := (hheight x hx).1
  have hyl := (hheight y hy).1
  omega

end CollatzConjecture

open CollatzConjecture in
#print axioms shortcut_allOddSource_card_le
open CollatzConjecture in
#print axioms shortcut_allOddSource_clock_le
open CollatzConjecture in
#print axioms shortcut_allOddSource_card_le_sum
open CollatzConjecture in
#print axioms shortcut_early_shiftedHeight_le_of_dyadicBound
open CollatzConjecture in
#print axioms shortcut_shiftedDyadicSources_card_le_words
