import Collatz.Ledger.AllOddExitSwitch
import Collatz.Community.Ledger.ProtectedWindowOrdinary

namespace CollatzConjecture.ProtectedWindowMergers

open Function

/-- Every prescribed protected window occurs in a full progression with a later
explicit merger to the half-size companion. -/
theorem exists_protected_merger_progression (F J : ℕ) :
    let j := 2 * max F 12
    let M := 2 ^ (j + 3) * 3 ^ max J 7
    ∃ r : ℕ, 0 < r ∧ r < M ∧
      ∀ t : ℕ,
        let n := r + M * t
        let b := (n - 1) / 2
        1 < n ∧ MixedShortcutCandidate n ∧ ShortcutClockProtected (j + 1) (max J 7) n ∧
          0 < b ∧ b < n ∧
          shortcutStep^[j + 3] n = shortcutStep^[j + 2] b ∧
          collatzStep^[2 * j + 4] n = collatzStep^[2 * j + 3] b ∧
          2 ^ (j + 3) ≤ 2 * (n + 1) ∧ 2 ^ (2 * j + 4) ≤ (n + 1) ^ 2 := by
  let j := 2 * max F 12
  let a := 2 ^ (j + 1)
  let d := 2 ^ (j + 3)
  let p := 3 ^ max J 7
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : d = 4 * a := by
    dsimp [a, d]
    rw [show j + 3 = (j + 1) + 2 by omega, pow_add]
    norm_num
    ring
  have hc : Nat.Coprime d p := by
    dsimp [d, p]
    exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  let rr := Nat.chineseRemainder hc (3 * a - 1) 0
  let r : ℕ := rr
  have hr : r < d * p :=
    Nat.chineseRemainder_lt_mul hc _ _ (by rw [hd]; positivity) (by dsimp [p]; positivity)
  have hsmall : 3 * a - 1 < d := by rw [hd]; omega
  have hmod : r % d = 3 * a - 1 := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hsmall] using rr.property.1
  have hp : p ∣ r := Nat.modEq_zero_iff_dvd.mp rr.property.2
  have hrpos : 0 < r := by
    by_contra! h
    have : r = 0 := by omega
    rw [this] at hmod
    simp at hmod
    omega
  have hjmod : (3 : ℕ) ^ j % 4 = 1 := by
    have hh : Nat.ModEq 4 (3 ^ 2) 1 := by decide
    have hhh := hh.pow (max F 12)
    simpa [j, pow_mul, Nat.ModEq] using hhh
  change ∃ r : ℕ, 0 < r ∧ r < d * p ∧ _
  refine ⟨r, hrpos, hr, fun t => ?_⟩
  let n := r + (d * p) * t
  let u := 3 + 4 * (r / d + p * t)
  have hu : 0 < u := by dsimp [u]; omega
  have hnshape : n = 2 ^ (j + 1) * u - 1 := by
    have he := Nat.mod_add_div r d
    rw [hmod] at he
    have hscale : a * u = 3 * a + d * (r / d) + (d * p) * t := by
      dsimp [u]
      rw [hd]
      ring
    change n = a * u - 1
    dsimp [n]
    omega
  have hnp : p ∣ n := by
    dsimp [n]
    exact dvd_add hp ⟨d * t, by ring⟩
  have h₃ : 3 ^ J ∣ n := (pow_dvd_pow (3 : ℕ) (Nat.le_max_left J 7)).trans hnp
  have hnp7 : 2187 ∣ n :=
    (pow_dvd_pow (3 : ℕ) (Nat.le_max_right J 7)).trans hnp
  have htwo : 2 ^ (j + 1) ∣ n + 1 := by
    have hprod : 0 < 2 ^ (j + 1) * u := by positivity
    rw [hnshape, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ (j + 1) * u)]
    exact dvd_mul_right _ _
  have hjF : F ≤ j + 1 := by dsimp [j]; omega
  have hF : 2 ^ F ∣ n + 1 := (pow_dvd_pow (2 : ℕ) hjF).trans htwo
  have h12 : 12 ≤ j + 1 := by dsimp [j]; omega
  have h4096 : 4096 ∣ n + 1 := (pow_dvd_pow (2 : ℕ) h12).trans htwo
  have hn : 0 < n := by dsimp [n]; omega
  have hnlarge : 2187 ≤ n := Nat.le_of_dvd hn hnp7
  have humod : u % 4 = 3 := by dsimp [u]; omega
  have hexit : 3 ^ j * u % 4 = 3 := by rw [Nat.mul_mod, hjmod, humod]
  have hmeet := allOddExit_shortcutMerger hu hexit
  have hbshape : (n - 1) / 2 = 2 ^ j * u - 1 := by
    rw [hnshape, pow_succ]
    have hpj : 0 < 2 ^ j * u := by positivity
    have he : 2 ^ j * 2 * u = 2 * (2 ^ j * u) := by ring
    rw [he]
    omega
  have hnplus : n + 1 = 2 ^ (j + 1) * u := by
    have hpj : 0 < 2 ^ (j + 1) * u := by positivity
    rw [hnshape, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ (j + 1) * u)]
  have hlow : 2 ^ (j + 2) ≤ n + 1 := by
    rw [hnplus, show j + 2 = (j + 1) + 1 by omega, pow_succ]
    exact Nat.mul_le_mul_left _ (by dsimp [u]; omega : 2 ≤ u)
  change 1 < n ∧ MixedShortcutCandidate n ∧ ShortcutClockProtected (j + 1) (max J 7) n ∧
    0 < (n - 1) / 2 ∧ (n - 1) / 2 < n ∧
      shortcutStep^[j + 3] n = shortcutStep^[j + 2] ((n - 1) / 2) ∧
      collatzStep^[2 * j + 4] n = collatzStep^[2 * j + 3] ((n - 1) / 2) ∧
      2 ^ (j + 3) ≤ 2 * (n + 1) ∧ 2 ^ (2 * j + 4) ≤ (n + 1) ^ 2
  refine ⟨by omega, mixedShortcutCandidate_of_dvd h4096 hnp7,
    shortcutClockProtected_of_dvd hn htwo hnp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbshape]
    have hfour : 2 ≤ 2 ^ j := by
      exact (show 2 ^ 1 ≤ 2 ^ j from Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega))
    have := Nat.mul_le_mul_right u hfour
    omega
  · rw [hbshape, hnshape, pow_succ]
    have hpj : 0 < 2 ^ j * u := by positivity
    have he : 2 ^ j * 2 * u = 2 * (2 ^ j * u) := by ring
    rw [he]
    omega
  · rw [hbshape, hnshape]
    simpa only [Nat.add_comm] using hmeet
  · rw [hbshape, hnshape]
    exact ProtectedWindowOrdinary.all_odd_exit_ordinary_clocks hu hexit
  · calc
      2 ^ (j + 3) = 2 * 2 ^ (j + 2) := by
        rw [show j + 3 = (j + 2) + 1 by omega, pow_succ]
        ring
      _ ≤ 2 * (n + 1) := Nat.mul_le_mul_left _ hlow
  · have he : 2 ^ (2 * j + 4) = (2 ^ (j + 2)) ^ 2 := by
      rw [← pow_mul]
      congr 1
      omega
    rw [he]
    exact Nat.pow_le_pow_left hlow 2

end CollatzConjecture.ProtectedWindowMergers
