import Collatz.Ledger.MinimumScorePhaseArithmetic
import Collatz.Ledger.ProtectedShortcutClocks

/-! # A mixed expanding suffix after an exponent-two inverse corridor -/

namespace CollatzConjecture

open Function

private theorem oddCount_eq_of_allOdd_for_mixed_corridor {k n : ℕ} (h : AllOddShortcutPrefix k n) :
    shortcutOddCount k n = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have h₀ : ¬Even n := h 0 (by omega)
    have htail : AllOddShortcutPrefix k (shortcutStep n) := by
      intro j hj
      rw [← iterate_succ_apply]
      exact h (j+1) (by omega)
    rw [shortcutOddCount, ite_eq_right h₀, ih htail]

/-- Starting at the end of the inverse corridor, the corresponding forward
path makes `L` odd departures in exactly `2*L` clocks. -/
theorem shortcut_exponent_two_corridor (L m : ℕ) :
    shortcutStep^[2*L] (1+2*4^L*m) = 1+2*3^L*m ∧
      shortcutOddCount (2*L) (1+2*4^L*m) = L := by
  induction L generalizing m with
  | zero => simp [shortcutOddCount]
  | succ L ih =>
    let x := 1+2*4^(L+1)*m
    let w := 1+2*4^L*(3*m)
    have ho : Odd x := ⟨4^(L+1)*m, by dsimp [x]; ring⟩
    have hA : 3*x+1 = (2 : ℕ)^2*w := by
      dsimp [x, w]
      rw [pow_succ (4 : ℕ) L]
      ring
    obtain ⟨hstep, hcount⟩ := shortcut_odd_return_of_affine ho (by decide) hA
    have hrest := ih (3*m)
    change shortcutStep^[2*(L+1)] x = 1+2*3^(L+1)*m ∧ shortcutOddCount (2*(L+1)) x = L+1
    refine ⟨?_, ?_⟩
    · rw [show 2*(L+1) = 2*L+2 by omega, iterate_add_apply, hstep]
      calc
        _ = 1+2*3^L*(3*m) := hrest.1
        _ = _ := by rw [pow_succ (3 : ℕ) L]; ring
    · rw [show 2*(L+1) = 2+2*L by omega, shortcutOddCount_add, hstep, hcount]
      change 1 + shortcutOddCount (2*L) (1+2*4^L*(3*m)) = L+1
      rw [hrest.2, Nat.add_comm]

/-- The inverse pair `(1,2)` followed by `k` inverse ones gives an actual odd
unit ancestor of `z` in the stated ternary cylinder, with `z` in residue two
modulo nine. -/
theorem shortcut_unit_ancestor_mixed_inverse_seed {z : ℕ} (k : ℕ)
    (h : (3 : ℕ)^(k+3) ∣ 4*z+1) :
    z % 9 = 2 ∧ ∃ u : ℕ, Odd u ∧ ¬3 ∣ u ∧
      shortcutStep^[k+3] u = z ∧ shortcutOddCount (k+3) u = k+2 := by
  obtain ⟨c, hc⟩ := h
  let A := 2^k*c
  let B := 3^k*c
  let u := 6*A-1
  let w := 6*B-1
  let v := (2*z-1)/3
  have hcpos : 0 < c := by
    by_contra! hh
    have heq : c = 0 := by omega
    simp [heq] at hc
  have hAp : 0 < A := by dsimp [A]; positivity
  have hBp : 0 < B := by dsimp [B]; positivity
  have hD : 4*z+1 = 27*B := by
    rw [hc, pow_add]
    dsimp [B]
    ring
  have hmod : z % 9 = 2 := by omega
  have huplus : u+1 = 6*A := by dsimp only [u]; omega
  have hwplus : w+1 = 6*B := by dsimp only [w]; omega
  have hUo : Odd u := Nat.odd_iff.mpr (by omega)
  have hWo : Odd w := Nat.odd_iff.mpr (by omega)
  have hUunit : ¬3 ∣ u := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have hVa : 3*v+1 = 2*z := by dsimp [v]; omega
  have hVo : Odd v := Nat.odd_iff.mpr (by omega)
  have hWa : 3*w+1 = 4*v := by omega
  have hpref : (2 : ℕ)^k ∣ u+1 := ⟨6*c, by rw [huplus]; dsimp [A]; ring⟩
  have hodd := allOddShortcutPrefix_of_dvd_add_one hpref
  have huht := shortcutIterate_add_one_of_allOdd hodd
  have hWtarget : (2 : ℕ)^k*(w+1) = 3^k*(u+1) := by
    rw [hwplus, huplus]
    dsimp [A, B]
    ring
  have hFirst : shortcutStep^[k] u = w := Nat.add_right_cancel
    (Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < (2 : ℕ)) k) (huht.trans hWtarget.symm))
  have hk := oddCount_eq_of_allOdd_for_mixed_corridor hodd
  have h2 := shortcut_odd_return_of_affine (e := 2) hWo (by decide)
    (show 3*w+1 = (2 : ℕ)^2*v from hWa)
  have h1 := shortcut_odd_return_of_affine (e := 1) hVo (by decide)
    (show 3*v+1 = (2 : ℕ)^1*z from hVa)
  have hmid : shortcutStep^[k+2] u = v := by
    rw [show k+2 = 2+k by omega, iterate_add_apply, hFirst, h2.1]
  have hmidCount : shortcutOddCount (k+2) u = k+1 := by
    rw [shortcutOddCount_add, hFirst, hk, h2.2]
  refine ⟨hmod, u, hUo, hUunit, ?_, ?_⟩
  · rw [show k+3 = 1+(k+2) by omega, iterate_add_apply, hmid, h1.1]
  · rw [show k+3 = (k+2)+1 by omega, shortcutOddCount_add, hmid, hmidCount, h1.2]

/-- An exponent-two inverse corridor followed by the mixed seed and an
all-ones segment reaches an actual odd unit at the exact total clock. -/
theorem shortcut_unit_ancestor_of_two_corridor_mixed_seed (L m k : ℕ)
    (h : (3 : ℕ)^(k+3) ∣ 4*(1+2*4^L*m)+1) :
    ∃ u : ℕ, Odd u ∧ ¬3 ∣ u ∧
      shortcutStep^[2*L+k+3] u = 1+2*3^L*m ∧ shortcutOddCount (2*L+k+3) u = L+k+2 := by
  obtain ⟨_, u, hu, hun, hhit, hc⟩ := shortcut_unit_ancestor_mixed_inverse_seed k h
  have hf := shortcut_exponent_two_corridor L m
  refine ⟨u, hu, hun, ?_, ?_⟩
  · rw [show 2*L+k+3 = 2*L+(k+3) by omega, iterate_add_apply, hhit]
    exact hf.1
  · rw [show 2*L+k+3 = k+3+2*L by omega, shortcutOddCount_add, hhit, hc]
    rw [hf.2]
    omega

/-- If the displayed clock exceeds the unit gain budget, an inverse-critical
root cannot lie in this mixed ternary cylinder. -/
theorem shortcut_mixed_seed_excluded_by_inverse_criticality (L m k : ℕ)
    (hcrit : ∀ u t : ℕ, Odd u → ¬3 ∣ u → shortcutStep^[t] u = 1+2*3^L*m →
      3^shortcutOddCount t u ≤ 2^t)
    (hgain : (2 : ℕ)^(2*L+k+3) < 3^(L+k+2)) :
    ¬ (3 : ℕ)^(k+3) ∣ 4*(1+2*4^L*m)+1 := by
  intro h
  obtain ⟨u, hu, hun, hhit, hc⟩ := shortcut_unit_ancestor_of_two_corridor_mixed_seed L m k h
  have hle := hcrit u _ hu hun hhit
  rw [hc] at hle
  exact hgain.not_ge hle

#print axioms shortcut_exponent_two_corridor
#print axioms shortcut_unit_ancestor_mixed_inverse_seed
#print axioms shortcut_unit_ancestor_of_two_corridor_mixed_seed
#print axioms shortcut_mixed_seed_excluded_by_inverse_criticality

end CollatzConjecture
