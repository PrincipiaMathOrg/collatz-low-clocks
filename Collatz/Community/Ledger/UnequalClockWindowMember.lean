import Mathlib
import Collatz.Community.Ledger.UnequalClockNonempty
import Collatz.Community.Ledger.UnequalClockNonfall
import Collatz.Community.Ledger.UnequalClockWindow

/-!
# Window members exist at bitlength `r + 11` (n-4ee0ace044 §2, §4)

For every `h ≥ 230` there is a member `w` of the halving family (least clock `r`,
`v₂(3^(h+2) w - 1) = r`, `2^h w ≡ 17 mod 243`) with `2^(r+10) ≤ w < 2^(r+11)` such that the
`N₂ = 2^(h-2) w - 1` orbit stays `≥ 2^(h-2) w` for all `h - 2 + i` steps, `i ≤ r + 11`,
covering the whole window `m = bitlength(w) = r + 11` of the note.
-/

namespace CollatzConjecture.UnequalClockWindowMember


open CollatzConjecture.UnequalClockRigidity CollatzConjecture.UnequalClockNonempty
  CollatzConjecture.UnequalClockNonfall CollatzConjecture.UnequalClockWindow

theorem pow_gap (e : ℕ) : 2 ^ 48 * 2 ^ (230 + e) < 3 ^ (230 + e) := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [show 230 + (e + 1) = (230 + e) + 1 by omega, pow_succ 2 (230 + e), pow_succ 3 (230 + e)]
    rw [show (2 : ℕ) ^ 48 = 281474976710656 by norm_num] at ih ⊢
    generalize 2 ^ (230 + e) = X at ih ⊢
    generalize 3 ^ (230 + e) = Y at ih ⊢
    omega

theorem r_ge_49 {h r : ℕ} (hh : 230 ≤ h) (hr : 18 * 196609 * 3 ^ h ≤ 2 ^ (h + r)) : 49 ≤ r := by
  by_contra hlt
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hh
  have h1 : 2 ^ (230 + e + r) ≤ 2 ^ 48 * 2 ^ (230 + e) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 := pow_gap e
  norm_num at h1 h2
  omega

theorem window_simple {h w r j : ℕ} (hw : 0 < w) (hh : 2 ≤ h) (hr : 11 ≤ r)
    (hd : 2 ^ r ∣ 3 ^ (h + 2) * w - 1)
    (hc : 2 ^ (j + h + r) ≤ 8 * 3 ^ ((r - 11) / 2 + h + 1)) :
    2 ^ (h - 2) * w ≤ T^[(h - 2) + (r + j)] (2 ^ (h - 2) * w - 1) := by
  apply window_N2 hw hh hr hd
  obtain ⟨q, hq⟩ := hd
  rw [hq, Nat.mul_div_cancel_left q (by positivity)]
  have e1 : 4 * 2 ^ r * (2 ^ j * (2 ^ (h - 2) * w)) = 2 ^ (j + h + r) * w := by
    rw [show j + h + r = 2 + r + j + (h - 2) by omega, pow_add, pow_add, pow_add]; ring
  have e2 : 3 ^ ((r - 11) / 2 + h + 1) = 3 ^ ((r - 11) / 2) * 3 ^ (h + 1) := by
    rw [add_assoc, pow_add]
  have e3 : 3 ^ (h + 2) = 3 * 3 ^ (h + 1) := by rw [pow_succ]; ring
  have h5 : 2 * (3 ^ (h + 1) * w) ≤ 2 ^ r * q := by
    rw [← hq, e3, mul_assoc]
    have : 1 ≤ 3 ^ (h + 1) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have key : 4 * 2 ^ r * (2 ^ j * (2 ^ (h - 2) * w)) ≤ 4 * 2 ^ r * (3 ^ ((r - 11) / 2) * q) := calc 4 * 2 ^ r * (2 ^ j * (2 ^ (h - 2) * w)) = 2 ^ (j + h + r) * w := e1
    _ ≤ 8 * 3 ^ ((r - 11) / 2 + h + 1) * w := Nat.mul_le_mul_right w hc
    _ = 4 * 3 ^ ((r - 11) / 2) * (2 * (3 ^ (h + 1) * w)) := by rw [e2]; ring
    _ ≤ 4 * 3 ^ ((r - 11) / 2) * (2 ^ r * q) := Nat.mul_le_mul_left _ h5
    _ = 4 * 2 ^ r * (3 ^ ((r - 11) / 2) * q) := by ring
  exact Nat.le_of_mul_le_mul_left key (by positivity)

theorem clock_window {h r j : ℕ} (hh : 230 ≤ h) (hr : 18 * 196609 * 3 ^ h ≤ 2 ^ (h + r))
    (hmin : 2 ^ (h + r) < 2 * (18 * 196609 * 3 ^ h)) (hj : j ≤ 11) :
    2 ^ (j + h + r) ≤ 8 * 3 ^ ((r - 11) / 2 + h + 1) := by
  have h49 := r_ge_49 hh hr
  have h1 : 2 ^ (j + h + r) ≤ 2048 * 2 ^ (h + r) := by
    rw [show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 3 ^ (20 + h) ≤ 3 ^ ((r - 11) / 2 + h + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 3 ^ (20 + h) = 3486784401 * 3 ^ h := by rw [pow_add]; norm_num
  omega

/-- **A window member at bitlength `r + 11`, for every `h ≥ 230`.** -/
theorem member (h : ℕ) (hh : 230 ≤ h) :
    ∃ w r, 0 < w ∧ 2 ^ h * w % 243 = 17 ∧ r < h ∧ 18 * 196609 * 3 ^ h ≤ 2 ^ (h + r) ∧
      2 ^ (h + r) < 2 * (18 * 196609 * 3 ^ h) ∧
      2 ^ r ∣ 3 ^ (h + 2) * w - 1 ∧ ¬ 2 ^ (r + 1) ∣ 3 ^ (h + 2) * w - 1 ∧
      2 ^ (r + 10) ≤ w ∧ w < 2 ^ (r + 11) ∧
      ∀ i ≤ r + 11, 2 ^ (h - 2) * w ≤ T^[i + (h - 2)] (2 ^ (h - 2) * w - 1) := by
  obtain ⟨r, hr, hmin, hrh⟩ := UnequalClockSize.least_clock h (by omega)
  have h49 := r_ge_49 hh hr
  obtain ⟨w0, -, h243, h2⟩ := exists_w h r (by omega)
  set u := 2 ^ (r + 1) with hu
  have hu0 : 0 < u := by positivity
  have hlt : w0 % (243 * u) < 243 * u := Nat.mod_lt _ (by positivity)
  set a := w0 % (243 * u) with ha
  set w := a + 3 * (243 * u) with hwdef
  have hm : w ≡ w0 [MOD 243 * u] := by
    show (a + 3 * (243 * u)) % (243 * u) = w0 % (243 * u)
    rw [Nat.add_mul_mod_self_right, ha, Nat.mod_mod]
  have hm1 : 2 ^ h * w % 243 = 17 := by
    have := (Nat.ModEq.of_mul_right u hm).mul_left (2 ^ h)
    unfold Nat.ModEq at this; rw [this, h243]
  have hm2 : 3 ^ (h + 2) * w % u = 1 + 2 ^ r := by
    have := (Nat.ModEq.of_mul_left 243 hm).mul_left (3 ^ (h + 2))
    unfold Nat.ModEq at this; rw [this, h2]
  obtain ⟨hd, hnd⟩ := valuation hm2
  have e10 : 2 ^ (r + 10) = 512 * u := by
    rw [hu, show r + 10 = (r + 1) + 9 by omega, pow_add]; ring
  have e11 : 2 ^ (r + 11) = 1024 * u := by
    rw [hu, show r + 11 = (r + 1) + 10 by omega, pow_add]; ring
  have hw0 : 0 < w := by omega
  refine ⟨w, r, hw0, hm1, hrh, hr, hmin, hd, hnd, by omega, by omega, ?_⟩
  intro i hi
  rcases le_or_gt i r with hir | hir
  · exact nonfall_N2 (by omega) hw0 hrh hd hir
  · have := window_simple (j := i - r) hw0 (by omega) (by omega) hd
      (clock_window hh hr hmin (by omega))
    rwa [show (h - 2) + (r + (i - r)) = i + (h - 2) by omega] at this

end CollatzConjecture.UnequalClockWindowMember
