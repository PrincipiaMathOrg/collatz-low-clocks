import Collatz.Community.Ledger.BlockRunDescent

/-!
# Varying supercritical blocks separated by `10`: the exact recurrence and a sharp descent test

An orbit follows `W_0^{a_0} 10 W_1^{a_1} 10 ⋯`, where each `W_r` is supercritical
(`D_r = 3^{J_r} - 2^{K_r} > 0`, `c_r = bohm W_r`). Write `n_r` for the start of block `r` and
`D_r n_r + c_r = d_r · 2^{K_r a_r}`; divisibility holds by `BlockRunDescent.dvd_super`.

* `varying_identity`: the exact recurrence
  `4 D_r d_{r+1} 2^{K_{r+1} a_{r+1}} = D_{r+1} (3 · 3^{J_r a_r} d_r - 3 c_r + D_r) + 4 D_r c_{r+1}`.
* `step_descent`: with `P = 4 D_r 2^{K_{r+1} a_{r+1}}`, `A = 3 D_{r+1} 3^{J_r a_r}` and
  `X = D_{r+1}(D_r - 3 c_r) + 4 D_r c_{r+1}`, the two conditions `A ≤ P` and `A + X < P` force
  `d_{r+1} < d_r`. `step_descent_sharp` shows that the pair is also necessary for
  `d_{r+1} < d_r` to hold at every `d_r ≥ 1`.
* `spec_condition_insufficient`: the single condition `A + X < P` (the bonus item of
  `CLAUDE_SPEC`, Module 1, item 6) does **not** give descent. The start `n = 14` follows
  `011 · 10 · 1`, and the condition holds (`2 < 8`, since `X = -25`), yet
  `d_0 = 3 < d_1 = 7`.
* `no_varying_block_run`: if `A_r ≤ P_r` and `A_r + X_r < P_r` hold for every `r`, then no
  natural number follows `W_0^{a_0} 10 W_1^{a_1} 10 ⋯`.

No statement here claims either open Collatz step.
-/

namespace CollatzConjecture.VaryingBlockRunDescent

open CollatzConjecture.BlockRunDescent

/-- The separator `U = 10`. -/
def u10 : List Bool := [true, false]

theorem follows_u10 {m : ℕ} (h : Follows u10 m) : 4 * T^[2] m = 3 * m + 1 := by
  have := follows_eq u10 m h
  simpa [u10, bohm] using this

/-- **Exact recurrence** across one block `W^a 10`. -/
theorem varying_identity {W W' : List Bool} (hW : 2 ^ W.length < 3 ^ W.count true)
    {a a' n d d' : ℕ} (hf : Follows (wpow W a) n) (hu : Follows u10 (T^[W.length * a] n))
    (hd : superDef W * n + bohm W = d * 2 ^ (W.length * a))
    (hd' : superDef W' * T^[2] (T^[W.length * a] n) + bohm W' = d' * 2 ^ (W'.length * a')) :
    (4 * superDef W * d' * 2 ^ (W'.length * a') : ℤ) =
      superDef W' * (3 * 3 ^ (W.count true * a) * d - 3 * bohm W + superDef W) +
        4 * superDef W * bohm W' := by
  have hs := super_iter hW a n hf
  rw [hd] at hs
  have hpos : 0 < 2 ^ (W.length * a) := by positivity
  have e1 : superDef W * T^[W.length * a] n + bohm W = 3 ^ (W.count true * a) * d := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [hs]; ring
  have e2 := follows_u10 hu
  have e1' : ((superDef W : ℤ) * (T^[W.length * a] n : ℕ) + bohm W) =
      3 ^ (W.count true * a) * d := by exact_mod_cast e1
  have e2' : (4 * (T^[2] (T^[W.length * a] n) : ℕ) : ℤ) = 3 * (T^[W.length * a] n : ℕ) + 1 := by
    exact_mod_cast e2
  have e3' : ((superDef W' : ℤ) * (T^[2] (T^[W.length * a] n) : ℕ) + bohm W') =
      d' * 2 ^ (W'.length * a') := by exact_mod_cast hd'
  linear_combination (-(4 : ℤ) * superDef W) * e3' + ((superDef W : ℤ) * superDef W') * e2' +
    (3 * (superDef W' : ℤ)) * e1'

/-- **Sharp one-step descent.** -/
theorem step_descent {P A X d d' : ℤ} (hid : P * d' = A * d + X) (hP : 0 < P) (hd : 1 ≤ d)
    (hAP : A ≤ P) (hgap : A + X < P) : d' < d := by
  have h1 : A * d + X < P * d := by nlinarith
  by_contra h
  push Not at h
  nlinarith

/-- **Sharpness.** If `d' < d` holds at every `d ≥ 1` whenever `P d' = A d + X`, then
`A + X < P` and `A ≤ P` (the latter assuming `P ∣ A + X` and `P ∣ A`, which makes the
witnesses integral). -/
theorem step_descent_sharp {P A X : ℤ} (hP : 0 < P)
    (H : ∀ d d' : ℤ, 1 ≤ d → P * d' = A * d + X → d' < d) (hdiv : P ∣ A + X) (hA : P ∣ A) :
    A + X < P ∧ A ≤ P := by
  obtain ⟨k, hk⟩ := hdiv
  obtain ⟨j, hj⟩ := hA
  constructor
  · have := H 1 k le_rfl (by rw [← hk]; ring)
    nlinarith
  · by_contra hc
    push Not at hc
    have hj1 : 1 < j := by
      by_contra h; push Not at h; nlinarith
    -- take `d = 1 + |X| + |k|` large; `d' = j d + (k - j)` and `d' ≥ d`
    set d : ℤ := 1 + |k - j| with hddef
    have hd1 : 1 ≤ d := by have := abs_nonneg (k - j); linarith
    have hid : P * (j * d + (k - j)) = A * d + X := by
      have hX : X = P * k - A := by linarith
      rw [hX, hj]; ring
    have := H d (j * d + (k - j)) hd1 hid
    have hkj : -(k - j) ≤ |k - j| := neg_le_abs _
    nlinarith

/-- **The spec's single condition is not enough.** The start `14` follows `011 · 10 · 1`:
`14 → 7 → 11 → 17 → 26 → 13`. With `W = 011` (`D = 1`, `c = 10`) and `W' = 1` (`D' = 1`,
`c' = 1`), `D·14 + c = 3·2³` and `D'·13 + c' = 7·2`. The condition
`3 D' 3^J + X < 4 D 2^{K'}` reads `27 - 25 = 2 < 8`, yet `d₁ = 7 > d₀ = 3`. -/
theorem spec_condition_insufficient :
    Follows (wpow [false, true, true] 1 ++ u10 ++ wpow [true] 1) 14 ∧
      T^[5] 14 = 13 ∧
      superDef [false, true, true] * 14 + bohm [false, true, true] = 3 * 2 ^ 3 ∧
      superDef [true] * 13 + bohm [true] = 7 * 2 ^ 1 ∧
      (3 * (superDef [true] : ℤ) * 3 ^ 2 +
          ((superDef [true] : ℤ) * (superDef [false, true, true] - 3 * bohm [false, true, true]) +
            4 * superDef [false, true, true] * bohm [true]) <
        4 * superDef [false, true, true] * 2 ^ 1) ∧
      ¬ (7 < 3) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
  norm_num [superDef, bohm]

/-- Start of block `r` in `W_0^{a_0} 10 W_1^{a_1} 10 ⋯`. -/
def start (W : ℕ → List Bool) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => start W a r + (W r).length * a r + 2

theorem no_strictAnti_nat (d : ℕ → ℕ) (h : ∀ r, d (r + 1) < d r) : False := by
  have key : ∀ r, d r + r ≤ d 0 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => have := h r; omega
  have := key (d 0 + 1)
  omega

/-- **No orbit follows varying supercritical blocks separated by `10` under the sharp test.** -/
theorem no_varying_block_run (W : ℕ → List Bool) (a : ℕ → ℕ)
    (hW : ∀ r, 2 ^ (W r).length < 3 ^ (W r).count true)
    (hAP : ∀ r, 3 * (superDef (W (r + 1)) : ℤ) * 3 ^ ((W r).count true * a r) ≤
      4 * superDef (W r) * 2 ^ ((W (r + 1)).length * a (r + 1)))
    (hgap : ∀ r, 3 * (superDef (W (r + 1)) : ℤ) * 3 ^ ((W r).count true * a r) +
        ((superDef (W (r + 1)) : ℤ) * (superDef (W r) - 3 * bohm (W r)) +
          4 * superDef (W r) * bohm (W (r + 1))) <
      4 * superDef (W r) * 2 ^ ((W (r + 1)).length * a (r + 1)))
    (N : ℕ) :
    ¬ ∀ r, Follows (wpow (W r) (a r) ++ u10) (T^[start W a r] N) := by
  intro h
  set n : ℕ → ℕ := fun r => T^[start W a r] N with hn
  have hf : ∀ r, Follows (wpow (W r) (a r)) (n r) ∧
      Follows u10 (T^[(W r).length * a r] (n r)) := by
    intro r
    have := (follows_append _ _ _).mp (h r)
    rw [length_wpow] at this
    exact this
  have hnext : ∀ r, n (r + 1) = T^[2] (T^[(W r).length * a r] (n r)) := by
    intro r
    simp only [hn, start]
    rw [show start W a r + (W r).length * a r + 2 = 2 + ((W r).length * a r + start W a r) by
      ring, Function.iterate_add_apply, Function.iterate_add_apply]
  set d : ℕ → ℕ := fun r =>
    (superDef (W r) * n r + bohm (W r)) / 2 ^ ((W r).length * a r) with hddef
  have hd : ∀ r, superDef (W r) * n r + bohm (W r) = d r * 2 ^ ((W r).length * a r) := by
    intro r
    simp only [hddef]
    rw [Nat.div_mul_cancel (dvd_super (hW r) (hf r).1)]
  have hd1 : ∀ r, 1 ≤ d r := by
    intro r
    have hJ : 0 < (W r).count true := by
      rcases Nat.eq_zero_or_pos ((W r).count true) with h0 | h0
      · have := hW r; rw [h0] at this; simp at this
      · exact h0
    have hc := bohm_pos (W r) hJ
    have := hd r
    rcases Nat.eq_zero_or_pos (d r) with h0 | h0
    · rw [h0] at this; omega
    · exact h0
  apply no_strictAnti_nat d
  intro r
  have hid := varying_identity (hW r) (a' := a (r + 1)) (hf r).1 (hf r).2 (hd r)
    (by rw [← hnext]; exact hd (r + 1))
  have hDpos : (0 : ℤ) < superDef (W r) := by
    have := hW r; unfold superDef; omega
  have key := step_descent (P := 4 * superDef (W r) * 2 ^ ((W (r + 1)).length * a (r + 1)))
    (A := 3 * (superDef (W (r + 1)) : ℤ) * 3 ^ ((W r).count true * a r))
    (X := (superDef (W (r + 1)) : ℤ) * (superDef (W r) - 3 * bohm (W r)) +
      4 * superDef (W r) * bohm (W (r + 1)))
    (d := d r) (d' := d (r + 1)) (by rw [mul_comm _ ((d (r + 1) : ℕ) : ℤ)] at hid ⊢; linear_combination hid)
    (by positivity) (by exact_mod_cast hd1 r) (hAP r) (hgap r)
  exact_mod_cast key

end CollatzConjecture.VaryingBlockRunDescent
