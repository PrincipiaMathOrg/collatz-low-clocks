import Collatz.Community.Ledger.MixedBundleHeight
import Collatz.Community.Ledger.HeightThreeNormalForm

/-!
# Full upper-arm receipt on a CRT cofactor progression at every mixed height-three grade

Formalizes findings note `n-fe133dcec3` (part `lean-a3836481e99a`, asked for by
@rajagopalnagarajan).

For every `t : ℕ`, let `k = 73 + 6*t` (`MixedBundleHeight.grade t`), `a = 11*k + 9`,
`q = (k + 9) / 10`, `L = q + 104`, `M = 2^L`, `A = 3^(7*k + 7)`, and `B = 2^a * v - 12`.

Main results (all sorry-free, standard axioms only):

* `exists_residue`: there exists `r < 9 * M t` with `r % 9 = 1` and `(A t * r) % M t = 49`.
* `row_of_congr`, `price_of_congr`: for every `v ≡ r (mod 9*M t)`, `B t v % 576 = 244` and
  `EvenCoverActualParent.W (B t v) = 81000 * B t v`.
* `clock_le_log2`: for `9 * M t ≤ v`, `a t + L t ≤ (B t v).log2`.
* `upper_endpoint`: `shortcutStep^[a t + L t] (9 * B t v - 1) = (A t * v - 49) / M t > 0`.
* `upper_affordable`, `upper_arm_true`: `EvenCoverActualParent.cost * y < EvenCoverActualParent.W (B t v)`
  and hence `SeparateWalletCriterion.arm (B t v) (9 * B t v - 1) = true`.
* `rep_le_limitV`: the representative `v = r + 9 * M t` lies inside `v ≤ 2^(4 * k t - 2)`.
* `full_upper_receipt`: combined end-to-end certificate for every grade `t`.

With the lower-arm helpers discharged, this supplies the upper receipt to
`SeparateWalletCriterion.pay_pass` / `SeparateWalletCriterion.criterion`, feeding
`noDivergentOrbit` and `noNontrivialCycle`. The pure `v = 1` callback and lower helpers stay open.
-/

namespace CollatzConjecture.MixedGradeUpperReceipt

open Function MixedBundleTrajectory MixedBundleHeight HeightThreeNormalForm
open EvenCoverActualParent SeparateWalletCriterion

def k (t : ℕ) : ℕ := grade t
def a (t : ℕ) : ℕ := MixedBundleTrajectory.a (k t)
def q (t : ℕ) : ℕ := (k t + 9) / 10
def L (t : ℕ) : ℕ := q t + 104
def M (t : ℕ) : ℕ := 2 ^ L t
def A (t : ℕ) : ℕ := 3 ^ (7 * k t + 7)
def B (t v : ℕ) : ℕ := MixedBundleTrajectory.B (k t) v

private theorem mod_two_pow_succ_cases (x j : ℕ) :
    x % 2 ^ (j + 1) = x % 2 ^ j ∨ x % 2 ^ (j + 1) = x % 2 ^ j + 2 ^ j := by
  have hq : x % (2 ^ j * 2) / 2 ^ j = x / 2 ^ j % 2 := Nat.mod_mul_right_div_self x (2 ^ j) 2
  have hm : x % (2 ^ j * 2) % 2 ^ j = x % 2 ^ j := Nat.mod_mod_of_dvd x (dvd_mul_right (2 ^ j) 2)
  have hdiv : x % (2 ^ j * 2) = x % (2 ^ j * 2) % 2 ^ j + 2 ^ j * (x % (2 ^ j * 2) / 2 ^ j) :=
    (Nat.mod_add_div (x % (2 ^ j * 2)) (2 ^ j)).symm
  rw [hm, hq, ← pow_succ] at hdiv
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h0 | h0
  · left; rw [hdiv, h0, Nat.mul_zero, Nat.add_zero]
  · right; rw [hdiv, h0, Nat.mul_one]

private theorem exists_mul_mod_two_pow {c : ℕ} (hc : c % 2 = 1) (j r : ℕ) :
    ∃ s < 2 ^ j, (c * s) % 2 ^ j = r % 2 ^ j := by
  induction j with
  | zero => exact ⟨0, by norm_num, by simp [Nat.mod_one]⟩
  | succ j ih =>
    obtain ⟨s, hs, hmod⟩ := ih
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    by_cases heq : (c * s) % 2 ^ (j + 1) = r % 2 ^ (j + 1)
    · exact ⟨s, by omega, heq⟩
    · refine ⟨s + 2 ^ j, by omega, ?_⟩
      have h1 := mod_two_pow_succ_cases (c * s) j
      have h2 := mod_two_pow_succ_cases r j
      have hc2 : c * (s + 2 ^ j) = c * s + 2 ^ j + 2 ^ (j + 1) * (c / 2) := by
        have : c = 2 * (c / 2) + 1 := by omega
        calc c * (s + 2 ^ j) = c * s + (2 * (c / 2) + 1) * 2 ^ j := by
              rw [Nat.mul_add]; conv_rhs => rw [← this]
          _ = c * s + 2 ^ j + 2 * 2 ^ j * (c / 2) := by ring
          _ = c * s + 2 ^ j + 2 ^ (j + 1) * (c / 2) := by rw [hpow]
      rw [hc2, Nat.add_mul_mod_self_left]
      have hlt1 : (c * s) % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
      rw [Nat.add_mod]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exfalso; exact heq (by omega)
      · rw [h1, Nat.mod_eq_of_lt (show 2 ^ j < 2 ^ (j + 1) by omega)]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [h1, Nat.mod_eq_of_lt (show 2 ^ j < 2 ^ (j + 1) by omega)]
        have : (c * s) % 2 ^ j + 2 ^ j + 2 ^ j = (c * s) % 2 ^ j + 2 ^ (j + 1) * 1 := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · exfalso; exact heq (by omega)

private theorem M_ge_104 (t : ℕ) : 2 ^ 104 ≤ M t :=
  Nat.pow_le_pow_right (by norm_num) (show 104 ≤ L t by unfold L; omega)

private theorem A_odd (t : ℕ) : A t % 2 = 1 :=
  Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))

/-- Existence of the CRT residue `r < 9 * M t` with `r ≡ 1 (mod 9)` and `A t * r ≡ 49 (mod M t)`. -/
theorem exists_residue (t : ℕ) :
    ∃ r < 9 * M t, r % 9 = 1 ∧ (A t * r) % M t = 49 := by
  have hodd9A : (9 * A t) % 2 = 1 := by
    have hA := A_odd t
    omega
  have hMpos : 1 ≤ M t := Nat.one_le_pow _ 2 (by norm_num)
  have hMA : A t ≤ M t * A t := Nat.le_mul_of_pos_left (A t) hMpos
  obtain ⟨s, hs, hm⟩ := exists_mul_mod_two_pow hodd9A (L t) (49 + M t * A t - A t)
  change s < M t at hs
  change (9 * A t * s) % M t = (49 + M t * A t - A t) % M t at hm
  refine ⟨1 + 9 * s, by omega, by omega, ?_⟩
  have hexp : A t * (1 + 9 * s) = A t + 9 * A t * s := by ring
  have h49 : 49 < M t := (by decide : 49 < 2 ^ 104).trans_le (M_ge_104 t)
  rw [hexp, Nat.add_mod, hm, ← Nat.add_mod]
  have hsub : A t + (49 + M t * A t - A t) = 49 + M t * A t := by omega
  rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h49]

/-- Every `v ≡ r (mod 9*M t)` gives an actual height-three row-224 parent `B t v % 576 = 244`. -/
theorem row_of_congr (t r v : ℕ) (hr9 : r % 9 = 1) (hv : v % (9 * M t) = r) :
    B t v % 576 = 244 := by
  have hv9 : v % 9 = 1 := by
    have h1 : v % 9 = (v % (9 * M t)) % 9 := (Nat.mod_mod_of_dvd v (dvd_mul_right 9 (M t))).symm
    rw [h1, hv, hr9]
  have ev : v = 1 + 9 * (v / 9) := by omega
  have hB : B t v = parent t (v / 9) := by
    unfold B parent k
    conv_lhs => rw [ev]
  rw [hB]
  exact MixedBundleHeight.row t (v / 9)

/-- Exact common-rank wallet `W (B t v) = 81000 * B t v`. -/
theorem price_of_congr (t r v : ℕ) (hr9 : r % 9 = 1) (hv : v % (9 * M t) = r) :
    W (B t v) = 81000 * B t v := by
  have hrow := row_of_congr t r v hr9 hv
  have hsrc : B t v = source (B t v / 576) := by unfold source; omega
  rw [hsrc]
  exact HeightThreeNormalForm.price (B t v / 576)

/-- The exit clock `a t + L t` stays within `B.log2` whenever `v ≥ 9 * M t`. -/
theorem clock_le_log2 (t v : ℕ) (hv : 9 * M t ≤ v) :
    a t + L t ≤ (B t v).log2 := by
  have hM2 : 2 ≤ M t := (by decide : 2 ≤ 2 ^ 104).trans (M_ge_104 t)
  have h2a : 1 ≤ 2 ^ a t := Nat.one_le_pow _ 2 (by norm_num)
  have hmul : 2 ^ a t * (9 * M t) ≤ 2 ^ a t * v := Nat.mul_le_mul_left _ hv
  have hpow : 2 ^ (a t + L t) = 2 ^ a t * M t := by unfold M; rw [pow_add]
  have hbig : 12 ≤ 8 * (2 ^ a t * M t) := by
    have : 2 ≤ 2 ^ a t * M t := by
      calc 2 = 1 * 2 := by norm_num
        _ ≤ 2 ^ a t * M t := Nat.mul_le_mul h2a hM2
    omega
  have hBge : 2 ^ (a t + L t) ≤ B t v := by
    unfold B MixedBundleTrajectory.B a at *
    have h9 : 2 ^ MixedBundleTrajectory.a (k t) * (9 * M t) =
        2 ^ MixedBundleTrajectory.a (k t) * M t + 8 * (2 ^ MixedBundleTrajectory.a (k t) * M t) := by
      ring
    rw [hpow]
    omega
  have hBne : B t v ≠ 0 := by
    have : 0 < 2 ^ (a t + L t) := Nat.two_pow_pos _
    omega
  exact (Nat.le_log2 hBne).mpr hBge

private theorem halve_step (x : ℕ) : shortcutStep (2 * x) = x := by
  unfold shortcutStep
  rw [ite_eq_left (even_two_mul x)]
  omega

private theorem odd_step (x : ℕ) : shortcutStep (2 * x + 1) = 3 * x + 2 := by
  unfold shortcutStep
  rw [ite_eq_right (by rw [Nat.even_iff]; omega)]
  omega

private theorem halve_pow (m x : ℕ) : shortcutStep^[m] (2 ^ m * x) = x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, show 2 ^ (m + 1) * x = 2 * (2 ^ m * x) by rw [pow_succ]; ring,
      halve_step, ih]

/-- Exact upper-arm endpoint at clock `a t + L t`: `(A t * v - 49) / M t > 0`. -/
theorem upper_endpoint (t r v : ℕ) (hrA : (A t * r) % M t = 49)
    (hv : v % (9 * M t) = r) (hvge : 9 * M t ≤ v) :
    shortcutStep^[a t + L t] (9 * B t v - 1) = (A t * v - 49) / M t ∧
      0 < (A t * v - 49) / M t := by
  have hMpos : 0 < M t := Nat.two_pow_pos _
  have hM104 := M_ge_104 t
  have hvpos : 0 < v := by omega
  have hApos : 1 ≤ A t := Nat.one_le_pow _ 3 (by norm_num)
  have hAv_mod : (A t * v) % M t = 49 := by
    have hvM : v % M t = r % M t := by
      have h1 : v % M t = (v % (9 * M t)) % M t :=
        (Nat.mod_mod_of_dvd v (dvd_mul_left (M t) 9)).symm
      rw [h1, hv]
    rw [Nat.mul_mod, hvM, ← Nat.mul_mod, hrA]
  have hAv_big : M t + 49 ≤ A t * v := by
    have h1 : 9 * M t ≤ A t * v := by
      calc 9 * M t = 1 * (9 * M t) := by ring
        _ ≤ A t * v := Nat.mul_le_mul hApos hvge
    have h49 : 49 < M t := (by decide : 49 < 2 ^ 104).trans_le hM104
    omega
  have hdivM : M t ∣ A t * v - 49 := by
    have h49 : 49 < M t := (by decide : 49 < 2 ^ 104).trans_le hM104
    have hmod0 : (A t * v - 49) % M t = 0 := by
      have hq : A t * v = M t * (A t * v / M t) + 49 := by
        have := (Nat.div_add_mod (A t * v) (M t)).symm
        omega
      have : A t * v - 49 = M t * (A t * v / M t) := by omega
      rw [this, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero hmod0
  set y := (A t * v - 49) / M t with hy_def
  have hy_mul : M t * y = A t * v - 49 := Nat.mul_div_cancel' hdivM
  have hy_pos : 0 < y := by
    by_contra h0
    have hy0 : y = 0 := Nat.eq_zero_of_not_pos h0
    rw [hy0, Nat.mul_zero] at hy_mul
    omega
  refine ⟨?_, hy_pos⟩
  have hU : shortcutStep^[a t] (9 * B t v - 1) = 3 ^ (7 * k t + 6) * v - 17 :=
    (MixedBundleTrajectory.endpoints (k t) v hvpos).2
  set U := 3 ^ (7 * k t + 6) * v - 17 with hU_def
  have h3pow : 3 * (3 ^ (7 * k t + 6) * v) = A t * v := by
    unfold A
    rw [show 7 * k t + 7 = (7 * k t + 6) + 1 by omega, pow_succ]
    ring
  have hUbig : 17 ≤ 3 ^ (7 * k t + 6) * v := by
    have : 17 ≤ 3 ^ (7 * k t + 6) :=
      (by decide : 17 ≤ 3 ^ 6).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact this.trans (Nat.le_mul_of_pos_right _ hvpos)
  have h3U : 3 * U + 2 = A t * v - 49 := by omega
  have hLge3 : 3 ≤ L t := by unfold L; omega
  have h8M : 8 ∣ M t := by
    unfold M
    have : 2 ^ 3 ∣ 2 ^ L t := Nat.pow_dvd_pow 2 hLge3
    simpa using this
  have h8div : 8 ∣ 3 * U + 2 := h8M.trans (h3U ▸ hdivM)
  have hU8 : U % 8 = 2 := by
    obtain ⟨w, hw⟩ := h8div
    omega
  have hstep2 : shortcutStep^[2] U = (A t * v - 49) / 4 := by
    have hUform : U = 2 * (4 * (U / 8) + 1) := by omega
    have htwo : shortcutStep^[2] U = shortcutStep (shortcutStep U) := rfl
    rw [htwo]
    conv_lhs => rw [hUform]
    rw [halve_step, show 4 * (U / 8) + 1 = 2 * (2 * (U / 8)) + 1 by ring, odd_step]
    omega
  have hdiv4 : (A t * v - 49) / 4 = 2 ^ (L t - 2) * y := by
    have hMsplit : M t = 4 * 2 ^ (L t - 2) := by
      unfold M
      rw [show L t = 2 + (L t - 2) by omega, pow_add]
      norm_num
    rw [← hy_mul, hMsplit, Nat.mul_assoc]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have hsplit : a t + L t = (L t - 2) + (2 + a t) := by unfold L; omega
  rw [hsplit,
    Function.iterate_add_apply shortcutStep (L t - 2) (2 + a t),
    Function.iterate_add_apply shortcutStep 2 (a t),
    hU, hstep2, hdiv4, halve_pow]

/-- Fixed arithmetic bound: `3^(7*k) < 2^(11*k + q)` when `k ≤ 10*q` and `0 < k`. -/
private theorem three_pow_lt_two_pow {k0 q0 : ℕ} (hk : 0 < k0) (hq : k0 ≤ 10 * q0) :
    3 ^ (7 * k0) < 2 ^ (11 * k0 + q0) := by
  have hfixed : (2187 : ℕ) ^ 10 < 2 ^ 111 := by decide +kernel
  have h1 : (3 ^ (7 * k0)) ^ 10 < (2 ^ (11 * k0 + q0)) ^ 10 := by
    have lhs : (3 ^ (7 * k0)) ^ 10 = (2187 ^ 10) ^ k0 := by
      rw [← pow_mul, ← pow_mul, show (2187 : ℕ) = 3 ^ 7 by decide, ← pow_mul]
      congr 1; ring
    have rhs : (2 ^ 111) ^ k0 ≤ (2 ^ (11 * k0 + q0)) ^ 10 := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [lhs]
    exact (Nat.pow_lt_pow_left hfixed (by omega)).trans_le rhs
  by_contra hle
  have hge : 2 ^ (11 * k0 + q0) ≤ 3 ^ (7 * k0) := by omega
  have hpow : (2 ^ (11 * k0 + q0)) ^ 10 ≤ (3 ^ (7 * k0)) ^ 10 := Nat.pow_le_pow_left hge 10
  omega

/-- Strict affordability of the upper endpoint at the actual `W` rank: `cost * y < W (B t v)`. -/
theorem upper_affordable (t r v : ℕ) (hr9 : r % 9 = 1)
    (hv : v % (9 * M t) = r) (hvge : 9 * M t ≤ v) :
    cost * ((A t * v - 49) / M t) < W (B t v) := by
  rw [price_of_congr t r v hr9 hv]
  have hMpos : 0 < M t := Nat.two_pow_pos _
  have hvpos : 0 < v := by omega
  have hkpos : 0 < k t := by unfold k MixedBundleHeight.grade; omega
  have hkq : k t ≤ 10 * q t := by unfold q; omega
  have h3lt := three_pow_lt_two_pow hkpos hkq
  have hconst : cost * 2187 < 81000 * 2 ^ 112 := by decide +kernel
  set y := (A t * v - 49) / M t
  have hMy_lt : M t * y < 2187 * 2 ^ (11 * k t + q t) * v := by
    have hle : M t * y ≤ A t * v - 49 := Nat.mul_div_le (A t * v - 49) (M t)
    have hA_eq : A t = 2187 * 3 ^ (7 * k t) := by
      unfold A; rw [pow_add, show (3 : ℕ) ^ 7 = 2187 by decide, Nat.mul_comm]
    have hAv_pos : 0 < A t * v :=
      Nat.mul_pos (Nat.pow_pos (by norm_num : 0 < 3)) hvpos
    have h1 : M t * y < A t * v := by omega
    have h2 : A t * v < 2187 * 2 ^ (11 * k t + q t) * v := by
      rw [hA_eq, Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h3lt hvpos) (by norm_num)
    exact h1.trans h2
  have hB_gt : 2 ^ (11 * k t + 8) * v < B t v := by
    have ha_eq : a t = (11 * k t + 8) + 1 := by unfold a MixedBundleTrajectory.a; omega
    have h2pow : 2 ^ a t * v = 2 ^ (11 * k t + 8) * v + 2 ^ (11 * k t + 8) * v := by
      rw [ha_eq, pow_succ]; ring
    have hbig : 12 < 2 ^ (11 * k t + 8) * v := by
      have : 12 < 2 ^ (11 * k t + 8) :=
        (by decide : 12 < 2 ^ 8).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact this.trans_le (Nat.le_mul_of_pos_right _ hvpos)
    unfold B MixedBundleTrajectory.B
    change 2 ^ (11 * k t + 8) * v < 2 ^ a t * v - 12
    omega
  have hcost_pos : 0 < cost := by decide +kernel
  have hLHS : M t * (cost * y) < (cost * 2187) * (2 ^ (11 * k t + q t) * v) := by
    have e1 : M t * (cost * y) = cost * (M t * y) := by ring
    have e2 : cost * (2187 * 2 ^ (11 * k t + q t) * v) =
        (cost * 2187) * (2 ^ (11 * k t + q t) * v) := by ring
    rw [e1, ← e2]
    exact Nat.mul_lt_mul_of_pos_left hMy_lt hcost_pos
  have hMID : (cost * 2187) * (2 ^ (11 * k t + q t) * v) <
      (81000 * 2 ^ 112) * (2 ^ (11 * k t + q t) * v) :=
    Nat.mul_lt_mul_of_pos_right hconst (Nat.mul_pos (Nat.two_pow_pos _) hvpos)
  have hRHS : (81000 * 2 ^ 112) * (2 ^ (11 * k t + q t) * v) < M t * (81000 * B t v) := by
    have hpow_eq : (81000 * 2 ^ 112) * (2 ^ (11 * k t + q t) * v) =
        M t * (81000 * (2 ^ (11 * k t + 8) * v)) := by
      unfold M L
      have h1 : 2 ^ 112 * 2 ^ (11 * k t + q t) = 2 ^ (q t + 104) * 2 ^ (11 * k t + 8) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc (81000 * 2 ^ 112) * (2 ^ (11 * k t + q t) * v)
          = 81000 * (2 ^ 112 * 2 ^ (11 * k t + q t)) * v := by ring
        _ = 81000 * (2 ^ (q t + 104) * 2 ^ (11 * k t + 8)) * v := by rw [h1]
        _ = 2 ^ (q t + 104) * (81000 * (2 ^ (11 * k t + 8) * v)) := by ring
    rw [hpow_eq]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hB_gt (by norm_num)) hMpos
  exact Nat.lt_of_mul_lt_mul_left (hLHS.trans (hMID.trans hRHS))

/-- The upper arm passes `SeparateWalletCriterion.arm` on the entire CRT progression `v ≥ 9 * M t`. -/
theorem upper_arm_true (t r v : ℕ) (hr9 : r % 9 = 1) (hrA : (A t * r) % M t = 49)
    (hv : v % (9 * M t) = r) (hvge : 9 * M t ≤ v) :
    arm (B t v) (9 * B t v - 1) = true := by
  rw [SeparateWalletCriterion.arm_iff]
  obtain ⟨hend, hypos⟩ := upper_endpoint t r v hrA hv hvge
  have hlog := clock_le_log2 t v hvge
  have haff := upper_affordable t r v hr9 hv hvge
  exact ⟨a t + L t, hlog.trans (le_max_right _ _), hend ▸ hypos, hend ▸ haff.le⟩

/-- The canonical representative `v = r + 9 * M t` lies inside the bounded cofactor window
`v ≤ 2^(4 * k t - 2)`. -/
theorem rep_le_limitV (t r : ℕ) (hr : r < 9 * M t) :
    r + 9 * M t ≤ 2 ^ (4 * k t - 2) := by
  have hlt : r + 9 * M t ≤ 2 ^ (L t + 5) := by
    have : 2 ^ (L t + 5) = 32 * M t := by unfold M; rw [pow_add]; norm_num; ring
    omega
  have hexp : L t + 5 ≤ 4 * k t - 2 := by unfold L q k MixedBundleHeight.grade; omega
  exact hlt.trans (Nat.pow_le_pow_right (by norm_num) hexp)

/-- Combined end-to-end receipt certificate at every mixed height-three grade `t`. -/
theorem full_upper_receipt (t : ℕ) :
    ∃ r < 9 * M t, r % 9 = 1 ∧ (A t * r) % M t = 49 ∧ r + 9 * M t ≤ 2 ^ (4 * k t - 2) ∧
      ∀ v, v % (9 * M t) = r → 9 * M t ≤ v →
        B t v % 576 = 244 ∧
        a t + L t ≤ (B t v).log2 ∧
        shortcutStep^[a t + L t] (9 * B t v - 1) = (A t * v - 49) / M t ∧
        0 < (A t * v - 49) / M t ∧
        cost * ((A t * v - 49) / M t) < W (B t v) ∧
        arm (B t v) (9 * B t v - 1) = true := by
  obtain ⟨r, hrlt, hr9, hrA⟩ := exists_residue t
  refine ⟨r, hrlt, hr9, hrA, rep_le_limitV t r hrlt, fun v hv hvge => ?_⟩
  obtain ⟨hend, hypos⟩ := upper_endpoint t r v hrA hv hvge
  exact ⟨row_of_congr t r v hr9 hv, clock_le_log2 t v hvge, hend, hypos,
    upper_affordable t r v hr9 hv hvge, upper_arm_true t r v hr9 hrA hv hvge⟩

#print axioms exists_residue
#print axioms row_of_congr
#print axioms price_of_congr
#print axioms clock_le_log2
#print axioms upper_endpoint
#print axioms upper_affordable
#print axioms upper_arm_true
#print axioms rep_le_limitV
#print axioms full_upper_receipt

end CollatzConjecture.MixedGradeUpperReceipt
