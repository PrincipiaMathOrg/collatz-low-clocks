import Mathlib
import Collatz.Ledger.ProtectedShortcutClocks

/-! # The second odd-run cutoff and its paid variable exit ((3;0,3) height-four band)

Exact arithmetic behind notes n-1c41a18f69 and n-6d38ae95a8, as two conditional
lemmas.  Neither claims whole-cofactor coverage of the (3;0,3) callback.

Setting (n-8459e0750d): `e = 11 n + r`, `27 (B+5) = 2^(e+3) m`, `81 ∣ m`,
`U = 7 n + a_r`, first upper departure `D = x_r + 3^U m` on the `-17` cycle,
`E = D / 2^δ_r`, `C_r = x_r + 1 + δ_r`, so `2^δ (E+1) = 3^U m + C_r`.

1. `v3_exact`: `v₃(E+1) = c_r` with `c = (1,0,0,0,4,1,0,0,3,0,1)`.
2. `oddRun_inverse`: after `k` odd shortcut steps and `i` odd inverses,
   `3^i 2^k (Q+1) = 2^i 3^k (E+1)` and `i ≤ k + c`; hence `2^c (E+1) ≤ 3^c (Q+1)`.
3. `endpoint_gt`: for `n ≥ (32,20,14,7,15,18,6,0,1,0,10)_r` every such endpoint has
   `9 B < Q + 1`.
4. `paid_exit`: if `E+1 = 2^J t`, `3^J t - 1 = 2^H w`, `C < 0` and
   `256·27·3^(U+J) ≤ 2^(H+e+3+δ+J)`, then `256 w < B+5` and `38 w < B`;
   `exit_trace` gives the actual shortcut trace `T^(J+H) E = w`.
-/

namespace CollatzConjecture
namespace TriplingSecondOddRunCutoff

open Function

/-! ## The `-17` cycle phase table -/

/-- The shortcut map on the integers. -/
def zStep (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Signed phase `x_r = zStep^[r] (-17)`. -/
def phaseX : Fin 11 → ℤ := ![-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34]
/-- Number of odd moves among the first `r` steps from `-17`. -/
def phaseA : Fin 11 → ℕ := ![0, 1, 2, 3, 4, 4, 5, 6, 7, 7, 7]
/-- `δ_r = 1` iff `x_r` is odd. -/
def phaseDelta : Fin 11 → ℕ := ![1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0]
/-- `C_r = x_r + 1 + δ_r`. -/
def phaseC (r : Fin 11) : ℤ := phaseX r + 1 + (phaseDelta r : ℤ)
/-- `c_r = v₃(C_r)`. -/
def phaseCv3 : Fin 11 → ℕ := ![1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 1]
/-- Per-phase number of full `-17` laps above which the cutoff holds. -/
def threshold : Fin 11 → ℕ := ![32, 20, 14, 7, 15, 18, 6, 0, 1, 0, 10]

theorem phaseX_iterate (r : Fin 11) : zStep^[(r : ℕ)] (-17) = phaseX r := by
  fin_cases r <;> decide

theorem cycle_closes : zStep^[11] (-17) = -17 := by
  decide

theorem phaseA_count (r : Fin 11) :
    phaseA r = ((List.range r).filter (fun j => zStep^[j] (-17) % 2 ≠ 0)).length := by
  fin_cases r <;> decide

theorem phaseDelta_odd (r : Fin 11) :
    (phaseDelta r = 1 ↔ phaseX r % 2 ≠ 0) ∧ phaseDelta r ≤ 1 := by
  fin_cases r <;> decide

theorem phaseC_values :
    (List.finRange 11).map phaseC = [-15, -23, -35, -53, -81, -39, -59, -89, -135, -67, -33] := by
  decide

/-! ## 1. Exact `v₃(E+1)` -/

/-- **Exact `c = v₃(E+1)`.** Whenever `U ≥ 1` and `81 ∣ m`. -/
theorem v3_exact (r : Fin 11) {U : ℕ} (hU : 1 ≤ U) {m E : ℤ} (hm : 81 ∣ m)
    (hE : 2 ^ phaseDelta r * (E + 1) = 3 ^ U * m + phaseC r) :
    (3 : ℤ) ^ phaseCv3 r ∣ E + 1 ∧ ¬ (3 : ℤ) ^ (phaseCv3 r + 1) ∣ E + 1 := by
  obtain ⟨w, rfl⟩ := hm
  have h3 : (3 : ℤ) ^ U = 3 * 3 ^ (U - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hw : (3 : ℤ) ^ U * (81 * w) = 243 * (3 ^ (U - 1) * w) := by rw [h3]; ring
  rw [hw] at hE
  generalize 3 ^ (U - 1) * w = z at hE
  fin_cases r <;> norm_num [phaseDelta, phaseC, phaseX, phaseCv3] at hE ⊢ <;> omega

/-! ## 2. Odd runs followed by odd inverses -/

theorem forward_run {E : ℤ} {k : ℕ} (f : ℕ → ℤ) (h0 : f 0 = E)
    (hup : ∀ j < k, 2 * f (j + 1) = 3 * f j + 1) :
    ∀ j ≤ k, 2 ^ j * (f j + 1) = 3 ^ j * (E + 1) := by
  intro j
  induction j with
  | zero => intro _; simp [h0]
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hup j (by omega)
    calc 2 ^ (j + 1) * (f (j + 1) + 1) = 2 ^ j * (2 * f (j + 1) + 2) := by ring
      _ = 2 ^ j * (3 * (f j + 1)) := by rw [h2]; ring
      _ = 3 * (2 ^ j * (f j + 1)) := by ring
      _ = 3 ^ (j + 1) * (E + 1) := by rw [h1]; ring

theorem inverse_run {k i : ℕ} (f : ℕ → ℤ)
    (hdown : ∀ j < i, 3 * f (k + j + 1) = 2 * f (k + j) - 1) :
    ∀ j ≤ i, 3 ^ j * (f (k + j) + 1) = 2 ^ j * (f k + 1) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hdown j (by omega)
    have e : k + (j + 1) = k + j + 1 := by omega
    rw [e]
    calc 3 ^ (j + 1) * (f (k + j + 1) + 1) = 3 ^ j * (3 * f (k + j + 1) + 3) := by ring
      _ = 3 ^ j * (2 * (f (k + j) + 1)) := by rw [h2]; ring
      _ = 2 * (3 ^ j * (f (k + j) + 1)) := by ring
      _ = 2 ^ (j + 1) * (f k + 1) := by rw [h1]; ring

/-- **`O^k I^i` from `E`.** `f` records the states: `k` odd shortcut steps
`2 f(j+1) = 3 f(j) + 1`, then `i` odd inverses `3 f(j+1) = 2 f(j) - 1`. If
`3^(c+1) ∤ E+1` then `i ≤ k + c`, and the endpoint satisfies the exact identity. -/
theorem oddRun_inverse {E Q : ℤ} {k i c : ℕ} (f : ℕ → ℤ) (h0 : f 0 = E)
    (hup : ∀ j < k, 2 * f (j + 1) = 3 * f j + 1)
    (hdown : ∀ j < i, 3 * f (k + j + 1) = 2 * f (k + j) - 1)
    (hQ : f (k + i) = Q) (hc : ¬ (3 : ℤ) ^ (c + 1) ∣ E + 1) :
    3 ^ i * 2 ^ k * (Q + 1) = 2 ^ i * 3 ^ k * (E + 1) ∧ i ≤ k + c := by
  have hf := forward_run f h0 hup k le_rfl
  have hb := inverse_run (k := k) f hdown i le_rfl
  rw [hQ] at hb
  have key : 3 ^ i * 2 ^ k * (Q + 1) = 2 ^ i * 3 ^ k * (E + 1) := by
    calc 3 ^ i * 2 ^ k * (Q + 1) = 2 ^ k * (3 ^ i * (Q + 1)) := by ring
      _ = 2 ^ k * (2 ^ i * (f k + 1)) := by rw [hb]
      _ = 2 ^ i * (2 ^ k * (f k + 1)) := by ring
      _ = 2 ^ i * 3 ^ k * (E + 1) := by rw [hf]; ring
  refine ⟨key, ?_⟩
  by_contra hlt'
  have hlt : k + c < i := by omega
  apply hc
  have hdvd : (3 : ℤ) ^ (k + (c + 1)) ∣ 2 ^ i * 3 ^ k * (E + 1) := by
    rw [← key]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) _) _
  rw [pow_add, show (2 : ℤ) ^ i * 3 ^ k * (E + 1) = 3 ^ k * (2 ^ i * (E + 1)) by ring] at hdvd
  have hdvd' := (mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num : (3 : ℤ) ≠ 0))).mp hdvd
  have cop : IsCoprime ((3 : ℤ) ^ (c + 1)) (2 ^ i) :=
    IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
  exact cop.dvd_of_dvd_mul_left hdvd'

/-- **The `(2/3)^c` floor.** Under the same data and `0 ≤ E + 1`. -/
theorem oddRun_floor {E Q : ℤ} {k i c : ℕ} (hE : 0 ≤ E + 1)
    (key : 3 ^ i * 2 ^ k * (Q + 1) = 2 ^ i * 3 ^ k * (E + 1)) (hi : i ≤ k + c) :
    2 ^ c * (E + 1) ≤ 3 ^ c * (Q + 1) := by
  obtain ⟨d, hd⟩ : ∃ d, k + c = i + d := ⟨k + c - i, by omega⟩
  have hpos : (0 : ℤ) < 3 ^ i * 2 ^ k := by positivity
  have h32 : (2 : ℤ) ^ d ≤ 3 ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have expand : 3 ^ i * 2 ^ k * (3 ^ c * (Q + 1)) = 3 ^ c * (2 ^ i * 3 ^ k * (E + 1)) := by
    rw [← key]; ring
  have lhs : 3 ^ c * (2 ^ i * 3 ^ k * (E + 1)) = 3 ^ (k + c) * 2 ^ i * (E + 1) := by ring
  have rhs : 3 ^ i * 2 ^ k * (2 ^ c * (E + 1)) = 2 ^ (k + c) * 3 ^ i * (E + 1) := by ring
  have cmp : (2 : ℤ) ^ (k + c) * 3 ^ i * (E + 1) ≤ 3 ^ (k + c) * 2 ^ i * (E + 1) := by
    have h := mul_le_mul_of_nonneg_left h32 (by positivity : (0 : ℤ) ≤ 2 ^ i * 3 ^ i)
    have h2 := mul_le_mul_of_nonneg_right h hE
    calc (2 : ℤ) ^ (k + c) * 3 ^ i * (E + 1) = 2 ^ i * 3 ^ i * 2 ^ d * (E + 1) := by
          rw [hd]; ring
      _ ≤ 2 ^ i * 3 ^ i * 3 ^ d * (E + 1) := h2
      _ = 3 ^ (k + c) * 2 ^ i * (E + 1) := by rw [hd]; ring
  have : 3 ^ i * 2 ^ k * (2 ^ c * (E + 1)) ≤ 3 ^ i * 2 ^ k * (3 ^ c * (Q + 1)) := by
    rw [expand, lhs, rhs]; exact cmp
  exact le_of_mul_le_mul_left this hpos

/-! ## 3. The per-phase thresholds -/

theorem generic_cutoff {K1 K2 K3 R s t X Y P : ℤ} (hs : 0 < s) (hsY : s ≤ Y)
    (hXY : Y * t ≤ X * s) (hK1 : 0 ≤ K1) (hR : 0 ≤ R) (hP : 24 * R * Y ≤ P)
    (hcoef : K3 * s < K1 * t)
    (hbase : 0 < (K1 * t - K3 * s) * (24 * R * s) + K2 * s + 5 * K3 * s) :
    K3 * Y * (P - 5) < K1 * X * P + K2 * Y := by
  have hY : 0 < Y := lt_of_lt_of_le hs hsY
  have h24R : (0 : ℤ) ≤ 24 * R := mul_nonneg (by norm_num) hR
  have hRs : 24 * R * s ≤ 24 * R * Y := mul_le_mul_of_nonneg_left hsY h24R
  have hP0 : 0 ≤ P := le_trans (mul_nonneg h24R hY.le) hP
  set D := K1 * t - K3 * s with hD
  have hDpos : 0 < D := by rw [hD]; linarith
  have hG : 0 < D * P + K2 * s + 5 * K3 * s := by
    have := mul_le_mul_of_nonneg_left (hRs.trans hP) hDpos.le
    linarith
  have hYG : 0 < Y * (D * P + K2 * s + 5 * K3 * s) := mul_pos hY hG
  have hX' : K1 * P * (Y * t) ≤ K1 * P * (X * s) :=
    mul_le_mul_of_nonneg_left hXY (mul_nonneg hK1 hP0)
  have hfin : 0 < s * (K1 * X * P + K2 * Y - K3 * Y * (P - 5)) := by
    have e1 : Y * (D * P + K2 * s + 5 * K3 * s) =
        K1 * P * (Y * t) - K3 * s * Y * P + K2 * s * Y + 5 * K3 * s * Y := by
      rw [hD]; ring
    have e2 : s * (K1 * X * P + K2 * Y - K3 * Y * (P - 5)) =
        K1 * P * (X * s) - K3 * s * Y * P + K2 * s * Y + 5 * K3 * s * Y := by ring
    rw [e2]; rw [e1] at hYG; linarith
  have := (pos_iff_pos_of_mul_pos hfin).mp hs
  linarith

theorem lap_compare {N n : ℕ} (h : N ≤ n) :
    (2 : ℤ) ^ (11 * n) * 3 ^ (7 * N) ≤ 3 ^ (7 * n) * 2 ^ (11 * N) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = N + d := ⟨n - N, by omega⟩
  have hd : (2 : ℤ) ^ (11 * d) ≤ 3 ^ (7 * d) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have key : (3 : ℤ) ^ (7 * (N + d)) * 2 ^ (11 * N) - 2 ^ (11 * (N + d)) * 3 ^ (7 * N) =
      2 ^ (11 * N) * 3 ^ (7 * N) * (3 ^ (7 * d) - 2 ^ (11 * d)) := by ring
  have : (0 : ℤ) ≤ 2 ^ (11 * N) * 3 ^ (7 * N) * (3 ^ (7 * d) - 2 ^ (11 * d)) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

set_option exponentiation.threshold 2000 in
/-- The two numerical conditions at each phase threshold. -/
theorem phase_ok (r : Fin 11) :
    (9 : ℤ) * 3 ^ phaseCv3 r * 2 ^ (phaseDelta r + r + 3) * 2 ^ (11 * threshold r) <
      27 * 3 ^ phaseA r * 2 ^ phaseCv3 r * 3 ^ (7 * threshold r) ∧
    0 < ((27 : ℤ) * 3 ^ phaseA r * 2 ^ phaseCv3 r * 3 ^ (7 * threshold r) -
        9 * 3 ^ phaseCv3 r * 2 ^ (phaseDelta r + r + 3) * 2 ^ (11 * threshold r)) *
        (24 * 2 ^ (r : ℕ) * 2 ^ (11 * threshold r)) +
      2 ^ (phaseCv3 r + r + 3) * phaseC r * 2 ^ (11 * threshold r) +
      5 * (9 * 3 ^ phaseCv3 r * 2 ^ (phaseDelta r + r + 3)) * 2 ^ (11 * threshold r) := by
  fin_cases r <;> norm_num [phaseA, phaseCv3, phaseC, phaseX, phaseDelta, threshold]

/-- **Second odd-run cutoff.** At phase `r` with at least `threshold r` full laps,
any endpoint `Q` with `2^c (E+1) ≤ 3^c (Q+1)` has `9 B < Q + 1`. -/
theorem endpoint_gt (r : Fin 11) {n : ℕ} (hn : threshold r ≤ n) {B m E Q : ℤ}
    (hB : 27 * (B + 5) = 2 ^ (11 * n + r + 3) * m) (hm : 81 ≤ m)
    (hE : 2 ^ phaseDelta r * (E + 1) = 3 ^ (7 * n + phaseA r) * m + phaseC r)
    (hQ : 2 ^ phaseCv3 r * (E + 1) ≤ 3 ^ phaseCv3 r * (Q + 1)) :
    9 * B < Q + 1 := by
  obtain ⟨hcoef, hbase⟩ := phase_ok r
  set c := phaseCv3 r
  set a := phaseA r
  set δ := phaseDelta r
  set C := phaseC r
  set N := threshold r
  set Y : ℤ := 2 ^ (11 * n) with hYdef
  set X : ℤ := 3 ^ (7 * n) with hXdef
  have hs : (0 : ℤ) < 2 ^ (11 * N) := by positivity
  have hsY : (2 : ℤ) ^ (11 * N) ≤ Y := pow_le_pow_right₀ (by norm_num) (by omega)
  have hXY := lap_compare (N := N) (n := n) hn
  have hP : 24 * 2 ^ (r : ℕ) * Y ≤ B + 5 := by
    have h1 : (2 : ℤ) ^ (11 * n + r + 3) = 8 * 2 ^ (r : ℕ) * Y := by
      rw [hYdef, pow_add, pow_add]; ring
    rw [h1] at hB
    have h2 : 8 * 2 ^ (r : ℕ) * Y * 81 ≤ 8 * 2 ^ (r : ℕ) * Y * m :=
      mul_le_mul_of_nonneg_left hm (by rw [hYdef]; positivity)
    linarith
  have main := generic_cutoff (K1 := 27 * 3 ^ a * 2 ^ c) (K2 := 2 ^ (c + r + 3) * C)
    (K3 := 9 * 3 ^ c * 2 ^ (δ + r + 3)) (R := 2 ^ (r : ℕ)) (P := B + 5) hs hsY hXY
    (by positivity) (by positivity) hP hcoef hbase
  have hpow : (0 : ℤ) < 2 ^ δ * 2 ^ (11 * n + r + 3) := by positivity
  have e1 : 9 * B * 3 ^ c * (2 ^ δ * 2 ^ (11 * n + r + 3)) =
      9 * 3 ^ c * 2 ^ (δ + r + 3) * Y * (B + 5 - 5) := by rw [hYdef]; ring
  have e2 : 2 ^ c * (E + 1) * (2 ^ δ * 2 ^ (11 * n + r + 3)) =
      27 * 3 ^ a * 2 ^ c * X * (B + 5) + 2 ^ (c + r + 3) * C * Y := by
    calc 2 ^ c * (E + 1) * (2 ^ δ * 2 ^ (11 * n + r + 3))
        = 2 ^ c * 2 ^ (11 * n + r + 3) * (2 ^ δ * (E + 1)) := by ring
      _ = 2 ^ c * 3 ^ (7 * n + a) * (2 ^ (11 * n + r + 3) * m) +
            2 ^ c * 2 ^ (11 * n + r + 3) * C := by rw [hE]; ring
      _ = 2 ^ c * 3 ^ (7 * n + a) * (27 * (B + 5)) +
            2 ^ c * 2 ^ (11 * n + r + 3) * C := by rw [← hB]
      _ = 27 * 3 ^ a * 2 ^ c * X * (B + 5) + 2 ^ (c + r + 3) * C * Y := by
            rw [hXdef, hYdef]; ring
  have step' : 9 * B * 3 ^ c * (2 ^ δ * 2 ^ (11 * n + r + 3)) <
      2 ^ c * (E + 1) * (2 ^ δ * 2 ^ (11 * n + r + 3)) := by
    rw [e1, e2]; exact main
  have step : 9 * B * 3 ^ c < 2 ^ c * (E + 1) := lt_of_mul_lt_mul_right step' hpow.le
  have h3 : (0 : ℤ) < 3 ^ c := by positivity
  have : 3 ^ c * (9 * B) < 3 ^ c * (Q + 1) := by linarith
  exact lt_of_mul_lt_mul_left this h3.le

/-- **Lemma A (n-1c41a18f69), combined.** At phase `r`, `n ≥ threshold r` laps,
`27 (B+5) = 2^(e+3) m` with `81 ∣ m`, `0 < m`, and `2^δ (E+1) = 3^U m + C`:
every `O^k I^i` continuation from `E` has `i ≤ k + c` and its endpoint `Q`
satisfies `9 B < Q + 1`. -/
theorem second_oddRun_cutoff (r : Fin 11) {n : ℕ} (hn : threshold r ≤ n) {B m E Q : ℤ}
    (hB : 27 * (B + 5) = 2 ^ (11 * n + r + 3) * m) (hm81 : 81 ∣ m) (hm : 0 < m)
    (hE : 2 ^ phaseDelta r * (E + 1) = 3 ^ (7 * n + phaseA r) * m + phaseC r)
    {k i : ℕ} (f : ℕ → ℤ) (h0 : f 0 = E)
    (hup : ∀ j < k, 2 * f (j + 1) = 3 * f j + 1)
    (hdown : ∀ j < i, 3 * f (k + j + 1) = 2 * f (k + j) - 1)
    (hQ : f (k + i) = Q) :
    i ≤ k + phaseCv3 r ∧ 9 * B < Q + 1 := by
  have hU : 1 ≤ 7 * n + phaseA r := by
    fin_cases r <;> simp [threshold, phaseA] at hn ⊢ <;> omega
  have hm' : 81 ≤ m := Int.le_of_dvd hm hm81
  obtain ⟨_, hnot⟩ := v3_exact r hU hm81 hE
  obtain ⟨key, hi⟩ := oddRun_inverse f h0 hup hdown hQ hnot
  refine ⟨hi, ?_⟩
  have hEpos : 0 ≤ E + 1 := by
    have h3 : (3 : ℤ) ≤ 3 ^ (7 * n + phaseA r) := by
      calc (3 : ℤ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (7 * n + phaseA r) := pow_le_pow_right₀ (by norm_num) hU
    have hC : -135 ≤ phaseC r := by
      fin_cases r <;> norm_num [phaseC, phaseX, phaseDelta]
    have hprod : 3 * 81 ≤ 3 ^ (7 * n + phaseA r) * m := mul_le_mul h3 hm' (by norm_num)
      (by positivity)
    have hd : (0 : ℤ) < 2 ^ phaseDelta r := by positivity
    have : 0 < 2 ^ phaseDelta r * (E + 1) := by rw [hE]; linarith
    exact ((pos_iff_pos_of_mul_pos this).mp hd).le
  exact endpoint_gt r hn hB hm' hE (oddRun_floor hEpos key hi)

/-! ## 4. The paid variable exit (n-6d38ae95a8) -/

/-- **Lemma B (paid exit cost).** With `27 (B+5) = 2^(e+3) m`, `2^δ (E+1) = 3^U m + C`,
`C < 0`, exact `E + 1 = 2^J t`, upper arm `3^J t - 1 = 2^H w` and the halving
budget `256·27·3^(U+J) ≤ 2^(H+e+3+δ+J)`, the landing satisfies `256 w < B + 5`,
hence `38 w < B` once `1 ≤ B`. -/
theorem paid_exit {B m E t w C : ℤ} {e U δ J H : ℕ}
    (hB : 27 * (B + 5) = 2 ^ (e + 3) * m) (hC : C < 0)
    (hE : 2 ^ δ * (E + 1) = 3 ^ U * m + C) (ht : E + 1 = 2 ^ J * t)
    (hw : 3 ^ J * t - 1 = 2 ^ H * w)
    (hcost : (256 : ℤ) * 27 * 3 ^ (U + J) ≤ 2 ^ (H + e + 3 + δ + J)) (hB1 : 1 ≤ B) :
    256 * w < B + 5 ∧ 38 * w < B := by
  have hP : 0 < B + 5 := by linarith
  have h1 : 2 ^ H * w < 3 ^ J * t := by linarith
  have h2 : 2 ^ (J + δ) * t = 3 ^ U * m + C := by
    rw [← hE, ht]; ring
  have hJ : (0 : ℤ) < 2 ^ (J + δ) := by positivity
  have h3 : 2 ^ (J + δ) * (2 ^ H * w) < 3 ^ J * (3 ^ U * m) := by
    have a1 : 2 ^ (J + δ) * (2 ^ H * w) < 2 ^ (J + δ) * (3 ^ J * t) :=
      mul_lt_mul_of_pos_left h1 hJ
    have a2 : 2 ^ (J + δ) * (3 ^ J * t) = 3 ^ J * (3 ^ U * m + C) := by rw [← h2]; ring
    have a3 : 3 ^ J * C < 0 := mul_neg_of_pos_of_neg (by positivity) hC
    linarith
  have h4 : (2 : ℤ) ^ (e + 3) * (256 * (2 ^ (J + δ) * (2 ^ H * w))) <
      2 ^ (e + 3) * (256 * (3 ^ J * (3 ^ U * m))) := by
    have : (0 : ℤ) < 2 ^ (e + 3) * 256 := by positivity
    have := mul_lt_mul_of_pos_left h3 this
    linarith
  have h5 : (2 : ℤ) ^ (e + 3) * (256 * (3 ^ J * (3 ^ U * m))) =
      256 * 3 ^ (U + J) * (27 * (B + 5)) := by rw [hB]; ring
  have h6 : (2 : ℤ) ^ (e + 3) * (256 * (2 ^ (J + δ) * (2 ^ H * w))) =
      2 ^ (H + e + 3 + δ + J) * (256 * w) := by
    ring
  have h7 : 256 * 3 ^ (U + J) * (27 * (B + 5)) ≤ 2 ^ (H + e + 3 + δ + J) * (B + 5) := by
    have := mul_le_mul_of_nonneg_right hcost hP.le
    linarith
  rw [h5, h6] at h4
  have h8 : 2 ^ (H + e + 3 + δ + J) * (256 * w) < 2 ^ (H + e + 3 + δ + J) * (B + 5) :=
    lt_of_lt_of_le h4 h7
  have hw256 : 256 * w < B + 5 := lt_of_mul_lt_mul_left h8 (by positivity)
  exact ⟨hw256, by omega⟩

/-- Exact halving length: `3^J t ≡ 1 + 2^H (mod 2^(H+1))` makes `3^J t - 1 = 2^H w`
with `w` odd. -/
theorem exact_halving {J H : ℕ} {t q : ℤ} (hq : 3 ^ J * t = 1 + 2 ^ H + 2 ^ (H + 1) * q) :
    3 ^ J * t - 1 = 2 ^ H * (1 + 2 * q) ∧ Odd (1 + 2 * q) :=
  ⟨by rw [hq]; ring, ⟨q, by ring⟩⟩

/-! ### The actual shortcut trace on ℕ -/

theorem shortcut_oddRun (J : ℕ) : ∀ t : ℕ, 0 < t →
    shortcutStep^[J] (2 ^ J * t - 1) = 3 ^ J * t - 1 := by
  induction J with
  | zero => intro t _; simp
  | succ J ih =>
    intro t ht
    rw [iterate_succ_apply]
    have e : 2 ^ (J + 1) * t = 2 * (2 ^ J * t) := by ring
    have hpos : 0 < 2 ^ J * t := Nat.mul_pos (by positivity) ht
    have hodd : ¬ Even (2 * (2 ^ J * t) - 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨2 ^ J * t - 1, by omega⟩
    have hstep : shortcutStep (2 * (2 ^ J * t) - 1) = 2 ^ J * (3 * t) - 1 := by
      unfold shortcutStep
      rw [ite_eq_right hodd]
      have e3 : 2 ^ J * (3 * t) = 3 * (2 ^ J * t) := by ring
      rw [e3]
      omega
    rw [e, hstep, ih (3 * t) (by omega)]
    congr 1
    ring

theorem shortcut_halvings (H : ℕ) : ∀ w : ℕ, shortcutStep^[H] (2 ^ H * w) = w := by
  induction H with
  | zero => intro w; simp
  | succ H ih =>
    intro w
    rw [iterate_succ_apply]
    have e : 2 ^ (H + 1) * w = 2 * (2 ^ H * w) := by ring
    have hev : Even (2 * (2 ^ H * w)) := even_two_mul _
    have hstep : shortcutStep (2 * (2 ^ H * w)) = 2 ^ H * w := by
      unfold shortcutStep
      rw [ite_eq_left hev]
      omega
    rw [e, hstep, ih]

/-- **The exit trace.** `E + 1 = 2^J t` and `3^J t - 1 = 2^H w` give
`T^(J+H) E = w`: `J` odd steps then `H` halvings. -/
theorem exit_trace {E t w J H : ℕ} (ht0 : 0 < t) (ht : E + 1 = 2 ^ J * t)
    (hw : 3 ^ J * t - 1 = 2 ^ H * w) : shortcutStep^[J + H] E = w := by
  rw [Nat.add_comm, iterate_add_apply]
  have hE : E = 2 ^ J * t - 1 := by omega
  subst hE
  rw [shortcut_oddRun J t ht0, hw, shortcut_halvings]

end TriplingSecondOddRunCutoff
end CollatzConjecture
