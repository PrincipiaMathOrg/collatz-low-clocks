import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.ModEq

/-!
# Negative upper tower: unique requester arithmetic core

Formalization of the quantified arithmetic in kelvinleung's findings note
`n-7098c4c163` (part `lean-1d9f44b6126a`, triage `n-0b16f3c3b0`).
This is verification/formalization of someone else's mechanism, not a new one.

Setup: `h ≥ 23`, `N ≥ max (6h+12) (4m+11)`, and `w` a positive odd CRT
solution of `3^(h+2) * w ≡ -1 (mod 2^N)` and
`2^h * w ≡ 17 + 243a (mod 3^(m+5))`.  Put `f = 2^h * w`,
`q = 3^(h+2) * w`, `k = (f - 17) / 243`, `B = 10 + 144k`.

Proved here, uniformly in the parameters:
* address congruences `k ≡ 1795093 (mod 2^23)`, `k ≡ a (mod 3^m)`,
  `f = 17 + 243k`, and row-13 source `(64f-35)/27 = 4B-1`;
* source `n₂ = 2f-1` drops: `S^[2h+4] n₂ = (q+1)/2^(h+3) < n₂`,
  within its binary horizon `Nat.size n₂`;
* source `n₃ = f/4-1` drops:
  `S^[5h+4] n₃ = 1 + 3^(2h) * ((q+1)/2^(4h+6)) < n₃`,
  within its binary horizon;
* upper arm: for every `j ≤ h+N+4`, `B < S^[j] (9B-1)`, and
  `9B-1 ≤ S^[j] (9B-1)` except at `j = 2`, where the value is
  `4f-1 ≡ 4 (mod 9)`; hence neither face of a strictly smaller gate
  `c < B` can appear on this forward prefix.

Explicit remaining links (not proved here): existence/leastness of the CRT
solution `w` and its bound `w ≤ 2^N * 3^(m+5)`; the exact three-source
incidence filter on `k ≡ 1795093 (mod 2^23)` from the audited original
table; row-13 source prefix survival through `Nat.size n₁`; identification
with genuine sparse `S` membership and the original rank `V`.  The consumer
`unique_requester_of_incidence` packages exactly those inputs.  No callback
is discharged and Collatz is not proved.
-/

namespace NegativeUpperTower

/-- Shortcut Collatz step. -/
def S (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

theorem S_even {x : ℕ} (h : x % 2 = 0) : S x = x / 2 := by simp [S, h]

theorem S_odd {x : ℕ} (h : x % 2 = 1) : S x = (3 * x + 1) / 2 := by
  simp [S, show x % 2 ≠ 0 by omega]

/-- Odd run: `2^r * t - 1` stays odd for `r` shortcut steps. -/
theorem iter_odd_run (r t : ℕ) (ht : 0 < t) :
    S^[r] (2 ^ r * t - 1) = 3 ^ r * t - 1 := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    have hpos : 0 < 2 ^ (r + 1) * t := by positivity
    set u := 2 ^ r * t with hu
    have hu0 : 0 < u := by rw [hu]; positivity
    have h2u : 2 ^ (r + 1) * t = 2 * u := by rw [pow_succ, hu]; ring
    have hodd : (2 ^ (r + 1) * t - 1) % 2 = 1 := by rw [h2u]; omega
    rw [Function.iterate_succ_apply, S_odd hodd]
    have hstep : (3 * (2 ^ (r + 1) * t - 1) + 1) / 2 = 2 ^ r * (3 * t) - 1 := by
      have h3u : 2 ^ r * (3 * t) = 3 * u := by rw [hu]; ring
      rw [h2u, h3u]; omega
    rw [hstep, ih (3 * t) (by omega), pow_succ]; ring

/-- Even run: exact halving. -/
theorem iter_even_run (r t : ℕ) : S^[r] (2 ^ r * t) = t := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    have heven : (2 ^ (r + 1) * t) % 2 = 0 := by
      have h : 2 ^ (r + 1) * t = (2 ^ r * t) * 2 := by rw [pow_succ]; ring
      rw [h]; omega
    rw [S_even heven]
    have hstep : 2 ^ (r + 1) * t / 2 = 2 ^ r * t := by
      have h : 2 ^ (r + 1) * t = (2 ^ r * t) * 2 := by rw [pow_succ]; ring
      rw [h, Nat.mul_div_cancel _ (by norm_num)]
    rw [hstep, ih]

/-- One OH lap pair, iterated: `1 + 4^r * t ↦ 1 + 3^r * t` in `2r` steps. -/
theorem iter_lap (r t : ℕ) : S^[2 * r] (1 + 4 ^ r * t) = 1 + 3 ^ r * t := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    have h2 : S^[2] (1 + 4 ^ (r + 1) * t) = 1 + 4 ^ r * (3 * t) := by
      set u := 4 ^ r * t with hu
      have h4 : 4 ^ (r + 1) * t = 4 * u := by rw [pow_succ]; ring
      rw [h4]
      have hodd : (1 + 4 * u) % 2 = 1 := by omega
      rw [Function.iterate_succ_apply, Function.iterate_one, S_odd hodd]
      have e1 : (3 * (1 + 4 * u) + 1) / 2 = 2 + 6 * u := by omega
      rw [e1, S_even (by omega : (2 + 6 * u) % 2 = 0)]
      have h3u : 4 ^ r * (3 * t) = 3 * u := by rw [hu]; ring
      rw [h3u]; omega
    have hsplit : 2 * (r + 1) = 2 * r + 2 := by ring
    rw [hsplit, Function.iterate_add_apply, h2, ih (3 * t)]
    rw [pow_succ]; ring

/-- Three signed phases after an odd run, given `3A ≡ -1 (mod 8)`. -/
theorem tail_three {A : ℕ} (hA : (3 * A + 1) % 8 = 0) :
    S^[3] (A - 1) = (3 * A + 1) / 8 := by
  obtain ⟨s, hs⟩ : ∃ s, A = 8 * s + 5 := ⟨A / 8, by omega⟩
  subst hs
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
    Function.iterate_one, S_even (by omega : (8 * s + 5 - 1) % 2 = 0)]
  have e1 : (8 * s + 5 - 1) / 2 = 4 * s + 2 := by omega
  rw [e1, S_even (by omega : (4 * s + 2) % 2 = 0)]
  have e2 : (4 * s + 2) / 2 = 2 * s + 1 := by omega
  rw [e2, S_odd (by omega : (2 * s + 1) % 2 = 1)]
  omega

/-- Six signed phases after an odd run, given `81A ≡ -1 (mod 128)`,
i.e. `A ≡ 79 (mod 128)`; word `H O O O H O`. -/
theorem tail_six {A : ℕ} (hA : (81 * A + 1) % 128 = 0) :
    S^[6] (A - 1) = 1 + (81 * A + 1) / 64 := by
  obtain ⟨s, hs⟩ : ∃ s, A = 128 * s + 79 := ⟨A / 128, by omega⟩
  subst hs
  have step : ∀ x y : ℕ, S x = y → S^[6] x = S^[5] y := by
    intro x y hxy
    rw [show (6 : ℕ) = 5 + 1 from rfl, Function.iterate_succ_apply, hxy]
  rw [step _ (64 * s + 39) (by rw [S_even (by omega)]; omega)]
  rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply,
    S_odd (by omega : (64 * s + 39) % 2 = 1)]
  have e1 : (3 * (64 * s + 39) + 1) / 2 = 96 * s + 59 := by omega
  rw [e1, show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply,
    S_odd (by omega : (96 * s + 59) % 2 = 1)]
  have e2 : (3 * (96 * s + 59) + 1) / 2 = 144 * s + 89 := by omega
  rw [e2, show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply,
    S_odd (by omega : (144 * s + 89) % 2 = 1)]
  have e3 : (3 * (144 * s + 89) + 1) / 2 = 216 * s + 134 := by omega
  rw [e3, show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply,
    S_even (by omega : (216 * s + 134) % 2 = 0)]
  have e4 : (216 * s + 134) / 2 = 108 * s + 67 := by omega
  rw [e4, Function.iterate_one, S_odd (by omega : (108 * s + 67) % 2 = 1)]
  omega

/-- Mixed power lower bound along an odd run. -/
theorem pow_mix_lower {r i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ r + 1) :
    3 * 2 ^ r ≤ 3 ^ i * 2 ^ (r + 1 - i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have ih' := ih hi (by omega)
      have h1 : 3 ^ (i + 1) * 2 ^ (r + 1 - (i + 1)) * 2
          = 3 * (3 ^ i * 2 ^ (r + 1 - i)) := by
        rw [pow_succ]
        have e1 : r + 1 - i = (r + 1 - (i + 1)) + 1 := by omega
        rw [e1, pow_succ]; ring
      omega

theorem aux_nine_three_le {h : ℕ} (hh : 1 ≤ h) : 9 * 3 ^ h ≤ 8 * 4 ^ h := by
  induction h with
  | zero => omega
  | succ h ih =>
    rcases Nat.eq_zero_or_pos h with rfl | hh'
    · norm_num
    · have := ih hh'
      rw [pow_succ, pow_succ]
      nlinarith [pow_pos (show 0 < 3 by norm_num) h, pow_pos (show 0 < 4 by norm_num) h]

theorem aux_27_32 {h : ℕ} (hh : 5 ≤ h) : 9 * 27 ^ h ≤ 4 * 32 ^ h := by
  induction h with
  | zero => omega
  | succ h ih =>
    rcases Nat.lt_or_ge h 5 with hh' | hh'
    · have : 4 ≤ h := by omega
      interval_cases h <;> norm_num
    · have := ih hh'
      rw [pow_succ, pow_succ]
      nlinarith [pow_pos (show 0 < 27 by norm_num) h,
        pow_pos (show 0 < 32 by norm_num) h]

theorem aux_32_9 {h : ℕ} (hh : 4 ≤ h) : 32 * 2 ^ h ≤ 9 * 3 ^ h := by
  induction h with
  | zero => omega
  | succ h ih =>
    rcases Nat.lt_or_ge h 4 with hh' | hh'
    · have : 3 ≤ h := by omega
      interval_cases h <;> norm_num
    · have := ih hh'
      rw [pow_succ, pow_succ]
      nlinarith [pow_pos (show 0 < 2 by norm_num) h,
        pow_pos (show 0 < 3 by norm_num) h]

/-- Address quantities. -/
def addrF (h w : ℕ) : ℕ := 2 ^ h * w
def addrQ (h w : ℕ) : ℕ := 3 ^ (h + 2) * w
def addrK (h w : ℕ) : ℕ := (addrF h w - 17) / 243
def addrB (h w : ℕ) : ℕ := 10 + 144 * addrK h w

section Tower

variable {h m a N w : ℕ} (hh : 23 ≤ h) (hN : 6 * h + 12 ≤ N)
  (hNm : 4 * m + 11 ≤ N) (hw : 0 < w) (hwodd : w % 2 = 1)
  (hc1 : (3 ^ (h + 2) * w + 1) % 2 ^ N = 0)
  (hc2 : (2 ^ h * w) % 3 ^ (m + 5) = (17 + 243 * a) % 3 ^ (m + 5))

include hh hN hNm hw hwodd hc1 hc2 in
/-- Address congruences and the size of `w` forced by the CRT conditions. -/
theorem address_facts :
    addrF h w = 17 + 243 * addrK h w ∧
    addrK h w % 2 ^ 23 = 1795093 ∧
    addrK h w % 3 ^ m = a % 3 ^ m ∧
    2 ^ N ∣ addrQ h w + 1 ∧
    2 ^ (4 * h + 8) ≤ w ∧
    (64 * addrF h w - 35) / 27 = 4 * addrB h w - 1 ∧
    27 * addrB h w = 16 * addrF h w - 2 := by
  have hP : 3 ^ (m + 5) = 243 * 3 ^ m := by rw [pow_add]; norm_num; ring
  have hf243 : (2 ^ h * w) % 243 = 17 := by
    rw [hP] at hc2
    have h1 : ((2 ^ h * w) % (243 * 3 ^ m)) % 243
        = ((17 + 243 * a) % (243 * 3 ^ m)) % 243 := by rw [hc2]
    rw [Nat.mod_mod_of_dvd _ (by exact Dvd.intro _ rfl),
      Nat.mod_mod_of_dvd _ (by exact Dvd.intro _ rfl)] at h1
    omega
  have hf : addrF h w = 17 + 243 * addrK h w := by
    simp only [addrF, addrK]
    omega
  have hk23 : addrK h w % 2 ^ 23 = 1795093 := by
    have hdvd : 2 ^ 23 ∣ addrF h w := by
      obtain ⟨h', rfl⟩ : ∃ h', h = h' + 23 := ⟨h - 23, by omega⟩
      use 2 ^ h' * w
      simp only [addrF]
      rw [pow_add]; ring
    obtain ⟨t, ht⟩ := hdvd
    have h23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
    rw [h23] at ht ⊢
    omega
  have hkm : addrK h w % 3 ^ m = a % 3 ^ m := by
    rw [hP] at hc2
    have hf' : 2 ^ h * w = 17 + 243 * addrK h w := hf
    rw [hf'] at hc2
    have hmod : Nat.ModEq (243 * 3 ^ m) (243 * addrK h w) (243 * a) :=
      Nat.ModEq.add_left_cancel' 17 hc2
    have hcan := hmod.cancel_left_div_gcd (by positivity)
    have hgcd : Nat.gcd (243 * 3 ^ m) 243 = 243 := by
      rw [Nat.gcd_comm]; exact Nat.gcd_eq_left (by exact Dvd.intro _ rfl)
    rw [hgcd] at hcan
    have hdiv : 243 * 3 ^ m / 243 = 3 ^ m := by
      rw [Nat.mul_comm]; exact Nat.mul_div_cancel _ (by norm_num)
    rw [hdiv] at hcan
    exact hcan
  have hqdvd : 2 ^ N ∣ addrQ h w + 1 :=
    Nat.dvd_of_mod_eq_zero hc1
  have hwbig : 2 ^ (4 * h + 8) ≤ w := by
    obtain ⟨s, hs⟩ := hqdvd
    have hspos : 0 < s := by
      rcases Nat.eq_zero_or_pos s with rfl | hsp
      · simp [addrQ] at hs
      · exact hsp
    have hqle : addrQ h w ≤ 2 ^ (2 * h + 4) * w := by
      simp only [addrQ]
      have h1 : 3 ^ (h + 2) ≤ 4 ^ (h + 2) :=
        Nat.pow_le_pow_left (by norm_num) _
      have h2 : 4 ^ (h + 2) = 2 ^ (2 * h + 4) := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]; ring_nf
      exact Nat.mul_le_mul_right w (h2 ▸ h1)
    have hpow : 2 ^ (2 * h + 4) * 2 ^ (4 * h + 8) = 2 ^ (6 * h + 12) := by
      rw [← pow_add]; ring_nf
    have hNle : 2 ^ (6 * h + 12) ≤ 2 ^ N :=
      Nat.pow_le_pow_right (by norm_num) hN
    by_contra hlt
    push_neg at hlt
    have hmul : 2 ^ (2 * h + 4) * w < 2 ^ (2 * h + 4) * 2 ^ (4 * h + 8) := by
      exact Nat.mul_lt_mul_of_le_of_lt le_rfl hlt (by positivity)
    have hNs : 2 ^ N ≤ 2 ^ N * s := Nat.le_mul_of_pos_right _ hspos
    have hmul2 : 2 ^ (2 * h + 4) * (w + 1)
        ≤ 2 ^ (2 * h + 4) * 2 ^ (4 * h + 8) :=
      Nat.mul_le_mul_left _ hlt
    have hX : 2 ≤ 2 ^ (2 * h + 4) := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * h + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith [hmul2, hpow, hNle, hNs, hqle, hs]
  refine ⟨hf, hk23, hkm, hqdvd, hwbig, ?_, ?_⟩
  · simp only [addrB]
    omega
  · simp only [addrB]
    omega

include hh hN hNm hw hwodd hc1 hc2 in
/-- Row-8279 source `n₂ = 2f-1` drops below its start within its horizon. -/
theorem n2_drop :
    S^[2 * h + 4] (2 * addrF h w - 1) = (addrQ h w + 1) / 2 ^ (h + 3) ∧
    (addrQ h w + 1) / 2 ^ (h + 3) < 2 * addrF h w - 1 ∧
    2 * h + 4 ≤ Nat.size (2 * addrF h w - 1) := by
  obtain ⟨hf, -, -, hqdvd, hwbig, -, -⟩ :=
    address_facts hh hN hNm hw hwodd hc1 hc2
  have hstart : 2 * addrF h w - 1 = 2 ^ (h + 1) * w - 1 := by
    have h1 : 2 * addrF h w = 2 ^ (h + 1) * w := by
      simp only [addrF, pow_succ]; ring
    rw [h1]
  have hq3 : 3 * (3 ^ (h + 1) * w) = addrQ h w := by
    simp only [addrQ, pow_succ]; ring
  have hqdvd' := hqdvd
  obtain ⟨s, hs⟩ := hqdvd'
  have h8 : (3 * (3 ^ (h + 1) * w) + 1) % 8 = 0 := by
    rw [hq3, hs]
    have hN8 : 2 ^ N = 8 * 2 ^ (N - 3) := by
      conv_lhs => rw [show N = 3 + (N - 3) by omega, pow_add]
      norm_num
    rw [hN8, show 8 * 2 ^ (N - 3) * s = 8 * (2 ^ (N - 3) * s) by ring,
      Nat.mul_mod_right]
  have hdvd3 : 2 ^ (h + 3) ∣ addrQ h w + 1 :=
    dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hqdvd
  obtain ⟨u, hu⟩ := hdvd3
  have hval : S^[2 * h + 4] (2 * addrF h w - 1)
      = (addrQ h w + 1) / 2 ^ (h + 3) := by
    rw [show 2 * h + 4 = (h + 3) + (h + 1) by ring,
      Function.iterate_add_apply, hstart, iter_odd_run _ _ hw,
      show h + 3 = h + 3 from rfl, Function.iterate_add_apply,
      tail_three h8, hq3]
    have hdiv : (addrQ h w + 1) / 8
        = 2 ^ h * ((addrQ h w + 1) / 2 ^ (h + 3)) := by
      have e1 : (addrQ h w + 1) / 8 = 2 ^ h * u := by
        rw [hu, show 2 ^ (h + 3) * u = 8 * (2 ^ h * u) by
          rw [pow_add]; norm_num; ring,
          Nat.mul_div_cancel_left _ (by norm_num : (0:ℕ) < 8)]
      rw [e1, hu, Nat.mul_div_cancel_left _ (by positivity : (0:ℕ) < 2 ^ (h + 3))]
    rw [hdiv, iter_even_run]
  refine ⟨hval, ?_, ?_⟩
  · rw [hu, Nat.mul_div_cancel_left _ (by positivity : (0:ℕ) < 2 ^ (h + 3))]
    have haux := aux_nine_three_le (h := h) (by omega)
    have hq : addrQ h w = 9 * 3 ^ h * w := by
      simp only [addrQ, pow_add]; ring
    have hff : addrF h w = 2 ^ h * w := rfl
    have hpow4 : (4:ℕ) ^ h = 2 ^ h * 2 ^ h := by
      rw [show (4:ℕ) = 2 ^ 2 from rfl, ← pow_mul, mul_comm 2 h, pow_mul]; ring
    have h2h : 8 * 2 ^ h ≤ 4 ^ h * w := by
      have hle : (2:ℕ) ^ h ≤ 4 ^ h := Nat.pow_le_pow_left (by norm_num) h
      have hw8 : 8 ≤ w := by
        have h1 : (8:ℕ) ≤ 2 ^ (4 * h + 8) := by
          calc (8:ℕ) = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (4 * h + 8) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      nlinarith [hle, hw8, pow_pos (show (0:ℕ) < 4 by norm_num) h]
    have hauxw : 9 * 3 ^ h * w ≤ 8 * 4 ^ h * w :=
      Nat.mul_le_mul_right w haux
    have hmul : 2 ^ (h + 3) * u < 2 ^ (h + 3) * (2 * addrF h w - 1) := by
      have e1 : 2 ^ (h + 3) * u = addrQ h w + 1 := hu.symm
      rw [e1, hq, hff]
      have e2 : (2:ℕ) ^ (h + 3) = 8 * 2 ^ h := by
        rw [pow_add]; norm_num; ring
      rw [e2]
      have heqR : 8 * 2 ^ h * (2 * (2 ^ h * w) - 1) + 8 * 2 ^ h
          = 16 * 4 ^ h * w := by
        obtain ⟨u, hu⟩ : ∃ u, 2 * (2 ^ h * w) = u + 1 :=
          ⟨2 * (2 ^ h * w) - 1, by
            have hpos : 0 < 2 ^ h * w := by positivity
            omega⟩
        have hu2 : 2 * (2 ^ h * w) - 1 = u := by omega
        rw [hu2, hpow4]
        have hv := congrArg (fun x => x * 2 ^ h) hu
        nlinarith [hv]
      have hpos4 : 0 < 4 ^ h * w := by positivity
      have hB : 8 * 4 ^ h * w = 8 * (4 ^ h * w) := by ring
      have hC : 16 * 4 ^ h * w = 16 * (4 ^ h * w) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  · have h1 : 2 ^ (h + 1) * 2 ^ (4 * h + 8) ≤ 2 ^ (h + 1) * w :=
      Nat.mul_le_mul_left _ hwbig
    have h2 : 2 ^ (h + 1) * 2 ^ (4 * h + 8) = 2 ^ (5 * h + 9) := by
      rw [← pow_add]; ring_nf
    have h3 : 2 ^ (2 * h + 4) + 1 ≤ 2 ^ (5 * h + 9) := by
      have hle : 2 ^ (2 * h + 5) ≤ 2 ^ (5 * h + 9) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have heq : 2 ^ (2 * h + 5) = 2 * 2 ^ (2 * h + 4) := by
        rw [pow_succ']
      have hpos : 0 < 2 ^ (2 * h + 4) := by positivity
      omega
    have hlt : 2 * h + 3 < Nat.size (2 * addrF h w - 1) := by
      rw [Nat.lt_size, hstart]
      have hpow : (2:ℕ) ^ (2 * h + 3) ≤ 2 ^ (2 * h + 4) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega

include hh hN hNm hw hwodd hc1 hc2 in
/-- Row-8677 source `n₃ = f/4-1` drops below its start within its horizon. -/
theorem n3_drop :
    S^[5 * h + 4] (addrF h w / 4 - 1)
      = 1 + 3 ^ (2 * h) * ((addrQ h w + 1) / 2 ^ (4 * h + 6)) ∧
    1 + 3 ^ (2 * h) * ((addrQ h w + 1) / 2 ^ (4 * h + 6))
      < addrF h w / 4 - 1 ∧
    5 * h + 4 ≤ Nat.size (addrF h w / 4 - 1) := by
  obtain ⟨hf, -, -, hqdvd, hwbig, -, -⟩ :=
    address_facts hh hN hNm hw hwodd hc1 hc2
  have hstart : addrF h w / 4 - 1 = 2 ^ (h - 2) * w - 1 := by
    have hpow : (2:ℕ) ^ h = 4 * 2 ^ (h - 2) := by
      conv_lhs => rw [show h = (h - 2) + 2 by omega, pow_add]
      norm_num; ring
    have h1 : addrF h w / 4 = 2 ^ (h - 2) * w := by
      simp only [addrF, hpow]
      rw [show 4 * 2 ^ (h - 2) * w = 4 * (2 ^ (h - 2) * w) by ring,
        Nat.mul_div_cancel_left _ (by norm_num : (0:ℕ) < 4)]
    rw [h1]
  have hq81 : 81 * (3 ^ (h - 2) * w) = addrQ h w := by
    have hpow : (3:ℕ) ^ (h + 2) = 81 * 3 ^ (h - 2) := by
      conv_lhs => rw [show h + 2 = (h - 2) + 4 by omega, pow_add]
      norm_num; ring
    simp only [addrQ, hpow]; ring
  have hqdvd' := hqdvd
  obtain ⟨s, hs⟩ := hqdvd'
  have h128 : (81 * (3 ^ (h - 2) * w) + 1) % 128 = 0 := by
    rw [hq81, hs]
    have hN128 : 2 ^ N = 128 * 2 ^ (N - 7) := by
      conv_lhs => rw [show N = 7 + (N - 7) by omega, pow_add]
      norm_num
    rw [hN128, show 128 * 2 ^ (N - 7) * s = 128 * (2 ^ (N - 7) * s) by ring,
      Nat.mul_mod_right]
  have hdvd6 : 2 ^ (4 * h + 6) ∣ addrQ h w + 1 :=
    dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hqdvd
  obtain ⟨u, hu⟩ := hdvd6
  have hval : S^[5 * h + 4] (addrF h w / 4 - 1)
      = 1 + 3 ^ (2 * h) * ((addrQ h w + 1) / 2 ^ (4 * h + 6)) := by
    rw [show 5 * h + 4 = (4 * h) + (6 + (h - 2)) by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, hstart,
      iter_odd_run _ _ hw, tail_six h128, hq81]
    have hlap_arg : 1 + (addrQ h w + 1) / 64
        = 1 + 4 ^ (2 * h) * ((addrQ h w + 1) / 2 ^ (4 * h + 6)) := by
      have e1 : (addrQ h w + 1) / 64 = 4 ^ (2 * h) * u := by
        rw [hu, show 2 ^ (4 * h + 6) * u = 64 * (4 ^ (2 * h) * u) by
          rw [show (4:ℕ) ^ (2 * h) = 2 ^ (4 * h) by
            rw [show (4:ℕ) = 2 ^ 2 from rfl, ← pow_mul]; ring_nf,
            pow_add]
          norm_num; ring,
          Nat.mul_div_cancel_left _ (by norm_num : (0:ℕ) < 64)]
      rw [e1, hu, Nat.mul_div_cancel_left _ (by positivity : (0:ℕ) < 2 ^ (4 * h + 6))]
    rw [hlap_arg, show 4 * h = 2 * (2 * h) by ring, iter_lap]
  refine ⟨hval, ?_, ?_⟩
  · rw [hu, Nat.mul_div_cancel_left _ (by positivity : (0:ℕ) < 2 ^ (4 * h + 6)),
      hstart]
    have haux := aux_27_32 (h := h) (by omega)
    have hq : addrQ h w = 9 * 3 ^ h * w := by
      simp only [addrQ, pow_add]; ring
    have h27 : (27:ℕ) ^ h = 3 ^ h * 3 ^ h * 3 ^ h := by
      rw [show (27:ℕ) = 3 ^ 3 from rfl, ← pow_mul,
        show 3 * h = h + h + h by ring, pow_add, pow_add]
    have h3h : 3 ^ (2 * h) = 3 ^ h * 3 ^ h := by
      rw [show 2 * h = h + h by ring, pow_add]
    have hterm : 3 ^ (2 * h) * u ≤ 2 ^ (h - 3) * w := by
      have hmul : 2 ^ (4 * h + 6) * (3 ^ (2 * h) * u)
          ≤ 2 ^ (4 * h + 6) * (2 ^ (h - 3) * w) := by
        have e1 : 2 ^ (4 * h + 6) * (3 ^ (2 * h) * u)
            = 3 ^ (2 * h) * (addrQ h w + 1) := by
          rw [hu]; ring
        have e2 : 2 ^ (4 * h + 6) * (2 ^ (h - 3) * w)
            = 2 ^ (5 * h + 3) * w := by
          have hpow : (2:ℕ) ^ (4 * h + 6) * 2 ^ (h - 3) = 2 ^ (5 * h + 3) := by
            rw [← pow_add]; congr 1; omega
          calc 2 ^ (4 * h + 6) * (2 ^ (h - 3) * w)
              = (2 ^ (4 * h + 6) * 2 ^ (h - 3)) * w := by ring
            _ = 2 ^ (5 * h + 3) * w := by rw [hpow]
        rw [e1, e2, hq, h3h]
        have h2pow : (2:ℕ) ^ (5 * h + 3) = 8 * 32 ^ h := by
          rw [pow_add]
          norm_num
          rw [show (32:ℕ) ^ h = 2 ^ (5 * h) by
            rw [show (32:ℕ) = 2 ^ 5 from rfl, ← pow_mul]]
          ring
        rw [h2pow]
        have hauxw : 9 * 27 ^ h * w ≤ 4 * 32 ^ h * w :=
          Nat.mul_le_mul_right w haux
        have heq : 3 ^ h * 3 ^ h * (9 * 3 ^ h * w) = 9 * 27 ^ h * w := by
          rw [h27]; ring
        have hle2 : 3 ^ h * 3 ^ h ≤ 4 * 32 ^ h * w := by
          have h1 : 3 ^ h * 3 ^ h ≤ 32 ^ h := by
            have h2 : (9:ℕ) ^ h ≤ 32 ^ h :=
              Nat.pow_le_pow_left (by norm_num) h
            have h3 : (9:ℕ) ^ h = 3 ^ h * 3 ^ h := by
              rw [show (9:ℕ) = 3 ^ 2 from rfl, ← pow_mul, mul_comm 2 h, pow_mul]
              ring
            omega
          calc 3 ^ h * 3 ^ h ≤ 32 ^ h := h1
          _ = 1 * 32 ^ h := by ring
          _ ≤ (4 * w) * 32 ^ h :=
              Nat.mul_le_mul_right _ (by omega)
          _ = 4 * 32 ^ h * w := by ring
        have hexp : 3 ^ h * 3 ^ h * (9 * 3 ^ h * w + 1)
            = 9 * 27 ^ h * w + 3 ^ h * 3 ^ h := by
          rw [← heq]; ring
        rw [hexp]
        have hC : 8 * 32 ^ h * w = 2 * (4 * 32 ^ h * w) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hge : 2 ^ (h - 3) * w + 3 ≤ 2 ^ (h - 2) * w := by
      have hpow : (2:ℕ) ^ (h - 2) = 2 * 2 ^ (h - 3) := by
        conv_lhs => rw [show h - 2 = (h - 3) + 1 by omega, pow_succ]
        ring
      rw [hpow, show 2 * 2 ^ (h - 3) * w = 2 * (2 ^ (h - 3) * w) by ring]
      have hX : 3 ≤ 2 ^ (h - 3) * w := by
        have h1 : (4:ℕ) ≤ 2 ^ (h - 3) := by
          calc (4:ℕ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (h - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc (3:ℕ) ≤ 2 ^ (h - 3) := by omega
        _ = 2 ^ (h - 3) * 1 := by ring
        _ ≤ 2 ^ (h - 3) * w := Nat.mul_le_mul_left _ hw
      omega
    omega
  · have h1 : 2 ^ (h - 2) * 2 ^ (4 * h + 8) ≤ 2 ^ (h - 2) * w :=
      Nat.mul_le_mul_left _ hwbig
    have h2 : 2 ^ (h - 2) * 2 ^ (4 * h + 8) = 2 ^ (5 * h + 6) := by
      rw [← pow_add]; congr 1; omega
    have h3 : 2 ^ (5 * h + 3) + 1 ≤ 2 ^ (5 * h + 6) := by
      have hle : 2 ^ (5 * h + 4) ≤ 2 ^ (5 * h + 6) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have heq : 2 ^ (5 * h + 4) = 2 * 2 ^ (5 * h + 3) := by
        rw [pow_succ']
      have hpos : 0 < 2 ^ (5 * h + 3) := by positivity
      omega
    have hlt : 5 * h + 3 < Nat.size (addrF h w / 4 - 1) := by
      rw [Nat.lt_size, hstart]
      omega
    omega


include hh hN hNm hw hwodd hc1 hc2 in
/-- Upper arm: no value at or below the buyer price, and no upper gate face
of a strictly smaller gate, on the forward prefix through clock `h+N+4`. -/
theorem upper_arm :
    (∀ j ≤ h + N + 4, addrB h w < S^[j] (9 * addrB h w - 1) ∧
      (j = 2 ∨ 9 * addrB h w - 1 ≤ S^[j] (9 * addrB h w - 1))) ∧
    S^[2] (9 * addrB h w - 1) = 4 * addrF h w - 1 ∧
    (4 * addrF h w - 1) % 9 = 4 := by
  obtain ⟨hf, -, -, hqdvd, hwbig, -, h27B⟩ :=
    address_facts hh hN hNm hw hwodd hc1 hc2
  have hB10 : 10 ≤ addrB h w := by simp only [addrB]; omega
  have hfpos : 0 < addrF h w := by simp only [addrF]; positivity
  have hstep1 : S (9 * addrB h w - 1) = 8 * addrF h w - 2 := by
    have hodd : (9 * addrB h w - 1) % 2 = 1 := by
      simp only [addrB]; omega
    rw [S_odd hodd]; omega
  have hstep2 : S (8 * addrF h w - 2) = 4 * addrF h w - 1 := by
    rw [S_even (by omega)]; omega
  have hval2 : S^[2] (9 * addrB h w - 1) = 4 * addrF h w - 1 := by
    rw [Function.iterate_succ_apply, Function.iterate_one, hstep1, hstep2]
  have hmod9 : (4 * addrF h w - 1) % 9 = 4 := by omega
  have hsegA : ∀ i, 1 ≤ i → i ≤ h + 2 →
      6 * addrF h w - 1 ≤ S^[i] (4 * addrF h w - 1) := by
    intro i hi1 hi2
    have hstart : 4 * addrF h w - 1 = 2 ^ i * (2 ^ (h + 2 - i) * w) - 1 := by
      have h1 : 4 * addrF h w = 2 ^ i * (2 ^ (h + 2 - i) * w) := by
        simp only [addrF]
        rw [show 2 ^ i * (2 ^ (h + 2 - i) * w)
            = (2 ^ i * 2 ^ (h + 2 - i)) * w by ring, ← pow_add]
        have e1 : i + (h + 2 - i) = h + 2 := by omega
        rw [e1, pow_add]
        norm_num; ring
      rw [h1]
    rw [hstart, iter_odd_run _ _ (by positivity)]
    have hmix := pow_mix_lower (r := h + 1) hi1 (by omega)
    have hmul : 3 * 2 ^ (h + 1) * w ≤ 3 ^ i * 2 ^ (h + 2 - i) * w :=
      Nat.mul_le_mul_right w hmix
    have hf' : addrF h w = 2 ^ h * w := rfl
    have e2 : 3 * 2 ^ (h + 1) * w = 6 * addrF h w := by
      rw [hf', pow_succ]; ring
    have e3 : 3 ^ i * (2 ^ (h + 2 - i) * w)
        = 3 ^ i * 2 ^ (h + 2 - i) * w := by ring
    omega
  have hq32 : 32 * addrF h w ≤ addrQ h w := by
    have haux := aux_32_9 (h := h) (by omega)
    have hmul : 32 * 2 ^ h * w ≤ 9 * 3 ^ h * w :=
      Nat.mul_le_mul_right w haux
    have hf' : addrF h w = 2 ^ h * w := rfl
    have hq : addrQ h w = 9 * 3 ^ h * w := by
      simp only [addrQ, pow_add]; ring
    have e1 : 32 * addrF h w = 32 * 2 ^ h * w := by rw [hf']; ring
    omega
  have hvalh5 : S^[h + 5] (9 * addrB h w - 1) = (addrQ h w - 1) / 2 := by
    rw [show h + 5 = (h + 3) + 2 by ring, Function.iterate_add_apply, hval2,
      show h + 3 = 1 + (h + 2) by ring, Function.iterate_add_apply,
      Function.iterate_one]
    have hstart : 4 * addrF h w - 1 = 2 ^ (h + 2) * w - 1 := by
      have h1 : 4 * addrF h w = 2 ^ (h + 2) * w := by
        simp only [addrF, pow_add]; norm_num; ring
      rw [h1]
    rw [hstart, iter_odd_run _ _ hw]
    have hq : 3 ^ (h + 2) * w = addrQ h w := rfl
    rw [hq]
    have hodd : (addrQ h w - 1) % 2 = 0 := by
      simp only [addrQ]
      have h1 : (3 ^ (h + 2) * w) % 2 = 1 := by
        have h2 : (3 ^ (h + 2)) % 2 = 1 := by
          rw [Nat.pow_mod]; norm_num
        rw [Nat.mul_mod, h2, hwodd]
      omega
    rw [S_even hodd]
  have hh5ge : 9 * addrB h w - 1 ≤ (addrQ h w - 1) / 2 := by omega
  have hsegC : ∀ i, 1 ≤ i → i ≤ N - 1 →
      9 * addrB h w - 1 ≤ S^[i] ((addrQ h w - 1) / 2) := by
    intro i hi1 hi2
    obtain ⟨s, hs⟩ := hqdvd
    have hspos : 0 < s := by
      rcases Nat.eq_zero_or_pos s with rfl | hsp
      · simp at hs
      · exact hsp
    have hstart : (addrQ h w - 1) / 2 = 2 ^ i * (2 ^ (N - 1 - i) * s) - 1 := by
      have h1 : addrQ h w - 1 = 2 * (2 ^ i * (2 ^ (N - 1 - i) * s) - 1) := by
        have hpow : (2:ℕ) ^ N = 2 * (2 ^ i * 2 ^ (N - 1 - i)) := by
          rw [← pow_add]
          have e1 : i + (N - 1 - i) = N - 1 := by omega
          rw [e1]
          conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
          ring
        have heq : 2 ^ N * s = 2 * (2 ^ i * (2 ^ (N - 1 - i) * s)) := by
          rw [hpow]; ring
        have hpos : 0 < 2 ^ i * (2 ^ (N - 1 - i) * s) := by positivity
        omega
      omega
    rw [hstart, iter_odd_run _ _ (by positivity)]
    have hmix := pow_mix_lower (r := N - 2) hi1 (by omega)
    have hmix' : 3 * 2 ^ (N - 2) ≤ 3 ^ i * 2 ^ (N - 1 - i) := by
      have e : N - 2 + 1 - i = N - 1 - i := by omega
      rwa [e] at hmix
    have hmul : 3 * 2 ^ (N - 2) * s ≤ 3 ^ i * 2 ^ (N - 1 - i) * s :=
      Nat.mul_le_mul_right s hmix'
    have hpow2 : (2:ℕ) ^ N = 4 * 2 ^ (N - 2) := by
      conv_lhs => rw [show N = (N - 2) + 2 by omega, pow_add]
      norm_num; ring
    have e3 : 3 ^ i * (2 ^ (N - 1 - i) * s)
        = 3 ^ i * 2 ^ (N - 1 - i) * s := by ring
    have hge2 : 2 ^ (N - 1) * s ≤ 3 * 2 ^ (N - 2) * s := by
      have hpow3 : (2:ℕ) ^ (N - 1) = 2 * 2 ^ (N - 2) := by
        conv_lhs => rw [show N - 1 = (N - 2) + 1 by omega, pow_succ]
        ring
      rw [hpow3]
      have hpos : 0 < 2 ^ (N - 2) * s := by positivity
      have e4 : 2 * 2 ^ (N - 2) * s = 2 * (2 ^ (N - 2) * s) := by ring
      have e5 : 3 * 2 ^ (N - 2) * s = 3 * (2 ^ (N - 2) * s) := by ring
      omega
    have hqhalf : (addrQ h w - 1) / 2 = 2 ^ (N - 1) * s - 1 := by
      have heq : 2 ^ N * s = 2 * (2 ^ (N - 1) * s) := by
        have hpow4 : (2:ℕ) ^ N = 2 * 2 ^ (N - 1) := by
          conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
          ring
        rw [hpow4]; ring
      have hpos : 0 < 2 ^ (N - 1) * s := by positivity
      omega
    omega
  refine ⟨?_, hval2, hmod9⟩
  intro j hj
  by_cases hj2 : j = 2
  · subst hj2
    rw [hval2]
    constructor
    · omega
    · left; rfl
  by_cases hjle : j ≤ h + 4
  · rcases Nat.lt_or_ge j 3 with hj3 | hj3
    · interval_cases j
      · simp
        omega
      · rw [Function.iterate_one, hstep1]
        constructor <;> omega
      · exact (hj2 rfl).elim
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
      have hval : S^[i + 2] (9 * addrB h w - 1)
          = S^[i] (4 * addrF h w - 1) := by
        rw [Function.iterate_add_apply, hval2]
      rw [hval]
      have hge := hsegA i (by omega) (by omega)
      constructor
      · omega
      · right; omega
  by_cases hj5 : j = h + 5
  · subst hj5
    rw [hvalh5]
    constructor
    · omega
    · right; exact hh5ge
  · obtain ⟨i, rfl⟩ : ∃ i, j = (h + 5) + i := ⟨j - (h + 5), by omega⟩
    have hval : S^[(h + 5) + i] (9 * addrB h w - 1)
        = S^[i] ((addrQ h w - 1) / 2) := by
      rw [show (h + 5) + i = i + (h + 5) by ring,
        Function.iterate_add_apply, hvalh5]
    rw [hval]
    have hge := hsegC i (by omega) (by omega)
    constructor
    · omega
    · right; exact hge

include hh hN hNm hw hwodd hc1 hc2 in
/-- Neither face of a strictly smaller gate appears on the upper prefix. -/
theorem upper_gate_exclusion :
    ∀ j ≤ h + N + 4, ∀ c < addrB h w,
      S^[j] (9 * addrB h w - 1) ≠ c ∧
      S^[j] (9 * addrB h w - 1) ≠ 9 * c - 1 := by
  obtain ⟨hupper, hval2, hmod9⟩ := upper_arm hh hN hNm hw hwodd hc1 hc2
  intro j hj c hc
  obtain ⟨hgt, hge⟩ := hupper j hj
  constructor
  · omega
  · intro hEq
    rcases hge with rfl | hge
    · rw [hval2] at hEq
      have hcpos : 0 < c := by
        rcases Nat.eq_zero_or_pos c with rfl | hcp
        · simp at hEq; omega
        · exact hcp
      omega
    · omega

end Tower

/-- A source survives its binary horizon. -/
def Survives (x : ℕ) : Prop := ∀ j ≤ Nat.size x, x ≤ S^[j] x

/-- Consumer: given the exact three-source incidence filter as an explicit
hypothesis, row 13 is the unique surviving original requester.  CRT
existence/leastness, the table incidence, row-13 prefix survival itself
(it follows from the disjunction plus the two drops), and identification
with genuine sparse `S` / original rank remain external links. -/
theorem unique_requester_of_incidence {h m a N w : ℕ}
    (hh : 23 ≤ h) (hN : 6 * h + 12 ≤ N) (hNm : 4 * m + 11 ≤ N)
    (hw : 0 < w) (hwodd : w % 2 = 1)
    (hc1 : (3 ^ (h + 2) * w + 1) % 2 ^ N = 0)
    (hc2 : (2 ^ h * w) % 3 ^ (m + 5) = (17 + 243 * a) % 3 ^ (m + 5))
    (hincidence :
      Survives ((64 * addrF h w - 35) / 27) ∨
      Survives (2 * addrF h w - 1) ∨
      Survives (addrF h w / 4 - 1)) :
    Survives ((64 * addrF h w - 35) / 27) ∧
    ¬ Survives (2 * addrF h w - 1) ∧
    ¬ Survives (addrF h w / 4 - 1) := by
  obtain ⟨hval2, hlt2, hsize2⟩ := n2_drop hh hN hNm hw hwodd hc1 hc2
  obtain ⟨hval3, hlt3, hsize3⟩ := n3_drop hh hN hNm hw hwodd hc1 hc2
  have hnot2 : ¬ Survives (2 * addrF h w - 1) := by
    intro hsurv
    have := hsurv (2 * h + 4) hsize2
    rw [hval2] at this
    omega
  have hnot3 : ¬ Survives (addrF h w / 4 - 1) := by
    intro hsurv
    have := hsurv (5 * h + 4) hsize3
    rw [hval3] at this
    omega
  refine ⟨?_, hnot2, hnot3⟩
  rcases hincidence with h1 | h2 | h3
  · exact h1
  · exact absurd h2 hnot2
  · exact absurd h3 hnot3



end NegativeUpperTower
