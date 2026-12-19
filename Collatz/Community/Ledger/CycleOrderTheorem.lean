import Mathlib
import Collatz.Community.Ledger.PartitionBridge

/-!
# The order theorem for cycles of small span

Source: rStation 259 (Baton Relay, version 1, 30 November 2026), Theorem 1.1, integer case
(reduced denominator `b = 1`). Unrefereed. The proof below is a full rewrite of the paper's
eight-line argument; nothing from the paper is assumed.

Setting. `x : ℕ → ℤ` is a cycle of odd integers of the map `x ↦ (q x + c) / 2^δ`:
`2 ^ δ j * x (j + 1) = q * x j + c`, with least period `M` (`x` is `M`-periodic and injective on
`[0, M)`). Write `K = sumTo δ M` for the halvings in one period. For any `m > 0`, `k` with
`m K = M k` (for instance `m = M / gcd(K, M)`, `k = K / gcd(K, M)`) put
`H_j = m K_j - j k` (`ht`). Let `h₀ ≤ H_j < h₀ + (E + 1) m` for all `j` and write
`H_j - h₀ = m e_j + r_j` with `0 ≤ r_j < m` (excess `e_j = ex`, rank `r_j`).

* `period_dvd`: if `|c| (2^E - 1) ≤ q`, then `M ∣ m`.
* `coprime_of_excess`, `coprime_of_span_lt_three`: hence `gcd(K, M) = 1`. For `q = 3`,
  `c = ±1` the hypothesis is `Span < 3`, i.e. `M K_j - j K < M K_i - i K + 3 M` for all
  `i, j < M`.
* `coprime_of_nat_cycle`: the same for positive `3x+1` cycles in the shape produced by
  `CycleBandBridge.oddStates_of_cycle`.
* `seven_control`: the `3x+7` cycle `(11, 5)` has `E = 1`, `7 (2^1 - 1) > 3` and
  `gcd(K, M) = gcd(4, 2) = 2`; so the hypothesis on `c` cannot be dropped.

Proof. Put `Y_j = 2^{e_j} x_j`. Positions with equal rank have the same base clock, and
`2^{δ_j + e_j} (Y_{j+1} - Y_{l+1}) = 2^{e_{j+1}} (q (Y_j - Y_l) + c (2^{e_j} - 2^{e_l}))`
(`sign_identity`). Oddness gives `|c (2^{e_j} - 2^{e_l})| ≤ q |Y_j - Y_l|` (`excess_bound`),
so one step preserves the strict order of `Y` on each rank class (`step_lt`). Positions
`0` and `m` have equal rank, so `Y_0 < Y_m` (or `>`) propagates to
`Y_0 < Y_m < Y_{2m} < ... < Y_{Mm} = Y_0` unless `M ∣ m`.
-/

namespace CycleOrderTheorem

open PartitionBridge (sumTo)

/-- `sumTo δ j` (`PartitionBridge`) counts the halvings before position `j`. -/
theorem cum_zero (δ : ℕ → ℕ) : sumTo δ 0 = 0 := rfl

theorem cum_succ (δ : ℕ → ℕ) (j : ℕ) : sumTo δ (j + 1) = sumTo δ j + δ j := rfl

/-- Heights `H_j = m K_j - j k`. -/
def ht (δ : ℕ → ℕ) (m k j : ℕ) : ℤ := (m : ℤ) * (sumTo δ j : ℤ) - (j : ℤ) * (k : ℤ)

theorem ht_def (δ : ℕ → ℕ) (m k j : ℕ) :
    ht δ m k j = (m : ℤ) * (sumTo δ j : ℤ) - (j : ℤ) * (k : ℤ) := rfl

theorem ht_zero (δ : ℕ → ℕ) (m k : ℕ) : ht δ m k 0 = 0 := by
  rw [ht_def, cum_zero]; push_cast; ring

theorem ht_succ (δ : ℕ → ℕ) (m k j : ℕ) :
    ht δ m k (j + 1) = ht δ m k j + (m : ℤ) * (δ j : ℤ) - k := by
  rw [ht_def, ht_def, cum_succ]; push_cast; ring

/-- Positions `0` and `m` have equal rank. -/
theorem rank_zero_m (δ : ℕ → ℕ) (m k : ℕ) : (m : ℤ) ∣ ht δ m k m - ht δ m k 0 :=
  ⟨(sumTo δ m : ℤ) - k, by rw [ht_zero, ht_def]; ring⟩

theorem rank_succ (δ : ℕ → ℕ) (m k : ℕ) {j l : ℕ} (h : (m : ℤ) ∣ ht δ m k j - ht δ m k l) :
    (m : ℤ) ∣ ht δ m k (j + 1) - ht δ m k (l + 1) := by
  rw [ht_succ, ht_succ, show ht δ m k j + (m : ℤ) * (δ j : ℤ) - k -
      (ht δ m k l + (m : ℤ) * (δ l : ℤ) - k) =
      (ht δ m k j - ht δ m k l) + (m : ℤ) * ((δ j : ℤ) - δ l) by ring]
  exact dvd_add h (dvd_mul_right _ _)

/-- Excess `e_j = ⌊(H_j - h₀) / m⌋`. -/
def ex (δ : ℕ → ℕ) (m k : ℕ) (h₀ : ℤ) (j : ℕ) : ℕ := ((ht δ m k j - h₀) / (m : ℤ)).toNat

theorem ex_def (δ : ℕ → ℕ) (m k : ℕ) (h₀ : ℤ) (j : ℕ) :
    ex δ m k h₀ j = ((ht δ m k j - h₀) / (m : ℤ)).toNat := rfl

/-- The lifted state `Y_j = 2^{e_j} x_j`. -/
def Y (x : ℕ → ℤ) (δ : ℕ → ℕ) (m k : ℕ) (h₀ : ℤ) (j : ℕ) : ℤ := 2 ^ ex δ m k h₀ j * x j

theorem Y_def (x : ℕ → ℤ) (δ : ℕ → ℕ) (m k : ℕ) (h₀ : ℤ) (j : ℕ) :
    Y x δ m k h₀ j = 2 ^ ex δ m k h₀ j * x j := rfl

section Heights

variable {δ : ℕ → ℕ} {m k : ℕ} {h₀ : ℤ}

theorem ex_cast (hm : 0 < m) {j : ℕ} (hlo : h₀ ≤ ht δ m k j) :
    ((ex δ m k h₀ j : ℕ) : ℤ) = (ht δ m k j - h₀) / m := by
  rw [ex_def, Int.toNat_of_nonneg (Int.ediv_nonneg (by linarith) (by exact_mod_cast hm.le))]

theorem decomp (hm : 0 < m) {j : ℕ} (hlo : h₀ ≤ ht δ m k j) :
    ht δ m k j - h₀ = (m : ℤ) * (ex δ m k h₀ j : ℤ) + (ht δ m k j - h₀) % m := by
  rw [ex_cast hm hlo]; exact (Int.mul_ediv_add_emod _ _).symm

theorem ex_le (hm : 0 < m) {E j : ℕ} (hlo : h₀ ≤ ht δ m k j)
    (hhi : ht δ m k j < h₀ + ((E : ℤ) + 1) * m) : ex δ m k h₀ j ≤ E := by
  have h1 : ((ex δ m k h₀ j : ℕ) : ℤ) < (E : ℤ) + 1 := by
    rw [ex_cast hm hlo]
    exact Int.ediv_lt_of_lt_mul (by exact_mod_cast hm) (by linarith)
  omega

/-- Equal rank: the height difference is `m` times the excess difference. -/
theorem rank_diff (hm : 0 < m) {j l : ℕ} (hlj : h₀ ≤ ht δ m k j) (hll : h₀ ≤ ht δ m k l)
    (hd : (m : ℤ) ∣ ht δ m k j - ht δ m k l) :
    ht δ m k j - ht δ m k l = (m : ℤ) * ((ex δ m k h₀ j : ℤ) - ex δ m k h₀ l) := by
  have hj := decomp hm hlj
  have hl := decomp hm hll
  have hmod : (ht δ m k l - h₀) ≡ (ht δ m k j - h₀) [ZMOD m] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show ht δ m k j - h₀ - (ht δ m k l - h₀) = ht δ m k j - ht δ m k l by ring]
    exact hd
  have hr := hmod.symm.eq
  linear_combination hj - hl + hr

/-- Equal rank: the base clocks agree. -/
theorem base_clock (hm : 0 < m) {j l : ℕ} (hlo : ∀ i, h₀ ≤ ht δ m k i)
    (hd : (m : ℤ) ∣ ht δ m k j - ht δ m k l) :
    δ j + ex δ m k h₀ j + ex δ m k h₀ (l + 1) = δ l + ex δ m k h₀ l + ex δ m k h₀ (j + 1) := by
  have h1 := rank_diff hm (hlo j) (hlo l) hd
  have h2 := rank_diff hm (hlo (j + 1)) (hlo (l + 1)) (rank_succ δ m k hd)
  have key : (m : ℤ) * ((ex δ m k h₀ (j + 1) : ℤ) - ex δ m k h₀ (l + 1)) =
      (m : ℤ) * ((ex δ m k h₀ j : ℤ) - ex δ m k h₀ l + δ j - δ l) := by
    rw [← h2, ht_succ, ht_succ]
    linear_combination h1
  have := mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0) key
  omega

end Heights

/-- An odd integer is not zero. -/
theorem odd_ne_zero {z : ℤ} (h : Odd z) : z ≠ 0 := by
  rintro rfl
  exact (Int.not_even_iff_odd.mpr h) ⟨0, by norm_num⟩

/-- `2^a u = 2^b v` with `u, v` odd forces `a = b` and `u = v`. -/
theorem two_pow_mul_odd_inj {a b : ℕ} {u v : ℤ} (hu : Odd u) (hv : Odd v)
    (h : (2 : ℤ) ^ a * u = 2 ^ b * v) : a = b ∧ u = v := by
  have key : ∀ {a b : ℕ} {u v : ℤ}, Odd u → (2 : ℤ) ^ a * u = 2 ^ b * v → a < b → False := by
    intro a b u v hu h hab
    obtain ⟨t, rfl⟩ : ∃ t, b = a + t + 1 := ⟨b - a - 1, by omega⟩
    have h2 : (2 : ℤ) ^ a * u = 2 ^ a * (2 * (2 ^ t * v)) := by rw [h]; ring
    have h3 := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ a ≠ 0) h2
    rw [h3] at hu
    exact (Int.not_even_iff_odd.mpr hu) ⟨2 ^ t * v, by ring⟩
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact (key hu h hab).elim
  · exact ⟨rfl, mul_left_cancel₀ (by positivity) h⟩
  · exact (key hv h.symm hab).elim

/-- The arithmetic core: oddness makes the defect term at most `q |ΔY|`. -/
theorem pure_bound {u v c q : ℤ} {a t E : ℕ} (hu : Odd u) (ht1 : 1 ≤ t) (htE : t ≤ E)
    (hq : |c| * (2 ^ E - 1) ≤ q) :
    |c * (2 ^ a - 2 ^ (a + t))| ≤ q * |2 ^ a * u - 2 ^ (a + t) * v| := by
  have hev : Even ((2 : ℤ) ^ t * v) := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    exact ⟨2 ^ s * v, by ring⟩
  have hodd : Odd (u - 2 ^ t * v) := hu.sub_even hev
  have h1 : 1 ≤ |u - 2 ^ t * v| := Int.one_le_abs (odd_ne_zero hodd)
  have h2a : (0 : ℤ) < 2 ^ a := by positivity
  have hpt : (2 : ℤ) ^ t ≤ 2 ^ E := pow_le_pow_right₀ (by norm_num) htE
  have hp1 : (1 : ℤ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have hc0 : 0 ≤ |c| := abs_nonneg c
  have hq0 : 0 ≤ q := le_trans (mul_nonneg hc0 (by linarith)) hq
  have eR : |(2 : ℤ) ^ a * u - 2 ^ (a + t) * v| = 2 ^ a * |u - 2 ^ t * v| := by
    rw [show (2 : ℤ) ^ a * u - 2 ^ (a + t) * v = 2 ^ a * (u - 2 ^ t * v) by ring, abs_mul,
      abs_of_pos h2a]
  have eL : |c * ((2 : ℤ) ^ a - 2 ^ (a + t))| = |c| * (2 ^ a * (2 ^ t - 1)) := by
    rw [show c * ((2 : ℤ) ^ a - 2 ^ (a + t)) = -(c * (2 ^ a * (2 ^ t - 1))) by ring,
      abs_neg, abs_mul, abs_of_nonneg (by nlinarith : (0 : ℤ) ≤ 2 ^ a * (2 ^ t - 1))]
  rw [eL, eR]
  calc |c| * (2 ^ a * (2 ^ t - 1)) ≤ |c| * (2 ^ a * (2 ^ E - 1)) := by
        apply mul_le_mul_of_nonneg_left _ hc0
        exact mul_le_mul_of_nonneg_left (by linarith) h2a.le
    _ = 2 ^ a * (|c| * (2 ^ E - 1)) := by ring
    _ ≤ 2 ^ a * q := mul_le_mul_of_nonneg_left hq h2a.le
    _ = q * (2 ^ a * 1) := by ring
    _ ≤ q * (2 ^ a * |u - 2 ^ t * v|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h2a.le) hq0

section Cycle

variable {x : ℕ → ℤ} {δ : ℕ → ℕ} {q c : ℤ} {m k E : ℕ} {h₀ : ℤ}

/-- `2^{δ_j + e_j} x_{j+1} = q Y_j + c 2^{e_j}`. -/
theorem affine_lift (hstep : ∀ j, 2 ^ δ j * x (j + 1) = q * x j + c) (j : ℕ) :
    (2 : ℤ) ^ (δ j + ex δ m k h₀ j) * x (j + 1) =
      q * Y x δ m k h₀ j + c * 2 ^ ex δ m k h₀ j := by
  rw [Y_def, pow_add]
  linear_combination (2 : ℤ) ^ ex δ m k h₀ j * hstep j

/-- The lifted difference at equal rank. -/
theorem sign_identity (hm : 0 < m) (hstep : ∀ j, 2 ^ δ j * x (j + 1) = q * x j + c)
    (hlo : ∀ i, h₀ ≤ ht δ m k i) {j l : ℕ} (hd : (m : ℤ) ∣ ht δ m k j - ht δ m k l) :
    (2 : ℤ) ^ (δ j + ex δ m k h₀ j) * (Y x δ m k h₀ (j + 1) - Y x δ m k h₀ (l + 1)) =
      2 ^ ex δ m k h₀ (j + 1) * (q * (Y x δ m k h₀ j - Y x δ m k h₀ l) +
        c * (2 ^ ex δ m k h₀ j - 2 ^ ex δ m k h₀ l)) := by
  have hbc := base_clock hm hlo hd
  have hb : (2 : ℤ) ^ (δ j + ex δ m k h₀ j) * 2 ^ ex δ m k h₀ (l + 1) =
      2 ^ ex δ m k h₀ (j + 1) * 2 ^ (δ l + ex δ m k h₀ l) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have A1 := affine_lift (m := m) (k := k) (h₀ := h₀) hstep j
  have A2 := affine_lift (m := m) (k := k) (h₀ := h₀) hstep l
  rw [Y_def x δ m k h₀ (j + 1), Y_def x δ m k h₀ (l + 1)]
  linear_combination (2 : ℤ) ^ ex δ m k h₀ (j + 1) * A1 -
    (2 : ℤ) ^ ex δ m k h₀ (j + 1) * A2 - x (l + 1) * hb

/-- The defect term is at most `q |Y_j - Y_l|`. -/
theorem excess_bound (hm : 0 < m) (hodd : ∀ j, Odd (x j)) (hlo : ∀ i, h₀ ≤ ht δ m k i)
    (hhi : ∀ i, ht δ m k i < h₀ + ((E : ℤ) + 1) * m) (hq : |c| * (2 ^ E - 1) ≤ q) (j l : ℕ) :
    |c * (2 ^ ex δ m k h₀ j - 2 ^ ex δ m k h₀ l)| ≤
      q * |Y x δ m k h₀ j - Y x δ m k h₀ l| := by
  have hq0 : 0 ≤ q := le_trans (mul_nonneg (abs_nonneg c)
    (by linarith [one_le_pow₀ (M₀ := ℤ) (n := E) (by norm_num : (1 : ℤ) ≤ 2)])) hq
  have hej := ex_le hm (hlo j) (hhi j)
  have hel := ex_le hm (hlo l) (hhi l)
  rw [Y_def, Y_def]
  rcases lt_trichotomy (ex δ m k h₀ j) (ex δ m k h₀ l) with h | h | h
  · obtain ⟨t, ht⟩ : ∃ t, ex δ m k h₀ l = ex δ m k h₀ j + t := ⟨_, (Nat.add_sub_cancel' h.le).symm⟩
    rw [ht]
    exact pure_bound (hodd j) (by omega) (by omega) hq
  · rw [h, sub_self, mul_zero, abs_zero]
    exact mul_nonneg hq0 (abs_nonneg _)
  · obtain ⟨t, ht⟩ : ∃ t, ex δ m k h₀ j = ex δ m k h₀ l + t := ⟨_, (Nat.add_sub_cancel' h.le).symm⟩
    rw [ht, abs_sub_comm (2 ^ (ex δ m k h₀ l + t) * x j), show
      c * ((2 : ℤ) ^ (ex δ m k h₀ l + t) - 2 ^ ex δ m k h₀ l) =
        -(c * (2 ^ ex δ m k h₀ l - 2 ^ (ex δ m k h₀ l + t))) by ring, abs_neg]
    exact pure_bound (hodd l) (by omega) (by omega) hq

/-- One step does not reverse the order on a rank class. -/
theorem step_le (hm : 0 < m) (hodd : ∀ j, Odd (x j))
    (hstep : ∀ j, 2 ^ δ j * x (j + 1) = q * x j + c) (hlo : ∀ i, h₀ ≤ ht δ m k i)
    (hhi : ∀ i, ht δ m k i < h₀ + ((E : ℤ) + 1) * m) (hq : |c| * (2 ^ E - 1) ≤ q)
    {j l : ℕ} (hd : (m : ℤ) ∣ ht δ m k j - ht δ m k l)
    (hlt : Y x δ m k h₀ j < Y x δ m k h₀ l) :
    Y x δ m k h₀ (j + 1) ≤ Y x δ m k h₀ (l + 1) := by
  have hs := sign_identity hm hstep hlo hd
  have hb := excess_bound hm hodd hlo hhi hq j l
  rw [abs_of_neg (sub_neg.mpr hlt)] at hb
  have hS : q * (Y x δ m k h₀ j - Y x δ m k h₀ l) +
      c * (2 ^ ex δ m k h₀ j - 2 ^ ex δ m k h₀ l) ≤ 0 := by
    have := le_abs_self (c * ((2 : ℤ) ^ ex δ m k h₀ j - 2 ^ ex δ m k h₀ l))
    linarith
  have hneg : (2 : ℤ) ^ (δ j + ex δ m k h₀ j) *
      (Y x δ m k h₀ (j + 1) - Y x δ m k h₀ (l + 1)) ≤ 0 := by
    rw [hs]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hS
  by_contra hc
  rw [not_le] at hc
  have := mul_pos (by positivity : (0 : ℤ) < 2 ^ (δ j + ex δ m k h₀ j)) (sub_pos.mpr hc)
  linarith

variable {M : ℕ}

theorem delta_period (hodd : ∀ j, Odd (x j)) (hstep : ∀ j, 2 ^ δ j * x (j + 1) = q * x j + c)
    (hper : ∀ j, x (j + M) = x j) (j : ℕ) : δ (j + M) = δ j := by
  have h1 := hstep (j + M)
  rw [hper j, show j + M + 1 = j + 1 + M by omega, hper (j + 1), ← hstep j] at h1
  have h2 := mul_right_cancel₀ (odd_ne_zero (hodd (j + 1))) h1
  have h3 : (2 : ℕ) ^ δ (j + M) = 2 ^ δ j := by exact_mod_cast h2
  exact Nat.pow_right_injective le_rfl h3

theorem cum_add_period (hδ : ∀ j, δ (j + M) = δ j) (j : ℕ) :
    sumTo δ (j + M) = sumTo δ j + sumTo δ M := by
  induction j with
  | zero => rw [Nat.zero_add, cum_zero, Nat.zero_add]
  | succ j ih => rw [show j + 1 + M = j + M + 1 by omega, cum_succ, ih, hδ, cum_succ]; ring

theorem ht_period (hδ : ∀ j, δ (j + M) = δ j) (hmk : m * sumTo δ M = M * k) (j : ℕ) :
    ht δ m k (j + M) = ht δ m k j := by
  have hz : (m : ℤ) * (sumTo δ M : ℤ) = (M : ℤ) * k := by exact_mod_cast hmk
  rw [ht_def, ht_def, cum_add_period hδ]
  push_cast
  linear_combination hz

theorem Y_period (hδ : ∀ j, δ (j + M) = δ j) (hmk : m * sumTo δ M = M * k)
    (hper : ∀ j, x (j + M) = x j) (j : ℕ) : Y x δ m k h₀ (j + M) = Y x δ m k h₀ j := by
  rw [Y_def, Y_def, ex_def, ex_def, ht_period hδ hmk, hper]

theorem Y_add_mul (hδ : ∀ j, δ (j + M) = δ j) (hmk : m * sumTo δ M = M * k)
    (hper : ∀ j, x (j + M) = x j) (j t : ℕ) :
    Y x δ m k h₀ (j + M * t) = Y x δ m k h₀ j := by
  induction t with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, Y_period hδ hmk hper, ih]

theorem x_add_mul (hper : ∀ j, x (j + M) = x j) (j t : ℕ) : x (j + M * t) = x j := by
  induction t with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]

theorem mod_eq_of_x_eq (hM : 0 < M) (hper : ∀ j, x (j + M) = x j)
    (hinj : ∀ i < M, ∀ j < M, x i = x j → i = j) {i j : ℕ} (h : x i = x j) :
    i % M = j % M := by
  apply hinj _ (Nat.mod_lt _ hM) _ (Nat.mod_lt _ hM)
  rw [← x_add_mul hper (i % M) (i / M), ← x_add_mul hper (j % M) (j / M),
    Nat.mod_add_div, Nat.mod_add_div, h]

/-- One step preserves the strict order on a rank class. -/
theorem step_lt (hm : 0 < m) (hodd : ∀ j, Odd (x j))
    (hstep : ∀ j, 2 ^ δ j * x (j + 1) = q * x j + c) (hlo : ∀ i, h₀ ≤ ht δ m k i)
    (hhi : ∀ i, ht δ m k i < h₀ + ((E : ℤ) + 1) * m) (hq : |c| * (2 ^ E - 1) ≤ q)
    (hM : 0 < M) (hper : ∀ j, x (j + M) = x j) (hinj : ∀ i < M, ∀ j < M, x i = x j → i = j)
    (hmk : m * sumTo δ M = M * k)
    {j l : ℕ} (hd : (m : ℤ) ∣ ht δ m k j - ht δ m k l)
    (hlt : Y x δ m k h₀ j < Y x δ m k h₀ l) :
    Y x δ m k h₀ (j + 1) < Y x δ m k h₀ (l + 1) := by
  rcases (step_le hm hodd hstep hlo hhi hq hd hlt).lt_or_eq with h | h
  · exact h
  · exfalso
    rw [Y_def, Y_def] at h
    have hx := (two_pow_mul_odd_inj (hodd _) (hodd _) h).2
    have h1 : (j + 1) % M = (l + 1) % M := mod_eq_of_x_eq hM hper hinj hx
    have h2 : j % M = l % M := Nat.ModEq.add_right_cancel' 1 h1
    have hδ := delta_period hodd hstep hper
    have hYj := Y_add_mul (h₀ := h₀) hδ hmk hper (j % M) (j / M)
    have hYl := Y_add_mul (h₀ := h₀) hδ hmk hper (l % M) (l / M)
    rw [Nat.mod_add_div] at hYj hYl
    rw [hYj, hYl, h2] at hlt
    exact lt_irrefl _ hlt

theorem steps_lt (hm : 0 < m) (hodd : ∀ j, Odd (x j))
    (hstep : ∀ j, 2 ^ δ j * x (j + 1) = q * x j + c) (hlo : ∀ i, h₀ ≤ ht δ m k i)
    (hhi : ∀ i, ht δ m k i < h₀ + ((E : ℤ) + 1) * m) (hq : |c| * (2 ^ E - 1) ≤ q)
    (hM : 0 < M) (hper : ∀ j, x (j + M) = x j) (hinj : ∀ i < M, ∀ j < M, x i = x j → i = j)
    (hmk : m * sumTo δ M = M * k)
    {j l : ℕ} (hd : (m : ℤ) ∣ ht δ m k j - ht δ m k l)
    (hlt : Y x δ m k h₀ j < Y x δ m k h₀ l) (n : ℕ) :
    Y x δ m k h₀ (j + n) < Y x δ m k h₀ (l + n) ∧
      (m : ℤ) ∣ ht δ m k (j + n) - ht δ m k (l + n) := by
  induction n with
  | zero => exact ⟨hlt, hd⟩
  | succ n ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact ⟨step_lt hm hodd hstep hlo hhi hq hM hper hinj hmk ih.2 ih.1, rank_succ δ m k ih.2⟩

/-- **Order theorem** (rStation 259, Theorem 1.1, integer case). For an odd integer cycle of
`x ↦ (q x + c)/2^δ` of least period `M`, any `m > 0`, `k` with `m K = M k`, and heights
`H_j = m K_j - j k` in `[h₀, h₀ + (E+1) m)`: if `|c| (2^E - 1) ≤ q` then `M ∣ m`. -/
theorem period_dvd (hm : 0 < m) (hodd : ∀ j, Odd (x j))
    (hstep : ∀ j, 2 ^ δ j * x (j + 1) = q * x j + c) (hlo : ∀ i, h₀ ≤ ht δ m k i)
    (hhi : ∀ i, ht δ m k i < h₀ + ((E : ℤ) + 1) * m) (hq : |c| * (2 ^ E - 1) ≤ q)
    (hM : 0 < M) (hper : ∀ j, x (j + M) = x j) (hinj : ∀ i < M, ∀ j < M, x i = x j → i = j)
    (hmk : m * sumTo δ M = M * k) : M ∣ m := by
  by_contra hnd
  have hδ := delta_period hodd hstep hper
  have hYM : Y x δ m k h₀ (m * M) = Y x δ m k h₀ 0 := by
    have := Y_add_mul (h₀ := h₀) hδ hmk hper 0 m
    rwa [Nat.zero_add, Nat.mul_comm] at this
  have hne : Y x δ m k h₀ m ≠ Y x δ m k h₀ 0 := by
    intro h
    rw [Y_def, Y_def] at h
    have h1 := mod_eq_of_x_eq hM hper hinj (two_pow_mul_odd_inj (hodd _) (hodd _) h).2
    rw [Nat.zero_mod] at h1
    exact hnd (Nat.dvd_of_mod_eq_zero h1)
  have hr := rank_zero_m δ m k
  rcases lt_or_gt_of_ne hne with h | h
  · -- `Y_m < Y_0`: the chain `Y_{(t+1) m} < Y_0` reaches `Y_{M m} = Y_0`.
    have chain : ∀ t, Y x δ m k h₀ (m * (t + 1)) < Y x δ m k h₀ 0 := by
      intro t
      induction t with
      | zero => rwa [Nat.zero_add, Nat.mul_one]
      | succ t ih =>
        have := (steps_lt hm hodd hstep hlo hhi hq hM hper hinj hmk hr h (m * (t + 1))).1
        rw [Nat.zero_add, show m + m * (t + 1) = m * (t + 1 + 1) by ring] at this
        exact this.trans ih
    have := chain (M - 1)
    rw [Nat.sub_add_cancel hM, hYM] at this
    exact lt_irrefl _ this
  · -- `Y_0 < Y_m`: the chain `Y_0 < Y_{(t+1) m}` reaches `Y_{M m} = Y_0`.
    have hr' : (m : ℤ) ∣ ht δ m k 0 - ht δ m k m := (dvd_sub_comm).mp hr
    have chain : ∀ t, Y x δ m k h₀ 0 < Y x δ m k h₀ (m * (t + 1)) := by
      intro t
      induction t with
      | zero => rwa [Nat.zero_add, Nat.mul_one]
      | succ t ih =>
        have := (steps_lt hm hodd hstep hlo hhi hq hM hper hinj hmk hr' h (m * (t + 1))).1
        rw [Nat.zero_add, show m + m * (t + 1) = m * (t + 1 + 1) by ring] at this
        exact ih.trans this
    have := chain (M - 1)
    rw [Nat.sub_add_cancel hM, hYM] at this
    exact lt_irrefl _ this

/-- Heights scale: `H^{(g m', g k')}_j = g H^{(m', k')}_j`. -/
theorem ht_scale (δ : ℕ → ℕ) (g m' k' j : ℕ) :
    ht δ (g * m') (g * k') j = (g : ℤ) * ht δ m' k' j := by
  rw [ht_def, ht_def]; push_cast; ring

/-- **Coprimality.** If every height `M K_j - j K` (`j < M`) lies within `(E+1) M` of every
other and `|c| (2^E - 1) ≤ q`, then `gcd(K, M) = 1`. -/
theorem coprime_of_excess (hodd : ∀ j, Odd (x j))
    (hstep : ∀ j, 2 ^ δ j * x (j + 1) = q * x j + c) (hq : |c| * (2 ^ E - 1) ≤ q)
    (hM : 0 < M) (hper : ∀ j, x (j + M) = x j) (hinj : ∀ i < M, ∀ j < M, x i = x j → i = j)
    (hspan : ∀ i < M, ∀ j < M,
      ht δ M (sumTo δ M) j < ht δ M (sumTo δ M) i + ((E : ℤ) + 1) * M) :
    Nat.Coprime (sumTo δ M) M := by
  obtain ⟨M', hM'⟩ := Nat.gcd_dvd_right (sumTo δ M) M
  obtain ⟨K', hK'⟩ := Nat.gcd_dvd_left (sumTo δ M) M
  set g := Nat.gcd (sumTo δ M) M with hg_def
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hM
  have hM'pos : 0 < M' := by
    rcases Nat.eq_zero_or_pos M' with h | h
    · rw [h, Nat.mul_zero] at hM'; omega
    · exact h
  have hmk : M' * sumTo δ M = M * K' := by
    rw [hK', hM']; ring
  have hδ := delta_period hodd hstep hper
  have hscale : ∀ j, ht δ M (sumTo δ M) j = (g : ℤ) * ht δ M' K' j := by
    intro j
    rw [← ht_scale, ← hM', ← hK']
  have hmodj : ∀ j, ht δ M' K' j = ht δ M' K' (j % M) := by
    intro j
    have key : ∀ i t, ht δ M' K' (i + M * t) = ht δ M' K' i := by
      intro i t
      induction t with
      | zero => rw [Nat.mul_zero, Nat.add_zero]
      | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, ht_period hδ hmk, ih]
    conv_lhs => rw [← Nat.mod_add_div j M]
    exact key _ _
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image (Finset.range M)
    (fun j => ht δ M' K' j) ⟨0, Finset.mem_range.mpr hM⟩
  have hi0' : i0 < M := Finset.mem_range.mp hi0
  have hlo : ∀ j, ht δ M' K' i0 ≤ ht δ M' K' j := by
    intro j
    rw [hmodj j]
    exact hmin _ (Finset.mem_range.mpr (Nat.mod_lt _ hM))
  have hhi : ∀ j, ht δ M' K' j < ht δ M' K' i0 + ((E : ℤ) + 1) * M' := by
    intro j
    rw [hmodj j]
    have h1 := hspan i0 hi0' (j % M) (Nat.mod_lt _ hM)
    rw [hscale, hscale] at h1
    have hgz : (0 : ℤ) ≤ g := by exact_mod_cast hg.le
    have hMz : (M : ℤ) = g * M' := by exact_mod_cast hM'
    rw [hMz] at h1
    have h2 : (g : ℤ) * ht δ M' K' (j % M) < (g : ℤ) * (ht δ M' K' i0 + ((E : ℤ) + 1) * M') := by
      linarith
    exact lt_of_mul_lt_mul_left h2 hgz
  have hdvd := period_dvd hM'pos hodd hstep hlo hhi hq hM hper hinj hmk
  rw [hM'] at hdvd
  have hle := Nat.le_of_dvd hM'pos hdvd
  have hg1 : g = 1 := by
    have : g ≤ 1 := by nlinarith
    omega
  exact Nat.coprime_iff_gcd_eq_one.mpr hg1

/-- **Span below three** (`q = 3`, `c = ±1`): `gcd(K, M) = 1`. -/
theorem coprime_of_span_lt_three (hodd : ∀ j, Odd (x j))
    (hstep : ∀ j, 2 ^ δ j * x (j + 1) = 3 * x j + c) (hc : |c| = 1)
    (hM : 0 < M) (hper : ∀ j, x (j + M) = x j) (hinj : ∀ i < M, ∀ j < M, x i = x j → i = j)
    (hspan : ∀ i < M, ∀ j < M, ht δ M (sumTo δ M) j < ht δ M (sumTo δ M) i + 3 * M) :
    Nat.Coprime (sumTo δ M) M := by
  apply coprime_of_excess (E := 2) hodd hstep (by rw [hc]; norm_num) hM hper hinj
  intro i hi j hj
  have := hspan i hi j hj
  push_cast
  linarith

end Cycle

/-- **Positive `3x+1` cycles** in the shape of `CycleBandBridge.oddStates_of_cycle`
(odd states `x`, `2^{e_i} x_{i+1} = 3 x_i + 1`, least period `p`): span below three forces
`gcd(K, p) = 1`. -/
theorem coprime_of_nat_cycle {x e : ℕ → ℕ} {p : ℕ} (hp : 0 < p) (hodd : ∀ i, Odd (x i))
    (hedge : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + 1) (hper : ∀ i, x (i + p) = x i)
    (hinj : ∀ i < p, ∀ j < p, x i = x j → i = j)
    (hspan : ∀ i < p, ∀ j < p, ht e p (sumTo e p) j < ht e p (sumTo e p) i + 3 * p) :
    Nat.Coprime (sumTo e p) p := by
  apply coprime_of_span_lt_three (x := fun i => (x i : ℤ)) (c := 1) _ _ (by norm_num) hp
    _ _ hspan
  · intro i
    exact (Int.odd_natCast (x i)).mpr (hodd i)
  · intro i
    exact_mod_cast hedge i
  · intro i
    simp only [hper i]
  · intro i hi j hj h
    exact hinj i hi j hj (by exact_mod_cast h)

/-- The control `3x + 7`: the cycle `11 → 5 → 11` with halvings `3, 1`. -/
def sevenX (j : ℕ) : ℤ := if j % 2 = 0 then 11 else 5

theorem sevenX_def (j : ℕ) : sevenX j = if j % 2 = 0 then 11 else 5 := rfl

/-- **Control.** The `3x + 7` cycle `(11, 5)` satisfies every hypothesis of `period_dvd`
except `|c| (2^E - 1) ≤ q` (`E = 1`, `7 > 3`, with `m = 1`, `k = 2`, `h₀ = 0`), and its
`gcd(K, M) = gcd(4, 2) = 2`. So the bound on `c` cannot be dropped; `c = ±1` is where the
argument uses the `+1`. -/
theorem seven_control (d : ℕ → ℕ) (hd : ∀ j, d j = if j % 2 = 0 then 3 else 1) :
    (∀ j, Odd (sevenX j)) ∧ (∀ j, 2 ^ d j * sevenX (j + 1) = 3 * sevenX j + 7) ∧
      (∀ j, sevenX (j + 2) = sevenX j) ∧
      (∀ i < 2, ∀ j < 2, sevenX i = sevenX j → i = j) ∧
      1 * sumTo d 2 = 2 * 2 ∧
      (∀ j, (0 : ℤ) ≤ ht d 1 2 j ∧ ht d 1 2 j < 0 + ((1 : ℕ) + 1) * (1 : ℕ)) ∧
      ¬ (|(7 : ℤ)| * (2 ^ 1 - 1) ≤ 3) ∧ ¬ Nat.Coprime (sumTo d 2) 2 := by
  have hc2 : sumTo d 2 = 4 := by
    rw [cum_succ, cum_succ, cum_zero, hd, hd]; norm_num
  -- heights `H_j = K_j - 2 j` alternate `0, 1`
  have hht : ∀ j, ht d 1 2 j = if j % 2 = 0 then 0 else 1 := by
    intro j
    induction j with
    | zero => rw [ht_zero]; norm_num
    | succ j ih =>
      rw [ht_succ, ih, hd]
      rcases Nat.mod_two_eq_zero_or_one j with h | h
      · have h1 : (j + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h1 : (j + 1) % 2 = 0 := by omega
        simp [h, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [sevenX_def]
    split_ifs
    · exact ⟨5, by norm_num⟩
    · exact ⟨2, by norm_num⟩
  · intro j
    rw [hd, sevenX_def, sevenX_def]
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have h1 : (j + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : (j + 1) % 2 = 0 := by omega
      simp [h, h1]
  · intro j
    rw [sevenX_def, sevenX_def, show (j + 2) % 2 = j % 2 by omega]
  · intro i hi j hj h
    rw [sevenX_def, sevenX_def] at h
    interval_cases i <;> interval_cases j <;> simp_all
  · rw [hc2]
  · intro j
    rw [hht]
    split_ifs <;> norm_num
  · norm_num
  · rw [hc2]; decide

end CycleOrderTheorem

#print axioms CycleOrderTheorem.two_pow_mul_odd_inj
#print axioms CycleOrderTheorem.pure_bound
#print axioms CycleOrderTheorem.sign_identity
#print axioms CycleOrderTheorem.excess_bound
#print axioms CycleOrderTheorem.step_lt
#print axioms CycleOrderTheorem.period_dvd
#print axioms CycleOrderTheorem.coprime_of_excess
#print axioms CycleOrderTheorem.coprime_of_span_lt_three
#print axioms CycleOrderTheorem.coprime_of_nat_cycle
#print axioms CycleOrderTheorem.seven_control
