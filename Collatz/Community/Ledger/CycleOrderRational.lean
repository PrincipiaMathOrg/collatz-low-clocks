import Mathlib
import Collatz.Community.Ledger.CycleOrderTheorem

/-!
# The order theorem for cycles of small span: the rational case

Source: rStation 259 (Baton Relay, version 1, 30 November 2026), Theorem 1.1, case of reduced
denominator `b > 1`: `gcd(K, M) = ord_b(q^m 2^{-k})`. Unrefereed. The proof is a rewrite of
the integer case `CycleOrderTheorem.period_dvd`, run along steps of `r m`.

Setting as in `CycleOrderTheorem`: `x : ℕ → ℤ` odd, `2 ^ δ j * x (j + 1) = q * x j + c`, least
period `M`, `K = sumTo δ M`, `m K = M k`, heights `H_j = m K_j - j k` in `[h₀, h₀ + (E+1) m)`,
excess `e_j`, `Y_j = 2^{e_j} x_j`. Let `d` be odd with `d ∣ c` and `|c| (2^E - 1) ≤ q d`.

* `Y_modEq`: if `d ∣ q^{r m} - 2^{r k}` then `Y_{j + r m} ≡ Y_j (mod d)` for every `j`.
* `period_dvd_mul`: then `M ∣ r m`.
* `gcd_dvd_of_pow_dvd`: with `g = gcd(K, M)`, `d ∣ q^{r M/g} - 2^{r K/g}` implies `g ∣ r`.
* `pow_dvd_of_coprime`, `gcd_dvd_iff`: for a primitive cycle (`IsCoprime (x 0) d`) this is an
  equivalence, and `orderOf_eq`: `g = orderOf (q^{M/g} (2⁻¹)^{K/g})` in `ZMod d`.
* `d = 1` is the integer case; `d = |c|` is the paper's rational case. `seven_rational`: the
  `3x + 7` cycle `(11, 5)` (the control of `CycleOrderTheorem.seven_control`, where the
  integer hypothesis fails) satisfies the hypotheses with `d = 7`, and `g = 2 = ord_7(6)`.

Proof. Iterating the step modulo `d` gives `2^{K_{j+n}} x_{j+n} ≡ q^n 2^{K_j} x_j`
(`iter_modEq`). Positions `j` and `j + r m` have equal rank, so
`K_{j+rm} + e_j = K_j + r k + e_{j+rm}` (`clock_mul`), and `q^{rm} ≡ 2^{rk}` turns the
iterate into `Y_{j+rm} ≡ Y_j`. Two such `Y` with different excesses then differ by at least
`d 2^{min e}`, which is what `|c| (2^E - 1) ≤ q d` needs (`pure_bound_d`). So one step
preserves the strict order of `Y_j` against `Y_{j+rm}`, and the chain
`Y_0 < Y_{rm} < ... < Y_{M r m} = Y_0` closes unless `M ∣ r m`.
-/

namespace CycleOrderRational

open PartitionBridge (sumTo)
open CycleOrderTheorem

section Cycle

variable {x : ℕ → ℤ} {δ : ℕ → ℕ} {q c : ℤ} {m k E : ℕ} {h₀ : ℤ} {d : ℕ}

/-- The step iterated modulo a divisor of `c`. -/
theorem iter_modEq (hstep : ∀ j, 2 ^ δ j * x (j + 1) = q * x j + c) (hdc : (d : ℤ) ∣ c)
    (j n : ℕ) :
    (2 : ℤ) ^ sumTo δ (j + n) * x (j + n) ≡ q ^ n * (2 ^ sumTo δ j * x j) [ZMOD d] := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, one_mul]
  | succ n ih =>
    rw [show j + (n + 1) = j + n + 1 by omega, cum_succ]
    have e : (2 : ℤ) ^ (sumTo δ (j + n) + δ (j + n)) * x (j + n + 1) =
        q * (2 ^ sumTo δ (j + n) * x (j + n)) + 2 ^ sumTo δ (j + n) * c := by
      rw [pow_add]
      linear_combination (2 : ℤ) ^ sumTo δ (j + n) * hstep (j + n)
    rw [e]
    have h0 : (2 : ℤ) ^ sumTo δ (j + n) * c ≡ 0 [ZMOD d] :=
      Int.modEq_zero_iff_dvd.mpr (Dvd.dvd.mul_left hdc _)
    calc q * (2 ^ sumTo δ (j + n) * x (j + n)) + 2 ^ sumTo δ (j + n) * c
        ≡ q * (q ^ n * (2 ^ sumTo δ j * x j)) + 0 [ZMOD d] := (ih.mul_left q).add h0
      _ = q ^ (n + 1) * (2 ^ sumTo δ j * x j) := by ring

/-- Positions `j` and `j + r m` have equal rank. -/
theorem rank_mul (j r : ℕ) : (m : ℤ) ∣ ht δ m k j - ht δ m k (j + r * m) :=
  ⟨(sumTo δ j : ℤ) - sumTo δ (j + r * m) + r * k, by rw [ht_def, ht_def]; push_cast; ring⟩

/-- The clock along `r m` steps: `K_{j+rm} + e_j = K_j + r k + e_{j+rm}`. -/
theorem clock_mul (hm : 0 < m) (hlo : ∀ i, h₀ ≤ ht δ m k i) (j r : ℕ) :
    sumTo δ (j + r * m) + ex δ m k h₀ j = sumTo δ j + r * k + ex δ m k h₀ (j + r * m) := by
  have h1 := rank_diff hm (hlo (j + r * m)) (hlo j) ((dvd_sub_comm).mp (rank_mul j r))
  have key : (m : ℤ) * ((sumTo δ (j + r * m) : ℤ) - sumTo δ j - r * k) =
      (m : ℤ) * ((ex δ m k h₀ (j + r * m) : ℤ) - ex δ m k h₀ j) := by
    rw [← h1, ht_def, ht_def]; push_cast; ring
  have h2 := mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0) key
  have h3 : ((sumTo δ (j + r * m) + ex δ m k h₀ j : ℕ) : ℤ) =
      ((sumTo δ j + r * k + ex δ m k h₀ (j + r * m) : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast h3

/-- If `q^{rm} ≡ 2^{rk} (mod d)` with `d` odd, `d ∣ c`, then `Y_{j+rm} ≡ Y_j (mod d)`. -/
theorem Y_modEq (hm : 0 < m) (hstep : ∀ j, 2 ^ δ j * x (j + 1) = q * x j + c)
    (hlo : ∀ i, h₀ ≤ ht δ m k i) (hdo : Odd (d : ℤ)) (hdc : (d : ℤ) ∣ c) {r : ℕ}
    (hr : (d : ℤ) ∣ q ^ (r * m) - 2 ^ (r * k)) (j : ℕ) :
    (d : ℤ) ∣ Y x δ m k h₀ (j + r * m) - Y x δ m k h₀ j := by
  have A := iter_modEq hstep hdc j (r * m)
  have B : q ^ (r * m) * (2 ^ sumTo δ j * x j) ≡ 2 ^ (r * k) * (2 ^ sumTo δ j * x j) [ZMOD d] :=
    Int.ModEq.mul_right _ (Int.modEq_iff_dvd.mpr ((dvd_sub_comm).mp hr))
  have C := (A.trans B).mul_left ((2 : ℤ) ^ ex δ m k h₀ j)
  have hcl := clock_mul (h₀ := h₀) hm hlo j r
  have hL : (2 : ℤ) ^ ex δ m k h₀ j * (2 ^ sumTo δ (j + r * m) * x (j + r * m)) =
      2 ^ (sumTo δ j + r * k) * Y x δ m k h₀ (j + r * m) := by
    rw [Y_def, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
      show ex δ m k h₀ j + sumTo δ (j + r * m) = sumTo δ j + r * k + ex δ m k h₀ (j + r * m) by
        linarith]
  have hR : (2 : ℤ) ^ ex δ m k h₀ j * (2 ^ (r * k) * (2 ^ sumTo δ j * x j)) =
      2 ^ (sumTo δ j + r * k) * Y x δ m k h₀ j := by
    rw [Y_def, pow_add]; ring
  rw [hL, hR] at C
  have hD : (d : ℤ) ∣ 2 ^ (sumTo δ j + r * k) *
      (Y x δ m k h₀ j - Y x δ m k h₀ (j + r * m)) := by
    rw [mul_sub]; exact Int.modEq_iff_dvd.mp C
  have hcop : IsCoprime (d : ℤ) (2 ^ (sumTo δ j + r * k)) :=
    (Int.isCoprime_two_right.mpr hdo).pow_right
  exact (dvd_sub_comm).mp (hcop.dvd_of_dvd_mul_left hD)

end Cycle

/-- `d > 0` from oddness. -/
theorem pos_of_odd {d : ℕ} (hdo : Odd (d : ℤ)) : (0 : ℤ) < d :=
  lt_of_le_of_ne (by positivity) (Ne.symm (odd_ne_zero hdo))

/-- The arithmetic core with a modulus: if `d` (odd) divides the difference, the defect term
is at most `q |ΔY|` as soon as `|c| (2^E - 1) ≤ q d`. -/
theorem pure_bound_d {u v c q : ℤ} {a t E d : ℕ} (hu : Odd u) (ht1 : 1 ≤ t) (htE : t ≤ E)
    (hdo : Odd (d : ℤ)) (hq : |c| * (2 ^ E - 1) ≤ q * d)
    (hdiv : (d : ℤ) ∣ 2 ^ a * u - 2 ^ (a + t) * v) :
    |c * (2 ^ a - 2 ^ (a + t))| ≤ q * |2 ^ a * u - 2 ^ (a + t) * v| := by
  have hev : Even ((2 : ℤ) ^ t * v) := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    exact ⟨2 ^ s * v, by ring⟩
  have hodd : Odd (u - 2 ^ t * v) := hu.sub_even hev
  have hw0 : u - 2 ^ t * v ≠ 0 := odd_ne_zero hodd
  have hsplit : (2 : ℤ) ^ a * u - 2 ^ (a + t) * v = 2 ^ a * (u - 2 ^ t * v) := by ring
  have hdw : (d : ℤ) ∣ u - 2 ^ t * v := by
    rw [hsplit] at hdiv
    exact ((Int.isCoprime_two_right.mpr hdo).pow_right (n := a)).dvd_of_dvd_mul_left hdiv
  have h1 : (d : ℤ) ≤ |u - 2 ^ t * v| :=
    Int.le_of_dvd (abs_pos.mpr hw0) ((dvd_abs _ _).mpr hdw)
  have hd0 := pos_of_odd hdo
  have h2a : (0 : ℤ) < 2 ^ a := by positivity
  have hpt : (2 : ℤ) ^ t ≤ 2 ^ E := pow_le_pow_right₀ (by norm_num) htE
  have hp1 : (1 : ℤ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have hc0 : 0 ≤ |c| := abs_nonneg c
  have hq0 : 0 ≤ q := by
    by_contra hneg
    rw [not_le] at hneg
    have := mul_neg_of_neg_of_pos hneg hd0
    have := mul_nonneg hc0 (by linarith : (0 : ℤ) ≤ 2 ^ E - 1)
    linarith
  have eR : |(2 : ℤ) ^ a * u - 2 ^ (a + t) * v| = 2 ^ a * |u - 2 ^ t * v| := by
    rw [hsplit, abs_mul, abs_of_pos h2a]
  have eL : |c * ((2 : ℤ) ^ a - 2 ^ (a + t))| = |c| * (2 ^ a * (2 ^ t - 1)) := by
    rw [show c * ((2 : ℤ) ^ a - 2 ^ (a + t)) = -(c * (2 ^ a * (2 ^ t - 1))) by ring,
      abs_neg, abs_mul, abs_of_nonneg (by nlinarith : (0 : ℤ) ≤ 2 ^ a * (2 ^ t - 1))]
  rw [eL, eR]
  calc |c| * (2 ^ a * (2 ^ t - 1)) ≤ |c| * (2 ^ a * (2 ^ E - 1)) := by
        apply mul_le_mul_of_nonneg_left _ hc0
        exact mul_le_mul_of_nonneg_left (by linarith) h2a.le
    _ = 2 ^ a * (|c| * (2 ^ E - 1)) := by ring
    _ ≤ 2 ^ a * (q * d) := mul_le_mul_of_nonneg_left hq h2a.le
    _ = q * (2 ^ a * d) := by ring
    _ ≤ q * (2 ^ a * |u - 2 ^ t * v|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h2a.le) hq0

section Cycle2

variable {x : ℕ → ℤ} {δ : ℕ → ℕ} {q c : ℤ} {m k E : ℕ} {h₀ : ℤ} {d : ℕ}

/-- The defect term is at most `q |Y_j - Y_l|` when `d ∣ Y_j - Y_l`. -/
theorem excess_bound_d (hm : 0 < m) (hodd : ∀ j, Odd (x j)) (hlo : ∀ i, h₀ ≤ ht δ m k i)
    (hhi : ∀ i, ht δ m k i < h₀ + ((E : ℤ) + 1) * m) (hdo : Odd (d : ℤ))
    (hq : |c| * (2 ^ E - 1) ≤ q * d) {j l : ℕ}
    (hdiv : (d : ℤ) ∣ Y x δ m k h₀ j - Y x δ m k h₀ l) :
    |c * (2 ^ ex δ m k h₀ j - 2 ^ ex δ m k h₀ l)| ≤
      q * |Y x δ m k h₀ j - Y x δ m k h₀ l| := by
  have hd0 := pos_of_odd hdo
  have hq0 : 0 ≤ q := by
    by_contra hneg
    rw [not_le] at hneg
    have := mul_neg_of_neg_of_pos hneg hd0
    have := mul_nonneg (abs_nonneg c)
      (by linarith [one_le_pow₀ (M₀ := ℤ) (n := E) (by norm_num : (1 : ℤ) ≤ 2)] :
        (0 : ℤ) ≤ 2 ^ E - 1)
    linarith
  have hej := ex_le hm (hlo j) (hhi j)
  have hel := ex_le hm (hlo l) (hhi l)
  rw [Y_def, Y_def] at hdiv ⊢
  rcases lt_trichotomy (ex δ m k h₀ j) (ex δ m k h₀ l) with h | h | h
  · obtain ⟨t, ht⟩ : ∃ t, ex δ m k h₀ l = ex δ m k h₀ j + t :=
      ⟨_, (Nat.add_sub_cancel' h.le).symm⟩
    rw [ht] at hdiv ⊢
    exact pure_bound_d (hodd j) (by omega) (by omega) hdo hq hdiv
  · rw [h, sub_self, mul_zero, abs_zero]
    exact mul_nonneg hq0 (abs_nonneg _)
  · obtain ⟨t, ht⟩ : ∃ t, ex δ m k h₀ j = ex δ m k h₀ l + t :=
      ⟨_, (Nat.add_sub_cancel' h.le).symm⟩
    rw [ht] at hdiv ⊢
    rw [abs_sub_comm (2 ^ (ex δ m k h₀ l + t) * x j), show
      c * ((2 : ℤ) ^ (ex δ m k h₀ l + t) - 2 ^ ex δ m k h₀ l) =
        -(c * (2 ^ ex δ m k h₀ l - 2 ^ (ex δ m k h₀ l + t))) by ring, abs_neg]
    exact pure_bound_d (hodd l) (by omega) (by omega) hdo hq ((dvd_sub_comm).mp hdiv)

/-- One step does not reverse the order of two `Y` of equal rank whose difference is
divisible by `d`. -/
theorem step_le_d (hm : 0 < m) (hodd : ∀ j, Odd (x j))
    (hstep : ∀ j, 2 ^ δ j * x (j + 1) = q * x j + c) (hlo : ∀ i, h₀ ≤ ht δ m k i)
    (hhi : ∀ i, ht δ m k i < h₀ + ((E : ℤ) + 1) * m) (hdo : Odd (d : ℤ))
    (hq : |c| * (2 ^ E - 1) ≤ q * d)
    {j l : ℕ} (hd : (m : ℤ) ∣ ht δ m k j - ht δ m k l)
    (hdiv : (d : ℤ) ∣ Y x δ m k h₀ j - Y x δ m k h₀ l)
    (hlt : Y x δ m k h₀ j < Y x δ m k h₀ l) :
    Y x δ m k h₀ (j + 1) ≤ Y x δ m k h₀ (l + 1) := by
  have hs := sign_identity hm hstep hlo hd
  have hb := excess_bound_d hm hodd hlo hhi hdo hq hdiv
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

/-- The strict version: ties are excluded by the least period. -/
theorem step_lt_d (hm : 0 < m) (hodd : ∀ j, Odd (x j))
    (hstep : ∀ j, 2 ^ δ j * x (j + 1) = q * x j + c) (hlo : ∀ i, h₀ ≤ ht δ m k i)
    (hhi : ∀ i, ht δ m k i < h₀ + ((E : ℤ) + 1) * m) (hdo : Odd (d : ℤ))
    (hq : |c| * (2 ^ E - 1) ≤ q * d)
    (hM : 0 < M) (hper : ∀ j, x (j + M) = x j) (hinj : ∀ i < M, ∀ j < M, x i = x j → i = j)
    (hmk : m * sumTo δ M = M * k)
    {j l : ℕ} (hd : (m : ℤ) ∣ ht δ m k j - ht δ m k l)
    (hdiv : (d : ℤ) ∣ Y x δ m k h₀ j - Y x δ m k h₀ l)
    (hlt : Y x δ m k h₀ j < Y x δ m k h₀ l) :
    Y x δ m k h₀ (j + 1) < Y x δ m k h₀ (l + 1) := by
  rcases (step_le_d hm hodd hstep hlo hhi hdo hq hd hdiv hlt).lt_or_eq with h | h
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

/-- **Order theorem, rational form.** Let `d` be odd with `d ∣ c` and `|c| (2^E - 1) ≤ q d`.
If `d ∣ q^{r m} - 2^{r k}`, then `M ∣ r m`. (`d = 1` is `CycleOrderTheorem.period_dvd`.) -/
theorem period_dvd_mul (hm : 0 < m) (hodd : ∀ j, Odd (x j))
    (hstep : ∀ j, 2 ^ δ j * x (j + 1) = q * x j + c) (hlo : ∀ i, h₀ ≤ ht δ m k i)
    (hhi : ∀ i, ht δ m k i < h₀ + ((E : ℤ) + 1) * m) (hdo : Odd (d : ℤ)) (hdc : (d : ℤ) ∣ c)
    (hq : |c| * (2 ^ E - 1) ≤ q * d)
    (hM : 0 < M) (hper : ∀ j, x (j + M) = x j) (hinj : ∀ i < M, ∀ j < M, x i = x j → i = j)
    (hmk : m * sumTo δ M = M * k) {r : ℕ} (hr : (d : ℤ) ∣ q ^ (r * m) - 2 ^ (r * k)) :
    M ∣ r * m := by
  by_contra hnd
  set s := r * m with hs
  have hδ := delta_period hodd hstep hper
  have hcong : ∀ j, (d : ℤ) ∣ Y x δ m k h₀ (j + s) - Y x δ m k h₀ j :=
    Y_modEq hm hstep hlo hdo hdc hr
  have fwd : ∀ j, Y x δ m k h₀ j < Y x δ m k h₀ (j + s) →
      Y x δ m k h₀ (j + 1) < Y x δ m k h₀ (j + 1 + s) := by
    intro j h
    have := step_lt_d hm hodd hstep hlo hhi hdo hq hM hper hinj hmk (rank_mul j r)
      ((dvd_sub_comm).mp (hcong j)) h
    rwa [show j + s + 1 = j + 1 + s by omega] at this
  have bwd : ∀ j, Y x δ m k h₀ (j + s) < Y x δ m k h₀ j →
      Y x δ m k h₀ (j + 1 + s) < Y x δ m k h₀ (j + 1) := by
    intro j h
    have := step_lt_d hm hodd hstep hlo hhi hdo hq hM hper hinj hmk
      ((dvd_sub_comm).mp (rank_mul j r)) (hcong j) h
    rwa [show j + s + 1 = j + 1 + s by omega] at this
  have hYM : Y x δ m k h₀ (s * M) = Y x δ m k h₀ 0 := by
    have := Y_add_mul (h₀ := h₀) hδ hmk hper 0 s
    rwa [Nat.zero_add, Nat.mul_comm] at this
  have hne : Y x δ m k h₀ s ≠ Y x δ m k h₀ 0 := by
    intro h
    rw [Y_def, Y_def] at h
    have h1 := mod_eq_of_x_eq hM hper hinj (two_pow_mul_odd_inj (hodd _) (hodd _) h).2
    rw [Nat.zero_mod] at h1
    exact hnd (Nat.dvd_of_mod_eq_zero h1)
  rcases lt_or_gt_of_ne hne with h | h
  · have all : ∀ n, Y x δ m k h₀ (n + s) < Y x δ m k h₀ n := by
      intro n
      induction n with
      | zero => rwa [Nat.zero_add]
      | succ n ih => exact bwd n ih
    have chain : ∀ t, Y x δ m k h₀ (s * (t + 1)) < Y x δ m k h₀ 0 := by
      intro t
      induction t with
      | zero => rwa [Nat.zero_add, Nat.mul_one]
      | succ t ih =>
        have := all (s * (t + 1))
        rw [show s * (t + 1) + s = s * (t + 1 + 1) by ring] at this
        exact this.trans ih
    have := chain (M - 1)
    rw [Nat.sub_add_cancel hM, hYM] at this
    exact lt_irrefl _ this
  · have all : ∀ n, Y x δ m k h₀ n < Y x δ m k h₀ (n + s) := by
      intro n
      induction n with
      | zero => rwa [Nat.zero_add]
      | succ n ih => exact fwd n ih
    have chain : ∀ t, Y x δ m k h₀ 0 < Y x δ m k h₀ (s * (t + 1)) := by
      intro t
      induction t with
      | zero => rwa [Nat.zero_add, Nat.mul_one]
      | succ t ih =>
        have := all (s * (t + 1))
        rw [show s * (t + 1) + s = s * (t + 1 + 1) by ring] at this
        exact ih.trans this
    have := chain (M - 1)
    rw [Nat.sub_add_cancel hM, hYM] at this
    exact lt_irrefl _ this

/-- **`gcd(K, M)` divides every `r` with `q^{r m} ≡ 2^{r k} (mod d)`**, where `m = M / g`,
`k = K / g`, `g = gcd(K, M)`, under the span hypothesis of
`CycleOrderTheorem.coprime_of_excess` and `|c| (2^E - 1) ≤ q d`. -/
theorem gcd_dvd_of_pow_dvd (hodd : ∀ j, Odd (x j))
    (hstep : ∀ j, 2 ^ δ j * x (j + 1) = q * x j + c) (hdo : Odd (d : ℤ)) (hdc : (d : ℤ) ∣ c)
    (hq : |c| * (2 ^ E - 1) ≤ q * d)
    (hM : 0 < M) (hper : ∀ j, x (j + M) = x j) (hinj : ∀ i < M, ∀ j < M, x i = x j → i = j)
    (hspan : ∀ i < M, ∀ j < M,
      ht δ M (sumTo δ M) j < ht δ M (sumTo δ M) i + ((E : ℤ) + 1) * M) {r : ℕ}
    (hr : (d : ℤ) ∣ q ^ (r * (M / Nat.gcd (sumTo δ M) M)) -
      2 ^ (r * (sumTo δ M / Nat.gcd (sumTo δ M) M))) :
    Nat.gcd (sumTo δ M) M ∣ r := by
  obtain ⟨M', hM'⟩ := Nat.gcd_dvd_right (sumTo δ M) M
  obtain ⟨K', hK'⟩ := Nat.gcd_dvd_left (sumTo δ M) M
  set g := Nat.gcd (sumTo δ M) M with hg_def
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hM
  have hM'pos : 0 < M' := by
    rcases Nat.eq_zero_or_pos M' with h | h
    · rw [h, Nat.mul_zero] at hM'; omega
    · exact h
  have hMd : M / g = M' := by rw [hM', Nat.mul_div_cancel_left _ hg]
  have hKd : sumTo δ M / g = K' := by rw [hK', Nat.mul_div_cancel_left _ hg]
  rw [hMd, hKd] at hr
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
    have h2 : (g : ℤ) * ht δ M' K' (j % M) <
        (g : ℤ) * (ht δ M' K' i0 + ((E : ℤ) + 1) * M') := by
      linarith
    exact lt_of_mul_lt_mul_left h2 hgz
  have hdvd := period_dvd_mul hM'pos hodd hstep hlo hhi hdo hdc hq hM hper hinj hmk hr
  rw [hM'] at hdvd
  exact Nat.dvd_of_mul_dvd_mul_right hM'pos hdvd

/-- For a primitive cycle (`x 0` prime to `d`), `q^M ≡ 2^K (mod d)`. -/
theorem pow_dvd_of_coprime (hstep : ∀ j, 2 ^ δ j * x (j + 1) = q * x j + c)
    (hdc : (d : ℤ) ∣ c) (hper : ∀ j, x (j + M) = x j) (hcop : IsCoprime (d : ℤ) (x 0)) :
    (d : ℤ) ∣ q ^ M - 2 ^ sumTo δ M := by
  have A := iter_modEq hstep hdc 0 M
  rw [Nat.zero_add, cum_zero, pow_zero, one_mul, show x M = x 0 by simpa using hper 0] at A
  have hD : (d : ℤ) ∣ (q ^ M - 2 ^ sumTo δ M) * x 0 := by
    rw [sub_mul]; exact Int.modEq_iff_dvd.mp A
  exact hcop.dvd_of_dvd_mul_right hD

/-- **`g` is the order** (elementary form): for a primitive cycle,
`g ∣ r ↔ d ∣ q^{r M/g} - 2^{r K/g}`. -/
theorem gcd_dvd_iff (hodd : ∀ j, Odd (x j))
    (hstep : ∀ j, 2 ^ δ j * x (j + 1) = q * x j + c) (hdo : Odd (d : ℤ)) (hdc : (d : ℤ) ∣ c)
    (hq : |c| * (2 ^ E - 1) ≤ q * d)
    (hM : 0 < M) (hper : ∀ j, x (j + M) = x j) (hinj : ∀ i < M, ∀ j < M, x i = x j → i = j)
    (hspan : ∀ i < M, ∀ j < M,
      ht δ M (sumTo δ M) j < ht δ M (sumTo δ M) i + ((E : ℤ) + 1) * M)
    (hcop : IsCoprime (d : ℤ) (x 0)) (r : ℕ) :
    Nat.gcd (sumTo δ M) M ∣ r ↔ (d : ℤ) ∣ q ^ (r * (M / Nat.gcd (sumTo δ M) M)) -
      2 ^ (r * (sumTo δ M / Nat.gcd (sumTo δ M) M)) := by
  constructor
  · rintro ⟨t, rfl⟩
    set g := Nat.gcd (sumTo δ M) M
    have e1 : g * t * (M / g) = M * t := by
      rw [Nat.mul_comm g t, Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),
        Nat.mul_comm]
    have e2 : g * t * (sumTo δ M / g) = sumTo δ M * t := by
      rw [Nat.mul_comm g t, Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
        Nat.mul_comm]
    rw [e1, e2, pow_mul, pow_mul]
    exact (pow_dvd_of_coprime hstep hdc hper hcop).trans (sub_dvd_pow_sub_pow _ _ t)
  · exact gcd_dvd_of_pow_dvd hodd hstep hdo hdc hq hM hper hinj hspan

/-- **`g = ord_d(q^{M/g} 2^{-K/g})`** in `ZMod d`: rStation 259, Theorem 1.1, rational case
(`d = |c|`). -/
theorem orderOf_eq (hodd : ∀ j, Odd (x j))
    (hstep : ∀ j, 2 ^ δ j * x (j + 1) = q * x j + c) (hdo : Odd (d : ℤ)) (hdc : (d : ℤ) ∣ c)
    (hq : |c| * (2 ^ E - 1) ≤ q * d)
    (hM : 0 < M) (hper : ∀ j, x (j + M) = x j) (hinj : ∀ i < M, ∀ j < M, x i = x j → i = j)
    (hspan : ∀ i < M, ∀ j < M,
      ht δ M (sumTo δ M) j < ht δ M (sumTo δ M) i + ((E : ℤ) + 1) * M)
    (hcop : IsCoprime (d : ℤ) (x 0)) :
    orderOf ((q : ZMod d) ^ (M / Nat.gcd (sumTo δ M) M) *
      ((2 : ZMod d)⁻¹) ^ (sumTo δ M / Nat.gcd (sumTo δ M) M)) = Nat.gcd (sumTo δ M) M := by
  set g := Nat.gcd (sumTo δ M) M
  set a := M / g
  set b := sumTo δ M / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hM
  have h2 : (2 : ZMod d) * (2 : ZMod d)⁻¹ = 1 := by
    have hc2 : Nat.Coprime 2 d := by
      have hn : Odd d := (Int.odd_natCast d).mp hdo
      exact Nat.coprime_two_left.mpr hn
    have := ZMod.coe_mul_inv_eq_one 2 hc2
    exact_mod_cast this
  have key : ∀ n : ℕ, ((q : ZMod d) ^ a * ((2 : ZMod d)⁻¹) ^ b) ^ n = 1 ↔
      (d : ℤ) ∣ q ^ (n * a) - 2 ^ (n * b) := by
    intro n
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_pow,
      Int.cast_ofNat, sub_eq_zero, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm a n,
      Nat.mul_comm b n]
    constructor
    · intro h
      calc (q : ZMod d) ^ (n * a) = (q : ZMod d) ^ (n * a) * ((2 : ZMod d)⁻¹ * 2) ^ (n * b) := by
            rw [mul_comm (2 : ZMod d)⁻¹, h2, one_pow, mul_one]
        _ = ((q : ZMod d) ^ (n * a) * (2 : ZMod d)⁻¹ ^ (n * b)) * 2 ^ (n * b) := by
            rw [mul_pow]; ring
        _ = 2 ^ (n * b) := by rw [h, one_mul]
    · intro h
      rw [h, ← mul_pow, h2, one_pow]
  rw [orderOf_eq_iff hg]
  refine ⟨(key g).mpr ((gcd_dvd_iff hodd hstep hdo hdc hq hM hper hinj hspan hcop g).mp
    dvd_rfl), ?_⟩
  intro n hn hn0 h
  have := (gcd_dvd_iff hodd hstep hdo hdc hq hM hper hinj hspan hcop n).mpr ((key n).mp h)
  exact absurd (Nat.le_of_dvd hn0 this) (by omega)

end Cycle2

/-- **Control, positive side.** The `3x + 7` cycle `(11, 5)`, where the integer hypothesis
`|c| (2^E - 1) ≤ q` fails (`CycleOrderTheorem.seven_control`), meets the rational hypothesis
with `d = 7`: `7 (2^1 - 1) ≤ 3 · 7`. So `g = gcd(4, 2) = 2` divides every `r` with
`7 ∣ 3^r - 4^r`, and `r = 2` is such an `r` (`ord_7(3 · 2^{-2}) = ord_7(6) = 2`). -/
theorem seven_rational (d : ℕ → ℕ) (hd : ∀ j, d j = if j % 2 = 0 then 3 else 1) :
    (∀ r : ℕ, (7 : ℤ) ∣ 3 ^ (r * 1) - 2 ^ (r * 2) → 2 ∣ r * 1) ∧
      (7 : ℤ) ∣ 3 ^ (2 * 1) - 2 ^ (2 * 2) ∧ Nat.gcd (sumTo d 2) 2 = 2 := by
  obtain ⟨hodd, hstep, hper, hinj, hmk, hht, -, -⟩ := seven_control d hd
  have hc2 : sumTo d 2 = 4 := by
    rw [cum_succ, cum_succ, cum_zero, hd, hd]; norm_num
  refine ⟨?_, by norm_num, by rw [hc2]; rfl⟩
  intro r hr
  exact period_dvd_mul (h₀ := 0) (E := 1) (d := 7) (by norm_num) hodd hstep
    (fun i => (hht i).1) (fun i => (hht i).2) ⟨3, by norm_num⟩ (by norm_num) (by norm_num)
    (by norm_num) hper hinj hmk (by push_cast; exact hr)

#print axioms iter_modEq
#print axioms clock_mul
#print axioms Y_modEq
#print axioms pure_bound_d
#print axioms excess_bound_d
#print axioms step_lt_d
#print axioms period_dvd_mul
#print axioms gcd_dvd_of_pow_dvd
#print axioms pow_dvd_of_coprime
#print axioms gcd_dvd_iff
#print axioms orderOf_eq
#print axioms seven_rational

end CycleOrderRational
