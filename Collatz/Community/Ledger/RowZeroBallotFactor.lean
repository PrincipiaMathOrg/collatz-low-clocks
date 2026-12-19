import Mathlib
import Collatz.Community.Ledger.RowZeroBallotLeBand
import Collatz.Community.Ledger.RowZeroLongCertificate
import Collatz.Community.Ledger.RegistryRowZeroPhysicalMultiplicity
import Collatz.Community.Ledger.RowZeroShortEightfold

/-!
# Explicit factor comparison `43 * M L ≤ 20 * (rowZeroBand L).card` (and `2 * M L ≤ (rowZeroBand L).card`)

For every `L ≥ 13` (in particular every `L > 3000`), proves the explicit factor bounds
- `fortythree_M_le_twenty_rowZero`: `43 * M L ≤ 20 * (rowZeroBand L).card` (`c = 2.15`)
- `two_M_le_rowZero`: `2 * M L ≤ (rowZeroBand L).card` (`c = 2`, the unique sharpest possible
  integer constant since exact DP gives `|rowZeroBand L| / M L ≈ 2.8075 < 3` at `L = 3159`)
- `band_misses_tail_sharp`: sharpens `RowZeroShortEightfold.band_misses_tail` from `13.5005%`
  to `< 6.28%` (`430000 * #miss ≤ 27001 * (rowZeroBand L).card`) for `L > 3000`.

Proof architecture (zero analytic density/Stirling estimates needed; works for all `L ≥ 13`):
1. **Exact Harmonic Ballot Ratio (`harmonic_ratio`):** With `r = log₂ 3` and
   `Φ(h) = (r - 1) * (h + r) / h`, the Pascal ballot recurrence satisfies the exact identity
   `Φ(h) + 1 = Φ(h - 1) * (1 + 1 / Φ(h - r))` in the interior and `Φ(h) + 1 ≤ Φ(h - 1)` on the
   boundary `1 < h ≤ r`. Induction from `n = 7` proves `tally n k ≤ Φ(r*(k-1) - n) * tally n (k-1)`
   for every `n ≥ 7` and `2^n < 3^(k - 1)`.
2. **Four-step binomial expansion (`M_le_weighted`):** Iterating `tally (n+1) k ≤ tally n k + tally n (k-1)`
   four times expresses `M L` at length `m = L - 6` with weights `(1, 5, 11, 15, 16)`.
3. **Rigid AP-min mod-256 certificate (`ap_hits_ge`):** At length `m = L - 6`, each live prefix word
   with `k` ones yields `28 = ⌊256/9⌋` consecutive physical lifts (`source_lifts`, `g = 6`), whose
   next 8 shortcut parity bits follow the rigid 28-term arithmetic progression
   `j ↦ (top + 9 * 3^k * j) mod 256` (only 64 possible steps `9 * 3^k mod 256`). Evaluating the
   exact minimum number of `TailOK w v 1`-certified hits across all 64 steps and 256 starts via a
   cyclic sliding window (`decide +kernel`) gives guaranteed weights `(2, 9, 15, 22, 27, 28)` for
   `k = kt - 5, ..., kt, ...`.
4. **Backward telescope:** Combining (1), (2), and (3) with `84/53 < r < 65/41` closes
   `43 * M L ≤ 20 * (rowZeroBand L).card` in a few lines of `linarith`.
-/

namespace CollatzConjecture.RowZeroBallotFactor

open Function Finset FullHorizonOccupancy RegistryPhysicalWords ParityCylinder
  RegistryRowZeroWordCount RowZeroBallotConvolution RowZeroLongCertificate
  RegistryRowZeroLiftLiveness RegistryRowZeroLiveLiftCount

private abbrev tally := ballotCount gM

/-! ## Section 1: Exact Harmonic Ballot Ratio -/

noncomputable def rLog : ℝ := Real.log 3 / Real.log 2

private theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem pow_nat_lt_log {a b m n : ℕ} (ha : 0 < a) (h : a ^ m < b ^ n) :
    (m : ℝ) * Real.log (a : ℝ) < (n : ℝ) * Real.log (b : ℝ) := by
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hR : ((a ^ m : ℕ) : ℝ) < ((b ^ n : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_pow, Nat.cast_pow] at hR
  have hlog := Real.log_lt_log (pow_pos ha' m) hR
  rwa [Real.log_pow, Real.log_pow] at hlog

theorem rLog_bounds : (84 / 53 : ℝ) < rLog ∧ rLog < 65 / 41 := by
  have hl2 := log2_pos
  constructor
  · unfold rLog
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 53) hl2]
    have hlog := pow_nat_lt_log (a := 2) (b := 3) (m := 84) (n := 53) (by decide) (by decide +kernel)
    norm_num at hlog
    linarith
  · unfold rLog
    rw [div_lt_div_iff₀ hl2 (by norm_num : (0 : ℝ) < 41)]
    have hlog := pow_nat_lt_log (a := 3) (b := 2) (m := 41) (n := 65) (by decide) (by decide +kernel)
    norm_num at hlog
    linarith

private theorem rLog_gt_one : 1 < rLog := by linarith [rLog_bounds.1]

private theorem pow_lt_iff_rLog {n k : ℕ} :
    (2 : ℕ) ^ n < 3 ^ k ↔ (n : ℝ) < rLog * k := by
  have hl2 := log2_pos
  have hcast : ((2 : ℕ) ^ n < 3 ^ k) ↔ ((2 : ℝ) ^ n < (3 : ℝ) ^ k) := by
    exact_mod_cast Iff.rfl
  rw [hcast, ← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  unfold rLog
  rw [div_mul_eq_mul_div, lt_div_iff₀ hl2]
  constructor <;> intro h <;> linarith

private theorem pow_le_iff_rLog {n k : ℕ} :
    (2 : ℕ) ^ n ≤ 3 ^ k ↔ (n : ℝ) ≤ rLog * k := by
  have hl2 := log2_pos
  have hcast : ((2 : ℕ) ^ n ≤ 3 ^ k) ↔ ((2 : ℝ) ^ n ≤ (3 : ℝ) ^ k) := by
    exact_mod_cast Iff.rfl
  rw [hcast, ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  unfold rLog
  rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
  constructor <;> intro h <;> linarith

noncomputable def phi (h : ℝ) : ℝ := (rLog - 1) * (h + rLog) / h

private theorem phi_pos {h : ℝ} (hh : 0 < h) : 0 < phi h := by
  unfold phi
  have hr := rLog_gt_one
  positivity

private theorem phi_anti {h₁ h₂ : ℝ} (h1 : 0 < h₁) (hle : h₁ ≤ h₂) :
    phi h₂ ≤ phi h₁ := by
  have h2 : 0 < h₂ := h1.trans_le hle
  have hr : 0 < rLog - 1 := by linarith [rLog_gt_one]
  have hrp : 0 < rLog := by linarith [rLog_gt_one]
  unfold phi
  rw [div_le_div_iff₀ h2 h1]
  have hdiff :
      (rLog - 1) * (h₁ + rLog) * h₂ - (rLog - 1) * (h₂ + rLog) * h₁ =
        (rLog - 1) * rLog * (h₂ - h₁) := by ring
  have hnn : 0 ≤ (rLog - 1) * rLog * (h₂ - h₁) :=
    mul_nonneg (mul_nonneg hr.le hrp.le) (by linarith)
  linarith

private theorem tally_zero_of_lt {n k : ℕ} (h : n < k) : tally n k = 0 := by
  induction n generalizing k with
  | zero => simp [tally, ballotCount, show k ≠ 0 by omega]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have a : tally n (k + 1) = 0 := ih (by omega)
      have b : tally n k = 0 := ih (by omega)
      change (if gM (n + 1) (k + 1) then tally n (k + 1) + tally n k else 0) = 0
      simp [a, b]

private theorem tally_seven_small :
    tally 7 5 = 1 ∧ tally 7 6 = 1 ∧ ∀ k : Fin 8, k.val ≠ 5 → k.val ≠ 6 → tally 7 k.val = 0 := by
  decide

private theorem tally_seven_zero {k : ℕ} (h5 : k ≠ 5) (h6 : k ≠ 6) : tally 7 k = 0 := by
  by_cases hlt : k < 8
  · exact tally_seven_small.2.2 ⟨k, hlt⟩ h5 h6
  · exact tally_zero_of_lt (by omega)

private theorem gM_of_gt {n k : ℕ} (hn : 7 ≤ n) (hlt : 2 ^ n < 3 ^ k) : gM n k = true := by
  change decide (2 ^ n < 3 ^ k ∧ (n ≤ 6 → k = n - if 4 ≤ n then 1 else 0)) = true
  exact decide_eq_true ⟨hlt, fun h => by omega⟩

/-- **Exact harmonic ballot ratio.** For every `n ≥ 7` and every `k` with `2^n < 3^(k - 1)`,
`tally n k ≤ Φ(r*(k-1) - n) * tally n (k - 1)`. -/
theorem harmonic_ratio (n : ℕ) (hn : 7 ≤ n) :
    ∀ k : ℕ, 2 ^ n < 3 ^ (k - 1) →
      (tally n k : ℝ) ≤ phi (rLog * ((k - 1 : ℕ) : ℝ) - n) * (tally n (k - 1) : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro k hk
    have hk6 : 6 ≤ k := by
      by_contra! h
      have : 3 ^ (k - 1) ≤ 3 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at this hk
      omega
    have hh : 0 < rLog * ((k - 1 : ℕ) : ℝ) - (7 : ℕ) := by
      have := pow_lt_iff_rLog.mp hk
      linarith
    by_cases h6 : k = 6
    · subst h6
      have hh5 : 0 < rLog * 5 - 7 := by norm_num at hh; linarith
      rw [tally_seven_small.2.1, show (6 : ℕ) - 1 = 5 by omega, tally_seven_small.1]
      push_cast
      unfold phi
      rw [mul_one, le_div_iff₀ hh5, one_mul]
      have hsq : 0 ≤ (rLog - 3 / 2) ^ 2 := sq_nonneg _
      nlinarith
    · rw [tally_seven_zero (by omega) h6]
      push_cast
      exact mul_nonneg (phi_pos hh).le (Nat.cast_nonneg _)
  | succ n hn ih =>
    intro k hk
    have hk7 : 7 ≤ k := by
      by_contra! h
      have h1 : (2 : ℕ) ^ 8 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 3 ^ (k - 1) ≤ 3 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at h1 h2
      omega
    have hk_prev : 2 ^ n < 3 ^ (k - 1) :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ n + 1)).trans_lt hk
    have hk_top : 2 ^ (n + 1) < 3 ^ k :=
      hk.trans_le (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : k - 1 ≤ k))
    have hgk : gM (n + 1) k = true := gM_of_gt (by omega) hk_top
    have hgk1 : gM (n + 1) (k - 1) = true := gM_of_gt (by omega) hk
    have hrec1 : tally (n + 1) k = tally n k + tally n (k - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      change (if gM (n + 1) (j + 1) then tally n (j + 1) + tally n j else 0) = _
      simp only [hgk, ↓reduceIte, Nat.add_sub_cancel]
    have hrec2 : tally (n + 1) (k - 1) = tally n (k - 1) + tally n (k - 2) := by
      obtain ⟨j, hj⟩ : ∃ j, k - 1 = j + 1 := ⟨k - 2, by omega⟩
      have hsub : k - 2 = j := by omega
      rw [hj, hsub]
      rw [hj] at hgk1
      change (if gM (n + 1) (j + 1) then tally n (j + 1) + tally n j else 0) = _
      simp only [hgk1, ↓reduceIte]
    set h : ℝ := rLog * ((k - 1 : ℕ) : ℝ) - (n : ℝ)
    have hh1 : 1 < h := by
      have := pow_lt_iff_rLog.mp hk
      push_cast at this
      dsimp [h]; linarith
    have hh0 : 0 < h := by linarith
    have hh' : 0 < h - 1 := by linarith
    have hheq : rLog * ((k - 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = h - 1 := by
      push_cast; dsimp [h]; ring
    rw [hheq]
    have hstep1 : (tally (n + 1) k : ℝ) ≤ (phi h + 1) * (tally n (k - 1) : ℝ) := by
      have hih := ih k hk_prev
      rw [hrec1, Nat.cast_add]
      linarith
    have hr := rLog_gt_one
    by_cases h2 : 2 ^ n < 3 ^ (k - 2)
    · have hhr : 0 < h - rLog := by
        have := pow_lt_iff_rLog.mp h2
        have hc : ((k - 2 : ℕ) : ℝ) + 1 = ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k - 2 + 1 = k - 1)
        have hmul : rLog * ((k - 2 : ℕ) : ℝ) + rLog = rLog * ((k - 1 : ℕ) : ℝ) := by
          rw [← hc]; ring
        dsimp [h]; linarith
      have hih2 : (tally n (k - 1) : ℝ) ≤ phi (h - rLog) * (tally n (k - 2) : ℝ) := by
        have := ih (k - 1) (by simpa only [show k - 1 - 1 = k - 2 by omega] using h2)
        rw [show k - 1 - 1 = k - 2 by omega] at this
        have heq : rLog * ((k - 2 : ℕ) : ℝ) - (n : ℝ) = h - rLog := by
          have h1' : ((k - 2 : ℕ) : ℝ) + 1 = ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : k - 2 + 1 = k - 1)
          have hmul : rLog * ((k - 2 : ℕ) : ℝ) + rLog = rLog * ((k - 1 : ℕ) : ℝ) := by
            rw [← h1']; ring
          dsimp [h]; linarith
        rwa [heq] at this
      have hpp : 0 < phi (h - rLog) := phi_pos hhr
      have hden : (1 + 1 / phi (h - rLog)) * (tally n (k - 1) : ℝ) ≤ (tally (n + 1) (k - 1) : ℝ) := by
        rw [hrec2, Nat.cast_add, add_mul, one_mul, one_div_mul_eq_div]
        have hdiv : (tally n (k - 1) : ℝ) / phi (h - rLog) ≤ (tally n (k - 2) : ℝ) :=
          (div_le_iff₀ hpp).mpr (by linarith)
        linarith
      have hid : phi h + 1 = phi (h - 1) * (1 + 1 / phi (h - rLog)) := by
        unfold phi
        have h1ne : h ≠ 0 := hh0.ne'
        have h2ne : h - 1 ≠ 0 := hh'.ne'
        have h3ne : h - rLog ≠ 0 := hhr.ne'
        have h4ne : rLog - 1 ≠ 0 := by linarith
        field_simp
        ring
      calc
        (tally (n + 1) k : ℝ) ≤ (phi h + 1) * (tally n (k - 1) : ℝ) := hstep1
        _ = phi (h - 1) * ((1 + 1 / phi (h - rLog)) * (tally n (k - 1) : ℝ)) := by rw [hid]; ring
        _ ≤ phi (h - 1) * (tally (n + 1) (k - 1) : ℝ) :=
          mul_le_mul_of_nonneg_left hden (phi_pos hh').le
    · have hle : h ≤ rLog := by
        have hle' : rLog * ((k - 2 : ℕ) : ℝ) ≤ (n : ℝ) :=
          not_lt.mp (fun hlt => h2 (pow_lt_iff_rLog.mpr hlt))
        have hc : ((k - 2 : ℕ) : ℝ) + 1 = ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k - 2 + 1 = k - 1)
        have hmul : rLog * ((k - 2 : ℕ) : ℝ) + rLog = rLog * ((k - 1 : ℕ) : ℝ) := by
          rw [← hc]; ring
        dsimp [h]; linarith
      have hcmp : phi h + 1 ≤ phi (h - 1) := by
        unfold phi
        have hdiff :
            (rLog - 1) * (h - 1 + rLog) / (h - 1) - ((rLog - 1) * (h + rLog) / h + 1) =
              (h + rLog - 1) * (rLog - h) / (h * (h - 1)) := by
          have h1ne : h ≠ 0 := hh0.ne'
          have h2ne : h - 1 ≠ 0 := hh'.ne'
          field_simp
          ring
        have hnn : 0 ≤ (h + rLog - 1) * (rLog - h) / (h * (h - 1)) := by
          apply div_nonneg
          · exact mul_nonneg (by linarith) (by linarith)
          · exact mul_nonneg hh0.le hh'.le
        linarith
      have hmono : (tally n (k - 1) : ℝ) ≤ (tally (n + 1) (k - 1) : ℝ) := by
        rw [hrec2, Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) (tally n (k - 2))]
      calc
        (tally (n + 1) k : ℝ) ≤ (phi h + 1) * (tally n (k - 1) : ℝ) := hstep1
        _ ≤ phi (h - 1) * (tally n (k - 1) : ℝ) :=
          mul_le_mul_of_nonneg_right hcmp (Nat.cast_nonneg _)
        _ ≤ phi (h - 1) * (tally (n + 1) (k - 1) : ℝ) :=
          mul_le_mul_of_nonneg_left hmono (phi_pos hh').le

/-- Geometric tail bound from `harmonic_ratio` via a 5-line telescope. -/
private theorem tail_sum_le {n k0 : ℕ} {q : ℝ} (hn : 7 ≤ n) (hq0 : 0 ≤ q)
    (hstep : ∀ k, k0 ≤ k → 2 ^ n < 3 ^ k ∧ phi (rLog * (k : ℝ) - (n : ℝ)) ≤ q) (d : ℕ) :
    (1 - q) * ∑ j ∈ range d, (tally n (k0 + j) : ℝ) ≤ (tally n k0 : ℝ) := by
  cases d with
  | zero => simp [Nat.cast_nonneg]
  | succ d =>
    have hsplit : ∑ j ∈ range (d + 1), (tally n (k0 + j) : ℝ) =
        (tally n k0 : ℝ) + ∑ j ∈ range d, (tally n (k0 + 1 + j) : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [show k0 + (j + 1) = k0 + 1 + j by omega]
    have hbound : ∑ j ∈ range d, (tally n (k0 + 1 + j) : ℝ) ≤
        q * ∑ j ∈ range d, (tally n (k0 + j) : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have ⟨hlt, hphi⟩ := hstep (k0 + j) (by omega)
      have hr := harmonic_ratio n hn (k0 + 1 + j)
        (by simpa only [show k0 + 1 + j - 1 = k0 + j by omega] using hlt)
      rw [show k0 + 1 + j - 1 = k0 + j by omega] at hr
      exact hr.trans (mul_le_mul_of_nonneg_right hphi (Nat.cast_nonneg _))
    have hgrow : ∑ j ∈ range d, (tally n (k0 + j) : ℝ) ≤
        ∑ j ∈ range (d + 1), (tally n (k0 + j) : ℝ) := by
      rw [Finset.sum_range_succ]
      linarith [Nat.cast_nonneg (α := ℝ) (tally n (k0 + d))]
    nlinarith

/-! ## Section 2: Four-Step Upper Bound on `M L` -/

private theorem tally_drop (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    tally n k ≤ tally (n - 1) k + tally (n - 1) (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  change (if gM (m + 1) (j + 1) then tally m (j + 1) + tally m j else 0) ≤ tally m (j + 1) + tally m j
  split <;> simp

private theorem tally_drop4 (m k : ℕ) (hk : 4 ≤ k) :
    tally (m + 4) k ≤
      tally m k + 4 * tally m (k - 1) + 6 * tally m (k - 2) +
        4 * tally m (k - 3) + tally m (k - 4) := by
  have d4 := tally_drop (m + 4) k (by omega) (by omega)
  have d3a := tally_drop (m + 3) k (by omega) (by omega)
  have d3b := tally_drop (m + 3) (k - 1) (by omega) (by omega)
  have d2a := tally_drop (m + 2) k (by omega) (by omega)
  have d2b := tally_drop (m + 2) (k - 1) (by omega) (by omega)
  have d2c := tally_drop (m + 2) (k - 2) (by omega) (by omega)
  have d1a := tally_drop (m + 1) k (by omega) (by omega)
  have d1b := tally_drop (m + 1) (k - 1) (by omega) (by omega)
  have d1c := tally_drop (m + 1) (k - 2) (by omega) (by omega)
  have d1d := tally_drop (m + 1) (k - 3) (by omega) (by omega)
  simp only [Nat.add_sub_cancel, show m + 4 - 1 = m + 3 by omega,
    show m + 3 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega,
    show k - 1 - 1 = k - 2 by omega, show k - 2 - 1 = k - 3 by omega,
    show k - 3 - 1 = k - 4 by omega] at *
  omega

private theorem endpoint_exists (L : ℕ) : ∃ k : ℕ, 2 ^ (L + 3) ≤ 3 ^ k :=
  ⟨L + 3, Nat.pow_le_pow_left (by decide) _⟩

private def ktOf (L : ℕ) : ℕ := Nat.find (endpoint_exists L)

private theorem ktOf_iff (L k : ℕ) : 2 ^ (L + 3) ≤ 3 ^ k ↔ ktOf L ≤ k :=
  ⟨Nat.find_min' (endpoint_exists L),
   fun h => (Nat.find_spec (endpoint_exists L)).trans (Nat.pow_le_pow_right (by decide) h)⟩

private theorem ktOf_ge_eleven {L : ℕ} (hL : 13 ≤ L) : 11 ≤ ktOf L := by
  by_contra! h
  have h1 : (2 : ℕ) ^ 16 ≤ 2 ^ (L + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ (L + 3) ≤ 3 ^ (ktOf L) := (ktOf_iff L (ktOf L)).mpr le_rfl
  have h3 : 3 ^ (ktOf L) ≤ 3 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at h1 h3
  omega

private theorem sum_shift_le (f : ℕ → ℕ) (a b s : ℕ) (hs : s ≤ a) (hf : ∀ k, b < k → f k = 0) :
    ∑ k ∈ Ico a (b + 5), f (k - s) ≤
      (∑ j ∈ range s, f (a - s + j)) + ∑ k ∈ Ico a (b + 1), f k := by
  have heq : ∑ k ∈ Ico a (b + 5), f (k - s) = ∑ k ∈ Ico (a - s) (b + 5 - s), f k := by
    refine Finset.sum_bij (fun k _ => k - s) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [mem_Ico] at hk₁ hk₂; omega
    · intro k hk; rw [mem_Ico] at hk
      exact ⟨k + s, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intros; rfl
  rw [heq]
  have hzero : ∑ k ∈ Ico (a - s) (b + 5 - s), f k ≤ ∑ k ∈ Ico (a - s) (max a (b + 1)), f k := by
    rcases le_total (b + 5 - s) (max a (b + 1)) with hle | hgt
    · exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hle)
    · have hsplit : Ico (a - s) (b + 5 - s) =
          Ico (a - s) (max a (b + 1)) ∪ Ico (max a (b + 1)) (b + 5 - s) := by
        ext k; simp only [mem_Ico, mem_union]; omega
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr (fun k hk1 hk2 => by
        rw [mem_Ico] at hk1 hk2; omega))]
      have hz : ∑ k ∈ Ico (max a (b + 1)) (b + 5 - s), f k = 0 :=
        Finset.sum_eq_zero (fun k hk => hf k (by rw [mem_Ico] at hk; omega))
      omega
  refine hzero.trans ?_
  have hsplit2 : Ico (a - s) (max a (b + 1)) = Ico (a - s) a ∪ Ico a (max a (b + 1)) := by
    ext k; simp only [mem_Ico, mem_union]; omega
  rw [hsplit2, Finset.sum_union (Finset.disjoint_left.mpr (fun k hk1 hk2 => by
    rw [mem_Ico] at hk1 hk2; omega))]
  have hleft : ∑ k ∈ Ico (a - s) a, f k = ∑ j ∈ range s, f (a - s + j) := by
    refine Finset.sum_bij (fun k _ => k - (a - s)) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_Ico] at hk; rw [mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [mem_Ico] at hk₁ hk₂; omega
    · intro j hj; rw [mem_range] at hj
      exact ⟨a - s + j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [mem_Ico] at hk; congr 1; omega
  have hright : ∑ k ∈ Ico a (max a (b + 1)), f k = ∑ k ∈ Ico a (b + 1), f k := by
    rcases le_total a (b + 1) with hle | hgt
    · rw [max_eq_right hle]
    · rw [max_eq_left hgt, Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]
  rw [hleft, hright]

theorem M_le_weighted {L : ℕ} (hL : 13 ≤ L) :
    let m := L - 6
    let kt := ktOf L
    M L ≤ tally m (kt - 4) + 5 * tally m (kt - 3) + 11 * tally m (kt - 2) +
      15 * tally m (kt - 1) + 16 * ∑ k ∈ Ico kt (m + 1), tally m k := by
  dsimp only
  set m := L - 6
  set kt := ktOf L
  have hL_eq : L = (m + 4) + 2 := by dsimp [m]; omega
  have hkt11 : 11 ≤ kt := ktOf_ge_eleven hL
  have hM : M L = ∑ k ∈ Ico kt (m + 5), tally (m + 4) k := by
    rw [hL_eq, M_eq (m + 4)]
    have hfilter :
        (∑ k ∈ range (m + 4 + 1), if tM (m + 4) k = true then tally (m + 4) k else 0) =
        ∑ k ∈ (range (m + 5)).filter (fun k => kt ≤ k), tally (m + 4) k := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      have hiff : tM (m + 4) k = true ↔ kt ≤ k := by
        change decide (2 ^ (m + 4 + 5) ≤ 3 ^ k) = true ↔ ktOf L ≤ k
        rw [decide_eq_true_eq, show m + 4 + 5 = L + 3 by omega, ktOf_iff]
      by_cases h : kt ≤ k
      · simp only [h, hiff.mpr h, ↓reduceIte]
      · simp only [h, show ¬ (tM (m + 4) k = true) from fun ht => h (hiff.mp ht),
          Bool.false_eq_true, ↓reduceIte]
    rw [hfilter]
    congr 1
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hM]
  have hstep : ∑ k ∈ Ico kt (m + 5), tally (m + 4) k ≤
      (∑ k ∈ Ico kt (m + 5), tally m k) +
      4 * (∑ k ∈ Ico kt (m + 5), tally m (k - 1)) +
      6 * (∑ k ∈ Ico kt (m + 5), tally m (k - 2)) +
      4 * (∑ k ∈ Ico kt (m + 5), tally m (k - 3)) +
      (∑ k ∈ Ico kt (m + 5), tally m (k - 4)) := by
    have hsum := Finset.sum_le_sum (s := Ico kt (m + 5)) fun k hk =>
      tally_drop4 m k (by rw [mem_Ico] at hk; omega)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    exact hsum
  have h0 := sum_shift_le (tally m) kt m 0 (by omega) (fun k hk => tally_zero_of_lt hk)
  have h1 := sum_shift_le (tally m) kt m 1 (by omega) (fun k hk => tally_zero_of_lt hk)
  have h2 := sum_shift_le (tally m) kt m 2 (by omega) (fun k hk => tally_zero_of_lt hk)
  have h3 := sum_shift_le (tally m) kt m 3 (by omega) (fun k hk => tally_zero_of_lt hk)
  have h4 := sum_shift_le (tally m) kt m 4 (by omega) (fun k hk => tally_zero_of_lt hk)
  simp only [Nat.sub_zero, Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add,
    Nat.add_zero] at h0 h1 h2 h3 h4
  have e41 : kt - 4 + 1 = kt - 3 := by omega
  have e42 : kt - 4 + 2 = kt - 2 := by omega
  have e43 : kt - 4 + 3 = kt - 1 := by omega
  have e31 : kt - 3 + 1 = kt - 2 := by omega
  have e32 : kt - 3 + 2 = kt - 1 := by omega
  have e21 : kt - 2 + 1 = kt - 1 := by omega
  rw [e41, e42, e43] at h4
  rw [e31, e32] at h3
  rw [e21] at h2
  omega

/-! ## Section 3: Mod-256 Rigid AP-Min Certificate (`decide +kernel`) -/

/-- Universal slack `d_j` (`j = 1..8`) with `3^(d_j) ≤ 2^(9 - j)` for `j < 8` and `d_8 = 0`. -/
def slack8 : ℕ → ℕ
  | 1 => 5
  | 2 => 4
  | 3 => 3
  | 4 => 3
  | 5 => 2
  | 6 => 1
  | 7 => 1
  | _ => 0

private theorem slack8_pow : ∀ j : Fin 8, 3 ^ slack8 (j.val + 1) ≤ 2 ^ (8 - j.val) := by
  decide

private theorem slack8_eight : slack8 8 = 0 := rfl

/-- Fast computable shortcut odd-count up to 8 steps. -/
def fastOdd : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, z => (if z % 2 = 1 then 1 else 0) + fastOdd i (shortcutStep z)

private theorem fastOdd_eq : ∀ i z, fastOdd i z = shortcutOddCount i z
  | 0, _ => rfl
  | i + 1, z => by
    have hadd := shortcutOddCount_add 1 i z
    rw [show 1 + i = i + 1 by omega] at hadd
    rw [hadd, fastOdd, fastOdd_eq i (shortcutStep z)]
    simp only [shortcutOddCount, iterate_one]
    by_cases h : z % 2 = 1
    · have ho : ¬ Even z := by rw [Nat.even_iff]; omega
      simp [h, ho]
    · have he : Even z := by rw [Nat.even_iff]; omega
      simp [h, he]

/-- Residue `z < 256` passes the 8-step `TailOK` requirement at deficit `d = kt - k`. -/
def good256 (d z : ℕ) : Bool :=
  decide (d ≤ fastOdd 1 z + 5) &&
  decide (d ≤ fastOdd 2 z + 4) &&
  decide (d ≤ fastOdd 3 z + 3) &&
  decide (d ≤ fastOdd 4 z + 3) &&
  decide (d ≤ fastOdd 5 z + 2) &&
  decide (d ≤ fastOdd 6 z + 1) &&
  decide (d ≤ fastOdd 7 z + 1) &&
  decide (d ≤ fastOdd 8 z)

private theorem good256_iff (d z : ℕ) :
    good256 d z = true ↔ ∀ j, 1 ≤ j → j ≤ 8 → d ≤ shortcutOddCount j z + slack8 j := by
  unfold good256
  simp only [Bool.and_eq_true, decide_eq_true_eq, fastOdd_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ j hj1 hj8
    interval_cases j <;> simpa [slack8]
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact h 1 (by decide) (by decide)
    · exact h 2 (by decide) (by decide)
    · exact h 3 (by decide) (by decide)
    · exact h 4 (by decide) (by decide)
    · exact h 5 (by decide) (by decide)
    · exact h 6 (by decide) (by decide)
    · exact h 7 (by decide) (by decide)
    · simpa [slack8] using h 8 (by decide) (by decide)

def sStep (idx : ℕ) : ℕ := (9 * 3 ^ idx) % 256

private theorem sStep_mod (k : ℕ) : (9 * 3 ^ k) % 256 = sStep (k % 64) := by
  unfold sStep
  have hper : 3 ^ 64 % 256 = 1 := by decide
  have hdiv : k = 64 * (k / 64) + k % 64 := (Nat.div_add_mod k 64).symm
  have hp1 : ((3 ^ 64) ^ (k / 64)) % 256 = 1 := by
    rw [Nat.pow_mod, hper, one_pow]; norm_num
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  rw [Nat.mul_mod 9, Nat.mul_mod ((3 ^ 64) ^ (k / 64)), hp1, Nat.one_mul, Nat.mod_mod, ← Nat.mul_mod]

private theorem sStep_coprime : ∀ idx : Fin 64, Nat.Coprime (sStep idx.val) 256 := by
  decide

def mask1 : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe
def mask2 : ℕ := 0xfffffffffffffffefffffafefffffffeffffffffffcefffefffffffffffffffe
def mask3 : ℕ := 0xfffffaf2ffceff8efffffafeffcecafefffdfafeffcefffeffcefafefacefffe
def mask4 : ℕ := 0xfeccfaf2f8ceca8efac0faf2fa0eca82feccfa82cacec28cfecc8af2faccca8e
def mask5 : ℕ := 0xcac08a82c808c080c8c08a82c800c200ca008a82c808c280c2c0828088080280

private theorem mask_eq :
    (∀ z : Fin 256, mask1.testBit z.val = good256 1 z.val) ∧
    (∀ z : Fin 256, mask2.testBit z.val = good256 2 z.val) ∧
    (∀ z : Fin 256, mask3.testBit z.val = good256 3 z.val) ∧
    (∀ z : Fin 256, mask4.testBit z.val = good256 4 z.val) ∧
    (∀ z : Fin 256, mask5.testBit z.val = good256 5 z.val) := by
  decide +kernel

def bitVal (mask S t : ℕ) : ℕ :=
  if mask.testBit ((t * S) % 256) then 1 else 0

/-- Cyclic sliding-window minimum of 28 consecutive hits along step `S` mod 256. -/
def windowLoop (mask S : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, best => best
  | fuel + 1, t, cur, best =>
    let best' := min best cur
    let cur' := cur + bitVal mask S (t + 28) - bitVal mask S t
    windowLoop mask S fuel (t + 1) cur' best'

def initSum (mask S : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j + 1, acc => initSum mask S j (acc + bitVal mask S j)

def windowMin (mask S : ℕ) : ℕ :=
  let s0 := initSum mask S 28 0
  windowLoop mask S 256 0 s0 s0

def checkTarget (mask target : ℕ) : Bool :=
  (List.range 64).all fun idx => decide (target ≤ windowMin mask (sStep idx))

private theorem initSum_spec (mask S : ℕ) :
    ∀ n acc, initSum mask S n acc = acc + ∑ j ∈ range n, bitVal mask S j
  | 0, acc => by simp [initSum]
  | n + 1, acc => by
    rw [initSum, initSum_spec mask S n, Finset.sum_range_succ]
    omega

private theorem windowLoop_spec (mask S : ℕ) :
    ∀ fuel t cur best,
      cur = ∑ j ∈ range 28, bitVal mask S (t + j) →
      ∀ u < fuel, windowLoop mask S fuel t cur best ≤ ∑ j ∈ range 28, bitVal mask S (t + u + j)
  | 0, _, _, _, _, _, hu => by omega
  | fuel + 1, t, cur, best, hcur, u, hu => by
    unfold windowLoop
    have hstep :
        cur + bitVal mask S (t + 28) - bitVal mask S t =
          ∑ j ∈ range 28, bitVal mask S (t + 1 + j) := by
      rw [hcur]
      have h1 : ∑ j ∈ range 28, bitVal mask S (t + j) =
          bitVal mask S t + ∑ j ∈ range 27, bitVal mask S (t + 1 + j) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero]
        rw [add_comm]
        congr 1
      have h2 : ∑ j ∈ range 28, bitVal mask S (t + 1 + j) =
          (∑ j ∈ range 27, bitVal mask S (t + 1 + j)) + bitVal mask S (t + 28) := by
        rw [Finset.sum_range_succ, show t + 1 + 27 = t + 28 by omega]
      omega
    cases u with
    | zero =>
      have hmono : ∀ f t c b, windowLoop mask S f t c b ≤ b := by
        intro f
        induction f with
        | zero => intro t c b; exact le_rfl
        | succ f ih =>
          intro t c b
          exact (ih _ _ _).trans (Nat.min_le_left b c)
      calc
        windowLoop mask S fuel (t + 1) _ (min best cur) ≤ min best cur := hmono _ _ _ _
        _ ≤ cur := Nat.min_le_right _ _
        _ = ∑ j ∈ range 28, bitVal mask S (t + 0 + j) := by simpa using hcur
    | succ u =>
      have hih := windowLoop_spec mask S fuel (t + 1) _ (min best cur) hstep u (by omega)
      simpa only [show t + 1 + u = t + (u + 1) by omega] using hih

private theorem windowMin_le (mask S t : ℕ) (ht : t < 256) :
    windowMin mask S ≤ ∑ j ∈ range 28, if mask.testBit (((t + j) * S) % 256) then 1 else 0 := by
  unfold windowMin
  have h0 : initSum mask S 28 0 = ∑ j ∈ range 28, bitVal mask S (0 + j) := by
    rw [initSum_spec]; simp
  have hw := windowLoop_spec mask S 256 0 (initSum mask S 28 0) (initSum mask S 28 0) h0 t ht
  refine hw.trans_eq ?_
  apply Finset.sum_congr rfl
  intro j _
  simp only [bitVal, Nat.zero_add]

private theorem exists_mul_modEq {S z0 : ℕ} (hcop : Nat.Coprime S 256) (hz : z0 < 256) :
    ∃ t < 256, (t * S) % 256 = z0 := by
  have hmul : (Nat.gcdA S 256 : ℤ) * S + (Nat.gcdB S 256 : ℤ) * 256 = 1 := by
    have := Nat.gcd_eq_gcd_ab S 256
    rw [hcop.gcd_eq_one] at this
    push_cast at this
    linarith
  let inv : ℕ := ((Nat.gcdA S 256) % 256).toNat
  have hinv_eq : (inv : ℤ) = Nat.gcdA S 256 % 256 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hinvS : (inv * S) % 256 = 1 := by
    have hmod : ((inv : ℤ) * S) % 256 = 1 := by
      rw [hinv_eq, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have : (Nat.gcdA S 256 * (S : ℤ)) = 1 - Nat.gcdB S 256 * 256 := by linarith
      rw [this]
      omega
    exact_mod_cast hmod
  refine ⟨(z0 * inv) % 256, Nat.mod_lt _ (by decide), ?_⟩
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod, hinvS,
    Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hz]

set_option maxHeartbeats 2000000 in
private theorem cert_ap_all :
    checkTarget mask1 27 = true ∧
    checkTarget mask2 22 = true ∧
    checkTarget mask3 15 = true ∧
    checkTarget mask4 9 = true ∧
    checkTarget mask5 2 = true := by
  decide +kernel

def wLift : ℕ → ℕ
  | 0 => 28
  | 1 => 27
  | 2 => 22
  | 3 => 15
  | 4 => 9
  | 5 => 2
  | _ => 0

private theorem ap_hits_of_check {d mask target : ℕ}
    (hmask : ∀ z : Fin 256, mask.testBit z.val = good256 d z.val)
    (hchk : checkTarget mask target = true) (k top : ℕ) :
    target ≤ ((Finset.range 28).filter
      (fun j => good256 d ((top + (9 * 3 ^ k) * j) % 256) = true)).card := by
  have hmem : k % 64 ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hwin : target ≤ windowMin mask (sStep (k % 64)) := by
    unfold checkTarget at hchk
    exact of_decide_eq_true (List.all_eq_true.mp hchk (k % 64) hmem)
  obtain ⟨t, ht, htS⟩ := exists_mul_modEq (sStep_coprime ⟨k % 64, Nat.mod_lt _ (by decide)⟩)
    (Nat.mod_lt top (by decide))
  have hle := hwin.trans (windowMin_le mask (sStep (k % 64)) t ht)
  rw [Finset.card_filter]
  refine hle.trans_eq ?_
  apply Finset.sum_congr rfl
  intro j _
  have hmod : ((t + j) * sStep (k % 64)) % 256 = (top + 9 * 3 ^ k * j) % 256 := by
    rw [Nat.add_mul, Nat.add_mod, htS, Nat.mul_comm j, ← sStep_mod k,
      Nat.mul_mod (9 * 3 ^ k % 256), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  rw [hmod]
  have hm := hmask ⟨(top + 9 * 3 ^ k * j) % 256, Nat.mod_lt _ (by decide)⟩
  simp only [hm]

theorem ap_hits_ge (d k top : ℕ) :
    wLift d ≤ ((Finset.range 28).filter
      (fun j => good256 d ((top + (9 * 3 ^ k) * j) % 256) = true)).card := by
  rcases d with _ | _ | _ | _ | _ | _ | d
  · have hall : (Finset.range 28).filter
        (fun j => good256 0 ((top + (9 * 3 ^ k) * j) % 256) = true) = Finset.range 28 := by
      apply Finset.filter_true_of_mem
      intro j _
      rw [good256_iff]
      intro _ _ _; omega
    rw [hall, Finset.card_range]; rfl
  · exact ap_hits_of_check mask_eq.1 cert_ap_all.1 k top
  · exact ap_hits_of_check mask_eq.2.1 cert_ap_all.2.1 k top
  · exact ap_hits_of_check mask_eq.2.2.1 cert_ap_all.2.2.1 k top
  · exact ap_hits_of_check mask_eq.2.2.2.1 cert_ap_all.2.2.2.1 k top
  · exact ap_hits_of_check mask_eq.2.2.2.2 cert_ap_all.2.2.2.2 k top
  · exact Nat.zero_le _

/-! ## Section 4: Physical Lift Lower Bound on `(rowZeroBand L).card` -/

private theorem oc_modEq_256 {j n : ℕ} (hj : j ≤ 8) :
    shortcutOddCount j n = shortcutOddCount j (n % 256) := by
  have hdvd : 2 ^ j ∣ 256 := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num]
    exact Nat.pow_dvd_pow 2 hj
  have hme : n ≡ n % 256 [MOD 2 ^ j] := (Nat.mod_modEq n 256).symm.of_dvd hdvd
  have hs := slope_eq_of_modEq hme
  rw [shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow] at hs
  exact Nat.pow_right_injective (by decide : 2 ≤ 3) hs

private theorem tailOK_of_good256 {L m k z : ℕ} {w : List Bool}
    (hLm : L = m + 6) (hwlen : w.length = m) (hwcnt : w.count true = k)
    (hpre : PrefixOK w) (hgood : good256 (ktOf L - k) (z % 256) = true) :
    TailOK w (bits 8 z) 1 := by
  have hkt : 2 ^ (m + 9) ≤ 3 ^ ktOf L := by
    rw [show m + 9 = L + 3 by omega]
    exact (ktOf_iff L (ktOf L)).mpr le_rfl
  have hg := (good256_iff _ _).mp hgood
  constructor
  · intro i hi
    rw [bits_length] at hi
    rw [hwlen, hwcnt, prefix_count hi]
    rcases Nat.eq_zero_or_pos i with rfl | hip
    · simp only [Nat.add_zero, shortcutOddCount]
      have h0 := hpre m (by omega)
      rw [show w.take m = w by exact List.take_of_length_le (by omega), hwcnt] at h0
      exact h0
    · have h1 := hg i hip hi
      rw [← oc_modEq_256 hi] at h1
      have hsl := slack8_pow ⟨i - 1, by omega⟩
      rw [show i - 1 + 1 = i by omega, show 8 - (i - 1) = 9 - i by omega] at hsl
      have hpow : 3 ^ ktOf L ≤ 3 ^ (k + shortcutOddCount i z + slack8 i) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hmul : 2 ^ (m + i) * 3 ^ slack8 i ≤ 3 ^ (k + shortcutOddCount i z) * 3 ^ slack8 i := by
        calc
          2 ^ (m + i) * 3 ^ slack8 i ≤ 2 ^ (m + i) * 2 ^ (9 - i) :=
            Nat.mul_le_mul_left _ hsl
          _ = 2 ^ (m + 9) := by rw [← pow_add, show m + i + (9 - i) = m + 9 by omega]
          _ ≤ 3 ^ ktOf L := hkt
          _ ≤ 3 ^ (k + shortcutOddCount i z + slack8 i) := hpow
          _ = 3 ^ (k + shortcutOddCount i z) * 3 ^ slack8 i := pow_add ..
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  · rw [hwlen, hwcnt, bits_length, bits_count]
    have h8 := hg 8 (by decide) le_rfl
    rw [slack8_eight, Nat.add_zero, ← oc_modEq_256 le_rfl] at h8
    exact hkt.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem physical_parent {n : ℕ} (phase : n % 576 = 39) :
    4 * ((n + 1) / 4) - 1 = n ∧ ((n + 1) / 4) % 144 = 10 := by
  have div := Nat.mod_add_div n 576
  have form : (n + 1) / 4 = 10 + 144 * (n / 576) := by omega
  exact ⟨by omega, by rw [form, Nat.add_mul_mod_self_left]⟩

private theorem parent_band {L B n : ℕ} (pair : 4 * B - 1 = n)
    (lo : 2 ^ (L + 2) - 1 ≤ n) (hi : n < 2 ^ (L + 3) - 1) : 2 ^ L ≤ B ∧ B < 2 ^ (L + 1) := by
  rw [pow_add] at lo
  rw [show L + 3 = L + 1 + 2 by omega, pow_add] at hi
  norm_num at lo hi
  omega

private theorem lift_word_ge {L m : ℕ} (hLm : L = m + 6) (hm : 6 ≤ m) {w : List Bool}
    (hwlen : w.length = m) (hfirst : w.take 6 = bits 6 39) (hpre : PrefixOK w) :
    wLift (ktOf L - w.count true) ≤ (wordBand L m w).card := by
  classical
  set k := w.count true
  obtain ⟨origin, hcand⟩ := RegistryRowZeroPhysicalLift.source_lifts hm hwlen hfirst 6
  have h28 : (2 : ℕ) ^ (6 + 2) / 9 = 28 := by decide
  rw [h28] at hcand
  let y : ℕ → ℕ := fun j => origin + j * (2 ^ m * 9)
  let B : ℕ → ℕ := fun j => (y j + 1) / 4
  let top := shortcutStep^[m] origin
  have hbits0 : bits m origin = w := by
    have h0 := (hcand 0 (by decide)).2.2.2
    simpa [y] using h0
  have hslope : shortcutSlope m origin = 3 ^ k := by
    rw [shortcutSlope_eq_three_pow, ← bits_count m origin, hbits0]
  have hstepEq : ∀ j, shortcutStep^[m] (y j) = top + (9 * 3 ^ k) * j := by
    intro j
    dsimp only [y, top]
    rw [show origin + j * (2 ^ m * 9) = origin + 2 ^ m * (9 * j) by ring,
      shortcutIterate_add_pow, hslope]
    ring
  let goodJ := (Finset.range 28).filter
    (fun j => good256 (ktOf L - k) ((top + (9 * 3 ^ k) * j) % 256) = true)
  have hhits : wLift (ktOf L - k) ≤ goodJ.card := ap_hits_ge (ktOf L - k) k top
  have hcover : goodJ.image B ⊆ wordBand L m w := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have hjlt : j < 28 := mem_range.mp (mem_filter.mp hj).1
    have hgood : good256 (ktOf L - k) ((top + (9 * 3 ^ k) * j) % 256) = true :=
      (mem_filter.mp hj).2
    obtain ⟨hlo, hhi, hprof, hword⟩ := hcand j hjlt
    rw [← hLm] at hlo hhi
    have hphys := physical_parent hprof
    have hband := parent_band hphys.1 hlo hhi
    have h154 : 154 ≤ B j := by
      have hp : (2 : ℕ) ^ 8 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      exact ((by decide : 154 ≤ (2 : ℕ) ^ 8).trans hp).trans hband.1
    have hpos : 0 < y j := by
      have hp : (2 : ℕ) ^ 2 ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at hp
      dsimp only [y]
      omega
    have hlog : (y j).log2 + 1 ≤ m + 8 + 1 := by
      have hh : (y j).log2 < L + 3 := (Nat.log2_lt hpos.ne').mpr (hhi.trans_le (Nat.sub_le _ _))
      omega
    have htail : TailOK w (bits 8 (shortcutStep^[m] (y j))) 1 := by
      rw [hstepEq j]
      exact tailOK_of_good256 hLm hwlen rfl hpre hgood
    have hlive : Live (y j) := live_of_words hpos hlog hword rfl hpre htail
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr hband, h154, hphys.2, ?_⟩, ?_⟩
    · rwa [hphys.1]
    · rwa [hphys.1]
  have hinj : Set.InjOn B ↑goodJ := by
    intro i hi j hj heq
    have hi' := (hcand i (mem_range.mp (mem_filter.mp hi).1)).2.2.1
    have hj' := (hcand j (mem_range.mp (mem_filter.mp hj).1)).2.2.1
    have hpi := (physical_parent hi').1
    have hpj := (physical_parent hj').1
    have hyeq : y i = y j := by
      dsimp only [y]
      rw [← hpi, ← hpj]
      exact congrArg (fun b => 4 * b - 1) heq
    have hmul : i * (2 ^ m * 9) = j * (2 ^ m * 9) := Nat.add_left_cancel hyeq
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul
  calc
    wLift (ktOf L - k) ≤ goodJ.card := hhits
    _ = (goodJ.image B).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (wordBand L m w).card := Finset.card_le_card hcover

private theorem pass_iff_gM (n x : ℕ) :
    prefixPass gM n x = true ↔ ∀ i, 0 < i → i ≤ n → gM i (shortcutOddCount i x) = true := by
  constructor
  · induction n with
    | zero => omega
    | succ n ih =>
      simp only [prefixPass, Bool.and_eq_true]
      rintro ⟨prior, last⟩ i ip hi
      by_cases e : i = n + 1
      · simpa [e] using last
      · exact ih prior i ip (by omega)
  · exact prefixPass_of_all gM n x

theorem weighted_le_rowZero {L : ℕ} (hL : 13 ≤ L) :
    let m := L - 6
    let kt := ktOf L
    2 * tally m (kt - 5) + 9 * tally m (kt - 4) + 15 * tally m (kt - 3) +
      22 * tally m (kt - 2) + 27 * tally m (kt - 1) +
      28 * ∑ k ∈ Ico kt (m + 1), tally m k ≤ (rowZeroBand L).card := by
  classical
  dsimp only
  set m := L - 6
  set kt := ktOf L
  have hLm : L = m + 6 := by dsimp [m]; omega
  have hm6 : 6 ≤ m := by dsimp [m]; omega
  have hkt11 : 11 ≤ kt := ktOf_ge_eleven hL
  let S := (Ico (2 ^ m) (2 ^ (m + 1))).filter (fun x => prefixPass gM m x = true)
  let W := S.image (bits m)
  have hbits_inj : Set.InjOn (bits m) ↑S := by
    intro x hx y hy e
    exact RowZeroBallotLeBand.bits_inj_shell (mem_filter.mp hx).1 (mem_filter.mp hy).1 e
  have hdisj : (W : Set (List Bool)).PairwiseDisjoint (wordBand L m) := by
    intro u _ v _ hne
    refine Finset.disjoint_left.mpr fun B hu hv => hne ?_
    exact ((mem_filter.mp hu).2).symm.trans (mem_filter.mp hv).2
  have hsub : W.biUnion (wordBand L m) ⊆ rowZeroBand L := by
    intro B hB
    obtain ⟨w, _, hwB⟩ := mem_biUnion.mp hB
    exact (mem_filter.mp hwB).1
  have hstep1 : ∑ w ∈ W, wLift (kt - w.count true) ≤ (rowZeroBand L).card := by
    calc
      ∑ w ∈ W, wLift (kt - w.count true) ≤ ∑ w ∈ W, (wordBand L m w).card := by
        apply Finset.sum_le_sum
        intro w hw
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
        have hpass := (pass_iff_gM m x).mp (mem_filter.mp hx).2
        have hsix : (bits m x).take 6 = bits 6 39 := by
          rw [take_bits hm6]
          apply RowZeroBallotLeBand.six_of_counts _ (bits_length _ _)
          intro i hi hi6
          rw [take_bits hi6, bits_count]
          have hg := hpass i hi (by omega)
          exact (of_decide_eq_true hg).2 hi6
        have hpre : PrefixOK (bits m x) := by
          intro i hi
          rw [bits_length] at hi
          rw [prefix_count hi]
          rcases Nat.eq_zero_or_pos i with rfl | hip
          · rw [pow_zero]; exact Nat.one_le_pow _ _ (by decide)
          · exact (of_decide_eq_true (hpass i hip hi)).1.le
        exact lift_word_ge hLm hm6 (bits_length m x) hsix hpre
      _ = (W.biUnion (wordBand L m)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (rowZeroBand L).card := Finset.card_le_card hsub
  have hstep2 : ∑ w ∈ W, wLift (kt - w.count true) =
      ∑ k ∈ range (m + 1), wLift (kt - k) * tally m k := by
    rw [Finset.sum_image hbits_inj]
    have heq : ∑ x ∈ S, wLift (kt - (bits m x).count true) =
        ∑ x ∈ S, ∑ k ∈ range (m + 1), if shortcutOddCount m x = k then wLift (kt - k) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [bits_count, Finset.sum_ite_eq]
      have hmem : shortcutOddCount m x ∈ range (m + 1) :=
        mem_range.mpr (Nat.lt_succ_of_le (shortcutOddCount_le m x))
      simp [hmem]
    rw [heq, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    congr 1
    have hcell := dyadic_ballot_cell gM m k
    change _ = ballotCount gM m k
    rw [← hcell]
    congr 1
    ext x
    simp only [S, mem_filter]
    tauto
  rw [hstep2] at hstep1
  refine le_trans ?_ hstep1
  -- Extract the 5 single points kt-5 .. kt-1 and the tail Ico kt (m+1) from range (m+1)
  have hpt : ∀ j, wLift (kt - j) * tally m j =
      if j ∈ range (m + 1) then wLift (kt - j) * tally m j else 0 := by
    intro j
    by_cases hj : j ∈ range (m + 1)
    · simp only [hj, ↓reduceIte]
    · have hz : tally m j = 0 := tally_zero_of_lt (by rw [mem_range] at hj; omega)
      simp only [hj, ↓reduceIte, hz, mul_zero]
  let pts : Finset ℕ := {kt - 5, kt - 4, kt - 3, kt - 2, kt - 1}
  let all := (pts.filter (· ∈ range (m + 1))) ∪ Ico kt (m + 1)
  have hall_sub : all ⊆ range (m + 1) := by
    intro k hk
    rcases mem_union.mp hk with h1 | h2
    · exact (mem_filter.mp h1).2
    · rw [mem_Ico] at h2; rw [mem_range]; omega
  have hdisj_all : Disjoint (pts.filter (· ∈ range (m + 1))) (Ico kt (m + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have hp := (mem_filter.mp hk1).1
    rw [mem_Ico] at hk2
    simp only [pts, mem_insert, mem_singleton] at hp
    omega
  have hsum_sub : ∑ k ∈ all, wLift (kt - k) * tally m k ≤
      ∑ k ∈ range (m + 1), wLift (kt - k) * tally m k :=
    Finset.sum_le_sum_of_subset hall_sub
  rw [Finset.sum_union hdisj_all] at hsum_sub
  have htail_eq : ∑ k ∈ Ico kt (m + 1), wLift (kt - k) * tally m k =
      28 * ∑ k ∈ Ico kt (m + 1), tally m k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [mem_Ico] at hk
    rw [show kt - k = 0 by omega]; rfl
  have hpts_eq : ∑ k ∈ pts.filter (· ∈ range (m + 1)), wLift (kt - k) * tally m k =
      ∑ k ∈ pts, wLift (kt - k) * tally m k := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    exact (hpt k).symm
  have hpts_eval : ∑ k ∈ pts, wLift (kt - k) * tally m k =
      2 * tally m (kt - 5) + 9 * tally m (kt - 4) + 15 * tally m (kt - 3) +
      22 * tally m (kt - 2) + 27 * tally m (kt - 1) := by
    dsimp [pts]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton]
    rw [show kt - (kt - 5) = 5 by omega, show kt - (kt - 4) = 4 by omega,
      show kt - (kt - 3) = 3 by omega, show kt - (kt - 2) = 2 by omega,
      show kt - (kt - 1) = 1 by omega]
    simp only [wLift]
    omega
  rw [htail_eq, hpts_eq, hpts_eval] at hsum_sub
  exact hsum_sub

/-! ## Section 5: Backward Telescope and Main Theorems -/

private theorem phi_bound_rat {h h0 : ℝ} (hh0 : 0 < h0) (hh : h0 ≤ h) :
    phi h ≤ ((65 / 41 : ℝ) - 1) * (h0 + 65 / 41) / h0 := by
  have h1 := phi_anti hh0 hh
  have hr := rLog_bounds.2
  have hr0 := rLog_gt_one
  refine h1.trans ?_
  unfold phi
  rw [div_le_div_iff_of_pos_right hh0]
  nlinarith

/-- **Main theorem (explicit rational factor `43/20 = 2.15`).**
For every `L ≥ 13`, `43 * M L ≤ 20 * (rowZeroBand L).card`. -/
theorem fortythree_M_le_twenty_rowZero (L : ℕ) (hL : 13 ≤ L) :
    43 * M L ≤ 20 * (rowZeroBand L).card := by
  set m := L - 6
  set kt := ktOf L
  have hm7 : 7 ≤ m := by dsimp [m]; omega
  have hkt11 : 11 ≤ kt := ktOf_ge_eleven hL
  have hrLo := rLog_bounds.1
  have hrHi := rLog_bounds.2
  have hkt_r : (m : ℝ) + 9 ≤ rLog * (kt : ℝ) := by
    have hpow : 2 ^ (m + 9) ≤ 3 ^ kt := by
      rw [show m + 9 = L + 3 by omega]
      exact (ktOf_iff L kt).mpr le_rfl
    have := pow_le_iff_rLog.mp hpow
    push_cast at this
    exact this
  -- Upper bounds on each ratio T(m, kt - d + 1) / T(m, kt - d) via harmonic_ratio
  have hrStep : ∀ (d : ℕ) (hd : d ≤ 5) (h0 : ℝ), 0 < h0 → h0 ≤ 9 - (d : ℝ) * (65 / 41) →
      (tally m (kt - d + 1) : ℝ) ≤
        (((65 / 41 : ℝ) - 1) * (h0 + 65 / 41) / h0) * (tally m (kt - d) : ℝ) := by
    intro d hd h0 hh0 hhle
    have hcast : ((kt - d : ℕ) : ℝ) = (kt : ℝ) - (d : ℝ) := by
      exact_mod_cast (Nat.cast_sub (show d ≤ kt by omega))
    have hh_ge : h0 ≤ rLog * ((kt - d : ℕ) : ℝ) - (m : ℝ) := by
      rw [hcast]
      have hdnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
    have hpow : 2 ^ m < 3 ^ (kt - d) := pow_lt_iff_rLog.mpr (by linarith)
    have hhr := harmonic_ratio m hm7 (kt - d + 1) (by simpa only [Nat.add_sub_cancel] using hpow)
    rw [Nat.add_sub_cancel] at hhr
    exact hhr.trans (mul_le_mul_of_nonneg_right (phi_bound_rat hh0 hh_ge) (Nat.cast_nonneg _))
  have hU0 : (tally m (kt + 1) : ℝ) ≤ (69 / 100 : ℝ) * (tally m kt : ℝ) := by
    have h := hrStep 0 (by decide) 9 (by norm_num) (by norm_num)
    simp only [Nat.sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
  have hU1 : (tally m kt : ℝ) ≤ (711 / 1000 : ℝ) * (tally m (kt - 1) : ℝ) := by
    have h := hrStep 1 (by decide) (9 - 65 / 41) (by norm_num) (by norm_num)
    rw [show kt - 1 + 1 = kt by omega] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
  have hU2 : (tally m (kt - 1) : ℝ) ≤ (745 / 1000 : ℝ) * (tally m (kt - 2) : ℝ) := by
    have h := hrStep 2 (by decide) (9 - 2 * (65 / 41)) (by norm_num) (by norm_num)
    rw [show kt - 2 + 1 = kt - 1 by omega] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
  have hU3 : (tally m (kt - 2) : ℝ) ≤ (805 / 1000 : ℝ) * (tally m (kt - 3) : ℝ) := by
    have h := hrStep 3 (by decide) (9 - 3 * (65 / 41)) (by norm_num) (by norm_num)
    rw [show kt - 3 + 1 = kt - 2 by omega] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
  have hU4 : (tally m (kt - 3) : ℝ) ≤ (935 / 1000 : ℝ) * (tally m (kt - 4) : ℝ) := by
    have h := hrStep 4 (by decide) (9 - 4 * (65 / 41)) (by norm_num) (by norm_num)
    rw [show kt - 4 + 1 = kt - 3 by omega] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
  have hU5 : (tally m (kt - 4) : ℝ) ≤ (146 / 100 : ℝ) * (tally m (kt - 5) : ℝ) := by
    have h := hrStep 5 (by decide) (9 - 5 * (65 / 41)) (by norm_num) (by norm_num)
    rw [show kt - 5 + 1 = kt - 4 by omega] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
  -- Tail sum bound with 1 peel: ∑_{k ∈ Ico kt (m+1)} T(m, k) ≤ 3.12 * T(m, kt)
  have hTail : (∑ k ∈ Ico kt (m + 1), (tally m k : ℝ)) ≤ (312 / 100 : ℝ) * (tally m kt : ℝ) := by
    rcases le_or_gt (m + 1) kt with hle | hlt
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      positivity
    · have hsplit : ∑ k ∈ Ico kt (m + 1), (tally m k : ℝ) =
          (tally m kt : ℝ) + ∑ j ∈ range (m - kt), (tally m (kt + 1 + j) : ℝ) := by
        have hIco : Ico kt (m + 1) = insert kt (Ico (kt + 1) (m + 1)) := by
          ext k; simp only [mem_Ico, mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp [mem_Ico])]
        congr 1
        refine Finset.sum_bij (fun k _ => k - (kt + 1)) ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_Ico] at hk; rw [mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ h; rw [mem_Ico] at hk₁ hk₂; omega
        · intro j hj; rw [mem_range] at hj
          exact ⟨kt + 1 + j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; rw [mem_Ico] at hk; congr 2; omega
      have hts := tail_sum_le (n := m) (k0 := kt + 1) (q := 674 / 1000) hm7 (by norm_num)
        (fun k hk => by
          have hk' : ((kt : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hk
          have hh_ge : (9 : ℝ) + 84 / 53 ≤ rLog * (k : ℝ) - (m : ℝ) := by nlinarith
          refine ⟨pow_lt_iff_rLog.mpr (by linarith), ?_⟩
          exact (phi_bound_rat (by norm_num) hh_ge).trans (by norm_num))
        (m - kt)
      rw [hsplit]
      linarith
  -- Cast M_le_weighted and weighted_le_rowZero to ℝ and close by linarith!
  have hM_nat := M_le_weighted hL
  have hR_nat := weighted_le_rowZero hL
  have hM_r : (M L : ℝ) ≤ (tally m (kt - 4) : ℝ) + 5 * (tally m (kt - 3) : ℝ) +
      11 * (tally m (kt - 2) : ℝ) + 15 * (tally m (kt - 1) : ℝ) +
      16 * ∑ k ∈ Ico kt (m + 1), (tally m k : ℝ) := by
    exact_mod_cast hM_nat
  have hR_r : 2 * (tally m (kt - 5) : ℝ) + 9 * (tally m (kt - 4) : ℝ) +
      15 * (tally m (kt - 3) : ℝ) + 22 * (tally m (kt - 2) : ℝ) +
      27 * (tally m (kt - 1) : ℝ) + 28 * ∑ k ∈ Ico kt (m + 1), (tally m k : ℝ) ≤
      ((rowZeroBand L).card : ℝ) := by
    exact_mod_cast hR_nat
  have hS_nn : 0 ≤ ∑ k ∈ Ico kt (m + 1), (tally m k : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hT5_nn : 0 ≤ (tally m (kt - 5) : ℝ) := Nat.cast_nonneg _
  have hT4_nn : 0 ≤ (tally m (kt - 4) : ℝ) := Nat.cast_nonneg _
  have hT3_nn : 0 ≤ (tally m (kt - 3) : ℝ) := Nat.cast_nonneg _
  have hT2_nn : 0 ≤ (tally m (kt - 2) : ℝ) := Nat.cast_nonneg _
  have hT1_nn : 0 ≤ (tally m (kt - 1) : ℝ) := Nat.cast_nonneg _
  have hT0_nn : 0 ≤ (tally m kt : ℝ) := Nat.cast_nonneg _
  have hfinal : (43 : ℝ) * (M L : ℝ) ≤ 20 * ((rowZeroBand L).card : ℝ) := by
    linarith
  exact_mod_cast hfinal

/-- **Sharpest possible integer factor `c = 2`:** `2 * M L ≤ (rowZeroBand L).card` for all `L ≥ 13`. -/
theorem two_M_le_rowZero (L : ℕ) (hL : 13 ≤ L) :
    2 * M L ≤ (rowZeroBand L).card := by
  have h := fortythree_M_le_twenty_rowZero L hL
  omega

/-- Tail specialization (`L > 3000`) of the `43/20 = 2.15` factor bound. -/
theorem fortythree_M_le_twenty_rowZero_tail (L : ℕ) (hL : 3000 < L) :
    43 * M L ≤ 20 * (rowZeroBand L).card :=
  fortythree_M_le_twenty_rowZero L (by omega)

/-- Tail specialization (`L > 3000`) of the integer factor bound `2 * M L ≤ (rowZeroBand L).card`. -/
theorem two_M_le_rowZero_tail (L : ℕ) (hL : 3000 < L) :
    2 * M L ≤ (rowZeroBand L).card :=
  two_M_le_rowZero L (by omega)

open private miss_balance from Collatz.Community.Ledger.RowZeroShortEightfold

open Classical in
/-- Direct downstream sharpening of `RowZeroShortEightfold.band_misses_tail`:
above `3000`, at most `27001 / 430000 < 6.28%` of `rowZeroBand L` fails `Residual4`. -/
theorem band_misses_tail_sharp (L : ℕ) (hL : 3000 < L) :
    430000 * ((rowZeroBand L).filter (fun B => ¬ TriplingFullHorizonResidual.Residual4 B)).card ≤
      27001 * (rowZeroBand L).card := by
  have lo : 40 ≤ L := by omega
  have ex := miss_balance lo
  have a := RowZeroBallotAllLength.ballot_inequality L hL
  have b := RowZeroLongTail.long_tail L hL
  have floor := RowZeroLinearReserve.bank_reserve lo
  have m := fortythree_M_le_twenty_rowZero_tail L hL
  omega

#print axioms harmonic_ratio
#print axioms M_le_weighted
#print axioms ap_hits_ge
#print axioms weighted_le_rowZero
#print axioms fortythree_M_le_twenty_rowZero
#print axioms two_M_le_rowZero
#print axioms fortythree_M_le_twenty_rowZero_tail
#print axioms two_M_le_rowZero_tail
#print axioms band_misses_tail_sharp

end CollatzConjecture.RowZeroBallotFactor
