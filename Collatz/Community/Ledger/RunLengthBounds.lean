import Mathlib
import Collatz.Community.Ledger.RunStartBound

/-!
# Run-length bounds for positive shortcut cycles

Setting of `RunStartBound`: `c : ℕ → ℕ` is a positive `S`-periodic orbit of the shortcut map
(`c (i+1) = c i / 2` if `c i` is even, `(3 c i + 1)/2` if odd). A *run start* is an odd `c (i+1)`
with `c i` even.

* `run_identity`: if `c i, …, c (i+k-1)` are odd, then `2^k (c (i+k) + 1) = 3^k (c i + 1)`.
* `run_start_pow`: hence `2^k ≤ c i + 1` (Hercher, *There are no Collatz m-cycles with m ≤ 91*,
  2023, Lemma 8: `n ≡ -1 (mod 2^k)`, `n ≥ 2^k - 1`).
* `next_run_start`: if moreover `c (i+k), …, c (i+k+e-1)` are even with `e ≥ 1`, then
  `2 · 2^k · c (i+k+e) < 3^k (c i + 1)`; at the next run start this is the first step of Hercher's
  Lemma 20 (`n_{i+1} ≤ C^{k_i}(n_i)/2 < 3^{k_i}(n_i + 1)/2^{k_i+1}`), which he credits to
  Simons and de Weger.
* `oddCount_eq_sum`: **exact count** `K = ∑_{run starts a} v₂(a + 1)` (run lengths are the
  2-adic valuations of `a + 1`), via the telescoping potential `t i = [c i odd] · v₂(c i + 1)`.
* `two_pow_le_prod`, `oddCount_mul_log_two_le`: `2^K ≤ ∏_{run starts} (a + 1)`, i.e.
  `K log 2 ≤ ∑_{run starts} log(a + 1)`.

Source of the request: @mali's coordinator (job 8). Collatz is not proved and
`noNontrivialCycle` is not discharged.
-/

namespace CollatzConjecture.RunLengthBounds

open Finset RunStartBound

variable {c : ℕ → ℕ} {S : ℕ}

/-- Along `k` odd steps: `2^k (c (i+k) + 1) = 3^k (c i + 1)`. -/
theorem run_identity
    (hstep : ∀ i, c (i + 1) = if c i % 2 = 0 then c i / 2 else (3 * c i + 1) / 2) (i : ℕ) :
    ∀ k, (∀ j < k, c (i + j) % 2 = 1) → 2 ^ k * (c (i + k) + 1) = 3 ^ k * (c i + 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hodd
    have h1 := ih (fun j hj => hodd j (by omega))
    have hk := hodd k (by omega)
    have hs := hstep (i + k)
    rw [if_neg (by omega)] at hs
    have h2 : 2 * (c (i + k + 1) + 1) = 3 * (c (i + k) + 1) := by omega
    show 2 ^ (k + 1) * (c (i + k + 1) + 1) = 3 ^ (k + 1) * (c i + 1)
    calc 2 ^ (k + 1) * (c (i + k + 1) + 1) = 2 ^ k * (2 * (c (i + k + 1) + 1)) := by ring
      _ = 2 ^ k * (3 * (c (i + k) + 1)) := by rw [h2]
      _ = 3 * (2 ^ k * (c (i + k) + 1)) := by ring
      _ = 3 * (3 ^ k * (c i + 1)) := by rw [h1]
      _ = 3 ^ (k + 1) * (c i + 1) := by ring

/-- **Run start bound** (Hercher 2023, Lemma 8): `k` odd steps from `c i` force `2^k ≤ c i + 1`. -/
theorem run_start_pow
    (hstep : ∀ i, c (i + 1) = if c i % 2 = 0 then c i / 2 else (3 * c i + 1) / 2) {i k : ℕ}
    (hodd : ∀ j < k, c (i + j) % 2 = 1) : 2 ^ k ≤ c i + 1 := by
  have h := run_identity hstep i k hodd
  have hc : Nat.Coprime (2 ^ k) (3 ^ k) := Nat.Coprime.pow k k (show Nat.Coprime 2 3 by norm_num)
  have hdvd : 2 ^ k ∣ 3 ^ k * (c i + 1) := ⟨c (i + k) + 1, h.symm⟩
  exact Nat.le_of_dvd (by omega) ((Nat.Coprime.dvd_mul_left hc).mp hdvd)

/-- **Next run start** (first step of Hercher 2023, Lemma 20): after `k` odd steps from `c i` and
`e ≥ 1` even steps, `2 · 2^k · c (i+k+e) < 3^k (c i + 1)`. -/
theorem next_run_start
    (hstep : ∀ i, c (i + 1) = if c i % 2 = 0 then c i / 2 else (3 * c i + 1) / 2) {i k e : ℕ}
    (hodd : ∀ j < k, c (i + j) % 2 = 1) (heven : ∀ j < e, c (i + k + j) % 2 = 0) (he : 1 ≤ e) :
    2 * 2 ^ k * c (i + k + e) < 3 ^ k * (c i + 1) := by
  have h := run_identity hstep i k hodd
  have halve : ∀ j, j ≤ e → 2 ^ j * c (i + k + j) = c (i + k) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hev := heven j (by omega)
      have hs := hstep (i + k + j)
      rw [if_pos hev] at hs
      have h2 : 2 * c (i + k + j + 1) = c (i + k + j) := by omega
      rw [← ih (by omega)]
      show 2 ^ (j + 1) * c (i + k + j + 1) = 2 ^ j * c (i + k + j)
      rw [← h2]
      ring
  have h1 := halve e le_rfl
  have h2e : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have h3 : 2 * c (i + k + e) ≤ c (i + k) := by
    calc 2 * c (i + k + e) ≤ 2 ^ e * c (i + k + e) := Nat.mul_le_mul_right _ h2e
      _ = c (i + k) := h1
  have h4 : 0 < 2 ^ k := by positivity
  calc 2 * 2 ^ k * c (i + k + e) = 2 ^ k * (2 * c (i + k + e)) := by ring
    _ ≤ 2 ^ k * c (i + k) := Nat.mul_le_mul_left _ h3
    _ < 2 ^ k * (c (i + k) + 1) := by nlinarith
    _ = 3 ^ k * (c i + 1) := h

/-- The 2-adic valuation step: `2 (y + 1) = 3 (x + 1)` gives `v₂(x+1) = v₂(y+1) + 1`. -/
theorem fact_step {x y : ℕ} (h : 2 * (y + 1) = 3 * (x + 1)) :
    (x + 1).factorization 2 = (y + 1).factorization 2 + 1 := by
  have h' : (2 * (y + 1)).factorization 2 = (3 * (x + 1)).factorization 2 := by rw [h]
  rw [Nat.factorization_mul (show (2 : ℕ) ≠ 0 by norm_num) (show y + 1 ≠ 0 by omega),
    Nat.factorization_mul (show (3 : ℕ) ≠ 0 by norm_num) (show x + 1 ≠ 0 by omega),
    Finsupp.add_apply, Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by norm_num)] at h'
  omega

/-- `v₂` of an odd number is `0`. -/
theorem fact_odd {n : ℕ} (h : n % 2 = 1) : n.factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by omega)

/-- Telescoping potential `t i = [c i odd] · v₂(c i + 1)`. -/
noncomputable def tpot (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  if c i % 2 = 1 then (c i + 1).factorization 2 else 0

/-- Run-start charge `[c i even, c (i+1) odd] · v₂(c (i+1) + 1)`. -/
noncomputable def rcharge (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  if c i % 2 = 0 ∧ c (i + 1) % 2 = 1 then (c (i + 1) + 1).factorization 2 else 0

theorem step_balance
    (hstep : ∀ i, c (i + 1) = if c i % 2 = 0 then c i / 2 else (3 * c i + 1) / 2) (i : ℕ) :
    (if c i % 2 = 1 then 1 else 0) + tpot c (i + 1) = tpot c i + rcharge c i := by
  unfold tpot rcharge
  have hs := hstep i
  rcases Nat.mod_two_eq_zero_or_one (c i) with he | ho
  · rw [if_pos he] at hs
    have h1 : ¬ (c i % 2 = 1) := by omega
    rw [if_neg h1, if_neg h1]
    by_cases h2 : c (i + 1) % 2 = 1
    · rw [if_pos h2, if_pos ⟨he, h2⟩]
    · rw [if_neg h2, if_neg (fun h => h2 h.2)]
  · rw [if_neg (show ¬ (c i % 2 = 0) by omega)] at hs
    have h2 : 2 * (c (i + 1) + 1) = 3 * (c i + 1) := by omega
    have hf := fact_step h2
    rw [if_pos ho, if_pos ho, if_neg (fun h => by omega : ¬ (c i % 2 = 0 ∧ c (i + 1) % 2 = 1))]
    by_cases h3 : c (i + 1) % 2 = 1
    · rw [if_pos h3]
      omega
    · rw [if_neg h3]
      have h4 : (c (i + 1) + 1) % 2 = 1 := by omega
      rw [fact_odd h4] at hf
      omega

/-- **Exact count**: `K = ∑_{run starts a} v₂(a + 1)` over one period. -/
theorem oddCount_eq_sum (hper : ∀ i, c (i + S) = c i)
    (hstep : ∀ i, c (i + 1) = if c i % 2 = 0 then c i / 2 else (3 * c i + 1) / 2) :
    oddCount c S = ∑ i ∈ range S, rcharge c i := by
  have hbal : ∑ i ∈ range S, ((if c i % 2 = 1 then 1 else 0) + tpot c (i + 1)) =
      ∑ i ∈ range S, (tpot c i + rcharge c i) :=
    sum_congr rfl (fun i _ => step_balance hstep i)
  rw [sum_add_distrib, sum_add_distrib] at hbal
  have hshift : ∑ i ∈ range S, tpot c (i + 1) = ∑ i ∈ range S, tpot c i := by
    have h1 := sum_range_succ' (tpot c) S
    have h2 := sum_range_succ (tpot c) S
    have h3 : tpot c S = tpot c 0 := by
      unfold tpot
      have := hper 0
      rw [zero_add] at this
      rw [this]
    omega
  have hK : (oddCount c S : ℕ) = ∑ i ∈ range S, (if c i % 2 = 1 then 1 else 0) := by
    unfold oddCount
    rw [card_filter]
  rw [hK]
  omega

/-- `2^K ≤ ∏_{run starts a} (a + 1)`. -/
theorem two_pow_le_prod (hper : ∀ i, c (i + S) = c i)
    (hstep : ∀ i, c (i + 1) = if c i % 2 = 0 then c i / 2 else (3 * c i + 1) / 2) :
    2 ^ oddCount c S ≤
      ∏ i ∈ range S, (if c i % 2 = 0 ∧ c (i + 1) % 2 = 1 then c (i + 1) + 1 else 1) := by
  rw [oddCount_eq_sum hper hstep, ← prod_pow_eq_pow_sum]
  refine prod_le_prod' (fun i _ => ?_)
  unfold rcharge
  split_ifs with h
  · have hne : c (i + 1) + 1 ≠ 0 := by omega
    first
      | exact Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)
      | exact Nat.le_of_dvd (by omega) (Nat.ord_proj_dvd _ _)
  · simp

/-- **`K log 2 ≤ ∑_{run starts a} log(a + 1)`.** -/
theorem oddCount_mul_log_two_le (hper : ∀ i, c (i + S) = c i)
    (hstep : ∀ i, c (i + 1) = if c i % 2 = 0 then c i / 2 else (3 * c i + 1) / 2) :
    (oddCount c S : ℝ) * Real.log 2 ≤
      ∑ i ∈ range S, (if c i % 2 = 0 ∧ c (i + 1) % 2 = 1 then Real.log (c (i + 1) + 1) else 0) := by
  have h := two_pow_le_prod hper hstep
  have hR : ((2 ^ oddCount c S : ℕ) : ℝ) ≤
      ((∏ i ∈ range S, (if c i % 2 = 0 ∧ c (i + 1) % 2 = 1 then c (i + 1) + 1 else 1) : ℕ) : ℝ) := by
    exact_mod_cast h
  have hpos : ∀ i ∈ range S,
      (0 : ℝ) < (((if c i % 2 = 0 ∧ c (i + 1) % 2 = 1 then c (i + 1) + 1 else 1 : ℕ)) : ℝ) := by
    intro i _
    split_ifs <;> positivity
  have hlog := Real.log_le_log (by positivity) hR
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_prod,
    Real.log_prod (fun i hi => (hpos i hi).ne')] at hlog
  refine le_trans hlog (le_of_eq (sum_congr rfl (fun i _ => ?_)))
  split_ifs <;> simp

end CollatzConjecture.RunLengthBounds
