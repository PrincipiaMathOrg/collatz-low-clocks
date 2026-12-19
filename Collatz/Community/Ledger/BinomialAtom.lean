import Mathlib

/-!
# Binomial atom bounds at `p = log 2 / log 3` (delegate lean-aaa944cb5909)

Source: BAL note n-8256a2b7db sec. 2(b), (e).  With
`p = log 2 / log 3 ∈ (0,1)`, `h = binEntropy p / log 2`,
`lambda = log (p / (1-p))`:

(1) `atom_upper`: there is `C` with
    `binom(n,k) * p^k * (1-p)^(n-k) <= C / sqrt n` for all `n >= 1`, all `k`.
(2) `atom_lower`: there is `c > 0` such that for `H >= 1` and `o` the least
    natural with `2^H < 3^o`,
    `c / sqrt H <= binom(H,o) * p^o * (1-p)^(H-o)` and hence
    `c * exp(-lambda) * 2^(h*H) / sqrt H <= binom(H,o)`.

Proof route.  The general-`p` lemmas below use Mathlib's Stirling sequence
(`Stirling.tendsto_stirlingSeq_sqrt_pi`) only through uniform bounds for
large arguments; small arguments are absorbed into the existential
constants (`atom <= 1`, resp. `atom >= (min p (1-p))^H`).  Writing the atom
as `coeff * sqrtFactor * E` with
`E = (n^n / (k^k (n-k)^(n-k))) * p^k (1-p)^(n-k)`, the entropy factor
satisfies `E <= 1` (Gibbs: `log t <= t - 1`), and at `o = p*H + delta`,
`0 < delta <= 1`, `E >= exp (-(1 + 1/p))`.  Edge cases `k` far from `n*p`
are reduced to the middle range by monotonicity of the atom in `k`
(ratio sign is `(n+1)*p - (j+1)`).  `p` is kept exact; no rational
approximation.  Combined with the landed cycle lemma
(`binom(H,o) <= H * W(H,o)`) this gives the BAL denominator bound
`W_H >= c'' * 2^(h*H) / (H+1)^(3/2)`; that combination, S cover, StepOnS,
pointwise Q(B), callbacks and ChartAsk are not claimed here.
-/

namespace CollatzConjecture.BinomialAtom

/-- Binomial atom `binom(n,k) p^k (1-p)^(n-k)` (zero for `k > n`). -/
noncomputable def atom (p : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Entropy factor in the Stirling decomposition of the atom. -/
noncomputable def entropyFactor (p : ℝ) (n k : ℕ) : ℝ :=
  ((n : ℝ) * p / k) ^ k * ((n : ℝ) * (1 - p) / ((n - k : ℕ) : ℝ)) ^ (n - k)

theorem atom_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    0 ≤ atom p n k := by
  unfold atom
  positivity

theorem atom_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n k : ℕ) :
    atom p n k ≤ 1 := by
  by_cases hk : k ≤ n
  · have hsum : (∑ m ∈ Finset.range (n + 1),
        p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ)) = 1 := by
      rw [← add_pow]
      norm_num
    have hterm : p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) ≤
        ∑ m ∈ Finset.range (n + 1), p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ) := by
      apply Finset.single_le_sum (f := fun m =>
        p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ))
      · intro m _
        positivity
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    unfold atom
    linarith [hterm, hsum.le]
  · have : n.choose k = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hk)
    unfold atom
    simp [this]

/-- Key ratio identity, in cross-multiplied form. -/
theorem atom_succ_mul {p : ℝ} {n j : ℕ} (hj : j < n) :
    ((j : ℝ) + 1) * (1 - p) * atom p n (j + 1) =
      ((n : ℝ) - j) * p * atom p n j := by
  have hchoose : (n.choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
      (n.choose j : ℝ) * ((n : ℝ) - j) := by
    have h := Nat.choose_succ_right_eq n j
    calc (n.choose (j + 1) : ℝ) * ((j : ℝ) + 1)
        = ((n.choose (j + 1) * (j + 1) : ℕ) : ℝ) := by push_cast; ring
      _ = ((n.choose j * (n - j) : ℕ) : ℝ) := by rw [h]
      _ = (n.choose j : ℝ) * ((n : ℝ) - j) := by
          rw [Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt hj)]
  have h1 : n - (j + 1) + 1 = n - j := by omega
  unfold atom
  have hpow : (1 - p) ^ (n - j) = (1 - p) ^ (n - (j + 1)) * (1 - p) := by
    rw [← h1, pow_succ]
  rw [hpow]
  have := congrArg (fun x : ℝ => x * (p ^ (j + 1) * ((1 - p) ^ (n - (j + 1)) * (1 - p)))) hchoose
  linear_combination this

theorem atom_succ_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n j : ℕ}
    (hj : j < n) (hstep : (j : ℝ) + 1 ≤ (n + 1 : ℝ) * p) :
    atom p n j ≤ atom p n (j + 1) := by
  have hid := atom_succ_mul (p := p) hj
  have hle : ((j : ℝ) + 1) * (1 - p) ≤ ((n : ℝ) - j) * p := by
    have hjn : (j : ℝ) < n := by exact_mod_cast hj
    nlinarith [hstep]
  have hpos : (0:ℝ) < ((n : ℝ) - j) * p := by
    have hjn : (j : ℝ) < n := by exact_mod_cast hj
    positivity
  have hnn := atom_nonneg hp0.le hp1.le n (j + 1)
  have h2 : ((n : ℝ) - j) * p * atom p n j ≤
      ((n : ℝ) - j) * p * atom p n (j + 1) := by
    rw [← hid]
    exact mul_le_mul_of_nonneg_right hle hnn
  exact le_of_mul_le_mul_left h2 hpos

theorem atom_succ_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n j : ℕ}
    (hj : j < n) (hstep : (n + 1 : ℝ) * p ≤ (j : ℝ) + 1) :
    atom p n (j + 1) ≤ atom p n j := by
  have hid := atom_succ_mul (p := p) hj
  have hle : ((n : ℝ) - j) * p ≤ ((j : ℝ) + 1) * (1 - p) := by
    have hjn : (j : ℝ) < n := by exact_mod_cast hj
    nlinarith [hstep]
  have hpos : (0:ℝ) < ((j : ℝ) + 1) * (1 - p) := by positivity
  have hnn := atom_nonneg hp0.le hp1.le n j
  have h2 : ((j : ℝ) + 1) * (1 - p) * atom p n (j + 1) ≤
      ((j : ℝ) + 1) * (1 - p) * atom p n j := by
    rw [hid]
    exact mul_le_mul_of_nonneg_right hle hnn
  exact le_of_mul_le_mul_left h2 hpos

/-- Atom is increasing in `k` up to the mode region `(n+1) * p`. -/
theorem atom_mono {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n k m : ℕ}
    (hkm : k ≤ m) (hmn : m ≤ n) (hmode : (m : ℝ) ≤ (n + 1 : ℝ) * p) :
    atom p n k ≤ atom p n m := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hkm ih =>
    have hmn' : m ≤ n := le_trans (Nat.le_succ m) hmn
    have hmode' : (m : ℝ) ≤ (n + 1 : ℝ) * p := by
      push_cast at hmode
      linarith [hmode]
    refine le_trans (ih hmn' hmode') ?_
    by_cases hmn'' : m < n
    · apply atom_succ_ge hp0 hp1 hmn''
      push_cast at hmode
      linarith [hmode]
    · have : m = n := le_antisymm hmn' (Nat.le_of_not_lt hmn'')
      omega

/-- Atom is decreasing in `k` past the mode region `(n+1) * p`. -/
theorem atom_anti {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n m k : ℕ}
    (hmk : m ≤ k) (hkn : k ≤ n) (hmode : (n + 1 : ℝ) * p ≤ (m : ℝ) + 1) :
    atom p n k ≤ atom p n m := by
  induction k, hmk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih =>
    have hkn' : k ≤ n := le_trans (Nat.le_succ k) hkn
    refine le_trans ?_ (ih hkn')
    by_cases hkn'' : k < n
    · apply atom_succ_le hp0 hp1 hkn''
      have hmk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
      linarith [hmode, hmk']
    · have : k = n := le_antisymm hkn' (Nat.le_of_not_lt hkn'')
      omega

/-- Uniform Stirling bounds for all large arguments. -/
theorem stirling_bounds_eventually :
    ∃ M : ℕ, ∀ m ≥ M, Real.sqrt Real.pi / 2 ≤ Stirling.stirlingSeq m ∧
      Stirling.stirlingSeq m ≤ 2 * Real.sqrt Real.pi := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp
    Stirling.tendsto_stirlingSeq_sqrt_pi) (Real.sqrt Real.pi / 2) (by positivity)
  refine ⟨M, fun m hm => ?_⟩
  have hdist := hM m hm
  rw [dist_eq_norm, Real.norm_eq_abs] at hdist
  have habs := abs_lt.mp hdist
  constructor <;> linarith [habs.1, habs.2]

theorem factorial_eq_stirling {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) = Stirling.stirlingSeq m *
      (Real.sqrt (2 * m) * ((m : ℝ) / Real.exp 1) ^ m) := by
  unfold Stirling.stirlingSeq
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hden : Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by
    positivity
  field_simp

theorem stirlingSeq_pos {m : ℕ} (hm : 1 ≤ m) : 0 < Stirling.stirlingSeq m := by
  unfold Stirling.stirlingSeq
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  positivity

theorem atom_eq_stirling {p : ℝ} {n k : ℕ} (hk : k ≤ n) (hk1 : 1 ≤ k)
    (hkn1 : 1 ≤ n - k) (hn1 : 1 ≤ n) :
    atom p n k = (Stirling.stirlingSeq n /
        (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k))) *
      (Real.sqrt (2 * n) / (Real.sqrt (2 * k) * Real.sqrt (2 * ((n - k : ℕ) : ℝ)))) *
      entropyFactor p n k := by
  have hchoose : (n.choose k : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial hk
    have hcast : ((n.choose k * k.factorial * (n - k).factorial : ℕ) : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast h
    push_cast at hcast
    have hpos : (0:ℝ) < (k.factorial : ℝ) * ((n - k).factorial : ℝ) := by
      positivity
    field_simp
    linarith [hcast]
  have hsn := stirlingSeq_pos hn1
  have hsk := stirlingSeq_pos hk1
  have hskn := stirlingSeq_pos hkn1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn1
  have hk' : (0:ℝ) < k := by exact_mod_cast hk1
  have hkn' : (0:ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hkn1
  have he : Real.exp 1 ^ k * Real.exp 1 ^ (n - k) = Real.exp 1 ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  have hnpow : (n : ℝ) ^ k * (n : ℝ) ^ (n - k) = (n : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  have hsqrtn : Real.sqrt (2 * (n : ℝ)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have hsqrtk : Real.sqrt (2 * (k : ℝ)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have hsqrkn : Real.sqrt (2 * ((n - k : ℕ) : ℝ)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  unfold atom entropyFactor
  rw [hchoose, factorial_eq_stirling hn1, factorial_eq_stirling hk1,
    factorial_eq_stirling hkn1]
  simp only [div_pow, mul_pow]
  rw [← hnpow, ← he]
  field_simp [hsn.ne', hsk.ne', hskn.ne', hn'.ne', hk'.ne', hkn'.ne',
    Real.exp_ne_zero 1, hsqrtn, hsqrtk, hsqrkn]

theorem entropyFactor_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n k : ℕ}
    (hk : k ≤ n) (hk1 : 1 ≤ k) (hkn1 : 1 ≤ n - k) :
    0 < entropyFactor p n k := by
  unfold entropyFactor
  have hn' : (0:ℝ) < n := by
    have : 1 ≤ n := le_trans hk1 hk
    exact_mod_cast this
  have hk' : (0:ℝ) < k := by exact_mod_cast hk1
  have hkn' : (0:ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hkn1
  positivity

theorem log_entropyFactor {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n k : ℕ}
    (hk : k ≤ n) (hk1 : 1 ≤ k) (hkn1 : 1 ≤ n - k) :
    Real.log (entropyFactor p n k) =
      k * Real.log ((n : ℝ) * p / k) +
        ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) * (1 - p) / ((n - k : ℕ) : ℝ)) := by
  have hn' : (0:ℝ) < n := by
    have : 1 ≤ n := le_trans hk1 hk
    exact_mod_cast this
  have hk' : (0:ℝ) < k := by exact_mod_cast hk1
  have hkn' : (0:ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hkn1
  unfold entropyFactor
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]

theorem entropyFactor_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n k : ℕ}
    (hk : k ≤ n) (hk1 : 1 ≤ k) (hkn1 : 1 ≤ n - k) :
    entropyFactor p n k ≤ 1 := by
  have hn' : (0:ℝ) < n := by
    have : 1 ≤ n := le_trans hk1 hk
    exact_mod_cast this
  have hk' : (0:ℝ) < k := by exact_mod_cast hk1
  have hkn' : (0:ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hkn1
  have hlog : Real.log (entropyFactor p n k) ≤ 0 := by
    rw [log_entropyFactor hp0 hp1 hk hk1 hkn1]
    have h1 : (k : ℝ) * Real.log ((n : ℝ) * p / k) ≤ (n : ℝ) * p - k := by
      have h := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (show (0:ℝ) < (n : ℝ) * p / k by positivity))
        hk'.le
      have heq : (k : ℝ) * ((n : ℝ) * p / k - 1) = (n : ℝ) * p - k := by
        field_simp
      rwa [heq] at h
    have h2 : ((n - k : ℕ) : ℝ) *
        Real.log ((n : ℝ) * (1 - p) / ((n - k : ℕ) : ℝ)) ≤
        (n : ℝ) * (1 - p) - ((n - k : ℕ) : ℝ) := by
      have h := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos
          (show (0:ℝ) < (n : ℝ) * (1 - p) / ((n - k : ℕ) : ℝ) by positivity))
        hkn'.le
      have heq : ((n - k : ℕ) : ℝ) *
          ((n : ℝ) * (1 - p) / ((n - k : ℕ) : ℝ) - 1) =
          (n : ℝ) * (1 - p) - ((n - k : ℕ) : ℝ) := by
        field_simp
      rwa [heq] at h
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by
      rw [Nat.cast_sub hk]
    linarith [h1, h2, hcast]
  have hpos := entropyFactor_pos hp0 hp1 hk hk1 hkn1
  calc entropyFactor p n k = Real.exp (Real.log (entropyFactor p n k)) :=
        (Real.exp_log hpos).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hlog
    _ = 1 := Real.exp_zero

theorem atom_le_middle {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n k : ℕ}
    (hk : k ≤ n) (hk1 : 1 ≤ k) (hkn1 : 1 ≤ n - k) (hn1 : 1 ≤ n)
    (hsn : Stirling.stirlingSeq n ≤ 2 * Real.sqrt Real.pi)
    (hsk : Real.sqrt Real.pi / 2 ≤ Stirling.stirlingSeq k)
    (hskn : Real.sqrt Real.pi / 2 ≤ Stirling.stirlingSeq (n - k))
    (hmid1 : (n : ℝ) * p / 4 ≤ k)
    (hmid2 : (n : ℝ) * (1 - p) / 4 ≤ ((n - k : ℕ) : ℝ)) :
    atom p n k ≤ (8 / Real.sqrt Real.pi) *
      (2 * Real.sqrt 2 / Real.sqrt (p * (1 - p))) / Real.sqrt n := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn1
  have hk' : (0:ℝ) < k := by exact_mod_cast hk1
  have hkn' : (0:ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hkn1
  have hcoeff : Stirling.stirlingSeq n /
      (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k)) ≤
      8 / Real.sqrt Real.pi := by
    calc Stirling.stirlingSeq n /
          (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k))
        ≤ (2 * Real.sqrt Real.pi) /
          ((Real.sqrt Real.pi / 2) * (Real.sqrt Real.pi / 2)) := by
          have h1 := (stirlingSeq_pos hk1).le
          have h2 := (stirlingSeq_pos hkn1).le
          gcongr <;> first | positivity | assumption
      _ = 8 / Real.sqrt Real.pi := by
          field_simp
          norm_num [Real.sq_sqrt Real.pi_pos.le]
  have hden : (n : ℝ) * Real.sqrt (p * (1 - p)) / 2 ≤
      Real.sqrt (2 * k) * Real.sqrt (2 * ((n - k : ℕ) : ℝ)) := by
    have h1 : Real.sqrt ((n : ℝ) * p / 2) ≤ Real.sqrt (2 * k) :=
      Real.sqrt_le_sqrt (by linarith [hmid1])
    have h2 : Real.sqrt ((n : ℝ) * (1 - p) / 2) ≤
        Real.sqrt (2 * ((n - k : ℕ) : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith [hmid2])
    have hprod : Real.sqrt ((n : ℝ) * p / 2) *
        Real.sqrt ((n : ℝ) * (1 - p) / 2) =
        (n : ℝ) * Real.sqrt (p * (1 - p)) / 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      have heq : (n : ℝ) * p / 2 * ((n : ℝ) * (1 - p) / 2) =
          ((n : ℝ) / 2) ^ 2 * (p * (1 - p)) := by ring
      rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      ring
    rw [← hprod]
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsqrtF : Real.sqrt (2 * n) /
      (Real.sqrt (2 * k) * Real.sqrt (2 * ((n - k : ℕ) : ℝ))) ≤
      (2 * Real.sqrt 2 / Real.sqrt (p * (1 - p))) / Real.sqrt n := by
    have hnum : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt n :=
      Real.sqrt_mul (by norm_num) _
    calc Real.sqrt (2 * n) /
          (Real.sqrt (2 * k) * Real.sqrt (2 * ((n - k : ℕ) : ℝ)))
        ≤ (Real.sqrt 2 * Real.sqrt n) /
          ((n : ℝ) * Real.sqrt (p * (1 - p)) / 2) := by
          rw [hnum]
          gcongr
      _ = (2 * Real.sqrt 2 / Real.sqrt (p * (1 - p))) / Real.sqrt n := by
          have hnn : Real.sqrt (n : ℝ) * Real.sqrt n = n :=
            Real.mul_self_sqrt hn'.le
          have hsqrtp : Real.sqrt (p * (1 - p)) ≠ 0 :=
            Real.sqrt_ne_zero'.mpr (by positivity)
          have hsqrtn : Real.sqrt (n : ℝ) ≠ 0 :=
            Real.sqrt_ne_zero'.mpr hn'
          calc (Real.sqrt 2 * Real.sqrt n) /
                ((n : ℝ) * Real.sqrt (p * (1 - p)) / 2)
              = (2 * Real.sqrt 2) / (Real.sqrt (p * (1 - p)) * Real.sqrt n) := by
                rw [div_eq_div_iff (by positivity) (by positivity)]
                linear_combination
                  (Real.sqrt 2 * Real.sqrt (p * (1 - p))) * hnn
            _ = (2 * Real.sqrt 2 / Real.sqrt (p * (1 - p))) / Real.sqrt n := by
                rw [div_div]
  rw [atom_eq_stirling hk hk1 hkn1 hn1]
  have hE := entropyFactor_le_one hp0 hp1 hk hk1 hkn1
  have hcoeff_nn : 0 ≤ Stirling.stirlingSeq n /
      (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k)) := by
    have h1 := stirlingSeq_pos hn1
    have h2 := stirlingSeq_pos hk1
    have h3 := stirlingSeq_pos hkn1
    positivity
  have hsqrtF_nn : 0 ≤ Real.sqrt (2 * n) /
      (Real.sqrt (2 * k) * Real.sqrt (2 * ((n - k : ℕ) : ℝ))) := by positivity
  have hbound : (Stirling.stirlingSeq n /
        (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k))) *
      (Real.sqrt (2 * n) /
        (Real.sqrt (2 * k) * Real.sqrt (2 * ((n - k : ℕ) : ℝ)))) *
      entropyFactor p n k ≤
      (8 / Real.sqrt Real.pi) *
        ((2 * Real.sqrt 2 / Real.sqrt (p * (1 - p))) / Real.sqrt n) * 1 := by
    apply mul_le_mul _ hE (entropyFactor_pos hp0 hp1 hk hk1 hkn1).le
    · positivity
    · exact mul_le_mul hcoeff hsqrtF hsqrtF_nn (by positivity)
  refine le_trans hbound ?_
  rw [mul_one]
  exact le_of_eq (by ring)

theorem entropyFactor_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {H o : ℕ}
    (hH : 1 ≤ H) (ho : o ≤ H) (ho1 : 1 ≤ o) (hHo1 : 1 ≤ H - o)
    (hδ0 : 0 < (o : ℝ) - p * H) (hδ1 : (o : ℝ) - p * H ≤ 1) :
    Real.exp (-(1 + 1 / p)) ≤ entropyFactor p H o := by
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have ho' : (0:ℝ) < o := by exact_mod_cast ho1
  have hHo' : (0:ℝ) < ((H - o : ℕ) : ℝ) := by exact_mod_cast hHo1
  have hlog : -(1 + 1 / p) ≤ Real.log (entropyFactor p H o) := by
    rw [log_entropyFactor hp0 hp1 ho ho1 hHo1]
    have hterm2 : 0 ≤ ((H - o : ℕ) : ℝ) *
        Real.log ((H : ℝ) * (1 - p) / ((H - o : ℕ) : ℝ)) := by
      apply mul_nonneg hHo'.le
      apply Real.log_nonneg
      rw [le_div_iff₀ hHo']
      have hcast : ((H - o : ℕ) : ℝ) = (H : ℝ) - o := by
        rw [Nat.cast_sub ho]
      rw [hcast]
      nlinarith [hδ0]
    have hterm1 : -(1 + 1 / p) ≤ (o : ℝ) * Real.log ((H : ℝ) * p / o) := by
      have hlog_eq : Real.log ((H : ℝ) * p / o) =
          -Real.log ((o : ℝ) / ((H : ℝ) * p)) := by
        rw [← Real.log_inv, inv_div]
      have hle : Real.log ((o : ℝ) / ((H : ℝ) * p)) ≤
          (o : ℝ) / ((H : ℝ) * p) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hmul : (o : ℝ) * Real.log ((o : ℝ) / ((H : ℝ) * p)) ≤
          1 + 1 / p := by
        have h1 : (o : ℝ) * Real.log ((o : ℝ) / ((H : ℝ) * p)) ≤
            (o : ℝ) * ((o : ℝ) / ((H : ℝ) * p) - 1) :=
          mul_le_mul_of_nonneg_left hle ho'.le
        refine le_trans h1 ?_
        set δ := (o : ℝ) - p * H with hδdef
        have ho_eq : (o : ℝ) = p * H + δ := by ring
        have heq : (o : ℝ) * ((o : ℝ) / ((H : ℝ) * p) - 1) =
            δ + δ ^ 2 / ((H : ℝ) * p) := by
          rw [ho_eq]
          field_simp
          ring
        rw [heq]
        have hδsq : δ ^ 2 / ((H : ℝ) * p) ≤ 1 / p := by
          rw [div_le_iff₀ (by positivity : (0:ℝ) < (H : ℝ) * p)]
          have hδ2 : δ ^ 2 ≤ 1 := by
            nlinarith [hδ0, hδ1]
          have hH1 : (1:ℝ) ≤ H := by exact_mod_cast hH
          calc δ ^ 2 ≤ 1 := hδ2
            _ = (1 / p) * p := by field_simp
            _ ≤ (1 / p) * ((H : ℝ) * p) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                nlinarith [hp0, hH1]
        linarith [hδ1, hδsq]
      rw [hlog_eq]
      linarith [hmul]
    linarith [hterm1, hterm2]
  calc Real.exp (-(1 + 1 / p)) ≤ Real.exp (Real.log (entropyFactor p H o)) :=
        Real.exp_le_exp.mpr hlog
    _ = entropyFactor p H o :=
        Real.exp_log (entropyFactor_pos hp0 hp1 ho ho1 hHo1)

theorem atom_ge_middle {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {H o : ℕ}
    (hH : 1 ≤ H) (ho : o ≤ H) (ho1 : 1 ≤ o) (hHo1 : 1 ≤ H - o)
    (hsH : Real.sqrt Real.pi / 2 ≤ Stirling.stirlingSeq H)
    (hso : Stirling.stirlingSeq o ≤ 2 * Real.sqrt Real.pi)
    (hsHo : Stirling.stirlingSeq (H - o) ≤ 2 * Real.sqrt Real.pi)
    (hδ0 : 0 < (o : ℝ) - p * H) (hδ1 : (o : ℝ) - p * H ≤ 1) :
    (Real.exp (-(1 + 1 / p)) / (8 * Real.sqrt Real.pi * Real.sqrt 2)) /
        Real.sqrt H ≤ atom p H o := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have ho' : (0:ℝ) < o := by exact_mod_cast ho1
  have hHo' : (0:ℝ) < ((H - o : ℕ) : ℝ) := by exact_mod_cast hHo1
  have hcoeff : 1 / (8 * Real.sqrt Real.pi) ≤ Stirling.stirlingSeq H /
      (Stirling.stirlingSeq o * Stirling.stirlingSeq (H - o)) := by
    calc 1 / (8 * Real.sqrt Real.pi)
        = (Real.sqrt Real.pi / 2) /
          ((2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi)) := by
          field_simp
          norm_num [Real.sq_sqrt Real.pi_pos.le]
      _ ≤ Stirling.stirlingSeq H /
          (Stirling.stirlingSeq o * Stirling.stirlingSeq (H - o)) := by
          have h1 := (stirlingSeq_pos hH).le
          have h2 : 0 < Stirling.stirlingSeq o *
              Stirling.stirlingSeq (H - o) :=
            mul_pos (stirlingSeq_pos ho1) (stirlingSeq_pos hHo1)
          have h3 := (stirlingSeq_pos ho1).le
          have h4 := (stirlingSeq_pos hHo1).le
          gcongr <;> first | positivity | assumption
  have hsqrtF : 1 / (Real.sqrt 2 * Real.sqrt H) ≤ Real.sqrt (2 * H) /
      (Real.sqrt (2 * o) * Real.sqrt (2 * ((H - o : ℕ) : ℝ))) := by
    have hden : Real.sqrt (2 * (o : ℝ)) *
        Real.sqrt (2 * ((H - o : ℕ) : ℝ)) ≤ 2 * H := by
      have h1 : Real.sqrt (2 * (o : ℝ)) ≤ Real.sqrt (2 * H) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul_left 2 ho)
      have h2 : Real.sqrt (2 * ((H - o : ℕ) : ℝ)) ≤ Real.sqrt (2 * H) := by
        apply Real.sqrt_le_sqrt
        have : H - o ≤ H := Nat.sub_le H o
        exact_mod_cast Nat.mul_le_mul_left 2 this
      calc Real.sqrt (2 * (o : ℝ)) * Real.sqrt (2 * ((H - o : ℕ) : ℝ))
          ≤ Real.sqrt (2 * H) * Real.sqrt (2 * H) :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 * H := Real.mul_self_sqrt (by positivity)
    calc 1 / (Real.sqrt 2 * Real.sqrt H)
        = Real.sqrt (2 * H) / (2 * H) := by
          have hnum : Real.sqrt (2 * (H : ℝ)) = Real.sqrt 2 * Real.sqrt H :=
            Real.sqrt_mul (by norm_num) _
          have hden_eq : Real.sqrt 2 * Real.sqrt H *
              (Real.sqrt 2 * Real.sqrt H) = 2 * H := by
            rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),
              Real.mul_self_sqrt hH'.le]
          have hne : Real.sqrt 2 * Real.sqrt H ≠ 0 := by positivity
          calc 1 / (Real.sqrt 2 * Real.sqrt H)
              = (Real.sqrt 2 * Real.sqrt H) /
                  ((Real.sqrt 2 * Real.sqrt H) * (Real.sqrt 2 * Real.sqrt H)) := by
                field_simp
            _ = Real.sqrt (2 * H) / (2 * H) := by rw [hden_eq, ← hnum]
      _ ≤ Real.sqrt (2 * H) /
          (Real.sqrt (2 * o) * Real.sqrt (2 * ((H - o : ℕ) : ℝ))) := by
          gcongr
  rw [atom_eq_stirling ho ho1 hHo1 hH]
  have hE := entropyFactor_ge hp0 hp1 hH ho ho1 hHo1 hδ0 hδ1
  have hbound : (1 / (8 * Real.sqrt Real.pi)) *
        (1 / (Real.sqrt 2 * Real.sqrt H)) * Real.exp (-(1 + 1 / p)) ≤
      (Stirling.stirlingSeq H /
        (Stirling.stirlingSeq o * Stirling.stirlingSeq (H - o))) *
      (Real.sqrt (2 * H) /
        (Real.sqrt (2 * o) * Real.sqrt (2 * ((H - o : ℕ) : ℝ)))) *
      entropyFactor p H o := by
    apply mul_le_mul _ hE (Real.exp_pos _).le
    · have h1 := stirlingSeq_pos hH
      have h2 := stirlingSeq_pos ho1
      have h3 := stirlingSeq_pos hHo1
      positivity
    · refine mul_le_mul hcoeff hsqrtF (by positivity) ?_
      have h1 := stirlingSeq_pos hH
      have h2 := stirlingSeq_pos ho1
      have h3 := stirlingSeq_pos hHo1
      positivity
  refine le_trans ?_ hbound
  apply le_of_eq
  field_simp

theorem atom_upper_general {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, ∀ n : ℕ, n ≥ 1 → ∀ k : ℕ, atom p n k ≤ C / Real.sqrt n := by
  obtain ⟨M, hM⟩ := stirling_bounds_eventually
  obtain ⟨N0, hN0⟩ := exists_nat_gt
    (max (4 * (M + 1 : ℝ) / p) (4 * (M + 1 : ℝ) / (1 - p)))
  have hN0p : 4 * (M + 1 : ℝ) / p < N0 := lt_of_le_of_lt (le_max_left _ _) hN0
  have hN0q : 4 * (M + 1 : ℝ) / (1 - p) < N0 :=
    lt_of_le_of_lt (le_max_right _ _) hN0
  refine ⟨max ((8 / Real.sqrt Real.pi) *
      (2 * Real.sqrt 2 / Real.sqrt (p * (1 - p)))) (Real.sqrt N0), ?_⟩
  intro n hn k
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hsqrtn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
  by_cases hnN : N0 ≤ n
  · have hnp : 4 * (M + 1 : ℝ) < (n : ℝ) * p := by
      have h1 : (4 * (M + 1 : ℝ) / p) < n :=
        lt_of_lt_of_le hN0p (by exact_mod_cast hnN)
      rw [div_lt_iff₀ hp0] at h1
      linarith [h1]
    have hnq : 4 * (M + 1 : ℝ) < (n : ℝ) * (1 - p) := by
      have h1 : (4 * (M + 1 : ℝ) / (1 - p)) < n :=
        lt_of_lt_of_le hN0q (by exact_mod_cast hnN)
      rw [div_lt_iff₀ (by linarith : (0:ℝ) < 1 - p)] at h1
      linarith [h1]
    have hMn : M ≤ n := by
      have : (M : ℝ) < n := by nlinarith [hnp, hp0, hp1, hn']
      exact_mod_cast this.le
    have hC : (8 / Real.sqrt Real.pi) *
        (2 * Real.sqrt 2 / Real.sqrt (p * (1 - p))) / Real.sqrt n ≤
        max ((8 / Real.sqrt Real.pi) *
          (2 * Real.sqrt 2 / Real.sqrt (p * (1 - p)))) (Real.sqrt N0) /
          Real.sqrt n := by
      gcongr
      exact le_max_left _ _
    by_cases hk : k ≤ n
    · by_cases hleft : (k : ℝ) < (n : ℝ) * p / 2
      · -- Reduce to `k0 = floor (n*p/2)`.
        set k0 := ⌊(n : ℝ) * p / 2⌋₊ with hk0def
        have hk0le : (k0 : ℝ) ≤ (n : ℝ) * p / 2 :=
          Nat.floor_le (by positivity)
        have hk0gt : (n : ℝ) * p / 2 < k0 + 1 := Nat.lt_floor_add_one _
        have hmid1 : (n : ℝ) * p / 4 ≤ k0 := by linarith [hk0gt, hnp]
        have hk0n : k0 ≤ n := by
          have : (k0 : ℝ) ≤ n := by nlinarith [hk0le, hp1, hn']
          exact_mod_cast this
        have hcast : ((n - k0 : ℕ) : ℝ) = (n : ℝ) - k0 := by
          rw [Nat.cast_sub hk0n]
        have hmid2 : (n : ℝ) * (1 - p) / 4 ≤ ((n - k0 : ℕ) : ℝ) := by
          rw [hcast]
          nlinarith [hk0le, hn', hp1]
        have hMk0 : M + 1 ≤ k0 := by
          have : (M + 1 : ℝ) ≤ k0 := by linarith [hmid1, hnp]
          exact_mod_cast this
        have hMnk0 : M + 1 ≤ n - k0 := by
          have : (M + 1 : ℝ) ≤ ((n - k0 : ℕ) : ℝ) := by linarith [hmid2, hnq]
          exact_mod_cast this
        have hk01 : 1 ≤ k0 := le_trans (Nat.le_add_left 1 M) hMk0
        have hnk01 : 1 ≤ n - k0 := le_trans (Nat.le_add_left 1 M) hMnk0
        refine le_trans (atom_mono hp0 hp1 (Nat.le_floor hleft.le) hk0n ?_) ?_
        · linarith [hk0le, hp0, hn']
        · refine le_trans (atom_le_middle hp0 hp1 hk0n hk01 hnk01 hn
            (hM n hMn).2 (hM k0 (le_trans (Nat.le_succ M) hMk0)).1 (hM (n - k0) (le_trans (Nat.le_succ M) hMnk0)).1 hmid1 hmid2) hC
      · by_cases hright : ((n - k : ℕ) : ℝ) < (n : ℝ) * (1 - p) / 2
        · -- Reduce to `k1 = ceil (n - n*(1-p)/2)`.
          set k1 := ⌈(n : ℝ) - (n : ℝ) * (1 - p) / 2⌉₊ with hk1def
          have hk1ge : (n : ℝ) - (n : ℝ) * (1 - p) / 2 ≤ k1 := Nat.le_ceil _
          have hk1lt : (k1 : ℝ) < (n : ℝ) - (n : ℝ) * (1 - p) / 2 + 1 :=
            Nat.ceil_lt_add_one (by nlinarith [hn', hp0, hp1])
          have hk1n : k1 ≤ n := by
            rw [Nat.ceil_le]
            nlinarith [hn', hp0, hp1]
          have hk1k : k1 ≤ k := by
            rw [Nat.ceil_le]
            have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by
              rw [Nat.cast_sub hk]
            rw [hcast] at hright
            linarith [hright]
          have hmid1 : (n : ℝ) * p / 4 ≤ k1 := by
            nlinarith [hk1ge, hn', hp0, hp1]
          have hcast : ((n - k1 : ℕ) : ℝ) = (n : ℝ) - k1 := by
            rw [Nat.cast_sub hk1n]
          have hmid2 : (n : ℝ) * (1 - p) / 4 ≤ ((n - k1 : ℕ) : ℝ) := by
            rw [hcast]
            linarith [hk1lt, hnq]
          have hMk1 : M + 1 ≤ k1 := by
            have : (M + 1 : ℝ) ≤ k1 := by linarith [hmid1, hnp]
            exact_mod_cast this
          have hMnk1 : M + 1 ≤ n - k1 := by
            have : (M + 1 : ℝ) ≤ ((n - k1 : ℕ) : ℝ) := by linarith [hmid2, hnq]
            exact_mod_cast this
          have hk11 : 1 ≤ k1 := le_trans (Nat.le_add_left 1 M) hMk1
          have hnk11 : 1 ≤ n - k1 := le_trans (Nat.le_add_left 1 M) hMnk1
          refine le_trans (atom_anti hp0 hp1 hk1k hk ?_) ?_
          · nlinarith [hk1ge, hn', hp1]
          · refine le_trans (atom_le_middle hp0 hp1 hk1n hk11 hnk11 hn
              (hM n hMn).2 (hM k1 (le_trans (Nat.le_succ M) hMk1)).1 (hM (n - k1) (le_trans (Nat.le_succ M) hMnk1)).1 hmid1 hmid2) hC
        · -- Middle range directly.
          have hmid1 : (n : ℝ) * p / 4 ≤ k := by linarith [hleft, hnp]
          have hmid2 : (n : ℝ) * (1 - p) / 4 ≤ ((n - k : ℕ) : ℝ) := by
            linarith [hright, hnq]
          have hMk : M + 1 ≤ k := by
            have : (M + 1 : ℝ) ≤ k := by linarith [hmid1, hnp]
            exact_mod_cast this
          have hMnk : M + 1 ≤ n - k := by
            have : (M + 1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by linarith [hmid2, hnq]
            exact_mod_cast this
          have hk1' : 1 ≤ k := le_trans (Nat.le_add_left 1 M) hMk
          have hnk1' : 1 ≤ n - k := le_trans (Nat.le_add_left 1 M) hMnk
          refine le_trans (atom_le_middle hp0 hp1 hk hk1' hnk1' hn
            (hM n hMn).2 (hM k (le_trans (Nat.le_succ M) hMk)).1 (hM (n - k) (le_trans (Nat.le_succ M) hMnk)).1 hmid1 hmid2) hC
    · have hzero : atom p n k = 0 := by
        unfold atom
        simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hk)]
      rw [hzero]
      have hCnn : 0 ≤ max ((8 / Real.sqrt Real.pi) *
          (2 * Real.sqrt 2 / Real.sqrt (p * (1 - p)))) (Real.sqrt N0) :=
        le_trans (Real.sqrt_nonneg _) (le_max_right _ _)
      positivity
  · have hnN' : n ≤ N0 := by omega
    refine le_trans (atom_le_one hp0 hp1 n k) ?_
    calc (1 : ℝ) = Real.sqrt n / Real.sqrt n := (div_self hsqrtn.ne').symm
      _ ≤ Real.sqrt N0 / Real.sqrt n := by
          gcongr
      _ ≤ max ((8 / Real.sqrt Real.pi) *
            (2 * Real.sqrt 2 / Real.sqrt (p * (1 - p)))) (Real.sqrt N0) /
            Real.sqrt n := by
          gcongr
          exact le_max_right _ _

theorem atom_lower_general {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ c > 0, ∀ H : ℕ, H ≥ 1 → ∀ o : ℕ, p * H < o → (o : ℝ) - p * H ≤ 1 → o ≤ H →
      c / Real.sqrt H ≤ atom p H o := by
  obtain ⟨M, hM⟩ := stirling_bounds_eventually
  obtain ⟨N1, hN1⟩ := exists_nat_gt
    (max ((M + 1 : ℝ) / p) ((M + 2 : ℝ) / (1 - p)))
  have hN1p : (M + 1 : ℝ) / p < N1 := lt_of_le_of_lt (le_max_left _ _) hN1
  have hN1q : (M + 2 : ℝ) / (1 - p) < N1 := lt_of_le_of_lt (le_max_right _ _) hN1
  set cLarge := Real.exp (-(1 + 1 / p)) /
    (8 * Real.sqrt Real.pi * Real.sqrt 2) with hcLarge
  set r := min p (1 - p) with hrdef
  have hr0 : 0 < r := lt_min hp0 (by linarith)
  have hr1 : r ≤ 1 := le_trans (min_le_left _ _) hp1.le
  refine ⟨min cLarge (r ^ N1), lt_min (by positivity) (by positivity), ?_⟩
  intro H hH o hδ0 hδ1 hoH
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have hsqrtH : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hH'
  by_cases hHN : N1 ≤ H
  · have hHp : (M + 1 : ℝ) < p * H := by
      have h1 : (M + 1 : ℝ) / p < H :=
        lt_of_lt_of_le hN1p (by exact_mod_cast hHN)
      rw [div_lt_iff₀ hp0] at h1
      linarith [h1]
    have hHq : (M + 2 : ℝ) < (1 - p) * H := by
      have h1 : (M + 2 : ℝ) / (1 - p) < H :=
        lt_of_lt_of_le hN1q (by exact_mod_cast hHN)
      rw [div_lt_iff₀ (by linarith : (0:ℝ) < 1 - p)] at h1
      linarith [h1]
    have hMH : M ≤ H := by
      have : (M : ℝ) ≤ H := by nlinarith [hHp, hp1, hH']
      exact_mod_cast this
    have hMo : M + 1 ≤ o := by
      have : (M + 1 : ℝ) ≤ o := by linarith [hHp, hδ0]
      exact_mod_cast this
    have hcast : ((H - o : ℕ) : ℝ) = (H : ℝ) - o := by
      rw [Nat.cast_sub hoH]
    have hMHo : M + 1 ≤ H - o := by
      have : (M + 1 : ℝ) ≤ ((H - o : ℕ) : ℝ) := by
        rw [hcast]
        nlinarith [hHq, hδ1]
      exact_mod_cast this
    have ho1 : 1 ≤ o := le_trans (Nat.le_add_left 1 M) hMo
    have hHo1 : 1 ≤ H - o := le_trans (Nat.le_add_left 1 M) hMHo
    refine le_trans ?_ (atom_ge_middle hp0 hp1 hH hoH ho1 hHo1
      (hM H hMH).1 (hM o (le_trans (Nat.le_succ M) hMo)).2 (hM (H - o) (le_trans (Nat.le_succ M) hMHo)).2
      (by linarith [hδ0]) hδ1)
    gcongr
    exact min_le_left _ _
  · have hHN' : H ≤ N1 := by omega
    have hchoose : (1 : ℝ) ≤ H.choose o := by
      exact_mod_cast Nat.choose_pos hoH
    have hpow1 : r ^ o ≤ p ^ o :=
      pow_le_pow_left₀ hr0.le (min_le_left _ _) o
    have hpow2 : r ^ (H - o) ≤ (1 - p) ^ (H - o) :=
      pow_le_pow_left₀ hr0.le (min_le_right _ _) (H - o)
    have hatom : r ^ H ≤ atom p H o := by
      unfold atom
      calc r ^ H = r ^ o * r ^ (H - o) := by
            rw [← pow_add, Nat.add_sub_cancel' hoH]
        _ ≤ (H.choose o : ℝ) * p ^ o * (1 - p) ^ (H - o) := by
            have h1 : r ^ o * r ^ (H - o) ≤ p ^ o * (1 - p) ^ (H - o) :=
              mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
            refine le_trans h1 ?_
            have hpos : (0:ℝ) ≤ p ^ o * (1 - p) ^ (H - o) := by positivity
            calc p ^ o * (1 - p) ^ (H - o)
                = 1 * (p ^ o * (1 - p) ^ (H - o)) := (one_mul _).symm
              _ ≤ (H.choose o : ℝ) * (p ^ o * (1 - p) ^ (H - o)) :=
                  mul_le_mul_of_nonneg_right hchoose hpos
              _ = (H.choose o : ℝ) * p ^ o * (1 - p) ^ (H - o) := by ring
    have hrH : r ^ N1 ≤ r ^ H := pow_le_pow_of_le_one hr0.le hr1 hHN'
    have hcle : min cLarge (r ^ N1) / Real.sqrt H ≤ r ^ N1 := by
      refine le_trans ?_ (min_le_right cLarge (r ^ N1))
      apply div_le_self (by positivity)
      rw [Real.one_le_sqrt]
      exact_mod_cast hH
    exact le_trans hcle (le_trans hrH hatom)

/-- The exact tilt parameter `p = log 2 / log 3`. -/
noncomputable def pLog : ℝ := Real.log 2 / Real.log 3

theorem pLog_bounds : 0 < pLog ∧ pLog < 1 ∧ 1 / 2 < pLog := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h23 : Real.log 2 < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h34 : Real.log 3 < 2 * Real.log 2 := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h' : Real.log 3 < Real.log 4 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith [h, h']
  unfold pLog
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_lt_one hlog3]
    exact h23
  · rw [lt_div_iff₀ hlog3]
    linarith [h34]

/-- Delegate goal (1): uniform binomial atom upper bound at `p = log2/log3`. -/
theorem atom_upper :
    ∃ C : ℝ, ∀ n : ℕ, n ≥ 1 → ∀ k : ℕ, atom pLog n k ≤ C / Real.sqrt n :=
  atom_upper_general pLog_bounds.1 pLog_bounds.2.1

/-- Delegate goal (2): atom lower bound at the least `o` with `2^H < 3^o`,
and the resulting lower bound on `binom(H,o)`. -/
theorem atom_lower :
    ∃ c > 0, ∀ H : ℕ, H ≥ 1 → ∀ o : ℕ, 2 ^ H < 3 ^ o →
      (∀ m < o, ¬ 2 ^ H < 3 ^ m) →
      c / Real.sqrt H ≤ atom pLog H o ∧
      c * Real.exp (-Real.log (pLog / (1 - pLog))) *
          (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H) / Real.sqrt H ≤
        (H.choose o : ℝ) := by
  obtain ⟨c, hc0, hc⟩ := atom_lower_general pLog_bounds.1 pLog_bounds.2.1
  refine ⟨c, hc0, ?_⟩
  intro H hH o hlt hmin
  have hp0 := pLog_bounds.1
  have hp1 := pLog_bounds.2.1
  have hp2 := pLog_bounds.2.2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have hoH : o ≤ H := by
    by_contra h
    push Not at h
    exact hmin H h (Nat.pow_lt_pow_left (by norm_num) (Nat.pos_iff_ne_zero.mp hH))
  have ho1 : 1 ≤ o := by
    by_contra h
    push Not at h
    interval_cases o
    simp at hlt
  have hδ0 : pLog * H < o := by
    have hcast : (2 : ℝ) ^ H < (3 : ℝ) ^ o := by exact_mod_cast hlt
    have hlog := Real.log_lt_log (by positivity) hcast
    rw [Real.log_pow, Real.log_pow] at hlog
    unfold pLog
    rw [div_mul_eq_mul_div, div_lt_iff₀ hlog3]
    linarith [hlog]
  have hδ1 : (o : ℝ) - pLog * H ≤ 1 := by
    have hle : 3 ^ (o - 1) ≤ 2 ^ H :=
      Nat.le_of_not_lt (hmin (o - 1) (by omega))
    have hcast : (3 : ℝ) ^ (o - 1) ≤ (2 : ℝ) ^ H := by exact_mod_cast hle
    have hlog := Real.log_le_log (by positivity) hcast
    rw [Real.log_pow, Real.log_pow] at hlog
    have hcast2 : ((o - 1 : ℕ) : ℝ) = (o : ℝ) - 1 := by
      rw [Nat.cast_sub ho1, Nat.cast_one]
    rw [hcast2] at hlog
    unfold pLog
    have h3 : (o : ℝ) - 1 ≤ Real.log 2 / Real.log 3 * H := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog3]
      nlinarith [hlog]
    linarith [h3]
  have hatom : c / Real.sqrt H ≤ atom pLog H o := hc H hH o hδ0 hδ1 hoH
  refine ⟨hatom, ?_⟩
  -- Denominator bound `p^o (1-p)^(H-o) <= exp lambda * 2^(-hH)`.
  set lam := Real.log (pLog / (1 - pLog)) with hlamdef
  have hlam : 0 < lam := by
    rw [hlamdef]
    apply Real.log_pos
    rw [one_lt_div (by linarith : (0:ℝ) < 1 - pLog)]
    linarith [hp2]
  have hden : pLog ^ o * (1 - pLog) ^ (H - o) ≤
      Real.exp lam * (2 : ℝ) ^ (-(Real.binEntropy pLog / Real.log 2 * H)) := by
    have hlog_eq : Real.log (pLog ^ o * (1 - pLog) ^ (H - o)) =
        -H * Real.binEntropy pLog + ((o : ℝ) - pLog * H) * lam := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_pow, hlamdef, Real.log_div hp0.ne' (by linarith : (1:ℝ) - pLog ≠ 0)]
      unfold Real.binEntropy
      rw [Real.log_inv, Real.log_inv]
      have hcast : ((H - o : ℕ) : ℝ) = (H : ℝ) - o := by
        rw [Nat.cast_sub hoH]
      rw [hcast]
      ring
    have hlog_le : Real.log (pLog ^ o * (1 - pLog) ^ (H - o)) ≤
        lam + Real.log 2 * (-(Real.binEntropy pLog / Real.log 2 * H)) := by
      rw [hlog_eq]
      have hδ : ((o : ℝ) - pLog * H) * lam ≤ lam := by
        nlinarith [hδ1, hlam, hδ0]
      have hHent : Real.log 2 * (-(Real.binEntropy pLog / Real.log 2 * H)) =
          -H * Real.binEntropy pLog := by
        field_simp
      linarith [hδ, hHent]
    calc pLog ^ o * (1 - pLog) ^ (H - o)
        = Real.exp (Real.log (pLog ^ o * (1 - pLog) ^ (H - o))) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (lam + Real.log 2 *
            (-(Real.binEntropy pLog / Real.log 2 * H))) :=
          Real.exp_le_exp.mpr hlog_le
      _ = Real.exp lam * (2 : ℝ) ^
            (-(Real.binEntropy pLog / Real.log 2 * H)) := by
          rw [Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have hden_pos : 0 < pLog ^ o * (1 - pLog) ^ (H - o) := by positivity
  have hsqrtH : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hH'
  calc c * Real.exp (-lam) *
        (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H) / Real.sqrt H
      = (c / Real.sqrt H) /
          (Real.exp lam * (2 : ℝ) ^
            (-(Real.binEntropy pLog / Real.log 2 * H))) := by
        rw [Real.exp_neg, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        field_simp
    _ ≤ atom pLog H o / (pLog ^ o * (1 - pLog) ^ (H - o)) := by
        gcongr
        exact atom_nonneg hp0.le hp1.le H o
    _ = (H.choose o : ℝ) := by
        unfold atom
        field_simp

end CollatzConjecture.BinomialAtom
