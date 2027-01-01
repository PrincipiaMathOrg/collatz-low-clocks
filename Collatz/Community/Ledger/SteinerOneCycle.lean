import Collatz.Ledger.CycleRealization
import Collatz.Community.Ledger.MerleTwoLogBound

/-!
# Steiner's theorem: the only 1-cycle (circuit) is the trivial one

A *circuit* (Steiner 1977) is a cycle of the shortcut map consisting of `k ≥ 1` odd steps
`x ↦ (3x+1)/2` in a row followed by `ℓ` halvings. In the board's word vocabulary
(`Collatz/Ledger/CycleFormula.lean`) its odd-step word, read from the first odd point of the run,
is `circuitWord k ℓ = [1, 1, …, 1, ℓ+1]` (`k` letters): `k` odd steps and `n = k + ℓ` halvings,
i.e. a `collatzStep`-period of `2k + ℓ`.

Cycle equation for this word: `2^(k+ℓ) x + 2^k = 3^k (x+1)`. Then `x + 1 = 2^k m` and
`m (2^(k+ℓ) - 3^k) = 2^ℓ - 1`, hence `3^k < 2^(k+ℓ)` and `2^(k+ℓ) + 1 ≤ 3^k + 2^ℓ`, which forces
`0 < Λ < 1/(2^k - 1)` for `Λ = Steiner.Lam k ℓ = (k+ℓ) log 2 - k log 3`.

* `SteinerBakerHyp k0`: `1/(2^k - 1) ≤ |Λ(k, ℓ)|` for all `k ≥ k0` (Steiner's transcendence input,
  in the exact form of Merle's `Logs23.lam_lower_*`).
* `no_circuit_of_hyp`: under `SteinerBakerHyp k0`, no circuit with `k ≥ max k0 1` exists at all.
* `circuit_small`: for `k < 336`, checked by the kernel: the only circuit is `k = ℓ = 1, x = 1`.
* `steinerBakerHyp_336`: `SteinerBakerHyp 336` holds, from the landed `Logs23` results
  (`bridge_gap_thm` + `bridge_value_thm` for `336 ≤ k ≤ 20000`, `lam_lower_standard` above).
* `steiner_circuit`: unconditional Steiner theorem: `AffineWord (circuitWord k ℓ) x x` with
  `k ≥ 1` forces `k = 1`, `ℓ = 1`, `x = 1`; `steiner_circuit_root` is the integral-root form.
-/

set_option maxRecDepth 16384
set_option exponentiation.threshold 500

namespace CollatzConjecture.SteinerOneCycle

/-- Steiner's circuit word: `k` odd steps, the first `k-1` followed by one halving, the last by
`ℓ + 1` halvings. -/
def circuitWord (k ℓ : ℕ) : List ℕ := List.replicate (k - 1) 1 ++ [ℓ + 1]

/-- Steiner's transcendence input, for `k ≥ k0`. -/
def SteinerBakerHyp (k0 : ℕ) : Prop :=
  ∀ k ℓ : ℕ, k0 ≤ k → 1 / ((2 : ℝ) ^ k - 1) ≤ |Steiner.Lam k ℓ|

theorem wordNumerator_run (j b : ℕ) :
    wordNumerator (List.replicate j 1 ++ [b]) + 2 ^ (j + 1) = 3 ^ (j + 1) := by
  induction j with
  | zero => simp [wordNumerator]
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, wordNumerator]
    have hl : (List.replicate j 1 ++ [b]).length = j + 1 := by simp
    rw [hl, pow_succ 2 (j + 1), pow_succ 3 (j + 1), ← ih]
    ring

theorem circuitWord_length {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) : (circuitWord k ℓ).length = k := by
  simp only [circuitWord, List.length_append, List.length_replicate, List.length_singleton]
  omega

theorem circuitWord_sum {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) : (circuitWord k ℓ).sum = k + ℓ := by
  simp only [circuitWord, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
    List.sum_singleton]
  omega

theorem circuitWord_numerator {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) :
    wordNumerator (circuitWord k ℓ) + 2 ^ k = 3 ^ k := by
  have h := wordNumerator_run (k - 1) (ℓ + 1)
  rwa [show k - 1 + 1 = k by omega] at h

theorem circuitWord_pos (k ℓ : ℕ) : ∀ a ∈ circuitWord k ℓ, 0 < a := by
  intro a ha
  simp only [circuitWord, List.mem_append, List.mem_replicate, List.mem_singleton] at ha
  omega

theorem circuitWord_ne_nil (k ℓ : ℕ) : circuitWord k ℓ ≠ [] := by
  simp [circuitWord]

/-- The circuit equation `2^(k+ℓ) x + 2^k = 3^k (x+1)`. -/
theorem circuit_equation {k ℓ x : ℕ} (hk : 1 ≤ k) (h : AffineWord (circuitWord k ℓ) x x) :
    2 ^ (k + ℓ) * x + 2 ^ k = 3 ^ k * (x + 1) := by
  have hf := affineWord_formula h
  rw [circuitWord_sum hk, circuitWord_length hk] at hf
  have hn := circuitWord_numerator hk ℓ
  nlinarith

/-- Integer core: a circuit gives `3^k < 2^(k+ℓ)` and `2^(k+ℓ) + 1 ≤ 3^k + 2^ℓ`. -/
theorem circuit_core {k ℓ x : ℕ} (hk : 1 ≤ k)
    (h : 2 ^ (k + ℓ) * x + 2 ^ k = 3 ^ k * (x + 1)) :
    3 ^ k < 2 ^ (k + ℓ) ∧ 2 ^ (k + ℓ) + 1 ≤ 3 ^ k + 2 ^ ℓ := by
  have hsplit : 2 ^ (k + ℓ) = 2 ^ k * 2 ^ ℓ := pow_add 2 k ℓ
  have hcop : Nat.Coprime (2 ^ k) (3 ^ k) := Nat.Coprime.pow k k (by norm_num)
  have hdvd : 2 ^ k ∣ 3 ^ k * (x + 1) := ⟨2 ^ ℓ * x + 1, by rw [← h, hsplit]; ring⟩
  obtain ⟨m, hm⟩ := hcop.dvd_of_dvd_mul_left hdvd
  have h2k : 0 < 2 ^ k := by positivity
  have e1 : 2 ^ ℓ * x + 1 = 3 ^ k * m := by
    apply Nat.eq_of_mul_eq_mul_left h2k
    calc 2 ^ k * (2 ^ ℓ * x + 1) = 2 ^ (k + ℓ) * x + 2 ^ k := by rw [hsplit]; ring
      _ = 3 ^ k * (x + 1) := h
      _ = 2 ^ k * (3 ^ k * m) := by rw [hm]; ring
  have e2 : 2 ^ ℓ * (x + 1) = 2 ^ ℓ * (2 ^ k * m) := by rw [hm]
  have hE : m * 2 ^ (k + ℓ) + 1 = m * 3 ^ k + 2 ^ ℓ := by
    rw [hsplit]; nlinarith [e1, e2]
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hm; omega
    · exact h0
  have hlt : 3 ^ k < 2 ^ (k + ℓ) := by
    by_contra hle'
    have hle := not_lt.mp hle'
    have hmul : m * 2 ^ (k + ℓ) ≤ m * 3 ^ k := Nat.mul_le_mul_left m hle
    have h1 : 2 ^ ℓ = 1 := by
      have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
      omega
    have heq : m * 2 ^ (k + ℓ) = m * 3 ^ k := by omega
    have heq' : 2 ^ (k + ℓ) = 3 ^ k := Nat.eq_of_mul_eq_mul_left (by omega) heq
    have he : Even (2 ^ (k + ℓ)) := (Nat.even_pow' (by omega)).mpr even_two
    have ho : Odd (3 ^ k) := Odd.pow (by decide)
    rw [heq'] at he
    exact (Nat.not_even_iff_odd.mpr ho) he
  refine ⟨hlt, ?_⟩
  have hD : 1 ≤ 2 ^ (k + ℓ) - 3 ^ k := by omega
  zify [hlt.le] at hE hD hm1 ⊢
  nlinarith [mul_le_mul_of_nonneg_right (sub_nonneg.mpr hm1)
    (show (0 : ℤ) ≤ 2 ^ (k + ℓ) - 3 ^ k by linarith)]

/-- The circuit inequalities force `0 < Λ < 1/(2^k - 1)`. -/
theorem lam_bounds {k ℓ : ℕ} (hk : 1 ≤ k) (h1 : 3 ^ k < 2 ^ (k + ℓ))
    (h2 : 2 ^ (k + ℓ) + 1 ≤ 3 ^ k + 2 ^ ℓ) :
    0 < Steiner.Lam k ℓ ∧ Steiner.Lam k ℓ < 1 / ((2 : ℝ) ^ k - 1) := by
  have hA : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hB : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  have hC : (0 : ℝ) < 3 ^ k := by positivity
  have hsplit : (2 : ℝ) ^ (k + ℓ) = 2 ^ k * 2 ^ ℓ := pow_add 2 k ℓ
  have h1' : (3 : ℝ) ^ k < 2 ^ k * 2 ^ ℓ := by
    rw [← hsplit]; exact_mod_cast h1
  have h2' : (2 : ℝ) ^ k * 2 ^ ℓ + 1 ≤ 3 ^ k + 2 ^ ℓ := by
    rw [← hsplit]; exact_mod_cast h2
  have hLam : Steiner.Lam k ℓ = Real.log ((2 : ℝ) ^ k * 2 ^ ℓ / 3 ^ k) := by
    unfold Steiner.Lam
    rw [Real.log_div (by positivity) hC.ne', ← hsplit, Real.log_pow, Real.log_pow]
  have hy : 1 < (2 : ℝ) ^ k * 2 ^ ℓ / 3 ^ k := (one_lt_div hC).mpr h1'
  refine ⟨by rw [hLam]; exact Real.log_pos hy, ?_⟩
  rw [hLam]
  refine lt_of_le_of_lt (Real.log_le_sub_one_of_pos (by linarith)) ?_
  rw [div_sub_one hC.ne', div_lt_div_iff₀ hC (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ k * 2 ^ ℓ - 3 ^ k ≤ 2 ^ ℓ - 1 by linarith)
    (show (0 : ℝ) ≤ 2 ^ k - 1 by linarith)]

/-- **Large circuits are excluded by the hypothesis**: under `SteinerBakerHyp k0`, no circuit
with `k ≥ k0`, `k ≥ 1` exists. -/
theorem no_circuit_of_hyp {k0 k ℓ x : ℕ} (hyp : SteinerBakerHyp k0) (hk0 : k0 ≤ k)
    (hk : 1 ≤ k) (h : AffineWord (circuitWord k ℓ) x x) : False := by
  obtain ⟨h1, h2⟩ := circuit_core hk (circuit_equation hk h)
  obtain ⟨hpos, hlt⟩ := lam_bounds hk h1 h2
  have := hyp k ℓ hk0
  rw [abs_of_pos hpos] at this
  linarith

/-- The finite check, as a Boolean: every `(k, ℓ)` in the window `ℓ = k/2 + j`, `j < k/10 + 3`,
`k < 336`, fails the circuit inequalities except `(1, 1)`. -/
def circuitOK (k ℓ : ℕ) : Bool :=
  (k == 0) || !(decide (3 ^ k < 2 ^ (k + ℓ)) && decide (2 ^ (k + ℓ) + 1 ≤ 3 ^ k + 2 ^ ℓ)) ||
    (k == 1 && ℓ == 1)

theorem finite_table :
    ((List.range 336).all fun k => (List.range (k / 10 + 3)).all fun j => circuitOK k (k / 2 + j))
      = true := by
  decide +kernel

/-- The circuit inequalities place `ℓ` in the window `k/2 ≤ ℓ < k/2 + k/10 + 3`. -/
theorem window {k ℓ : ℕ} (hk : 1 ≤ k) (h1 : 3 ^ k < 2 ^ (k + ℓ))
    (h2 : 2 ^ (k + ℓ) + 1 ≤ 3 ^ k + 2 ^ ℓ) : k < 2 * ℓ ∧ 5 * ℓ < 3 * k + 5 := by
  constructor
  · have a : (3 ^ k) ^ 2 < (2 ^ (k + ℓ)) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
    rw [← pow_mul, ← pow_mul, mul_comm k 2, pow_mul 3 2 k, show (3 : ℕ) ^ 2 = 9 by norm_num] at a
    have b : (8 : ℕ) ^ k ≤ 9 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have c : (2 : ℕ) ^ (3 * k) < 2 ^ ((k + ℓ) * 2) := by
      rw [pow_mul 2 3 k, show (2 : ℕ) ^ 3 = 8 by norm_num]; omega
    by_contra hne
    have := Nat.pow_le_pow_right (by norm_num : 2 > 0) (show (k + ℓ) * 2 ≤ 3 * k by omega)
    omega
  · -- `2^(ℓ+k-1) < 3^k`, then fifth powers and `243 < 256`
    have hsplit : 2 ^ (k + ℓ) = 2 ^ k * 2 ^ ℓ := pow_add 2 k ℓ
    have hsplit' : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ, show k - 1 + 1 = k by omega]
    have hB : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    have hkey : 2 ^ (ℓ + (k - 1)) < 3 ^ k := by
      rw [pow_add]
      have : 2 ^ ℓ * 2 ^ (k - 1) + 2 ^ ℓ * 2 ^ (k - 1) + 1 ≤ 3 ^ k + 2 ^ ℓ := by
        rw [hsplit, hsplit'] at h2; nlinarith
      have h1' : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      have h3 := Nat.mul_le_mul_left (2 ^ ℓ) h1'
      linarith
    have a : (2 ^ (ℓ + (k - 1))) ^ 5 < (3 ^ k) ^ 5 := Nat.pow_lt_pow_left hkey (by norm_num)
    rw [← pow_mul, ← pow_mul, mul_comm k 5, pow_mul 3 5 k, show (3 : ℕ) ^ 5 = 243 by norm_num] at a
    have b : (243 : ℕ) ^ k ≤ 256 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have c : (2 : ℕ) ^ ((ℓ + (k - 1)) * 5) < 2 ^ (8 * k) := by
      rw [pow_mul 2 8 k, show (2 : ℕ) ^ 8 = 256 by norm_num]; omega
    by_contra hne
    have := Nat.pow_le_pow_right (by norm_num : 2 > 0) (show 8 * k ≤ (ℓ + (k - 1)) * 5 by omega)
    omega

/-- **Small circuits** (`k < 336`, kernel-checked): the only one is `k = ℓ = 1`. -/
theorem circuit_small {k ℓ : ℕ} (hk : 1 ≤ k) (hk' : k < 336) (h1 : 3 ^ k < 2 ^ (k + ℓ))
    (h2 : 2 ^ (k + ℓ) + 1 ≤ 3 ^ k + 2 ^ ℓ) : k = 1 ∧ ℓ = 1 := by
  obtain ⟨w1, w2⟩ := window hk h1 h2
  have ht := finite_table
  rw [List.all_eq_true] at ht
  have hk2 := ht k (List.mem_range.mpr hk')
  rw [List.all_eq_true] at hk2
  have hj := hk2 (ℓ - k / 2) (List.mem_range.mpr (by omega))
  rw [show k / 2 + (ℓ - k / 2) = ℓ by omega] at hj
  simp [circuitOK] at hj
  omega

/-- **Steiner, conditional form**: `SteinerBakerHyp 336` implies that every circuit is the
trivial cycle `1 → 4 → 2 → 1` (`k = 1`, `ℓ = 1`, `x = 1`). -/
theorem steiner_circuit_of_hyp (hyp : SteinerBakerHyp 336) {k ℓ x : ℕ} (hk : 1 ≤ k)
    (h : AffineWord (circuitWord k ℓ) x x) : k = 1 ∧ ℓ = 1 ∧ x = 1 := by
  have he := circuit_equation hk h
  obtain ⟨h1, h2⟩ := circuit_core hk he
  by_cases hsmall : k < 336
  · obtain ⟨rfl, rfl⟩ := circuit_small hk hsmall h1 h2
    refine ⟨rfl, rfl, ?_⟩
    norm_num at he
    omega
  · exact (no_circuit_of_hyp hyp (by omega) hk h).elim

/-- `SteinerBakerHyp 336` from the landed two-logarithm bounds (`Logs23`, Merle). -/
theorem steinerBakerHyp_336 : SteinerBakerHyp 336 := by
  intro k ℓ hk
  by_cases hbig : 20000 < k
  · exact Logs23.lam_lower_standard k ℓ hbig
  · have hq : k < Logs23.qBr' := by
      have : (20000 : ℕ) < Logs23.qBr' := by unfold Logs23.qBr'; norm_num
      omega
    have hgap := Logs23.bridge_gap_thm k ((k + ℓ : ℕ) : ℤ) (by omega) hq
    have hval := Logs23.bridge_value_thm
    have hLam : |(((k + ℓ : ℕ) : ℤ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| =
        |Steiner.Lam k ℓ| := by
      unfold Steiner.Lam; push_cast; ring_nf
    rw [hLam] at hgap
    have hb : (10 : ℝ) ^ 101 ≤ (2 : ℝ) ^ k - 1 := by
      have h0 : (10 : ℕ) ^ 101 + 1 ≤ 2 ^ 336 := by decide +kernel
      have h0' : (2 : ℕ) ^ 336 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have : (10 : ℝ) ^ 101 + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast h0.trans h0'
      linarith
    have h10 : (0 : ℝ) < 10 ^ 101 := by positivity
    calc 1 / ((2 : ℝ) ^ k - 1) ≤ 1 / 10 ^ 101 := one_div_le_one_div_of_le h10 hb
      _ ≤ |Steiner.Lam k ℓ| := hval.trans hgap

/-- **Steiner's theorem (1977), unconditional**: a positive circuit — `k ≥ 1` odd steps in a
row followed by `ℓ` halvings, returning to its start — is the trivial cycle. -/
theorem steiner_circuit {k ℓ x : ℕ} (hk : 1 ≤ k) (h : AffineWord (circuitWord k ℓ) x x) :
    k = 1 ∧ ℓ = 1 ∧ x = 1 :=
  steiner_circuit_of_hyp steinerBakerHyp_336 hk h

/-- Integral-root form, in the vocabulary of `IntegralCycleWordExclusion`: the only integral
positive root of a circuit word is `1`. -/
theorem steiner_circuit_root {k ℓ : ℕ} (hk : 1 ≤ k)
    (hd : 0 < cycleDenominator (circuitWord k ℓ)) (hi : (cycleRoot (circuitWord k ℓ)).den = 1) :
    cycleRoot (circuitWord k ℓ) = 1 := by
  have haff := affineWord_of_integral_root hd hi
  obtain ⟨-, -, hx⟩ := steiner_circuit hk haff
  simp [cycleRoot_eq_cycleValue hd hi, hx]

/-- Orbit form: an odd `x` whose `collatzStep` orbit runs through the circuit word and returns
after `2k + ℓ` steps is `1`. -/
theorem steiner_circuit_orbit {k ℓ x : ℕ} (hk : 1 ≤ k) (h : AffineWord (circuitWord k ℓ) x x) :
    collatzStep^[2 * k + ℓ] x = x ∧ x = 1 := by
  have hit := iterate_of_affineWord h (circuitWord_pos k ℓ)
  rw [circuitWord_length hk, circuitWord_sum hk] at hit
  exact ⟨by rw [show 2 * k + ℓ = k + (k + ℓ) by omega]; exact hit, (steiner_circuit hk h).2.2⟩

end CollatzConjecture.SteinerOneCycle
