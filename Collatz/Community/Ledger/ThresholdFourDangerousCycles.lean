import Mathlib

/-! Threshold-4 dangerous cycles and the shadowing valuation lemma
(`lean-7ea9722a705f`, source `n-06e8961ac4` §2–3).

`β`-dynamics: a lower is `β ↦ (3β + 1)/2`, a halve is `β ↦ β/2`. In state coordinates
`β = -c/3^k`, a lower is `c ↦ (c - 3^(k-1))/2`, `k ↦ k - 1`, and a halve is `c ↦ c/2`.

* Exact cycles with one lower per period: `β = 1` (lower to `2`, `v₂ = 1`, one halve),
  `β = 1/5` (lower to `4/5`, `v₂ = 2`, two halves), `β = 1/13` (lower to `8/13`, `v₂ = 3`, three
  halves) and `β = -1` (lower fixes it).
* A `v'`-cycle `β ↦ (3β + 1)/2^(v'+1)` has fixed point `p = 1, 1/5, 1/13` and contracts
  `β - p ↦ 3(β - p)/2^(v'+1)`.
* Shadowing: `L` consecutive `v'`-cycles from `β` give
  `v₂(β - p) = (v'+1)L + v₂(β_L - p)`, so `v₂(β - p) ≥ (v'+1)L + 1` once `v₂(β_L - p) ≥ 1`.
* State form: with `d = 2^(v'+1) - 3 ∈ {1, 5, 13}`, one cycle `2^(v'+1) c' = c - 3^(k-1)` gives
  `d c + 3^k = 2^(v'+1)(d c' + 3^(k-1))`. Hence `2^((v'+1)L + 1) ∣ d c₀ + 3^(k₀)` after `L` cycles
  ending at odd `c_L`. -/

namespace CollatzConjecture.ThresholdFourDangerousCycles

/-- The lower step of the `β`-dynamics. -/
def lower (β : ℚ) : ℚ := (3 * β + 1) / 2

theorem cycle_one : lower 1 = 2 ∧ (2 : ℚ) / 2 = 1 ∧ padicValRat 2 2 = 1 := by
  refine ⟨by norm_num [lower], by norm_num, ?_⟩
  simpa using padicValRat.self (p := 2) (by norm_num)

theorem cycle_fifth : lower (1 / 5) = 4 / 5 ∧ (4 / 5 : ℚ) / 2 / 2 = 1 / 5 ∧
    padicValRat 2 (4 / 5) = 2 := by
  refine ⟨by norm_num [lower], by norm_num, ?_⟩
  rw [padicValRat.div (by norm_num) (by norm_num)]
  rw [show (4 : ℚ) = ((2 ^ 2 : ℕ) : ℚ) by norm_num, show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num,
    padicValRat.of_nat, padicValRat.of_nat, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by norm_num)]
  norm_num

theorem cycle_thirteenth : lower (1 / 13) = 8 / 13 ∧ (8 / 13 : ℚ) / 2 / 2 / 2 = 1 / 13 ∧
    padicValRat 2 (8 / 13) = 3 := by
  refine ⟨by norm_num [lower], by norm_num, ?_⟩
  rw [padicValRat.div (by norm_num) (by norm_num)]
  rw [show (8 : ℚ) = ((2 ^ 3 : ℕ) : ℚ) by norm_num, show (13 : ℚ) = ((13 : ℕ) : ℚ) by norm_num,
    padicValRat.of_nat, padicValRat.of_nat, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by norm_num)]
  norm_num

theorem cycle_neg_one : lower (-1) = -1 := by norm_num [lower]

/-- The `v'`-cycle map: one lower followed by `v'` halves. -/
def cyc (v : ℕ) (β : ℚ) : ℚ := (3 * β + 1) / 2 ^ (v + 1)

theorem cyc_eq (v : ℕ) (β : ℚ) : cyc v β = lower β / 2 ^ v := by
  unfold cyc lower; rw [pow_succ]; field_simp

/-- Fixed point and contraction for `v' = 1, 2, 3` with `p = 1, 1/5, 1/13`. -/
theorem contract1 (β : ℚ) : cyc 1 β - 1 = 3 / 4 * (β - 1) := by unfold cyc; ring
theorem contract2 (β : ℚ) : cyc 2 β - 1 / 5 = 3 / 8 * (β - 1 / 5) := by unfold cyc; ring
theorem contract3 (β : ℚ) : cyc 3 β - 1 / 13 = 3 / 16 * (β - 1 / 13) := by unfold cyc; ring

/-- Uniform form: `p = 1/(2^(v+1) - 3)` is fixed and `β - p` scales by `3/2^(v+1)`. -/
theorem contract (v : ℕ) (p β : ℚ) (hp : (2 ^ (v + 1) - 3) * p = 1) :
    cyc v β - p = 3 / 2 ^ (v + 1) * (β - p) := by
  unfold cyc
  have h2 : (2 : ℚ) ^ (v + 1) ≠ 0 := by positivity
  field_simp
  linear_combination (-1) * hp

theorem iterate_contract (v : ℕ) (p β : ℚ) (hp : (2 ^ (v + 1) - 3) * p = 1) (L : ℕ) :
    (cyc v)^[L] β - p = (3 / 2 ^ (v + 1)) ^ L * (β - p) := by
  induction L generalizing β with
  | zero => simp
  | succ L ih =>
    rw [Function.iterate_succ_apply, ih, contract v p β hp, pow_succ]; ring

lemma val_ratio (v L : ℕ) : padicValRat 2 ((3 / 2 ^ (v + 1) : ℚ) ^ L) = -((v + 1) * L : ℤ) := by
  have e : (3 / 2 ^ (v + 1) : ℚ) ^ L = ((3 ^ L : ℕ) : ℚ) / ((2 ^ ((v + 1) * L) : ℕ) : ℚ) := by
    push_cast; rw [div_pow, ← pow_mul]
  have h3 : ¬ 2 ∣ 3 ^ L :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp (Nat.Coprime.pow_right _ (by norm_num))
  rw [e, padicValRat.div (by positivity) (by positivity), padicValRat.of_nat, padicValRat.of_nat,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd h3]
  push_cast; ring

/-- Shadowing identity: `v₂(β - p) = (v+1)L + v₂(β_L - p)`. -/
theorem shadow_eq (v : ℕ) (p β : ℚ) (hp : (2 ^ (v + 1) - 3) * p = 1) (L : ℕ)
    (hne : (cyc v)^[L] β - p ≠ 0) :
    padicValRat 2 (β - p) = (v + 1) * L + padicValRat 2 ((cyc v)^[L] β - p) := by
  have e := iterate_contract v p β hp L
  have hr : (3 / 2 ^ (v + 1) : ℚ) ^ L ≠ 0 := by positivity
  have hb : β - p ≠ 0 := by
    intro h0; rw [h0, mul_zero] at e; exact hne e
  rw [e, padicValRat.mul hr hb, val_ratio]; ring

/-- Shadowing lemma: `L` consecutive `v'`-cycles ending `2`-adically off by at least one bit
force `v₂(β - p) ≥ (v'+1)L + 1`. -/
theorem shadow (v : ℕ) (p β : ℚ) (hp : (2 ^ (v + 1) - 3) * p = 1) (L : ℕ)
    (hne : (cyc v)^[L] β - p ≠ 0) (h1 : 1 ≤ padicValRat 2 ((cyc v)^[L] β - p)) :
    (v + 1) * L + 1 ≤ padicValRat 2 (β - p) := by
  rw [shadow_eq v p β hp L hne]; linarith

theorem shadow13 (β : ℚ) (L : ℕ) (hne : (cyc 3)^[L] β - 1 / 13 ≠ 0)
    (h1 : 1 ≤ padicValRat 2 ((cyc 3)^[L] β - 1 / 13)) :
    4 * L + 1 ≤ padicValRat 2 (β - 1 / 13) := by
  have := shadow 3 (1 / 13) β (by norm_num) L hne h1; push_cast at this; linarith

theorem shadow5 (β : ℚ) (L : ℕ) (hne : (cyc 2)^[L] β - 1 / 5 ≠ 0)
    (h1 : 1 ≤ padicValRat 2 ((cyc 2)^[L] β - 1 / 5)) :
    3 * L + 1 ≤ padicValRat 2 (β - 1 / 5) := by
  have := shadow 2 (1 / 5) β (by norm_num) L hne h1; push_cast at this; linarith

theorem shadow1 (β : ℚ) (L : ℕ) (hne : (cyc 1)^[L] β - 1 ≠ 0)
    (h1 : 1 ≤ padicValRat 2 ((cyc 1)^[L] β - 1)) :
    2 * L + 1 ≤ padicValRat 2 (β - 1) := by
  have := shadow 1 1 β (by norm_num) L hne h1; push_cast at this; linarith

/-- State form of one cycle: `2^(v+1) c' = c - 3^k` (the lower at level `k + 1`) gives
`d c + 3^(k+1) = 2^(v+1) (d c' + 3^k)` when `d + 3 = 2^(v+1)`. -/
theorem state_step (v d k : ℕ) (hd : d + 3 = 2 ^ (v + 1)) (c c' : ℤ)
    (h : 2 ^ (v + 1) * c' = c - 3 ^ k) :
    d * c + 3 ^ (k + 1) = 2 ^ (v + 1) * (d * c' + 3 ^ k) := by
  have hd' : ((d : ℤ) + 3) = 2 ^ (v + 1) := by exact_mod_cast hd
  rw [pow_succ]; linear_combination (d : ℤ) * (-h) + 3 ^ k * hd'

/-- State form of the shadowing lemma: `L` consecutive `v'`-cycles from `(k + L, c 0)` down
to `(k, c L)` with `c L` odd give `2^((v'+1)L + 1) ∣ d c₀ + 3^(k+L)`. -/
theorem state_shadow (v d k L : ℕ) (hd : d + 3 = 2 ^ (v + 1)) (c : ℕ → ℤ)
    (h : ∀ t < L, 2 ^ (v + 1) * c (t + 1) = c t - 3 ^ (k + L - t - 1))
    (hodd : Odd (c L)) :
    (2 : ℤ) ^ ((v + 1) * L + 1) ∣ d * c 0 + 3 ^ (k + L) := by
  have key : ∀ t ≤ L, d * c (L - t) + 3 ^ (k + t) = 2 ^ ((v + 1) * t) * (d * c L + 3 ^ k) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have s := state_step v d (k + t) hd (c (L - (t + 1))) (c (L - t)) (by
        have := h (L - (t + 1)) (by omega)
        rw [show L - (t + 1) + 1 = L - t by omega,
          show k + L - (L - (t + 1)) - 1 = k + t by omega] at this
        exact this)
      rw [show k + (t + 1) = k + t + 1 by ring, s, ih (by omega), mul_add, pow_add]
      ring
  have k0 := key L le_rfl
  rw [Nat.sub_self] at k0
  rw [k0, pow_add, pow_one]
  apply mul_dvd_mul_left
  have hdodd : Odd (d : ℤ) := by
    obtain ⟨e, he⟩ : 2 ∣ 2 ^ (v + 1) := dvd_pow_self 2 (by omega)
    exact ⟨(d / 2 : ℕ), by push_cast; omega⟩
  exact (Odd.add_odd (hdodd.mul hodd) (Odd.pow (by decide))).two_dvd

end CollatzConjecture.ThresholdFourDangerousCycles
