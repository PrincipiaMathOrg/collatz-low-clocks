import Mathlib

/-!
# Convex rank vectors under a rotation: an upper bound for the oscillation

Setting (two-level cycle notes n-87a4d9ef0f, n-e4d115cfce): a positive sequence `ζ : ℤ → ℝ`,
periodic with period `K`, such that `R j = lam ^ j * ζ j` is convex in `j`
(`2 * lam * ζ j ≤ lam ^ 2 * ζ (j + 1) + ζ (j - 1)` is that convexity divided by `lam ^ (j - 1)`),
and such that one travel step `j ↦ j + S` raises `ζ` by at most `c`.

For a two-level `3x+1` cycle take `ζ j = Y_j / 2 ^ (j / K)` in rank order, `lam = 2 ^ (1 / K)`
and `c = 2 / 3`; convexity of `Y` is `TwoLevelSetup.cycle_convexity`.

Results.
* `blunt`: at a maximum `j` of `ζ`, `ζ (j + m) ≥ ζ j * (1 - m ^ 2 * (lam - 1) ^ 2)` for all `m`.
* `cover`: for coprime `p, q` with `q > 0`, the multiples `l * S`, `0 ≤ l < q`, come within
  `(K + 2 (q - 1) |q S - p K|) / (2 q)` of every residue modulo `K`.
* `osc_le`: hence `max ζ - ζ j0 ≤ (q - 1) c + (max ζ) (lam - 1) ^ 2 W ^ 2` whenever
  `K + 2 (q - 1) |q S - p K| ≤ 2 q W`.
-/

namespace CollatzConjecture.ConvexRotationOsc

/-- Bernoulli's inequality in the form used below. -/
theorem bern (a : ℝ) (ha : -1 ≤ a) : ∀ n : ℕ, 1 + (n : ℝ) * a ≤ (1 + a) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bern a ha n
    have h1 : (0 : ℝ) ≤ 1 + a := by linarith
    have h2 : (1 + (n : ℝ) * a) * (1 + a) ≤ (1 + a) ^ n * (1 + a) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : (0 : ℝ) ≤ (n : ℝ) * (a * a) :=
      mul_nonneg (Nat.cast_nonneg n) (mul_self_nonneg a)
    have h4 : (1 + a) ^ (n + 1) = (1 + a) ^ n * (1 + a) := by ring
    rw [h4]
    push_cast
    nlinarith [h2, h3]

/-- Forward chords of a convex sequence, written for `f n = ζ (j + n)`. -/
theorem fwd_nat {lam : ℝ} (hl0 : 0 < lam) (f : ℕ → ℝ) (c : ℝ)
    (hc : c ≤ lam * f 1 - f 0)
    (hf : ∀ n, 2 * lam * f (n + 1) ≤ lam ^ 2 * f (n + 1 + 1) + f n) :
    ∀ n : ℕ, f 0 + (n : ℝ) * c ≤ lam ^ n * f n := by
  have slope : ∀ n : ℕ, c ≤ lam ^ (n + 1) * f (n + 1) - lam ^ n * f n := by
    intro n
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      have key := mul_le_mul_of_nonneg_left (hf n) (pow_pos hl0 n).le
      have e1 : lam ^ (n + 1) = lam ^ n * lam := by ring
      have e2 : lam ^ (n + 1 + 1) = lam ^ n * lam ^ 2 := by ring
      rw [e1] at ih
      rw [e1, e2]
      nlinarith [key, ih]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have s := slope n
    push_cast
    linarith [ih, s]

/-- Backward chords of a convex sequence, written for `g n = ζ (j - n)`. -/
theorem bwd_nat {lam : ℝ} (hl0 : 0 < lam) (g : ℕ → ℝ) (c : ℝ)
    (hc : lam * c ≤ g 1 - lam * g 0)
    (hg : ∀ n, 2 * lam * g (n + 1) ≤ lam ^ 2 * g n + g (n + 1 + 1)) :
    ∀ n : ℕ, lam ^ n * (g 0 + (n : ℝ) * c) ≤ g n := by
  have slope : ∀ n : ℕ, lam ^ (n + 1) * c ≤ g (n + 1) - lam * g n := by
    intro n
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      have h := hg n
      have key := mul_le_mul_of_nonneg_left ih hl0.le
      have e2 : lam ^ (n + 1 + 1) = lam * lam ^ (n + 1) := by ring
      rw [e2]
      nlinarith [key, h]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have s := slope n
    have key := mul_le_mul_of_nonneg_left ih hl0.le
    have e1 : lam ^ (n + 1) = lam * lam ^ n := by ring
    rw [e1] at s
    rw [e1]
    push_cast
    nlinarith [key, s]

/-- **A maximum of `ζ` is blunt**: convexity of `lam ^ j * ζ j` keeps `ζ` within
`ζ j * m ^ 2 * (lam - 1) ^ 2` of its maximum at distance `m`. -/
theorem blunt {lam : ℝ} (hlam : 1 < lam) {ζ : ℤ → ℝ} (hpos : ∀ j, 0 < ζ j)
    (hconv : ∀ j, 2 * lam * ζ j ≤ lam ^ 2 * ζ (j + 1) + ζ (j - 1))
    (j : ℤ) (hmax : ∀ i, ζ i ≤ ζ j) (m : ℤ) :
    ζ j * (1 - (m : ℝ) ^ 2 * (lam - 1) ^ 2) ≤ ζ (j + m) := by
  have hl0 : 0 < lam := by linarith
  have hz : 0 < ζ j := hpos j
  have hconvj := hconv j
  rcases le_total 0 m with hm | hm
  · -- forward: `m = n`
    obtain ⟨n, hnm⟩ : ∃ n : ℕ, (n : ℤ) = m := ⟨m.toNat, Int.toNat_of_nonneg hm⟩
    subst hnm
    have hι : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hl0.ne'
    have hι0 : 0 < lam⁻¹ := inv_pos.mpr hl0
    have hι1 : lam⁻¹ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlam.le hι0.le
      nlinarith [this, hι]
    have hμ0 : 0 ≤ 1 - lam⁻¹ := by linarith
    have hμ1 : 1 - lam⁻¹ ≤ lam - 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlam.le) hμ0, hι]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have c0 : ζ j * (1 - lam⁻¹) ≤ lam * ζ (j + 1) - ζ j := by
      have hm1 := hmax (j - 1)
      have h' : 2 * lam * ζ j ≤ lam ^ 2 * ζ (j + 1) + ζ j := by linarith
      have h'' := mul_le_mul_of_nonneg_left h' hι0.le
      have a1 : lam⁻¹ * (lam ^ 2 * ζ (j + 1) + ζ j)
          = lam * lam⁻¹ * (lam * ζ (j + 1)) + lam⁻¹ * ζ j := by ring
      have a2 : lam⁻¹ * (2 * lam * ζ j) = lam * lam⁻¹ * (2 * ζ j) := by ring
      rw [a1, a2, hι] at h''
      linarith
    have F := fwd_nat hl0 (fun k : ℕ => ζ (j + (k : ℤ))) (ζ j * (1 - lam⁻¹))
      (by simpa using c0)
      (by
        intro k
        have h := hconv (j + ((k + 1 : ℕ) : ℤ))
        have e1 : j + ((k + 1 : ℕ) : ℤ) + 1 = j + ((k + 1 + 1 : ℕ) : ℤ) := by omega
        have e2 : j + ((k + 1 : ℕ) : ℤ) - 1 = j + (k : ℤ) := by omega
        rw [e1, e2] at h
        exact h) n
    have F' : ζ j + (n : ℝ) * (ζ j * (1 - lam⁻¹)) ≤ lam ^ n * ζ (j + (n : ℤ)) := by
      simpa using F
    have hpow : lam⁻¹ ^ n * lam ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hl0.ne', one_pow]
    have hιn : 0 ≤ lam⁻¹ ^ n := pow_nonneg hι0.le n
    have G := mul_le_mul_of_nonneg_left F' hιn
    have G' : lam⁻¹ ^ n * (ζ j + (n : ℝ) * (ζ j * (1 - lam⁻¹))) ≤ ζ (j + (n : ℤ)) := by
      calc lam⁻¹ ^ n * (ζ j + (n : ℝ) * (ζ j * (1 - lam⁻¹)))
          ≤ lam⁻¹ ^ n * (lam ^ n * ζ (j + (n : ℤ))) := G
        _ = (lam⁻¹ ^ n * lam ^ n) * ζ (j + (n : ℤ)) := by ring
        _ = ζ (j + (n : ℤ)) := by rw [hpow, one_mul]
    have B := bern (lam⁻¹ - 1) (by linarith) n
    have B' : 1 + (n : ℝ) * (lam⁻¹ - 1) ≤ lam⁻¹ ^ n := by
      have e : (1 : ℝ) + (lam⁻¹ - 1) = lam⁻¹ := by ring
      rw [e] at B
      exact B
    have p1 : 0 ≤ 1 + (n : ℝ) * (1 - lam⁻¹) := add_nonneg zero_le_one (mul_nonneg hn0 hμ0)
    have p2 : (1 + (n : ℝ) * (1 - lam⁻¹)) * (1 - (n : ℝ) * (1 - lam⁻¹))
        ≤ (1 + (n : ℝ) * (1 - lam⁻¹)) * lam⁻¹ ^ n := by
      refine mul_le_mul_of_nonneg_left ?_ p1
      linarith [B']
    have p3 : ζ j * ((1 + (n : ℝ) * (1 - lam⁻¹)) * lam⁻¹ ^ n) ≤ ζ (j + (n : ℤ)) := by
      have e : lam⁻¹ ^ n * (ζ j + (n : ℝ) * (ζ j * (1 - lam⁻¹)))
          = ζ j * ((1 + (n : ℝ) * (1 - lam⁻¹)) * lam⁻¹ ^ n) := by ring
      rw [← e]
      exact G'
    have step1 : ζ j * ((1 + (n : ℝ) * (1 - lam⁻¹)) * (1 - (n : ℝ) * (1 - lam⁻¹)))
        ≤ ζ (j + (n : ℤ)) :=
      le_trans (mul_le_mul_of_nonneg_left p2 hz.le) p3
    have q1 : (1 - lam⁻¹) ^ 2 ≤ (lam - 1) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hμ1) (add_nonneg (sub_nonneg.mpr hlam.le) hμ0)]
    have q2 : (n : ℝ) ^ 2 * (1 - lam⁻¹) ^ 2 ≤ (n : ℝ) ^ 2 * (lam - 1) ^ 2 :=
      mul_le_mul_of_nonneg_left q1 (sq_nonneg _)
    have step2 : ζ j * (1 - (n : ℝ) ^ 2 * (lam - 1) ^ 2)
        ≤ ζ j * ((1 + (n : ℝ) * (1 - lam⁻¹)) * (1 - (n : ℝ) * (1 - lam⁻¹))) := by
      refine mul_le_mul_of_nonneg_left ?_ hz.le
      nlinarith [q2]
    have ec : (((n : ℤ)) : ℝ) = (n : ℝ) := by norm_cast
    rw [ec]
    exact le_trans step2 step1
  · -- backward: `m = -n`
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = -m := ⟨(-m).toNat, Int.toNat_of_nonneg (neg_nonneg.mpr hm)⟩
    have hmn : m = -(n : ℤ) := by linarith
    subst hmn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have c0 : lam * (-(lam - 1) * ζ j) ≤ ζ (j - 1) - lam * ζ j := by
      nlinarith [mul_le_mul_of_nonneg_left (hmax (j + 1)) (sq_nonneg lam), hconvj]
    have G := bwd_nat hl0 (fun k : ℕ => ζ (j - (k : ℤ))) (-(lam - 1) * ζ j)
      (by simpa using c0)
      (by
        intro k
        have h := hconv (j - ((k + 1 : ℕ) : ℤ))
        have e1 : j - ((k + 1 : ℕ) : ℤ) + 1 = j - (k : ℤ) := by omega
        have e2 : j - ((k + 1 : ℕ) : ℤ) - 1 = j - ((k + 1 + 1 : ℕ) : ℤ) := by omega
        rw [e1, e2] at h
        exact h) n
    have G' : lam ^ n * (ζ j + (n : ℝ) * (-(lam - 1) * ζ j)) ≤ ζ (j - (n : ℤ)) := by
      simpa using G
    have eidx : j + -(n : ℤ) = j - (n : ℤ) := by ring
    have ec : ((-(n : ℤ) : ℤ) : ℝ) = -(n : ℝ) := by simp
    rw [eidx, ec]
    have esq : (-(n : ℝ)) ^ 2 = (n : ℝ) ^ 2 := by ring
    rw [esq]
    by_cases hcase : (n : ℝ) * (lam - 1) ≤ 1
    · have B := bern (lam - 1) (by linarith) n
      have B' : 1 + (n : ℝ) * (lam - 1) ≤ lam ^ n := by
        have e : (1 : ℝ) + (lam - 1) = lam := by ring
        rw [e] at B
        exact B
      have p1 : 0 ≤ 1 - (n : ℝ) * (lam - 1) := by linarith
      have p2 : (1 + (n : ℝ) * (lam - 1)) * (1 - (n : ℝ) * (lam - 1))
          ≤ lam ^ n * (1 - (n : ℝ) * (lam - 1)) :=
        mul_le_mul_of_nonneg_right B' p1
      have p3 := mul_le_mul_of_nonneg_left p2 hz.le
      have e : ζ j * (lam ^ n * (1 - (n : ℝ) * (lam - 1)))
          = lam ^ n * (ζ j + (n : ℝ) * (-(lam - 1) * ζ j)) := by ring
      rw [e] at p3
      have e' : ζ j * (1 - (n : ℝ) ^ 2 * (lam - 1) ^ 2)
          = ζ j * ((1 + (n : ℝ) * (lam - 1)) * (1 - (n : ℝ) * (lam - 1))) := by ring
      rw [e']
      exact le_trans p3 G'
    · have hx : 1 < (n : ℝ) * (lam - 1) := not_le.mp hcase
      have hx2 : 1 < ((n : ℝ) * (lam - 1)) ^ 2 := by nlinarith [hx]
      have e : (n : ℝ) ^ 2 * (lam - 1) ^ 2 = ((n : ℝ) * (lam - 1)) ^ 2 := by ring
      rw [e]
      have hneg : ζ j * (1 - ((n : ℝ) * (lam - 1)) ^ 2) ≤ 0 := by
        nlinarith [mul_pos hz (sub_pos.mpr hx2)]
      exact le_trans hneg (hpos _).le

/-- **Covering by the first `q` multiples of `S`.** -/
theorem cover {K S p q : ℤ} (hK : 0 < K) (hq : 0 < q) (hcop : IsCoprime p q) (r : ℤ) :
    ∃ l n k : ℤ, 0 ≤ l ∧ l < q ∧ l * S = r + n + k * K ∧
      2 * q * |n| ≤ K + 2 * (q - 1) * |q * S - p * K| := by
  obtain ⟨a, b, hab⟩ := hcop
  have h2K : (0 : ℤ) < 2 * K := by linarith
  obtain ⟨μ, ρ, hρ0, hρ1, hMμ⟩ : ∃ μ ρ : ℤ, 0 ≤ ρ ∧ ρ < 2 * K ∧
      ρ + 2 * K * μ = 2 * (r * q) + K :=
    ⟨(2 * (r * q) + K) / (2 * K), (2 * (r * q) + K) % (2 * K),
      Int.emod_nonneg _ h2K.ne', Int.emod_lt_of_pos _ h2K,
      Int.emod_add_mul_ediv _ _⟩
  obtain ⟨t, l, hl0, hl1, hld⟩ : ∃ t l : ℤ, 0 ≤ l ∧ l < q ∧ l + q * t = μ * a :=
    ⟨(μ * a) / q, (μ * a) % q, Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq,
      Int.emod_add_mul_ediv _ _⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = l * S - r + (μ * b + t * p) * K := ⟨_, rfl⟩
  refine ⟨l, n, -(μ * b + t * p), hl0, hl1, (by rw [hn]; ring), ?_⟩
  have hqn : q * n = l * (q * S - p * K) - (r * q - μ * K) := by
    rw [hn]
    linear_combination (K * p) * hld + (K * μ) * hab
  have h2 : 2 * (r * q - μ * K) = ρ - K := by
    linear_combination (-1 : ℤ) * hMμ
  have hl1' : l ≤ q - 1 := by omega
  have hΔ1 : l * (q * S - p * K) ≤ (q - 1) * |q * S - p * K| := by
    have u1 := mul_le_mul_of_nonneg_left (le_abs_self (q * S - p * K)) hl0
    have u2 := mul_le_mul_of_nonneg_right hl1' (abs_nonneg (q * S - p * K))
    linarith
  have hΔ2 : -((q - 1) * |q * S - p * K|) ≤ l * (q * S - p * K) := by
    have u1 := mul_le_mul_of_nonneg_left (neg_abs_le (q * S - p * K)) hl0
    have u2 := mul_le_mul_of_nonneg_right hl1' (abs_nonneg (q * S - p * K))
    linarith
  have h2q : (0 : ℤ) < 2 * q := by linarith
  have eabs : 2 * q * |n| = |2 * q * n| := by
    rw [abs_mul, abs_of_pos h2q]
  rw [eabs, abs_le]
  constructor
  · nlinarith [hqn, h2, hΔ1, hΔ2, hρ0, hρ1]
  · nlinarith [hqn, h2, hΔ1, hΔ2, hρ0, hρ1]

/-- **Oscillation bound.** Positive `K`-periodic `ζ` with `lam ^ j * ζ j` convex and travel steps
`ζ (j + S) ≤ ζ j + c`. For every reduced `p / q` and every `W` with
`K + 2 (q - 1) |q S - p K| ≤ 2 q W`:
`ζ j1 - ζ j0 ≤ (q - 1) c + ζ j1 (lam - 1)^2 W^2` at a maximum `j1` and any `j0`. -/
theorem osc_le {K S p q : ℤ} (hK : 0 < K) (hq : 0 < q) (hcop : IsCoprime p q)
    {lam c W : ℝ} (hlam : 1 < lam) (hc : 0 ≤ c) {ζ : ℤ → ℝ}
    (hpos : ∀ j, 0 < ζ j)
    (hconv : ∀ j, 2 * lam * ζ j ≤ lam ^ 2 * ζ (j + 1) + ζ (j - 1))
    (hper : ∀ j, ζ (j + K) = ζ j)
    (hstep : ∀ j, ζ (j + S) ≤ ζ j + c)
    (hW : (K : ℝ) + 2 * ((q : ℝ) - 1) * |(q : ℝ) * S - p * K| ≤ 2 * q * W)
    (j0 j1 : ℤ) (hmax : ∀ i, ζ i ≤ ζ j1) :
    ζ j1 - ζ j0 ≤ ((q : ℝ) - 1) * c + ζ j1 * (lam - 1) ^ 2 * W ^ 2 := by
  obtain ⟨l, n, k, hl0, hl1, hEq, hn⟩ := cover (S := S) hK hq hcop (j1 - j0)
  have per : ∀ (a : ℕ) (j : ℤ), ζ (j + (a : ℤ) * K) = ζ j := by
    intro a
    induction a with
    | zero => intro j; simp
    | succ a ih =>
      intro j
      have e : j + ((a + 1 : ℕ) : ℤ) * K = (j + (a : ℤ) * K) + K := by
        push_cast; ring
      rw [e, hper, ih]
  have perZ : ∀ (k j : ℤ), ζ (j + k * K) = ζ j := by
    intro k j
    rcases le_total 0 k with hk | hk
    · obtain ⟨a, hak⟩ : ∃ a : ℕ, (a : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk⟩
      subst hak
      exact per a j
    · obtain ⟨a, hak⟩ : ∃ a : ℕ, (a : ℤ) = -k :=
        ⟨(-k).toNat, Int.toNat_of_nonneg (neg_nonneg.mpr hk)⟩
      have hka : k = -(a : ℤ) := by linarith
      subst hka
      have := per a (j + -(a : ℤ) * K)
      have e : j + -(a : ℤ) * K + (a : ℤ) * K = j := by ring
      rw [e] at this
      exact this.symm
  have steps : ∀ (a : ℕ) (j : ℤ), ζ (j + (a : ℤ) * S) ≤ ζ j + (a : ℝ) * c := by
    intro a
    induction a with
    | zero => intro j; simp
    | succ a ih =>
      intro j
      have e : j + ((a + 1 : ℕ) : ℤ) * S = (j + (a : ℤ) * S) + S := by
        push_cast; ring
      have h1 := hstep (j + (a : ℤ) * S)
      have h2 := ih j
      rw [e]
      push_cast
      linarith
  obtain ⟨a, hal⟩ : ∃ a : ℕ, (a : ℤ) = l := ⟨l.toNat, Int.toNat_of_nonneg hl0⟩
  subst hal
  have hs := steps a j0
  have hidx : j0 + (a : ℤ) * S = j1 + n + k * K := by linarith [hEq]
  rw [hidx, perZ k (j1 + n)] at hs
  have hb := blunt hlam hpos hconv j1 hmax n
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have haq : (a : ℝ) + 1 ≤ (q : ℝ) := by
    have h : (a : ℤ) + 1 ≤ q := by omega
    exact_mod_cast h
  have hnR : 2 * (q : ℝ) * |(n : ℝ)| ≤ (K : ℝ) + 2 * ((q : ℝ) - 1) * |(q : ℝ) * S - p * K| := by
    exact_mod_cast hn
  have hnW : |(n : ℝ)| ≤ W := by
    by_contra h
    have h' : W < |(n : ℝ)| := not_le.mp h
    have := mul_lt_mul_of_pos_left h' (by linarith : (0 : ℝ) < 2 * (q : ℝ))
    linarith
  have h0 : 0 ≤ |(n : ℝ)| := abs_nonneg _
  have hn2 : (n : ℝ) ^ 2 ≤ W ^ 2 := by
    have := mul_le_mul hnW hnW h0 (le_trans h0 hnW)
    nlinarith [this, sq_abs (n : ℝ)]
  have hz : 0 ≤ ζ j1 * (lam - 1) ^ 2 := mul_nonneg (hpos j1).le (sq_nonneg _)
  have t1 : ζ j1 * (lam - 1) ^ 2 * (n : ℝ) ^ 2 ≤ ζ j1 * (lam - 1) ^ 2 * W ^ 2 :=
    mul_le_mul_of_nonneg_left hn2 hz
  have t2 : (a : ℝ) * c ≤ ((q : ℝ) - 1) * c :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  nlinarith [hb, hs, t1, t2]

end CollatzConjecture.ConvexRotationOsc
