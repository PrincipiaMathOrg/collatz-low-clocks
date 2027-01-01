import Mathlib

/-!
# Anti-absorbing collision dynamics and renewal accounting

Standalone formalization of the proved mechanisms in think108
(`worker-w10a-think108/REPORT.md`, §§2–3), for Principia Collatz Lean part
`lean-45817f0595ee` "Formalize anti-absorbing renewal".

Setting: two copies evolve by branch steps `E' = (mE + c)/2` with multiplier
`m ∈ {1, 3}` (in fact any odd `m` works below).  For the difference
`D = E₁ - E₂` and `Δc = c₁ - c₂`, equal multipliers give `2D' = mD + Δc`.
Collision mod 512 is `512 ∣ D`, i.e. `v₂(D) ≥ 9`.

What is proved here:

* Exact 2-adic valuation (`Exact2`) is preserved by odd multipliers, and the
  valuation of a sum is the minimum of the valuations when they differ.
* Equal-multiplier step: if `v₂(Δc) > v₂(D)` (in particular `Δc = 0`) then
  `v₂(D') = v₂(D) - 1`; if `v₂(Δc) = w < v₂(D)` then `v₂(D') = w - 1`.
  So `v₂(D)` never climbs gradually: it strictly drops unless there is an
  exact cancellation.
* Cancellation is necessary for persistence: if `v₂(D) = v` and `2^v ∣ D'`
  then `v₂(Δc) = v` exactly and `mD + Δc ≡ 0 (mod 2^(v+1))`.
* Anti-absorbing: exact valuation 9 with `Δc = 0` exits collision in one
  step (examples `D = 512 ↦ 768` for `m = 3`, `↦ 256` for `m = 1`), and
  iterated `Δc = 0` steps drop the valuation by exactly one per step, so
  residence in collision without cancellation/re-entry is at most `v - 8`
  steps.  Only the exact diagonal `D = 0, Δc = 0` is absorbing.
* Same-sign cancellation at collision level forces `128 ∣ (k₁ - k₂)`:
  `Δc = ±3^a(3^n - 1)` with `v₂(Δc) = 9` implies `512 ∣ 3^n - 1`, and the
  order of `3` mod 512 is 128.  Also `n` odd gives `v₂(3^n - 1) = 1`
  (the LTE depth function `s(n)` at odd `n`).
* Unequal multipliers: `2D' = 2E₁ + (D + Δc)` (resp. `-2E₂ + (D + Δc)`), so
  collision after an unequal step is a condition on the absolute residue of
  one copy, not on `D` alone: `512 ∣ D' ↔ 1024 ∣ 2E₁ + D + Δc`.
* Deep states: starting from `E = 2^(L+9)` with `Δc = 0` steps, every branch
  path still has `512 ∣ E_L`.  Hence no abstract doubled-system Lyapunov /
  finite-block norm can work; entry spread of the reachable measure is
  necessary (think108 §2.3).
* Renewal accounting: from `C_{t+1} = p_t C_t + e_t (1 - C_t)` with uniform
  `e_t ≤ e* ≤ p* < 1`, `p_t ≤ p*`, one gets
  `C_{T+n} ≤ e*/(1 - p* + e*) + (p* - e*)^n`, and the targets
  `(e*, p*) = (0.0032, 0.20)` and `(0.0030, 0.25)` both give the limiting
  constant `1/251 ≈ 0.003984`.

What is NOT proved: the uniform entry bound `e_t ≤ e*` and persistence bound
`p_t ≤ p*` for the actual reachable measure `μ_t` (these are the
equidistribution / diagonal-atom-decay content, think108 §§4–6), the
collision bound `C_t ≤ 0.00395`, and consequently neither
`noDivergentOrbit` nor `noNontrivialCycle` is discharged.  No callback claim
is made.
-/

namespace CollatzConjecture.AntiAbsorbingRenewal

/-- `Exact2 v n` says `n` has exact 2-adic valuation `v`:
`2^v ∣ n` but `2^(v+1) ∤ n`.  (In particular `n ≠ 0`.) -/
def Exact2 (v : ℕ) (n : ℤ) : Prop :=
  (2 : ℤ) ^ v ∣ n ∧ ¬ (2 : ℤ) ^ (v + 1) ∣ n

/-- Constructor: `n = 2^v * a` with `a` odd has exact valuation `v`. -/
theorem exact2_of_factor {v : ℕ} {n a : ℤ} (h : n = (2 : ℤ) ^ v * a)
    (ha : ¬ (2 : ℤ) ∣ a) : Exact2 v n := by
  refine ⟨⟨a, h⟩, ?_⟩
  rintro ⟨e, he⟩
  apply ha
  use e
  have hcancel : (2 : ℤ) ^ v * a = (2 : ℤ) ^ v * (2 * e) := by
    rw [← h, he, pow_succ]
    ring
  exact mul_left_cancel₀ (pow_ne_zero v (by norm_num)) hcancel

/-- Destructor: exact valuation `v` means `n = 2^v * a` with `a` odd. -/
theorem exists_factor_of_exact2 {v : ℕ} {n : ℤ} (h : Exact2 v n) :
    ∃ a : ℤ, n = (2 : ℤ) ^ v * a ∧ ¬ (2 : ℤ) ∣ a := by
  obtain ⟨a, ha⟩ := h.1
  refine ⟨a, ha, ?_⟩
  rintro ⟨e, he⟩
  apply h.2
  use e
  rw [ha, he, pow_succ]
  ring

/-- Odd multipliers preserve exact 2-adic valuation. -/
theorem exact2_odd_mul {v : ℕ} {m n : ℤ} (hm : ¬ (2 : ℤ) ∣ m)
    (h : Exact2 v n) : Exact2 v (m * n) := by
  obtain ⟨a, ha, haodd⟩ := exists_factor_of_exact2 h
  apply exact2_of_factor (a := m * a)
  · rw [ha]; ring
  · intro hdvd
    have hprime : Prime (2 : ℤ) := by norm_num
    rcases hprime.dvd_mul.mp hdvd with h1 | h1
    · exact hm h1
    · exact haodd h1

/-- Adding a multiple of `2^(v+1)` does not change exact valuation `v`. -/
theorem exact2_add_dvd_succ {v : ℕ} {x y : ℤ} (hx : Exact2 v x)
    (hy : (2 : ℤ) ^ (v + 1) ∣ y) : Exact2 v (x + y) := by
  obtain ⟨a, ha, haodd⟩ := exists_factor_of_exact2 hx
  obtain ⟨b, hb⟩ := hy
  apply exact2_of_factor (a := a + 2 * b)
  · rw [ha, hb, pow_succ]; ring
  · intro hdvd
    apply haodd
    obtain ⟨e, he⟩ := hdvd
    use e - b
    linarith

/-- The valuation of a sum is the minimum when the valuations differ. -/
theorem exact2_add_of_lt {w v : ℕ} {x y : ℤ} (hx : Exact2 w x)
    (hy : Exact2 v y) (h : w < v) : Exact2 w (x + y) := by
  apply exact2_add_dvd_succ hx
  exact dvd_trans (pow_dvd_pow 2 h) hy.1

/-- Halving drops exact valuation by exactly one. -/
theorem exact2_half {v : ℕ} {n D' : ℤ} (hv : 1 ≤ v) (hn : Exact2 v n)
    (h : 2 * D' = n) : Exact2 (v - 1) D' := by
  obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨a, ha, haodd⟩ := exists_factor_of_exact2 hn
  apply exact2_of_factor (a := a) _ haodd
  have hpow : (2 : ℤ) ^ (u + 1) = 2 * (2 : ℤ) ^ u := by
    rw [pow_succ']
  have h2 : 2 * D' = 2 * ((2 : ℤ) ^ u * a) := by
    rw [h, ha, hpow]; ring
  exact mul_left_cancel₀ (by norm_num) h2

/-- Equal-multiplier step, non-cancelling case `2^(v+1) ∣ Δc`
(in particular `Δc = 0`): the valuation drops by exactly one. -/
theorem exact2_step_drop {v : ℕ} {m D Dc D' : ℤ} (hv : 1 ≤ v)
    (hm : ¬ (2 : ℤ) ∣ m) (hD : Exact2 v D) (hDc : (2 : ℤ) ^ (v + 1) ∣ Dc)
    (hstep : 2 * D' = m * D + Dc) : Exact2 (v - 1) D' := by
  apply exact2_half hv _ hstep
  exact exact2_add_dvd_succ (exact2_odd_mul hm hD) hDc

/-- Equal-multiplier step, low-`Δc` case `v₂(Δc) = w < v₂(D)`:
the new valuation is `w - 1 ≤ v - 2`.  The valuation cannot climb. -/
theorem exact2_step_low {w v : ℕ} {m D Dc D' : ℤ} (hw : 1 ≤ w) (hwl : w < v)
    (hm : ¬ (2 : ℤ) ∣ m) (hD : Exact2 v D) (hDc : Exact2 w Dc)
    (hstep : 2 * D' = m * D + Dc) : Exact2 (w - 1) D' := by
  apply exact2_half hw _ hstep
  have hsum : Exact2 w (Dc + m * D) :=
    exact2_add_of_lt hDc (exact2_odd_mul hm hD) hwl
  rwa [add_comm] at hsum

/-- Cancellation is necessary for persistence: if `v₂(D) = v` and the next
difference still satisfies `2^v ∣ D'`, then `v₂(Δc) = v` exactly and
`mD + Δc ≡ 0 (mod 2^(v+1))`. -/
theorem cancellation_necessary {v : ℕ} {m D Dc D' : ℤ} (hm : ¬ (2 : ℤ) ∣ m)
    (hD : Exact2 v D) (hstep : 2 * D' = m * D + Dc)
    (hkeep : (2 : ℤ) ^ v ∣ D') :
    Exact2 v Dc ∧ (2 : ℤ) ^ (v + 1) ∣ (m * D + Dc) := by
  have hsucc : (2 : ℤ) ^ (v + 1) ∣ (m * D + Dc) := by
    rw [← hstep]
    obtain ⟨e, he⟩ := hkeep
    use e
    rw [he, pow_succ]; ring
  have hmd : Exact2 v (m * D) := exact2_odd_mul hm hD
  refine ⟨⟨?_, ?_⟩, hsucc⟩
  · have hDc : Dc = (m * D + Dc) - m * D := by ring
    rw [hDc]
    exact dvd_sub (dvd_trans (pow_dvd_pow 2 (Nat.le_succ v)) hsucc)
      (dvd_mul_of_dvd_right hD.1 m)
  · intro hDc
    apply hmd.2
    have hmD : m * D = (m * D + Dc) - Dc := by ring
    rw [hmD]
    exact dvd_sub hsucc hDc

/-- Anti-absorbing: exact valuation 9 (barely colliding mod 512) with
`Δc = 0` exits collision in one equal-multiplier step, for any odd `m`. -/
theorem anti_absorbing {m D D' : ℤ} (hm : ¬ (2 : ℤ) ∣ m) (hD : Exact2 9 D)
    (hstep : 2 * D' = m * D) : ¬ (512 : ℤ) ∣ D' := by
  have h8 : Exact2 (9 - 1) D' :=
    exact2_step_drop (Dc := 0) (by norm_num) hm hD (by simp) (by simpa using hstep)
  intro hdvd
  apply h8.2
  have h512 : (512 : ℤ) = (2 : ℤ) ^ (9 - 1 + 1) := by norm_num
  rwa [h512] at hdvd

/-- The concrete anti-absorbing example: `D = 512`, `k₁ = k₂ = 0`, both even.
OO/OO (`m = 3`) gives `D' = 768`; EE/EE (`m = 1`) gives `D' = 256`;
neither is colliding mod 512. -/
theorem anti_absorbing_example :
    2 * (768 : ℤ) = 3 * 512 ∧ ¬ (512 : ℤ) ∣ 768 ∧
    2 * (256 : ℤ) = 1 * 512 ∧ ¬ (512 : ℤ) ∣ 256 := by
  refine ⟨by norm_num, by decide, by norm_num, by decide⟩

/-- The exact diagonal is absorbing: `D = 0` and `Δc = 0` give `D' = 0`.
By `anti_absorbing`, this (with identical branches thereafter) is the only
absorbing configuration at collision level. -/
theorem diagonal_absorbing {m D Dc D' : ℤ} (hD : D = 0) (hDc : Dc = 0)
    (hstep : 2 * D' = m * D + Dc) : D' = 0 := by
  rw [hD, hDc] at hstep
  linarith

/-- Iterated `Δc = 0` steps drop the exact valuation by exactly one per
step: from `v₂(D₀) = v`, after `n ≤ v` steps `v₂(Dₙ) = v - n`. -/
theorem exact2_iterate {D m : ℕ → ℤ} (hm : ∀ n, ¬ (2 : ℤ) ∣ m n)
    (hstep : ∀ n, 2 * D (n + 1) = m n * D n) :
    ∀ (n v : ℕ), Exact2 v (D 0) → n ≤ v → Exact2 (v - n) (D n) := by
  intro n
  induction n with
  | zero => intro v hD _; simpa using hD
  | succ n ih =>
    intro v hD hn
    have hprev : Exact2 (v - n) (D n) := ih v hD (by omega)
    have hdrop : Exact2 (v - n - 1) (D (n + 1)) :=
      exact2_step_drop (Dc := 0) (by omega) (hm n) hprev (by simp)
        (by simpa using hstep n)
    have hexp : v - (n + 1) = v - n - 1 := by omega
    rwa [hexp]

/-- Residence bound: from exact valuation `v ≥ 9`, `Δc = 0` steps exit
collision (`512 ∤ D`) after exactly `v - 8` steps.  Residence in collision
without cancellation or unequal-multiplier re-entry is at most `v - 8`. -/
theorem residence_exit {D m : ℕ → ℤ} {v : ℕ} (hv : 9 ≤ v)
    (hm : ∀ n, ¬ (2 : ℤ) ∣ m n) (hstep : ∀ n, 2 * D (n + 1) = m n * D n)
    (hD : Exact2 v (D 0)) : ¬ (512 : ℤ) ∣ D (v - 8) := by
  have h8 : Exact2 (v - (v - 8)) (D (v - 8)) :=
    exact2_iterate hm hstep (v - 8) v hD (by omega)
  have hexp : v - (v - 8) = 8 := by omega
  rw [hexp] at h8
  intro hdvd
  apply h8.2
  have h512 : (512 : ℤ) = (2 : ℤ) ^ (8 + 1) := by norm_num
  rwa [h512] at hdvd

/-- Deep states stay colliding on every branch path: from `E₀ = 2^(L+9)`
with `Δc = 0` steps (the `k = 0` deep state of think108 §2.3, where both
branches have `c = 0`), any choice of odd multipliers gives `512 ∣ E_L`.
Hence no abstract doubled-system Lyapunov function of `D mod 512` (or of
`v₂(D)` alone) can contract uniformly; entry spread is necessary. -/
theorem deep_state_stays_colliding (L : ℕ) {E m : ℕ → ℤ}
    (hm : ∀ n, ¬ (2 : ℤ) ∣ m n) (hstep : ∀ n, 2 * E (n + 1) = m n * E n)
    (hE : E 0 = (2 : ℤ) ^ (L + 9)) : (512 : ℤ) ∣ E L := by
  have hstart : Exact2 (L + 9) (E 0) := by
    rw [hE]
    exact exact2_of_factor (a := 1) (by ring) (by decide)
  have hL : Exact2 (L + 9 - L) (E L) :=
    exact2_iterate hm hstep L (L + 9) hstart (by omega)
  have hexp : L + 9 - L = 9 := by omega
  rw [hexp] at hL
  have h512 : (512 : ℤ) = (2 : ℤ) ^ 9 := by norm_num
  rw [h512]
  exact hL.1

/-- The order of `3` modulo `512` is `128`: `512 ∣ 3^n - 1` forces
`128 ∣ n`. -/
theorem dvd_128_of_dvd_512_pow_sub_one {n : ℕ}
    (h : (512 : ℤ) ∣ (3 : ℤ) ^ n - 1) : 128 ∣ n := by
  have h1 : (3 : ZMod 512) ^ n = 1 := by
    have hz : (((3 : ℤ) ^ n - 1 : ℤ) : ZMod 512) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at hz
    exact sub_eq_zero.mp hz
  have hord : orderOf (3 : ZMod 512) = 128 := by
    have hdvd : orderOf (3 : ZMod 512) ∣ 128 :=
      orderOf_dvd_of_pow_eq_one (by decide)
    have hnot : ¬ orderOf (3 : ZMod 512) ∣ 64 := by
      intro hd
      have h64 : (3 : ZMod 512) ^ 64 = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp hd
      exact (by decide : (3 : ZMod 512) ^ 64 ≠ 1) h64
    have hdvd' : orderOf (3 : ZMod 512) ∣ 2 ^ 7 := hdvd
    obtain ⟨i, hi, hieq⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp hdvd'
    have hi7 : i = 7 := by
      by_contra hne
      apply hnot
      rw [hieq]
      have : (64 : ℕ) = 2 ^ 6 := by norm_num
      rw [this]
      exact pow_dvd_pow 2 (by omega)
    rw [hieq, hi7]
    norm_num
  have hdvd : orderOf (3 : ZMod 512) ∣ n :=
    orderOf_dvd_iff_pow_eq_one.mpr h1
  rwa [hord] at hdvd

/-- Same-sign cancellation at collision level: if `Δc = ±3^a(3^n - 1)`
(the same-sign form from think108 §2.1, with `n = |k₁ - k₂|`) has exact
valuation 9, then `128 ∣ n`.  In particular cancellation at `v = 9` needs
`|k₁ - k₂| ≥ 128` or `k₁ = k₂`. -/
theorem dvd_128_of_cancellation {a n : ℕ} {Dc : ℤ} (hDc : Exact2 9 Dc)
    (hform : Dc = (3 : ℤ) ^ a * ((3 : ℤ) ^ n - 1) ∨
      Dc = -((3 : ℤ) ^ a * ((3 : ℤ) ^ n - 1))) : 128 ∣ n := by
  have h512 : (512 : ℤ) ∣ Dc := by
    have h9 : (512 : ℤ) = (2 : ℤ) ^ 9 := by norm_num
    rw [h9]; exact hDc.1
  have hcop : IsCoprime (512 : ℤ) ((3 : ℤ) ^ a) := by
    have hbase : IsCoprime (512 : ℤ) 3 := ⟨2, -341, by norm_num⟩
    exact hbase.pow_right
  apply dvd_128_of_dvd_512_pow_sub_one
  apply hcop.dvd_of_dvd_mul_left
  rcases hform with hform | hform
  · rwa [hform] at h512
  · rw [hform] at h512
    exact dvd_neg.mp h512

/-- LTE depth at odd exponent: `n` odd gives `v₂(3^n - 1) = 1`
(the function `s(n) = v₂(3^n - 1)` of think108 §2.1).  So same-sign
`Δc` with `k₁ - k₂` odd has valuation 1 and destroys collision at once
by `exact2_step_low`. -/
theorem exact2_one_three_pow_sub_one_of_odd {n : ℕ} (hn : Odd n) :
    Exact2 1 ((3 : ℤ) ^ n - 1) := by
  obtain ⟨k, rfl⟩ := hn
  have h8 : (8 : ℤ) ∣ (9 : ℤ) ^ k - 1 := by
    have h := sub_dvd_pow_sub_pow (9 : ℤ) 1 k
    simpa using h
  obtain ⟨t, ht⟩ := h8
  have hpow : (3 : ℤ) ^ (2 * k + 1) = 3 * (9 : ℤ) ^ k := by
    rw [pow_add, pow_mul]
    ring_nf
  apply exact2_of_factor (a := 12 * t + 1)
  · rw [hpow]
    have h9 : (9 : ℤ) ^ k = 8 * t + 1 := by linarith
    rw [h9]
    ring
  · intro hdvd
    obtain ⟨e, he⟩ := hdvd
    omega

/-- Unequal multipliers, `m₁ = 3, m₂ = 1`:
`2D' = 2E₁ + (D + Δc)`.  The next difference depends on the absolute
residue of `E₁`, not on `D` alone. -/
theorem unequal_step_left {E1 E2 c1 c2 E1' E2' : ℤ}
    (h1 : 2 * E1' = 3 * E1 + c1) (h2 : 2 * E2' = E2 + c2) :
    2 * (E1' - E2') = 2 * E1 + ((E1 - E2) + (c1 - c2)) := by linarith

/-- Unequal multipliers, `m₁ = 1, m₂ = 3`:
`2D' = -2E₂ + (D + Δc)`. -/
theorem unequal_step_right {E1 E2 c1 c2 E1' E2' : ℤ}
    (h1 : 2 * E1' = E1 + c1) (h2 : 2 * E2' = 3 * E2 + c2) :
    2 * (E1' - E2') = -2 * E2 + ((E1 - E2) + (c1 - c2)) := by linarith

/-- Entry/persistence via unequal multipliers is a fresh-residue event:
collision after an `m₁ = 3, m₂ = 1` step holds iff
`2E₁ + D + Δc ≡ 0 (mod 1024)`, one specific residue class for `E₁`. -/
theorem unequal_collision_iff_left {E1 E2 c1 c2 E1' E2' : ℤ}
    (h1 : 2 * E1' = 3 * E1 + c1) (h2 : 2 * E2' = E2 + c2) :
    (512 : ℤ) ∣ (E1' - E2') ↔
      (1024 : ℤ) ∣ (2 * E1 + ((E1 - E2) + (c1 - c2))) := by
  have hstep := unequal_step_left h1 h2
  constructor
  · rintro ⟨e, he⟩
    use e
    linarith
  · rintro ⟨e, he⟩
    use e
    linarith

/-- Renewal identity from conditioning: if `x` is the collision mass at
time `t`, `y` at time `t+1`, `a` the joint mass of colliding at both
times, `a = p * x` (persistence) and `y - a = e * (1 - x)` (entry), then
`y = p * x + e * (1 - x)` exactly. -/
theorem renewal_identity {x y a p e : ℝ} (ha : a = p * x)
    (hb : y - a = e * (1 - x)) : y = p * x + e * (1 - x) := by linarith

/-- Renewal bound: uniform entry `e_t ≤ e*` and persistence `p_t ≤ p*`
with `0 ≤ e* ≤ p* < 1` give, for every `T` and `n`,
`C_{T+n} ≤ e*/(1 - p* + e*) + (p* - e*)^n (C_T - e*/(1 - p* + e*))`.
The affine recursion contracts toward the fixed point `e*/(1 - p* + e*)`
at rate `p* - e*`. -/
theorem renewal_bound {C p e : ℕ → ℝ} {pstar estar : ℝ}
    (hC : ∀ t, 0 ≤ C t ∧ C t ≤ 1) (hp : ∀ t, p t ≤ pstar)
    (he : ∀ t, e t ≤ estar) (he0 : 0 ≤ estar) (hple : estar ≤ pstar)
    (hp1 : pstar < 1)
    (hrec : ∀ t, C (t + 1) = p t * C t + e t * (1 - C t)) (T : ℕ) :
    ∀ n : ℕ, C (T + n) - estar / (1 - pstar + estar) ≤
      (pstar - estar) ^ n * (C T - estar / (1 - pstar + estar)) := by
  set q : ℝ := pstar - estar with hqdef
  set L : ℝ := estar / (1 - pstar + estar) with hLdef
  have hq0 : 0 ≤ q := by rw [hqdef]; linarith
  have hden : (0 : ℝ) < 1 - pstar + estar := by linarith
  have hfix : estar + q * L = L := by
    have hD : L * (1 - pstar + estar) = estar := by
      rw [hLdef]
      exact div_mul_cancel₀ _ (ne_of_gt hden)
    linarith [hD]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : C (T + (n + 1)) ≤ estar + q * C (T + n) := by
      have hidx : T + (n + 1) = (T + n) + 1 := by omega
      rw [hidx, hrec (T + n)]
      have h1 : p (T + n) * C (T + n) ≤ pstar * C (T + n) :=
        mul_le_mul_of_nonneg_right (hp _) (hC _).1
      have h2 : e (T + n) * (1 - C (T + n)) ≤ estar * (1 - C (T + n)) :=
        mul_le_mul_of_nonneg_right (he _) (by linarith [(hC (T + n)).2])
      have hq : q = pstar - estar := rfl
      linarith
    have hcontract : C (T + (n + 1)) - L ≤ q * (C (T + n) - L) := by
      linarith
    have hmono : q * (C (T + n) - L) ≤ q * (q ^ n * (C T - L)) :=
      mul_le_mul_of_nonneg_left ih hq0
    have hpow : q ^ (n + 1) * (C T - L) = q * (q ^ n * (C T - L)) := by
      rw [pow_succ']; ring
    rw [hpow]
    linarith

/-- Corollary: `C_{T+n} ≤ e*/(1 - p* + e*) + (p* - e*)^n`, so
`limsup C_t ≤ e*/(1 - p* + e*)`. -/
theorem renewal_limsup_bound {C p e : ℕ → ℝ} {pstar estar : ℝ}
    (hC : ∀ t, 0 ≤ C t ∧ C t ≤ 1) (hp : ∀ t, p t ≤ pstar)
    (he : ∀ t, e t ≤ estar) (he0 : 0 ≤ estar) (hple : estar ≤ pstar)
    (hp1 : pstar < 1)
    (hrec : ∀ t, C (t + 1) = p t * C t + e t * (1 - C t)) (T n : ℕ) :
    C (T + n) ≤ estar / (1 - pstar + estar) + (pstar - estar) ^ n := by
  have hbound := renewal_bound hC hp he he0 hple hp1 hrec T n
  have hL0 : 0 ≤ estar / (1 - pstar + estar) :=
    div_nonneg he0 (by linarith)
  have hq0 : (0 : ℝ) ≤ (pstar - estar) ^ n :=
    pow_nonneg (by linarith) n
  have hle : (pstar - estar) ^ n *
        (C T - estar / (1 - pstar + estar)) ≤ (pstar - estar) ^ n * 1 :=
    mul_le_mul_of_nonneg_left (by linarith [(hC T).2]) hq0
  linarith

/-- Once below the fixed point, the collision mass stays below it. -/
theorem renewal_stays_below {C p e : ℕ → ℝ} {pstar estar : ℝ}
    (hC : ∀ t, 0 ≤ C t ∧ C t ≤ 1) (hp : ∀ t, p t ≤ pstar)
    (he : ∀ t, e t ≤ estar) (he0 : 0 ≤ estar) (hple : estar ≤ pstar)
    (hp1 : pstar < 1)
    (hrec : ∀ t, C (t + 1) = p t * C t + e t * (1 - C t)) (T n : ℕ)
    (hT : C T ≤ estar / (1 - pstar + estar)) :
    C (T + n) ≤ estar / (1 - pstar + estar) := by
  have hbound := renewal_bound hC hp he he0 hple hp1 hrec T n
  have hq0 : (0 : ℝ) ≤ (pstar - estar) ^ n :=
    pow_nonneg (by linarith) n
  have hnonpos : (pstar - estar) ^ n *
      (C T - estar / (1 - pstar + estar)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hq0 (by linarith)
  linarith

/-- The sufficient targets of think108 §3 both give limiting constant
`1/251 ≈ 0.003984`: `(e*, p*) = (0.0032, 0.20)` and `(0.0030, 0.25)`.
Proving `e_t ≤ e*`, `p_t ≤ p*` for the reachable measure is the remaining
entry-spread content; it is not proved here. -/
theorem renewal_targets :
    (2 / 625 : ℝ) / (1 - 1 / 5 + 2 / 625) = 1 / 251 ∧
    (3 / 1000 : ℝ) / (1 - 1 / 4 + 3 / 1000) = 1 / 251 := by
  constructor <;> norm_num

end CollatzConjecture.AntiAbsorbingRenewal

#print axioms CollatzConjecture.AntiAbsorbingRenewal.anti_absorbing
#print axioms CollatzConjecture.AntiAbsorbingRenewal.cancellation_necessary
#print axioms CollatzConjecture.AntiAbsorbingRenewal.dvd_128_of_cancellation
#print axioms CollatzConjecture.AntiAbsorbingRenewal.renewal_limsup_bound
