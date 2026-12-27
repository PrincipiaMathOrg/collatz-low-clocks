import Mathlib

/-!
# Shell recursion `E_{s+1} = (3/7) E_s + R_s` at `δ = 1/4`

Part `lean-9862f71d1e41`, from notes `n-c91995f69e` and `n-dd543b0a6c`.

Lemma L2 (shell decay `E_r ≤ C lam^r` with `lam < 1/3` for the two-regime
gap IFS) is false in the iid model: for the pure suffix ensemble with
odd density `δ = 1/4`, the shell energies
`E_s = ∑_{ord a = 3^s} |μ̂(a)|^2` satisfy a recursion
`E_{s+1} = (3/7) E_s + R_s`, where `R_s` is the off-diagonal
same-parity cross term in the collision expansion. The coefficient is
the diagonal collision contribution: for geometric gap weights
`p_h = δ (1-δ)^h`, it is `3 ∑_h p_h^2 = 3δ / (2 - δ)`, which at
`δ = 1/4` equals `3/7 > 1/3`.

Honest scope: `E_s` and `R_s` are not defined in the landed ledger,
and `R_s = o(E_s)` is unproved (note `n-c91995f69e`: missing,
equivalent to convergence of the ratio). This module therefore
formalizes, with explicit hypotheses:

* the coefficient identity `3 ∑_h p_h^2 = 3δ/(2-δ)`, hence `3/7` at
  `δ = 1/4`;
* the closed form of the recursion;
* `E_{s+1}/E_s → 3/7` under the explicit hypothesis `R_s/E_s → 0`;
* incompatibility of that ratio limit with any decay bound
  `E_s ≤ C lam^s`, `lam < 3/7` (in particular Lemma L2's `lam < 1/3`).

The derivation of the recursion from the IFS Fourier transform and
the estimate `R_s = o(E_s)` remain open and are delegated to the
thinking track (`think-2b729eac5496`).
-/

namespace CollatzConjecture.GapShellRecursion37

open Filter Topology

/-- Geometric gap weights at odd density `δ`: `p_h = δ (1-δ)^h`,
the probability of `h` even steps before the next odd step. -/
def gapWeight (δ : ℝ) (h : ℕ) : ℝ := δ * (1 - δ) ^ h

/-- The diagonal collision coefficient `3 ∑_h p_h^2 = 3δ/(2-δ)`. -/
theorem diagonal_coefficient {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    3 * ∑' h : ℕ, gapWeight δ h ^ 2 = 3 * δ / (2 - δ) := by
  have hr0 : (0 : ℝ) ≤ (1 - δ) ^ 2 := sq_nonneg _
  have hr1 : (1 - δ) ^ 2 < 1 := by
    nlinarith [mul_pos hδ0 (show (0 : ℝ) < 2 - δ by linarith)]
  have hterm : ∀ h : ℕ, gapWeight δ h ^ 2 = δ ^ 2 * ((1 - δ) ^ 2) ^ h := by
    intro h
    unfold gapWeight
    rw [mul_pow, ← pow_mul, mul_comm h 2, pow_mul]
  rw [tsum_congr hterm, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1,
    show (1 : ℝ) - (1 - δ) ^ 2 = δ * (2 - δ) by ring]
  field_simp

/-- At `δ = 1/4` the diagonal coefficient is exactly `3/7`. -/
theorem diagonal_coefficient_quarter :
    3 * ∑' h : ℕ, gapWeight (1 / 4) h ^ 2 = 3 / 7 := by
  rw [diagonal_coefficient (by norm_num) (by norm_num)]
  norm_num

/-- Shell energy of a Fourier transform `F s a` at level `s`:
`E_s = ∑_{a mod 3^s, 3 ∤ a} ‖F s a‖^2`, the sum over characters of
exact order `3^s`. -/
noncomputable def shellEnergy (F : ℕ → ℕ → ℂ) (s : ℕ) : ℝ :=
  ∑ a ∈ (Finset.range (3 ^ s)).filter (fun a => ¬ 3 ∣ a), ‖F s a‖ ^ 2

theorem shellEnergy_nonneg (F : ℕ → ℕ → ℂ) (s : ℕ) :
    0 ≤ shellEnergy F s :=
  Finset.sum_nonneg fun a _ => sq_nonneg _

/-- The shell recursion `E_{s+1} = (3/7) E_s + R_s`, as an explicit
hypothesis on abstract sequences `E R : ℕ → ℝ`. -/
def ShellRecursion (E R : ℕ → ℝ) : Prop :=
  ∀ s : ℕ, E (s + 1) = 3 / 7 * E s + R s

/-- Closed form of the recursion. -/
theorem closed_form {E R : ℕ → ℝ} (hrec : ShellRecursion E R) (s : ℕ) :
    E s = (3 / 7) ^ s * E 0 +
      ∑ k ∈ Finset.range s, (3 / 7) ^ (s - (k + 1)) * R k := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [hrec s, ih, Finset.sum_range_succ]
    have hsum : (3 / 7 : ℝ) *
        (∑ k ∈ Finset.range s, (3 / 7) ^ (s - (k + 1)) * R k) =
        ∑ k ∈ Finset.range s, (3 / 7) ^ (s + 1 - (k + 1)) * R k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have hexp : s + 1 - (k + 1) = (s - (k + 1)) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [mul_add, hsum]
    have hpow : (3 / 7 : ℝ) * ((3 / 7) ^ s * E 0) = (3 / 7) ^ (s + 1) * E 0 := by
      rw [pow_succ']; ring
    rw [hpow]
    simp
    ring

/-- If `R_s = o(E_s)` then the shell ratio tends to `3/7`. -/
theorem ratio_tendsto {E R : ℕ → ℝ} (hrec : ShellRecursion E R)
    (hE : ∀ s, 0 < E s)
    (hR : Tendsto (fun s => R s / E s) atTop (𝓝 0)) :
    Tendsto (fun s => E (s + 1) / E s) atTop (𝓝 (3 / 7)) := by
  have heq : ∀ s, E (s + 1) / E s = 3 / 7 + R s / E s := by
    intro s
    rw [hrec s, add_div, mul_div_cancel_right₀ (3 / 7) (hE s).ne']
  simp only [heq]
  have := tendsto_const_nhds (x := (3 / 7 : ℝ)).add hR
  simpa using this

/-- Exponential lower growth from an eventual ratio bound. -/
theorem growth_of_ratio {E : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    {S : ℕ} (hratio : ∀ s ≥ S, q * E s ≤ E (s + 1)) (n : ℕ) :
    q ^ n * E S ≤ E (S + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : q ^ (n + 1) * E S ≤ q * E (S + n) := by
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left ih hq
      calc q ^ n * q * E S = q * (q ^ n * E S) := by ring
        _ ≤ q * E (S + n) := this
    refine h1.trans ?_
    have h2 := hratio (S + n) (Nat.le_add_right S n)
    rwa [show S + (n + 1) = (S + n) + 1 by ring]

/-- A shell ratio tending to `3/7` is incompatible with decay
`E_s ≤ C lam^s` for any `lam < 3/7`. In particular Lemma L2's
`lam < 1/3` shell decay cannot hold once `R_s = o(E_s)`. -/
theorem no_decay_of_ratio {E : ℕ → ℝ} (hE : ∀ s, 0 < E s)
    (hratio : Tendsto (fun s => E (s + 1) / E s) atTop (𝓝 (3 / 7)))
    {lam : ℝ} (hlam : lam < 3 / 7) :
    ¬ ∃ C : ℝ, ∀ s, E s ≤ C * lam ^ s := by
  rintro ⟨C, hC⟩
  -- First, `lam` must be positive.
  have hlampos : 0 < lam := by
    by_contra h
    push_neg at h
    rcases eq_or_lt_of_le h with h0 | hneg
    · have h1 := hC 1
      rw [h0] at h1
      simp at h1
      linarith [hE 1]
    · have h1 := hC 1
      have h2 := hC 2
      simp at h1 h2
      nlinarith [hE 1, hE 2, mul_pos (hE 1) (show (0:ℝ) < -lam by linarith)]
  -- Pick `q` with `lam < q < 3/7`.
  obtain ⟨q, hlamq, hq37⟩ := exists_between hlam
  have hqpos : 0 < q := hlampos.trans hlamq
  -- Eventually the ratio exceeds `q`.
  have hev : ∀ᶠ s in atTop, q < E (s + 1) / E s :=
    hratio.eventually (Ioi_mem_nhds hq37)
  rw [eventually_atTop] at hev
  obtain ⟨S, hS⟩ := hev
  have hratio' : ∀ s ≥ S, q * E s ≤ E (s + 1) := by
    intro s hs
    have h := hS s hs
    rw [lt_div_iff₀ (hE s)] at h
    exact h.le
  -- Growth versus decay: `(q/lam)^n` is bounded, contradiction.
  have hbound : ∀ n : ℕ, (q / lam) ^ n ≤ C * lam ^ S / E S := by
    intro n
    have hg := growth_of_ratio hqpos.le hratio' n
    have hd := hC (S + n)
    have hle : q ^ n * E S ≤ C * lam ^ (S + n) := hg.trans hd
    rw [pow_add] at hle
    have hlamn : (0 : ℝ) < lam ^ n := pow_pos hlampos n
    rw [div_pow, div_le_iff₀ hlamn]
    calc q ^ n = (q ^ n * E S) / E S := by field_simp [(hE S).ne']
      _ ≤ (C * (lam ^ S * lam ^ n)) / E S := by
          rw [div_le_iff₀ (hE S), div_mul_cancel₀ _ (hE S).ne']
          exact hle
      _ = C * lam ^ S / E S * lam ^ n := by ring
  have htend : Tendsto (fun n : ℕ => (q / lam) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by
      rw [one_lt_div hlampos]; exact hlamq)
  obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop (C * lam ^ S / E S)).exists
  exact absurd (hbound n) (not_le.mpr hn)

/-- Lemma L2 form: no `lam < 1/3` shell decay under `R_s = o(E_s)`. -/
theorem lemmaL2_false_of_small_remainder {E R : ℕ → ℝ}
    (hrec : ShellRecursion E R) (hE : ∀ s, 0 < E s)
    (hR : Tendsto (fun s => R s / E s) atTop (𝓝 0))
    {lam : ℝ} (hlam : lam < 1 / 3) :
    ¬ ∃ C : ℝ, ∀ s, E s ≤ C * lam ^ s :=
  no_decay_of_ratio hE (ratio_tendsto hrec hE hR) (by linarith)

#print axioms diagonal_coefficient
#print axioms diagonal_coefficient_quarter
#print axioms closed_form
#print axioms ratio_tendsto
#print axioms no_decay_of_ratio
#print axioms lemmaL2_false_of_small_remainder

end CollatzConjecture.GapShellRecursion37
