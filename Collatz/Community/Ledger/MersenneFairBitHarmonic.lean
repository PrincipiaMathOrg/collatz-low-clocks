import Collatz.Community.Ledger.TriplingPostCenterTrials

/-!
# Fair-bit chain: the surviving fraction vanishes once a retry set is hit almost surely

Count-form version of the retry argument (item 4 of findings n-421b5da6fb) for the fair-bit chain
`TriplingPostCenterMismatch.child`.

* `u n s = surv n s / 2^n` is the fraction of bit strings of length `n` not absorbed from `s`;
  it is antitone in `n`, with limit `p s`.
* `p` is harmonic: `p s = (p (child s false) + p (child s true)) / 2` for `s ≠ (0, 0)`.
* `avoid K n s` counts the bit strings of length `n` whose path from `s` stays outside `K`
  at the times `0, …, n`.
* `tendsto_surv_of_avoid`: if every state of `K` satisfies `absorbs N` and, for every state `s`,
  `avoid K m s / 2^m → 0`, then `surv n s / 2^n → 0` for every `s`.

The hypothesis `avoid K m s / 2^m → 0` (the chain reaches `K` with probability one) is not proved
here; for `K = {(0, z) : 0 ≤ z < 2^128}` the other hypothesis is `TriplingPostCenterTrials.absorbs_K`.
-/
namespace CollatzConjecture.MersenneFairBitHarmonic

open CollatzConjecture.TriplingPostCenterMismatch CollatzConjecture.TriplingPostCenterReflection
open CollatzConjecture.TriplingPostCenterTrials Filter Topology

theorem surv_origin (n : ℕ) : surv n (0, 0) = 0 := by
  cases n <;> simp [surv]

theorem surv_step (n : ℕ) (s : ℕ × ℤ) (hs : s ≠ (0, 0)) :
    surv (n + 1) s = surv n (child s false) + surv n (child s true) := by
  rw [surv, if_neg hs]

theorem surv_succ_le (n : ℕ) (s : ℕ × ℤ) : surv (n + 1) s ≤ 2 * surv n s := by
  induction n generalizing s with
  | zero =>
    by_cases hs : s = (0, 0)
    · subst hs
      rw [surv_origin, surv_origin]
    · have a := surv_le 0 (child s false)
      have b := surv_le 0 (child s true)
      have e0 : surv 0 s = 1 := by rw [surv, if_neg hs]
      rw [surv_step 0 s hs, e0]
      omega
  | succ n ih =>
    by_cases hs : s = (0, 0)
    · subst hs
      rw [surv_origin, surv_origin]
    · have a := ih (child s false)
      have b := ih (child s true)
      rw [surv_step (n + 1) s hs, surv_step n s hs]
      omega

/-- The fraction of bit strings of length `n` that are not absorbed from `s`. -/
noncomputable def u (n : ℕ) (s : ℕ × ℤ) : ℝ := (surv n s : ℝ) / 2 ^ n

theorem u_nonneg (n : ℕ) (s : ℕ × ℤ) : 0 ≤ u n s := by
  unfold u
  positivity

theorem u_le_one (n : ℕ) (s : ℕ × ℤ) : u n s ≤ 1 := by
  unfold u
  rw [div_le_one (by positivity)]
  exact_mod_cast surv_le n s

theorem u_succ_le (n : ℕ) (s : ℕ × ℤ) : u (n + 1) s ≤ u n s := by
  unfold u
  have h : (surv (n + 1) s : ℝ) ≤ 2 * surv n s := by exact_mod_cast surv_succ_le n s
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_div_iff₀ (by positivity) hp, pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h hp.le]

theorem u_antitone (s : ℕ × ℤ) : Antitone fun n => u n s :=
  antitone_nat_of_succ_le fun n => u_succ_le n s

theorem u_succ (n : ℕ) (s : ℕ × ℤ) (hs : s ≠ (0, 0)) :
    u (n + 1) s = (u n (child s false) + u n (child s true)) / 2 := by
  unfold u
  rw [surv_step n s hs, pow_succ]
  push_cast
  ring

/-- The limiting surviving fraction. -/
noncomputable def p (s : ℕ × ℤ) : ℝ := ⨅ n, u n s

theorem tendsto_u (s : ℕ × ℤ) : Tendsto (fun n => u n s) atTop (𝓝 (p s)) :=
  tendsto_atTop_ciInf (u_antitone s) ⟨0, by rintro _ ⟨n, rfl⟩; exact u_nonneg n s⟩

theorem p_nonneg (s : ℕ × ℤ) : 0 ≤ p s := le_ciInf fun n => u_nonneg n s

theorem p_le_one (s : ℕ × ℤ) : p s ≤ 1 := le_of_tendsto' (tendsto_u s) fun n => u_le_one n s

theorem u_origin (n : ℕ) : u n (0, 0) = 0 := by
  unfold u
  rw [surv_origin]
  simp

theorem p_origin : p (0, 0) = 0 :=
  le_antisymm (le_of_tendsto' (tendsto_u (0, 0)) fun n => (u_origin n).le) (p_nonneg _)

/-- The limiting surviving fraction is harmonic for the fair-bit chain. -/
theorem p_harmonic (s : ℕ × ℤ) (hs : s ≠ (0, 0)) :
    p s = (p (child s false) + p (child s true)) / 2 := by
  have h1 : Tendsto (fun n => u (n + 1) s) atTop (𝓝 (p s)) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_u s)
  have h2 : Tendsto (fun n => (u n (child s false) + u n (child s true)) / 2) atTop
      (𝓝 ((p (child s false) + p (child s true)) / 2)) :=
    ((tendsto_u (child s false)).add (tendsto_u (child s true))).div_const 2
  have e : (fun n => u (n + 1) s) = fun n => (u n (child s false) + u n (child s true)) / 2 :=
    funext fun n => u_succ n s hs
  rw [e] at h1
  exact tendsto_nhds_unique h1 h2

theorem half_pow_le_one (N : ℕ) : ((1 : ℝ) / 2) ^ N ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

/-- A state with an absorbing bit string of length at most `N` loses the share `2^-N`. -/
theorem p_le_of_absorbs (M : ℝ) (hM : ∀ s, p s ≤ M) (N : ℕ) :
    ∀ s, absorbs N s → p s ≤ (1 - (1 / 2) ^ N) * M := by
  have hM0 : 0 ≤ M := by
    have := hM (0, 0)
    rwa [p_origin] at this
  induction N with
  | zero =>
    intro s h
    have hs : s = (0, 0) := h
    subst hs
    rw [p_origin]
    simp
  | succ N ih =>
    intro s h
    have hr : ((1 : ℝ) / 2) ^ (N + 1) = (1 / 2) ^ N / 2 := by
      rw [pow_succ]
      ring
    have hle := half_pow_le_one N
    by_cases hs : s = (0, 0)
    · subst hs
      rw [p_origin]
      exact mul_nonneg (sub_nonneg.2 (half_pow_le_one (N + 1))) hM0
    · rcases h with h | ⟨e, h⟩
      · exact absurd h hs
      · have a := ih _ h
        have b0 := hM (child s false)
        have b1 := hM (child s true)
        rw [p_harmonic s hs, hr]
        cases e <;> nlinarith [a, b0, b1]

/-- The number of bit strings of length `n` whose path from `s` stays outside `K`. -/
def avoid (K : ℕ × ℤ → Prop) [DecidablePred K] : ℕ → ℕ × ℤ → ℕ
  | 0, s => if K s then 0 else 1
  | n + 1, s => if K s then 0 else avoid K n (child s false) + avoid K n (child s true)

theorem p_le_avoid (K : ℕ × ℤ → Prop) [DecidablePred K] (M : ℝ) (hM : ∀ s, p s ≤ M) (N : ℕ)
    (hK : ∀ s, K s → absorbs N s) :
    ∀ (m : ℕ) (s : ℕ × ℤ), p s ≤ (1 - (1 / 2) ^ N) * M + M * ((avoid K m s : ℝ) / 2 ^ m) := by
  have hM0 : 0 ≤ M := by
    have := hM (0, 0)
    rwa [p_origin] at this
  have hc : 0 ≤ (1 - ((1 : ℝ) / 2) ^ N) * M :=
    mul_nonneg (sub_nonneg.2 (half_pow_le_one N)) hM0
  intro m
  induction m with
  | zero =>
    intro s
    by_cases hk : K s
    · have e : avoid K 0 s = 0 := by rw [avoid, if_pos hk]
      have := p_le_of_absorbs M hM N s (hK s hk)
      rw [e]
      simp only [Nat.cast_zero, zero_div, mul_zero, add_zero]
      exact this
    · have e : avoid K 0 s = 1 := by rw [avoid, if_neg hk]
      have := hM s
      rw [e]
      simp only [Nat.cast_one, pow_zero, div_one, mul_one]
      linarith
  | succ m ih =>
    intro s
    by_cases hk : K s
    · have e : avoid K (m + 1) s = 0 := by rw [avoid, if_pos hk]
      have := p_le_of_absorbs M hM N s (hK s hk)
      rw [e]
      simp only [Nat.cast_zero, zero_div, mul_zero, add_zero]
      exact this
    · by_cases hs : s = (0, 0)
      · subst hs
        rw [p_origin]
        exact add_nonneg hc (mul_nonneg hM0 (by positivity))
      · have e : avoid K (m + 1) s = avoid K m (child s false) + avoid K m (child s true) := by
          rw [avoid, if_neg hk]
        have key : ((avoid K m (child s false) + avoid K m (child s true) : ℕ) : ℝ) / 2 ^ (m + 1)
            = ((avoid K m (child s false) : ℝ) / 2 ^ m
              + (avoid K m (child s true) : ℝ) / 2 ^ m) / 2 := by
          push_cast
          rw [pow_succ]
          ring
        have a := ih (child s false)
        have b := ih (child s true)
        rw [e, p_harmonic s hs, key]
        linarith

theorem p_contract (K : ℕ × ℤ → Prop) [DecidablePred K] (N : ℕ)
    (hK : ∀ s, K s → absorbs N s)
    (hav : ∀ s, Tendsto (fun m => (avoid K m s : ℝ) / 2 ^ m) atTop (𝓝 0))
    (M : ℝ) (hM : ∀ s, p s ≤ M) : ∀ s, p s ≤ (1 - (1 / 2) ^ N) * M := by
  intro s
  have h2 := ((hav s).const_mul M).const_add ((1 - ((1 : ℝ) / 2) ^ N) * M)
  have := ge_of_tendsto' h2 fun m => p_le_avoid K M hM N hK m s
  linarith

theorem p_le_pow (K : ℕ × ℤ → Prop) [DecidablePred K] (N : ℕ)
    (hK : ∀ s, K s → absorbs N s)
    (hav : ∀ s, Tendsto (fun m => (avoid K m s : ℝ) / 2 ^ m) atTop (𝓝 0)) :
    ∀ (k : ℕ) (s : ℕ × ℤ), p s ≤ (1 - (1 / 2) ^ N) ^ k := by
  intro k
  induction k with
  | zero =>
    intro s
    rw [pow_zero]
    exact p_le_one s
  | succ k ih =>
    intro s
    rw [pow_succ, mul_comm]
    exact p_contract K N hK hav _ ih s

theorem p_eq_zero (K : ℕ × ℤ → Prop) [DecidablePred K] (N : ℕ)
    (hK : ∀ s, K s → absorbs N s)
    (hav : ∀ s, Tendsto (fun m => (avoid K m s : ℝ) / 2 ^ m) atTop (𝓝 0)) (s : ℕ × ℤ) :
    p s = 0 := by
  have hpos : (0 : ℝ) < (1 / 2) ^ N := by positivity
  have hlim : Tendsto (fun k : ℕ => (1 - ((1 : ℝ) / 2) ^ N) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 (half_pow_le_one N)) (by linarith)
  exact le_antisymm (ge_of_tendsto' hlim fun k => p_le_pow K N hK hav k s) (p_nonneg s)

/-- If every state of `K` has an absorbing bit string of length at most `N` and the chain reaches
`K` from every state along almost every bit string, then almost every bit string is absorbed. -/
theorem tendsto_surv_of_avoid (K : ℕ × ℤ → Prop) [DecidablePred K] (N : ℕ)
    (hK : ∀ s, K s → absorbs N s)
    (hav : ∀ s, Tendsto (fun m => (avoid K m s : ℝ) / 2 ^ m) atTop (𝓝 0)) (s : ℕ × ℤ) :
    Tendsto (fun n => (surv n s : ℝ) / 2 ^ n) atTop (𝓝 0) := by
  have h := tendsto_u s
  rw [p_eq_zero K N hK hav s] at h
  exact h

#print axioms p_harmonic
#print axioms p_le_of_absorbs
#print axioms tendsto_surv_of_avoid
end CollatzConjecture.MersenneFairBitHarmonic
