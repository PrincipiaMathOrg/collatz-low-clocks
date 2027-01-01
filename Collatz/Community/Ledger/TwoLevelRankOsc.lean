import Mathlib
import Collatz.Community.Ledger.TwoLevelCycleRank
import Collatz.Community.Ledger.ConvexRotationOsc

/-!
# Two-level cycles: convexity bounds the oscillation of the rank profile

`ConvexRotationOsc.osc_le` applied to the rank vector of a two-level cycle.

* `osc_le_nat`: `ConvexRotationOsc.osc_le` for a sequence indexed by `ℕ`.
* `rank_osc`: for a doubled-wrap rank vector `Y` with forcing `F ∈ {1, 2}`, the rank recurrence
  `Y (r + S) = 3 Y r + F r`, positivity and convexity `Y (r+2) - 2 Y (r+1) + Y r ≥ 0` on `r < K`,
  and a real `lam > 1` with `lam ^ K = 2`, `3 ≤ lam ^ S` (so `lam = 2 ^ (1 / K)` and `3 ^ K ≤ 2 ^ S`),
  the profile `ζ n = Y n * lam⁻¹ ^ n` satisfies, at a maximum `j1`, for every reduced `p / q` and
  every `W` with `K + 2 (q - 1) |q S - p K| ≤ 2 q W`,
  `ζ j1 - ζ j0 ≤ (q - 1) (2 / 3) + ζ j1 (lam - 1)^2 W^2`.
* `cycle_osc`: the same for a real two-level `3x+1` cycle, under the hypotheses of
  `TwoLevelCycleRank.cycle_convexity`.

Paper: note of part m-07f4fe51e3bf (Theorem U).
-/

namespace CollatzConjecture.TwoLevelRankOsc

/-- A property that holds on `[0, K)` and is preserved by `n ↦ n + K` holds everywhere. -/
theorem all_of_period {K : ℕ} (hK : 0 < K) {P : ℕ → Prop} (h0 : ∀ r < K, P r)
    (hs : ∀ n, P n → P (n + K)) : ∀ n, P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n K with h | h
    · exact h0 n h
    · have hlt : n - K < n := by omega
      have := hs (n - K) (ih (n - K) hlt)
      rwa [Nat.sub_add_cancel h] at this

/-- A `K`-periodic sequence takes equal values at `a` and `a + t K`. -/
theorem per_mul {K : ℕ} {ζ : ℕ → ℝ} (hper : ∀ n, ζ (n + K) = ζ n) (a : ℕ) :
    ∀ t : ℕ, ζ (a + t * K) = ζ a
  | 0 => by simp
  | t + 1 => by
    have e : a + (t + 1) * K = (a + t * K) + K := by ring
    rw [e, hper, per_mul hper a t]

/-- A `K`-periodic sequence takes equal values at indices that differ by an integer multiple
of `K`. -/
theorem per_int {K : ℕ} {ζ : ℕ → ℝ} (hper : ∀ n, ζ (n + K) = ζ n) (a b : ℕ) (s : ℤ)
    (h : (a : ℤ) = (b : ℤ) + s * (K : ℤ)) : ζ a = ζ b := by
  rcases le_total 0 s with hs | hs
  · obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = s := ⟨s.toNat, Int.toNat_of_nonneg hs⟩
    subst hc
    have h' : a = b + c * K := by
      have : ((a : ℕ) : ℤ) = ((b + c * K : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    rw [h', per_mul hper b c]
  · obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = -s :=
      ⟨(-s).toNat, Int.toNat_of_nonneg (neg_nonneg.mpr hs)⟩
    have h' : b = a + c * K := by
      have : ((b : ℕ) : ℤ) = ((a + c * K : ℕ) : ℤ) := by push_cast; rw [hc]; linarith
      exact_mod_cast this
    rw [h', per_mul hper a c]

/-- `ConvexRotationOsc.osc_le` for a sequence indexed by `ℕ`. -/
theorem osc_le_nat {K S : ℕ} {p q : ℤ} (hK : 0 < K) (hq : 0 < q) (hcop : IsCoprime p q)
    {lam c W : ℝ} (hlam : 1 < lam) (hc : 0 ≤ c) {ζ : ℕ → ℝ}
    (hpos : ∀ n, 0 < ζ n)
    (hconv : ∀ n, 2 * lam * ζ (n + 1) ≤ lam ^ 2 * ζ (n + 1 + 1) + ζ n)
    (hper : ∀ n, ζ (n + K) = ζ n)
    (hstep : ∀ n, ζ (n + S) ≤ ζ n + c)
    (hW : (K : ℝ) + 2 * ((q : ℝ) - 1) * |(q : ℝ) * S - p * K| ≤ 2 * q * W)
    (j0 j1 : ℕ) (hmax : ∀ n, ζ n ≤ ζ j1) :
    ζ j1 - ζ j0 ≤ ((q : ℝ) - 1) * c + ζ j1 * (lam - 1) ^ 2 * W ^ 2 := by
  have hKz : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hK
  -- the extension of `ζ` to `ℤ`
  obtain ⟨ζ', hζ'⟩ : ∃ ζ' : ℤ → ℝ, ∀ j, ζ' j = ζ (j % (K : ℤ)).toNat :=
    ⟨fun j => ζ (j % (K : ℤ)).toNat, fun j => rfl⟩
  have hr : ∀ j : ℤ, (((j % (K : ℤ)).toNat : ℕ) : ℤ) = j - (K : ℤ) * (j / (K : ℤ)) := by
    intro j
    have h1 := Int.toNat_of_nonneg (Int.emod_nonneg j hKz.ne')
    have h2 := Int.emod_add_mul_ediv j (K : ℤ)
    linarith
  have H : ∀ (j : ℤ) (n : ℕ) (t : ℤ), (n : ℤ) = j + t * (K : ℤ) → ζ' j = ζ n := by
    intro j n t h
    rw [hζ']
    refine (per_int hper n (j % (K : ℤ)).toNat (j / (K : ℤ) + t) ?_).symm
    rw [hr j, h]
    ring
  have hposZ : ∀ j : ℤ, 0 < ζ' j := by
    intro j
    rw [hζ']
    exact hpos _
  have hperZ : ∀ j : ℤ, ζ' (j + (K : ℤ)) = ζ' j := by
    intro j
    have e := H (j + (K : ℤ)) (j % (K : ℤ)).toNat (-(j / (K : ℤ)) - 1) (by rw [hr j]; ring)
    rw [e, hζ' j]
  have hconvZ : ∀ j : ℤ, 2 * lam * ζ' j ≤ lam ^ 2 * ζ' (j + 1) + ζ' (j - 1) := by
    intro j
    obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ((j - 1) % (K : ℤ)).toNat := ⟨_, rfl⟩
    have hra : (a : ℤ) = (j - 1) - (K : ℤ) * ((j - 1) / (K : ℤ)) := by
      rw [ha]
      exact hr (j - 1)
    have e0 : ζ' (j - 1) = ζ a := by rw [hζ', ha]
    have e1 : ζ' j = ζ (a + 1) :=
      H j (a + 1) (-((j - 1) / (K : ℤ))) (by push_cast; linarith)
    have e2 : ζ' (j + 1) = ζ (a + 1 + 1) :=
      H (j + 1) (a + 1 + 1) (-((j - 1) / (K : ℤ))) (by push_cast; linarith)
    rw [e0, e1, e2]
    exact hconv a
  have hstepZ : ∀ j : ℤ, ζ' (j + (S : ℤ)) ≤ ζ' j + c := by
    intro j
    obtain ⟨a, ha⟩ : ∃ a : ℕ, a = (j % (K : ℤ)).toNat := ⟨_, rfl⟩
    have hra : (a : ℤ) = j - (K : ℤ) * (j / (K : ℤ)) := by
      rw [ha]
      exact hr j
    have e0 : ζ' j = ζ a := by rw [hζ', ha]
    have e1 : ζ' (j + (S : ℤ)) = ζ (a + S) :=
      H (j + (S : ℤ)) (a + S) (-(j / (K : ℤ))) (by push_cast; linarith)
    rw [e0, e1]
    exact hstep a
  have hj : ∀ n : ℕ, ζ' (n : ℤ) = ζ n := fun n => H (n : ℤ) n 0 (by ring)
  have hmaxZ : ∀ i : ℤ, ζ' i ≤ ζ' (j1 : ℤ) := by
    intro i
    rw [hj j1, hζ']
    exact hmax _
  have key := ConvexRotationOsc.osc_le hKz hq hcop hlam hc hposZ hconvZ hperZ hstepZ
    (by exact_mod_cast hW) (j0 : ℤ) (j1 : ℤ) hmaxZ
  rw [hj j1, hj j0] at key
  exact key

/-- **Oscillation of the rank profile of a convex doubled-wrap rank vector.** -/
theorem rank_osc {K S : ℕ} {Y F : ℕ → ℤ} (hK : 0 < K)
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hFd : ∀ n, F (n + K) = 2 * F n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r)
    (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hYpos : ∀ r < K, 0 < Y r)
    (hE : ∀ r < K, 0 ≤ Y (r + 1 + 1) - 2 * Y (r + 1) + Y r)
    {lam W : ℝ} (hlam : 1 < lam) (hlamK : lam ^ K = 2) (h3 : 3 ≤ lam ^ S)
    {p q : ℤ} (hq : 0 < q) (hcop : IsCoprime p q)
    (hW : (K : ℝ) + 2 * ((q : ℝ) - 1) * |(q : ℝ) * S - p * K| ≤ 2 * q * W)
    (j0 j1 : ℕ) (hmax : ∀ n, (Y n : ℝ) * lam⁻¹ ^ n ≤ (Y j1 : ℝ) * lam⁻¹ ^ j1) :
    (Y j1 : ℝ) * lam⁻¹ ^ j1 - (Y j0 : ℝ) * lam⁻¹ ^ j0 ≤
      ((q : ℝ) - 1) * (2 / 3) + (Y j1 : ℝ) * lam⁻¹ ^ j1 * (lam - 1) ^ 2 * W ^ 2 := by
  have hl0 : 0 < lam := by linarith
  have hι : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hl0.ne'
  have hι0 : 0 < lam⁻¹ := inv_pos.mpr hl0
  have hι1 : lam⁻¹ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hlam.le hι0.le
    nlinarith [this, hι]
  have hιK : lam⁻¹ ^ K * 2 = 1 := by
    have h := mul_pow lam⁻¹ lam K
    rw [inv_mul_cancel₀ hl0.ne', one_pow, hlamK] at h
    exact h.symm
  have hp1 : ∀ r : ℕ, lam⁻¹ ^ r ≤ 1 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have e : lam⁻¹ ^ (r + 1) = lam⁻¹ ^ r * lam⁻¹ := by ring
      rw [e]
      have := mul_le_mul ih hι1 hι0.le zero_le_one
      linarith
  -- the hypotheses on `[0, K)` hold at every index
  have Ypos : ∀ n, 0 < Y n :=
    all_of_period hK hYpos (fun n h => by rw [hYd]; linarith)
  have Econv : ∀ n, 0 ≤ Y (n + 1 + 1) - 2 * Y (n + 1) + Y n :=
    all_of_period hK hE (fun n h => by
      have e1 : n + K + 1 + 1 = (n + 1 + 1) + K := by ring
      have e2 : n + K + 1 = (n + 1) + K := by ring
      rw [e1, e2, hYd, hYd, hYd]
      linarith)
  have Yrec : ∀ n, Y (n + S) = 3 * Y n + F n :=
    all_of_period hK hrec (fun n h => by
      have e1 : n + K + S = (n + S) + K := by ring
      rw [e1, hYd, hYd, hFd, h]
      ring)
  have Fle : ∀ n, (F n : ℝ) * lam⁻¹ ^ n ≤ 2 :=
    all_of_period hK
      (fun r hr => by
        have h1 := hp1 r
        have h0 := pow_nonneg hι0.le r
        rcases hF r hr with hf | hf
        · rw [hf]
          push_cast
          linarith
        · rw [hf]
          push_cast
          linarith)
      (fun n h => by
        rw [hFd, pow_add]
        push_cast
        have e : (2 * (F n : ℝ)) * (lam⁻¹ ^ n * lam⁻¹ ^ K)
            = (F n : ℝ) * lam⁻¹ ^ n * (lam⁻¹ ^ K * 2) := by ring
        rw [e, hιK, mul_one]
        exact h)
  -- the profile `ζ n = Y n * lam⁻¹ ^ n`
  have hper : ∀ n, (Y (n + K) : ℝ) * lam⁻¹ ^ (n + K) = (Y n : ℝ) * lam⁻¹ ^ n := by
    intro n
    rw [hYd, pow_add]
    push_cast
    have e : (2 * (Y n : ℝ)) * (lam⁻¹ ^ n * lam⁻¹ ^ K)
        = (Y n : ℝ) * lam⁻¹ ^ n * (lam⁻¹ ^ K * 2) := by ring
    rw [e, hιK, mul_one]
  have hposζ : ∀ n, 0 < (Y n : ℝ) * lam⁻¹ ^ n := fun n =>
    mul_pos (by exact_mod_cast Ypos n) (pow_pos hι0 n)
  have hconvζ : ∀ n, 2 * lam * ((Y (n + 1) : ℝ) * lam⁻¹ ^ (n + 1)) ≤
      lam ^ 2 * ((Y (n + 1 + 1) : ℝ) * lam⁻¹ ^ (n + 1 + 1)) + (Y n : ℝ) * lam⁻¹ ^ n := by
    intro n
    have hE' : (0 : ℝ) ≤ (Y (n + 1 + 1) : ℝ) - 2 * (Y (n + 1) : ℝ) + (Y n : ℝ) := by
      exact_mod_cast Econv n
    have e1 : 2 * lam * ((Y (n + 1) : ℝ) * lam⁻¹ ^ (n + 1))
        = 2 * (Y (n + 1) : ℝ) * lam⁻¹ ^ n * (lam * lam⁻¹) := by ring
    have e2 : lam ^ 2 * ((Y (n + 1 + 1) : ℝ) * lam⁻¹ ^ (n + 1 + 1))
        = (Y (n + 1 + 1) : ℝ) * lam⁻¹ ^ n * (lam * lam⁻¹) ^ 2 := by ring
    rw [e1, e2, hι]
    have hp := pow_nonneg hι0.le n
    nlinarith [mul_nonneg hE' hp]
  have hιS : 3 * lam⁻¹ ^ S ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right h3 (pow_nonneg hι0.le S)
    have e : lam ^ S * lam⁻¹ ^ S = 1 := by rw [← mul_pow, hι, one_pow]
    rw [e] at h
    exact h
  have hstepζ : ∀ n, (Y (n + S) : ℝ) * lam⁻¹ ^ (n + S) ≤ (Y n : ℝ) * lam⁻¹ ^ n + 2 / 3 := by
    intro n
    rw [Yrec n, pow_add]
    push_cast
    have e : (3 * (Y n : ℝ) + (F n : ℝ)) * (lam⁻¹ ^ n * lam⁻¹ ^ S)
        = ((Y n : ℝ) * lam⁻¹ ^ n) * (3 * lam⁻¹ ^ S) + ((F n : ℝ) * lam⁻¹ ^ n) * lam⁻¹ ^ S := by
      ring
    rw [e]
    have hy := (hposζ n).le
    have hS0 := pow_nonneg hι0.le S
    have t1 := mul_le_mul_of_nonneg_left hιS hy
    have t2 := mul_le_mul_of_nonneg_right (Fle n) hS0
    linarith
  exact osc_le_nat (ζ := fun n => (Y n : ℝ) * lam⁻¹ ^ n) hK hq hcop hlam
    (by norm_num : (0 : ℝ) ≤ 2 / 3) hposζ hconvζ hper hstepζ hW j0 j1 hmax

/-- **Oscillation bound on a real two-level cycle.** Hypotheses of
`TwoLevelCycleRank.cycle_convexity`, a real `lam > 1` with `lam ^ K = 2` and `3 ≤ lam ^ S`,
a reduced `p / q` and `W` with `K + 2 (q - 1) |q S - p K| ≤ 2 q W`. At a maximum `j1` of the
profile `ζ n = Y n * lam⁻¹ ^ n` and any `j0`:
`ζ j1 - ζ j0 ≤ (q - 1) (2 / 3) + ζ j1 (lam - 1)^2 W^2`. -/
theorem cycle_osc {K S L u : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) (hu : u * S % K = 1 % K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hDL : ∀ r < K, |TwoLevelConvex.D (TwoLevelCycleRank.Y K u x h) r| < 3 ^ L)
    (hsp : ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K)
    {lam W : ℝ} (hlam : 1 < lam) (hlamK : lam ^ K = 2) (h3 : 3 ≤ lam ^ S)
    {p q : ℤ} (hq : 0 < q) (hpq : IsCoprime p q)
    (hW : (K : ℝ) + 2 * ((q : ℝ) - 1) * |(q : ℝ) * S - p * K| ≤ 2 * q * W)
    (j0 j1 : ℕ)
    (hmax : ∀ n, (TwoLevelCycleRank.Y K u x h n : ℝ) * lam⁻¹ ^ n ≤
      (TwoLevelCycleRank.Y K u x h j1 : ℝ) * lam⁻¹ ^ j1) :
    (TwoLevelCycleRank.Y K u x h j1 : ℝ) * lam⁻¹ ^ j1 -
        (TwoLevelCycleRank.Y K u x h j0 : ℝ) * lam⁻¹ ^ j0 ≤
      ((q : ℝ) - 1) * (2 / 3) +
        (TwoLevelCycleRank.Y K u x h j1 : ℝ) * lam⁻¹ ^ j1 * (lam - 1) ^ 2 * W ^ 2 := by
  have hK2 : 2 ≤ K := by omega
  have hK : 0 < K := by omega
  obtain ⟨hYd, hFd, hrec, hF, hY0, -⟩ :=
    TwoLevelCycleRank.rank_setup hK2 hu hx hodd hinj hstep hh hhp he
  obtain ⟨hE, hD0, hD⟩ :=
    TwoLevelCycleRank.cycle_convexity hKS hS2 hcop hu hx hodd hinj hstep hh hhp he hDL hsp
  have hYpos : ∀ r, r < K → 0 < TwoLevelCycleRank.Y K u x h r := by
    intro r
    induction r with
    | zero => intro _; exact hY0
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have h2 := (hD r (by omega)).1
      simp only [TwoLevelConvex.D] at h2 hD0
      linarith
  have hE' : ∀ r < K, 0 ≤ TwoLevelCycleRank.Y K u x h (r + 1 + 1)
      - 2 * TwoLevelCycleRank.Y K u x h (r + 1) + TwoLevelCycleRank.Y K u x h r := by
    intro r hr
    have h1 := hE r hr
    simp only [TwoLevelConvex.E, TwoLevelConvex.D] at h1
    linarith
  exact rank_osc hK hYd hFd hrec hF hYpos hE' hlam hlamK h3 hq hpq hW j0 j1 hmax

end CollatzConjecture.TwoLevelRankOsc
