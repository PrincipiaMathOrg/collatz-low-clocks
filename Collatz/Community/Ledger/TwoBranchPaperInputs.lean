import Collatz.Community.Ledger.TwoBranchReduction
import Collatz.Community.Ledger.LauMinFromLau
import Collatz.Community.Ledger.FiniteConvergence

/-!
# The two paper inputs of the two-branch reduction

`TwoBranchReduction.reachesOne_of_inputs` (the reduction of n-a3364890cb) takes two analytic inputs
at the least failure: `LauInput` (positive density of starts reaching each branch by clock `4.84 j`)
and `EarlyInput` (few starts arrive before clock `4.8 j`). This file derives both from statements
of the published theorems, which are taken as hypotheses.

## Lau

`LauMinFromLau.LauGeneralized` is Lau's generalized theorem as already stated on the ledger
(n-c2677fd210, from AxiomMath/CollatzPositiveDensity at c2e1f71e5ac8, Challenge/Basic.lean).

* `accel_step`, `accel_to_shortcut`: an accelerated orbit `collatzAccel^[r] x = w` is a shortcut
  orbit `T^[s] x = w`, and if every state is at least `4097` then
  `2^s w 4097^r ≤ x 12292^r`. Each accelerated step at `x` costs `v` shortcut steps with
  `2^v x' = 3x + 1 ≤ (12292/4097) x`.
* `least_gt_4096`: the least failure is above `4096` (`FiniteConvergence.reachesOne_le_4096`).
  `iterates_ge`: every state of an odd start above `m` that reaches `m` is at least `m`.
* `log_ratio_le`: `log 12292 - log 4097 ≤ 1.0987`, from `Real.log_three_lt_d9`.
* `clock`: Lau's accelerated clock `r ≤ ⌊3.4881 log(n/w)⌋` and the product bound give
  `100 (s + d) ≤ 484 j'` for `n < 2^j'`, `d ≤ 15` and `j' ≥ 2000`, with
  `1 + 3.4881 · 1.0987 < 4.8324`.
* `lauInput_of_lau`: `LauGeneralized → LauInput m e` at every `Setup` pair.

## Inselmann

`InselmannTheorem` states Theorem 1.1 of Inselmann, arXiv:2402.03276 (v3): for every `ε > 0`, the
starts `n` with `(√3/2)^k n^(1-ε) ≤ T^k n ≤ (√3/2)^k n^(1+ε)` for all
`k ≤ log₂ n / (1 - log₂ √3)` have natural density `1`. Only the lower edge at `ε = 1/1000` is used.

* `contraction_lt`: `log 2 - log 3 / 2 < (11/53) log 2`, from `2^84 < 3^53`. Hence
  `4.8 (1 - log₂ √3) < 264/265 < 1`: the clock `4.8 j` of the early sets lies inside the band.
* `no_early_hit`: a start `n ≥ 2^i` in the band does not hit a fixed `m` by clock `4.8 (i + a)`
  once `i` is large compared with `a` and `log (m + 1)`.
* `early_small`: for an injective start map with `q ≤ st q ≤ 52489 (q + 1)`, the `q < 2^j` whose
  start hits `m` by clock `4.8 j` are `o(2^j)`.
* `earlyInput_of_inselmann`: `InselmannTheorem → EarlyInput m e` for every `m` and `e`.

## Result

`reachesOne_of_papers`: Lau's theorem, Inselmann's theorem, and `B_j = o(4^j)` or `M_j = o(2^j)`
along an unbounded set of scales give that every positive start reaches `1`. The last hypothesis
is the open part of n-a3364890cb.
-/

namespace CollatzConjecture.TwoBranchPaperInputs

open Function CollatzConjecture.TwoBranchSkeleton CollatzConjecture.TwoBranchLeastFailure
  CollatzConjecture.TwoBranchReduction
open BjDefinitions (prog predB)

attribute [local irreducible] LauDefinitionSanity.collatzDensityDep

/-- One accelerated step at an odd `x` is `v` shortcut steps, `v` the 2-adic valuation of
`3x + 1`. -/
theorem accel_step {x : ℕ} (hx : x % 2 = 1) :
    shortcutStep^[padicValNat 2 (3 * x + 1)] x = LauDefinitionSanity.collatzAccel x ∧
      2 ^ padicValNat 2 (3 * x + 1) * LauDefinitionSanity.collatzAccel x = 3 * x + 1 := by
  have hdvd : 2 ^ padicValNat 2 (3 * x + 1) ∣ 3 * x + 1 := by
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 (3 * x + 1)
  have hmul : 2 ^ padicValNat 2 (3 * x + 1) * LauDefinitionSanity.collatzAccel x = 3 * x + 1 :=
    Nat.mul_div_cancel' hdvd
  have hv1 : 1 ≤ padicValNat 2 (3 * x + 1) := by
    rw [Nat.padicValNat_def]
    exact one_le_multiplicity_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  refine ⟨?_, hmul⟩
  obtain ⟨u, hu⟩ : ∃ u, padicValNat 2 (3 * x + 1) = u + 1 := ⟨_, (Nat.sub_add_cancel hv1).symm⟩
  rw [hu] at hmul ⊢
  obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
  have h2 : 2 * (2 ^ u * LauDefinitionSanity.collatzAccel (2 * k + 1)) = 2 * (3 * k + 2) := by
    calc 2 * (2 ^ u * LauDefinitionSanity.collatzAccel (2 * k + 1))
        = 2 ^ (u + 1) * LauDefinitionSanity.collatzAccel (2 * k + 1) := by ring
      _ = 3 * (2 * k + 1) + 1 := hmul
      _ = 2 * (3 * k + 2) := by ring
  have h3 := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h2
  rw [iterate_succ_apply, shortcutStep_two_mul_add_one, ← h3, shortcutIterate_two_pow_mul]

/-- An accelerated orbit is a shortcut orbit, with the product bound when every state is at
least `4097`. -/
theorem accel_to_shortcut : ∀ (r x w : ℕ), x % 2 = 1 →
    LauDefinitionSanity.collatzAccel^[r] x = w → ∃ s, shortcutStep^[s] x = w ∧
      ((∀ k, 4097 ≤ shortcutStep^[k] x) → 2 ^ s * w * 4097 ^ r ≤ x * 12292 ^ r)
  | 0, x, w, _, h => by
    rw [iterate_zero_apply] at h
    subst h
    exact ⟨0, rfl, fun _ => by simp⟩
  | r + 1, x, w, hx, h => by
    obtain ⟨hstep, hmul⟩ := accel_step hx
    generalize padicValNat 2 (3 * x + 1) = v at hstep hmul
    have hodd : LauDefinitionSanity.collatzAccel x % 2 = 1 :=
      Nat.odd_iff.1 (LauDefinitionSanity.collatzAccel_odd x)
    rw [iterate_succ_apply] at h
    obtain ⟨s, hs, hb⟩ := accel_to_shortcut r _ w hodd h
    refine ⟨s + v, by rw [iterate_add_apply, hstep, hs], fun hall => ?_⟩
    have hall' : ∀ k, 4097 ≤ shortcutStep^[k] (LauDefinitionSanity.collatzAccel x) := by
      intro k
      rw [← hstep, ← iterate_add_apply]
      exact hall _
    have h1 := hb hall'
    have hx4 : 4097 ≤ x := hall 0
    have h4 : (3 * x + 1) * 4097 ≤ x * 12292 := by omega
    calc 2 ^ (s + v) * w * 4097 ^ (r + 1) = 2 ^ v * (2 ^ s * w * 4097 ^ r) * 4097 := by ring
      _ ≤ 2 ^ v * (LauDefinitionSanity.collatzAccel x * 12292 ^ r) * 4097 := by gcongr
      _ = (2 ^ v * LauDefinitionSanity.collatzAccel x) * 4097 * 12292 ^ r := by ring
      _ = (3 * x + 1) * 4097 * 12292 ^ r := by rw [hmul]
      _ ≤ x * 12292 * 12292 ^ r := Nat.mul_le_mul_right _ h4
      _ = x * 12292 ^ (r + 1) := by ring

/-- The least failure is above `4096`. -/
theorem least_gt_4096 {m : ℕ} (hm : Bad m) : 4096 < m := by
  rcases Nat.lt_or_ge 4096 m with h | h
  · exact h
  · exact absurd (FiniteConvergence.reachesOne_le_4096 m (by have := bad_ge_five hm; omega) h)
      ((sFails_iff m).1 hm.2.2)

/-- An odd start above the least failure that reaches it stays at or above it. -/
theorem iterates_ge {m n t : ℕ} (hm : Bad m) (hleast : ∀ x, Bad x → m ≤ x) (hn : n % 2 = 1)
    (hnm : m < n) (ht : shortcutStep^[t] n = m) (k : ℕ) : m ≤ shortcutStep^[k] n := by
  have hm5 := bad_ge_five hm
  rcases k with _ | k
  · exact hnm.le
  · exact not_lt_of_least hleast (shortcutIterate_pos (by omega) _) (iter_mod_three hn k)
      (fails_iterate (fails_of_reach ht hm.2.2 (by omega)) _)

theorem log_ratio_le : Real.log 12292 - Real.log 4097 ≤ 1.0987 := by
  have h1 : Real.log 12292 = Real.log 3 + Real.log (12292 / 12291) + Real.log 4097 := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (12292 / 12291 : ℝ) ≠ 0),
      ← Real.log_mul (by norm_num : (3 * (12292 / 12291) : ℝ) ≠ 0) (by norm_num : (4097 : ℝ) ≠ 0)]
    norm_num
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12292 / 12291 by norm_num)
  have h3 := Real.log_three_lt_d9
  rw [h1]
  linarith

/-- The upper clock from Lau's accelerated clock: `s + d ≤ 4.84 j'`. -/
theorem clock {n w s r d j' : ℕ} (hw : 1 ≤ w) (hn : n < 2 ^ j')
    (hb : 2 ^ s * w * 4097 ^ r ≤ n * 12292 ^ r)
    (hr : r ≤ ⌊(3.4881 : ℝ) * Real.log (n / w)⌋₊) (hd : d ≤ 15) (hj : 2000 ≤ j') :
    100 * (s + d) ≤ 484 * j' := by
  have hb' : (2 : ℝ) ^ s * w * 4097 ^ r ≤ n * 12292 ^ r := by exact_mod_cast hb
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hA : (0 : ℝ) < 2 ^ s := by positivity
  have hW : (0 : ℝ) < w := by linarith
  have hB : (0 : ℝ) < 4097 ^ r := by positivity
  have hC : (0 : ℝ) < 12292 ^ r := by positivity
  have hpos : (0 : ℝ) < 2 ^ s * w * 4097 ^ r := mul_pos (mul_pos hA hW) hB
  have hn0 : (0 : ℝ) < n := pos_of_mul_pos_left (lt_of_lt_of_le hpos hb') hC.le
  have e1 : Real.log ((2 : ℝ) ^ s * w * 4097 ^ r) =
      s * Real.log 2 + Real.log w + r * Real.log 4097 := by
    rw [Real.log_mul (mul_pos hA hW).ne' hB.ne', Real.log_mul hA.ne' hW.ne', Real.log_pow,
      Real.log_pow]
  have e2 : Real.log ((n : ℝ) * 12292 ^ r) = Real.log n + r * Real.log 12292 := by
    rw [Real.log_mul hn0.ne' hC.ne', Real.log_pow]
  have hlog := Real.log_le_log hpos hb'
  rw [e1, e2] at hlog
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log ((n : ℝ) / w) := ⟨_, rfl⟩
  rw [← hLdef] at hr
  have hL : L = Real.log n - Real.log w := by rw [hLdef, Real.log_div hn0.ne' hW.ne']
  have hlogw : 0 ≤ Real.log w := Real.log_nonneg hw'
  have hlogn : Real.log n < j' * Real.log 2 := by
    have := Real.log_lt_log hn0 (by exact_mod_cast hn : (n : ℝ) < 2 ^ j')
    rwa [Real.log_pow] at this
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio := log_ratio_le
  have hratio0 : 0 ≤ Real.log 12292 - Real.log 4097 := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 4097) (by norm_num : (4097 : ℝ) ≤ 12292)
    linarith
  have hr' : (r : ℝ) ≤ 3.4881 * max L 0 := by
    rcases le_or_gt 0 ((3.4881 : ℝ) * L) with h | h
    · have h1 : (r : ℝ) ≤ ⌊(3.4881 : ℝ) * L⌋₊ := by exact_mod_cast hr
      have h2 := Nat.floor_le h
      have h3 : L ≤ max L 0 := le_max_left _ _
      linarith
    · rw [Nat.floor_of_nonpos h.le] at hr
      have hr0 : r = 0 := by omega
      subst hr0
      have : (0 : ℝ) ≤ max L 0 := le_max_right _ _
      push_cast
      linarith
  have hmax : max L 0 ≤ j' * Real.log 2 := max_le (by linarith) (by positivity)
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have e3 : (r : ℝ) * (Real.log 12292 - Real.log 4097) ≤ r * 1.0987 :=
    mul_le_mul_of_nonneg_left hratio hr0
  have e4 : L ≤ max L 0 := le_max_left _ _
  have e5 : 0 ≤ max L 0 := le_max_right _ _
  have hjl : (0 : ℝ) ≤ j' * Real.log 2 := by positivity
  have hs : (s : ℝ) * Real.log 2 ≤ (4.8324 * j') * Real.log 2 := by linarith
  have hs' : (s : ℝ) ≤ 4.8324 * j' := le_of_mul_le_mul_right hs hl2
  have hj' : (2000 : ℝ) ≤ j' := by exact_mod_cast hj
  have hd' : (d : ℝ) ≤ 15 := by exact_mod_cast hd
  have hfin : (100 : ℝ) * (s + d) ≤ 484 * j' := by linarith
  exact_mod_cast hfin

theorem coprime_six {w : ℕ} (h2 : w % 2 = 1) (h3 : w % 3 ≠ 0) : Nat.Coprime w 6 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.coprime_mul_iff_right]
  exact ⟨Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)),
    Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega))⟩

/-- Lau's theorem for one branch `w` with `T w = 2^f m` gives positive lower density of the
upper-clock population `reachPop j' m w (f + 1)`. -/
theorem branch_density (hL : LauMinFromLau.LauGeneralized) {m w f : ℕ} (hm : Bad m)
    (hleast : ∀ x, Bad x → m ≤ x) (hw2 : w % 2 = 1) (hw3 : w % 3 ≠ 0)
    (hw : shortcutStep w = 2 ^ f * m) (hf : f + 1 ≤ 15) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ, ∀ j', J ≤ j' →
      δ * 2 ^ j' ≤ ((reachPop j' m w (f + 1)).card : ℝ) := by
  classical
  have hm4 := least_gt_4096 hm
  have hend : shortcutStep^[f + 1] w = m := by
    have := chain hw (le_refl f)
    rwa [Nat.sub_self, pow_zero, one_mul] at this
  have hsub : ∀ j', 2000 ≤ j' →
      ⌊LauDefinitionSanity.collatzDensityDep w * ((2 ^ j' : ℕ) : ℝ)⌋₊ ≤
        (reachPop j' m w (f + 1)).card + (m + w + 5012) := by
    intro j' hj
    refine (hL w (coprime_six hw2 hw3) (2 ^ j')).trans ?_
    refine (Finset.card_le_card
      (t := reachPop j' m w (f + 1) ∪ Finset.range (m + w + 5012)) ?_).trans
      ((Finset.card_union_le _ _).trans (le_of_eq (by rw [Finset.card_range])))
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnN, hodd, -, r, hr, hacc⟩ := hn
    by_cases hnK : n < m + w + 5012
    · exact Finset.mem_union_right _ (Finset.mem_range.2 hnK)
    · apply Finset.mem_union_left
      have hn2 : n % 2 = 1 := Nat.odd_iff.1 hodd
      obtain ⟨s, hs, hb⟩ := accel_to_shortcut r n w hn2 hacc
      have hreach : shortcutStep^[(f + 1) + s] n = m := by rw [iterate_add_apply, hs, hend]
      have hall : ∀ k, 4097 ≤ shortcutStep^[k] n := fun k =>
        le_trans (by omega) (iterates_ge hm hleast hn2 (by omega) hreach k)
      have hclk := clock (by omega : 1 ≤ w) (Finset.mem_range.1 hnN) (hb hall) hr hf hj
      exact Finset.mem_filter.2 ⟨hnN, hn2, by omega, by omega, by omega, s, hclk, hs⟩
  have hc : 0 < LauDefinitionSanity.collatzDensityDep w :=
    LauDefinitionSanity.collatzDensityDep_pos w (by omega)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt
    (2 * ((m + w + 5013 : ℕ) : ℝ) / LauDefinitionSanity.collatzDensityDep w)
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨LauDefinitionSanity.collatzDensityDep w / 2, by positivity, M + 2000, fun j' hj => ?_⟩
  have h1 := hsub j' (by omega)
  have hfl := Nat.lt_floor_add_one (LauDefinitionSanity.collatzDensityDep w * ((2 ^ j' : ℕ) : ℝ))
  have h1' : (⌊LauDefinitionSanity.collatzDensityDep w * ((2 ^ j' : ℕ) : ℝ)⌋₊ : ℝ) ≤
      ((reachPop j' m w (f + 1)).card : ℝ) + ((m + w + 5012 : ℕ) : ℝ) := by
    exact_mod_cast h1
  have hpow : (2 : ℝ) ^ M ≤ 2 ^ j' := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : 2 * ((m + w + 5013 : ℕ) : ℝ) < 2 ^ M * LauDefinitionSanity.collatzDensityDep w :=
    (div_lt_iff₀ hc).mp hM
  have h3 := mul_le_mul_of_nonneg_left hpow hc.le
  push_cast at hfl h1' h2
  linarith

/-- Lau's generalized theorem gives `LauInput` at every `Setup` pair. -/
theorem lauInput_of_lau (hL : LauMinFromLau.LauGeneralized) {m e : ℕ} (hs : Setup m e) :
    LauInput m e := by
  obtain ⟨hm, hleast, he, -, -⟩ := hs
  have he2 : 2 ≤ e := he.1
  have he13 : e ≤ 13 := he.2.1
  obtain ⟨hb2, hc2, bT, cT⟩ := branch_facts (by omega : 1 ≤ e) he.2.2
  obtain ⟨-, h61, -, hc3, -, -, -, -⟩ := TwoFractionLemmas.pred_facts m e (by omega) he.2.2
  have hb3 : predB m e % 3 ≠ 0 := by
    show (2 ^ e * m - 1) / 3 % 3 ≠ 0
    omega
  have hc3' : (4 * predB m e + 1) % 3 ≠ 0 := by
    show (4 * ((2 ^ e * m - 1) / 3) + 1) % 3 ≠ 0
    omega
  obtain ⟨δ1, hδ1, J1, hJ1⟩ := branch_density hL hm hleast hb2 hb3 bT (by omega)
  obtain ⟨δ2, hδ2, J2, hJ2⟩ := branch_density hL hm hleast hc2 hc3' cT (by omega)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, max J1 J2, fun j' hj => ⟨?_, ?_⟩⟩
  · have h := hJ1 j' (le_trans (le_max_left _ _) hj)
    rw [show e - 1 + 1 = e by omega] at h
    have hp : (0 : ℝ) ≤ 2 ^ j' := by positivity
    calc min δ1 δ2 * 2 ^ j' ≤ δ1 * 2 ^ j' := mul_le_mul_of_nonneg_right (min_le_left _ _) hp
      _ ≤ _ := h
  · have h := hJ2 j' (le_trans (le_max_right _ _) hj)
    rw [show e + 1 + 1 = e + 2 by omega] at h
    have hp : (0 : ℝ) ≤ 2 ^ j' := by positivity
    calc min δ1 δ2 * 2 ^ j' ≤ δ2 * 2 ^ j' := mul_le_mul_of_nonneg_right (min_le_right _ _) hp
      _ ≤ _ := h

/-- The two-branch reduction with Lau's theorem in place of `LauInput`: Lau's generalized theorem,
the early-arrival input at every `Setup` pair, and `B_j = o(4^j)` or `M_j = o(2^j)` along an
unbounded set of scales give that every positive start reaches `1`. -/
theorem reachesOne_of_lau (hL : LauMinFromLau.LauGeneralized)
    (hE : ∀ m e, Setup m e → EarlyInput m e)
    (hsmall : (∀ ε : ℝ, 0 < ε → ∀ J : ℕ, ∃ j, J ≤ j ∧ (BjDefinitions.B j : ℝ) ≤ ε * 4 ^ j) ∨
      ∀ ε : ℝ, 0 < ε → ∀ J : ℕ, ∃ j, J ≤ j ∧ (BjDefinitions.M j : ℝ) ≤ ε * 2 ^ j)
    {n : ℕ} (hn : 0 < n) : ReachesOne n :=
  reachesOne_of_inputs (fun m e hs => ⟨lauInput_of_lau hL hs, hE m e hs⟩) hsmall hn

/-! ## Inselmann's theorem gives the early-arrival input -/

/-- Inselmann's height band at `n` with error `ε`: for every `k` up to
`log₂ n / (1 - log₂ √3)`, `(√3/2)^k n^(1-ε) ≤ T^k n ≤ (√3/2)^k n^(1+ε)`, with `T` the shortcut
map `n/2`, `(3n+1)/2`. -/
def HeightBand (ε : ℝ) (n : ℕ) : Prop :=
  ∀ k : ℕ, (k : ℝ) ≤ Real.logb 2 n / (1 - Real.logb 2 (Real.sqrt 3)) →
    (Real.sqrt 3 / 2) ^ k * (n : ℝ) ^ (1 - ε) ≤ (shortcutStep^[k] n : ℝ) ∧
      (shortcutStep^[k] n : ℝ) ≤ (Real.sqrt 3 / 2) ^ k * (n : ℝ) ^ (1 + ε)

open Classical in
/-- Inselmann, *An approximation of the Collatz map and a lower bound for the average total
stopping time*, arXiv:2402.03276 (v3), Theorem 1.1: for every `ε > 0` the height band holds on a
set of natural density `1`, i.e. `liminf_N #{1 ≤ n ≤ N : band} / N = 1`. Taken as a hypothesis. -/
def InselmannTheorem : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (1 - η) * N ≤ (((Finset.Icc 1 N).filter (HeightBand ε)).card : ℝ)

/-- `2^84 < 3^53` gives `log 2 - log 3 / 2 < (11/53) log 2`. -/
theorem contraction_lt : Real.log 2 - Real.log 3 / 2 < 11 / 53 * Real.log 2 := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 84) (by norm_num : (2 : ℝ) ^ 84 < 3 ^ 53)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

theorem contraction_pos : 0 < Real.log 2 - Real.log 3 / 2 := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 2 ^ 2)
  rw [Real.log_pow] at h
  push_cast at h
  linarith

/-- The horizon of the band in natural logarithms. -/
theorem horizon_eq (n : ℕ) :
    Real.logb 2 n / (1 - Real.logb 2 (Real.sqrt 3)) =
      Real.log n / (Real.log 2 - Real.log 3 / 2) := by
  have hL : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hc := contraction_pos.ne'
  have h1 : 1 - Real.log 3 / 2 / Real.log 2 = (Real.log 2 - Real.log 3 / 2) / Real.log 2 := by
    field_simp
  rw [Real.logb, Real.logb, Real.log_sqrt (by norm_num), h1]
  field_simp

/-- The logarithm of the lower edge of the band. -/
theorem log_band (k : ℕ) {x ε : ℝ} (hx : 0 < x) :
    Real.log ((Real.sqrt 3 / 2) ^ k * x ^ (1 - ε)) =
      (1 - ε) * Real.log x - k * (Real.log 2 - Real.log 3 / 2) := by
  have hr : 0 < Real.sqrt 3 / 2 := by positivity
  rw [Real.log_mul (pow_ne_zero _ hr.ne') (Real.rpow_pos_of_pos hx _).ne', Real.log_pow,
    Real.log_rpow hx, Real.log_div (Real.sqrt_pos.2 (by norm_num)).ne' (by norm_num),
    Real.log_sqrt (by norm_num)]
  ring

/-- A start `n ≥ 2^i` in the band with `ε = 1/1000` does not hit `m` at any time `t` with
`10 t ≤ 48 (i + a)`, once `735 i log 2 > 264000 a log 2 + 265000 log (m + 1)`. -/
theorem no_early_hit {n m i a t : ℕ} (hg : HeightBand (1 / 1000) n) (hn : 2 ^ i ≤ n)
    (ht : 10 * t ≤ 48 * (i + a))
    (hbig : 264000 * a * Real.log 2 + 265000 * Real.log ((m : ℝ) + 1) < 735 * i * Real.log 2) :
    shortcutStep^[t] n ≠ m := by
  intro hT
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc := contraction_lt
  have hc0 := contraction_pos
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := lt_of_lt_of_le (pow_pos (by norm_num) i) hn
    exact_mod_cast this
  have hlogn : (i : ℝ) * Real.log 2 ≤ Real.log n := by
    have h := Real.log_le_log (by positivity) (show ((2 : ℝ) ^ i) ≤ n by exact_mod_cast hn)
    rwa [Real.log_pow] at h
  have hm1 : 0 ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have haL : 0 ≤ (a : ℝ) * Real.log 2 := by positivity
  have htr : (t : ℝ) * 10 ≤ 48 * ((i : ℝ) + a) := by
    exact_mod_cast (by omega : t * 10 ≤ 48 * (i + a))
  have htc : (t : ℝ) * (Real.log 2 - Real.log 3 / 2) ≤ (t : ℝ) * (11 / 53 * Real.log 2) :=
    mul_le_mul_of_nonneg_left hc.le (Nat.cast_nonneg t)
  have ht48 : (t : ℝ) * (11 / 53 * Real.log 2) ≤
      (48 / 10 * ((i : ℝ) + a)) * (11 / 53 * Real.log 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hk : (t : ℝ) ≤ Real.logb 2 n / (1 - Real.logb 2 (Real.sqrt 3)) := by
    rw [horizon_eq, le_div_iff₀ hc0]
    linarith
  have hlow := (hg t hk).1
  rw [hT] at hlow
  have hr : 0 < Real.sqrt 3 / 2 := by positivity
  have hpos : 0 < (Real.sqrt 3 / 2) ^ t * (n : ℝ) ^ (1 - 1 / 1000 : ℝ) :=
    mul_pos (pow_pos hr t) (Real.rpow_pos_of_pos hn0 _)
  have hlog := Real.log_le_log hpos hlow
  rw [log_band t hn0] at hlog
  have hmlt : Real.log (m : ℝ) < Real.log ((m : ℝ) + 1) :=
    Real.log_lt_log (lt_of_lt_of_le hpos hlow) (by linarith)
  linarith

open Classical in
/-- Inselmann's theorem bounds the starts `q < 2^j` whose start `st q` hits `m` by clock `4.8 j`,
for any injective start map with `q ≤ st q ≤ 52489 (q + 1)`. -/
theorem early_small (hI : InselmannTheorem) (m : ℕ) {st : ℕ → ℕ} (hinj : Injective st)
    (hlo : ∀ q, q ≤ st q) (hpos : ∀ q, 1 ≤ st q) (hhi : ∀ q, st q ≤ 52489 * (q + 1))
    {ε : ℝ} (hε : 0 < ε) : ∃ J : ℕ, ∀ j, J ≤ j →
      ((((Finset.range (2 ^ j)).filter fun q =>
        ∃ t, 10 * t ≤ 48 * j ∧ shortcutStep^[t] (st q) = m).card : ℝ) ≤ ε * 2 ^ j) := by
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨N₀, hN₀⟩ := hI (1 / 1000) (by norm_num) (ε / (2 * 52489)) (by positivity)
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨i₀, hi₀⟩ := exists_nat_gt
    ((264000 * a * Real.log 2 + 265000 * Real.log ((m : ℝ) + 1)) / (735 * Real.log 2))
  refine ⟨i₀ + a + N₀, fun j hj => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + a := ⟨j - a, by omega⟩
  have hbig : 264000 * a * Real.log 2 + 265000 * Real.log ((m : ℝ) + 1) <
      735 * i * Real.log 2 := by
    have h1 : ((i₀ : ℕ) : ℝ) ≤ i := by exact_mod_cast (by omega : i₀ ≤ i)
    have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 735 * Real.log 2)).1
      (lt_of_lt_of_le hi₀ h1)
    linarith
  have hsub : ((Finset.range (2 ^ (i + a))).filter fun q =>
        ∃ t, 10 * t ≤ 48 * (i + a) ∧ shortcutStep^[t] (st q) = m) ⊆
      Finset.range (2 ^ i) ∪
        (Finset.range (2 ^ (i + a))).filter fun q => ¬HeightBand (1 / 1000) (st q) := by
    intro q hq
    obtain ⟨hqr, t, ht, hT⟩ := Finset.mem_filter.1 hq
    rcases lt_or_ge q (2 ^ i) with hqi | hqi
    · exact Finset.mem_union_left _ (Finset.mem_range.2 hqi)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hqr, fun hg =>
        no_early_hit hg (le_trans hqi (hlo q)) ht hbig hT⟩)
  have hmaps : Set.MapsTo st
      ((Finset.range (2 ^ (i + a))).filter fun q => ¬HeightBand (1 / 1000) (st q))
      ((Finset.Icc 1 (52489 * 2 ^ (i + a))).filter fun n => ¬HeightBand (1 / 1000) n) := by
    intro q hq
    have hq' := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
    have hqr := Finset.mem_range.1 hq'.1
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpos q, ?_⟩, hq'.2⟩)
    exact le_trans (hhi q) (Nat.mul_le_mul_left _ hqr)
  have hbad := Finset.card_le_card_of_injOn st hmaps hinj.injOn
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 1 (52489 * 2 ^ (i + a))) (HeightBand (1 / 1000))
  rw [Nat.card_Icc] at hsplit
  have hgood := hN₀ (52489 * 2 ^ (i + a)) (by
    have := Nat.lt_two_pow_self (n := i + a)
    omega)
  have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  rw [Finset.card_range] at hcard
  have hpow : (2 : ℝ) ^ i = (1 / 2 : ℝ) ^ a * 2 ^ (i + a) := by
    rw [pow_add, one_div_pow]
    field_simp
  have h2i : (2 : ℝ) ^ i ≤ ε / 2 * 2 ^ (i + a) := by
    rw [hpow]
    exact mul_le_mul_of_nonneg_right ha.le (by positivity)
  rw [Nat.add_sub_cancel] at hsplit
  have hsplitR := congrArg (Nat.cast : ℕ → ℝ) hsplit
  have hbadR := (Nat.cast_le (α := ℝ)).2 hbad
  have hcardR := (Nat.cast_le (α := ℝ)).2 hcard
  push_cast at hsplitR hcardR
  push_cast at hgood
  linarith

/-- The start maps of `earlyU` and `earlyV`. -/
theorem prog_props : Injective prog ∧ (∀ q, q ≤ prog q) ∧ (∀ q, 1 ≤ prog q) ∧
    ∀ q, prog q ≤ 52489 * (q + 1) := by
  refine ⟨fun x y h => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · rw [prog_eq, prog_eq] at h
    omega
  all_goals rw [prog_eq]; omega

open Classical in
theorem earlyU_subset (j m b : ℕ) : TwoBranchLiftCount.earlyU j m b ⊆ (Finset.range (2 ^ j)).filter fun q =>
    ∃ t, 10 * t ≤ 48 * j ∧ shortcutStep^[t] (prog q) = m := by
  intro q hq
  obtain ⟨hqr, t, ht, hA⟩ := Finset.mem_filter.1 hq
  exact Finset.mem_filter.2 ⟨hqr, t, ht, hA.1⟩

open Classical in
theorem earlyV_subset (j m c : ℕ) : TwoBranchLiftCount.earlyV j m c ⊆ (Finset.range (2 ^ j)).filter fun q =>
    ∃ t, 10 * t ≤ 48 * j ∧ shortcutStep^[t] (4 * prog q + 1) = m := by
  intro q hq
  obtain ⟨hqr, t, ht, hA⟩ := Finset.mem_filter.1 hq
  exact Finset.mem_filter.2 ⟨hqr, t, ht, hA.1⟩

/-- Inselmann's theorem gives the early-arrival input at every pair `(m, e)`. -/
theorem earlyInput_of_inselmann (hI : InselmannTheorem) (m e : ℕ) : EarlyInput m e := by
  intro ε hε
  obtain ⟨hinj, hlo, hpos, hhi⟩ := prog_props
  obtain ⟨J₁, h₁⟩ := early_small hI m hinj hlo hpos hhi hε
  obtain ⟨J₂, h₂⟩ := early_small hI m (st := fun q => 4 * prog q + 1)
    (fun x y h => hinj (by have h' : 4 * prog x + 1 = 4 * prog y + 1 := h; omega))
    (fun q => by have := hlo q; omega) (fun q => by omega)
    (fun q => by rw [prog_eq]; omega) hε
  refine ⟨max J₁ J₂, fun j hj => ⟨?_, ?_⟩⟩
  · have h := h₁ j (le_trans (le_max_left _ _) hj)
    have hs := Finset.card_le_card (earlyU_subset j m (BjDefinitions.predB m e))
    exact le_trans (by exact_mod_cast hs) h
  · have h := h₂ j (le_trans (le_max_right _ _) hj)
    have hs := Finset.card_le_card (earlyV_subset j m (4 * BjDefinitions.predB m e + 1))
    exact le_trans (by exact_mod_cast hs) h

/-- The two-branch reduction of n-a3364890cb with both paper inputs as stated theorems: Lau's
generalized theorem and Inselmann's Theorem 1.1, together with `B_j = o(4^j)` or `M_j = o(2^j)`
along an unbounded set of scales, give that every positive start reaches `1`. -/
theorem reachesOne_of_papers (hL : LauMinFromLau.LauGeneralized) (hI : InselmannTheorem)
    (hsmall : (∀ ε : ℝ, 0 < ε → ∀ J : ℕ, ∃ j, J ≤ j ∧ (BjDefinitions.B j : ℝ) ≤ ε * 4 ^ j) ∨
      ∀ ε : ℝ, 0 < ε → ∀ J : ℕ, ∃ j, J ≤ j ∧ (BjDefinitions.M j : ℝ) ≤ ε * 2 ^ j)
    {n : ℕ} (hn : 0 < n) : ReachesOne n :=
  reachesOne_of_lau hL (fun m e _ => earlyInput_of_inselmann hI m e) hsmall hn

#print axioms CollatzConjecture.TwoBranchPaperInputs.accel_step
#print axioms CollatzConjecture.TwoBranchPaperInputs.accel_to_shortcut
#print axioms CollatzConjecture.TwoBranchPaperInputs.least_gt_4096
#print axioms CollatzConjecture.TwoBranchPaperInputs.iterates_ge
#print axioms CollatzConjecture.TwoBranchPaperInputs.log_ratio_le
#print axioms CollatzConjecture.TwoBranchPaperInputs.clock
#print axioms CollatzConjecture.TwoBranchPaperInputs.branch_density
#print axioms CollatzConjecture.TwoBranchPaperInputs.lauInput_of_lau
#print axioms CollatzConjecture.TwoBranchPaperInputs.reachesOne_of_lau
#print axioms CollatzConjecture.TwoBranchPaperInputs.contraction_lt
#print axioms CollatzConjecture.TwoBranchPaperInputs.horizon_eq
#print axioms CollatzConjecture.TwoBranchPaperInputs.log_band
#print axioms CollatzConjecture.TwoBranchPaperInputs.no_early_hit
#print axioms CollatzConjecture.TwoBranchPaperInputs.early_small
#print axioms CollatzConjecture.TwoBranchPaperInputs.earlyInput_of_inselmann
#print axioms CollatzConjecture.TwoBranchPaperInputs.reachesOne_of_papers

end CollatzConjecture.TwoBranchPaperInputs
