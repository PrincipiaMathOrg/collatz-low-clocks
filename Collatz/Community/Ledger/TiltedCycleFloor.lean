import Mathlib
import Collatz.Community.Ledger.TiltedNoDivergence

/-!
# Prop KL′, cycle half with the factor `p`: tilted moment ⇒ Collatz

Split proof of Prop KL′ (critic-226, critic-227 (C), chat ead33528).  Divergence is the landed
`TiltedNoDivergence.noDivergentOrbit_of_tilted_moment` (rate `γ`, no floor).  For the cycle half
the verification floor `N` enters only through the periodic part of an orbit, where the odd count
is at most `p · (steps) + O(1)`; hence the rate `γ_c(N) = γ - α p log₂ (1 + 1/(3N))` instead of the
landed `gammaFloor N = γ - α log₂ (1 + 1/(3N))` (no `p`).

* `gammaCycle N = γ - α p log₂ (1 + 1/(3N))`.
* `exists_collatzIterate_ge`: `T^k n = collatzStep^[i] n` for some `i ≥ k`.
* `cycle_weight`: if the shortcut orbit of `m > 0` does not repeat before time `s`, the next `r`
  states are `≥ N`, and `3^{J'} ≤ 2^r B` for the odd count `J'` of those `r` steps, then
  `w_p(s+r, m) ≥ 2^{γ_c (s+r)} m^{-α} (s+r+1)^{-α} u^{-α log₃ B}`, `u = 1 + 1/(3N)` (log form).
  Pre-period: Lemma N (`prod_oddFactor_le`); periodic part: the landed `growth` with floor `N`
  plus `J' log 3 ≤ r log 2 + log B`.
* `predecessor_weight`: for a target `a` whose forward orbit lies in `[N, B]`, every predecessor
  `m > 0` of `a` satisfies the above bound at every `t` (`s` = first time the shortcut orbit of
  `m` enters the forward orbit of `a`; before that it does not repeat).
* `block_small_gen`: generic small-block step (any rate `g`, constant loss `c`, `log (t+1)` loss).
* **`collatz_of_tilted_moment_cycleFloor`**: if every nontrivial cycle has all its points `≥ N`
  (`N ≥ 1`), `0 ≤ λ`, `α < γ_c(N) λ - ε`, and `R_{⌊λK⌋}(K) ≤ 2^{εK}` for all large `K`, then every
  `n > 0` reaches `1`.  `noNontrivialCycle_of_tilted_moment` is the cycle half alone.
* `collatz_of_tilted_moment_low`: the same with "every `0 < n < N` reaches `1`".
* **`collatz_of_tilted_moment_seventeen`**: `N = 17` with `1, …, 16 → 1` proved here, so the only
  hypothesis is the tilted-moment bound with `α < γ_c(17) λ - ε` (threshold `λ ≈ 11.784`,
  critic-226/227); no verification hypothesis.
-/

namespace CollatzConjecture.TiltedCycleFloor

open CollatzConjecture Finset
open CollatzConjecture.TiltedSurvivalBound (w p gamma growth w_eq p_pos p_lt_one)
open CollatzConjecture.TiltedFloorCollatz (alpha R alpha_nonneg alpha_mul_log_three
  log_two_sub_add_alpha w_pos one_le_ratio not_density_of_block_small)
open CollatzConjecture.TiltedNoDivergence (oddFactor two_pow_mul_iterate prod_oddFactor_le
  log_le_log_add_div exists_unit_iterate noDivergentOrbit_of_tilted_moment)

/-- `γ_c(N) = γ - α p log₂ (1 + 1/(3N))`. -/
noncomputable def gammaCycle (N : ℕ) : ℝ :=
  gamma - alpha * p * Real.logb 2 (1 + 1 / (3 * (N : ℝ)))

theorem gammaCycle_le_gamma (N : ℕ) : gammaCycle N ≤ gamma := by
  have h1 : 0 ≤ Real.logb 2 (1 + 1 / (3 * (N : ℝ))) := by
    apply Real.logb_nonneg (by norm_num)
    have : 0 ≤ 1 / (3 * (N : ℝ)) := by positivity
    linarith
  have := mul_nonneg (mul_nonneg alpha_nonneg p_pos.le) h1
  rw [gammaCycle]; linarith

/-- The shortcut orbit is a subsequence of the ordinary orbit, at an index `≥ k`. -/
theorem exists_collatzIterate_ge (k n : ℕ) :
    ∃ i, k ≤ i ∧ collatzStep^[i] n = shortcutStep^[k] n := by
  induction k with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    obtain ⟨i, hki, hi⟩ := ih
    set x := shortcutStep^[k] n
    have hstep : ∃ j, 1 ≤ j ∧ collatzStep^[j] x = shortcutStep x := by
      by_cases he : Even x
      · exact ⟨1, le_rfl, by simp [collatzStep, shortcutStep, he]⟩
      · refine ⟨2, by norm_num, ?_⟩
        have h1 : collatzStep x = 3 * x + 1 := by simp [collatzStep, he]
        have h2 : Even (3 * x + 1) := by
          obtain ⟨c, hc⟩ := Nat.not_even_iff_odd.mp he
          exact ⟨3 * c + 2, by omega⟩
        show collatzStep (collatzStep x) = _
        rw [h1, collatzStep, ite_eq_left h2, shortcutStep, ite_eq_right he]
    obtain ⟨j, hj, hjx⟩ := hstep
    refine ⟨j + i, by omega, ?_⟩
    rw [Function.iterate_add_apply, hi, Function.iterate_succ_apply']
    exact hjx

theorem one_le_oddFactor (x : ℕ) : (1 : ℝ) ≤ oddFactor x := by
  unfold oddFactor
  split_ifs
  · have : 0 ≤ 1 / (3 * (x : ℝ)) := by positivity
    linarith
  · norm_num

/-- `3^J y ≤ 2^r T^r y`. -/
theorem three_pow_mul_le (r y : ℕ) :
    (3 : ℝ) ^ shortcutOddCount r y * y ≤ 2 ^ r * (shortcutStep^[r] y : ℕ) := by
  rw [two_pow_mul_iterate]
  have hP : 1 ≤ ∏ i ∈ range r, oddFactor (shortcutStep^[i] y) := by
    have := prod_le_prod₀ (s := range r) (f := fun _ => (1 : ℝ))
      (g := fun i => oddFactor (shortcutStep^[i] y)) (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1))
      (fun i _ => one_le_oddFactor _)
    simpa using this
  have h0 : (0 : ℝ) ≤ 3 ^ shortcutOddCount r y * y := by positivity
  nlinarith

/-- **Weight with a periodic tail.**  Pre-period of length `s` without repetition (Lemma N),
then `r` steps with states `≥ N` and odd count `J'` with `3^{J'} ≤ 2^r B`. -/
theorem cycle_weight {N B m s r : ℕ} (hN : 1 ≤ N) (hB : 1 ≤ B) (hm : 0 < m)
    (hinj : Set.InjOn (fun i => shortcutStep^[i] m) (range s))
    (hfl : ∀ i < r, N ≤ shortcutStep^[i] (shortcutStep^[s] m))
    (hJ : (3 : ℝ) ^ shortcutOddCount r (shortcutStep^[s] m) ≤ 2 ^ r * B) :
    gammaCycle N * ((s + r : ℕ) : ℝ) * Real.log 2 -
        alpha * (Real.log m + Real.log ((s + r : ℕ) + 1) +
          Real.log B / Real.log 3 * Real.log (1 + 1 / (3 * (N : ℝ)))) ≤
      Real.log (w p (s + r) m) := by
  set y := shortcutStep^[s] m with hy
  set J1 := shortcutOddCount s m
  set J2 := shortcutOddCount r y
  set u : ℝ := 1 + 1 / (3 * (N : ℝ)) with hu
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hJadd : shortcutOddCount (s + r) m = J1 + J2 := shortcutOddCount_add s r m
  have hpos : ∀ k x, 0 < x → 0 < shortcutStep^[k] x := by
    intro k x hx
    obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate k x
    rw [← hj]; exact iterate_collatzStep_pos hx j
  have hy0 : 0 < y := hpos s m hm
  set x := shortcutStep^[r] y with hx
  have hx0 : 0 < x := hpos r y hy0
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy0
  have hxr : (1 : ℝ) ≤ x := by exact_mod_cast hx0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hu0 : 0 < u := by rw [hu]; positivity
  have hU : 0 ≤ Real.log u := Real.log_nonneg (by
    rw [hu]; have : 0 ≤ 1 / (3 * (N : ℝ)) := by positivity
    linarith)
  -- (1) pre-period
  have e1 := two_pow_mul_iterate s m
  have hP1 := prod_oddFactor_le hinj
  set P1 := ∏ i ∈ range s, oddFactor (shortcutStep^[i] m)
  have hP1' : (2 : ℝ) ^ s * y ≤ 3 ^ J1 * m * (s + 1) := by
    rw [e1]; exact mul_le_mul_of_nonneg_left hP1 (by positivity)
  have l1 := Real.log_le_log (by positivity) hP1'
  rw [Real.log_mul (by positivity) hyr.ne', Real.log_pow, Real.log_mul (by positivity)
    (by positivity), Real.log_mul (by positivity) hmr.ne', Real.log_pow] at l1
  -- (2) periodic part: N^J2 2^r x ≤ (3N+1)^J2 y
  have g := growth N r y hfl
  have g' : (N : ℝ) ^ J2 * 2 ^ r * x ≤ (3 * N + 1) ^ J2 * y := by exact_mod_cast g
  have l2 := Real.log_le_log (by positivity) g'
  have h3N : (3 * (N : ℝ) + 1) = 3 * N * u := by rw [hu]; field_simp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_pow, Real.log_mul (by positivity) hyr.ne',
    Real.log_pow, h3N, Real.log_mul (by positivity) hu0.ne',
    Real.log_mul (by norm_num) hNr.ne'] at l2
  -- (3) odd count of the periodic part
  have l3 : (J2 : ℝ) * Real.log 3 ≤ r * Real.log 2 + Real.log B := by
    have := Real.log_le_log (by positivity) hJ
    rwa [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
  have hJ2 : (J2 : ℝ) ≤ r * p + Real.log B / Real.log 3 := by
    have : (J2 : ℝ) ≤ (r * Real.log 2 + Real.log B) / Real.log 3 := by
      rw [le_div_iff₀ hl3]; linarith
    have e : (r * Real.log 2 + Real.log B) / Real.log 3 = r * p + Real.log B / Real.log 3 := by
      rw [p]; field_simp
    linarith
  have hJ2U := mul_le_mul_of_nonneg_right hJ2 hU
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hxr
  have hls : Real.log ((s : ℝ) + 1) ≤ Real.log (((s + r : ℕ) : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by push_cast; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)])
  -- combine: (s+r) log 2 ≤ J log 3 + log m + log(s+r+1) + J2 log u
  push_cast at hls
  have key : ((s : ℝ) + r) * Real.log 2 ≤ ((J1 : ℝ) + J2) * Real.log 3 + Real.log m +
      Real.log ((s : ℝ) + r + 1) + J2 * Real.log u := by
    linarith
  have hw : Real.log (w p (s + r) m) = ((s + r : ℕ) : ℝ) * Real.log (2 - 2 * p) +
      ((J1 + J2 : ℕ) : ℝ) * Real.log (p / (1 - p)) := by
    have h1 : 0 < 2 - 2 * p := by linarith [p_lt_one]
    have h2 : 0 < p / (1 - p) := lt_of_lt_of_le one_pos one_le_ratio
    rw [w_eq p_lt_one, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, hJadd]
  have hα := alpha_nonneg
  have k := mul_le_mul_of_nonneg_left key hα
  have kU := mul_le_mul_of_nonneg_left hJ2U hα
  have hlogb : Real.logb 2 u * Real.log 2 = Real.log u := by rw [Real.logb]; field_simp
  have hp2 : p * Real.log 3 = Real.log 2 := by rw [p]; field_simp
  have hsr : (r : ℝ) ≤ ((s + r : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]
  have kr : alpha * (r * p * Real.log u) ≤ alpha * (((s + r : ℕ) : ℝ) * p * Real.log u) := by
    apply mul_le_mul_of_nonneg_left _ hα
    have := mul_nonneg p_pos.le hU
    nlinarith
  rw [hw, ← alpha_mul_log_three, gammaCycle, ← hu]
  have hid := log_two_sub_add_alpha
  have e2 : (gamma - alpha * p * Real.logb 2 u) * ((s + r : ℕ) : ℝ) * Real.log 2 =
      ((s + r : ℕ) : ℝ) * (gamma * Real.log 2) -
        alpha * ((s + r : ℕ) : ℝ) * p * (Real.logb 2 u * Real.log 2) := by ring
  rw [e2, hlogb, ← hid]
  push_cast at kr ⊢
  linear_combination k + kU + kr

/-- **Weight of a predecessor.**  If the forward orbit of `a` lies in `[N, B]`, every
predecessor `m > 0` of `a` has `w_p(t,m) ≥ 2^{γ_c t} m^{-α} (t+1)^{-α} u^{-α log₃ B}`. -/
theorem predecessor_weight {N B a m : ℕ} (hN : 1 ≤ N) (hB : 1 ≤ B)
    (hG : ∀ k, N ≤ collatzStep^[k] a) (hBd : ∀ k, collatzStep^[k] a ≤ B)
    (hm : 0 < m) (hreach : reachesTarget a m) (t : ℕ) :
    gammaCycle N * t * Real.log 2 -
        alpha * (Real.log m + Real.log (t + 1) +
          Real.log B / Real.log 3 * Real.log (1 + 1 / (3 * (N : ℝ)))) ≤
      Real.log (w p t m) := by
  classical
  obtain ⟨k, hk⟩ := hreach
  -- `G x`: `x` lies on the forward orbit of `a`
  let G : ℕ → Prop := fun x => ∃ j, collatzStep^[j] a = x
  have hlate : ∀ I, k ≤ I → G (shortcutStep^[I] m) := by
    intro I hI
    obtain ⟨e, heI, he⟩ := exists_collatzIterate_ge I m
    refine ⟨e - k, ?_⟩
    rw [← he, ← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel (hI.trans heI)]
  have hclos : ∀ x i, G x → G (shortcutStep^[i] x) := by
    rintro x i ⟨j, rfl⟩
    obtain ⟨e, he⟩ := exists_collatzIterate_eq_shortcutIterate i (collatzStep^[j] a)
    exact ⟨e + j, by rw [Function.iterate_add_apply, he]⟩
  have hex : ∃ i, G (shortcutStep^[i] m) := ⟨k, hlate k le_rfl⟩
  set s := Nat.find hex with hs
  have hGs : G (shortcutStep^[s] m) := Nat.find_spec hex
  -- no repetition before `s`
  have hinj : Set.InjOn (fun i => shortcutStep^[i] m) (range s) := by
    have per : ∀ i j, i < j → shortcutStep^[i] m = shortcutStep^[j] m → G (shortcutStep^[i] m) := by
      intro i j hij heq
      have hn : ∀ n, shortcutStep^[i + n * (j - i)] m = shortcutStep^[i] m := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [show i + (n + 1) * (j - i) = (j - i) + (i + n * (j - i)) by ring,
            Function.iterate_add_apply, ih, ← Function.iterate_add_apply,
            Nat.sub_add_cancel hij.le, heq]
      rw [← hn k]
      apply hlate
      have : k ≤ k * (j - i) := Nat.le_mul_of_pos_right k (by omega)
      omega
    intro i hi j hj heq
    simp only [coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact Nat.find_min hex hi (per i j h heq)
    · exact Nat.find_min hex hj (per j i h heq.symm)
  have hfloorG : ∀ x, G x → N ≤ x := by rintro x ⟨j, rfl⟩; exact hG j
  have hbdG : ∀ x, G x → x ≤ B := by rintro x ⟨j, rfl⟩; exact hBd j
  rcases le_or_gt s t with hst | hts
  · -- s ≤ t: pre-period `s`, then `t - s` steps on the orbit of `a`
    have hcw := cycle_weight (N := N) (B := B) (m := m) (s := s) (r := t - s) hN hB hm hinj
      (fun i _ => hfloorG _ (hclos _ i hGs))
      (by
        set y := shortcutStep^[s] m
        have h1 := three_pow_mul_le (t - s) y
        have hy1 : (1 : ℝ) ≤ y := by
          have := hfloorG _ hGs
          exact_mod_cast hN.trans this
        have hxB : ((shortcutStep^[t - s] y : ℕ) : ℝ) ≤ B := by
          exact_mod_cast hbdG _ (hclos _ _ hGs)
        have h3 : (0 : ℝ) ≤ 3 ^ shortcutOddCount (t - s) y := by positivity
        have h2 : (0 : ℝ) ≤ 2 ^ (t - s) := by positivity
        nlinarith)
    rwa [Nat.add_sub_cancel' hst] at hcw
  · -- t < s: no repetition up to time `t`
    have hcw := cycle_weight (N := N) (B := B) (m := m) (s := t) (r := 0) hN hB hm
      (hinj.mono (by
        intro i hi
        simp only [coe_range, Set.mem_Iio] at hi ⊢
        omega))
      (fun i hi => absurd hi (Nat.not_lt_zero i))
      (by simp [shortcutOddCount]; exact_mod_cast hB)
    simpa using hcw

/-- **Generic small blocks.** If every element of the filtered block satisfies
`log w_p(t,m) ≥ g t log 2 - α ((K+1) log 2 + log (t+1)) - c`, `0 ≤ λ`, `α < gλ - ε`, and
`R_{⌊λK⌋}(K) ≤ 2^{εK}` eventually, the block counts are eventually `≤ η 2^K`. -/
theorem block_small_gen (P : ℕ → Prop) [DecidablePred P] {g c : ℝ}
    (hw : ∀ t K m : ℕ, 2 ^ K ≤ m → m < 2 ^ (K + 1) → P m →
      g * t * Real.log 2 - alpha * ((K + 1) * Real.log 2 + Real.log (t + 1)) - c ≤
        Real.log (w p t m))
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hgap : alpha < g * lam - ε)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, R ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (ε * K))
    {η : ℝ} (hη : 0 < η) :
    ∃ K₁ : ℕ, ∀ K ≥ K₁, (((Ico (2 ^ K) (2 ^ (K + 1))).filter P).card : ℝ) ≤ η * 2 ^ K := by
  obtain ⟨K₀, hK₀⟩ := hR
  set δ := g * lam - ε - alpha with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα := alpha_nonneg
  set M : ℝ := 2 * alpha * (lam + 1) / (δ * Real.log 2) + 1 with hM
  have hM0 : 0 < M := by rw [hM]; positivity
  have hMbound : alpha * lam ≤ δ * Real.log 2 / 2 * M := by
    have : δ * Real.log 2 / 2 * M =
        alpha * (lam + 1) + δ * Real.log 2 / 2 := by
      rw [hM]; field_simp
    rw [this]; nlinarith [mul_pos hδ0 hl2]
  set C := (|g| + alpha) * Real.log 2 + alpha * Real.log M + alpha / M + |Real.log η| + |c|
    with hC
  set D := δ * Real.log 2 / 2 with hD
  have hD0 : 0 < D := by rw [hD]; positivity
  refine ⟨max K₀ ⌈C / D⌉₊, fun K hK => ?_⟩
  have hKK₀ : K₀ ≤ K := le_of_max_le_left hK
  have hKC : C / D ≤ K := Nat.ceil_le.mp (le_of_max_le_right hK)
  have hCK : C ≤ D * K := by rwa [div_le_iff₀ hD0, mul_comm] at hKC
  set t := ⌊lam * K⌋₊
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have ht1 : (t : ℝ) ≤ lam * K := Nat.floor_le (mul_nonneg hlam hK0)
  have ht2 : lam * K < t + 1 := Nat.lt_floor_add_one _
  have hgt : g * lam * K - |g| ≤ g * t := by
    have h1 : |(t : ℝ) - lam * K| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h2 : -|g * ((t : ℝ) - lam * K)| ≤ g * ((t : ℝ) - lam * K) := neg_abs_le _
    rw [abs_mul] at h2
    have h3 : |g| * |(t : ℝ) - lam * K| ≤ |g| := by
      have := abs_nonneg g; nlinarith
    nlinarith
  have hlogt : alpha * Real.log ((t : ℝ) + 1) ≤
      alpha * Real.log M + alpha / M + D * K := by
    have h := log_le_log_add_div (y := (t : ℝ) + 1) (by positivity) hM0
    have h2 : ((t : ℝ) + 1) / M ≤ (lam * K + 1) / M :=
      div_le_div_of_nonneg_right (by linarith) hM0.le
    have h3 : alpha * ((lam * K + 1) / M) = alpha / M + alpha * lam * K / M := by ring
    have h4 : alpha * lam * K / M ≤ D * K := by
      rw [div_le_iff₀ hM0]
      have := mul_le_mul_of_nonneg_right hMbound hK0
      linarith [show D * M * K = D * K * M by ring]
    have h5 : Real.log ((t : ℝ) + 1) ≤ Real.log M + (lam * K + 1) / M := by linarith
    have := mul_le_mul_of_nonneg_left h5 hα
    nlinarith
  set B := g * t * Real.log 2 - alpha * ((K + 1) * Real.log 2 + Real.log (t + 1)) - c
  have hcard : (((Ico (2 ^ K) (2 ^ (K + 1))).filter P).card : ℝ) * Real.exp B ≤
      ∑ m ∈ Ico (2 ^ K) (2 ^ (K + 1)), w p t m := by
    calc (((Ico (2 ^ K) (2 ^ (K + 1))).filter P).card : ℝ) * Real.exp B
          = ∑ m ∈ (Ico (2 ^ K) (2 ^ (K + 1))).filter P, Real.exp B := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ (Ico (2 ^ K) (2 ^ (K + 1))).filter P, w p t m := by
          apply sum_le_sum
          intro m hm
          rw [mem_filter, mem_Ico] at hm
          rw [← Real.exp_log (w_pos t m)]
          exact Real.exp_le_exp.mpr (hw t K m hm.1.1 hm.1.2 hm.2)
      _ ≤ ∑ m ∈ Ico (2 ^ K) (2 ^ (K + 1)), w p t m :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun m _ _ => (w_pos t m).le)
  have hsum : ∑ m ∈ Ico (2 ^ K) (2 ^ (K + 1)), w p t m ≤
      Real.exp (ε * K * Real.log 2) * 2 ^ K := by
    have := hK₀ K hKK₀
    rw [R, div_le_iff₀ (by positivity), Real.rpow_def_of_pos (by norm_num)] at this
    rwa [mul_comm (Real.log 2)] at this
  have hexp : ε * K * Real.log 2 - B ≤ Real.log η := by
    have hlη : -|Real.log η| ≤ Real.log η := neg_abs_le _
    have hc : c ≤ |c| := le_abs_self c
    have e : ε * K * Real.log 2 - B =
        (ε * K - g * t + alpha * K + alpha) * Real.log 2 +
          alpha * Real.log ((t : ℝ) + 1) + c := by
      simp only [B]; ring
    rw [e]
    have h1 : ε * K - g * t + alpha * K ≤ -δ * K + |g| := by rw [hδ]; nlinarith
    have h2 : (ε * K - g * t + alpha * K + alpha) * Real.log 2 ≤
        (-δ * K + |g| + alpha) * Real.log 2 := by nlinarith
    have h5 : -δ * K * Real.log 2 = -2 * (D * K) := by rw [hD]; ring
    linarith
  have hEB : Real.exp (ε * K * Real.log 2) ≤ η * Real.exp B := by
    have := Real.exp_le_exp.mpr hexp
    rw [Real.exp_log hη, Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at this
    exact this
  have hBpos := Real.exp_pos B
  have h2K : (0 : ℝ) < 2 ^ K := by positivity
  have := hcard.trans hsum
  have h' : (((Ico (2 ^ K) (2 ^ (K + 1))).filter P).card : ℝ) * Real.exp B ≤
      (η * 2 ^ K) * Real.exp B := by
    calc _ ≤ Real.exp (ε * K * Real.log 2) * 2 ^ K := this
      _ ≤ η * Real.exp B * 2 ^ K := mul_le_mul_of_nonneg_right hEB h2K.le
      _ = (η * 2 ^ K) * Real.exp B := by ring
  exact le_of_mul_le_mul_right h' hBpos

/-- **Prop KL′ with the cycle factor `p`.**  If every point of every nontrivial cycle is `≥ N`
(`N ≥ 1`), `0 ≤ λ`, `α < γ_c(N) λ - ε` with `γ_c(N) = γ - α p log₂ (1 + 1/(3N))`, and
`R_{⌊λK⌋}(K) ≤ 2^{εK}` for all large `K`, then every positive integer reaches `1`. -/
theorem collatz_of_tilted_moment_cycleFloor {N : ℕ} (hN : 1 ≤ N)
    (hfloor : ∀ x q : ℕ, 0 < x → 0 < q → collatzStep^[q] x = x →
      ¬(x = 1 ∨ x = 2 ∨ x = 4) → N ≤ x)
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hgap : alpha < gammaCycle N * lam - ε)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, R ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (ε * K)) :
    ∀ n : ℕ, 0 < n → ReachesOne n := by
  have hgap' : alpha < gamma * lam - ε := by
    have := mul_le_mul_of_nonneg_right (gammaCycle_le_gamma N) hlam
    linarith
  have hnd := noDivergentOrbit_of_tilted_moment hlam hgap' hR
  intro n hn
  by_contra hbad
  obtain ⟨Bn, hBn⟩ := hnd n hn
  obtain ⟨i, q, hq, hper⟩ := exists_periodic_of_bounded hBn
  set c := collatzStep^[i] n with hc
  have hc0 : 0 < c := iterate_collatzStep_pos hn i
  have hperk : ∀ k, collatzStep^[q] (collatzStep^[k] c) = collatzStep^[k] c := by
    intro k
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
  have hbadk : ∀ k, ¬ReachesOne (collatzStep^[k] c) := by
    intro k h
    exact hbad ((reachesOne_iff_iterate i n).mp ((reachesOne_iff_iterate k c).mp h))
  have hone : ∀ x, (x = 1 ∨ x = 2 ∨ x = 4) → ReachesOne x := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simp [collatzStep]⟩
    · exact ⟨2, by simp [collatzStep, Nat.even_iff]⟩
  obtain ⟨j, ha0, ha3⟩ := exists_unit_iterate hc0
  set a := collatzStep^[j] c with ha
  have hG : ∀ k, N ≤ collatzStep^[k] a := by
    intro k
    rw [ha, ← Function.iterate_add_apply]
    exact hfloor _ q (iterate_collatzStep_pos hc0 _) hq (hperk _)
      (fun h => hbadk _ (hone _ h))
  obtain ⟨B, hB⟩ := hnd a ha0
  have hB1 : 1 ≤ B := ha0.trans_le (hB 0)
  have hmass := (positiveUnitPredecessorCountBelow_iff_mass.mpr
    positiveUnitPredecessorMass_fromMazur) a ha0 ha3
  unfold predecessorCountBelow at hmass
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine @not_density_of_block_small _ (fun n => Classical.propDecidable _) hmass
    (fun η hη => @block_small_gen (fun n => 0 < n ∧ reachesTarget a n)
      (fun n => Classical.propDecidable _) (gammaCycle N)
      (alpha * (Real.log B / Real.log 3 * Real.log (1 + 1 / (3 * (N : ℝ)))))
      ?_ lam ε hlam hgap hR η hη)
  rintro t K m - hm2 ⟨hm0, hreach⟩
  have hpw := predecessor_weight hN hB1 hG hB hm0 hreach t
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hlm : Real.log m ≤ (K + 1) * Real.log 2 := by
    have : (m : ℝ) ≤ 2 ^ (K + 1) := by exact_mod_cast hm2.le
    have := Real.log_le_log hmr this
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hα := alpha_nonneg
  nlinarith [mul_le_mul_of_nonneg_left hlm hα]

/-- The cycle half alone. -/
theorem noNontrivialCycle_of_tilted_moment {N : ℕ} (hN : 1 ≤ N)
    (hfloor : ∀ x q : ℕ, 0 < x → 0 < q → collatzStep^[q] x = x →
      ¬(x = 1 ∨ x = 2 ∨ x = 4) → N ≤ x)
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hgap : alpha < gammaCycle N * lam - ε)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, R ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (ε * K)) :
    NoNontrivialCycle :=
  (open_steps_of_collatz (collatz_of_tilted_moment_cycleFloor hN hfloor hlam hgap hR)).1

/-- The same with the verification hypothesis "every `0 < n < N` reaches `1`". -/
theorem collatz_of_tilted_moment_low {N : ℕ} (hN : 1 ≤ N)
    (hlow : ∀ n : ℕ, 0 < n → n < N → ReachesOne n)
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hgap : alpha < gammaCycle N * lam - ε)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, R ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (ε * K)) :
    ∀ n : ℕ, 0 < n → ReachesOne n := by
  refine collatz_of_tilted_moment_cycleFloor hN ?_ hlam hgap hR
  intro x q hx hq hper hnt
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := hlow x hx hlt
  apply hnt
  have hpt : Function.IsPeriodicPt collatzStep q x := hper
  have hpm : collatzStep^[q * m] x = x := (hpt.mul_const m).eq
  have hle : m ≤ q * m := Nat.le_mul_of_pos_left m hq
  have : collatzStep^[q * m] x = collatzStep^[q * m - m] 1 := by
    rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  rw [hpm] at this
  rw [this]
  exact iterate_one_mem _

/-- `1, …, 16` reach `1`. -/
theorem reachesOne_lt_seventeen : ∀ n : ℕ, 0 < n → n < 17 → ReachesOne n := by
  intro n hn h
  interval_cases n
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨16, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨19, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨14, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨4, by decide⟩

/-- **Tilted moment ⇒ Collatz, no verification hypothesis.**  If `0 ≤ λ`,
`α < γ_c(17) λ - ε` (`γ_c(17) = γ - α p log₂ (1 + 1/51)`, threshold `λ ≈ 11.784` as `ε → 0`),
and `R_{⌊λK⌋}(K) ≤ 2^{εK}` for all large `K`, then every positive integer reaches `1`. -/
theorem collatz_of_tilted_moment_seventeen {lam ε : ℝ} (hlam : 0 ≤ lam)
    (hgap : alpha < gammaCycle 17 * lam - ε)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, R ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (ε * K)) (n : ℕ) (hn : 0 < n) :
    ∃ m, collatzStep^[m] n = 1 :=
  collatz_of_tilted_moment_low (by norm_num) reachesOne_lt_seventeen hlam hgap hR n hn

#print axioms cycle_weight
#print axioms predecessor_weight
#print axioms collatz_of_tilted_moment_cycleFloor
#print axioms noNontrivialCycle_of_tilted_moment
#print axioms collatz_of_tilted_moment_seventeen

end CollatzConjecture.TiltedCycleFloor
