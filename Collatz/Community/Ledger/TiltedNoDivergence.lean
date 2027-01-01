import Mathlib
import Collatz.Community.Ledger.TiltedFloorCollatz
import Collatz.Ledger.SignedShortcutClock

/-!
# Tilted moment ⇒ no divergent orbit, with no verification floor

The divergence half of Prop KL′ (critic-226, critic-227 (B)).  No `LowConverges` hypothesis.

* `prod_one_add_inv_le` (Lemma N, `d = 1`, Lean form): for a finset `S` of positive integers,
  `∏_{x ∈ S} (1 + 1/x) ≤ #S + 1` (the `j`-th smallest element is `≥ j`; telescoping).
* `two_pow_mul_iterate`: `2^t T^t m = 3^J m ∏_{i<t, T^i m odd} (1 + 1/(3 T^i m))` (exact).
* `prod_oddFactor_le`: if the shortcut orbit of `m` does not repeat before time `t`, that
  product is `≤ t + 1`.
* `nodiv_weight`: on a non-repeating orbit with `m > 0`,
  `γ t log 2 - α (log m + log (t+1)) ≤ log w_p(t,m)`, i.e. `w ≥ 2^{γt} m^{-α} (t+1)^{-α}`.
* `block_card_mul_exp_le_nodiv`, `block_small_nodiv`: the block count / small block steps for the
  predecessors of a point with an unbounded orbit.
* **`noDivergentOrbit_of_tilted_moment`**: if `0 ≤ λ`, `α < γλ - ε` and `R_{⌊λK⌋}(K) ≤ 2^{εK}`
  for all large `K`, then `NoDivergentOrbit`.  Mazur enters via
  `positiveUnitPredecessorMass_fromMazur`; injectivity of the shortcut orbit of an unbounded
  start is the landed `injective_shortcutIterates_of_hasUnboundedOrbit`.
* `collatz_of_tilted_moment_of_noNontrivialCycle`: with `NoNontrivialCycle`, every `n > 0`
  reaches `1`.
-/

namespace CollatzConjecture.TiltedNoDivergence

open CollatzConjecture Finset
open CollatzConjecture.TiltedSurvivalBound (w p gamma w_eq p_pos p_lt_one)
open CollatzConjecture.TiltedFloorCollatz (alpha R alpha_nonneg alpha_mul_log_three
  log_two_sub_add_alpha w_pos one_le_ratio not_density_of_block_small)

/-- **Lemma N (`d = 1`).** Distinct positive integers: `∏ (1 + 1/x) ≤ #S + 1`. -/
theorem prod_one_add_inv_le (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x) :
    ∏ x ∈ S, (1 + 1 / (x : ℝ)) ≤ S.card + 1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs := ih (fun x hx => hS x (mem_insert_of_mem hx))
    have ha0 : 0 < a := hS a (mem_insert_self a s)
    have hcard : s.card + 1 ≤ a := by
      have hsub : s ⊆ Ico 1 a := fun x hx =>
        mem_Ico.mpr ⟨hS x (mem_insert_of_mem hx), hlt x hx⟩
      have := card_le_card hsub
      rw [Nat.card_Ico] at this
      omega
    rw [prod_insert ha, card_insert_of_notMem ha]
    have har : (s.card : ℝ) + 1 ≤ a := by exact_mod_cast hcard
    have hpos : (0 : ℝ) < a := by exact_mod_cast ha0
    have h1 : 0 ≤ 1 + 1 / (a : ℝ) := by positivity
    have hd : ((s.card : ℝ) + 1) / a ≤ 1 := (div_le_one hpos).mpr har
    calc (1 + 1 / (a : ℝ)) * ∏ x ∈ s, (1 + 1 / (x : ℝ))
        ≤ (1 + 1 / (a : ℝ)) * (s.card + 1) := mul_le_mul_of_nonneg_left hs h1
      _ = (s.card + 1) + ((s.card : ℝ) + 1) / a := by ring
      _ ≤ ((s.card + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith

/-- The factor `1 + 1/(3x)` of an odd input (and `1` for an even one). -/
noncomputable def oddFactor (x : ℕ) : ℝ := if ¬Even x then 1 + 1 / (3 * (x : ℝ)) else 1

/-- `2^t T^t m = 3^J m ∏_{i<t} oddFactor (T^i m)`. -/
theorem two_pow_mul_iterate (t : ℕ) : ∀ m : ℕ,
    (2 : ℝ) ^ t * (shortcutStep^[t] m : ℝ) =
      3 ^ shortcutOddCount t m * m * ∏ i ∈ range t, oddFactor (shortcutStep^[i] m) := by
  induction t with
  | zero => intro m; simp [shortcutOddCount]
  | succ t ih =>
    intro m
    have ih' := ih (shortcutStep m)
    rw [prod_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    rw [pow_succ, shortcutOddCount]
    set X : ℝ := ((shortcutStep^[t] (shortcutStep m) : ℕ) : ℝ)
    set P := ∏ i ∈ range t, oddFactor (shortcutStep^[i] (shortcutStep m))
    by_cases he : Even m
    · have e : (2 : ℝ) * (shortcutStep m : ℝ) = m := by
        exact_mod_cast two_mul_shortcutStep_of_mod_two_eq_zero (Nat.even_iff.mp he)
      rw [oddFactor, ite_eq_right (not_not.mpr he), ite_eq_left he, add_zero, mul_one, ← e]
      linear_combination (2 : ℝ) * ih'
    · have e : (2 : ℝ) * (shortcutStep m : ℝ) = 3 * m + 1 := by
        exact_mod_cast two_mul_shortcutStep_of_mod_two_eq_one
          (Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he))
      have hm : (m : ℝ) ≠ 0 := by
        have : m ≠ 0 := by rintro rfl; exact he (Nat.even_iff.mpr rfl)
        exact_mod_cast this
      have e3 : 3 * (m : ℝ) * (1 + 1 / (3 * m)) = 3 * m + 1 := by field_simp
      rw [oddFactor, ite_eq_left he, ite_eq_right he, pow_succ (3 : ℝ),
        show (3 : ℝ) ^ shortcutOddCount t (shortcutStep m) * 3 * m * (P * (1 + 1 / (3 * m))) =
          3 ^ shortcutOddCount t (shortcutStep m) * P * (3 * m * (1 + 1 / (3 * m))) by ring,
        e3, ← e]
      linear_combination (2 : ℝ) * ih'

/-- On a non-repeating stretch, the odd-input product is `≤ t + 1` (Lemma N). -/
theorem prod_oddFactor_le {t m : ℕ}
    (hinj : Set.InjOn (fun i => shortcutStep^[i] m) (range t)) :
    ∏ i ∈ range t, oddFactor (shortcutStep^[i] m) ≤ t + 1 := by
  classical
  set F := (range t).filter fun i => ¬Even (shortcutStep^[i] m)
  have e1 : ∏ i ∈ range t, oddFactor (shortcutStep^[i] m) =
      ∏ i ∈ F, (1 + 1 / (3 * ((shortcutStep^[i] m : ℕ) : ℝ))) := by
    rw [prod_filter]; rfl
  have hinjF : Set.InjOn (fun i => shortcutStep^[i] m) F :=
    hinj.mono (fun i hi => (mem_filter.mp hi).1)
  have e2 := prod_image (f := fun x : ℕ => (1 + 1 / (3 * (x : ℝ)))) hinjF
  rw [e1, ← e2]
  set S := F.image fun i => shortcutStep^[i] m
  have hS : ∀ x ∈ S, 0 < x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have := (mem_filter.mp hi).2
    rcases Nat.eq_zero_or_pos (shortcutStep^[i] m) with h | h
    · rw [h] at this; exact absurd (Nat.even_iff.mpr rfl) this
    · exact h
  have hle : ∏ x ∈ S, (1 + 1 / (3 * (x : ℝ))) ≤ ∏ x ∈ S, (1 + 1 / (x : ℝ)) := by
    apply prod_le_prod₀
    · intro x _; positivity
    · intro x hx
      have hx0 : (0 : ℝ) < x := by exact_mod_cast hS x hx
      have : 1 / (3 * (x : ℝ)) ≤ 1 / x :=
        one_div_le_one_div_of_le hx0 (by linarith)
      linarith
  have hcard : (S.card : ℝ) ≤ t := by
    have : S.card ≤ t := (card_image_le).trans ((card_filter_le _ _).trans (card_range t).le)
    exact_mod_cast this
  linarith [prod_one_add_inv_le S hS]

/-- **Weight on a non-repeating orbit.** `w_p(t,m) ≥ 2^{γ t} m^{-α} (t+1)^{-α}`, in log form. -/
theorem nodiv_weight {t m : ℕ} (hm : 0 < m)
    (hinj : Set.InjOn (fun i => shortcutStep^[i] m) (range t)) :
    gamma * t * Real.log 2 - alpha * (Real.log m + Real.log (t + 1)) ≤
      Real.log (w p t m) := by
  have hid := two_pow_mul_iterate t m
  have hP := prod_oddFactor_le hinj
  set J := shortcutOddCount t m
  set P := ∏ i ∈ range t, oddFactor (shortcutStep^[i] m)
  have hx : (1 : ℝ) ≤ (shortcutStep^[t] m : ℕ) := by
    have : 0 < shortcutStep^[t] m := by
      obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate t m
      rw [← hj]; exact iterate_collatzStep_pos hm j
    exact_mod_cast this
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have ht1 : (0 : ℝ) < t + 1 := by positivity
  -- 2^t ≤ 3^J m (t+1)
  have hmain : (2 : ℝ) ^ t ≤ 3 ^ J * m * (t + 1) := by
    have h3 : (0 : ℝ) ≤ 3 ^ J * m := by positivity
    calc (2 : ℝ) ^ t = 2 ^ t * 1 := by ring
      _ ≤ 2 ^ t * (shortcutStep^[t] m : ℕ) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = 3 ^ J * m * P := hid
      _ ≤ 3 ^ J * m * (t + 1) := mul_le_mul_of_nonneg_left hP h3
  have hl := Real.log_le_log (by positivity) hmain
  rw [Real.log_pow, Real.log_mul (by positivity) ht1.ne', Real.log_mul (by positivity) hmr.ne',
    Real.log_pow] at hl
  -- hl : t log 2 ≤ J log 3 + log m + log (t+1)
  have hw : Real.log (w p t m) = t * Real.log (2 - 2 * p) + J * Real.log (p / (1 - p)) := by
    have h1 : 0 < 2 - 2 * p := by linarith [p_lt_one]
    have h2 : 0 < p / (1 - p) := lt_of_lt_of_le one_pos one_le_ratio
    rw [w_eq p_lt_one, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow]
  have hα := alpha_nonneg
  have k := mul_le_mul_of_nonneg_left hl hα
  rw [hw, ← alpha_mul_log_three]
  have hid2 := log_two_sub_add_alpha
  have e : gamma * t * Real.log 2 = t * (gamma * Real.log 2) := by ring
  rw [e, ← hid2]
  nlinarith

/-- A positive start reaching a point with an unbounded orbit has an injective shortcut orbit. -/
theorem injective_of_reaches_unbounded {a n : ℕ} (ha : HasUnboundedOrbit a)
    (hreach : reachesTarget a n) : Function.Injective (fun i : ℕ => shortcutStep^[i] n) := by
  apply injective_shortcutIterates_of_hasUnboundedOrbit
  intro B
  obtain ⟨i, hi⟩ := hreach
  obtain ⟨m, hm⟩ := ha B
  exact ⟨m + i, by rwa [Function.iterate_add_apply, hi]⟩

/-- **Block count, no floor.** -/
theorem block_card_mul_exp_le_nodiv {a : ℕ} (ha : HasUnboundedOrbit a)
    [DecidablePred fun n => 0 < n ∧ reachesTarget a n] (t K : ℕ) :
    (((Ico (2 ^ K) (2 ^ (K + 1))).filter fun n => 0 < n ∧ reachesTarget a n).card : ℝ) *
        Real.exp (gamma * t * Real.log 2 -
          alpha * ((K + 1) * Real.log 2 + Real.log (t + 1))) ≤
      ∑ m ∈ Ico (2 ^ K) (2 ^ (K + 1)), w p t m := by
  set S := (Ico (2 ^ K) (2 ^ (K + 1))).filter fun n => 0 < n ∧ reachesTarget a n
  calc (S.card : ℝ) * Real.exp (gamma * t * Real.log 2 -
          alpha * ((K + 1) * Real.log 2 + Real.log (t + 1)))
        = ∑ m ∈ S, Real.exp (gamma * t * Real.log 2 -
          alpha * ((K + 1) * Real.log 2 + Real.log (t + 1))) := by
          rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ S, w p t m := by
        apply sum_le_sum
        intro m hm
        rw [mem_filter, mem_Ico] at hm
        obtain ⟨⟨_, hm2⟩, hm0, hreach⟩ := hm
        have hf := nodiv_weight (t := t) hm0
          ((injective_of_reaches_unbounded ha hreach).injOn)
        have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
        have hlm : Real.log m ≤ (K + 1) * Real.log 2 := by
          have : (m : ℝ) ≤ 2 ^ (K + 1) := by exact_mod_cast hm2.le
          have := Real.log_le_log hmr this
          rw [Real.log_pow] at this; push_cast at this; linarith
        have hα := alpha_nonneg
        rw [← Real.exp_log (w_pos t m)]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hlm hα]
    _ ≤ ∑ m ∈ Ico (2 ^ K) (2 ^ (K + 1)), w p t m :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun m _ _ => (w_pos t m).le)

/-- `log y ≤ log M + y / M` for `y, M > 0` (tangent line). -/
theorem log_le_log_add_div {y M : ℝ} (hy : 0 < y) (hM : 0 < M) :
    Real.log y ≤ Real.log M + y / M := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hM)
  rw [Real.log_div hy.ne' hM.ne'] at h
  linarith

/-- **Small blocks, no floor.** -/
theorem block_small_nodiv {a : ℕ} (ha : HasUnboundedOrbit a)
    [DecidablePred fun n => 0 < n ∧ reachesTarget a n]
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hgap : alpha < gamma * lam - ε)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, R ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (ε * K))
    {η : ℝ} (hη : 0 < η) :
    ∃ K₁ : ℕ, ∀ K ≥ K₁,
      (((Ico (2 ^ K) (2 ^ (K + 1))).filter fun n => 0 < n ∧ reachesTarget a n).card : ℝ) ≤
        η * 2 ^ K := by
  obtain ⟨K₀, hK₀⟩ := hR
  set g := gamma
  set δ := g * lam - ε - alpha with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα := alpha_nonneg
  set M : ℝ := 2 * alpha * (lam + 1) / (δ * Real.log 2) + 1 with hM
  have hM0 : 0 < M := by rw [hM]; positivity
  have hMbound : alpha * lam ≤ δ * Real.log 2 / 2 * M := by
    have h1 : 2 * alpha * (lam + 1) / (δ * Real.log 2) * (δ * Real.log 2) =
        2 * alpha * (lam + 1) := by field_simp
    have : δ * Real.log 2 / 2 * M =
        alpha * (lam + 1) + δ * Real.log 2 / 2 := by
      rw [hM]; field_simp
    rw [this]; nlinarith [mul_pos hδ0 hl2]
  set C := (|g| + alpha) * Real.log 2 + alpha * Real.log M + alpha / M + |Real.log η| with hC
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
  -- log (t+1) ≤ log M + (λK + 1)/M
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
  set B := g * t * Real.log 2 - alpha * ((K + 1) * Real.log 2 + Real.log (t + 1))
  have hcard := block_card_mul_exp_le_nodiv (a := a) ha t K
  have hsum : ∑ m ∈ Ico (2 ^ K) (2 ^ (K + 1)), w p t m ≤
      Real.exp (ε * K * Real.log 2) * 2 ^ K := by
    have := hK₀ K hKK₀
    rw [R, div_le_iff₀ (by positivity), Real.rpow_def_of_pos (by norm_num)] at this
    rwa [mul_comm (Real.log 2)] at this
  have hexp : ε * K * Real.log 2 - B ≤ Real.log η := by
    have hlη : -|Real.log η| ≤ Real.log η := neg_abs_le _
    have e : ε * K * Real.log 2 - B =
        (ε * K - g * t + alpha * K + alpha) * Real.log 2 +
          alpha * Real.log ((t : ℝ) + 1) := by
      simp only [B]; ring
    rw [e]
    have h1 : ε * K - g * t + alpha * K ≤ -δ * K + |g| := by rw [hδ]; nlinarith
    have h2 : (ε * K - g * t + alpha * K + alpha) * Real.log 2 ≤
        (-δ * K + |g| + alpha) * Real.log 2 := by nlinarith
    have h5 : -δ * K * Real.log 2 = -2 * (D * K) := by rw [hD]; ring
    nlinarith
  have hEB : Real.exp (ε * K * Real.log 2) ≤ η * Real.exp B := by
    have := Real.exp_le_exp.mpr hexp
    rw [Real.exp_log hη, Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at this
    exact this
  have hBpos := Real.exp_pos B
  have h2K : (0 : ℝ) < 2 ^ K := by positivity
  have := hcard.trans hsum
  have h' : (((Ico (2 ^ K) (2 ^ (K + 1))).filter fun n => 0 < n ∧ reachesTarget a n).card : ℝ) *
      Real.exp B ≤ (η * 2 ^ K) * Real.exp B := by
    calc _ ≤ Real.exp (ε * K * Real.log 2) * 2 ^ K := this
      _ ≤ η * Real.exp B * 2 ^ K := mul_le_mul_of_nonneg_right hEB h2K.le
      _ = (η * 2 ^ K) * Real.exp B := by ring
  exact le_of_mul_le_mul_right h' hBpos

/-- Every positive orbit visits a positive integer prime to `3`. -/
theorem exists_unit_iterate {n : ℕ} (hn : 0 < n) :
    ∃ j, 0 < collatzStep^[j] n ∧ ¬3 ∣ collatzStep^[j] n := by
  have hodd : ∃ i, ¬Even (collatzStep^[i] n) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases he : Even n
      · have hmod := Nat.even_iff.mp he
        obtain ⟨i, hi⟩ := ih (n / 2) (by omega) (by omega)
        refine ⟨i + 1, ?_⟩
        rw [Function.iterate_succ_apply, collatzStep, ite_eq_left he]
        exact hi
      · exact ⟨0, he⟩
  obtain ⟨i, hi⟩ := hodd
  refine ⟨i + 1, iterate_collatzStep_pos hn (i + 1), ?_⟩
  rw [Function.iterate_succ_apply', collatzStep, ite_eq_right hi, Nat.dvd_iff_mod_eq_zero]
  omega

/-- **No divergence from the tilted moment, with no verification floor.**  If `0 ≤ λ`,
`α < γλ - ε`, and `R_{⌊λK⌋}(K) ≤ 2^{εK}` for all large `K`, then every positive orbit is
bounded. -/
theorem noDivergentOrbit_of_tilted_moment {lam ε : ℝ} (hlam : 0 ≤ lam)
    (hgap : alpha < gamma * lam - ε)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, R ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (ε * K)) :
    NoDivergentOrbit := by
  intro n hn
  change HasBoundedOrbit n
  by_contra hnb
  have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hnb
  obtain ⟨j, ha, h3⟩ := exists_unit_iterate hn
  have hua := hasUnboundedOrbit_iterate hu j
  have hc := (positiveUnitPredecessorCountBelow_iff_mass.mpr
    positiveUnitPredecessorMass_fromMazur) _ ha h3
  unfold predecessorCountBelow at hc
  exact @not_density_of_block_small _ (fun n => Classical.propDecidable _) hc
    (fun η hη => @block_small_nodiv _ hua (fun n => Classical.propDecidable _) lam ε
      hlam hgap hR η hη)

/-- With no nontrivial cycle, the same hypothesis gives the conjecture. -/
theorem collatz_of_tilted_moment_of_noNontrivialCycle (hcyc : NoNontrivialCycle)
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hgap : alpha < gamma * lam - ε)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, R ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (ε * K)) (n : ℕ) (hn : 0 < n) :
    ∃ m, collatzStep^[m] n = 1 :=
  collatz_of_open_steps hcyc (noDivergentOrbit_of_tilted_moment hlam hgap hR) n hn

#print axioms prod_one_add_inv_le
#print axioms nodiv_weight
#print axioms noDivergentOrbit_of_tilted_moment
#print axioms collatz_of_tilted_moment_of_noNontrivialCycle

end CollatzConjecture.TiltedNoDivergence
