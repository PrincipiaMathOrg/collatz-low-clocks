import Mathlib
import Collatz.Community.Ledger.FixedStartDivergent
import Collatz.Ledger.InfiniteCoefficientStopping

/-!
# A divergent orbit gives a permanent fixed-start winner

Converse of `FixedStartDivergent.tendsto_atTop_of_win`.
Paper: joshuaalsalihi, n-b11471413a; Win-alignment audit by Hart /
coordinator n-09bbedd409 (product form not needed).
Forward direction: bradley (lean-9bf0639f2d05).

This is an equivalence with the open divergence step
(noDivergentOrbit); it does not prove anything about Collatz.
-/

namespace FixedStartDivergent

open Filter

/-- `R i u = T^i u / gain i u` over the reals. -/
noncomputable def R (i u : ℕ) : ℝ := (T^[i] u : ℝ) / (gain i u : ℝ)

/-- `F u = sup_i R i u`.  Finite on the component of a divergent
orbit (proved below); the value elsewhere is irrelevant. -/
noncomputable def F (u : ℕ) : ℝ := ⨆ i, R i u

theorem gain_pos (t u : ℕ) : 0 < gain t u := by
  unfold gain; positivity

theorem gain_add (a b u : ℕ) :
    gain (a + b) u = gain a u * gain b (T^[a] u) := by
  unfold gain
  rw [J_add, pow_add, pow_add, div_mul_div_comm]

theorem R_zero (u : ℕ) : R 0 u = u := by
  simp [R, gain, J_zero]

theorem R_pos {u : ℕ} (hu : 0 < u) (i : ℕ) : 0 < R i u := by
  unfold R
  apply div_pos
  · exact_mod_cast iterate_pos hu i
  · exact_mod_cast gain_pos i u

/-- One step: `R` is unchanged at even departures and increases by
`1 / (3 * gain i u)` at odd departures. -/
theorem R_succ (i u : ℕ) :
    R (i + 1) u = R i u +
      (if Odd (T^[i] u) then 1 / (3 * (gain i u : ℝ)) else 0) := by
  set v := T^[i] u with hv
  have hT : T^[i + 1] u = T v := by rw [Function.iterate_succ_apply']
  have hg : gain (i + 1) u =
      gain i u * (if Odd v then 3 / 2 else 1 / 2) := by
    unfold gain
    rw [J_succ]
    by_cases h : Odd v
    · have h' : Odd (T^[i] u) := by rwa [← hv]
      simp only [h, h', ↓reduceIte]
      field_simp
      ring
    · have h' : ¬ Odd (T^[i] u) := by rwa [← hv]
      simp only [h, h', ↓reduceIte]
      field_simp
      ring
  have hgpos : (gain i u : ℝ) ≠ 0 := by
    exact_mod_cast (gain_pos i u).ne'
  unfold R
  rw [hT, hg]
  by_cases h : Odd v
  · rw [if_pos h, if_pos h]
    have hTv : (T v : ℝ) = (3 * v + 1) / 2 := by
      obtain ⟨k, hk⟩ := h
      unfold T
      have hmod : v % 2 ≠ 0 := by omega
      rw [if_neg hmod]
      have : (3 * v + 1) / 2 = 3 * k + 2 := by omega
      rw [this]
      push_cast
      rw [hk]
      push_cast
      ring
    rw [hTv]
    push_cast
    field_simp
    ring
  · rw [if_neg h, if_neg h]
    have heven : v % 2 = 0 := by
      by_contra hc
      exact h (Nat.odd_iff.mpr (by omega))
    have hTv : (T v : ℝ) = v / 2 := by
      unfold T
      rw [if_pos heven]
      have h2 : ((v / 2 : ℕ) : ℝ) = (v : ℝ) / 2 := by
        rw [Nat.cast_div (by omega : 2 ∣ v)
          (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)]
        norm_num
      exact h2
    rw [hTv]
    push_cast
    field_simp
    ring

theorem R_mono (u : ℕ) : Monotone fun i => R i u := by
  apply monotone_nat_of_le_succ
  intro i
  rw [R_succ]
  have hgain : (0 : ℝ) < gain i u := by exact_mod_cast gain_pos i u
  split
  · have hnn : (0 : ℝ) ≤ 1 / (3 * (gain i u : ℝ)) := by
      apply div_nonneg (by norm_num)
      have : (0 : ℝ) < gain i u := by exact_mod_cast gain_pos i u
      positivity
    linarith
  · simp

theorem R_ge {u : ℕ} (i : ℕ) : (u : ℝ) ≤ R i u := by
  rw [← R_zero]
  exact R_mono u (Nat.zero_le i)

/-- Shift identity: `R i (T^t u) = gain t u * R (i + t) u`. -/
theorem R_shift (i t u : ℕ) :
    R i (T^[t] u) = (gain t u : ℝ) * R (i + t) u := by
  have hiter : T^[i] (T^[t] u) = T^[i + t] u := by
    rw [← Function.iterate_add_apply, add_comm i t]
  have hg : gain (i + t) u = gain t u * gain i (T^[t] u) := by
    have h := gain_add t i u
    rwa [add_comm t i] at h
  unfold R
  rw [hiter, hg]
  push_cast
  have h1 : (gain t u : ℝ) ≠ 0 := by
    exact_mod_cast (gain_pos t u).ne'
  have h2 : (gain i (T^[t] u) : ℝ) ≠ 0 := by
    exact_mod_cast (gain_pos i (T^[t] u)).ne'
  field_simp

/-- `T` is the official `shortcutStep`. -/
theorem T_eq_shortcutStep (n : ℕ) :
    T n = CollatzConjecture.shortcutStep n := by
  unfold T CollatzConjecture.shortcutStep
  by_cases h : n % 2 = 0
  · rw [if_pos h, if_pos (Nat.even_iff.mpr h)]
  · have hodd : ¬ Even n := by
      rw [Nat.even_iff]; exact h
    rw [if_neg h, if_neg hodd]

theorem iterate_T_eq_shortcut (t n : ℕ) :
    T^[t] n = CollatzConjecture.shortcutStep^[t] n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      T_eq_shortcutStep]

/-- Every shortcut iterate is an ordinary Collatz iterate. -/
theorem exists_collatzIterate_eq_T (t n : ℕ) :
    ∃ m, CollatzConjecture.collatzStep^[m] n = T^[t] n := by
  induction t with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨m, hm⟩ := ih
    set v := T^[t] n with hv
    by_cases h : v % 2 = 0
    · refine ⟨m + 1, ?_⟩
      have hTv : T^[t + 1] n = T v := by
        rw [Function.iterate_succ_apply']
      rw [Function.iterate_succ_apply', hm, hTv]
      unfold T CollatzConjecture.collatzStep
      rw [if_pos (Nat.even_iff.mpr h), if_pos h]
    · refine ⟨m + 2, ?_⟩
      have hodd : ¬ Even v := by rw [Nat.even_iff]; exact h
      have hstep : CollatzConjecture.collatzStep^[2] v = T v := by
        show CollatzConjecture.collatzStep
            (CollatzConjecture.collatzStep v) = T v
        unfold T CollatzConjecture.collatzStep
        rw [if_neg h, if_neg hodd]
        have heven : Even (3 * v + 1) := by
          rw [Nat.even_iff]; omega
        rw [if_pos heven]
      calc CollatzConjecture.collatzStep^[m + 2] n
          = CollatzConjecture.collatzStep^[2]
              (CollatzConjecture.collatzStep^[m] n) := by
            rw [add_comm m 2, Function.iterate_add_apply]
        _ = T v := by rw [hm]; exact hstep
        _ = T^[t + 1] n := by rw [Function.iterate_succ_apply']

/-- A divergent shortcut orbit has summable reciprocal heights,
by the landed packing estimate
`CollatzConjecture.summable_shortcutReciprocals_of_unbounded`. -/
theorem summable_reciprocals_of_tendsto {x : ℕ} (hx : 0 < x)
    (h : Tendsto (fun t => T^[t] x) atTop atTop) :
    Summable fun j => 1 / (T^[j] x : ℝ) := by
  have hunb : CollatzConjecture.HasUnboundedOrbit x := by
    intro B
    have hev : ∀ᶠ t in atTop, B < T^[t] x :=
      h.eventually_gt_atTop B
    obtain ⟨t, ht⟩ := hev.exists
    obtain ⟨m, hm⟩ := exists_collatzIterate_eq_T t x
    exact ⟨m, by rw [hm]; exact ht⟩
  have hs := CollatzConjecture.summable_shortcutReciprocals_of_unbounded
    hx hunb
  simpa only [iterate_T_eq_shortcut] using hs

/-- `R i x` is bounded above for a divergent orbit `x`:
`R i x ≤ x * exp ((1/3) * ∑' j, 1 / T^j x)`. -/
theorem R_bound_of_tendsto {x : ℕ} (hx : 0 < x)
    (h : Tendsto (fun t => T^[t] x) atTop atTop) :
    ∃ B : ℝ, ∀ i, R i x ≤ B := by
  have hs := summable_reciprocals_of_tendsto hx h
  refine ⟨x * Real.exp ((1 / 3) * ∑' j, 1 / (T^[j] x : ℝ)), fun i => ?_⟩
  have hstep : ∀ i, R (i + 1) x ≤
      R i x * Real.exp (1 / (3 * (T^[i] x : ℝ))) := by
    intro i
    rw [R_succ]
    have hR : 0 ≤ R i x := le_of_lt (R_pos hx i)
    have hv : (0 : ℝ) < T^[i] x := by
      exact_mod_cast iterate_pos hx i
    by_cases hodd : Odd (T^[i] x)
    · rw [if_pos hodd]
      have hfac : R i x + 1 / (3 * (gain i x : ℝ)) =
          R i x * (1 + 1 / (3 * (T^[i] x : ℝ))) := by
        unfold R
        have hg : (gain i x : ℝ) ≠ 0 := by
          exact_mod_cast (gain_pos i x).ne'
        field_simp
      rw [hfac]
      apply mul_le_mul_of_nonneg_left _ hR
      have := Real.add_one_le_exp (1 / (3 * (T^[i] x : ℝ)))
      linarith
    · rw [if_neg hodd, add_zero]
      have hexp : (1 : ℝ) ≤ Real.exp (1 / (3 * (T^[i] x : ℝ))) :=
        Real.one_le_exp (by positivity)
      nlinarith [hR, hexp]
  have hprod : ∀ i, R i x ≤
      x * Real.exp (∑ j ∈ Finset.range i, 1 / (3 * (T^[j] x : ℝ))) := by
    intro i
    induction i with
    | zero => simp [R_zero]
    | succ i ih =>
      calc R (i + 1) x
          ≤ R i x * Real.exp (1 / (3 * (T^[i] x : ℝ))) := hstep i
        _ ≤ (x * Real.exp
              (∑ j ∈ Finset.range i, 1 / (3 * (T^[j] x : ℝ)))) *
              Real.exp (1 / (3 * (T^[i] x : ℝ))) := by
            apply mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
        _ = x * Real.exp
              (∑ j ∈ Finset.range (i + 1), 1 / (3 * (T^[j] x : ℝ))) := by
            rw [Finset.sum_range_succ, Real.exp_add]
            ring
  refine le_trans (hprod i) ?_
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hx.le)
  apply Real.exp_le_exp.mpr
  have hsum : (∑ j ∈ Finset.range i, 1 / (3 * (T^[j] x : ℝ))) =
      (1 / 3) * ∑ j ∈ Finset.range i, 1 / (T^[j] x : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  rw [hsum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Summable.sum_le_tsum
  · intro j _
    positivity
  · exact hs

/-- Component of `x`: positive, with eventually meeting orbits. -/
def Comp (x u : ℕ) : Prop :=
  0 < u ∧ ∃ a b : ℕ, T^[a] u = T^[b] x

theorem bddAbove_R_of_comp {x : ℕ} (hx : 0 < x)
    (h : Tendsto (fun t => T^[t] x) atTop atTop)
    {u : ℕ} (hu : Comp x u) :
    BddAbove (Set.range fun i => R i u) := by
  obtain ⟨B, hB⟩ := R_bound_of_tendsto hx h
  obtain ⟨hu0, a, b, hab⟩ := hu
  refine ⟨max (R a u) ((gain b x / gain a u : ℚ) * B), ?_⟩
  rintro _ ⟨i, rfl⟩
  by_cases hi : i ≤ a
  · exact le_max_of_le_left (R_mono u hi)
  · obtain ⟨k, rfl⟩ : ∃ k, i = a + k := ⟨i - a, by omega⟩
    have h1 : R (a + k) u = R k (T^[a] u) / (gain a u : ℝ) := by
      have hs := R_shift k a u
      rw [add_comm k a] at hs
      have hg0 : (gain a u : ℝ) ≠ 0 := by
        exact_mod_cast (gain_pos a u).ne'
      rw [eq_div_iff hg0, hs]
      ring
    have h2 : R k (T^[a] u) = (gain b x : ℝ) * R (k + b) x := by
      rw [hab]
      exact R_shift k b x
    apply le_max_of_le_right
    show R (a + k) u ≤ _
    rw [h1, h2]
    have hcast : ((gain b x / gain a u : ℚ) : ℝ) =
        (gain b x : ℝ) / (gain a u : ℝ) := by push_cast; ring
    rw [hcast]
    have hg : (0 : ℝ) < gain a u := by exact_mod_cast gain_pos a u
    rw [div_mul_eq_mul_div, div_le_iff₀ hg]
    calc (gain b x : ℝ) * R (k + b) x
        ≤ (gain b x : ℝ) * B := by
          apply mul_le_mul_of_nonneg_left (hB _)
          exact_mod_cast (gain_pos b x).le
      _ = (gain b x : ℝ) / (gain a u : ℝ) * B * (gain a u : ℝ) := by
          field_simp
      _ ≤ (gain b x : ℝ) * B / (gain a u : ℝ) * (gain a u : ℝ) :=
          le_of_eq (by ring)

theorem le_F {x : ℕ} (hx : 0 < x)
    (h : Tendsto (fun t => T^[t] x) atTop atTop)
    {u : ℕ} (hu : Comp x u) (i : ℕ) : R i u ≤ F u :=
  le_ciSup (bddAbove_R_of_comp hx h hu) i

theorem self_le_F {x : ℕ} (hx : 0 < x)
    (h : Tendsto (fun t => T^[t] x) atTop atTop)
    {u : ℕ} (hu : Comp x u) : (u : ℝ) ≤ F u := by
  have h0 := le_F hx h hu 0
  rwa [R_zero] at h0

theorem comp_iterate {x u : ℕ} (hu : Comp x u) (t : ℕ) :
    Comp x (T^[t] u) := by
  obtain ⟨hu0, a, b, hab⟩ := hu
  refine ⟨iterate_pos hu0 t, a, b + t, ?_⟩
  calc T^[a] (T^[t] u) = T^[t] (T^[a] u) := by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          add_comm a t]
    _ = T^[t] (T^[b] x) := by rw [hab]
    _ = T^[b + t] x := by
        rw [add_comm b t, Function.iterate_add_apply]

/-- `F (T^t u) = gain t u * F u` on the component. -/
theorem F_iterate {x : ℕ} (hx : 0 < x)
    (h : Tendsto (fun t => T^[t] x) atTop atTop)
    {u : ℕ} (hu : Comp x u) (t : ℕ) :
    F (T^[t] u) = (gain t u : ℝ) * F u := by
  have hg : (0 : ℝ) < gain t u := by exact_mod_cast gain_pos t u
  apply le_antisymm
  · apply ciSup_le
    intro i
    rw [R_shift]
    exact mul_le_mul_of_nonneg_left (le_F hx h hu (i + t)) hg.le
  · have hle : F u ≤ F (T^[t] u) / (gain t u : ℝ) := by
      apply ciSup_le
      intro k
      rw [le_div_iff₀ hg]
      by_cases hk : t ≤ k
      · obtain ⟨i, rfl⟩ : ∃ i, k = i + t := ⟨k - t, by omega⟩
        rw [mul_comm, ← R_shift]
        exact le_F hx h (comp_iterate hu t) i
      · have hmono : R k u ≤ R t u := R_mono u (by omega)
        have h0 : R 0 (T^[t] u) ≤ F (T^[t] u) :=
          le_F hx h (comp_iterate hu t) 0
        rw [R_shift] at h0
        simp at h0
        calc R k u * (gain t u : ℝ)
            ≤ R t u * (gain t u : ℝ) :=
              mul_le_mul_of_nonneg_right hmono hg.le
          _ = (gain t u : ℝ) * R t u := by ring
          _ ≤ F (T^[t] u) := h0
    rw [le_div_iff₀ hg] at hle
    linarith [hle]

/-- Converse: a divergent orbit gives a permanent fixed-start
winner in its component.  Paper: joshuaalsalihi n-b11471413a. -/
theorem exists_win_of_tendsto_atTop {x : ℕ} (hx : 0 < x)
    (h : Filter.Tendsto (fun t => T^[t] x) Filter.atTop Filter.atTop) :
    ∃ y : ℕ, 0 < y ∧ (∃ a b : ℕ, T^[a] y = T^[b] x) ∧
      ∀ t, 1 ≤ t → Win t y := by
  classical
  -- Candidate set: component points with `F u ≤ F x`; finite since
  -- `u ≤ F u`.
  set S : Finset ℕ := (Finset.range (⌊F x⌋₊ + 1)).filter
    (fun u => Comp x u ∧ F u ≤ F x) with hS
  have hxcomp : Comp x x := ⟨hx, 0, 0, rfl⟩
  have hxS : x ∈ S := by
    rw [hS, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hxcomp, le_refl _⟩
    have h1 : (x : ℝ) ≤ F x := self_le_F hx h hxcomp
    have h2 : x ≤ ⌊F x⌋₊ := Nat.le_floor h1
    omega
  -- Lexicographic minimiser of `(F u, u)` over `S`.
  obtain ⟨y0, hy0S, hy0min⟩ :=
    S.exists_min_image F ⟨x, hxS⟩
  set S' : Finset ℕ := S.filter (fun u => F u = F y0) with hS'
  obtain ⟨y, hyS', hymin⟩ :=
    S'.exists_min_image id ⟨y0, by
      rw [hS', Finset.mem_filter]; exact ⟨hy0S, rfl⟩⟩
  have hyS : y ∈ S := (Finset.mem_filter.mp hyS').1
  have hyF : F y = F y0 := (Finset.mem_filter.mp hyS').2
  have hySmem : y ∈ (Finset.range (⌊F x⌋₊ + 1)).filter
      (fun u => Comp x u ∧ F u ≤ F x) := by
    rwa [← hS]
  have hycomp : Comp x y := (Finset.mem_filter.mp hySmem).2.1
  have hyFx : F y ≤ F x := (Finset.mem_filter.mp hySmem).2.2
  have hy0 : 0 < y := hycomp.1
  refine ⟨y, hy0, hycomp.2, fun t _ y' hy' v hv => ?_⟩
  -- The competitor `y'` lies in the same component.
  have hy'comp : Comp x y' := by
    obtain ⟨a, b, hab⟩ := hycomp.2
    refine ⟨hy', v + a, t + b, ?_⟩
    calc T^[v + a] y' = T^[a] (T^[v] y') := by
          rw [add_comm v a, Function.iterate_add_apply]
      _ = T^[a] (T^[t] y) := by rw [hv]
      _ = T^[t] (T^[a] y) := by
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
            add_comm a t]
      _ = T^[t] (T^[b] x) := by rw [hab]
      _ = T^[t + b] x := by
          rw [Function.iterate_add_apply]
  -- Minimality: `F y ≤ F y'`, with `y ≤ y'` in the equal case.
  have hFle : F y ≤ F y' := by
    by_cases hle : F y' ≤ F x
    · have hy'S : y' ∈ S := by
        rw [hS, Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, hy'comp, hle⟩
        have h1 : (y' : ℝ) ≤ F y' := self_le_F hx h hy'comp
        have h2 : y' ≤ ⌊F x⌋₊ := Nat.le_floor (le_trans h1 hle)
        omega
      have := hy0min y' hy'S
      rw [← hyF] at this
      exact this
    · push_neg at hle
      exact le_trans hyFx hle.le
  -- Gains as ratios of `F` at the common terminal point.
  set z := T^[t] y with hz
  have hzcomp : Comp x z := comp_iterate hycomp t
  have hFz : (0 : ℝ) < F z := by
    have h1 : (z : ℝ) ≤ F z := self_le_F hx h hzcomp
    have h2 : 0 < z := iterate_pos hy0 t
    exact lt_of_lt_of_le (by exact_mod_cast h2) h1
  have hFy : (0 : ℝ) < F y := by
    have h1 : (y : ℝ) ≤ F y := self_le_F hx h hycomp
    exact lt_of_lt_of_le (by exact_mod_cast hy0) h1
  have hFy' : (0 : ℝ) < F y' := by
    have h1 : (y' : ℝ) ≤ F y' := self_le_F hx h hy'comp
    exact lt_of_lt_of_le (by exact_mod_cast hy') h1
  have hgain_y : (gain t y : ℝ) = F z / F y := by
    have h1 : F z = (gain t y : ℝ) * F y := F_iterate hx h hycomp t
    rw [h1]
    field_simp
  have hgain_y' : (gain v y' : ℝ) = F z / F y' := by
    have h1 : F (T^[v] y') = (gain v y' : ℝ) * F y' :=
      F_iterate hx h hy'comp v
    rw [hv] at h1
    rw [h1]
    field_simp
  rcases lt_or_eq_of_le hFle with hlt | heq
  · left
    have hdiv : F z / F y' < F z / F y :=
      div_lt_div_of_pos_left hFz hFy hlt
    rw [← hgain_y, ← hgain_y'] at hdiv
    exact_mod_cast hdiv
  · right
    have hFeq : F y' = F y := heq.symm
    have hy'S : y' ∈ S := by
      rw [hS, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hy'comp, ?_⟩
      · have h1 : (y' : ℝ) ≤ F y' := self_le_F hx h hy'comp
        have h2 : y' ≤ ⌊F x⌋₊ :=
          Nat.le_floor (le_trans h1 (by rw [hFeq]; exact hyFx))
        omega
      · rw [hFeq]; exact hyFx
    have hy'S' : y' ∈ S' := by
      rw [hS', Finset.mem_filter]
      exact ⟨hy'S, by rw [hFeq, hyF]⟩
    have hyle : y ≤ y' := hymin y' hy'S'
    refine ⟨?_, hyle⟩
    have hdiv : F z / F y' = F z / F y := by rw [hFeq]
    rw [← hgain_y, ← hgain_y'] at hdiv
    exact_mod_cast hdiv

/-- Fixed-start winner existence iff some positive orbit diverges.
Forward: bradley, `tendsto_atTop_of_win`; converse:
joshuaalsalihi n-b11471413a.  Equivalence with the open
noDivergentOrbit step; not a proof of Collatz. -/
theorem exists_win_iff_exists_tendsto_atTop :
    (∃ y : ℕ, 0 < y ∧ ∀ t, 1 ≤ t → Win t y) ↔
    ∃ x : ℕ, 0 < x ∧
      Filter.Tendsto (fun t => T^[t] x) Filter.atTop Filter.atTop := by
  constructor
  · rintro ⟨y, hy, hwin⟩
    exact ⟨y, hy, tendsto_atTop_of_win hy hwin⟩
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, hy, -, hwin⟩ := exists_win_of_tendsto_atTop hx h
    exact ⟨y, hy, hwin⟩

end FixedStartDivergent
