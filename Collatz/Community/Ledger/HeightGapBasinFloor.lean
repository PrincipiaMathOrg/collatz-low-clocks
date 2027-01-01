import Collatz.Community.Ledger.PermanentAtomMassFloor

/-!
# A basin floor from the odd height of a cycle

seed-share Theorem 1.2, in the `collatzStep` form of critic-123 §1. Let `c` be a
permanent value (`PermanentAtom c`) with `collatzStep^[L] c = c`, `0 < L`, so `c` is the
minimum of a `collatzStep` cycle. For each odd cycle element `x` put the branch unit
`u_x = 4x+1` (if `x ≡ 1 mod 3`) or `16x+5` (otherwise). Then `u_x` is an odd unit, its
orbit runs through even values to `6x+2`, then to `3x+1 = collatzStep x` on the cycle.
The landing cells `{n : firstOddLanding u_x n = some u_x}` are pairwise disjoint and lie in
`{OrbitMinIs c}`, so with `A, w` from the landed `uniform_cells`

  `Σ_x w(u_x,u_x) ≤ d̲(OrbitMinIs c)` and, if `5 ≤ c`, `(Σ_{odd x ∈ C} 1/x)/(17A) ≤ d̲(OrbitMinIs c)`.

(In the `collatzStep` cycle, `3x+1` is on the cycle; the branch `u_x, …, 6x+2` is off it,
because `collatzStep (6x+2) = collatzStep x` and the step is injective on the cycle.)

* `branch_path`, `branch_ge`, `branch_orbit_onCyc`, `not_onCyc_branch`: Lemma 1.1.
* `orbitMin_of_landing`: a landing cell at `a` lies in `{OrbitMinIs c}` when the orbit of
  `a` stays `≥ c` and reaches `c` (generalises `minimum_of_landing`).
* `branch_cells_disjoint`: disjointness.
* `height_basin_floor`: Theorem 1.2; `exists_height_basin_constant`: packaged with `uniform_cells`.
-/

namespace CollatzConjecture.Ceiling.HeightGapBasinFloor

open Filter Topology Function
open CollatzConjecture.Ceiling.UniformLandingFloor
open CollatzConjecture.Ceiling.PermanentAtomMassFloor

/-- `p` lies on the forward orbit of `c`. -/
def OnCyc (c p : ℕ) : Prop := ∃ i, collatzStep^[i] c = p

/-- The odd elements of the orbit segment `c, …, collatzStep^[L-1] c`. -/
def oddCycle (c L : ℕ) : Finset ℕ :=
  ((Finset.range L).image fun i => collatzStep^[i] c).filter Odd

/-- The branch unit `u_x`. -/
def branchUnit (x : ℕ) : ℕ := if x % 3 = 1 then 4 * x + 1 else 16 * x + 5

private lemma step_even' {x : ℕ} (h : Even x) : collatzStep x = x / 2 := by
  have e : collatzStep x = if Even x then x / 2 else 3 * x + 1 := rfl
  rw [e, ite_eq_left h]

private lemma step_odd' {x : ℕ} (h : Odd x) : collatzStep x = 3 * x + 1 := by
  have e : collatzStep x = if Even x then x / 2 else 3 * x + 1 := rfl
  rw [e, ite_eq_right (Nat.not_even_iff_odd.mpr h)]

lemma step_double (y : ℕ) : collatzStep (2 * y) = y := by
  rw [step_even' (even_two_mul y)]; omega

lemma step_six {x : ℕ} (hx : Odd x) : collatzStep (6 * x + 2) = collatzStep x := by
  rw [step_odd' hx, show 6 * x + 2 = 2 * (3 * x + 1) by ring, step_double]

lemma branchUnit_odd (x : ℕ) : Odd (branchUnit x) := by
  unfold branchUnit; split_ifs
  · exact ⟨2 * x, by ring⟩
  · exact ⟨8 * x + 2, by ring⟩

lemma branchUnit_not_dvd (x : ℕ) : ¬3 ∣ branchUnit x := by
  unfold branchUnit; split_ifs with h <;> omega

lemma le_branchUnit (x : ℕ) : x ≤ branchUnit x := by
  unfold branchUnit; split_ifs <;> omega

lemma branchUnit_le (x : ℕ) (h : 5 ≤ x) : branchUnit x ≤ 17 * x := by
  unfold branchUnit; split_ifs <;> omega

/-- **Branch path.** The orbit of `u_x` runs through even values `≥ x` to `6x+2`. -/
lemma branch_path (x : ℕ) : ∃ k, 1 ≤ k ∧ collatzStep^[k] (branchUnit x) = 6 * x + 2 ∧
    ∀ m, 1 ≤ m → m ≤ k →
      Even (collatzStep^[m] (branchUnit x)) ∧ x ≤ collatzStep^[m] (branchUnit x) := by
  by_cases h : x % 3 = 1
  · have hu : branchUnit x = 4 * x + 1 := by unfold branchUnit; rw [ite_eq_left h]
    have h1 : collatzStep^[1] (branchUnit x) = 2 * (6 * x + 2) := by
      rw [iterate_one, hu, step_odd' ⟨2 * x, by ring⟩]; ring
    have h2 : collatzStep^[2] (branchUnit x) = 6 * x + 2 := by
      rw [iterate_succ_apply', h1, step_double]
    refine ⟨2, by norm_num, h2, fun m hm hk => ?_⟩
    interval_cases m
    · rw [h1]; exact ⟨even_two_mul _, by omega⟩
    · rw [h2]; exact ⟨⟨3 * x + 1, by ring⟩, by omega⟩
  · have hu : branchUnit x = 16 * x + 5 := by unfold branchUnit; rw [ite_eq_right h]
    have h1 : collatzStep^[1] (branchUnit x) = 2 * (2 * (2 * (6 * x + 2))) := by
      rw [iterate_one, hu, step_odd' ⟨8 * x + 2, by ring⟩]; ring
    have h2 : collatzStep^[2] (branchUnit x) = 2 * (2 * (6 * x + 2)) := by
      rw [iterate_succ_apply', h1, step_double]
    have h3 : collatzStep^[3] (branchUnit x) = 2 * (6 * x + 2) := by
      rw [iterate_succ_apply', h2, step_double]
    have h4 : collatzStep^[4] (branchUnit x) = 6 * x + 2 := by
      rw [iterate_succ_apply', h3, step_double]
    refine ⟨4, by norm_num, h4, fun m hm hk => ?_⟩
    interval_cases m
    · rw [h1]; exact ⟨even_two_mul _, by omega⟩
    · rw [h2]; exact ⟨even_two_mul _, by omega⟩
    · rw [h3]; exact ⟨even_two_mul _, by omega⟩
    · rw [h4]; exact ⟨⟨3 * x + 1, by ring⟩, by omega⟩

section Cycle

variable {c L : ℕ}

lemma onCyc_iterate {p : ℕ} (h : OnCyc c p) (m : ℕ) : OnCyc c (collatzStep^[m] p) := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨m + i, by rw [iterate_add_apply]⟩

lemma onCyc_period (hc : collatzStep^[L] c = c) {p : ℕ} (h : OnCyc c p) :
    collatzStep^[L] p = p := by
  obtain ⟨i, rfl⟩ := h
  rw [← iterate_add_apply, add_comm, iterate_add_apply, hc]

/-- The step is injective on the cycle. -/
lemma onCyc_inj (hL : 0 < L) (hc : collatzStep^[L] c = c) {p q : ℕ} (hp : OnCyc c p)
    (hq : OnCyc c q) (h : collatzStep p = collatzStep q) : p = q := by
  have ep := onCyc_period hc hp
  have eq := onCyc_period hc hq
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  rw [← ep, ← eq, iterate_succ_apply, iterate_succ_apply, h]

lemma ge_of_onCyc (hp : PermanentAtom c) {p : ℕ} (h : OnCyc c p) (m : ℕ) :
    c ≤ collatzStep^[m] p := by
  obtain ⟨i, rfl⟩ := h
  rw [← iterate_add_apply]; exact hp _

lemma reach_of_onCyc (hL : 0 < L) (hc : collatzStep^[L] c = c) {p : ℕ} (h : OnCyc c p) :
    reachesTarget c p := by
  obtain ⟨i, rfl⟩ := h
  refine ⟨L * i - i, ?_⟩
  rw [← iterate_add_apply, Nat.sub_add_cancel (by nlinarith)]
  exact (show IsPeriodicPt collatzStep L c from hc).mul_const i

lemma reach_trans {a b n : ℕ} (h1 : reachesTarget a n) (h2 : reachesTarget b a) :
    reachesTarget b n := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact ⟨j + i, by rw [iterate_add_apply, hi, hj]⟩

/-- `6x+2` is off the cycle (its step is `collatzStep x`). -/
lemma not_onCyc_six (hL : 0 < L) (hc : collatzStep^[L] c = c) {x : ℕ} (hx : OnCyc c x)
    (ho : Odd x) : ¬OnCyc c (6 * x + 2) := by
  intro h
  have := onCyc_inj hL hc h hx (step_six ho)
  omega

lemma not_onCyc_branch (hL : 0 < L) (hc : collatzStep^[L] c = c) {x : ℕ} (hx : OnCyc c x)
    (ho : Odd x) : ¬OnCyc c (branchUnit x) := by
  intro h
  obtain ⟨k, -, hk, -⟩ := branch_path x
  exact not_onCyc_six hL hc hx ho (hk ▸ onCyc_iterate h k)

/-- Past the branch unit itself, every odd value on its orbit is a cycle element. -/
lemma branch_orbit_onCyc {x : ℕ} (hx : OnCyc c x) (ho : Odd x) (m : ℕ) (hm : 1 ≤ m)
    (hodd : Odd (collatzStep^[m] (branchUnit x))) : OnCyc c (collatzStep^[m] (branchUnit x)) := by
  obtain ⟨k, -, hk, hev⟩ := branch_path x
  by_cases hmk : m ≤ k
  · exact absurd (hev m hm hmk).1 (Nat.not_even_iff_odd.mpr hodd)
  · obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 + k := ⟨m - k - 1, by omega⟩
    rw [iterate_add_apply, iterate_add_apply, hk, iterate_one, step_six ho]
    have := onCyc_iterate hx (d + 1)
    rwa [iterate_succ_apply] at this

/-- The whole orbit of the branch unit stays `≥ c`. -/
lemma branch_ge (hp : PermanentAtom c) {x : ℕ} (hx : OnCyc c x) (ho : Odd x) (m : ℕ) :
    c ≤ collatzStep^[m] (branchUnit x) := by
  have hcx : c ≤ x := by obtain ⟨i, rfl⟩ := hx; exact hp i
  obtain ⟨k, -, hk, hev⟩ := branch_path x
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; exact hcx.trans (le_branchUnit x)
  by_cases hmk : m ≤ k
  · exact hcx.trans (hev m h0 hmk).2
  · obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 + k := ⟨m - k - 1, by omega⟩
    rw [iterate_add_apply, iterate_add_apply, hk, iterate_one, step_six ho]
    have := ge_of_onCyc hp hx (d + 1)
    rwa [iterate_succ_apply] at this

lemma branch_reach (hL : 0 < L) (hc : collatzStep^[L] c = c) {x : ℕ} (hx : OnCyc c x)
    (ho : Odd x) : reachesTarget c (branchUnit x) := by
  obtain ⟨k, -, hk, -⟩ := branch_path x
  refine reach_trans (a := collatzStep x) ⟨1 + k, ?_⟩
    (reach_of_onCyc hL hc (by simpa using onCyc_iterate hx 1))
  rw [iterate_add_apply, hk, iterate_one, step_six ho]

end Cycle

/-- The first odd landing at most `R` is the first such visit. -/
lemma landing_first {R n a : ℕ} (h : firstOddLanding R n = some a) :
    ∃ k, collatzStep^[k] n = a ∧
      ∀ i, collatzStep^[i] n ≤ R → Odd (collatzStep^[i] n) → k ≤ i := by
  classical
  have e : firstOddLanding R n = (by
      classical
      exact if h : ∃ i, collatzStep^[i] n ≤ R ∧ Odd (collatzStep^[i] n)
        then some (collatzStep^[Nat.find h] n) else none) := rfl
  by_cases hx : ∃ i, collatzStep^[i] n ≤ R ∧ Odd (collatzStep^[i] n)
  · rw [e, dite_eq_left hx, Option.some.injEq] at h
    exact ⟨_, h, fun i h1 h2 => Nat.find_min' hx ⟨h1, h2⟩⟩
  · rw [e, dite_eq_right hx] at h
    cases h

private lemma iterate_zero_eq (i : ℕ) : collatzStep^[i] 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', ih, step_even' ⟨0, rfl⟩]

/-- A landing cell at `a` lies in `{OrbitMinIs c}` when the orbit of `a` stays `≥ c`
and reaches `c`. -/
theorem orbitMin_of_landing {c a n : ℕ} (hge : ∀ m, c ≤ collatzStep^[m] a)
    (hra : reachesTarget c a) (hl : firstOddLanding a n = some a) : OrbitMinIs c n := by
  obtain ⟨k, hk, hmin⟩ := landing_first hl
  have hodd := (firstOddLanding_some_spec hl).2.1
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; rw [iterate_zero_eq] at hk; subst hk; exact absurd hodd Nat.not_odd_zero
    · exact h0
  refine ⟨reach_trans ⟨k, hk⟩ hra, fun i => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, ho, hle⟩ := odd_below _ (iterate_collatzStep_pos hn i)
  rw [← iterate_add_apply] at ho hle
  have hca := hge 0
  have hk' := hmin (t + i) (by rw [iterate_zero_apply] at hca; omega) ho
  have e : collatzStep^[t + i] n = collatzStep^[t + i - k] a := by
    rw [← hk, ← iterate_add_apply, Nat.sub_add_cancel hk']
  have := hge (t + i - k)
  omega

section Disjoint

variable {c L : ℕ}

private lemma unit_eq_of_le (hL : 0 < L) (hc : collatzStep^[L] c = c) {x x' n : ℕ}
    (hx : OnCyc c x) (ho : Odd x) (hx' : OnCyc c x') (ho' : Odd x')
    (hle : branchUnit x ≤ branchUnit x')
    (h : firstOddLanding (branchUnit x) n = some (branchUnit x))
    (h' : firstOddLanding (branchUnit x') n = some (branchUnit x')) :
    branchUnit x = branchUnit x' := by
  obtain ⟨i, hi⟩ := (firstOddLanding_some_spec h).2.2
  obtain ⟨k, hk, hmin⟩ := landing_first h'
  have hki := hmin i (hi ▸ hle) (hi ▸ branchUnit_odd x)
  have e : branchUnit x = collatzStep^[i - k] (branchUnit x') := by
    rw [← hi, ← hk, ← iterate_add_apply, Nat.sub_add_cancel hki]
  rcases Nat.eq_zero_or_pos (i - k) with h0 | h0
  · rw [e, h0, iterate_zero_apply]
  · exfalso
    apply not_onCyc_branch hL hc hx ho
    rw [e]
    exact branch_orbit_onCyc hx' ho' _ h0 (e ▸ branchUnit_odd x)

private lemma eq_of_unit_eq_le (hL : 0 < L) (hc : collatzStep^[L] c = c) {x x' : ℕ}
    (hx : OnCyc c x) (ho : Odd x) (hx' : OnCyc c x') (ho' : Odd x')
    (hu : branchUnit x = branchUnit x') {k k' : ℕ}
    (hk : collatzStep^[k] (branchUnit x) = 6 * x + 2)
    (hk' : collatzStep^[k'] (branchUnit x') = 6 * x' + 2) (hkk : k ≤ k') : x = x' := by
  rcases Nat.eq_or_lt_of_le hkk with h | h
  · subst h; rw [hu, hk'] at hk; omega
  · exfalso
    obtain ⟨d, rfl⟩ : ∃ d, k' = d + 1 + k := ⟨k' - k - 1, by omega⟩
    rw [← hu, iterate_add_apply, iterate_add_apply, hk, iterate_one, step_six ho] at hk'
    apply not_onCyc_six hL hc hx' ho'
    rw [← hk']
    have := onCyc_iterate hx (d + 1)
    rwa [iterate_succ_apply] at this

/-- **Disjointness.** Distinct odd cycle elements have disjoint branch landing cells. -/
theorem branch_cells_disjoint (hL : 0 < L) (hc : collatzStep^[L] c = c) {x x' n : ℕ}
    (hx : OnCyc c x) (ho : Odd x) (hx' : OnCyc c x') (ho' : Odd x')
    (h : firstOddLanding (branchUnit x) n = some (branchUnit x))
    (h' : firstOddLanding (branchUnit x') n = some (branchUnit x')) : x = x' := by
  have hu : branchUnit x = branchUnit x' := by
    rcases le_total (branchUnit x) (branchUnit x') with hle | hle
    · exact unit_eq_of_le hL hc hx ho hx' ho' hle h h'
    · exact (unit_eq_of_le hL hc hx' ho' hx ho hle h' h).symm
  obtain ⟨k, -, hk, -⟩ := branch_path x
  obtain ⟨k', -, hk', -⟩ := branch_path x'
  rcases le_total k k' with hkk | hkk
  · exact eq_of_unit_eq_le hL hc hx ho hx' ho' hu hk hk' hkk
  · exact (eq_of_unit_eq_le hL hc hx' ho' hx ho hu.symm hk' hk hkk).symm

end Disjoint

/-- Superadditivity of `positiveStartsFraction` over a finite disjoint family. -/
lemma sum_fraction_le {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop) (Q : ℕ → Prop)
    (hsub : ∀ i ∈ s, ∀ n, P i n → Q n)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, ∀ n, P i n → P j n → i = j) (N : ℕ) :
    ∑ i ∈ s, positiveStartsFraction (P i) N ≤ positiveStartsFraction Q N := by
  classical
  have e : ∀ S : ℕ → Prop, positiveStartsFraction S N =
      (((Finset.range N).filter fun j => S (j + 1)).card : ℝ) / N := fun _ => rfl
  rw [e, Finset.sum_congr rfl fun i _ => e (P i), ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum, ← Finset.card_biUnion]
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro j hj
    rw [Finset.mem_biUnion] at hj
    obtain ⟨i, hi, hj⟩ := hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hsub i hi _ hj.2⟩
  · intro i hi i' hi' hne
    refine Finset.disjoint_left.mpr ?_
    intro j hj hj'
    rw [Finset.mem_filter] at hj hj'
    exact hne (hdisj i hi i' hi' _ hj.2 hj'.2)

lemma mem_oddCycle {c L x : ℕ} (h : x ∈ oddCycle c L) : OnCyc c x ∧ Odd x := by
  unfold oddCycle at h
  rw [Finset.mem_filter, Finset.mem_image] at h
  obtain ⟨⟨i, -, hi⟩, ho⟩ := h
  exact ⟨⟨i, hi⟩, ho⟩

/-- **Theorem 1.2 (seed-share).** For a cycle with minimum `c` (`PermanentAtom c`,
`collatzStep^[L] c = c`, `0 < L`), the starts with orbit minimum `c` have lower density at least
`Σ_{odd x} w(u_x,u_x)`, and, if `5 ≤ c`, at least `(Σ_{odd x ∈ C} 1/x)/(17A)`. -/
theorem height_basin_floor {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w) {c L : ℕ}
    (hL : 0 < L) (hc : collatzStep^[L] c = c) (hp : PermanentAtom c) :
    ∑ x ∈ oddCycle c L, w (branchUnit x) (branchUnit x) ≤
        liminf (positiveStartsFraction (OrbitMinIs c)) atTop ∧
      (5 ≤ c → (∑ x ∈ oddCycle c L, (1 : ℝ) / x) / (17 * A) ≤
        liminf (positiveStartsFraction (OrbitMinIs c)) atTop) := by
  obtain ⟨Apos, hw⟩ := hA
  have t : Tendsto (fun N => ∑ x ∈ oddCycle c L, positiveStartsFraction
      (fun n => firstOddLanding (branchUnit x) n = some (branchUnit x)) N) atTop
      (𝓝 (∑ x ∈ oddCycle c L, w (branchUnit x) (branchUnit x))) :=
    tendsto_finsetSum _ fun x _ => (hw _ _).1
  have first : ∑ x ∈ oddCycle c L, w (branchUnit x) (branchUnit x) ≤
      liminf (positiveStartsFraction (OrbitMinIs c)) atTop := by
    rw [← t.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun N => sum_fraction_le _ _ _ ?_ ?_ N)
      t.isBoundedUnder_ge (isCoboundedUnder_ge_of_le atTop fun N => fraction_le_one _ N)
    · intro x hx n hn
      obtain ⟨hxc, ho⟩ := mem_oddCycle hx
      exact orbitMin_of_landing (branch_ge hp hxc ho) (branch_reach hL hc hxc ho) hn
    · intro x hx x' hx' n h h'
      obtain ⟨hxc, ho⟩ := mem_oddCycle hx
      obtain ⟨hxc', ho'⟩ := mem_oddCycle hx'
      exact branch_cells_disjoint hL hc hxc ho hxc' ho' h h'
  refine ⟨first, fun h5 => le_trans ?_ first⟩
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨hxc, ho⟩ := mem_oddCycle hx
  have hcx : c ≤ x := by obtain ⟨i, rfl⟩ := hxc; exact hp i
  have hfl := (hw (branchUnit x) (branchUnit x)).2.2 (branchUnit_odd x)
    (branchUnit_not_dvd x) le_rfl
  have hu : (branchUnit x : ℝ) ≤ 17 * x := by exact_mod_cast branchUnit_le x (by omega)
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hu0 : (0 : ℝ) ≤ branchUnit x := Nat.cast_nonneg _
  have hw0 : 0 ≤ w (branchUnit x) (branchUnit x) := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg Apos.le hu0]
  rw [div_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hu (mul_nonneg Apos.le hw0)]

/-- Theorem 1.2 with the constant of the landed `uniform_cells`, packaged. -/
theorem exists_height_basin_constant :
    ∃ A : ℝ, 0 < A ∧ ∀ c L : ℕ, 0 < L → collatzStep^[L] c = c → PermanentAtom c → 5 ≤ c →
      (∑ x ∈ oddCycle c L, (1 : ℝ) / x) / (17 * A) ≤
        liminf (positiveStartsFraction (OrbitMinIs c)) atTop := by
  obtain ⟨A, w, hA⟩ := exists_cellConstant
  exact ⟨A, hA.1, fun c L hL hc hp h5 => (height_basin_floor hA hL hc hp).2 h5⟩

end CollatzConjecture.Ceiling.HeightGapBasinFloor

#print axioms CollatzConjecture.Ceiling.HeightGapBasinFloor.height_basin_floor
#print axioms CollatzConjecture.Ceiling.HeightGapBasinFloor.exists_height_basin_constant
#print axioms CollatzConjecture.Ceiling.HeightGapBasinFloor.branch_cells_disjoint
