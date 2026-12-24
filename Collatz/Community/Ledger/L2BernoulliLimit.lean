import Collatz.Community.Ledger.L2BernoulliGaps

/-!
# The finite-`t` increment tends to the Bernoulli increment

Theorem 1 of n-938978d7a0 with `p = 1/4`. For `w = {i_1 < ⋯ < i_o} ⊆ {0, …, t-1}` put
`K_w = ∑_j 3^(o-j) 2^(i_j)` (`Kset`), and for `k = s + 1`

  `I_k(t, o) = ∑_(u unit mod 3^k) |E_w e(u K_w / 3^k)|²`   (`Ifin`),

`w` a uniform `o`-subset of `{0, …, t-1}`. Then `I_k(t, o) → I_k^Bern` (`IBern`) when
`t → ∞` and `o / t → 1/4` (`Ifin_tendsto`).

Proof. The top element `T = max w` splits off: `K_w = 2^T + 3 K_(w \ {T})` (`Kset_insert`), so
modulo `3^(s+2)` the phase factors as `e(u 2^T / 3^(s+2)) · e(u K' / 3^(s+1))` (`Ssum_succ_top`).
After the change of variable `u = n 2^(-t)` (`Ifin_eq`), with `T = t - 1 - g`, the normalized
sums `Hn` satisfy the first-gap recursion of `Psi` with the exact weights
`topP t o g = C(t-1-g, o) / C(t, o+1) = P(max w = t - 1 - g)` (`Hn_succ_top`, `Hn_zero_top`).
These weights tend to `p q^g` (`topP_tendsto`) and are dominated by `(7/8)^g`
(`topP_le`), so dominated convergence and induction on `s` give `Hn → Psi` (`Hn_tendsto`).
-/

namespace CollatzConjecture.L2BernoulliLimit

open Complex Finset Filter Topology
open CollatzConjecture.L2IncrementRatio CollatzConjecture.L2BernoulliGaps

/-! ### Definitions -/

/-- `K_w = ∑_j 3^(o-j) 2^(i_j)` for `w = {i_1 < … < i_o}`, written as
`∑_(x ∈ w) 3^#{y ∈ w | x < y} 2^x`. -/
def Kset (w : Finset ℕ) : ℕ := ∑ x ∈ w, 3 ^ (w.filter (fun y => x < y)).card * 2 ^ x

/-- `∑_(w ⊆ {0,…,t-1}, |w| = o) e(u K_w / 3^(s+1))`. -/
noncomputable def Ssum (s t o : ℕ) (u : ZMod (3 ^ (s + 1))) : ℂ :=
  ∑ w ∈ (Finset.range t).powersetCard o,
    ePhase (((u * (Kset w : ZMod (3 ^ (s + 1)))).val : ℝ) / 3 ^ (s + 1))

/-- `I_k(t,o)`, `k = s+1`: sum over units `u` mod `3^k` of `|E_w e(u K_w / 3^k)|²`, `w` a uniform
`o`-subset of `{0,…,t-1}`. -/
noncomputable def Ifin (s t o : ℕ) : ℝ :=
  ∑ u : (ZMod (3 ^ (s + 1)))ˣ, normSq (Ssum s t o u / (t.choose o : ℂ))

/-- The normalized sum at `u = n 2^(-t)`. -/
noncomputable def Hn (s t o : ℕ) (n : ZMod (3 ^ (s + 1))) : ℂ :=
  Ssum s t o (n * inv2 s ^ t) / (t.choose o : ℂ)

/-- `P(max w = t - 1 - g)` for a uniform `(o+1)`-subset `w` of `{0,…,t-1}`. -/
noncomputable def topP (t o g : ℕ) : ℝ := ((t - 1 - g).choose o : ℝ) / (t.choose (o + 1) : ℝ)

/-! ### The top element -/

theorem Kset_insert (T : ℕ) (w : Finset ℕ) (hw : ∀ x ∈ w, x < T) :
    Kset (insert T w) = 2 ^ T + 3 * Kset w := by
  have hT : T ∉ w := fun h => lt_irrefl T (hw T h)
  unfold Kset
  rw [sum_insert hT]
  have h1 : (insert T w).filter (fun y => T < y) = ∅ := by
    rw [filter_insert, ite_eq_right (lt_irrefl T)]
    exact filter_eq_empty_iff.mpr fun x hx => not_lt.mpr (hw x hx).le
  have h2 : ∀ x ∈ w, 3 ^ ((insert T w).filter (fun y => x < y)).card * 2 ^ x =
      3 * (3 ^ (w.filter (fun y => x < y)).card * 2 ^ x) := by
    intro x hx
    rw [filter_insert, ite_eq_left (hw x hx),
      card_insert_of_notMem (fun h => hT (mem_filter.mp h).1), pow_succ]
    ring
  rw [h1, card_empty, pow_zero, one_mul, sum_congr rfl h2, ← mul_sum]

/-- Splitting a uniform `(o+1)`-subset of `{0,…,t-1}` by its top element. -/
theorem sum_powersetCard_top {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) (o : ℕ) :
    ∀ t, ∑ w ∈ (range t).powersetCard (o + 1), f w =
      ∑ T ∈ range t, ∑ w ∈ (range T).powersetCard o, f (insert T w)
  | 0 => by
    have h0 : (range 0).powersetCard (o + 1) = ∅ := powersetCard_eq_empty.mpr (by simp)
    rw [h0, sum_empty, sum_range_zero]
  | t + 1 => by
    have hdisj : Disjoint ((range t).powersetCard (o + 1))
        (((range t).powersetCard o).image (insert t)) := by
      rw [disjoint_left]
      intro w hw1 hw2
      obtain ⟨v, _, rfl⟩ := mem_image.mp hw2
      exact notMem_range_self ((mem_powersetCard.mp hw1).1 (mem_insert_self t v))
    have hinj : Set.InjOn (insert t) (((range t).powersetCard o : Finset (Finset ℕ)) :
        Set (Finset ℕ)) := by
      intro a ha b hb hab
      have ha' : t ∉ a := fun h => notMem_range_self ((mem_powersetCard.mp (mem_coe.mp ha)).1 h)
      have hb' : t ∉ b := fun h => notMem_range_self ((mem_powersetCard.mp (mem_coe.mp hb)).1 h)
      rw [← erase_insert ha', ← erase_insert hb']
      exact congrArg (fun z => erase z t) hab
    rw [range_add_one, powersetCard_succ_insert notMem_range_self, sum_union hdisj,
      sum_image hinj, sum_insert notMem_range_self, sum_powersetCard_top f o t, add_comm]

/-- Level `s + 1`: the top element splits off a phase and leaves the level-`s` sum. -/
theorem phase_split (s : ℕ) (u : ZMod (3 ^ (s + 1 + 1))) (T K : ℕ) :
    ePhase (((u * ((2 ^ T + 3 * K : ℕ) : ZMod (3 ^ (s + 1 + 1)))).val : ℝ) / 3 ^ (s + 1 + 1)) =
      ePhase (((u * 2 ^ T).val : ℝ) / 3 ^ (s + 2)) *
        ePhase (((red s u * (K : ZMod (3 ^ (s + 1)))).val : ℝ) / 3 ^ (s + 1)) := by
  have h : u * ((2 ^ T + 3 * K : ℕ) : ZMod (3 ^ (s + 1 + 1))) =
      u * 2 ^ T + 3 * (u * (K : ZMod (3 ^ (s + 1 + 1)))) := by
    push_cast
    ring
  show ePhase (((u * ((2 ^ T + 3 * K : ℕ) : ZMod (3 ^ (s + 1 + 1)))).val : ℝ) / 3 ^ (s + 2)) = _
  rw [h, ePhase_add_val, ePhase_three_mul, map_mul, map_natCast]

theorem Ssum_succ_top (s t o : ℕ) (u : ZMod (3 ^ (s + 1 + 1))) :
    Ssum (s + 1) t (o + 1) u = ∑ T ∈ range t,
      ePhase (((u * 2 ^ T).val : ℝ) / 3 ^ (s + 2)) * Ssum s T o (red s u) := by
  unfold Ssum
  rw [sum_powersetCard_top]
  apply sum_congr rfl
  intro T _
  rw [mul_sum]
  apply sum_congr rfl
  intro w hw
  have hw' : ∀ x ∈ w, x < T := fun x hx => mem_range.mp ((mem_powersetCard.mp hw).1 hx)
  rw [Kset_insert T w hw']
  exact phase_split s u T (Kset w)

/-- Level `0`: modulo `3` only the top element is seen. -/
theorem Ssum_zero_top (t o : ℕ) (u : ZMod (3 ^ (0 + 1))) :
    Ssum 0 t (o + 1) u =
      ∑ T ∈ range t, (T.choose o : ℂ) * ePhase (((u * 2 ^ T).val : ℝ) / 3) := by
  unfold Ssum
  rw [sum_powersetCard_top]
  apply sum_congr rfl
  intro T _
  have key : ∀ w ∈ (range T).powersetCard o,
      ePhase (((u * (Kset (insert T w) : ZMod (3 ^ (0 + 1)))).val : ℝ) / 3 ^ (0 + 1)) =
        ePhase (((u * 2 ^ T).val : ℝ) / 3) := by
    intro w hw
    have hw' : ∀ x ∈ w, x < T := fun x hx => mem_range.mp ((mem_powersetCard.mp hw).1 hx)
    rw [Kset_insert T w hw']
    have h3 : (3 : ZMod (3 ^ (0 + 1))) = 0 := by decide
    have hu : u * ((2 ^ T + 3 * Kset w : ℕ) : ZMod (3 ^ (0 + 1))) = u * 2 ^ T := by
      push_cast
      rw [h3]
      ring
    have h3r : ((3 : ℝ) ^ (0 + 1)) = 3 := by norm_num
    rw [hu, h3r]
  rw [sum_congr rfl key, sum_const, card_powersetCard, card_range, nsmul_eq_mul]

/-! ### Normalization -/

theorem Ssum_eq_mul (s T o : ℕ) (x : ZMod (3 ^ (s + 1))) :
    Ssum s T o x = (T.choose o : ℂ) * (Ssum s T o x / (T.choose o : ℂ)) := by
  by_cases h : T.choose o = 0
  · have he : (range T).powersetCard o = ∅ := by
      rw [powersetCard_eq_empty, card_range]
      exact Nat.choose_eq_zero_iff.mp h
    rw [Ssum, he, sum_empty, zero_div, mul_zero]
  · rw [mul_div_cancel₀ _ (by exact_mod_cast h)]

theorem sum_div_const (A : Finset ℕ) (f : ℕ → ℂ) (c : ℂ) :
    (∑ i ∈ A, f i) / c = ∑ i ∈ A, f i / c := by
  simp only [div_eq_mul_inv, sum_mul]

theorem inv2_pow_mul_two_pow (s k : ℕ) : inv2 s ^ k * 2 ^ k = 1 := by
  rw [← mul_pow, inv2_mul_two, one_pow]

theorem shift_two (s t g : ℕ) (hg : g < t) (n : ZMod (3 ^ (s + 1))) :
    n * inv2 s ^ t * 2 ^ (t - 1 - g) = n * inv2 s ^ (g + 1) := by
  obtain ⟨T, rfl⟩ : ∃ T, t = g + 1 + T := ⟨t - (g + 1), by omega⟩
  have e : g + 1 + T - 1 - g = T := by omega
  rw [e, pow_add (inv2 s) (g + 1) T]
  linear_combination (n * inv2 s ^ (g + 1)) * inv2_pow_mul_two_pow s T

theorem red_shift (s t g : ℕ) (hg : g < t) (n : ZMod (3 ^ (s + 1 + 1))) :
    red s (n * inv2 (s + 1) ^ t) =
      red s (n * inv2 (s + 1) ^ (g + 1)) * inv2 s ^ (t - 1 - g) := by
  obtain ⟨T, rfl⟩ : ∃ T, t = g + 1 + T := ⟨t - (g + 1), by omega⟩
  have e : g + 1 + T - 1 - g = T := by omega
  rw [e, map_mul, map_mul, map_pow, map_pow, red_inv2, pow_add (inv2 s) (g + 1) T]
  ring

/-- **First-gap recursion at level `s + 1`.** -/
theorem Hn_succ_top (s t o : ℕ) (n : ZMod (3 ^ (s + 1 + 1))) :
    Hn (s + 1) t (o + 1) n = ∑ g ∈ range t, (topP t o g : ℂ) *
      (ePhase (((n * inv2 (s + 1) ^ (g + 1)).val : ℝ) / 3 ^ (s + 2)) *
        Hn s (t - 1 - g) o (red s (n * inv2 (s + 1) ^ (g + 1)))) := by
  rw [Hn, Ssum_succ_top, sum_div_const]
  conv_lhs => rw [← sum_range_reflect]
  apply sum_congr rfl
  intro g hg
  have hg' := mem_range.mp hg
  rw [shift_two (s + 1) t g hg' n, red_shift s t g hg' n, Ssum_eq_mul s (t - 1 - g) o, Hn, topP]
  push_cast
  ring

/-- **First-gap recursion at level `0`.** -/
theorem Hn_zero_top (t o : ℕ) (n : ZMod (3 ^ (0 + 1))) :
    Hn 0 t (o + 1) n =
      ∑ g ∈ range t, (topP t o g : ℂ) * ePhase (((n * inv2 0 ^ (g + 1)).val : ℝ) / 3) := by
  rw [Hn, Ssum_zero_top, sum_div_const]
  conv_lhs => rw [← sum_range_reflect]
  apply sum_congr rfl
  intro g hg
  rw [shift_two 0 t g (mem_range.mp hg) n, topP]
  push_cast
  ring

theorem norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := by
  rw [ePhase, Complex.norm_exp_ofReal_mul_I]

theorem norm_Ssum_le (s t o : ℕ) (u : ZMod (3 ^ (s + 1))) : ‖Ssum s t o u‖ ≤ t.choose o := by
  unfold Ssum
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_ePhase, sum_const, card_powersetCard, card_range, nsmul_eq_mul, mul_one,
    le_refl]

theorem norm_Hn_le (s t o : ℕ) (n : ZMod (3 ^ (s + 1))) : ‖Hn s t o n‖ ≤ 1 := by
  unfold Hn
  rw [norm_div, Complex.norm_natCast]
  exact div_le_one_of_le₀ (norm_Ssum_le _ _ _ _) (Nat.cast_nonneg _)

/-- The change of variable `u = n 2^(-t)` on the units. -/
theorem Ifin_eq (s t o : ℕ) :
    Ifin s t o = ∑ n : (ZMod (3 ^ (s + 1)))ˣ, normSq (Hn s t o n) := by
  unfold Ifin Hn
  refine (Equiv.sum_comp (Equiv.mulRight ((two s)⁻¹ ^ t))
    (fun u : (ZMod (3 ^ (s + 1)))ˣ => normSq (Ssum s t o u / (t.choose o : ℂ)))).symm.trans ?_
  apply sum_congr rfl
  intro n _
  simp only [Equiv.coe_mulRight, Units.val_mul, Units.val_pow_eq_pow_val]
  rfl

/-! ### The weights `topP` -/

theorem topP_nonneg (t o g : ℕ) : 0 ≤ topP t o g := by
  unfold topP
  positivity

theorem topP_eq_zero (t o g : ℕ) (ho : 1 ≤ o) (hg : t ≤ g) : topP t o g = 0 := by
  unfold topP
  rw [show t - 1 - g = 0 by omega, Nat.choose_eq_zero_of_lt (by omega : 0 < o), Nat.cast_zero,
    zero_div]

theorem topP_zero (t o : ℕ) (ht : o + 1 ≤ t) : topP t o 0 = (o + 1 : ℝ) / t := by
  unfold topP
  have h := Nat.add_one_mul_choose_eq (t - 1) o
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at h
  have hc : (0 : ℝ) < t.choose (o + 1) := by exact_mod_cast Nat.choose_pos ht
  have ht' : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have h' : (t : ℝ) * ((t - 1).choose o : ℝ) = (t.choose (o + 1) : ℝ) * (o + 1) := by
    exact_mod_cast h
  rw [Nat.sub_zero, div_eq_div_iff hc.ne' ht'.ne']
  linear_combination h'

theorem topP_succ (t o g : ℕ) (hg : g + 2 ≤ t) :
    topP t o (g + 1) = topP t o g * (((t - 1 - g - o : ℕ) : ℝ) / (t - 1 - g : ℕ)) := by
  unfold topP
  obtain ⟨M, hM⟩ : ∃ M, t - 1 - g = M + 1 := ⟨t - 2 - g, by omega⟩
  have e2 : t - 1 - (g + 1) = M := by omega
  rw [e2, hM]
  have h := Nat.choose_mul_succ_eq M o
  have h' : (M.choose o : ℝ) * ((M + 1 : ℕ) : ℝ) =
      ((M + 1).choose o : ℝ) * ((M + 1 - o : ℕ) : ℝ) := by
    exact_mod_cast h
  have hM0 : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_mul_div_comm, ← h', mul_div_mul_right _ _ hM0]

theorem choose_pred_le (M o : ℕ) (ho : 1 ≤ o) (hM : M ≤ 8 * o) :
    8 * (M - 1).choose o ≤ 7 * M.choose o := by
  rcases M with _ | K
  · have : Nat.choose 0 o = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [this]
  · have h := Nat.choose_mul_succ_eq K o
    have h2 : 8 * (K + 1 - o) ≤ 7 * (K + 1) := by omega
    have h3 : 8 * K.choose o * (K + 1) ≤ 7 * (K + 1).choose o * (K + 1) := by
      calc 8 * K.choose o * (K + 1) = (K + 1).choose o * (8 * (K + 1 - o)) := by
            rw [mul_assoc, h]
            ring
        _ ≤ (K + 1).choose o * (7 * (K + 1)) := Nat.mul_le_mul_left _ h2
        _ = 7 * (K + 1).choose o * (K + 1) := by ring
    rw [Nat.add_sub_cancel]
    exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos K)

theorem choose_sub_le (N o : ℕ) (ho : 1 ≤ o) (hN : N ≤ 8 * o) :
    ∀ g, 8 ^ g * (N - g).choose o ≤ 7 ^ g * N.choose o
  | 0 => by simp
  | g + 1 => by
    have h1 := choose_pred_le (N - g) o ho (le_trans (Nat.sub_le N g) hN)
    have h2 := choose_sub_le N o ho hN g
    rw [← Nat.sub_sub, pow_succ, pow_succ]
    calc 8 ^ g * 8 * (N - g - 1).choose o = 8 ^ g * (8 * (N - g - 1).choose o) := by ring
      _ ≤ 8 ^ g * (7 * (N - g).choose o) := Nat.mul_le_mul_left _ h1
      _ = 7 * (8 ^ g * (N - g).choose o) := by ring
      _ ≤ 7 * (7 ^ g * N.choose o) := Nat.mul_le_mul_left _ h2
      _ = 7 ^ g * 7 * N.choose o := by ring

/-- **Domination.** `topP t o g ≤ (7/8)^g` once `o ≥ 1` and `t ≤ 8 o + 1`. -/
theorem topP_le (t o g : ℕ) (ho : 1 ≤ o) (ht : t ≤ 8 * o + 1) : topP t o g ≤ (7 / 8 : ℝ) ^ g := by
  unfold topP
  have h1 := choose_sub_le (t - 1) o ho (by omega) g
  have h2 : (t - 1).choose o ≤ t.choose (o + 1) := by
    rcases t with _ | t
    · have : Nat.choose 0 o = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this]
    · rw [Nat.choose_succ_succ', Nat.add_sub_cancel]
      exact Nat.le_add_right _ _
  have h3 : 8 ^ g * (t - 1 - g).choose o ≤ 7 ^ g * t.choose (o + 1) :=
    h1.trans (Nat.mul_le_mul_left _ h2)
  have h4 : (8 : ℝ) ^ g * ((t - 1 - g).choose o : ℝ) ≤ 7 ^ g * (t.choose (o + 1) : ℝ) := by
    exact_mod_cast h3
  apply div_le_of_le_mul₀ (by positivity) (by positivity)
  have h8 : (0 : ℝ) < 8 ^ g := by positivity
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ h8]
  linarith

/-! ### Limits along `t → ∞`, `o / t → 1/4` -/

section Limits

variable (ts os : ℕ → ℕ)

theorem ev_bounds (ht : Tendsto ts atTop atTop)
    (hp : Tendsto (fun m => (os m : ℝ) / ts m) atTop (𝓝 (1 / 4))) (c : ℕ) :
    ∀ᶠ m in atTop, c ≤ ts m ∧ ts m ≤ 5 * os m ∧ 7 * os m + 1 ≤ 2 * ts m := by
  have h1 : ∀ᶠ m in atTop, (1 / 5 : ℝ) < (os m : ℝ) / ts m :=
    hp.eventually (lt_mem_nhds (by norm_num))
  have h2 : ∀ᶠ m in atTop, (os m : ℝ) / ts m < 2 / 7 :=
    hp.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h1, h2, ht.eventually_ge_atTop (c + 1)] with m h1 h2 h3
  have hpos : (0 : ℝ) < ts m := by exact_mod_cast (by omega : 0 < ts m)
  rw [lt_div_iff₀ hpos] at h1
  rw [div_lt_iff₀ hpos] at h2
  refine ⟨by omega, ?_, ?_⟩
  · have : (ts m : ℝ) ≤ 5 * os m := by linarith
    exact_mod_cast this
  · have h5 : (7 * os m : ℝ) < 2 * ts m := by linarith
    have h6 : 7 * os m < 2 * ts m := by exact_mod_cast h5
    omega

theorem ratio_shift (p : ℝ) (ht : Tendsto ts atTop atTop)
    (hp : Tendsto (fun m => (os m : ℝ) / ts m) atTop (𝓝 p)) (a b : ℕ)
    (ha : ∀ᶠ m in atTop, a ≤ os m) :
    Tendsto (fun m => ((os m - a : ℕ) : ℝ) / ((ts m - b : ℕ) : ℝ)) atTop (𝓝 p) := by
  have h0 : ∀ c : ℝ, Tendsto (fun m => c / (ts m : ℝ)) atTop (𝓝 0) :=
    fun c => (tendsto_const_div_atTop_nhds_zero_nat c).comp ht
  have hlim : Tendsto (fun m => ((os m : ℝ) / ts m - a / ts m) / (1 - b / ts m)) atTop
      (𝓝 ((p - 0) / (1 - 0))) :=
    (hp.sub (h0 a)).div (tendsto_const_nhds.sub (h0 b)) (by norm_num)
  rw [sub_zero, sub_zero, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [ha, ht.eventually_ge_atTop (b + 1)] with m ham hbm
  have hpos : (0 : ℝ) < ts m := by exact_mod_cast (by omega : 0 < ts m)
  have hb : (b : ℝ) < ts m := by exact_mod_cast (by omega : b < ts m)
  have hsub : (ts m : ℝ) - b ≠ 0 := by linarith
  rw [Nat.cast_sub ham, Nat.cast_sub (by omega : b ≤ ts m)]
  field_simp

theorem topP_tendsto (ht : Tendsto ts atTop atTop)
    (hp : Tendsto (fun m => (os m : ℝ) / ts m) atTop (𝓝 (1 / 4))) :
    ∀ g, Tendsto (fun m => topP (ts m) (os m - 1) g) atTop (𝓝 ((1 / 4) * (3 / 4 : ℝ) ^ g))
  | 0 => by
    rw [pow_zero, mul_one]
    refine hp.congr' ?_
    filter_upwards [ev_bounds ts os ht hp 12] with m hm
    rw [topP_zero _ _ (by omega), Nat.cast_sub (by omega : 1 ≤ os m)]
    push_cast
    ring
  | g + 1 => by
    have ih := topP_tendsto ht hp g
    have ha : ∀ᶠ m in atTop, 1 ≤ os m := by
      filter_upwards [ev_bounds ts os ht hp 12] with m hm
      omega
    have hr := ratio_shift ts os (1 / 4) ht hp 1 (1 + g) ha
    have hq0 : Tendsto (fun m => 1 - ((os m - 1 : ℕ) : ℝ) / ((ts m - (1 + g) : ℕ) : ℝ)) atTop
        (𝓝 (1 - 1 / 4)) := tendsto_const_nhds.sub hr
    have hq : Tendsto (fun m => (((ts m - 1 - g - (os m - 1) : ℕ) : ℝ) / (ts m - 1 - g : ℕ)))
        atTop (𝓝 (3 / 4)) := by
      rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num]
      refine hq0.congr' ?_
      filter_upwards [ev_bounds ts os ht hp (2 * g + 12)] with m hm
      have e : ts m - (1 + g) = ts m - 1 - g := (Nat.sub_sub _ _ _).symm
      have hle : os m - 1 ≤ ts m - 1 - g := by omega
      have hpos : (0 : ℝ) < ((ts m - 1 - g : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < ts m - 1 - g)
      rw [e, Nat.cast_sub hle]
      field_simp
    have hmul := ih.mul hq
    rw [pow_succ, ← mul_assoc]
    refine hmul.congr' ?_
    filter_upwards [ev_bounds ts os ht hp (g + 2)] with m hm
    rw [topP_succ _ _ _ (by omega)]

/-- **Dominated convergence for the top-weighted sums.** -/
theorem tendsto_top_sum (ht : Tendsto ts atTop atTop)
    (hp : Tendsto (fun m => (os m : ℝ) / ts m) atTop (𝓝 (1 / 4)))
    (φ : ℕ → ℕ → ℂ) (L : ℕ → ℂ) (hφ : ∀ m g, ‖φ m g‖ ≤ 1)
    (hL : ∀ g, Tendsto (fun m => φ m g) atTop (𝓝 (L g))) :
    Tendsto (fun m => ∑' g, (topP (ts m) (os m - 1) g : ℂ) * φ m g) atTop
      (𝓝 (∑' g, wt g * L g)) := by
  apply tendsto_tsum_of_dominated_convergence (bound := fun g => (7 / 8 : ℝ) ^ g)
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  · intro g
    have h1 := (Complex.continuous_ofReal.tendsto _).comp (topP_tendsto ts os ht hp g)
    exact h1.mul (hL g)
  · filter_upwards [ev_bounds ts os ht hp 12] with m hm g
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (topP_nonneg _ _ _)]
    calc topP (ts m) (os m - 1) g * ‖φ m g‖ ≤ (7 / 8 : ℝ) ^ g * 1 :=
          mul_le_mul (topP_le _ _ _ (by omega) (by omega)) (hφ m g) (norm_nonneg _)
            (by positivity)
      _ = _ := mul_one _

end Limits

/-- **`Hn → Psi`** along every sequence with `t → ∞`, `o / t → 1/4`. -/
theorem Hn_tendsto : ∀ (s : ℕ) (ts os : ℕ → ℕ), Tendsto ts atTop atTop →
    Tendsto (fun m => (os m : ℝ) / ts m) atTop (𝓝 (1 / 4)) →
    ∀ n, Tendsto (fun m => Hn s (ts m) (os m) n) atTop (𝓝 (Psi s n))
  | 0, ts, os, ht, hp, n => by
    have h := tendsto_top_sum ts os ht hp
      (fun _ g => ePhase (((n * inv2 0 ^ (g + 1)).val : ℝ) / 3))
      (fun g => ePhase (((n * inv2 0 ^ (g + 1)).val : ℝ) / 3)) (fun _ _ => (norm_ePhase _).le)
      (fun _ => tendsto_const_nhds)
    refine h.congr' ?_
    filter_upwards [ev_bounds ts os ht hp 12] with m hm
    obtain ⟨o, ho⟩ : ∃ o, os m = o + 1 := ⟨os m - 1, by omega⟩
    have ho1 : 1 ≤ o := by omega
    rw [ho, Nat.add_sub_cancel, Hn_zero_top]
    exact tsum_eq_sum fun g hg => by
      rw [topP_eq_zero _ _ _ ho1 (by simpa using hg), Complex.ofReal_zero, zero_mul]
  | s + 1, ts, os, ht, hp, n => by
    have hL : ∀ g, Tendsto (fun m => ePhase (((n * inv2 (s + 1) ^ (g + 1)).val : ℝ) / 3 ^ (s + 2)) *
        Hn s (ts m - 1 - g) (os m - 1) (red s (n * inv2 (s + 1) ^ (g + 1)))) atTop
        (𝓝 (ePhase (((n * inv2 (s + 1) ^ (g + 1)).val : ℝ) / 3 ^ (s + 2)) *
          Psi s (red s (n * inv2 (s + 1) ^ (g + 1))))) := by
      intro g
      apply Tendsto.const_mul
      have ha : ∀ᶠ m in atTop, 1 ≤ os m := by
        filter_upwards [ev_bounds ts os ht hp 12] with m hm
        omega
      apply Hn_tendsto s (fun m => ts m - 1 - g) (fun m => os m - 1)
      · exact (tendsto_sub_atTop_nat g).comp ((tendsto_sub_atTop_nat 1).comp ht)
      · refine (ratio_shift ts os (1 / 4) ht hp 1 (1 + g) ha).congr fun m => ?_
        rw [Nat.sub_sub (ts m) 1 g]
    have h := tendsto_top_sum ts os ht hp
      (fun m g => ePhase (((n * inv2 (s + 1) ^ (g + 1)).val : ℝ) / 3 ^ (s + 2)) *
        Hn s (ts m - 1 - g) (os m - 1) (red s (n * inv2 (s + 1) ^ (g + 1))))
      (fun g => ePhase (((n * inv2 (s + 1) ^ (g + 1)).val : ℝ) / 3 ^ (s + 2)) *
          Psi s (red s (n * inv2 (s + 1) ^ (g + 1))))
      (fun m g => by
        rw [norm_mul, norm_ePhase, one_mul]
        exact norm_Hn_le _ _ _ _) hL
    refine h.congr' ?_
    filter_upwards [ev_bounds ts os ht hp 12] with m hm
    obtain ⟨o, ho⟩ : ∃ o, os m = o + 1 := ⟨os m - 1, by omega⟩
    have ho1 : 1 ≤ o := by omega
    rw [ho, Nat.add_sub_cancel, Hn_succ_top]
    exact tsum_eq_sum fun g hg => by
      rw [topP_eq_zero _ _ _ ho1 (by simpa using hg), Complex.ofReal_zero, zero_mul]

/-- **n-938978d7a0, Theorem 1 (`p = 1/4`).** If `t → ∞` and `o / t → 1/4`, then
`I_k(t, o) → I_k^Bern`, `k = s + 1`. -/
theorem Ifin_tendsto (s : ℕ) (ts os : ℕ → ℕ) (ht : Tendsto ts atTop atTop)
    (hp : Tendsto (fun m => (os m : ℝ) / ts m) atTop (𝓝 (1 / 4))) :
    Tendsto (fun m => Ifin s (ts m) (os m)) atTop (𝓝 (IBern s)) := by
  simp only [Ifin_eq]
  unfold IBern
  apply tendsto_finsetSum
  intro n _
  exact (Complex.continuous_normSq.tendsto _).comp (Hn_tendsto s ts os ht hp n)

/-! ### Consequences

The corollary of Theorem 1 of n-938978d7a0, and Theorem 3 transported to finite `t`. -/

/-- A bound on `I_k(4m, m)` for all `m` passes to the Bernoulli increment. -/
theorem IBern_le_of_bound {s : ℕ} {B : ℝ} (hb : ∀ m, Ifin s (4 * m) m ≤ B) : IBern s ≤ B := by
  have ht : Tendsto (fun m : ℕ => 4 * (m + 1)) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ 4 * (m + 1) by omega) tendsto_id
  have hp : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) / ((4 * (m + 1) : ℕ) : ℝ)) atTop
      (𝓝 (1 / 4)) := by
    refine tendsto_const_nhds.congr (fun m => ?_)
    push_cast
    field_simp
  exact le_of_tendsto' (Ifin_tendsto s _ _ ht hp) (fun m => hb (m + 1))

/-- If the increment ratios tend to `3/7`, no bound `IBern s ≤ C ρ^(s+1)` with `0 ≤ ρ < 3/7`
holds. -/
theorem not_geom_of_ratio (hr : Tendsto (fun s => IBern (s + 1) / IBern s) atTop (𝓝 (3 / 7)))
    {C ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ < 3 / 7) : ¬ ∀ s, IBern s ≤ C * ρ ^ (s + 1) := by
  intro hb
  set r : ℝ := (ρ + 3 / 7) / 2 with hr_def
  have hr0 : 0 < r := by rw [hr_def]; linarith
  have hρr : ρ < r := by rw [hr_def]; linarith
  have hr37 : r < 3 / 7 := by rw [hr_def]; linarith
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((tendsto_order.1 hr).1 r hr37)
  have hgrow : ∀ n, r ^ n * IBern S ≤ IBern (S + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hS (S + n) (Nat.le_add_right S n)
      have hp := IBern_pos (S + n)
      rw [lt_div_iff₀ hp] at h1
      calc r ^ (n + 1) * IBern S = r * (r ^ n * IBern S) := by ring
        _ ≤ r * IBern (S + n) := mul_le_mul_of_nonneg_left ih hr0.le
        _ ≤ IBern (S + n + 1) := h1.le
        _ = IBern (S + (n + 1)) := by rw [Nat.add_assoc]
  have key : ∀ n, IBern S ≤ C * ρ ^ (S + 1) * (ρ / r) ^ n := by
    intro n
    have hp : 0 < r ^ n := pow_pos hr0 n
    have h2 := (hgrow n).trans (hb (S + n))
    have e : C * ρ ^ (S + 1) * (ρ / r) ^ n * r ^ n = C * ρ ^ (S + n + 1) := by
      rw [div_pow]
      field_simp
      ring
    rw [← e] at h2
    exact le_of_mul_le_mul_right (by rwa [mul_comm] at h2) hp
  have hlim : Tendsto (fun n : ℕ => C * ρ ^ (S + 1) * (ρ / r) ^ n) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg h0 hr0.le)
      ((div_lt_one hr0).2 hρr)
    simpa using this.const_mul (C * ρ ^ (S + 1))
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 (IBern S) (IBern_pos S)).exists
  exact absurd (key n) (not_le.2 hn)

/-- Theorem 3 of n-938978d7a0 at finite `t`: if the normalized autocorrelations of the phase
vanish in the limit (the hypothesis of `IBern_ratio_tendsto`), then for `0 ≤ ρ < 3/7` there is no
uniform bound `I_k(4m, m) ≤ C ρ^k`. In particular the decay `ρ < 1/3` asked for in n-885377f0ca
fails at density `1/4` under this hypothesis. -/
theorem no_uniform_bound
    (hlim : ∀ h, Tendsto (fun s => (corr (tau s) (fU s) (h + 1)).re / E s) atTop (𝓝 0))
    {C ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ < 3 / 7) :
    ¬ ∀ s m, Ifin s (4 * m) m ≤ C * ρ ^ (s + 1) := fun hb =>
  not_geom_of_ratio (IBern_ratio_tendsto hlim) h0 hρ (fun s => IBern_le_of_bound (hb s))

#print axioms Kset_insert
#print axioms Hn_succ_top
#print axioms Hn_zero_top
#print axioms Ifin_eq
#print axioms topP_le
#print axioms topP_tendsto
#print axioms Hn_tendsto
#print axioms Ifin_tendsto
#print axioms IBern_le_of_bound
#print axioms not_geom_of_ratio
#print axioms no_uniform_bound

end CollatzConjecture.L2BernoulliLimit
