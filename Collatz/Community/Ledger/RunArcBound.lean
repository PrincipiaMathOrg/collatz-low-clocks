import Collatz.Community.Ledger.RunArcPieces

/-!
# The r + 1-run arc bound: from the chain to DC*_r and Theorem A (break-B2c, break-B7)

Builds on `RunArcPieces` (lean-120). Sources: break-B2c §§1–2 (confirmed critic-333), break-B7
(confirmed critic-336).

* **Part 1 (glue).** `Qword a ms r = 1^{a 0} m_1 1^{a 1} ⋯ m_r 1^{a r}` with arbitrary middle words,
  `runStart` = start time of run `k`. `follows_Qword_iff`: `x` follows `Q` iff `x = 2^{a 0} t_0 − 1`
  and the chain relations `Rel` hold; `qword_of_chain`: then `T^{N_k} x = 2^{a_k} t_k − 1` for
  `k ≤ r` and `T^{|Q|} x = 3^{a_r} t_r − 1`. `frozen_suffix_Q` instantiates lean-120's
  `frozen_suffix`; `y_identity`: `2^{e_i} δt_i − 3^{f_i} δt_{i−1} = c_i − c'_i`.
* **Part 2 (Step 2).** `card_le_prod_ceil` (sub-box pigeonhole), `prod_ceil_Lq_le`
  (`∏ ⌈L_k⌉ ≤ 2^{r+1} Ĥ^{r+1} F`), `DCstar` (DC*_r as in break-B2c), `card_le_of_DCstar`.
* **Part 3 (Step 3).** `NZfree` (the all-non-zero `m`-run problem), `DCstar_of_NZfree`.
* **Part 4 (Step 5).** `StepFourBound` (the output of break-B2c Step 4 / break-B7 Prop. E at one
  point), `step5`: the Step-4 inequality in the sub-box forces `κ Ĥ ≤ 2^m`.
* **Part 5.** `card_le_of_stepFour`: Theorem A (`#S ≤ 2^{r+1} Ĥ^{r+1} F`) given the Step-4 bound
  with constant `κ` and `κ Ĥ > 2^{r+1}`.

Not here: the proof of the Step-4 bound itself (break-B7's descent with `schmidt_rat_two_three`).
-/

namespace CollatzConjecture.Ledger.RunArcBound

open CollatzConjecture.Ledger.RunArcPieces Finset

/-! ## Part 1. Run start times and values from the chain -/

/-- `Q = 1^{a 0} m_1 1^{a 1} ⋯ m_r 1^{a r}` (built by appending at the end). -/
def Qword (a : ℕ → ℕ) (ms : ℕ → List Bool) : ℕ → List Bool
  | 0 => List.replicate (a 0) true
  | r + 1 => Qword a ms r ++ (ms (r + 1) ++ List.replicate (a (r + 1)) true)

/-- Start time of run `k`: `N 0 = 0`, `N (k+1) = N k + a k + ℓ (k+1)`. -/
def runStart (a ℓ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => runStart a ℓ k + a k + ℓ (k + 1)

theorem runStart_mono (a ℓ : ℕ → ℕ) : Monotone (runStart a ℓ) :=
  monotone_nat_of_le_succ fun k => by simp only [runStart]; omega

theorem length_Qword (a ℓ : ℕ → ℕ) (ms : ℕ → List Bool) (hℓ : ∀ i, (ms i).length = ℓ i)
    (r : ℕ) : (Qword a ms r).length = runStart a ℓ r + a r := by
  induction r with
  | zero => simp [Qword, runStart]
  | succ r ih =>
    simp only [Qword, List.length_append, List.length_replicate, ih, hℓ, runStart]; omega

/-- The chain relation of block `i + 1`:
`3^{a i + j} t_i = 2^{ℓ + a (i+1)} t_{i+1} − 2^ℓ + 3^j − c`. -/
def Rel (a : ℕ → ℕ) (ms : ℕ → List Bool) (t : ℕ → ℤ) (i : ℕ) : Prop :=
  3 ^ (a i + ones (ms (i + 1))) * t i =
    2 ^ ((ms (i + 1)).length + a (i + 1)) * t (i + 1) - 2 ^ (ms (i + 1)).length +
      3 ^ ones (ms (i + 1)) - cw (ms (i + 1))

/-- Middle of a block: from `3^a t − 1`, after `m`, the value is `2^b σ − 1`. -/
theorem block_mid (a : ℕ) (t : ℤ) (m : List Bool) (b : ℕ) (σ : ℤ)
    (h : 3 ^ (a + ones m) * t = 2 ^ (m.length + b) * σ - 2 ^ m.length + 3 ^ ones m - cw m) :
    T^[m.length] (3 ^ a * t - 1) = 2 ^ b * σ - 1 := by
  have hf := ((block_iff a t m b σ).2 h).1
  rw [follows_append] at hf
  have h1 := (follows_iff m (3 ^ a * t - 1) _).1 ⟨hf.1, rfl⟩
  have hp : (0 : ℤ) < 2 ^ m.length := by positivity
  have : (2 : ℤ) ^ m.length * T^[m.length] (3 ^ a * t - 1) = 2 ^ m.length * (2 ^ b * σ - 1) := by
    rw [pow_add, pow_add] at h; linear_combination h1 + h
  exact mul_left_cancel₀ hp.ne' this

/-- **Chain ⇒ orbit values (converse direction and values).** If `x = 2^{a 0} t 0 − 1` and the
chain relations hold for `i < r`, then `x` follows `Q`, the value at the start of run `k ≤ r` is
`2^{a k} t k − 1`, and `T^{|Q|} x = 3^{a r} t r − 1`. -/
theorem qword_of_chain (a ℓ : ℕ → ℕ) (ms : ℕ → List Bool) (hℓ : ∀ i, (ms i).length = ℓ i)
    (t : ℕ → ℤ) (x : ℤ) (hx : x = 2 ^ a 0 * t 0 - 1) (r : ℕ) (hrel : ∀ i < r, Rel a ms t i) :
    Follows (Qword a ms r) x ∧ T^[runStart a ℓ r + a r] x = 3 ^ a r * t r - 1 ∧
      ∀ k ≤ r, T^[runStart a ℓ k] x = 2 ^ a k * t k - 1 := by
  induction r with
  | zero =>
    subst hx
    refine ⟨(iterate_run (a 0) (t 0)).1, by simpa [runStart] using (iterate_run (a 0) (t 0)).2,
      fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    simp [runStart]
  | succ r ih =>
    obtain ⟨hF, hV, hK⟩ := ih (fun i hi => hrel i (by omega))
    have hR := hrel r (by omega)
    unfold Rel at hR
    have hlen := length_Qword a ℓ ms hℓ r
    have hmid : T^[runStart a ℓ (r + 1)] x = 2 ^ a (r + 1) * t (r + 1) - 1 := by
      rw [show runStart a ℓ (r + 1) = (ms (r + 1)).length + (runStart a ℓ r + a r) by
        simp only [runStart, hℓ]; omega, Function.iterate_add_apply, hV]
      exact block_mid _ _ _ _ _ hR
    refine ⟨?_, ?_, ?_⟩
    · simp only [Qword]
      rw [follows_append, hlen, hV]
      exact ⟨hF, ((block_iff _ _ _ _ _).2 hR).1⟩
    · rw [add_comm, Function.iterate_add_apply, hmid]; exact (iterate_run _ _).2
    · intro k hk
      rcases Nat.lt_or_ge k (r + 1) with h | h
      · exact hK k (by omega)
      · obtain rfl : k = r + 1 := by omega
        exact hmid

/-- **Orbit ⇒ chain.** If `x` follows `Q` then `x = 2^{a 0} t 0 − 1` with the chain relations. -/
theorem chain_of_qword (a ℓ : ℕ → ℕ) (ms : ℕ → List Bool) (hℓ : ∀ i, (ms i).length = ℓ i)
    (x : ℤ) (r : ℕ) (h : Follows (Qword a ms r) x) :
    ∃ t : ℕ → ℤ, x = 2 ^ a 0 * t 0 - 1 ∧ ∀ i < r, Rel a ms t i := by
  induction r with
  | zero =>
    obtain ⟨t0, ht0⟩ := (follows_run_iff (a 0) x).1 h
    exact ⟨fun _ => t0, ht0, fun i hi => absurd hi (by omega)⟩
  | succ r ih =>
    simp only [Qword] at h
    rw [follows_append] at h
    obtain ⟨t, hx, hrel⟩ := ih h.1
    have hV := (qword_of_chain a ℓ ms hℓ t x hx r hrel).2.1
    rw [length_Qword a ℓ ms hℓ r, hV] at h
    obtain ⟨σ, hσ⟩ := (follows_block_iff _ _ _ _).1 h.2
    refine ⟨Function.update t (r + 1) σ, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact hx
    · intro i hi
      unfold Rel
      rcases Nat.lt_or_ge i r with h' | h'
      · have := hrel i h'
        unfold Rel at this
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact this
      · obtain rfl : i = r := by omega
        rw [Function.update_of_ne (by omega), Function.update_self]
        exact hσ

/-- **Parametrisation of `Q` with arbitrary middle words.** -/
theorem follows_Qword_iff (a ℓ : ℕ → ℕ) (ms : ℕ → List Bool) (hℓ : ∀ i, (ms i).length = ℓ i)
    (x : ℤ) (r : ℕ) :
    Follows (Qword a ms r) x ↔ ∃ t : ℕ → ℤ, x = 2 ^ a 0 * t 0 - 1 ∧ ∀ i < r, Rel a ms t i :=
  ⟨chain_of_qword a ℓ ms hℓ x r, fun ⟨t, hx, hrel⟩ => (qword_of_chain a ℓ ms hℓ t x hx r hrel).1⟩

/-- **Glue for `frozen_suffix` (break-B2c Lemma 1, instantiated).** Two distinct integers `x ≠ x'`
following `Q` with (possibly different) middle words of the same lengths, with chains `t`, `t'`:
the frozen set `{k ≤ r : t k = t' k}` is `{k ≤ r : k₀ ≤ k}`, `1 ≤ k₀ ≤ r + 1`. -/
theorem frozen_suffix_Q (a ℓ : ℕ → ℕ) (ms ms' : ℕ → List Bool) (hℓ : ∀ i, (ms i).length = ℓ i)
    (hℓ' : ∀ i, (ms' i).length = ℓ i) (r : ℕ) (t t' : ℕ → ℤ) (x x' : ℤ)
    (hx : x = 2 ^ a 0 * t 0 - 1) (hrel : ∀ i < r, Rel a ms t i)
    (hx' : x' = 2 ^ a 0 * t' 0 - 1) (hrel' : ∀ i < r, Rel a ms' t' i) (hne : x ≠ x') :
    ∃ k₀, 1 ≤ k₀ ∧ k₀ ≤ r + 1 ∧ ∀ i ≤ r, (t i = t' i ↔ k₀ ≤ i) := by
  have hK := (qword_of_chain a ℓ ms hℓ t x hx r hrel).2.2
  have hK' := (qword_of_chain a ℓ ms' hℓ' t' x' hx' r hrel').2.2
  obtain ⟨k₀, h1, h2, h3⟩ := frozen_suffix (fun k => runStart a ℓ (min k r))
    (fun i j hij => runStart_mono a ℓ (min_le_min_right r hij)) (by simp [runStart])
    (fun k => a (min k r)) (fun k => t (min k r)) (fun k => t' (min k r))
    (fun k => hK _ (min_le_right _ _)) (fun k => hK' _ (min_le_right _ _)) hne r
  refine ⟨k₀, h1, h2, fun i hi => ?_⟩
  have := h3 i hi
  simp only [min_eq_left hi] at this
  exact this

/-- **The `y_i` identity (break-B2c conventions).** For two chains through middle words of the
same type, `y_{i+1} := 2^{e} δt_{i+1} − 3^{f} δt_i = c_{i+1} − c'_{i+1}`
(`e = ℓ_{i+1} + a_{i+1}`, `f = a_i + j_{i+1}`). -/
theorem y_identity (a : ℕ → ℕ) (ms ms' : ℕ → List Bool) (t t' : ℕ → ℤ) (i : ℕ)
    (hl : (ms (i + 1)).length = (ms' (i + 1)).length) (hj : ones (ms (i + 1)) = ones (ms' (i + 1)))
    (h : Rel a ms t i) (h' : Rel a ms' t' i) :
    2 ^ ((ms (i + 1)).length + a (i + 1)) * (t (i + 1) - t' (i + 1)) -
        3 ^ (a i + ones (ms (i + 1))) * (t i - t' i) = cw (ms (i + 1)) - cw (ms' (i + 1)) := by
  unfold Rel at h h'
  rw [← hl, ← hj] at h'
  linear_combination h' - h

/-! ## Part 2. Sub-box pigeonhole (break-B2c Step 2) -/

/-- The cell index of `u ∈ [0, N]` in `{0, …, N−1}`. -/
noncomputable def cellIdx (N : ℕ) (u : ℝ) : ℕ := min (N - 1) ⌊u⌋₊

theorem cellIdx_lt {N : ℕ} (hN : 1 ≤ N) (u : ℝ) : cellIdx N u < N := by
  unfold cellIdx; omega

theorem cellIdx_bounds {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ N) :
    (cellIdx N u : ℝ) ≤ u ∧ u ≤ cellIdx N u + 1 := by
  unfold cellIdx
  rcases le_total (N - 1) ⌊u⌋₊ with h | h
  · rw [min_eq_left h]
    refine ⟨le_trans (by exact_mod_cast h) (Nat.floor_le h0), ?_⟩
    have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN]; simp
    rw [this]; linarith
  · rw [min_eq_right h]
    exact ⟨Nat.floor_le h0, (Nat.lt_floor_add_one u).le⟩

/-- Two numbers of `[lo, lo + W]` in the same of `N` equal cells differ by at most `W / N`. -/
theorem cell_close {N : ℕ} (hN : 1 ≤ N) {lo W p q : ℝ} (hW : 0 ≤ W)
    (hp : lo ≤ p ∧ p ≤ lo + W) (hq : lo ≤ q ∧ q ≤ lo + W)
    (h : cellIdx N ((p - lo) * N / W) = cellIdx N ((q - lo) * N / W)) :
    |p - q| ≤ W / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rcases hW.eq_or_lt with hW0 | hWpos
  · subst hW0; simp at hp hq; rw [div_eq_zero_iff.mpr (Or.inl rfl)]
    rw [show p = q by linarith [hp.1, hp.2, hq.1, hq.2]]; simp
  · have bnd : ∀ v, lo ≤ v ∧ v ≤ lo + W → 0 ≤ (v - lo) * N / W ∧ (v - lo) * N / W ≤ N := by
      intro v hv
      refine ⟨div_nonneg (mul_nonneg (by linarith) hN'.le) hWpos.le, ?_⟩
      rw [div_le_iff₀ hWpos]; nlinarith
    obtain ⟨p0, p1⟩ := bnd p hp
    obtain ⟨q0, q1⟩ := bnd q hq
    obtain ⟨hp1, hp2⟩ := cellIdx_bounds hN p0 p1
    obtain ⟨hq1, hq2⟩ := cellIdx_bounds hN q0 q1
    rw [h] at hp1 hp2
    have hd : |(p - lo) * N / W - (q - lo) * N / W| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← sub_div, ← sub_mul, show p - lo - (q - lo) = p - q by ring, abs_div, abs_mul,
      abs_of_pos hWpos, abs_of_pos hN', div_le_iff₀ hWpos, one_mul] at hd
    rw [le_div_iff₀ hN']; linarith

/-- **Sub-box pigeonhole (break-B2c Step 2).** Points `p x ∈ ∏ [lo i, lo i + W i]`; if no two
distinct points satisfy `|p x i − p x' i| ≤ W i / L i` for all `i`, then
`#s ≤ ∏ ⌈L i⌉`. -/
theorem card_le_prod_ceil {α ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset α)
    (p : α → ι → ℝ) (lo W L : ι → ℝ) (hW : ∀ i, 0 ≤ W i) (hL : ∀ i, 0 < L i)
    (hbox : ∀ x ∈ s, ∀ i, lo i ≤ p x i ∧ p x i ≤ lo i + W i)
    (hsep : ∀ x ∈ s, ∀ x' ∈ s, x ≠ x' → ∃ i, W i / L i < |p x i - p x' i|) :
    s.card ≤ ∏ i, ⌈L i⌉₊ := by
  have hN : ∀ i, 1 ≤ ⌈L i⌉₊ := fun i => Nat.one_le_iff_ne_zero.mpr (by
    rw [ne_eq, Nat.ceil_eq_zero, not_le]; exact hL i)
  let cell : α → ι → ℕ := fun x i => cellIdx ⌈L i⌉₊ ((p x i - lo i) * ⌈L i⌉₊ / W i)
  have hmaps : ∀ x ∈ s, cell x ∈ Fintype.piFinset (fun i => range ⌈L i⌉₊) := by
    intro x _
    rw [Fintype.mem_piFinset]; intro i; rw [mem_range]; exact cellIdx_lt (hN i) _
  have hinj : Set.InjOn cell s := by
    intro x hx x' hx' hc
    by_contra hne
    obtain ⟨i, hi⟩ := hsep x hx x' hx' hne
    have := cell_close (hN i) (hW i) (hbox x hx i) (hbox x' hx' i) (congrFun hc i)
    have hle : W i / (⌈L i⌉₊ : ℝ) ≤ W i / L i :=
      div_le_div_of_nonneg_left (hW i) (hL i) (Nat.le_ceil _)
    linarith
  have := Finset.card_le_card_of_injOn cell hmaps hinj
  rwa [Fintype.card_piFinset, Finset.prod_congr rfl (fun i _ => card_range _)] at this

/-! ### The queue sub-box sides `L_k = Ĥ M_k / M_{k−1}` -/

theorem MQ_mono_succ (ρ : ℕ → ℝ) (k : ℕ) : MQ ρ k ≤ MQ ρ (k + 1) := le_max_left _ _

theorem MQ_telescope (ρ : ℕ → ℝ) (n : ℕ) :
    ∏ k ∈ Icc 1 n, MQ ρ k / MQ ρ (k - 1) = MQ ρ n := by
  induction n with
  | zero => simp [MQ]
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
    field_simp [(MQ_pos ρ n).ne']

/-- `L k = Ĥ · M_k / M_{k−1}`. -/
noncomputable def Lq (ρ : ℕ → ℝ) (Hh : ℝ) (k : ℕ) : ℝ := Hh * (MQ ρ k / MQ ρ (k - 1))

theorem one_le_ratio (ρ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) : 1 ≤ MQ ρ k / MQ ρ (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, le_div_iff₀ (MQ_pos ρ j), one_mul]; exact MQ_mono_succ ρ j

theorem one_le_Lq (ρ : ℕ → ℝ) {Hh : ℝ} (hH : 1 ≤ Hh) {k : ℕ} (hk : 1 ≤ k) : 1 ≤ Lq ρ Hh k := by
  unfold Lq; nlinarith [one_le_ratio ρ hk]

/-- **`∏ ⌈L_k⌉ ≤ 2^{r+1} Ĥ^{r+1} F`**, `F = M_{r+1} = max(1, π_1, …, π_{r+1})`. -/
theorem prod_ceil_Lq_le (ρ : ℕ → ℝ) {Hh : ℝ} (hH : 1 ≤ Hh) (n : ℕ) :
    ((∏ k ∈ Icc 1 n, ⌈Lq ρ Hh k⌉₊ : ℕ) : ℝ) ≤ 2 ^ n * Hh ^ n * MQ ρ n := by
  have h1 : ∀ k ∈ Icc 1 n, ((⌈Lq ρ Hh k⌉₊ : ℕ) : ℝ) ≤ 2 * Hh * (MQ ρ k / MQ ρ (k - 1)) := by
    intro k hk
    have hk1 := (mem_Icc.mp hk).1
    have hL := one_le_Lq ρ hH hk1
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Lq ρ Hh k)
    unfold Lq at this hL ⊢; linarith
  push_cast
  calc ∏ k ∈ Icc 1 n, ((⌈Lq ρ Hh k⌉₊ : ℕ) : ℝ)
      ≤ ∏ k ∈ Icc 1 n, (2 * Hh * (MQ ρ k / MQ ρ (k - 1))) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) h1
    _ = 2 ^ n * Hh ^ n * MQ ρ n := by
        rw [Finset.prod_mul_distrib, MQ_telescope, Finset.prod_const, Nat.card_Icc,
          Nat.add_sub_cancel, mul_pow]

/-! ### DC*_r (break-B2c §2) -/

/-- `ρ_i = R_i / 3^{f_i}` for `1 ≤ i ≤ r`, `ρ_{r+1} = D′`, and `1` elsewhere. -/
noncomputable def rhoQ (r : ℕ) (f : ℕ → ℕ) (R : ℕ → ℝ) (D' : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1 else if i ≤ r then R i / 3 ^ f i else if i = r + 1 then D' else 1

theorem rhoQ_pos {r : ℕ} {f : ℕ → ℕ} {R : ℕ → ℝ} {D' : ℝ} (hR : ∀ i, 0 < R i) (hD : 0 < D')
    (i : ℕ) : 0 < rhoQ r f R D' i := by
  unfold rhoQ
  split_ifs
  · exact one_pos
  · exact div_pos (hR i) (by positivity)
  · exact hD
  · exact one_pos

/-- `y_i(τ) = 2^{e_i} τ_i − 3^{f_i} τ_{i−1}` (`i ≥ 1`). -/
def yv (e f : ℕ → ℕ) (τ : ℕ → ℤ) (i : ℕ) : ℤ := 2 ^ e i * τ i - 3 ^ f i * τ (i - 1)

/-- A *real* vector (break-B2c §1): its zero set in `{0..r}` is a suffix `{k₀..r}`, `k₀ ≥ 1`. -/
def IsReal (r : ℕ) (τ : ℕ → ℤ) : Prop :=
  ∃ k₀, 1 ≤ k₀ ∧ k₀ ≤ r + 1 ∧ ∀ i ≤ r, (τ i = 0 ↔ k₀ ≤ i)

/-- **DC*_r(Ĥ)** (break-B2c §2): no real lattice vector lies in the queue sub-box
`|y_i| ≤ R_i / L_i` (`1 ≤ i ≤ r`), `|τ_r| ≤ D′ / L_{r+1}`, with `L_k = Ĥ M_k / M_{k−1}` for
`ρ = rhoQ r f R D'`. -/
def DCstar (r : ℕ) (e f : ℕ → ℕ) (R : ℕ → ℝ) (D' Hh : ℝ) : Prop :=
  ∀ τ : ℕ → ℤ, IsReal r τ →
    ¬ ((∀ i ∈ Icc 1 r, |((yv e f τ i : ℤ) : ℝ)| ≤ R i / Lq (rhoQ r f R D') Hh i) ∧
        |((τ r : ℤ) : ℝ)| ≤ D' / Lq (rhoQ r f R D') Hh (r + 1))

/-- The exponents of break-B2c: `e_i = ℓ_i + a_i`, `f_i = a_{i−1} + j_i`. -/
def eExp (a ℓ : ℕ → ℕ) (i : ℕ) : ℕ := ℓ i + a i
def fExp (a j : ℕ → ℕ) (i : ℕ) : ℕ := a (i - 1) + j i

/-- **Theorem A given DC*_r (break-B2c Step 2, PROVED).** Let `S` be a finite set of integers, each
following `Q = 1^{a_0} m_1 1^{a_1} ⋯ m_r 1^{a_r}` for some middle words `m_i` of type
`(ℓ_i, j_i)` with `c_{m_i} ∈ [lo_i, lo_i + R_i]`, and with `σ = t_r ∈ [σ₀, σ₀ + D′]`. If DC*_r(Ĥ)
holds, `Ĥ ≥ 1`, `R_i, D′ > 0`, then `#S ≤ ∏_{k=1}^{r+1} ⌈L_k⌉ ≤ 2^{r+1} Ĥ^{r+1} F`,
`F = max(1, ρ_1, ρ_1ρ_2, …, ρ_1⋯ρ_r D′)`. -/
theorem card_le_of_DCstar (r : ℕ) (a ℓ j : ℕ → ℕ) (R : ℕ → ℝ) (D' Hh : ℝ) (lo : ℕ → ℝ)
    (σ₀ : ℝ) (hR : ∀ i, 0 < R i) (hD : 0 < D') (hH : 1 ≤ Hh) (S : Finset ℤ)
    (hS : ∀ x ∈ S, ∃ ms : ℕ → List Bool, (∀ i, (ms i).length = ℓ i) ∧ (∀ i, ones (ms i) = j i) ∧
      ∃ t : ℕ → ℤ, x = 2 ^ a 0 * t 0 - 1 ∧ (∀ i < r, Rel a ms t i) ∧
        (∀ i ∈ Icc 1 r, lo i ≤ cw (ms i) ∧ (cw (ms i) : ℝ) ≤ lo i + R i) ∧
        σ₀ ≤ t r ∧ (t r : ℝ) ≤ σ₀ + D')
    (hDC : DCstar r (eExp a ℓ) (fExp a j) R D' Hh) :
    (S.card : ℝ) ≤ 2 ^ (r + 1) * Hh ^ (r + 1) * MQ (rhoQ r (fExp a j) R D') (r + 1) := by
  classical
  set ρ := rhoQ r (fExp a j) R D' with hρ
  choose! ms hml hmj t hx hrel hc hσ1 hσ2 using hS
  -- coordinates: i < r ↦ c_{i+1}, i = r ↦ σ
  let p : ℤ → Fin (r + 1) → ℝ := fun x i =>
    if (i : ℕ) < r then (cw (ms x ((i : ℕ) + 1)) : ℝ) else (t x r : ℝ)
  let loF : Fin (r + 1) → ℝ := fun i => if (i : ℕ) < r then lo ((i : ℕ) + 1) else σ₀
  let WF : Fin (r + 1) → ℝ := fun i => if (i : ℕ) < r then R ((i : ℕ) + 1) else D'
  let LF : Fin (r + 1) → ℝ := fun i => Lq ρ Hh ((i : ℕ) + 1)
  have hcard := card_le_prod_ceil S p loF WF LF
    (fun i => by simp only [WF]; split_ifs; exacts [(hR _).le, hD.le])
    (fun i => by linarith [one_le_Lq ρ hH (by omega : 1 ≤ (i : ℕ) + 1)])
    (by
      intro x hxS i
      simp only [p, loF, WF]
      split_ifs with hi
      · exact hc x hxS _ (mem_Icc.mpr ⟨by omega, by omega⟩)
      · exact ⟨hσ1 x hxS, hσ2 x hxS⟩)
    (by
      intro x hxS x' hx'S hne
      by_contra hall
      push Not at hall
      obtain ⟨k₀, hk1, hk2, hk3⟩ := frozen_suffix_Q a ℓ (ms x) (ms x') (hml x hxS) (hml x' hx'S)
        r (t x) (t x') x x' (hx x hxS) (hrel x hxS) (hx x' hx'S) (hrel x' hx'S) hne
      refine hDC (fun k => t x k - t x' k) ⟨k₀, hk1, hk2, fun i hi => ?_⟩ ⟨?_, ?_⟩
      · rw [sub_eq_zero]; exact hk3 i hi
      · intro i hi
        obtain ⟨hi1, hi2⟩ := mem_Icc.mp hi
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have hy := y_identity a (ms x) (ms x') (t x) (t x') k
          (by rw [hml x hxS, hml x' hx'S]) (by rw [hmj x hxS, hmj x' hx'S])
          (hrel x hxS k (by omega)) (hrel x' hx'S k (by omega))
        have hyv : yv (eExp a ℓ) (fExp a j) (fun k => t x k - t x' k) (k + 1) =
            cw (ms x (k + 1)) - cw (ms x' (k + 1)) := by
          rw [← hy]; simp only [yv, eExp, fExp, hml x hxS, hmj x hxS, Nat.add_sub_cancel]
        have := hall ⟨k, by omega⟩
        simp only [p, WF, LF, show k < r by omega, ite_true] at this
        rw [hyv]; push_cast; exact this
      · have := hall ⟨r, by omega⟩
        simp only [p, WF, LF, lt_irrefl, ite_false] at this
        push_cast; exact this)
  have hprod : ∏ i : Fin (r + 1), ⌈LF i⌉₊ = ∏ k ∈ Icc 1 (r + 1), ⌈Lq ρ Hh k⌉₊ := by
    rw [Fin.prod_univ_eq_prod_range (fun i => ⌈Lq ρ Hh (i + 1)⌉₊)]
    rw [show Icc 1 (r + 1) = (range (r + 1)).map ⟨(· + 1), add_left_injective 1⟩ by
      ext k; simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro h; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨b, hb, rfl⟩; omega, prod_map]
    rfl
  rw [hprod] at hcard
  calc (S.card : ℝ) ≤ ((∏ k ∈ Icc 1 (r + 1), ⌈Lq ρ Hh k⌉₊ : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := prod_ceil_Lq_le ρ hH (r + 1)

/-! ## Part 3. Reduction to all-non-zero prefixes (break-B2c Step 3) -/

/-- The `m`-run sub-box problem has no solution with `τ_0, …, τ_{m−1}` all non-zero:
`|y_i| ≤ R_i / L_i` (`1 ≤ i ≤ m − 1`) and `|τ_{m−1}| ≤ ρ_m / L_m`. -/
def NZfree (r : ℕ) (e f : ℕ → ℕ) (R : ℕ → ℝ) (D' Hh : ℝ) (m : ℕ) : Prop :=
  ∀ τ : ℕ → ℤ, (∀ i < m, τ i ≠ 0) →
    (∀ i ∈ Icc 1 (m - 1), |((yv e f τ i : ℤ) : ℝ)| ≤ R i / Lq (rhoQ r f R D') Hh i) →
    |((τ (m - 1) : ℤ) : ℝ)| ≤ rhoQ r f R D' m / Lq (rhoQ r f R D') Hh m → False

/-- **Step 3 (PROVED).** A real vector with zero set `{m..r}` gives a solution of the `m`-run
problem (`y_m = −3^{f_m} τ_{m−1}` when `m ≤ r`; `ρ_{r+1} = D′` when `m = r + 1`). So DC*_r
follows from `NZfree m` for all `1 ≤ m ≤ r + 1`. -/
theorem DCstar_of_NZfree (r : ℕ) (e f : ℕ → ℕ) (R : ℕ → ℝ) (D' Hh : ℝ) (hH : 1 ≤ Hh)
    (h : ∀ m ∈ Icc 1 (r + 1), NZfree r e f R D' Hh m) : DCstar r e f R D' Hh := by
  rintro τ ⟨m, hm1, hm2, hz⟩ ⟨hy, hσ⟩
  refine h m (mem_Icc.mpr ⟨hm1, hm2⟩) τ (fun i hi => fun h0 => ?_) (fun i hi => ?_) ?_
  · have := (hz i (by omega)).1 h0; omega
  · exact hy i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩)
  · rcases Nat.lt_or_ge r m with hlt | hle
    · obtain rfl : m = r + 1 := by omega
      simp only [Nat.add_sub_cancel]
      have : rhoQ r f R D' (r + 1) = D' := by simp [rhoQ]
      rw [this]; exact hσ
    · have hτm : τ m = 0 := (hz m hle).2 le_rfl
      have hym := hy m (mem_Icc.mpr ⟨hm1, hle⟩)
      have hyv : (yv e f τ m : ℝ) = -(3 ^ f m * τ (m - 1)) := by
        simp only [yv, hτm]; push_cast; ring
      rw [hyv, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 3 ^ f m)] at hym
      have hρm : rhoQ r f R D' m = R m / 3 ^ f m := by
        simp only [rhoQ, show m ≠ 0 by omega, hle, ite_false, ite_true]
      have hL : 0 < Lq (rhoQ r f R D') Hh m := by linarith [one_le_Lq (rhoQ r f R D') hH hm1]
      rw [hρm, div_div, mul_comm (3 ^ f m : ℝ), ← div_div, le_div_iff₀ (by positivity : (0:ℝ) < 3 ^ f m)]
      rw [mul_comm]; exact hym

/-! ## Part 4. Step 5 of break-B2c given the Step-4 product inequality

0-based indices: the forms `X_0, …, X_{m−1}` (break-B2c's `X_1..X_m`), `g_i = f_{i+1}` for
`i + 1 < m` and `g_{m−1} = 0` (break-B2c's `f_m := 0`), so `Phi m g i = Φ_{i+1}`;
`y'_i = y_{i+1}` for `i + 1 < m`, `y'_{m−1} = τ_{m−1}` (break-B2c's `y_m := τ_{m−1}`). -/

/-- `g_i = f_{i+1}` (`i + 1 < m`), `g_{m−1} = 0`. -/
def gExp (f : ℕ → ℕ) (m i : ℕ) : ℤ := if i + 1 < m then (f (i + 1) : ℤ) else 0

/-- `y'_i = y_{i+1}` (`i + 1 < m`), `y'_{m−1} = τ_{m−1}`. -/
def yPrime (e f : ℕ → ℕ) (τ : ℕ → ℤ) (m i : ℕ) : ℤ :=
  if i + 1 < m then yv e f τ (i + 1) else τ (m - 1)

/-- **The Step-4 output at one point `τ`** (break-B2c Step 4 / break-B7 Proposition E, with
`κ = c·‖X‖^{−ε}`): rational vectors `X_0, …, X_{m−1} ∈ ℚ^d` (the coordinate forms restricted to
the stopping subspace `T`, written in coordinates on `T`; break-B7's `λ_i`), none zero, with
`A = idxA`, `B = idxB` (lex-last / lex-first), such that
`κ · 3^{Σ_{b∈B} Φ_{b+1} − Σ_{a∈A} Φ_{a+2}} ≤ ∏_{a∈A} |y'_a|` (0-based: `Phi m g b`, `Phi m g (a+1)`). -/
def StepFourBound (e f : ℕ → ℕ) (m : ℕ) (κ : ℝ) (τ : ℕ → ℤ) : Prop :=
  ∃ d : ℕ, ∃ X : ℕ → (Fin d → ℚ), (∀ i < m, X i ≠ 0) ∧
    κ * (3 : ℝ) ^ (∑ b ∈ idxB (K := ℚ) X m, Phi m (gExp f m) b -
        ∑ a ∈ idxA (K := ℚ) X m, Phi m (gExp f m) (a + 1)) ≤
      ∏ a ∈ idxA (K := ℚ) X m, |((yPrime e f τ m a : ℤ) : ℝ)|

theorem zpow_sum' {a : ℝ} (ha : a ≠ 0) (s : Finset ℕ) (g : ℕ → ℤ) :
    a ^ (∑ i ∈ s, g i) = ∏ i ∈ s, a ^ g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, zpow_add₀ ha, ih]

theorem Phi_eq_add (m : ℕ) (g : ℕ → ℤ) {i : ℕ} (hi : i < m) :
    Phi m g i = g i + Phi m g (i + 1) := by
  unfold Phi
  rw [Finset.sum_eq_sum_Ico_succ_bot hi]

/-- **Step 5 (break-B2c, critic-333; PROVED).** If the Step-4 inequality holds with constant
`κ > 0` at a point `τ` of the `m`-run sub-box (`|y'_i| ≤ ρ_{i+1} 3^{g_i} / L_{i+1}`), and
`ρ_i ≥ 3^{−f_i}/2` for `i < m`, then `κ · Ĥ ≤ 2^m`. -/
theorem step5 (e f : ℕ → ℕ) (m : ℕ) (hm : 1 ≤ m) (ρ : ℕ → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hρlow : ∀ i, 1 ≤ i → i < m → 1 ≤ 2 * ρ i * 3 ^ f i) {Hh κ : ℝ} (hH : 1 ≤ Hh)
    (hκ : 0 < κ) (τ : ℕ → ℤ)
    (hbox : ∀ i < m, |((yPrime e f τ m i : ℤ) : ℝ)| ≤
      ρ (i + 1) * (3 : ℝ) ^ gExp f m i / Lq ρ Hh (i + 1))
    (h4 : StepFourBound e f m κ τ) : κ * Hh ≤ 2 ^ m := by
  classical
  obtain ⟨d, X, hX, hprod⟩ := h4
  set A := idxA (K := ℚ) X m
  set B := idxB (K := ℚ) X m
  set g := gExp f m
  have hg0 : ∀ j, 0 ≤ g j := fun j => by simp only [g, gExp]; split_ifs <;> positivity
  have hAsub : A ⊆ range m := Finset.filter_subset _ _
  have hlast : m - 1 ∈ A := last_mem_idxA X hm (hX _ (by omega))
  have hAcard : 1 ≤ A.card := Finset.card_pos.mpr ⟨_, hlast⟩
  -- exponents
  set G := ∑ b ∈ B, Phi m g b - ∑ a ∈ A, Phi m g a
  set sA := ∑ a ∈ A, g a
  set Gn := ∑ j ∈ (range m).filter (· ∉ A), g j
  have hGn : Gn ≤ G := gain_ge (K := ℚ) X m g hg0 hX
  have hE : ∑ b ∈ B, Phi m g b - ∑ a ∈ A, Phi m g (a + 1) = G + sA := by
    have : ∑ a ∈ A, Phi m g (a + 1) = ∑ a ∈ A, Phi m g a - sA := by
      rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Phi_eq_add m g (mem_range.mp (hAsub ha))]; ring
    rw [this]; ring
  rw [hE] at hprod
  -- positivity facts
  have hLpos : ∀ i, 0 < Lq ρ Hh (i + 1) := fun i => by linarith [one_le_Lq ρ hH (by omega : 1 ≤ i + 1)]
  have h3pos : ∀ z : ℤ, (0 : ℝ) < 3 ^ z := fun z => zpow_pos (by norm_num) z
  -- upper bound on the product over A
  have hup : ∏ a ∈ A, |((yPrime e f τ m a : ℤ) : ℝ)| ≤
      (∏ a ∈ A, ρ (a + 1)) * (∏ a ∈ A, (3 : ℝ) ^ g a) / ∏ a ∈ A, Lq ρ Hh (a + 1) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun a ha => hbox a (mem_range.mp (hAsub ha)))
  have h3A : ∏ a ∈ A, (3 : ℝ) ^ g a = 3 ^ sA := (zpow_sum' (by norm_num) _ _).symm
  rw [h3A] at hup
  -- queue side
  have hinj : Set.InjOn (· + 1 : ℕ → ℕ) (A : Set ℕ) := fun _ _ _ _ h => by simpa using h
  set A' := A.image (· + 1)
  have hA'sub : A' ⊆ Icc 1 m := by
    intro j hj
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
    have := mem_range.mp (hAsub ha); exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hq := queue_ratio_ge ρ hρ m A' hA'sub
  rw [prod_image hinj, prod_image hinj] at hq
  simp only [Nat.add_sub_cancel] at hq
  have hLprod : ∏ a ∈ A, Lq ρ Hh (a + 1) = Hh ^ A.card * ∏ a ∈ A, MQ ρ (a + 1) / MQ ρ a := by
    unfold Lq; rw [Finset.prod_mul_distrib, Finset.prod_const]; simp only [Nat.add_sub_cancel]
  -- complement
  have hcomp : Icc 1 m \ A' = ((range m).filter (· ∉ A)).image (· + 1) := by
    ext j
    simp only [A', mem_sdiff, mem_Icc, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨j - 1, ⟨by omega, fun ha => h3 ⟨j - 1, ha, by omega⟩⟩, by omega⟩
    · rintro ⟨k, ⟨hk, hkA⟩, rfl⟩
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rintro ⟨a, ha, hak⟩
      obtain rfl : a = k := by omega
      exact hkA ha
  have hinj2 : Set.InjOn (· + 1 : ℕ → ℕ) ↑((range m).filter (· ∉ A)) :=
    fun _ _ _ _ h => by simpa using h
  rw [hcomp, prod_image hinj2] at hq
  have hmin : ∀ k ∈ (range m).filter (· ∉ A), (1 / 2 : ℝ) * ((3 : ℝ) ^ g k)⁻¹ ≤ min 1 (ρ (k + 1)) := by
    intro k hk
    obtain ⟨hk1, hkA⟩ := mem_filter.mp hk
    have hk1 := mem_range.mp hk1
    have hkm : k + 1 < m := by
      by_contra hc; exact hkA (by rw [show k = m - 1 by omega]; exact hlast)
    have hgk : g k = (f (k + 1) : ℤ) := by simp only [g, gExp, hkm, ite_true]
    rw [hgk, zpow_natCast]
    have hl := hρlow (k + 1) (by omega) hkm
    have h3 : (0 : ℝ) < 3 ^ f (k + 1) := by positivity
    apply le_min
    · rw [← div_eq_mul_inv, div_le_one h3]
      nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := f (k + 1))]
    · rw [← div_eq_mul_inv, div_le_iff₀ h3]; linarith
  have hminprod : (1 / 2 : ℝ) ^ m * ((3 : ℝ) ^ Gn)⁻¹ ≤
      ∏ k ∈ (range m).filter (· ∉ A), min 1 (ρ (k + 1)) := by
    calc (1 / 2 : ℝ) ^ m * ((3 : ℝ) ^ Gn)⁻¹
        ≤ (1 / 2 : ℝ) ^ ((range m).filter (· ∉ A)).card * ((3 : ℝ) ^ Gn)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (h3pos Gn).le)
          apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
          exact (card_filter_le _ _).trans (card_range m).le
      _ = ∏ k ∈ (range m).filter (· ∉ A), (1 / 2 : ℝ) * ((3 : ℝ) ^ g k)⁻¹ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_inv_distrib,
            ← zpow_sum' (by norm_num)]
      _ ≤ _ := Finset.prod_le_prod₀ (fun k _ => by positivity) hmin
  -- assemble
  set P := ∏ a ∈ A, ρ (a + 1)
  set Qr := ∏ a ∈ A, MQ ρ (a + 1) / MQ ρ a
  set Pm := ∏ k ∈ (range m).filter (· ∉ A), min 1 (ρ (k + 1))
  have hP : 0 < P := Finset.prod_pos fun a _ => hρ _
  have hQ : 0 < Qr := Finset.prod_pos fun a _ => div_pos (MQ_pos ρ _) (MQ_pos ρ _)
  have hLA : 0 < ∏ a ∈ A, Lq ρ Hh (a + 1) := Finset.prod_pos fun a _ => hLpos a
  -- κ 3^G 3^sA ≤ P 3^sA / (Hh^|A| Qr)
  have h1 : κ * 3 ^ G * (Hh ^ A.card * Qr) ≤ P := by
    have := hprod.trans hup
    rw [hLprod] at this hLA
    rw [zpow_add₀ (by norm_num), le_div_iff₀ hLA] at this
    have h3s := h3pos sA
    nlinarith [mul_pos hκ (h3pos G)]
  -- Qr ≥ P · Pm ≥ P · 2^{-m} 3^{-Gn} ≥ P · 2^{-m} 3^{-G}
  have hGle : ((3 : ℝ) ^ G)⁻¹ ≤ ((3 : ℝ) ^ Gn)⁻¹ :=
    inv_anti₀ (h3pos Gn) (zpow_le_zpow_right₀ (by norm_num) hGn)
  have hQlow : P * ((1 / 2 : ℝ) ^ m * ((3 : ℝ) ^ G)⁻¹) ≤ Qr :=
    calc P * ((1 / 2 : ℝ) ^ m * ((3 : ℝ) ^ G)⁻¹) ≤ P * Pm := by
          apply mul_le_mul_of_nonneg_left _ hP.le
          exact (mul_le_mul_of_nonneg_left hGle (by positivity)).trans hminprod
      _ ≤ Qr := hq
  have hHA : Hh ≤ Hh ^ A.card := by
    calc Hh = Hh ^ 1 := (pow_one _).symm
      _ ≤ Hh ^ A.card := pow_le_pow_right₀ hH hAcard
  have h3G := h3pos G
  have key : κ * Hh * P * (1 / 2 : ℝ) ^ m ≤ P := by
    have e1 : κ * 3 ^ G * (Hh ^ A.card * (P * ((1 / 2 : ℝ) ^ m * ((3 : ℝ) ^ G)⁻¹))) =
        κ * Hh ^ A.card * P * (1 / 2 : ℝ) ^ m := by field_simp
    have e2 : κ * 3 ^ G * (Hh ^ A.card * (P * ((1 / 2 : ℝ) ^ m * ((3 : ℝ) ^ G)⁻¹))) ≤ P :=
      le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQlow (by positivity))
        (by positivity)) h1
    rw [e1] at e2
    refine le_trans ?_ e2
    have hc : 0 ≤ κ * (P * (1 / 2 : ℝ) ^ m) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hHA hc]
  have h4 : κ * Hh * (1 / 2 : ℝ) ^ m ≤ 1 := by
    rw [show κ * Hh * P * (1 / 2 : ℝ) ^ m = (κ * Hh * (1 / 2 : ℝ) ^ m) * P by ring] at key
    exact (mul_le_iff_le_one_left hP).mp key
  have h22 : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by rw [← mul_pow]; norm_num
  calc κ * Hh = κ * Hh * (1 / 2 : ℝ) ^ m * 2 ^ m := by rw [mul_assoc, h22, mul_one]
    _ ≤ 1 * 2 ^ m := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = 2 ^ m := one_mul _

/-! ## Part 5. Assembly: DC*_r and Theorem A from the Step-4 bound -/

/-- **The `m`-run problem is empty given the Step-4 bound** (Step 5 + the box), once
`κ Ĥ > 2^m`, `R_i ≥ 1/2`. -/
theorem NZfree_of_stepFour (r : ℕ) (e f : ℕ → ℕ) (R : ℕ → ℝ) (D' Hh κ : ℝ) (m : ℕ)
    (hm : m ∈ Icc 1 (r + 1)) (hR : ∀ i, 0 < R i) (hRlow : ∀ i ∈ Icc 1 r, 1 / 2 ≤ R i)
    (hD : 0 < D') (hH : 1 ≤ Hh) (hκ : 0 < κ) (hbig : 2 ^ m < κ * Hh)
    (h4 : ∀ τ : ℕ → ℤ, (∀ i < m, τ i ≠ 0) →
      (∀ i ∈ Icc 1 (m - 1), |((yv e f τ i : ℤ) : ℝ)| ≤ R i / Lq (rhoQ r f R D') Hh i) →
      |((τ (m - 1) : ℤ) : ℝ)| ≤ rhoQ r f R D' m / Lq (rhoQ r f R D') Hh m →
      StepFourBound e f m κ τ) :
    NZfree r e f R D' Hh m := by
  intro τ hnz hy hl
  obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
  set ρ := rhoQ r f R D' with hρdef
  have hρ : ∀ i, 0 < ρ i := rhoQ_pos hR hD
  have hρi : ∀ i, 1 ≤ i → i ≤ r → ρ i * 3 ^ f i = R i := by
    intro i hi1 hi2
    simp only [ρ, rhoQ, show i ≠ 0 by omega, hi2, ite_false, ite_true]
    field_simp
  have := step5 e f m hm1 ρ hρ
    (fun i hi1 hi2 => by
      rw [mul_assoc, hρi i hi1 (by omega)]; linarith [hRlow i (mem_Icc.mpr ⟨hi1, by omega⟩)])
    hH hκ τ
    (by
      intro i hi
      simp only [yPrime, gExp]
      split_ifs with h
      · rw [zpow_natCast, hρi (i + 1) (by omega) (by omega)]
        exact hy (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      · obtain rfl : i = m - 1 := by omega
        rw [zpow_zero, mul_one, show m - 1 + 1 = m by omega]
        exact hl)
    (h4 τ hnz hy hl)
  linarith

/-- **Theorem A from the Step-4 bound (break-B2c Steps 2, 3, 5; PROVED given `h4`).**
Same setting as `card_le_of_DCstar`; if every all-non-zero `m`-run sub-box point `τ`
(`1 ≤ m ≤ r + 1`) satisfies the Step-4 inequality with constant `κ` (break-B7 Proposition E gives
`κ = c(m,t) ‖X‖^{−1/(t+1)}`), `R_i ≥ 1/2` and `κ Ĥ > 2^{r+1}`, then
`#S ≤ 2^{r+1} Ĥ^{r+1} F`. -/
theorem card_le_of_stepFour (r : ℕ) (a ℓ j : ℕ → ℕ) (R : ℕ → ℝ) (D' Hh κ : ℝ) (lo : ℕ → ℝ)
    (σ₀ : ℝ) (hR : ∀ i, 0 < R i) (hRlow : ∀ i ∈ Icc 1 r, 1 / 2 ≤ R i) (hD : 0 < D')
    (hH : 1 ≤ Hh) (hκ : 0 < κ) (hbig : 2 ^ (r + 1) < κ * Hh) (S : Finset ℤ)
    (hS : ∀ x ∈ S, ∃ ms : ℕ → List Bool, (∀ i, (ms i).length = ℓ i) ∧ (∀ i, ones (ms i) = j i) ∧
      ∃ t : ℕ → ℤ, x = 2 ^ a 0 * t 0 - 1 ∧ (∀ i < r, Rel a ms t i) ∧
        (∀ i ∈ Icc 1 r, lo i ≤ cw (ms i) ∧ (cw (ms i) : ℝ) ≤ lo i + R i) ∧
        σ₀ ≤ t r ∧ (t r : ℝ) ≤ σ₀ + D')
    (h4 : ∀ m ∈ Icc 1 (r + 1), ∀ τ : ℕ → ℤ, (∀ i < m, τ i ≠ 0) →
      (∀ i ∈ Icc 1 (m - 1), |((yv (eExp a ℓ) (fExp a j) τ i : ℤ) : ℝ)| ≤
        R i / Lq (rhoQ r (fExp a j) R D') Hh i) →
      |((τ (m - 1) : ℤ) : ℝ)| ≤ rhoQ r (fExp a j) R D' m / Lq (rhoQ r (fExp a j) R D') Hh m →
      StepFourBound (eExp a ℓ) (fExp a j) m κ τ) :
    (S.card : ℝ) ≤ 2 ^ (r + 1) * Hh ^ (r + 1) * MQ (rhoQ r (fExp a j) R D') (r + 1) :=
  card_le_of_DCstar r a ℓ j R D' Hh lo σ₀ hR hD hH S hS
    (DCstar_of_NZfree r _ _ R D' Hh hH fun m hm =>
      NZfree_of_stepFour r _ _ R D' Hh κ m hm hR hRlow hD hH hκ
        (lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (mem_Icc.mp hm).2) hbig) (h4 m hm))

end CollatzConjecture.Ledger.RunArcBound
