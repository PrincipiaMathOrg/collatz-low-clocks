import Mathlib
import Collatz.Community.Ledger.RunEquation

/-!
# Bound (a) of the cycle-word note n-85abf5fd83: one run gives `P ≤ (2L+1)·2^{-L}`

Setting (lo-perword §3.2, critic-17 §4). For a word with values `N_0, …, N_{K-1}` let
`P = μ{c ∈ {-1,0,1}^K : c·N = 0}` with `μ = (¼, ½, ¼)^K` (the zero vector included). If positions
`a, …, a+L-1` form a run (`2 N_{i+1} = 3 N_i + D` inside, `N_a + D = 2^L W`, `W ≠ 0`), then the run
equation (`RunEquation.run_eq`) gives
`c·N = 2 W q_L(b) − D σ(b) + (terms outside the run)`, with `b` the block of `c` on the run,
`q_L = RunEquation.runQ` and `σ(b) = Σ b_i`.

Proof of (a), discrete form. Fix `c` outside the run. Each of the `2L+1` values of `σ(b) ∈ [-L, L]`
fixes `q_L(b)` (as `W ≠ 0`), hence `b` (`RunEquation.runQ_injective`). So each fibre has at most
`2L+1` solutions (`fiber_card`, `block_count`), each of `μ`-mass at most `2^{-L}` times the outer
mass; summing the outer masses gives `1`.

* `count_core`: the abstract counting lemma (any finite family of ternary blocks, determined by
  their run block, all solving `2 W q_L(b) − D σ(b) = R`, has at most `2L+1` members).
* `block_count`: `#{b ∈ {-1,0,1}^L : 2 W q_L(b) − D σ(b) = R} ≤ 2L+1` (`W ≠ 0`).
* `fiber_card`: for any `F c = 2 W q_L(c∘pos) − D σ(c∘pos) + G c` with `G` blind to the run, the
  solutions of `F c = 0` with prescribed values off the run number at most `2L+1`.
* `bound_a`: the measure form, `Σ_{c ∈ {-1,0,1}^K, F c = 0} μ(c) ≤ (2L+1)/2^L`.
* `bound_a_cycle`: the same for `F c = Σ_j c_j N_j` and a non-wrapping run `[a, a+L) ⊆ [0, K)` with
  `N_a + D = 2^L W`, `W ≠ 0`; `bound_a_cycle_odd`: the hypotheses of `RunEquation.run_floor`
  (`D`, `N_{a+L-1}` odd, `4 ∣ 3 N_{a+L-1} + D`) suffice. For a cycle, rotate so that the run does
  not wrap (the statement only uses the window `[0, K)` of an ℕ-indexed sequence).
-/

namespace CollatzConjecture.Ceiling.RunWordCount

open Finset CollatzConjecture.Ceiling.RunEquation

/-- The ternary alphabet `{-1, 0, 1}`. -/
def tern : Finset ℤ := {-1, 0, 1}

/-- One-coordinate weight of `μ = (¼, ½, ¼)`. -/
def wt (t : ℤ) : ℚ := if t = 0 then 1 / 2 else 1 / 4

/-- `μ(c) = ∏_j wt(c_j)`. -/
def mu {K : ℕ} (c : Fin K → ℤ) : ℚ := ∏ j, wt (c j)

lemma abs_le_one_of_mem_tern {t : ℤ} (ht : t ∈ tern) : |t| ≤ 1 := by
  simp only [tern, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

lemma wt_nonneg (t : ℤ) : 0 ≤ wt t := by unfold wt; split_ifs <;> norm_num

lemma wt_le_half (t : ℤ) : wt t ≤ 1 / 2 := by unfold wt; split_ifs <;> norm_num

lemma sum_tern_wt : ∑ t ∈ tern, wt t = 1 := by
  simp [tern, wt]; norm_num

lemma sum_tern_ind : ∑ t ∈ tern, (if t = 0 then (1 : ℚ) else 0) = 1 := by
  simp [tern]

/-- The abstract count behind (a): blocks determined by their run part, all solving
`2 W q_L(b) − D σ(b) = R`, number at most `2L+1`. -/
theorem count_core {α : Type*} (L : ℕ) (W D R : ℤ) (hW : W ≠ 0) (s : Finset α)
    (blk : α → ℕ → ℤ) (hs : ∀ x ∈ s, ∀ i, i < L → |blk x i| ≤ 1)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, (∀ i, i < L → blk x i = blk y i) → x = y)
    (hR : ∀ x ∈ s, 2 * W * runQ L (blk x) - D * ∑ i ∈ range L, blk x i = R) :
    s.card ≤ 2 * L + 1 := by
  have hmaps : ∀ x ∈ s, (∑ i ∈ range L, blk x i) ∈ Icc (-(L : ℤ)) L := by
    intro x hx
    have hb : ∀ i ∈ range L, -1 ≤ blk x i ∧ blk x i ≤ 1 := fun i hi =>
      abs_le.mp (hs x hx i (mem_range.mp hi))
    have h1 : ∑ i ∈ range L, blk x i ≤ ∑ i ∈ range L, (1 : ℤ) :=
      sum_le_sum fun i hi => (hb i hi).2
    have h2 : ∑ i ∈ range L, (-1 : ℤ) ≤ ∑ i ∈ range L, blk x i :=
      sum_le_sum fun i hi => (hb i hi).1
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one, mul_neg] at h1 h2
    exact mem_Icc.mpr ⟨h2, h1⟩
  have hinjOn : Set.InjOn (fun x => ∑ i ∈ range L, blk x i) s := by
    intro x hx y hy hxy
    simp only at hxy
    have hq : 2 * W * runQ L (blk x) = 2 * W * runQ L (blk y) := by
      have := (hR x hx).trans (hR y hy).symm
      rw [hxy] at this; linarith
    have hq' := mul_left_cancel₀ (mul_ne_zero two_ne_zero hW) hq
    exact hinj x hx y hy (runQ_injective L _ _ (hs x hx) (hs y hy) hq')
  have := card_le_card_of_injOn _ hmaps hinjOn
  rw [Int.card_Icc] at this
  omega

/-- Counting form of (a) on a single block: `#{b ∈ {-1,0,1}^L : 2 W q_L(b) − D σ(b) = R} ≤ 2L+1`,
for `W ≠ 0` and any `D, R`. -/
theorem block_count (L : ℕ) (W D R : ℤ) (hW : W ≠ 0) :
    ((Fintype.piFinset fun _ : Fin L => tern).filter (fun b =>
      2 * W * runQ L (fun i => if h : i < L then b ⟨i, h⟩ else 0)
        - D * ∑ i ∈ range L, (if h : i < L then b ⟨i, h⟩ else 0) = R)).card ≤ 2 * L + 1 := by
  apply count_core L W D R hW _ (fun b i => if h : i < L then b ⟨i, h⟩ else 0)
  · intro b hb i hi
    rw [mem_filter, Fintype.mem_piFinset] at hb
    simpa [hi] using abs_le_one_of_mem_tern (hb.1 ⟨i, hi⟩)
  · intro b _ b' _ h
    funext j
    simpa [j.isLt] using h j j.isLt
  · intro b hb; exact (mem_filter.mp hb).2

section Run

variable {K L : ℕ} (pos : ℕ → Fin K)

/-- The run positions `S = pos '' [0, L)`. -/
def runSet (L : ℕ) : Finset (Fin K) := (range L).image pos

lemma mem_runSet {j : Fin K} : j ∈ runSet pos L ↔ ∃ i, i < L ∧ pos i = j := by
  simp [runSet]

/-- Erase the run: `z(c)_j = 0` on the run, `c_j` off it. -/
def zr (L : ℕ) (c : Fin K → ℤ) : Fin K → ℤ := fun j => if j ∈ runSet pos L then 0 else c j

/-- Counting form of (a): with the values off the run prescribed (`zr c = r`), the solutions of
`F c = 0` in `{-1,0,1}^K` number at most `2L+1`. -/
theorem fiber_card (W D : ℤ) (hW : W ≠ 0) (F G : (Fin K → ℤ) → ℤ)
    (hG : ∀ c c' : Fin K → ℤ, (∀ j, j ∉ runSet pos L → c j = c' j) → G c = G c')
    (hF : ∀ c, F c = 2 * W * runQ L (fun i => c (pos i))
      - D * ∑ i ∈ range L, c (pos i) + G c) (r : Fin K → ℤ) :
    (((Fintype.piFinset fun _ : Fin K => tern).filter (fun c => F c = 0)).filter
      (fun c => zr pos L c = r)).card ≤ 2 * L + 1 := by
  apply count_core L W D (-G r) hW _ (fun c i => c (pos i))
  · intro c hc i _
    rw [mem_filter, mem_filter, Fintype.mem_piFinset] at hc
    exact abs_le_one_of_mem_tern (hc.1.1 _)
  · intro c hc c' hc' h
    rw [mem_filter] at hc hc'
    funext j
    by_cases hj : j ∈ runSet pos L
    · obtain ⟨i, hi, rfl⟩ := (mem_runSet pos).mp hj
      exact h i hi
    · have h1 := congrFun hc.2 j
      have h2 := congrFun hc'.2 j
      simp only [zr, hj, ite_false] at h1 h2
      rw [h1, h2]
  · intro c hc
    rw [mem_filter, mem_filter] at hc
    have hGr : G c = G r := hG c r fun j hj => by
      have := congrFun hc.2 j
      simpa [zr, hj] using this
    have := hc.1.2
    rw [hF, hGr] at this
    linarith

/-- **Bound (a), measure form.** If `F c = 2 W q_L(c∘pos) − D σ(c∘pos) + G c` with `W ≠ 0`, `pos`
injective on `[0, L)` and `G` blind to the run, then
`μ{c ∈ {-1,0,1}^K : F c = 0} ≤ (2L+1)·2^{-L}`. -/
theorem bound_a (hpos : Set.InjOn pos (Set.Iio L)) (W D : ℤ) (hW : W ≠ 0)
    (F G : (Fin K → ℤ) → ℤ)
    (hG : ∀ c c' : Fin K → ℤ, (∀ j, j ∉ runSet pos L → c j = c' j) → G c = G c')
    (hF : ∀ c, F c = 2 * W * runQ L (fun i => c (pos i))
      - D * ∑ i ∈ range L, c (pos i) + G c) :
    ∑ c ∈ (Fintype.piFinset fun _ : Fin K => tern).filter (fun c => F c = 0), mu c
      ≤ (2 * L + 1) / 2 ^ L := by
  classical
  set S := runSet pos L with hSdef
  set A := (Fintype.piFinset fun _ : Fin K => tern).filter (fun c => F c = 0)
  have hcardS : S.card = L := by
    rw [hSdef, runSet, card_image_of_injOn, card_range]
    intro x hx y hy hxy
    exact hpos (by simpa using hx) (by simpa using hy) hxy
  -- outer weight
  let g : (Fin K → ℤ) → ℚ := fun r =>
    ∏ j, if j ∈ S then (if r j = 0 then (1 : ℚ) else 0) else wt (r j)
  have hg0 : ∀ r, 0 ≤ g r := fun r =>
    prod_nonneg fun j _ => by split_ifs <;> first | exact wt_nonneg _ | norm_num
  have hgsum : ∑ r ∈ Fintype.piFinset (fun _ : Fin K => tern), g r = 1 := by
    rw [← Finset.prod_univ_sum (t := fun _ => tern)
      (f := fun j t => if j ∈ S then (if t = 0 then (1 : ℚ) else 0) else wt t)]
    refine prod_eq_one fun j _ => ?_
    split_ifs
    · exact sum_tern_ind
    · exact sum_tern_wt
  -- step 1: μ c ≤ 2^{-L} g(z c)
  have hstep1 : ∀ c, mu c ≤ (1 / 2) ^ L * g (zr pos L c) := by
    intro c
    have hfac : ∀ j, (if j ∈ S then (1 / 2 : ℚ) else wt (c j))
        = (if j ∈ S then (1 / 2 : ℚ) else 1) *
          (if j ∈ S then (if zr pos L c j = 0 then (1 : ℚ) else 0) else wt (zr pos L c j)) := by
      intro j
      by_cases hj : j ∈ S
      · simp [hj, zr, ← hSdef]
      · simp [hj, zr, ← hSdef]
    calc mu c = ∏ j, wt (c j) := rfl
      _ ≤ ∏ j, (if j ∈ S then (1 / 2 : ℚ) else wt (c j)) := by
        refine Finset.prod_le_prod₀ (fun j _ => wt_nonneg _) fun j _ => ?_
        split_ifs <;> first | exact wt_le_half _ | exact le_rfl
      _ = (∏ j, (if j ∈ S then (1 / 2 : ℚ) else 1)) * g (zr pos L c) := by
        rw [prod_congr rfl fun j _ => hfac j, prod_mul_distrib]
      _ = (1 / 2) ^ L * g (zr pos L c) := by
        rw [prod_ite_mem, univ_inter, prod_const, hcardS]
  -- step 2: fibre decomposition
  have himg : A.image (zr pos L) ⊆ Fintype.piFinset (fun _ : Fin K => tern) := by
    intro r hr
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hr
    rw [Fintype.mem_piFinset]
    intro j
    have := (Fintype.mem_piFinset.mp (mem_filter.mp hc).1) j
    unfold zr
    split_ifs
    · simp [tern]
    · exact this
  calc ∑ c ∈ A, mu c ≤ ∑ c ∈ A, (1 / 2) ^ L * g (zr pos L c) := sum_le_sum fun c _ => hstep1 c
    _ = (1 / 2) ^ L * ∑ c ∈ A, g (zr pos L c) := by rw [mul_sum]
    _ = (1 / 2) ^ L * ∑ r ∈ A.image (zr pos L),
          ((A.filter fun c => zr pos L c = r).card : ℚ) * g r := by
        rw [sum_comp]; simp [nsmul_eq_mul]
    _ ≤ (1 / 2) ^ L * ∑ r ∈ A.image (zr pos L), ((2 * L + 1 : ℕ) : ℚ) * g r := by
        gcongr with r _
        · exact hg0 r
        · exact_mod_cast fiber_card pos W D hW F G hG hF r
    _ ≤ (1 / 2) ^ L * ∑ r ∈ Fintype.piFinset (fun _ : Fin K => tern), ((2 * L + 1 : ℕ) : ℚ) * g r := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg himg fun r _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (hg0 r)) (by positivity)
    _ = (2 * L + 1) / 2 ^ L := by
        rw [← mul_sum, hgsum, mul_one, div_eq_mul_inv, mul_comm]; simp only [one_mul, inv_pow]; push_cast; ring

end Run

/-- **Bound (a) for a cycle word.** `N : ℕ → ℤ` on the window `[0, K)`, a run `[a, a+L) ⊆ [0, K)`
with `2 N_{a+i+1} = 3 N_{a+i} + D` for `i + 1 < L` and `N_a + D = 2^L W`, `W ≠ 0`. Then
`P = μ{c ∈ {-1,0,1}^K : Σ_j c_j N_j = 0} ≤ (2L+1)·2^{-L}`. -/
theorem bound_a_cycle (K : ℕ) (N : ℕ → ℤ) (D W : ℤ) (a L : ℕ) (hK : 0 < K) (haL : a + L ≤ K)
    (hrun : ∀ i, i + 1 < L → 2 * N (a + i + 1) = 3 * N (a + i) + D)
    (hWdef : N a + D = 2 ^ L * W) (hW : W ≠ 0) :
    ∑ c ∈ (Fintype.piFinset fun _ : Fin K => tern).filter
        (fun c => ∑ j : Fin K, c j * N j = 0), mu c ≤ (2 * L + 1) / 2 ^ L := by
  classical
  let pos : ℕ → Fin K := fun i => ⟨(a + i) % K, Nat.mod_lt _ hK⟩
  have hposv : ∀ i, i < L → ((pos i : Fin K) : ℕ) = a + i := fun i hi =>
    Nat.mod_eq_of_lt (by omega)
  have hpos : Set.InjOn pos (Set.Iio L) := by
    intro x hx y hy hxy
    have := congrArg Fin.val hxy
    rw [hposv x hx, hposv y hy] at this
    omega
  refine bound_a pos hpos W D hW _
    (fun c => ∑ j ∈ univ.filter (fun j => j ∉ runSet pos L), c j * N j) ?_ ?_
  · intro c c' h
    exact sum_congr rfl fun j hj => by rw [h j (mem_filter.mp hj).2]
  · intro c
    rw [← sum_filter_add_sum_filter_not univ (fun j => j ∈ runSet pos L)]
    congr 1
    have hfilt : univ.filter (fun j => j ∈ runSet pos L) = runSet pos L := by ext; simp
    rw [hfilt, runSet, sum_image (fun x hx y hy hxy =>
      hpos (by simpa using hx) (by simpa using hy) hxy)]
    have := run_eq (fun i => N (a + i)) D W L
      (fun i hi => by simpa [Nat.add_assoc] using hrun i hi) (by simpa using hWdef)
      (fun i => c (pos i))
    rw [← this]
    refine sum_congr rfl fun i hi => ?_
    simp only [hposv i (mem_range.mp hi)]

/-- Bound (a) with the run-floor hypotheses of `RunEquation.run_floor`: `D` odd, `N_{a+L-1}` odd and
`4 ∣ 3 N_{a+L-1} + D` (the run closes with an exponent `e ≥ 2`). Then `W` exists, is odd, and
`P ≤ (2L+1)·2^{-L}`. -/
theorem bound_a_cycle_odd (K : ℕ) (N : ℕ → ℤ) (D : ℤ) (a L : ℕ) (hL : 0 < L) (haL : a + L ≤ K)
    (hrun : ∀ i, i + 1 < L → 2 * N (a + i + 1) = 3 * N (a + i) + D)
    (hD : Odd D) (hN : Odd (N (a + (L - 1)))) (h4 : (4 : ℤ) ∣ 3 * N (a + (L - 1)) + D) :
    ∑ c ∈ (Fintype.piFinset fun _ : Fin K => tern).filter
        (fun c => ∑ j : Fin K, c j * N j = 0), mu c ≤ (2 * L + 1) / 2 ^ L := by
  obtain ⟨W, hWo, hWdef⟩ := run_floor (fun i => N (a + i)) D L hL
    (fun i hi => by simpa [Nat.add_assoc] using hrun i hi) hD hN h4
  exact bound_a_cycle K N D W a L (by omega) haL hrun (by simpa using hWdef)
    (fun h => by rw [h] at hWo; exact absurd hWo (by decide))

end CollatzConjecture.Ceiling.RunWordCount
