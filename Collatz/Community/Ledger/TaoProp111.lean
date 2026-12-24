import Mathlib
import Collatz.Community.Ledger.TaoFineScaleTransfer
import Collatz.Community.Ledger.TaoFirstPassage
import Collatz.Community.Ledger.TaoLemma53

/-! # Towards Tao's Prop 5.2: the first passage location through a fixed number of steps back (L7)

`T_x(N) = n` is `passes x n N`; `pass x N` is Tao's `Pass_x(N)` (with value `1` if `T_x(N) = ∞`).
`good lam l`: every prefix of `l` of length `k` has weight within `lam` of `2k`, Tao's `A^(n)`.

* `dev_le`: `good` fails with small `Geom(2)` mass (Chernoff and a union bound).
* `passage_approx`: the logarithmic mass of `{Pass_x(N) ∈ E}` equals
  `Σ_{n ∈ I_y} mass{Syr^(n-m0) N ∈ E', good}` up to the mass of `N` that are not good and
  `8 lam + 20` for the two ends of the window. `E'` does not depend on `y`.

This is about logarithmically most `N`; it says nothing about exceptional orbits. -/

namespace CollatzConjecture.TaoTransfer
open Erdos1135.Tao Classical

/-! ### First passage -/

/-- `T_x(N) = n`. -/
def passes (x : ℝ) (n N : ℕ) : Prop :=
  ((syracuse^[n]) N : ℝ) ≤ x ∧ ∀ k < n, x < ((syracuse^[k]) N : ℝ)

/-- Tao's `Pass_x(N)`. -/
noncomputable def pass (x : ℝ) (N : ℕ) : ℕ :=
  if h : ∃ n, ((syracuse^[n]) N : ℝ) ≤ x then (syracuse^[Nat.find h]) N else 1

lemma passes_unique {x : ℝ} {n m N : ℕ} (h : passes x n N) (h' : passes x m N) : n = m := by
  rcases lt_trichotomy n m with c | c | c
  · exact absurd h.1 (not_le.mpr (h'.2 n c))
  · exact c
  · exact absurd h'.1 (not_le.mpr (h.2 m c))

lemma exists_passes {x : ℝ} {k N : ℕ} (h : ((syracuse^[k]) N : ℝ) ≤ x) :
    ∃ n ≤ k, passes x n N := by
  have hex : ∃ n, ((syracuse^[n]) N : ℝ) ≤ x := ⟨k, h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex,
    fun j hj => not_le.mp (Nat.find_min hex hj)⟩

lemma pass_eq {x : ℝ} {n N : ℕ} (h : passes x n N) : pass x N = (syracuse^[n]) N := by
  have hex : ∃ n, ((syracuse^[n]) N : ℝ) ≤ x := ⟨n, h.1⟩
  have : passes x (Nat.find hex) N :=
    ⟨Nat.find_spec hex, fun j hj => not_le.mp (Nat.find_min hex hj)⟩
  rw [pass, dif_pos hex, passes_unique this h]

lemma iter_odd {N : ℕ} (hN : Odd N) : ∀ k, Odd ((syracuse^[k]) N) := by
  intro k
  cases k with
  | zero => exact hN
  | succ k => rw [Function.iterate_succ_apply']; exact syracuse_odd _

/-! ### Good valuation lists -/

/-- Tao's `A^(n)`: all prefix weights are within `lam` of their mean. -/
def good (lam : ℕ) (l : List ℕ+) : Prop := ∀ k ≤ l.length,
  taoTupleWeight (l.take k) ≤ 2 * k + lam ∧ 2 * k ≤ taoTupleWeight (l.take k) + lam

lemma vl_len {N : ℕ} (hN : Odd N) (n : ℕ) : (vl n N).length = n := by
  rw [vl, dif_pos hN]; exact vl_length n N hN

lemma vl_take {N : ℕ} (hN : Odd N) {k n : ℕ} (h : k ≤ n) : (vl n N).take k = vl k N := by
  induction n, h using Nat.le_induction with
  | base => exact List.take_of_length_le (vl_len hN k).le
  | succ n hkn ih =>
    obtain ⟨a, ha, -⟩ := vl_succ n N hN
    rw [ha, List.take_append_of_le_length (by rw [vl_len hN]; exact hkn), ih]

lemma good_mono {lam N : ℕ} (hN : Odd N) {k n : ℕ} (h : k ≤ n) (g : good lam (vl n N)) :
    good lam (vl k N) := by
  intro j hj
  rw [vl_len hN] at hj
  have := g j (by rw [vl_len hN]; omega)
  rw [vl_take hN (hj.trans h)] at this
  rwa [vl_take hN hj]

lemma good_weight {lam N : ℕ} (hN : Odd N) {k : ℕ} (g : good lam (vl k N)) :
    taoTupleWeight (vl k N) ≤ 2 * k + lam ∧ 2 * k ≤ taoTupleWeight (vl k N) + lam := by
  have := g k (vl_len hN k).ge
  rwa [vl_take hN le_rfl] at this

/-! ### Size of the iterates of a good number -/

lemma theta_bounds : 1 / 4 ≤ Real.log (4 / 3) ∧ Real.log (4 / 3) ≤ 1 / 3 := by
  constructor
  · have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    norm_num at this ⊢; linarith
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    linarith

lemma log_three : Real.log 3 = 2 * Real.log 2 - Real.log (4 / 3) := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

lemma log_lower {lam N k : ℕ} (hN : Odd N) (g : good lam (vl k N)) :
    Real.log N - k * Real.log (4 / 3) - lam * Real.log 2 ≤ Real.log ((syracuse^[k]) N) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN.pos
  have hSp : (0 : ℝ) < ((syracuse^[k]) N : ℝ) := by exact_mod_cast (iter_odd hN k).pos
  have h := Real.log_le_log (by positivity) (iterate_bounds k N hN).1
  rw [Real.log_mul (by positivity) hNp.ne', Real.log_mul (by positivity) hSp.ne', Real.log_pow,
    Real.log_pow, log_three] at h
  have hw : (taoTupleWeight (vl k N) : ℝ) ≤ 2 * k + lam := by exact_mod_cast (good_weight hN g).1
  have := mul_le_mul_of_nonneg_right hw (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  linarith

lemma log_upper {lam N k : ℕ} (hN : Odd N) (g : good lam (vl k N))
    (hS : 2 * (3 : ℝ) ^ k ≤ ((syracuse^[k]) N : ℝ)) :
    Real.log ((syracuse^[k]) N) ≤ Real.log N - k * Real.log (4 / 3) + (lam + 1) * Real.log 2 := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN.pos
  have hSp : (0 : ℝ) < ((syracuse^[k]) N : ℝ) := by exact_mod_cast (iter_odd hN k).pos
  set w := taoTupleWeight (vl k N)
  have h1 : (2 : ℝ) ^ w * ((syracuse^[k]) N : ℝ) ≤ 2 * (3 ^ k * N) := by
    have a := (iterate_bounds k N hN).2
    have b := mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ 2 ^ w by positivity)
    linarith
  have h := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) hSp.ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) hNp.ne', Real.log_pow, Real.log_pow, log_three] at h
  have hw : 2 * (k : ℝ) ≤ w + lam := by exact_mod_cast (good_weight hN g).2
  have := mul_le_mul_of_nonneg_right hw (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  linarith

/-! ### Parameters -/

/-- `n0 = ⌊log x / 40⌋`, `m0 = ⌊log x / 1000⌋`, and `lam` is much smaller than `log x`. -/
structure Par (x : ℝ) (lam n0 m0 : ℕ) : Prop where
  pos : 0 < x
  n1 : 40 * (n0 : ℝ) ≤ Real.log x
  n2 : Real.log x < 40 * (n0 + 1)
  m1 : 1000 * (m0 : ℝ) ≤ Real.log x
  m2 : Real.log x < 1000 * (m0 + 1)
  big : 10 ^ 6 * ((lam : ℝ) + 10) ≤ Real.log x

/-- `x^1.001 ≤ y ≤ x^1.003`. -/
structure Win (x y : ℝ) : Prop where
  pos : 0 < y
  lo : 1.001 * Real.log x ≤ Real.log y
  hi : Real.log y ≤ 1.003 * Real.log x

lemma Par.three {x : ℝ} {lam n0 m0 : ℕ} (P : Par x lam n0 m0) {k : ℕ} (hk : k ≤ n0) :
    2 * (3 : ℝ) ^ k ≤ x := by
  have hk' : (k : ℝ) ≤ n0 := by exact_mod_cast hk
  rw [← Real.log_le_log_iff (by positivity) P.pos, Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, log_three]
  have := theta_bounds.1; have l2 := Real.log_two_lt_d9
  have l1 : 2 * Real.log 2 - Real.log (4 / 3) ≤ 2 := by linarith
  have := mul_le_mul_of_nonneg_left l1 (Nat.cast_nonneg (α := ℝ) k)
  have := P.n1; have := P.big; have := Nat.cast_nonneg (α := ℝ) lam
  linarith

/-- Tao's `I_y`. -/
noncomputable def Iy (x y : ℝ) (lam n0 : ℕ) : Finset ℕ := (Finset.range (n0 + 1)).filter fun n =>
  Real.log y + (3 * lam + 4) * Real.log 2 ≤ Real.log x + n * Real.log (4 / 3) ∧
  Real.log x + n * Real.log (4 / 3) ≤ 1.001 * Real.log y - (3 * lam + 4) * Real.log 2

/-- Tao's `E'`. It does not depend on `y`. -/
noncomputable def Ep (x : ℝ) (lam m0 : ℕ) (E : Set ℕ) : Finset ℕ :=
  (Finset.range (⌊Real.exp (Real.log x + m0 * Real.log (4 / 3) +
    (2 * lam + 3) * Real.log 2)⌋₊ + 1)).filter fun M =>
    Odd M ∧ passes x m0 M ∧ (syracuse^[m0]) M ∈ E ∧
    |Real.log M - Real.log x - m0 * Real.log (4 / 3)| ≤ (2 * lam + 3) * Real.log 2

lemma mem_Ep {x : ℝ} {lam m0 M : ℕ} {E : Set ℕ} : M ∈ Ep x lam m0 E ↔
    Odd M ∧ passes x m0 M ∧ (syracuse^[m0]) M ∈ E ∧
    |Real.log M - Real.log x - m0 * Real.log (4 / 3)| ≤ (2 * lam + 3) * Real.log 2 := by
  unfold Ep
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨hM, -, -, h⟩
  rw [Finset.mem_range, Nat.lt_succ_iff]
  refine Nat.le_floor ?_
  rw [← Real.exp_log (show (0 : ℝ) < M by exact_mod_cast hM.pos)]
  exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp h).2])

/-- Tao's event `B_{n,y}`. -/
def Bn (x : ℝ) (lam m0 : ℕ) (E : Set ℕ) (n N : ℕ) : Prop :=
  good lam (vl (n - m0) N) ∧ (syracuse^[n - m0]) N ∈ Ep x lam m0 E

section det
variable {x y : ℝ} {lam n0 m0 : ℕ} {E : Set ℕ}

lemma Par.m0_pos (P : Par x lam n0 m0) : 1 ≤ m0 := by
  by_contra h
  have h0 : m0 = 0 := by omega
  have := P.m2; have := P.big; have := Nat.cast_nonneg (α := ℝ) lam
  subst h0; push_cast at *; linarith

lemma Par.sep (P : Par x lam n0 m0) :
    (4 * (lam : ℝ) + 5) * Real.log 2 < m0 * Real.log (4 / 3) := by
  have h1 := mul_le_mul_of_nonneg_left theta_bounds.1 (Nat.cast_nonneg (α := ℝ) m0)
  have h2 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (show (0 : ℝ) ≤ 4 * (lam : ℝ) + 5 by positivity)
  have := P.m2; have := P.big; have := Nat.cast_nonneg (α := ℝ) lam
  linarith

/-- `2 m0 ≤ n` on `I_y`. -/
lemma two_m0_le (P : Par x lam n0 m0) (W : Win x y) {n : ℕ} (hn : n ∈ Iy x y lam n0) :
    2 * m0 ≤ n := by
  have h := (Finset.mem_filter.mp hn).2.1
  have h1 := mul_le_mul_of_nonneg_left theta_bounds.2 (Nat.cast_nonneg (α := ℝ) n)
  have := W.lo; have := P.m1
  have : 0 ≤ (3 * (lam : ℝ) + 4) * Real.log 2 := by positivity
  have : (2 * m0 : ℝ) ≤ n := by linarith
  exact_mod_cast this

/-- `B_{n,y}` forces `T_x(N) = n`. -/
lemma passes_of_Bn (P : Par x lam n0 m0) {n N : ℕ} (hN : Odd N) (hn0 : n ≤ n0) (hm : m0 ≤ n)
    (h : Bn x lam m0 E n N) : passes x n N ∧ pass x N ∈ E := by
  obtain ⟨g, hM⟩ := h
  obtain ⟨-, hp, hE, hw⟩ := mem_Ep.mp hM
  have e : m0 + (n - m0) = n := by omega
  have it : ∀ j, (syracuse^[j]) ((syracuse^[n - m0]) N) = (syracuse^[j + (n - m0)]) N := fun j =>
    (Function.iterate_add_apply _ _ _ _).symm
  have hMx : x < ((syracuse^[n - m0]) N : ℝ) := hp.2 0 P.m0_pos
  have hup := log_upper hN g ((P.three (by omega)).trans hMx.le)
  have key : passes x n N := by
    refine ⟨by have := hp.1; rwa [it, e] at this, fun k hk => ?_⟩
    by_cases hk' : n - m0 ≤ k
    · have := hp.2 (k - (n - m0)) (by omega)
      rwa [it, Nat.sub_add_cancel hk'] at this
    · by_contra hc
      have hkn : k ≤ n - m0 := by omega
      have lo := log_lower hN (good_mono hN hkn g)
      have hx := Real.log_le_log (by exact_mod_cast (iter_odd hN k).pos) (not_lt.mp hc)
      have hkn' : (k : ℝ) ≤ ((n - m0 : ℕ) : ℝ) := by exact_mod_cast hkn
      have t := mul_le_mul_of_nonneg_right hkn' (by linarith [theta_bounds.1] : 0 ≤ Real.log (4 / 3))
      have := (abs_le.mp hw).1; have := P.sep
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      linarith
  refine ⟨key, ?_⟩
  rw [pass_eq key]; rwa [it, e] at hE

/-- A good `N` in the window passes at some `n ≤ n0` with `log N ≈ log x + n log(4/3)`. -/
lemma good_passes (P : Par x lam n0 m0) (W : Win x y) {N : ℕ} (hN : Odd N)
    (g : good lam (vl n0 N)) (h1 : Real.log y ≤ Real.log N) (h2 : Real.log N ≤ 1.001 * Real.log y) :
    ∃ n ≤ n0, passes x n N ∧
      |Real.log N - n * Real.log (4 / 3) - Real.log x| ≤ (lam + 2) * Real.log 2 := by
  have l2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have l2' := Real.log_two_lt_d9; have l3 := Real.log_two_gt_d9
  have th := theta_bounds
  have hlam := Nat.cast_nonneg (α := ℝ) lam
  have hbig := P.big
  have hlx : 0 < Real.log x := by linarith
  have hll := mul_le_mul_of_nonneg_left l2'.le hlam
  have fin : ((syracuse^[n0]) N : ℝ) ≤ x := by
    by_contra hc
    have hc := not_le.mp hc
    have u := log_upper hN g ((P.three le_rfl).trans hc.le)
    have v := Real.log_le_log P.pos hc.le
    have := mul_le_mul_of_nonneg_left th.1 (Nat.cast_nonneg (α := ℝ) n0)
    have := P.n2; have := W.hi
    linarith
  obtain ⟨n, hn, hp⟩ := exists_passes fin
  refine ⟨n, hn, hp, ?_⟩
  have lo := log_lower hN (good_mono hN hn g)
  have hx := Real.log_le_log (by exact_mod_cast (iter_odd hN n).pos) hp.1
  have hn1 : 1 ≤ n := by
    by_contra h0
    have h0 : n = 0 := by omega
    subst h0
    simp only [Function.iterate_zero, id_eq] at hx
    linarith [W.lo]
  have hk := hp.2 (n - 1) (by omega)
  have up := log_upper hN (good_mono hN (show n - 1 ≤ n0 by omega) g)
    ((P.three (by omega)).trans hk.le)
  have hk' := Real.log_le_log P.pos hk.le
  rw [Nat.cast_sub hn1, Nat.cast_one] at up
  rw [abs_le]
  constructor <;> linarith

/-- For a good `N` that passes at `n ∈ I_y` into `E`, the event `B_{n,y}` holds. -/
lemma Bn_of_passes (P : Par x lam n0 m0) {n N : ℕ} (hN : Odd N) (hn0 : n ≤ n0) (hm : m0 ≤ n)
    (g : good lam (vl n0 N)) (hp : passes x n N) (hE : pass x N ∈ E)
    (hd : |Real.log N - n * Real.log (4 / 3) - Real.log x| ≤ (lam + 2) * Real.log 2) :
    Bn x lam m0 E n N := by
  have e : m0 + (n - m0) = n := by omega
  have it : ∀ j, (syracuse^[j]) ((syracuse^[n - m0]) N) = (syracuse^[j + (n - m0)]) N := fun j =>
    (Function.iterate_add_apply _ _ _ _).symm
  have g' := good_mono hN (show n - m0 ≤ n0 by omega) g
  have hm1 := P.m0_pos
  have hMx := hp.2 (n - m0) (by omega)
  refine ⟨g', mem_Ep.mpr ⟨iter_odd hN _, ⟨?_, fun k hk => ?_⟩, ?_, ?_⟩⟩
  · rw [it, e]; exact hp.1
  · rw [it]; exact hp.2 _ (by omega)
  · rw [it, e, ← pass_eq hp]; exact hE
  · have up := log_upper hN g' ((P.three (by omega)).trans hMx.le)
    have lo := log_lower hN g'
    rw [Nat.cast_sub hm] at up lo
    have := abs_le.mp hd
    have l2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]

end det

/-! ### The two ends of the window -/

/-- Harmonic mass of integers in a logarithmic interval of length `δ`. -/
lemma short_mass (T : Finset ℕ) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (h : ∀ N ∈ T, 0 < N ∧ A ≤ Real.log N ∧ Real.log N ≤ A + δ) :
    ∑ N ∈ T, (1 : ℝ) / N ≤ 1 + δ := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨N0, h0⟩
  · simpa using by linarith
  have lo : ∀ N ∈ T, ⌈Real.exp A⌉₊ ≤ N := fun N hN => by
    obtain ⟨a, b, -⟩ := h N hN
    exact Nat.ceil_le.mpr ((Real.le_log_iff_exp_le (by exact_mod_cast a)).mp b)
  have hi : ∀ N ∈ T, N ≤ ⌊Real.exp (A + δ)⌋₊ := fun N hN => by
    obtain ⟨a, -, b⟩ := h N hN
    exact Nat.le_floor ((Real.log_le_iff_le_exp (by exact_mod_cast a)).mp b)
  set M0 := ⌈Real.exp A⌉₊
  set M1 := ⌊Real.exp (A + δ)⌋₊
  have hM0 : 0 < M0 := Nat.ceil_pos.mpr (Real.exp_pos _)
  have h01 : M0 ≤ M1 := (lo N0 h0).trans (hi N0 h0)
  have p0 : (0 : ℝ) < M0 := by exact_mod_cast hM0
  have p1 : (0 : ℝ) < M1 := by exact_mod_cast hM0.trans_le h01
  have h1 := sum_inv_residue_le 1 0 M0 M1 one_pos hM0 h01
  have h2 : ∑ N ∈ T, (1 : ℝ) / N ≤
      ∑ M ∈ (Finset.Icc M0 M1).filter (fun M => M % 1 = 0 % 1), (1 : ℝ) / M :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun N hN => by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨lo N hN, hi N hN⟩, by omega⟩) (fun _ _ _ => by positivity)
  have h3 : 1 / (M0 : ℝ) ≤ 1 := by rw [div_le_one p0]; exact_mod_cast hM0
  have h4 : A ≤ Real.log M0 := (Real.le_log_iff_exp_le p0).mpr (Nat.le_ceil _)
  have h5 : Real.log M1 ≤ A + δ :=
    (Real.log_le_iff_le_exp p1).mpr (Nat.floor_le (Real.exp_pos _).le)
  rw [Real.log_div p1.ne' p0.ne'] at h1
  push_cast at h1
  linarith

/-! ### `Geom(2)` tail for all prefixes -/

lemma weight_take_ls {n b : ℕ} (k : ℕ) (p : Fin n → Fin b) :
    taoTupleWeight ((ls p).take k) =
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < k), ((p i : ℕ) + 1) := by
  rw [weight_eq, List.map_take]
  unfold ls
  rw [List.map_ofFn, List.sum_take_ofFn]; rfl

lemma geo_sum_le {u : ℝ} (h0 : 0 < u) (h1 : u < 1) (b : ℕ) :
    ∑ j : Fin b, u ^ ((j : ℕ) + 1) ≤ u / (1 - u) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => u ^ (j + 1)), le_div_iff₀ (by linarith)]
  have : (∑ j ∈ Finset.range b, u ^ (j + 1)) * (1 - u) = u - u ^ (b + 1) := by
    induction b with
    | zero => simp
    | succ b ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  rw [this]; have : 0 < u ^ (b + 1) := by positivity
  linarith

/-- Exponential tilting of the first `k` entries. -/
lemma tilt {n W k : ℕ} (hk : k ≤ n) {r D : ℝ} (hr0 : 0 < r) (hr2 : r < 2) (hD : 0 < D)
    (P : List ℕ+ → Prop) [DecidablePred P] (hP : ∀ l, P l → D ≤ r ^ taoTupleWeight (l.take k)) :
    ∑ as ∈ (SW n W).filter P, gm as ≤ (r / (2 - r)) ^ k / D := by
  have hρ : r / 2 / (1 - r / 2) = r / (2 - r) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  have e : ∀ p : Fin n → Fin W, gm (ls p) * r ^ taoTupleWeight ((ls p).take k) =
      ∏ i, (if i.val < k then r / 2 else 1 / 2 : ℝ) ^ ((p i : ℕ) + 1) := fun p => by
    unfold gm
    rw [pow_weight_ls, weight_take_ls, ← Finset.prod_pow_eq_pow_sum, Finset.prod_filter,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · rw [← mul_pow]; congr 1; ring
    · rw [mul_one]
  have gm0 : ∀ l, 0 ≤ gm l := fun l => by unfold gm; positivity
  rw [le_div_iff₀ hD, Finset.sum_mul]
  calc _ ≤ ∑ as ∈ (SW n W).filter P, gm as * r ^ taoTupleWeight (as.take k) :=
        Finset.sum_le_sum fun as h =>
          mul_le_mul_of_nonneg_left (hP as (Finset.mem_filter.mp h).2) (gm0 as)
    _ ≤ ∑ as ∈ SW n W, gm as * r ^ taoTupleWeight (as.take k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun as _ _ => mul_nonneg (gm0 as) (by positivity))
    _ ≤ ∑ p : Fin n → Fin W, gm (ls p) * r ^ taoTupleWeight ((ls p).take k) := by
        unfold SW; rw [Finset.sum_image fun p _ q _ h => ls_inj h]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p _ _ => mul_nonneg (gm0 _) (by positivity))
    _ = ∏ i : Fin n, ∑ c : Fin W, (if i.val < k then r / 2 else 1 / 2 : ℝ) ^ ((c : ℕ) + 1) := by
        simp_rw [e]
        have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin W)))
          (fun i c => (if i.val < k then r / 2 else 1 / 2 : ℝ) ^ ((c : ℕ) + 1))
        rw [Fintype.piFinset_univ] at h
        exact h.symm
    _ ≤ ∏ i : Fin n, (if i.val < k then r / (2 - r) else 1) := by
        refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun c _ => ?_) (fun i _ => ?_)
        · split_ifs <;> positivity
        · split_ifs
          · rw [← hρ]; exact geo_sum_le (by linarith) (by linarith) W
          · exact (geo_sum_le (by norm_num) (by norm_num) W).trans (by norm_num)
    _ = _ := by
        rw [← Finset.prod_filter, Finset.prod_const]
        congr 1
        rw [Fin.card_filter_val_lt]; omega

/-- **`good` fails with small `Geom(2)` mass.** -/
theorem dev_le (n W lam : ℕ) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 2) :
    ∑ as ∈ (SW n W).filter (fun l => ¬ good lam l), gm as ≤
      2 * (n + 1) * Real.exp (2 * t ^ 2 * n - t * lam / 2) := by
  have gm0 : ∀ l, 0 ≤ gm l := fun l => by unfold gm; positivity
  set B := Real.exp (2 * t ^ 2 * n - t * lam / 2)
  have ht2 : 1 / (1 - t ^ 2) ≤ Real.exp (2 * t ^ 2) := by
    have h1 : 0 < 1 - t ^ 2 := by nlinarith
    have h2 := Real.add_one_le_exp (2 * t ^ 2)
    rw [div_le_iff₀ h1]
    have h3 := mul_le_mul_of_nonneg_right h2 h1.le
    have h4 : t ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg t)]
  have hB : ∀ k ≤ n, ∀ q : ℝ, 0 ≤ q → q ≤ Real.exp (-(t / 2)) →
      (1 / (1 - t ^ 2)) ^ k * q ^ lam ≤ B := fun k hk q hq0 hq => by
    have h1 : 0 < 1 - t ^ 2 := by nlinarith
    calc _ ≤ Real.exp (2 * t ^ 2) ^ k * Real.exp (-(t / 2)) ^ lam := by gcongr
      _ = Real.exp (2 * t ^ 2 * k - t * lam / 2) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
          have : (k : ℝ) ≤ n := by exact_mod_cast hk
          have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * t ^ 2 by positivity)
          linarith)
  have up : ∀ k ≤ n, ∑ as ∈ (SW n W).filter (fun l => 2 * k + lam < taoTupleWeight (l.take k)),
      gm as ≤ B := fun k hk => by
    refine (tilt (W := W) hk (r := 1 + t) (D := (1 + t) ^ (2 * k + lam)) (by linarith) (by linarith)
      (by positivity) (fun l => 2 * k + lam < taoTupleWeight (l.take k))
      (fun l hl => pow_le_pow_right₀ (by linarith) hl.le)).trans ?_
    refine le_trans (le_of_eq ?_) (hB k hk (1 / (1 + t)) (by positivity) ?_)
    · have h1 : (0 : ℝ) < 1 - t := by linarith
      have h2 : (0 : ℝ) < 1 + t := by linarith
      rw [show 2 - (1 + t) = 1 - t by ring, show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, pow_add,
        pow_mul, div_pow, div_pow, div_pow, mul_pow, one_pow, one_pow, ← pow_mul, two_mul, pow_add]
      field_simp
    · rw [one_div, Real.exp_neg]
      refine inv_anti₀ (Real.exp_pos _) ?_
      have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + t by linarith)
      rw [← Real.le_log_iff_exp_le (by linarith)]
      refine le_trans ?_ this
      have h2 : (1 + t)⁻¹ ≤ 1 - t / 2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      linarith
  have dn : ∀ k ≤ n, ∑ as ∈ (SW n W).filter (fun l => taoTupleWeight (l.take k) + lam < 2 * k),
      gm as ≤ B := fun k hk => by
    have h1 : (0 : ℝ) < 1 - t := by linarith
    have h2 : (0 : ℝ) < 1 + t := by linarith
    refine (tilt (W := W) hk (r := 1 - t) (D := (1 - t) ^ (2 * k) / (1 - t) ^ lam) h1 (by linarith)
      (by positivity) (fun l => taoTupleWeight (l.take k) + lam < 2 * k) (fun l hl => ?_)).trans ?_
    · rw [div_le_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_of_le_one h1.le (by linarith) hl.le
    refine le_trans (le_of_eq ?_) (hB k hk (1 - t) h1.le ?_)
    · rw [show 2 - (1 - t) = 1 + t by ring, show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, 
        pow_mul, div_pow, div_pow, mul_pow, one_pow, ← pow_mul, two_mul, pow_add]
      field_simp
    · have := Real.add_one_le_exp (-(t / 2)); linarith
  -- union bound
  calc _ ≤ ∑ as ∈ SW n W, ∑ k ∈ Finset.range (n + 1),
        ((if 2 * k + lam < taoTupleWeight (as.take k) then gm as else 0) +
          (if taoTupleWeight (as.take k) + lam < 2 * k then gm as else 0)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun as has => ?_
        have nn : ∀ k ∈ Finset.range (n + 1), 0 ≤
            (if 2 * k + lam < taoTupleWeight (as.take k) then gm as else 0) +
              (if taoTupleWeight (as.take k) + lam < 2 * k then gm as else 0) := fun k _ => by
          have := gm0 as; split_ifs <;> linarith
        split_ifs with hg
        · exact Finset.sum_nonneg nn
        · unfold good at hg
          push_neg at hg
          obtain ⟨k, hk, h⟩ := hg
          rw [SW_length as has] at hk
          refine le_trans ?_ (Finset.single_le_sum nn (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
          have := gm0 as
          by_cases c : 2 * k + lam < taoTupleWeight (as.take k)
          · rw [if_pos c]; split_ifs <;> linarith
          · rw [if_neg c, if_pos (h (not_lt.mp c))]; linarith
    _ = ∑ k ∈ Finset.range (n + 1),
        (∑ as ∈ (SW n W).filter (fun l => 2 * k + lam < taoTupleWeight (l.take k)), gm as +
          ∑ as ∈ (SW n W).filter (fun l => taoTupleWeight (l.take k) + lam < 2 * k), gm as) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
    _ ≤ ∑ _k ∈ Finset.range (n + 1), (B + B) := Finset.sum_le_sum fun k hk => by
        have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact add_le_add (up k hk') (dn k hk')
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-! ### Prop 5.2 -/

lemma logMass_ite (y : ℝ) (P : ℕ → Prop) : logMass y P =
    ∑ N ∈ (Finset.Icc ⌈y⌉₊ ⌊y ^ (1.001 : ℝ)⌋₊).filter Odd, if P N then (1 : ℝ) / N else 0 := by
  unfold logMass
  rw [← Finset.sum_filter, Finset.filter_filter]

lemma window_log {y : ℝ} (hy : 0 < y) {N : ℕ} :
    N ∈ Finset.Icc ⌈y⌉₊ ⌊y ^ (1.001 : ℝ)⌋₊ ↔
      0 < N ∧ Real.log y ≤ Real.log N ∧ Real.log N ≤ 1.001 * Real.log y := by
  rw [Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : 0 < N := (Nat.ceil_pos.mpr hy).trans_le h1
    have h0' : (0 : ℝ) < N := by exact_mod_cast h0
    refine ⟨h0, Real.log_le_log hy (Nat.ceil_le.mp h1), ?_⟩
    rw [← Real.log_rpow hy]
    exact Real.log_le_log h0' ((Nat.le_floor_iff (by positivity)).mp h2)
  · rintro ⟨h0, h1, h2⟩
    have h0' : (0 : ℝ) < N := by exact_mod_cast h0
    rw [← Real.log_rpow hy] at h2
    exact ⟨Nat.ceil_le.mpr ((Real.log_le_log_iff hy h0').mp h1),
      Nat.le_floor ((Real.log_le_log_iff h0' (by positivity)).mp h2)⟩

/-- First-passage bookkeeping towards Tao's Prop 5.2 (L7): the logarithmic mass of the event
`pass x N ∈ E` compared with the sum of the masses of the events `Bn`, as raw (unnormalised) masses.
The error is explicit: the mass of the starts with an atypical valuation list, plus `8 lam + 20`.
This is weaker than Tao's Prop 5.2 as stated: the normalisation, the `O(log^{-c} x)` error and the
affine-map probabilities enter later, in `mass_Bn_approx` and `tao_5_7`. -/
theorem passage_approx {x y : ℝ} {lam n0 m0 : ℕ} (P : Par x lam n0 m0) (W : Win x y) (E : Set ℕ) :
    ∑ n ∈ Iy x y lam n0, logMass y (Bn x lam m0 E n) ≤ logMass y (fun N => pass x N ∈ E) ∧
    logMass y (fun N => pass x N ∈ E) ≤ ∑ n ∈ Iy x y lam n0, logMass y (Bn x lam m0 E n) +
      logMass y (fun N => ¬ good lam (vl n0 N)) + (8 * lam + 20) := by
  set S := (Finset.Icc ⌈y⌉₊ ⌊y ^ (1.001 : ℝ)⌋₊).filter Odd
  have hsum : ∑ n ∈ Iy x y lam n0, logMass y (Bn x lam m0 E n) =
      ∑ N ∈ S, ∑ n ∈ Iy x y lam n0, if Bn x lam m0 E n N then (1 : ℝ) / N else 0 := by
    simp_rw [logMass_ite]; rw [Finset.sum_comm]
  have hS : ∀ N ∈ S, Odd N ∧ Real.log y ≤ Real.log N ∧ Real.log N ≤ 1.001 * Real.log y :=
    fun N hN => by
      obtain ⟨a, b⟩ := Finset.mem_filter.mp hN
      exact ⟨b, ((window_log W.pos).mp a).2⟩
  have hI : ∀ n ∈ Iy x y lam n0, n ≤ n0 ∧ m0 ≤ n := fun n hn =>
    ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn).1),
      by have := two_m0_le P W hn; omega⟩
  have nn : ∀ N : ℕ, (0 : ℝ) ≤ 1 / N := fun N => by positivity
  constructor
  · rw [hsum, logMass_ite]
    refine Finset.sum_le_sum fun N hN => ?_
    by_cases hex : ∃ n ∈ Iy x y lam n0, Bn x lam m0 E n N
    · obtain ⟨n, hn, hB⟩ := hex
      have hp := passes_of_Bn P (hS N hN).1 (hI n hn).1 (hI n hn).2 hB
      rw [if_pos hp.2, Finset.sum_eq_single n, if_pos hB]
      · intro m hm hmn
        refine if_neg fun hB' => hmn ?_
        exact passes_unique (passes_of_Bn P (hS N hN).1 (hI m hm).1 (hI m hm).2 hB').1 hp.1
      · exact fun h => absurd hn h
    · rw [Finset.sum_eq_zero fun n hn => if_neg fun hB => hex ⟨n, hn, hB⟩]
      split_ifs
      · exact nn N
      · exact le_rfl
  · have l2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have l2' := Real.log_two_lt_d9
    have hlam := Nat.cast_nonneg (α := ℝ) lam
    have hll := mul_le_mul_of_nonneg_left l2'.le hlam
    have hbig := P.big
    have hly : 0 ≤ Real.log y := by linarith [W.lo]
    set d := (4 * (lam : ℝ) + 6) * Real.log 2
    have hd : 0 ≤ d := by positivity
    have hd' : d ≤ 2.8 * lam + 4.2 := by
      simp only [d]; linarith
    have e1 := short_mass (S.filter fun N => Real.log N ≤ Real.log y + d) hly hd fun N hN => by
      obtain ⟨a, b⟩ := Finset.mem_filter.mp hN
      exact ⟨(hS N a).1.pos, (hS N a).2.1, b⟩
    have e2 := short_mass (S.filter fun N => 1.001 * Real.log y - d ≤ Real.log N)
      (A := 1.001 * Real.log y - d) (by linarith [W.lo]) hd fun N hN => by
      obtain ⟨a, b⟩ := Finset.mem_filter.mp hN
      exact ⟨(hS N a).1.pos, b, by linarith [(hS N a).2.2]⟩
    rw [Finset.sum_filter] at e1 e2
    have main : logMass y (fun N => pass x N ∈ E) ≤
        ∑ n ∈ Iy x y lam n0, logMass y (Bn x lam m0 E n) +
        logMass y (fun N => ¬ good lam (vl n0 N)) +
        (∑ N ∈ S, (if Real.log N ≤ Real.log y + d then (1 : ℝ) / N else 0) +
          ∑ N ∈ S, (if 1.001 * Real.log y - d ≤ Real.log N then (1 : ℝ) / N else 0)) := by
      rw [hsum, logMass_ite, logMass_ite, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun N hN => ?_
      obtain ⟨hodd, h1, h2⟩ := hS N hN
      have n1 : 0 ≤ ∑ n ∈ Iy x y lam n0, if Bn x lam m0 E n N then (1 : ℝ) / N else 0 :=
        Finset.sum_nonneg fun n _ => by split_ifs; exacts [nn N, le_rfl]
      have n2 : ∀ Q : Prop, (0 : ℝ) ≤ if Q then (1 : ℝ) / N else 0 := fun Q => by
        split_ifs; exacts [nn N, le_rfl]
      by_cases hE : pass x N ∈ E
      swap
      · rw [if_neg hE]
        linarith [n2 (¬ good lam (vl n0 N)), n2 (Real.log N ≤ Real.log y + d),
          n2 (1.001 * Real.log y - d ≤ Real.log N)]
      rw [if_pos hE]
      by_cases g : good lam (vl n0 N)
      swap
      · rw [if_pos g]
        linarith [n2 (Real.log N ≤ Real.log y + d), n2 (1.001 * Real.log y - d ≤ Real.log N)]
      by_cases c1 : Real.log N ≤ Real.log y + d
      · rw [if_pos c1]
        linarith [n2 (¬ good lam (vl n0 N)), n2 (1.001 * Real.log y - d ≤ Real.log N)]
      by_cases c2 : 1.001 * Real.log y - d ≤ Real.log N
      · rw [if_pos c2]
        linarith [n2 (¬ good lam (vl n0 N)), n2 (Real.log N ≤ Real.log y + d)]
      obtain ⟨n, hn, hp, hdev⟩ := good_passes P W hodd g h1 h2
      have hdev' := abs_le.mp hdev
      push_neg at c1 c2
      have hnI : n ∈ Iy x y lam n0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
        · simp only [d] at c1; linarith [hdev'.2]
        · simp only [d] at c2; linarith [hdev'.1]
      have hB := Bn_of_passes P (E := E) hodd hn (hI n hnI).2 g hp hE hdev
      have := Finset.single_le_sum (f := fun n => if Bn x lam m0 E n N then (1 : ℝ) / N else 0)
        (fun n _ => n2 _) hnI
      simp only [if_pos hB] at this
      linarith [n2 (¬ good lam (vl n0 N)), n2 (Real.log N ≤ Real.log y + d),
        n2 (1.001 * Real.log y - d ≤ Real.log N)]
    linarith

end CollatzConjecture.TaoTransfer

/-! # Tao, (5.19)–(5.20): the mass of `B_{n,y}` does not depend on `n` or `y` (first half of L10)

* `mass_Bn`: exact formula, one term for each valuation list `a` and each `M ∈ E'` with
  `M ≡ F(a) mod 3^q`, `q = n - m0` (Tao's (5.18)–(5.19), summed).
* `mass_Bn_approx`: that mass equals `Zq x lam m0 E` (Tao's `Z`, (5.21)), which involves neither `n`
  nor `y`, up to explicit errors. Uses Lemma 5.3 and Prop 1.14 with exponent 6. -/

namespace CollatzConjecture.TaoTransfer
open Erdos1135.Tao Classical

lemma mem_SW {n W : ℕ} {l : List ℕ+} (hl : l.length = n) (hW : taoTupleWeight l ≤ W) :
    l ∈ SW n W := by
  obtain ⟨p, hp⟩ := exists_ls l hl hW
  exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hp]; exact hW⟩, hp⟩

/-- Good lists of length `q`. -/
noncomputable def Aq (lam n0 q : ℕ) : Finset (List ℕ+) := (SW q (4 * n0)).filter (good lam)

/-- Pairs (list, endpoint) that occur. -/
noncomputable def pairs (x : ℝ) (lam n0 m0 : ℕ) (E : Set ℕ) (q : ℕ) : Finset (List ℕ+ × ℕ) :=
  (Aq lam n0 q ×ˢ Ep x lam m0 E).filter fun p => (p.2 : ZMod (3 ^ q)) = taoAffineOffsetZMod q p.1

section
variable {x y : ℝ} {lam n0 m0 : ℕ} {E : Set ℕ}

lemma Par.lam_le (P : Par x lam n0 m0) : lam ≤ 2 * n0 := by
  have := P.n2; have := P.big; have := Nat.cast_nonneg (α := ℝ) lam
  have : (lam : ℝ) ≤ 2 * n0 := by linarith
  exact_mod_cast this

lemma Ep_gt (P : Par x lam n0 m0) {M : ℕ} (hM : M ∈ Ep x lam m0 E) : x < M :=
  (mem_Ep.mp hM).2.1.2 0 P.m0_pos

/-- **(5.18)–(5.19), summed.** -/
theorem mass_Bn (P : Par x lam n0 m0) (W : Win x y) {n : ℕ} (hn : n ∈ Iy x y lam n0) :
    logMass y (Bn x lam m0 E n) = ∑ p ∈ pairs x lam n0 m0 E (n - m0),
      (3 : ℝ) ^ (n - m0) / (2 ^ taoTupleWeight p.1 * p.2 - taoOffsetNum p.1) := by
  have h2 := two_m0_le P W hn
  obtain ⟨hr, hI1, hI2⟩ := Finset.mem_filter.mp hn
  have hn0 : n ≤ n0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hqn : ((n - m0 : ℕ) : ℝ) = n - m0 := by rw [Nat.cast_sub (by omega)]
  set q := n - m0
  have hq : q ≤ n0 := by omega
  have clr : ∀ N, Odd N → 3 ^ q * N + taoOffsetNum (vl q N) =
      2 ^ taoTupleWeight (vl q N) * (syracuse^[q]) N := fun N hN => by
    have h := syracuse_iterate_eq_taoAffList q N hN
    have h' := (taoAffList_eq_nat_iff_cleared _ N ((syracuse^[q]) N)).mp h.symm
    rw [vl_length] at h'
    rw [vl, dif_pos hN]; exact h'
  unfold logMass
  refine Finset.sum_nbij (fun N => (vl q N, (syracuse^[q]) N)) ?_ ?_ ?_ ?_
  · intro N hN
    obtain ⟨-, hodd, hB⟩ := Finset.mem_filter.mp hN
    have hB1 : good lam (vl q N) := hB.1
    have hB2 : (syracuse^[q]) N ∈ Ep x lam m0 E := hB.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨mem_SW (vl_len hodd q) ?_, hB1⟩, hB2⟩, ?_⟩
    · have := (good_weight hodd hB1).1; have := P.lam_le
      show taoTupleWeight (vl q N) ≤ 4 * n0
      omega
    · refine (taoAffineOffsetZMod_eq_iff_cleared q _ _).mpr ?_
      have := congrArg (Nat.cast (R := ZMod (3 ^ q))) (clr N hodd)
      rw [← this]
      push_cast
      have h0 : (3 : ZMod (3 ^ q)) ^ q = 0 := by
        have := ZMod.natCast_self (3 ^ q); push_cast at this; exact this
      rw [h0]; ring
  · intro N hN N' hN' h
    have hN := (Finset.mem_filter.mp hN).2.1
    have hN' := (Finset.mem_filter.mp hN').2.1
    simp only [Prod.mk.injEq] at h
    have a := clr N hN; have b := clr N' hN'
    rw [← h.1, ← h.2, ← a] at b
    exact (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by norm_num : 0 < 3))
      (Nat.add_right_cancel b)).symm
  · rintro ⟨a, M⟩ hp
    obtain ⟨hprod, hcong⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hM⟩ := Finset.mem_product.mp hprod
    simp only at ha hM hcong
    have hlen : a.length = q := SW_length a (Finset.mem_filter.mp ha).1
    have hg : good lam a := (Finset.mem_filter.mp ha).2
    have hMx := Ep_gt P hM
    obtain ⟨hModd, -, -, hw⟩ := mem_Ep.mp hM
    have hroom : 2 * 3 ^ q < M := by
      have := (P.three hq).trans_lt hMx
      exact_mod_cast this
    obtain ⟨N, hN, -⟩ := (taoAffineOffsetZMod_eq_iff_existsUnique_oddNat hlen hModd hroom).mp hcong
    obtain ⟨hodd, hv, hS⟩ := taoAffList_oddNat_decode a N.1 M hModd hN
    rw [hlen] at hS hv
    have hvl : vl q N.1 = a := by rw [vl, dif_pos hodd]; exact hv
    refine ⟨N.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, hodd, ?_⟩), ?_⟩
    · have g : good lam (vl q N.1) := hvl ▸ hg
      have lo := log_lower hodd g
      have up := log_upper hodd g (by rw [hS]; exact (P.three hq).trans hMx.le)
      rw [hS, hqn] at lo up
      have := abs_le.mp hw
      have l2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      rw [window_log W.pos]
      exact ⟨hodd.pos, by linarith [this.1], by linarith [this.2]⟩
    · show good lam (vl q N.1) ∧ (syracuse^[q]) N.1 ∈ Ep x lam m0 E
      rw [hvl, hS]; exact ⟨hg, hM⟩
    · simp only [hvl, hS]
  · intro N hN
    have hodd := (Finset.mem_filter.mp hN).2.1
    have h : (3 : ℝ) ^ q * N + taoOffsetNum (vl q N) =
      2 ^ taoTupleWeight (vl q N) * ((syracuse^[q]) N : ℝ) := by exact_mod_cast clr N hodd
    have hNp : (0 : ℝ) < N := by exact_mod_cast hodd.pos
    simp only
    rw [← h]; field_simp; ring

/-! ### The law of the offset -/

lemma mass_nonneg (q : ℕ) (X : ZMod (3 ^ q)) : 0 ≤ syracPMFMassVector q X := ENNReal.toReal_nonneg

lemma mass_sum (q : ℕ) : ∑ X, syracPMFMassVector q X = 1 := by
  unfold syracPMFMassVector
  rw [← ENNReal.toReal_sum fun X _ => PMF.apply_ne_top _ _]
  have := PMF.tsum_coe (syracPMF q)
  rw [tsum_fintype] at this
  rw [this, ENNReal.toReal_one]

/-- A finite set of lists with offset `X` has `Geom(2)` mass at most `P(Syrac = X)`. -/
lemma sub_mass {q : ℕ} (S : Finset (List ℕ+)) (X : ZMod (3 ^ q))
    (hS : ∀ a ∈ S, a.length = q ∧ taoAffineOffsetZMod q a = X) :
    ∑ a ∈ S, gm a ≤ syracPMFMassVector q X := by
  have e : ∀ a ∈ S, gm a = (geom2PNatListPMF q a.reverse).toReal := fun a ha => by
    have h := geom2PNatListPMF_apply_length_toReal_eq_weight a.reverse
    rw [List.length_reverse, (hS a ha).1] at h
    rw [h, gm, weight_eq, weight_eq, List.map_reverse, List.sum_reverse]
  rw [Finset.sum_congr rfl e, ← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top _ _]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [syracPMF_eq_geom2PNatListPMF_map_taoSection7OffsetZMod, PMF.map_apply]
  rw [← Finset.sum_image (s := S) (g := List.reverse) (f := fun l => geom2PNatListPMF q l)
    (fun a _ b _ h => List.reverse_injective h)]
  refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (S.image List.reverse))
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
  rw [if_pos]
  rw [← taoAffineOffsetZMod_reverse_eq_taoSection7OffsetZMod (by
    rw [List.length_reverse]; exact (hS a ha).1), List.reverse_reverse, (hS a ha).2]

/-- Testing a bounded nonnegative weight against finitely many lists or against the full law. -/
lemma law_approx {q : ℕ} (S : Finset (List ℕ+)) (hS : ∀ a ∈ S, a.length = q)
    (c : ZMod (3 ^ q) → ℝ) {B : ℝ} (hc : ∀ X, |c X| ≤ B) :
    |∑ a ∈ S, gm a * c (taoAffineOffsetZMod q a) - ∑ X, c X * syracPMFMassVector q X| ≤
      B * (1 - ∑ a ∈ S, gm a) := by
  set d : ZMod (3 ^ q) → ℝ := fun X => syracPMFMassVector q X -
    ∑ a ∈ S.filter (fun a => taoAffineOffsetZMod q a = X), gm a
  have hd : ∀ X, 0 ≤ d X := fun X => sub_nonneg.mpr (sub_mass _ X fun a ha => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha; exact ⟨hS a h1, h2⟩)
  have fib : ∀ f : List ℕ+ → ℝ, ∑ X, ∑ a ∈ S.filter (fun a => taoAffineOffsetZMod q a = X), f a =
      ∑ a ∈ S, f a := fun f =>
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f
  have e1 : ∑ X, d X = 1 - ∑ a ∈ S, gm a := by
    simp only [d]; rw [Finset.sum_sub_distrib, mass_sum, fib]
  have e2 : ∑ a ∈ S, gm a * c (taoAffineOffsetZMod q a) - ∑ X, c X * syracPMFMassVector q X =
      ∑ X, -(c X * d X) := by
    rw [← fib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [d]
    rw [mul_sub, Finset.mul_sum, Finset.sum_congr rfl (g := fun a => c X * gm a)
      (fun a ha => by rw [(Finset.mem_filter.mp ha).2]; ring)]
    ring
  rw [e2, ← e1, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
  rw [abs_neg, abs_mul, abs_of_nonneg (hd X)]
  exact mul_le_mul_of_nonneg_right (hc X) (hd X)

/-! ### Tao's `Z` -/

/-- Tao's `Z` (5.21): `3^m0 Σ_{M ∈ E'} P(Syrac(Z/3^m0) = M) / M`. -/
noncomputable def Zq (x : ℝ) (lam m0 : ℕ) (E : Set ℕ) : ℝ :=
  (3 : ℝ) ^ m0 * ∑ M ∈ Ep x lam m0 E, 1 / (M : ℝ) * syracPMFMassVector m0 (M : ZMod (3 ^ m0))

lemma cn_test (q : ℕ) (T : Finset ℕ) (g : ZMod (3 ^ q) → ℝ) :
    ∑ X, cn q T X * g X = (3 : ℝ) ^ q * ∑ M ∈ T, 1 / (M : ℝ) * g (M : ZMod (3 ^ q)) := by
  unfold cn
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [Finset.sum_eq_single (M : ZMod (3 ^ q))]
  · rw [if_pos rfl]
  · intro X _ hX; rw [if_neg (Ne.symm hX), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

lemma Par.sqrt (P : Par x lam n0 m0) {k : ℕ} (hk : k ≤ n0) : (3 : ℝ) ^ k ≤ √x := by
  have hk' : (k : ℝ) ≤ n0 := by exact_mod_cast hk
  refine Real.le_sqrt_of_sq_le ?_
  rw [← Real.log_le_log_iff (by positivity) P.pos, Real.log_pow, Real.log_pow, log_three]
  have := theta_bounds.1; have l2 := Real.log_two_lt_d9
  have := mul_le_mul_of_nonneg_left (show 2 * Real.log 2 - Real.log (4 / 3) ≤ 2 by linarith)
    (Nat.cast_nonneg (α := ℝ) k)
  have := P.n1; have := P.big; have := Nat.cast_nonneg (α := ℝ) lam
  push_cast; linarith

lemma cn_Ep_le (P : Par x lam n0 m0) {q : ℕ} (hq : q + m0 ≤ n0) (X : ZMod (3 ^ q)) :
    |cn q (Ep x lam m0 E) X| ≤ 5 := by
  have hm := P.m0_pos
  obtain ⟨j, rfl⟩ : ∃ j, m0 = j + 1 := ⟨m0 - 1, by omega⟩
  refine abs_cn_le j q x (P.sqrt (by omega)) _ (fun M hM => ?_) X
  obtain ⟨h1, h2, -, -⟩ := mem_Ep.mp hM
  exact ⟨h1, h2.1, h2.2 j (by omega)⟩

lemma Par.two_m0 (P : Par x lam n0 m0) : m0 + m0 ≤ n0 := by
  have := P.n2; have := P.m1; have := P.big; have := Nat.cast_nonneg (α := ℝ) lam
  have : (m0 : ℝ) + m0 ≤ n0 := by linarith
  exact_mod_cast this

lemma Zq_bounds (P : Par x lam n0 m0) : 0 ≤ Zq x lam m0 E ∧ Zq x lam m0 E ≤ 5 := by
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun M _ =>
      mul_nonneg (by positivity) (mass_nonneg _ _))
  · unfold Zq
    rw [← cn_test, ← mul_one (5 : ℝ), ← mass_sum m0, Finset.mul_sum]
    exact Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (cn_Ep_le P P.two_m0 X)) (mass_nonneg _ _)

/-- **(5.20), explicit.** -/
theorem mass_Bn_approx (P : Par x lam n0 m0) (W : Win x y) {n : ℕ} (hn : n ∈ Iy x y lam n0) :
    |logMass y (Bn x lam m0 E n) - Zq x lam m0 E| ≤ 10 * (3 ^ n0 / x) +
      5 * (1 - ∑ a ∈ Aq lam n0 (n - m0), gm a) +
      5 * ((Erdos1135.ND.PositiveDensity.explicitSyracuseMixingCoefficient : ℝ) / (m0 : ℝ) ^ 6) := by
  have h2 := two_m0_le P W hn
  have hn0 : n ≤ n0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
  rw [mass_Bn P W hn]
  set q := n - m0
  have hq : q ≤ n0 := by omega
  have hmq : m0 ≤ q := by omega
  have hc : ∀ X, |cn q (Ep x lam m0 E) X| ≤ 5 := cn_Ep_le P (by omega)
  have gm0 : ∀ l, 0 ≤ gm l := fun l => by unfold gm; positivity
  have hx0 := P.pos
  set t : ℝ := 3 ^ n0 / x
  have ht0 : 0 ≤ t := by positivity
  have ht : t ≤ 1 / 2 := by
    rw [div_le_iff₀ hx0]; linarith [P.three le_rfl]
  -- main term
  set S0 := ∑ a ∈ Aq lam n0 q, gm a * cn q (Ep x lam m0 E) (taoAffineOffsetZMod q a)
  have hS0 : S0 = ∑ p ∈ pairs x lam n0 m0 E q, gm p.1 * (3 ^ q * (1 / (p.2 : ℝ))) := by
    unfold pairs
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold cn
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    split_ifs <;> simp
  have hA1 : ∑ a ∈ Aq lam n0 q, gm a ≤ 1 := by
    have := sub_nonneg.mp ((abs_nonneg _).trans (law_approx (B := 1) (Aq lam n0 q)
      (fun a ha => SW_length a (Finset.mem_filter.mp ha).1) (fun _ : ZMod (3 ^ q) => (1 : ℝ))
      (fun _ => by simp)) |>.trans_eq (one_mul _))
    exact this
  have hS0' : S0 ≤ 5 := by
    calc S0 ≤ ∑ a ∈ Aq lam n0 q, gm a * 5 := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hc _)) (gm0 a)
      _ ≤ 5 := by rw [← Finset.sum_mul]; linarith
  have term : ∀ p ∈ pairs x lam n0 m0 E q, gm p.1 * (3 ^ q * (1 / (p.2 : ℝ))) ≤
      (3 : ℝ) ^ q / (2 ^ taoTupleWeight p.1 * p.2 - taoOffsetNum p.1) ∧
      (3 : ℝ) ^ q / (2 ^ taoTupleWeight p.1 * p.2 - taoOffsetNum p.1) ≤
        (1 + 2 * t) * (gm p.1 * (3 ^ q * (1 / (p.2 : ℝ)))) := by
    rintro ⟨a, M⟩ hp
    obtain ⟨ha, hM⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    simp only at ha hM ⊢
    have hlen : a.length = q := SW_length a (Finset.mem_filter.mp ha).1
    have hMx := Ep_gt P hM
    have hMp : (0 : ℝ) < M := hx0.trans hMx
    set T : ℝ := 2 ^ taoTupleWeight a
    have hT : 0 < T := by positivity
    have hC : (taoOffsetNum a : ℝ) ≤ T * 3 ^ q := by
      have := taoOffsetNum_le_two_pow_weight_mul_three_pow_length a
      rw [hlen] at this
      have h := Nat.cast_le (α := ℝ).mpr this
      push_cast at h; exact h
    have hC0 : (0 : ℝ) ≤ taoOffsetNum a := Nat.cast_nonneg _
    have h3 : (3 : ℝ) ^ q ≤ t * M := by
      calc (3 : ℝ) ^ q ≤ 3 ^ n0 := pow_le_pow_right₀ (by norm_num) hq
        _ = t * x := by simp only [t]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hMx.le ht0
    have hD : T * M * (1 - t) ≤ T * M - taoOffsetNum a := by
      have := mul_le_mul_of_nonneg_left h3 hT.le
      linarith
    have hTM : 0 < T * M := by positivity
    have hDp : 0 < T * M * (1 - t) := mul_pos hTM (by linarith)
    have eg : gm a * (3 ^ q * (1 / (M : ℝ))) = 3 ^ q / (T * M) := by
      unfold gm; simp only [T]; rw [one_div_pow]; field_simp
    rw [eg]
    constructor
    · exact div_le_div_of_nonneg_left (by positivity) (hDp.trans_le hD) (by linarith)
    · calc _ ≤ (3 : ℝ) ^ q / (T * M * (1 - t)) :=
            div_le_div_of_nonneg_left (by positivity) hDp hD
        _ = 1 / (1 - t) * (3 ^ q / (T * M)) := by rw [one_div, div_mul_eq_div_div_swap]; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ (by linarith)]; nlinarith
  have b1 : S0 ≤ ∑ p ∈ pairs x lam n0 m0 E q,
      (3 : ℝ) ^ q / (2 ^ taoTupleWeight p.1 * p.2 - taoOffsetNum p.1) := by
    rw [hS0]; exact Finset.sum_le_sum fun p hp => (term p hp).1
  have b2 : ∑ p ∈ pairs x lam n0 m0 E q,
      (3 : ℝ) ^ q / (2 ^ taoTupleWeight p.1 * p.2 - taoOffsetNum p.1) ≤ (1 + 2 * t) * S0 := by
    rw [hS0, Finset.mul_sum]; exact Finset.sum_le_sum fun p hp => (term p hp).2
  have b3 : (1 + 2 * t) * S0 ≤ S0 + 10 * t := by nlinarith
  have b4 := law_approx (Aq lam n0 q) (fun a ha => SW_length a (Finset.mem_filter.mp ha).1) _ hc
  have b5 := syrac_transfer_six P.m0_pos hmq _ 5 hc
  have b6 : ∑ X, cn q (Ep x lam m0 E) X * (zmodPowFiberAverageScale m0 q *
      syracPMFMassVector m0 (taoZModThreeProjection hmq X)) = Zq x lam m0 E := by
    rw [cn_test q _ (fun X => zmodPowFiberAverageScale m0 q *
      syracPMFMassVector m0 (taoZModThreeProjection hmq X))]
    unfold Zq zmodPowFiberAverageScale
    simp_rw [taoZModThreeProjection_natCast]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    push_cast; field_simp
  rw [b6] at b5
  have b4' := abs_le.mp b4
  have b5' := abs_le.mp b5
  rw [abs_le]
  constructor <;> linarith [b4'.1, b4'.2, b5'.1, b5'.2]

end

end CollatzConjecture.TaoTransfer

/-! # Tao, Prop 1.11: the first passage location stabilises (second half of L10)

`N` is odd in `[y, y^1.001]` with weight `1/N`; `prob y P` is the resulting probability.

* `tao_5_7`: for every set `E` there is `Q(x, E)`, not depending on `y ∈ [x^1.001, x^1.003]`, with
  `|P(Pass_x(N_y) ∈ E) - Q| ≤ C (log x)^(-1/4)`; `C` does not depend on `E`.
* `tao_1_20`: Tao's (1.20): the laws of `Pass_x(N_y)` for `y = x^α`, `y = x^(α²)`, `α = 1.001`,
  differ by at most `C (log x)^(-c)` on every event, i.e. in total variation.
* `tao_prop_1_11`: (1.19) and (1.20) together.

These are statements about logarithmically most `N`. They do not exclude divergent orbits. -/

namespace CollatzConjecture.TaoTransfer
open Erdos1135.Tao Classical

/-- Probability under the logarithmic law on the odd numbers of `[y, y^1.001]`. -/
noncomputable def prob (y : ℝ) (P : ℕ → Prop) : ℝ := logMass y P / logMass y (fun _ => True)

section
variable {x y : ℝ} {lam n0 m0 : ℕ} {E : Set ℕ}

/-- Total mass `= 0.0005 log y + O(1)`. -/
lemma mass_approx (hy0 : 0 < y) (hy : 10000 ≤ Real.log y) :
    |logMass y (fun _ => True) - 0.0005 * Real.log y| ≤ 2 := by
  obtain ⟨hM, -⟩ := window_mass hy0 hy
  rw [logMass_true]
  have hM0 : 0 < ⌈y⌉₊ := Nat.ceil_pos.mpr hy0
  have p0 : (1 : ℝ) ≤ (⌈y⌉₊ : ℝ) := by exact_mod_cast hM0
  have p1 : (1 : ℝ) ≤ (⌊y ^ (1.001 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hM0.trans_le hM
  have h := abs_le.mp (abs_Hq_sub_le 2 1 _ _ (by norm_num) hM0 hM)
  rw [Real.log_div (by linarith) (by linarith)] at h
  have i0 : 1 / (⌈y⌉₊ : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact p0
  have l2 := Real.log_two_lt_d9
  have hy1 : 1 ≤ y := by
    have := Real.add_one_le_exp (Real.log y); rw [Real.exp_log hy0] at this; linarith
  have a1 := Real.log_le_log hy0 (Nat.le_ceil y)
  have a2 : Real.log (⌈y⌉₊ : ℝ) ≤ Real.log 2 + Real.log y := by
    rw [← Real.log_mul (by norm_num) hy0.ne']
    exact Real.log_le_log (by linarith) (by linarith [Nat.ceil_lt_add_one hy0.le])
  have z0 : 0 < y ^ (1.001 : ℝ) := by positivity
  have a3 : Real.log (⌊y ^ (1.001 : ℝ)⌋₊ : ℝ) ≤ 1.001 * Real.log y := by
    rw [← Real.log_rpow hy0]; exact Real.log_le_log (by linarith) (Nat.floor_le z0.le)
  have a4 : 1.001 * Real.log y ≤ Real.log 2 + Real.log (⌊y ^ (1.001 : ℝ)⌋₊ : ℝ) := by
    rw [← Real.log_rpow hy0, ← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log z0 (by linarith [Nat.lt_floor_add_one (y ^ (1.001 : ℝ))])
  push_cast at h
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

lemma Win.big (P : Par x lam n0 m0) (W : Win x y) :
    10 ^ 6 * ((lam : ℝ) + 10) ≤ Real.log y := by
  have := P.big; have := W.lo; have := Nat.cast_nonneg (α := ℝ) lam
  linarith

/-- `#I_y = 2 H / log(4/3) + O(lam)`, `H` the total mass. -/
lemma Iy_card (P : Par x lam n0 m0) (W : Win x y) :
    |((Iy x y lam n0).card : ℝ) - 2 * logMass y (fun _ => True) / Real.log (4 / 3)| ≤
      17 * lam + 40 := by
  have hyb := W.big P
  have hlam := Nat.cast_nonneg (α := ℝ) lam
  obtain ⟨t1, t2⟩ := theta_bounds
  have l2 := Real.log_two_lt_d9; have l2' := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hll := mul_le_mul_of_nonneg_left l2.le hlam
  have hll0 : 0 ≤ (lam : ℝ) * Real.log 2 := by positivity
  have hm := abs_le.mp (mass_approx W.pos (by linarith))
  set H := logMass y (fun _ => True)
  set θ := Real.log (4 / 3)
  have hθ : 0 < θ := by linarith
  set a := Real.log y - Real.log x + (3 * lam + 4) * Real.log 2
  set b := 1.001 * Real.log y - Real.log x - (3 * lam + 4) * Real.log 2
  have hbig := P.big
  have ha0 : 0 ≤ a := by simp only [a]; linarith [W.lo]
  have hab : a ≤ b := by simp only [a, b]; linarith
  have hA0 : 0 ≤ a / θ := by positivity
  have hAB : a / θ ≤ b / θ := by gcongr
  have hset : Iy x y lam n0 = Finset.Icc ⌈a / θ⌉₊ ⌊b / θ⌋₊ := by
    ext n
    unfold Iy
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.ceil_le,
      Nat.le_floor_iff (hA0.trans hAB), div_le_iff₀ hθ, le_div_iff₀ hθ]
    constructor
    · rintro ⟨-, h1, h2⟩
      simp only [a, b]; constructor <;> linarith
    · rintro ⟨h1, h2⟩
      simp only [a, b] at h1 h2
      refine ⟨?_, by linarith, by linarith⟩
      by_contra hc
      have : (n0 : ℝ) + 1 ≤ n := by exact_mod_cast not_lt.mp hc
      have := mul_le_mul_of_nonneg_left t1 (show (0 : ℝ) ≤ n by positivity)
      linarith [P.n2, W.hi]
  have c1 := Nat.ceil_lt_add_one hA0
  have c2 := Nat.le_ceil (a / θ)
  have f1 := Nat.lt_floor_add_one (b / θ)
  have f2 := Nat.floor_le (hA0.trans hAB)
  have hle : ⌈a / θ⌉₊ ≤ ⌊b / θ⌋₊ + 1 := by
    have : (⌈a / θ⌉₊ : ℝ) < (⌊b / θ⌋₊ : ℝ) + 2 := by linarith
    have : ⌈a / θ⌉₊ < ⌊b / θ⌋₊ + 2 := by exact_mod_cast this
    omega
  rw [hset, Nat.card_Icc, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
  have e : |(b / θ - a / θ) - 2 * H / θ| ≤ 17 * lam + 39 := by
    rw [← sub_div, ← sub_div, abs_div, abs_of_pos hθ, div_le_iff₀ hθ]
    have k : |b - a - 2 * H| ≤ 4 + 2 * ((3 * lam + 4) * Real.log 2) := by
      simp only [a, b]; rw [abs_le]; constructor <;> linarith [hm.1, hm.2]
    have k2 := mul_le_mul_of_nonneg_left t1 (show (0 : ℝ) ≤ 17 * lam + 39 by positivity)
    linarith
  have e' := abs_le.mp e
  rw [abs_le]
  constructor <;> linarith [e'.1, e'.2]

/-- Error from truncating at weight `4 n0`. -/
noncomputable def g0 (n0 : ℕ) : ℝ :=
  n0 * (1 / 2 : ℝ) ^ (4 * n0) + 3 ^ n0 * (2 / 3 : ℝ) ^ (4 * n0)

/-- Chernoff error. -/
noncomputable def dv (n0 lam : ℕ) (t : ℝ) : ℝ :=
  2 * (n0 + 1) * Real.exp (2 * t ^ 2 * n0 - t * lam / 2)

lemma Aq_mass (n0 lam : ℕ) {q : ℕ} (hq : q ≤ n0) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 2) :
    1 - ∑ a ∈ Aq lam n0 q, gm a ≤ g0 n0 + dv n0 lam t := by
  have h1 := SW_mass_ge q (4 * n0)
  have h2 := dev_le q (4 * n0) lam t0 t1
  have h3 := Finset.sum_filter_add_sum_filter_not (SW q (4 * n0)) (good lam) gm
  have hq' : (q : ℝ) ≤ n0 := by exact_mod_cast hq
  have h4 : (q : ℝ) * (1 / 2 : ℝ) ^ (4 * n0) + 3 ^ q * (2 / 3 : ℝ) ^ (4 * n0) ≤ g0 n0 := by
    unfold g0
    have : (3 : ℝ) ^ q ≤ 3 ^ n0 := pow_le_pow_right₀ (by norm_num) hq
    gcongr
  have h5 : 2 * ((q : ℝ) + 1) * Real.exp (2 * t ^ 2 * q - t * lam / 2) ≤ dv n0 lam t := by
    unfold dv; gcongr
  unfold Aq
  linarith

/-- Good valuation lists have probability close to one. -/
lemma bad_mass (P : Par x lam n0 m0) (W : Win x y) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 2) :
    logMass y (fun N => ¬ good lam (vl n0 N)) ≤ logMass y (fun _ => True) *
      (dv n0 lam t + (4 * (2 ^ (4 * n0) / x) + g0 n0)) := by
  have hyb := W.big P
  have hlam := Nat.cast_nonneg (α := ℝ) lam
  obtain ⟨hM, hH⟩ := window_mass W.pos (by linarith)
  have hM0 : 0 < ⌈y⌉₊ := Nat.ceil_pos.mpr W.pos
  have hx0 := P.pos
  have hxM : x ≤ (⌈y⌉₊ : ℝ) := by
    refine le_trans ((Real.log_le_log_iff hx0 W.pos).mp ?_) (Nat.le_ceil y)
    linarith [W.lo, P.big]
  rw [logMass_true]
  have h := (abs_le.mp (prop19_log n0 (4 * n0) (fun l => ¬ good lam l) hM0 hM
    (by linarith))).2
  set H := Hq 2 1 ⌈y⌉₊ ⌊y ^ (1.001 : ℝ)⌋₊
  have h2 : ∑ as ∈ @Finset.filter _ (fun l => ¬ good lam l) (fun _ => propDecidable _)
      (SW n0 (4 * n0)), gm as ≤ dv n0 lam t := by
    unfold dv; convert dev_le n0 (4 * n0) lam t0 t1
  have h3 : 2 * (2 ^ (4 * n0) * (2 / ((⌈y⌉₊ : ℝ) * H))) ≤ 4 * (2 ^ (4 * n0) / x) := by
    have : x ≤ (⌈y⌉₊ : ℝ) * H := by nlinarith
    calc _ ≤ 2 * ((2 : ℝ) ^ (4 * n0) * (2 / x)) := by gcongr
      _ = _ := by ring
  have h4 : evMass n0 (fun l => ¬ good lam l) ⌈y⌉₊ ⌊y ^ (1.001 : ℝ)⌋₊ =
      logMass y (fun N => ¬ good lam (vl n0 N)) := rfl
  rw [h4] at h
  have h5 : logMass y (fun N => ¬ good lam (vl n0 N)) / H ≤
      dv n0 lam t + (4 * (2 ^ (4 * n0) / x) + g0 n0) := by
    unfold g0; linarith
  rw [div_le_iff₀ (by linarith)] at h5
  linarith

/-- **(5.7) with all errors explicit.** -/
theorem prob_pass_approx (P : Par x lam n0 m0) (W : Win x y) (E : Set ℕ) {t : ℝ} (t0 : 0 < t)
    (t1 : t ≤ 1 / 2) :
    |prob y (fun N => pass x N ∈ E) - 2 * Zq x lam m0 E / Real.log (4 / 3)| ≤
      (93 * lam + 220) * (4000 / Real.log x) +
      200 * (10 * (3 ^ n0 / x) + 5 * (g0 n0 + dv n0 lam t) +
        5 * ((Erdos1135.ND.PositiveDensity.explicitSyracuseMixingCoefficient : ℝ) / (m0 : ℝ) ^ 6)) +
      (dv n0 lam t + (4 * (2 ^ (4 * n0) / x) + g0 n0)) := by
  have hyb := W.big P
  have hlam := Nat.cast_nonneg (α := ℝ) lam
  have hbig := P.big
  have hm := abs_le.mp (mass_approx W.pos (by linarith))
  obtain ⟨z0, z5⟩ := Zq_bounds (E := E) P
  have hI := abs_le.mp (Iy_card P W)
  have hbad := bad_mass P W t0 t1
  obtain ⟨lo, up⟩ := passage_approx P W E
  have hx0 := P.pos
  have hθ : 0 < Real.log (4 / 3) := by linarith [theta_bounds.1]
  set H := logMass y (fun _ => True)
  set Z := Zq x lam m0 E
  set θ := Real.log (4 / 3)
  set I := Iy x y lam n0
  set β := dv n0 lam t + (4 * (2 ^ (4 * n0) / x) + g0 n0)
  set δ := 10 * (3 ^ n0 / x) + 5 * (g0 n0 + dv n0 lam t) +
        5 * ((Erdos1135.ND.PositiveDensity.explicitSyracuseMixingCoefficient : ℝ) / (m0 : ℝ) ^ 6)
  have hL : 0 < Real.log x := by linarith
  have hH : Real.log x / 4000 ≤ H := by linarith [hm.1, W.lo]
  have hHp : 0 < H := by linarith
  have hg0 : 0 ≤ g0 n0 := by unfold g0; positivity
  have hdv : 0 ≤ dv n0 lam t := by unfold dv; positivity
  have hδ : 0 ≤ δ := by positivity
  have hβ : 0 ≤ β := by positivity
  have each : ∀ n ∈ I, |logMass y (Bn x lam m0 E n) - Z| ≤ δ := fun n hn => by
    have hn0 : n ≤ n0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
    have := mass_Bn_approx (E := E) P W hn
    have := Aq_mass n0 lam (show n - m0 ≤ n0 by omega) t0 t1
    simp only [δ]; linarith
  have hs : |∑ n ∈ I, logMass y (Bn x lam m0 E n) - I.card * Z| ≤ I.card * δ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum each).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have hs' := abs_le.mp hs
  have hIc : (I.card : ℝ) ≤ 200 * H := by
    have h1 : I.card ≤ n0 + 1 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_range]
    have h2 : (I.card : ℝ) ≤ n0 + 1 := by exact_mod_cast h1
    linarith [P.n1]
  have hIδ := mul_le_mul_of_nonneg_right hIc hδ
  have k1 : I.card * Z ≤ 2 * H / θ * Z + 5 * (17 * lam + 40) := by
    have a := mul_le_mul_of_nonneg_right hI.2 z0
    have b := mul_le_mul_of_nonneg_left z5 (show (0 : ℝ) ≤ 17 * lam + 40 by positivity)
    linarith
  have k2 : 2 * H / θ * Z ≤ I.card * Z + 5 * (17 * lam + 40) := by
    have a := mul_le_mul_of_nonneg_right hI.1 z0
    have b := mul_le_mul_of_nonneg_left z5 (show (0 : ℝ) ≤ 17 * lam + 40 by positivity)
    linarith
  have key : |logMass y (fun N => pass x N ∈ E) - 2 * H / θ * Z| ≤
      (93 * lam + 220) + 200 * H * δ + H * β := by
    have := mul_nonneg hHp.le hβ
    rw [abs_le]
    constructor <;> linarith [hs'.1, hs'.2]
  have e : prob y (fun N => pass x N ∈ E) - 2 * Z / θ =
      (logMass y (fun N => pass x N ∈ E) - 2 * H / θ * Z) / H := by
    have hne := hHp.ne'
    change logMass y (fun N => pass x N ∈ E) / H - 2 * Z / θ = _
    field_simp
  rw [e, abs_div, abs_of_pos hHp, div_le_iff₀ hHp]
  refine key.trans ?_
  have h4 : 1 ≤ 4000 / Real.log x * H := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]; linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 93 * lam + 220 by positivity)
  linarith

end

/-! ### Choice of parameters -/

lemma le_sqrt_of_log {x s z : ℝ} (hx : 0 < x) (hz : 0 < z) (hs : 0 < s)
    (h : Real.log z ≤ Real.log x / 2) (hL : s ≤ Real.log x / 2) : z / x ≤ 1 / s := by
  have hq : 0 < √x := Real.sqrt_pos.mpr hx
  have h1 : z ≤ √x := by
    rw [← Real.log_le_log_iff hz hq, Real.log_sqrt hx.le]; exact h
  have h2 : s ≤ √x := by
    have := Real.log_le_sub_one_of_pos hq
    rw [Real.log_sqrt hx.le] at this; linarith
  rw [div_le_div_iff₀ hx hs, one_mul]
  calc z * s ≤ √x * √x := mul_le_mul h1 h2 hs.le hq.le
    _ = x := Real.mul_self_sqrt hx.le

/-- **Tao (5.7).** -/
theorem tao_5_7 : ∃ C L0 : ℝ, 0 < C ∧ 0 < L0 ∧ ∀ x : ℝ, 0 < x → L0 ≤ Real.log x → ∀ E : Set ℕ,
    ∃ Q : ℝ, ∀ y : ℝ, Win x y →
      |prob y (fun N => pass x N ∈ E) - Q| ≤ C * Real.log x ^ (-(1 / 4) : ℝ) := by
  set K : ℝ := (Erdos1135.ND.PositiveDensity.explicitSyracuseMixingCoefficient : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  refine ⟨376000 + 200 * (10 + 5 * (3 + 7) + 5 * K) + (7 + (4 + 3)), (2 * 10 ^ 6) ^ 4,
    by positivity, by positivity, fun x hx hL E => ?_⟩
  set L := Real.log x
  have hLp : 0 < L := lt_of_lt_of_le (by positivity) hL
  set s := L ^ (1 / 4 : ℝ)
  have hsp : 0 < s := by positivity
  have hs4 : s ^ 4 = L := by
    simp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le]; norm_num
  have hs : 2 * 10 ^ 6 ≤ s := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hsp.le ?_
    rw [hs4]; exact hL
  have hr : L ^ (-(1 / 4) : ℝ) = 1 / s := by
    rw [Real.rpow_neg hLp.le]; exact (one_div s).symm
  have s1 : 1 ≤ s := by linarith
  have hs2 : 4 * 10 ^ 12 ≤ s ^ 2 := by nlinarith
  have hs3 : 8 * 10 ^ 18 ≤ s ^ 3 := by nlinarith
  have hss : 10 ^ 18 * s ≤ L := by rw [← hs4]; nlinarith
  set lam := ⌈s ^ 3⌉₊
  have lam1 : s ^ 3 ≤ (lam : ℝ) := Nat.le_ceil _
  have lam2 : (lam : ℝ) ≤ s ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  set n0 := ⌊L / 40⌋₊
  set m0 := ⌊L / 1000⌋₊
  have n1 : (n0 : ℝ) ≤ L / 40 := Nat.floor_le (by positivity)
  have n2 : L / 40 < n0 + 1 := Nat.lt_floor_add_one _
  have m1 : (m0 : ℝ) ≤ L / 1000 := Nat.floor_le (by positivity)
  have m2 : L / 1000 < m0 + 1 := Nat.lt_floor_add_one _
  have P : Par x lam n0 m0 := ⟨hx, by linarith, by linarith, by linarith, by linarith, by
    have : L = s * s ^ 3 := by rw [← hs4]; ring
    change 10 ^ 6 * ((lam : ℝ) + 10) ≤ L
    nlinarith⟩
  refine ⟨2 * Zq x lam m0 E / Real.log (4 / 3), fun y W => ?_⟩
  have t1 : 1 / s ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine (prob_pass_approx P W E (t := 1 / s) (by positivity) t1).trans ?_
  rw [hr]
  have hn0s : s ≤ n0 := by linarith
  have hm0s : s ≤ m0 := by linarith
  have l2 := Real.log_two_lt_d9; have l2' := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have b1 : (93 * lam + 220) * (4000 / L) ≤ 376000 * (1 / s) := by
    rw [mul_div_assoc', mul_one_div, div_le_div_iff₀ hLp hsp, ← hs4]
    have : (93 * (lam : ℝ) + 220) ≤ 94 * s ^ 3 := by linarith
    calc _ ≤ 94 * s ^ 3 * 4000 * s := by gcongr
      _ = _ := by ring
  have b2 : (3 : ℝ) ^ n0 / x ≤ 1 / s := by
    refine le_sqrt_of_log hx (by positivity) hsp ?_ (by change s ≤ L / 2; linarith)
    change _ ≤ L / 2
    rw [Real.log_pow, log_three]
    have := mul_le_mul_of_nonneg_left (show 2 * Real.log 2 - Real.log (4 / 3) ≤ 2 by
      linarith [theta_bounds.1]) (Nat.cast_nonneg (α := ℝ) n0)
    linarith
  have b3 : (2 : ℝ) ^ (4 * n0) / x ≤ 1 / s := by
    refine le_sqrt_of_log hx (by positivity) hsp ?_ (by change s ≤ L / 2; linarith)
    change _ ≤ L / 2
    rw [Real.log_pow]; push_cast
    have := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith)
      (Nat.cast_nonneg (α := ℝ) n0)
    linarith
  have hn0p : (0 : ℝ) < n0 := by linarith
  have b4 : g0 n0 ≤ 3 * (1 / s) := by
    have i : 1 / (n0 : ℝ) ≤ 1 / s := one_div_le_one_div_of_le hsp hn0s
    have h1 : (n0 : ℝ) ≤ 2 ^ n0 := by exact_mod_cast (Nat.lt_two_pow_self (n := n0)).le
    have c1 : (n0 : ℝ) * (1 / 2 : ℝ) ^ (4 * n0) ≤ 1 / n0 := by
      have h2 : (1 : ℝ) ≤ 2 ^ n0 := one_le_pow₀ (by norm_num)
      rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) hn0p, one_mul,
        show 4 * n0 = n0 + n0 + (n0 + n0) by ring, pow_add, pow_add]
      calc (n0 : ℝ) * n0 ≤ 2 ^ n0 * 2 ^ n0 := by gcongr
        _ ≤ 2 ^ n0 * 2 ^ n0 * (2 ^ n0 * 2 ^ n0) :=
          le_mul_of_one_le_right (by positivity) (by nlinarith)
    have c2 : (3 : ℝ) ^ n0 * (2 / 3 : ℝ) ^ (4 * n0) ≤ 2 * (1 / n0) := by
      have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 11 / 16 by norm_num) n0
      have e : (3 : ℝ) ^ n0 * (2 / 3 : ℝ) ^ (4 * n0) = 1 / (1 + 11 / 16) ^ n0 := by
        rw [pow_mul, ← mul_pow, ← one_div_pow]; norm_num
      rw [e, mul_one_div, div_le_div_iff₀ (by positivity) hn0p]
      linarith
    unfold g0; linarith
  have b5 : K / (m0 : ℝ) ^ 6 ≤ K * (1 / s) := by
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hsp ?_) hK
    exact hm0s.trans (le_self_pow₀ (by linarith) (by norm_num))
  have b6 : dv n0 lam (1 / s) ≤ 7 * (1 / s) := by
    have h1 : 2 * (1 / s) ^ 2 * n0 - 1 / s * lam / 2 ≤ -(9 / 20 * s ^ 2) := by
      have a : 2 * (1 / s) ^ 2 * n0 ≤ s ^ 2 / 20 := by
        calc _ ≤ 2 * (1 / s) ^ 2 * (s ^ 4 / 40) := by rw [hs4]; gcongr
          _ = _ := by field_simp; ring
      have b : s ^ 2 ≤ 1 / s * lam := by
        calc s ^ 2 = 1 / s * s ^ 3 := by field_simp
          _ ≤ _ := by gcongr
      linarith
    have h2 := Real.pow_div_factorial_le_exp (9 / 20 * s ^ 2) (by positivity) 3
    have h3 : Real.exp (2 * (1 / s) ^ 2 * n0 - 1 / s * lam / 2) ≤ 70 / s ^ 6 := by
      refine (Real.exp_le_exp.mpr h1).trans ?_
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      norm_num [Nat.factorial] at h2
      nlinarith [pow_pos hsp 6]
    unfold dv
    calc _ ≤ (s ^ 4 / 10) * (70 / s ^ 6) := by
          refine mul_le_mul ?_ h3 (Real.exp_pos _).le (by positivity)
          rw [hs4]; linarith
      _ = 7 * (1 / s ^ 2) := by field_simp; norm_num
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hsp ?_) (by norm_num)
          exact le_self_pow₀ s1 (by norm_num)
  linarith

lemma prob_mem (y : ℝ) (P : ℕ → Prop) : 0 ≤ prob y P ∧ prob y P ≤ 1 := by
  have h : ∀ P, 0 ≤ logMass y P := fun P => Finset.sum_nonneg fun _ _ => by positivity
  exact ⟨div_nonneg (h _) (h _), div_le_one_of_le₀ (logMass_mono y fun _ _ => trivial) (h _)⟩

/-- **Tao (1.20).** -/
theorem tao_1_20 : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ E : Set ℕ,
    |prob (x ^ (1.001 : ℝ)) (fun N => pass x N ∈ E) -
      prob (x ^ ((1.001 : ℝ) ^ 2)) (fun N => pass x N ∈ E)| ≤ C * Real.log x ^ (-c) := by
  obtain ⟨C, L0, hC, hL0, h⟩ := tao_5_7
  refine ⟨1 / 4, 2 * C + L0 ^ (1 / 4 : ℝ), by norm_num, by positivity, fun x hx E => ?_⟩
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hr : 0 < Real.log x ^ (-(1 / 4) : ℝ) := by positivity
  by_cases hbig : L0 ≤ Real.log x
  · obtain ⟨Q, hQ⟩ := h x hx0 hbig E
    have w : ∀ b : ℝ, 1.001 ≤ b → b ≤ 1.003 → Win x (x ^ b) := fun b h1 h2 =>
      ⟨by positivity, by rw [Real.log_rpow hx0]; gcongr, by rw [Real.log_rpow hx0]; gcongr⟩
    have a := abs_le.mp (hQ _ (w 1.001 le_rfl (by norm_num)))
    have b := abs_le.mp (hQ _ (w (1.001 ^ 2) (by norm_num) (by norm_num)))
    have : 0 ≤ L0 ^ (1 / 4 : ℝ) * Real.log x ^ (-(1 / 4) : ℝ) := by positivity
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  · have a := prob_mem (x ^ (1.001 : ℝ)) (fun N => pass x N ∈ E)
    have b := prob_mem (x ^ ((1.001 : ℝ) ^ 2)) (fun N => pass x N ∈ E)
    have k : 1 ≤ L0 ^ (1 / 4 : ℝ) * Real.log x ^ (-(1 / 4) : ℝ) := by
      rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hL.le (not_le.mp hbig).le (by norm_num)
    have : 0 ≤ 2 * C * Real.log x ^ (-(1 / 4) : ℝ) := by positivity
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **Tao, Prop 1.11** (`α = 1.001`): (1.19) and (1.20). -/
theorem tao_prop_1_11 : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    (∀ y ∈ ({x ^ (1.001 : ℝ), x ^ ((1.001 : ℝ) ^ 2)} : Set ℝ),
      prob y (fun N => ∀ n : ℕ, x < (syracuse^[n]) N) ≤ C * x ^ (-c)) ∧
    ∀ E : Set ℕ, |prob (x ^ (1.001 : ℝ)) (fun N => pass x N ∈ E) -
      prob (x ^ ((1.001 : ℝ) ^ 2)) (fun N => pass x N ∈ E)| ≤ C * Real.log x ^ (-c) := by
  obtain ⟨c1, C1, hc1, hC1, h1⟩ := tao_1_19'
  obtain ⟨c2, C2, hc2, hC2, h2⟩ := tao_1_20
  -- a common exponent, small enough for both; `log x` may be `< 1`
  refine ⟨min c1 c2, C1 + C2 * (1 + (Real.log 2) ^ (-c2)), lt_min hc1 hc2, by positivity,
    fun x hx => ⟨fun y hy => ?_, fun E => ?_⟩⟩
  · have hx1 : 1 ≤ x := by linarith
    have nn : 0 ≤ logMass y (fun _ => True) := Finset.sum_nonneg fun _ _ => by positivity
    have a : prob y (fun N => ∀ n : ℕ, x < (syracuse^[n]) N) ≤ C1 * x ^ (-c1) :=
      div_le_of_le_mul₀ nn (by positivity) (h1 x hx1 y hy)
    have b : x ^ (-c1) ≤ x ^ (-min c1 c2) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (min_le_left _ _))
    refine a.trans (mul_le_mul ?_ b (by positivity) (by positivity))
    have : 0 ≤ C2 * (1 + Real.log 2 ^ (-c2)) := by positivity
    linarith
  · have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hL : 0 < Real.log x := l2.trans_le hl
    have u : 0 < Real.log 2 ^ (-c2) := by positivity
    have v : 0 < Real.log x ^ (-min c1 c2) := by positivity
    have w : Real.log x ^ (-c2) ≤ (1 + Real.log 2 ^ (-c2)) * Real.log x ^ (-min c1 c2) := by
      rcases le_total 1 (Real.log x) with h | h
      · have := Real.rpow_le_rpow_of_exponent_le h (neg_le_neg (min_le_right c1 c2))
        nlinarith [mul_pos u v]
      · have a := Real.rpow_le_rpow_of_nonpos l2 hl (neg_nonpos.mpr hc2.le)
        have b : 1 ≤ Real.log x ^ (-min c1 c2) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hL h (neg_nonpos.mpr (lt_min hc1 hc2).le)
        nlinarith
    calc _ ≤ C2 * Real.log x ^ (-c2) := h2 x hx E
      _ ≤ C2 * ((1 + Real.log 2 ^ (-c2)) * Real.log x ^ (-min c1 c2)) := by gcongr
      _ ≤ _ := by nlinarith [mul_pos hC1 v]

end CollatzConjecture.TaoTransfer
