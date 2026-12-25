import Mathlib
import Collatz.Community.Ledger.TaoProp78Depth

/-! # Tao's Proposition 7.8 with a sloped boundary and a block-depth hypothesis

Part lean-ea034eab2e35. `SlopedProp78Fails.sloped_prop78_false` (Pandoro367) shows that the sloped
form of `TaoWalk.tao_prop78` is false; with the block-depth clause `5 (l - y') < 16 (x + K - x')`
(the conclusion of `TaoFourierDecay.depth_lt`) it holds: `sloped_prop78_depth`. Paper plan:
n-8260c26c5e (Pandoro372, who also landed the strip-free core `TaoProp78Depth.tao_prop78_depth`).

**Proof.** Put `e = x + K`, `T = α x + β`.
* `blk_top_le`: two `5`-collared blocks sharing a point have the same top row (from `blk_sub`).
* `BadW Bad x e`: the union of the blocks of `Bad` whose window points all satisfy the depth clause.
  It lies in `Bad`, every point of it lies in a `BadW`-block (`badW_blocks`), so
  `tao_prop78_depth` applies to it.
* `bad_in_badW`: on `D = {x ≤ a < e, c + (16/5)(e - a) ≤ T}` every point of `Bad` is in `BadW`
  (the hypothesis at the point gives `l < T`, so the whole window part of its block lies below the
  line; the hypothesis there and `blk_top_le` give the depth clause with the same `l`).
* In Lean coordinates the walk weight at `(a, c)` tests `¬ Bad a c` (`WB`), so the weights for `Bad`
  and `BadW` agree on `D`; the `K` weights sit in the columns `x, …, x + K - 1`, inside the window.
* `qrec_compare`: `Q^w_k ≤ Q^{w'}_k + Φ_k` when `w = w'` on `P` inside a column window, `Φ ≥ 1` off
  `P` there, and `Φ` is a supersolution of the walk.
* `Phi`: `Φ_k(a, c) = 9^k (3/2)^(c + (16/5)(e - a) - T - (16/5) k)`; since `E (3/2)^b = 9` for the
  Pascal law it is an exact solution (`phi_step`), it is `≥ 1` off `D` (`phi_ge_one`), and at the
  start `y ≤ T - 8K` gives `Φ_K(x, y) ≤ (9 (2/3)^8)^K ≈ 0.351^K` (`phi_start`).
* `tail_bound`: `sup_K K^A r^K < ∞` for `0 ≤ r < 1`.

Collatz is not proved and `noNontrivialCycle`, `noDivergentOrbit` are not discharged. -/

namespace CollatzConjecture.SlopedProp78Depth
open Real CollatzConjecture.TaoGeom CollatzConjecture.TaoWalk

/-! ### Geometry of blocks -/

/-- Two blocks (collar `5`) sharing a point: the second's top row is at most the first's. -/
theorem blk_top_le {Bad : ℤ → ℤ → Prop} {j1 l1 j2 l2 : ℤ} {u1 u2 : ℝ}
    (B1 : Blk Bad 5 j1 l1 u1) (B2 : Blk Bad 5 j2 l2 u2) {x y : ℤ}
    (h1 : Tri j1 l1 u1 x y) (h2 : Tri j2 l2 u2 x y) : l2 ≤ l1 := by
  have hs := blk_sub B1 B2 (by norm_num) h1 h2
  have h2' := tri_iff.mp h2
  have htop : Tri j2 l2 u2 x l2 := tri_mono B2.pos.le h2 h2'.1 le_rfl h2'.2.1 le_rfl
  exact (tri_iff.mp (hs x l2 htop)).2.1

/-- The blocks of `Bad` whose points in the window `x ≤ a' < e` all satisfy the depth clause. -/
def BadW (Bad : ℤ → ℤ → Prop) (x e : ℤ) (a c : ℤ) : Prop :=
  ∃ j l : ℤ, ∃ u : ℝ, Blk Bad 5 j l u ∧ Tri j l u a c ∧
    ∀ a' c', Tri j l u a' c' → x ≤ a' → a' < e → 5 * (l - c') < 16 * (e - a')

theorem badW_sub {Bad : ℤ → ℤ → Prop} {x e a c : ℤ} (h : BadW Bad x e a c) : Bad a c := by
  obtain ⟨j, l, u, B, hT, -⟩ := h
  exact B.sub a c hT

/-- `BadW` meets the hypothesis of `tao_prop78_depth` with window start `x`. -/
theorem badW_blocks (Bad : ℤ → ℤ → Prop) (x e : ℤ) :
    ∀ a c, BadW Bad x e a c → ∃ j l : ℤ, ∃ u : ℝ, Blk (BadW Bad x e) 5 j l u ∧ Tri j l u a c ∧
      (x ≤ a → a < e → 5 * (l - c) < 16 * (e - a)) := by
  intro a c h
  obtain ⟨j, l, u, B, hT, hdep⟩ := h
  refine ⟨j, l, u, ⟨B.pos, fun a' c' h' => ⟨j, l, u, B, h', hdep⟩, ?_⟩, hT,
    fun h1 h2 => hdep a c hT h1 h2⟩
  intro a' c' a0 c0 h0 hx hy hb
  exact B.collar a' c' a0 c0 h0 hx hy (badW_sub hb)

/-- On `D = {x ≤ a < e, c + (16/5)(e - a) ≤ αx + β}` every point of `Bad` lies in `BadW`. -/
theorem bad_in_badW {Bad : ℤ → ℤ → Prop} {α β : ℝ} (hα : 3 ≤ α) {x e : ℤ}
    (hyp : ∀ x' y' : ℤ, Bad x' y' → x ≤ x' → x' < e → (y' : ℝ) < α * x' + β →
      ∃ j l : ℤ, ∃ u : ℝ, Blk Bad 5 j l u ∧ Tri j l u x' y' ∧ 5 * (l - y') < 16 * (e - x'))
    {a c : ℤ} (hb : Bad a c) (hxa : x ≤ a) (hae : a < e)
    (hD : (c : ℝ) + 16 / 5 * ((e : ℝ) - a) ≤ α * x + β) : BadW Bad x e a c := by
  have haeR : (a : ℝ) + 1 ≤ e := by exact_mod_cast (show a + 1 ≤ e by omega)
  have hline : ∀ a' : ℤ, x ≤ a' → α * x + β ≤ α * a' + β := fun a' h => by
    have : (x : ℝ) ≤ a' := by exact_mod_cast h
    nlinarith
  obtain ⟨j, l, u, B, hT, hdep⟩ := hyp a c hb hxa hae (by linarith [hline a hxa])
  have hlT : (l : ℝ) < α * x + β := by
    have h5 : ((5 * (l - c) : ℤ) : ℝ) < ((16 * (e - a) : ℤ) : ℝ) := by exact_mod_cast hdep
    push_cast at h5
    linarith
  refine ⟨j, l, u, B, hT, fun a' c' hT' hxa' hae' => ?_⟩
  have hc'l : c' ≤ l := (tri_iff.mp hT').2.1
  have hc'R : (c' : ℝ) ≤ l := by exact_mod_cast hc'l
  obtain ⟨j2, l2, u2, B2, hT2, hdep2⟩ :=
    hyp a' c' (B.sub a' c' hT') hxa' hae' (by linarith [hline a' hxa'])
  have hll2 : l ≤ l2 := blk_top_le B2 B hT2 hT'
  omega

/-- The walk weights for `Bad` and `Bad'` agree at `(a, c)` when `Bad a c ↔ Bad' a c`. -/
theorem wt_congr {Bad Bad' : ℤ → ℤ → Prop} (lam : ℝ) {a c : ℤ} (h : Bad a c ↔ Bad' a c)
    (b : ℕ) : wt (WB Bad) lam a c b = wt (WB Bad') lam a c b := by
  have e1 : WB Bad (a + 1) (c + 3) ↔ WB Bad' (a + 1) (c + 3) := by
    simp only [WB, add_sub_cancel_right]
    exact not_congr h
  unfold wt
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; tauto)

/-! ### Comparison of two walks -/

/-- **Comparison.** If `w = w'` on `P` inside the column window `[lo, hi)`, `Φ ≥ 0`, `Φ ≥ 1` off
`P` in the window, and `Φ` is a solution of the walk, then `Q^w_k ≤ Q^{w'}_k + Φ_k` for starts
`lo ≤ a` with `a + k ≤ hi`. -/
theorem qrec_compare {w w' : ℤ → ℤ → ℕ → ℝ} (hw0 : ∀ a c b, 0 ≤ w a c b)
    (hw1 : ∀ a c b, w a c b ≤ 1) (hw'0 : ∀ a c b, 0 ≤ w' a c b) (hw'1 : ∀ a c b, w' a c b ≤ 1)
    {P : ℤ → ℤ → Prop} {lo hi : ℤ}
    (hagree : ∀ a c b, lo ≤ a → a < hi → P a c → w a c b = w' a c b)
    (Φ : ℕ → ℤ → ℤ → ℝ) (hΦ0 : ∀ k a c, 0 ≤ Φ k a c)
    (hΦ1 : ∀ k a c, lo ≤ a → a < hi → ¬ P a c → 1 ≤ Φ (k + 1) a c)
    (hΦstep : ∀ k a c, HasSum (fun b : ℕ => pas b * Φ k (a + 1) (c + b)) (Φ (k + 1) a c)) :
    ∀ (k : ℕ) (a c : ℤ), lo ≤ a → a + (k : ℤ) ≤ hi →
      Qrec w (fun _ _ => 1) k a c ≤ Qrec w' (fun _ _ => 1) k a c + Φ k a c := by
  have hb := Qrec_bounds hw0 hw1 (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  have hb' := Qrec_bounds hw'0 hw'1 (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  intro k
  induction k with
  | zero =>
    intro a c _ _
    show (1 : ℝ) ≤ 1 + Φ 0 a c
    linarith [hΦ0 0 a c]
  | succ k ih =>
    intro a c hla hak
    have hah : a < hi := by omega
    by_cases hP : P a c
    · show Ex (fun b => w a c b * Qrec w (fun _ _ => 1) k (a + 1) (c + b)) ≤
        Ex (fun b => w' a c b * Qrec w' (fun _ _ => 1) k (a + 1) (c + b)) + Φ (k + 1) a c
      unfold Ex
      have hs1 : Summable fun b : ℕ =>
          pas b * (w a c b * Qrec w (fun _ _ => 1) k (a + 1) (c + b)) :=
        summable_mul (C := 1) (fun b => by
          rw [abs_of_nonneg (mul_nonneg (hw0 _ _ _) (hb _ _ _).1)]
          exact mul_le_one₀ (hw1 _ _ _) (hb _ _ _).1 (hb _ _ _).2)
      have hs2 : Summable fun b : ℕ =>
          pas b * (w' a c b * Qrec w' (fun _ _ => 1) k (a + 1) (c + b)) :=
        summable_mul (C := 1) (fun b => by
          rw [abs_of_nonneg (mul_nonneg (hw'0 _ _ _) (hb' _ _ _).1)]
          exact mul_le_one₀ (hw'1 _ _ _) (hb' _ _ _).1 (hb' _ _ _).2)
      refine hasSum_le (fun b => ?_) hs1.hasSum (hs2.hasSum.add (hΦstep k a c))
      beta_reduce
      have hih := ih (a + 1) (c + b) (by omega) (by omega)
      rw [hagree a c b hla hah hP]
      have hwb0 := hw'0 a c b
      have hwb1 := hw'1 a c b
      have hΦb := hΦ0 k (a + 1) (c + b)
      have hpb := pas_nonneg b
      calc pas b * (w' a c b * Qrec w (fun _ _ => 1) k (a + 1) (c + b))
          ≤ pas b * (w' a c b * (Qrec w' (fun _ _ => 1) k (a + 1) (c + b) +
              Φ k (a + 1) (c + b))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hih hwb0) hpb
        _ ≤ pas b * (w' a c b * Qrec w' (fun _ _ => 1) k (a + 1) (c + b)) +
              pas b * Φ k (a + 1) (c + b) := by
            nlinarith [mul_nonneg hpb hΦb, mul_le_mul_of_nonneg_left hwb1 (mul_nonneg hpb hΦb)]
    · have h1 := (hb (k + 1) a c).2
      have h2 := hΦ1 k a c hla hah hP
      have h3 := (hb' (k + 1) a c).1
      linarith

/-! ### The exit potential -/

/-- `Φ_k(a, c) = 9^k (3/2)^(c + (16/5)(e - a) - T - (16/5) k)`. -/
noncomputable def Phi (e : ℤ) (T : ℝ) (k : ℕ) (a c : ℤ) : ℝ :=
  9 ^ k * (3 / 2 : ℝ) ^ ((c : ℝ) + 16 / 5 * ((e : ℝ) - a) - T - 16 / 5 * (k : ℝ))

theorem phi_nonneg (e : ℤ) (T : ℝ) (k : ℕ) (a c : ℤ) : 0 ≤ Phi e T k a c := by
  unfold Phi
  positivity

/-- `Φ` solves the walk exactly: `E Φ_k(a + 1, c + b) = Φ_{k+1}(a, c)`. -/
theorem phi_step (e : ℤ) (T : ℝ) (k : ℕ) (a c : ℤ) :
    HasSum (fun b : ℕ => pas b * Phi e T k (a + 1) (c + b)) (Phi e T (k + 1) a c) := by
  set E : ℝ := (c : ℝ) + 16 / 5 * ((e : ℝ) - a) - T - 16 / 5 * ((k + 1 : ℕ) : ℝ) with hE
  have hmgf := (hasSum_pas_mgf (z := 3 / 2) (by norm_num) (by norm_num)).mul_left
    (9 ^ k * (3 / 2 : ℝ) ^ E)
  have hterm : ∀ b : ℕ, pas b * Phi e T k (a + 1) (c + b) =
      9 ^ k * (3 / 2 : ℝ) ^ E * (pas b * (3 / 2 : ℝ) ^ b) := by
    intro b
    have hP : Phi e T k (a + 1) (c + b) = 9 ^ k * (3 / 2 : ℝ) ^ (E + (b : ℝ)) := by
      unfold Phi
      congr 2
      rw [hE]
      push_cast
      ring
    rw [hP, Real.rpow_add (by norm_num), Real.rpow_natCast]
    ring
  have h9 : ((3 / 2 : ℝ) ^ 2 / (2 - 3 / 2) ^ 2) = 9 := by norm_num
  have hval : 9 ^ k * (3 / 2 : ℝ) ^ E * ((3 / 2 : ℝ) ^ 2 / (2 - 3 / 2) ^ 2) =
      Phi e T (k + 1) a c := by
    unfold Phi
    rw [← hE, h9, pow_succ]
    ring
  rw [← hval]
  convert hmgf using 1
  funext b
  exact hterm b

/-- Off `D`, `Φ_{k+1} ≥ 1`. -/
theorem phi_ge_one {e : ℤ} {T : ℝ} (k : ℕ) {a c : ℤ}
    (h : ¬ ((c : ℝ) + 16 / 5 * ((e : ℝ) - a) ≤ T)) : 1 ≤ Phi e T (k + 1) a c := by
  unfold Phi
  have h' := lt_of_not_ge h
  have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : (3 / 2 : ℝ) ^ (-4 * ((k + 1 : ℕ) : ℝ)) ≤
      (3 / 2 : ℝ) ^ ((c : ℝ) + 16 / 5 * ((e : ℝ) - a) - T - 16 / 5 * ((k + 1 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h4 : (3 / 2 : ℝ) ^ (-4 : ℝ) = 16 / 81 := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have h2 : (3 / 2 : ℝ) ^ (-4 * ((k + 1 : ℕ) : ℝ)) = (16 / 81 : ℝ) ^ (k + 1) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, h4]
  have h3 : (1 : ℝ) ≤ 9 ^ (k + 1) * (16 / 81 : ℝ) ^ (k + 1) := by
    rw [← mul_pow]
    exact one_le_pow₀ (by norm_num)
  calc (1 : ℝ) ≤ 9 ^ (k + 1) * (16 / 81 : ℝ) ^ (k + 1) := h3
    _ = 9 ^ (k + 1) * (3 / 2 : ℝ) ^ (-4 * ((k + 1 : ℕ) : ℝ)) := by rw [h2]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- At the start (`y ≤ T - 8K`): `Φ_K(x, y) ≤ (9 (2/3)^8)^K`. -/
theorem phi_start {e : ℤ} {T : ℝ} {K : ℕ} {x y : ℤ} (hxe : x + K = e)
    (hy : (y : ℝ) ≤ T - 8 * K) : Phi e T K x y ≤ (9 * (2 / 3 : ℝ) ^ 8) ^ K := by
  unfold Phi
  have hexp : (y : ℝ) + 16 / 5 * ((e : ℝ) - x) - T - 16 / 5 * (K : ℝ) = (y : ℝ) - T := by
    have h : (e : ℝ) - x = K := by
      rw [← hxe]
      push_cast
      ring
    rw [h]
    ring
  rw [hexp]
  have h1 : (3 / 2 : ℝ) ^ ((y : ℝ) - T) ≤ (3 / 2 : ℝ) ^ (-((8 * K : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have h2 : (3 / 2 : ℝ) ^ (-((8 * K : ℕ) : ℝ)) = ((2 / 3 : ℝ) ^ 8) ^ K := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← pow_mul, ← inv_pow]
    norm_num
  calc 9 ^ K * (3 / 2 : ℝ) ^ ((y : ℝ) - T) ≤ 9 ^ K * (3 / 2 : ℝ) ^ (-((8 * K : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (9 * (2 / 3 : ℝ) ^ 8) ^ K := by rw [h2, mul_pow]

/-- `sup_{K ≥ 1} K^A r^K < ∞` for `0 ≤ r < 1`. -/
theorem tail_bound {A r : ℝ} (hA : 0 ≤ A) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ Ct : ℝ, ∀ K : ℕ, 1 ≤ K → (K : ℝ) ^ A * r ^ K ≤ Ct := by
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (⌈A⌉₊) * r ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one _ (by rw [abs_of_nonneg hr0]; exact hr1)
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp (h1.eventually (ge_mem_nhds one_pos))
  refine ⟨(K0 : ℝ) ^ A + 1, fun K hK => ?_⟩
  have hK0A : 0 ≤ (K0 : ℝ) ^ A := rpow_nonneg (Nat.cast_nonneg _) A
  have hrK : r ^ K ≤ 1 := pow_le_one₀ hr0 hr1.le
  have hKA0 : 0 ≤ (K : ℝ) ^ A := rpow_nonneg (Nat.cast_nonneg _) A
  rcases Nat.lt_or_ge K K0 with h | h
  · have hKA : (K : ℝ) ^ A ≤ (K0 : ℝ) ^ A :=
      rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h.le) hA
    have : (K : ℝ) ^ A * r ^ K ≤ (K : ℝ) ^ A := mul_le_of_le_one_right hKA0 hrK
    linarith
  · have h2 : (K : ℝ) ^ (⌈A⌉₊) * r ^ K ≤ 1 := hK0 K h
    have hKA : (K : ℝ) ^ A ≤ (K : ℝ) ^ ((⌈A⌉₊ : ℕ) : ℝ) :=
      rpow_le_rpow_of_exponent_le (by exact_mod_cast hK) (Nat.le_ceil A)
    rw [rpow_natCast] at hKA
    have := mul_le_mul_of_nonneg_right hKA (pow_nonneg hr0 K)
    linarith

/-! ### Main theorem -/

/-- **Tao's Proposition 7.8 with a sloped boundary and a block-depth hypothesis.** For `A ≥ 1`
and `λ > 0` there is `C` such that for every `Bad`, every line `y = α x + β` with
`3 ≤ α ≤ 7/2`, every `1 ≤ K ≤ (α x + β - y)/8`: if every bad point `(x', y')` with
`x ≤ x' < x + K` below the line lies in a block whose top row `l` satisfies
`5 (l - y') < 16 (x + K - x')`, then `K^A · Q_K(x, y) ≤ C`. Without the depth clause this is false
(`SlopedProp78Fails.sloped_prop78_false`). -/
theorem sloped_prop78_depth {A lam : ℝ} (hA : 1 ≤ A) (hlam : 0 < lam) :
    ∃ C : ℝ, ∀ (Bad : ℤ → ℤ → Prop) (α β : ℝ), 3 ≤ α → α ≤ 7 / 2 →
      ∀ (K : ℕ) (x y : ℤ), 1 ≤ K → (K : ℝ) ≤ (α * x + β - y) / 8 →
        (∀ x' y' : ℤ, Bad x' y' → x ≤ x' → x' < x + K → (y' : ℝ) < α * x' + β →
          ∃ j l : ℤ, ∃ u : ℝ, Blk Bad 5 j l u ∧ Tri j l u x' y' ∧
            5 * (l - y') < 16 * (x + K - x')) →
        (K : ℝ) ^ A * Qrec (wt (WB Bad) lam) (fun _ _ => 1) K x y ≤ C := by
  obtain ⟨C1, hC1⟩ := TaoProp78Depth.tao_prop78_depth hA hlam
  obtain ⟨Ct, hCt⟩ := tail_bound (A := A) (r := 9 * (2 / 3 : ℝ) ^ 8) (by linarith)
    (by positivity) (by norm_num)
  refine ⟨C1 + Ct, fun Bad α β hα _ K x y hK hKT hyp => ?_⟩
  have hyp' : ∀ x' y' : ℤ, Bad x' y' → x ≤ x' → x' < x + K → (y' : ℝ) < α * x' + β →
      ∃ j l : ℤ, ∃ u : ℝ, Blk Bad 5 j l u ∧ Tri j l u x' y' ∧
        5 * (l - y') < 16 * ((x + K : ℤ) - x') := hyp
  have h1 := hC1 (BadW Bad x (x + K)) (x + K) x (badW_blocks Bad x (x + K)) K x y hK rfl le_rfl
  have hagree : ∀ (a c : ℤ) (b : ℕ), x ≤ a → a < x + K →
      (c : ℝ) + 16 / 5 * (((x + K : ℤ) : ℝ) - a) ≤ α * x + β →
      wt (WB Bad) lam a c b = wt (WB (BadW Bad x (x + K))) lam a c b :=
    fun a c b hxa hae hP => wt_congr lam ⟨fun hb => bad_in_badW hα hyp' hb hxa hae hP, badW_sub⟩ b
  have hoff : ∀ (k : ℕ) (a c : ℤ), x ≤ a → a < x + K →
      ¬ ((c : ℝ) + 16 / 5 * (((x + K : ℤ) : ℝ) - a) ≤ α * x + β) →
      1 ≤ Phi (x + K) (α * x + β) (k + 1) a c :=
    fun k a c _ _ hP => phi_ge_one k hP
  have hcmp : Qrec (wt (WB Bad) lam) (fun _ _ => 1) K x y ≤
      Qrec (wt (WB (BadW Bad x (x + K))) lam) (fun _ _ => 1) K x y +
        Phi (x + K) (α * x + β) K x y :=
    qrec_compare (wt_nonneg _ lam) (wt_le_one _ hlam.le) (wt_nonneg _ lam) (wt_le_one _ hlam.le)
      (P := fun a c => (c : ℝ) + 16 / 5 * (((x + K : ℤ) : ℝ) - a) ≤ α * x + β)
      hagree (Phi (x + K) (α * x + β)) (phi_nonneg _ _) hoff (phi_step _ _) K x y le_rfl le_rfl
  have hstart := phi_start (e := x + K) (T := α * x + β) (K := K) (x := x) (y := y) rfl
    (by linarith)
  have hKA : 0 ≤ (K : ℝ) ^ A := rpow_nonneg (Nat.cast_nonneg _) A
  have htail := hCt K hK
  calc (K : ℝ) ^ A * Qrec (wt (WB Bad) lam) (fun _ _ => 1) K x y
      ≤ (K : ℝ) ^ A * (Qrec (wt (WB (BadW Bad x (x + K))) lam) (fun _ _ => 1) K x y +
          Phi (x + K) (α * x + β) K x y) := mul_le_mul_of_nonneg_left hcmp hKA
    _ = (K : ℝ) ^ A * Qrec (wt (WB (BadW Bad x (x + K))) lam) (fun _ _ => 1) K x y +
          (K : ℝ) ^ A * Phi (x + K) (α * x + β) K x y := by ring
    _ ≤ C1 + (K : ℝ) ^ A * (9 * (2 / 3 : ℝ) ^ 8) ^ K :=
        add_le_add h1 (mul_le_mul_of_nonneg_left hstart hKA)
    _ ≤ C1 + Ct := by linarith

end CollatzConjecture.SlopedProp78Depth
