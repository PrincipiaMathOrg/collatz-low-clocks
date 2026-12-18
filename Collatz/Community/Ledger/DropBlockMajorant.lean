import Collatz.Community.Ledger.BallotFreeBlockCount
import Collatz.Community.Ledger.DropFourierReduction

/-! # §4 of the drop route (uN1/PROOF.md): the factorised majorant

The `k`-filtered exponential sums `Σ_{k ∈ K} F_k(z)` over prefix-ballot words are dominated by a
sum over the words of a product of per-block factors.

**The 2-adic point.** `xg ρ t c w` adds `ρ t' c'` for every letter `1` of `w` read at time `t'`
with `c'` ones before it (starting from the state `(t, c)`). With `ρ = rho u`,
`rho u t c = -(u^(c+1) 2^t)` and `3u ≡ 1 (mod 2^P)`, `xpt u v = xg (rho u) 0 0 v` is the
paper's `x(v) = -Σ_{v_j = 1} 3^{-(c_j+1)} 2^j` modulo `2^P`.

**Results.**
* `norm_sum_le_blocks` (general form): for any multiplicative `χ` with `‖χ‖ ≤ 1`, the
  `Q`-filtered sum of `χ(x)` over the completions of `(t, c)` is at most
  `Σ_w ∏_{j<B} blockFactor f j w`, with `f j q = pairFactor χ ρ (t+4j) (c+|q|₁)`.
  This is the left side of `BallotFreeBlockCount.sum_prod_blockFactor_le`.
  Proof: induction over blocks. The two free blocks `1110`, `1101` reach the same state
  `(t+4, c+3)`, so their two terms combine into `(χ a + χ b) · (same inner sum)`.
* `pairFactor_le_one`, `pairFactor_nonneg`.
* `norm_one_add_e_le`: if `‖y‖_ℤ ≥ 1/128` then `‖1 + e y‖/2 ≤ cos(π/128) = 1 - η`.
* **`norm_filter_sum_le_free_white`** (assembly form): with `V = (comp r |p| |p|₁).image (p ++ ·)`,
  `X v ≡ xpt u v (mod 2^P)`, `k v = |v|₁`, any `Q`:
  `‖Σ_{v ∈ V, Q (k v)} e(z X v / 2^P)‖ ≤ Σ_{v ∈ V} ∏_{j<B} (if free_j ∧ white_j then 1 - η else 1)`,
  the left side of `BallotFreeBlockCount.sum_prod_free_white_le_prefix`, and its left side is
  the `hM` hypothesis of `DropFourierBound.norm_D_le` (`ι = List Bool`).
  `white u P z t₀ j q` is a predicate of the prefix `q` before block `j` (at time `t₀ + 4j`):
  the swap phase `z·ρ(t₀+4j+2, |q|₁+2)/2^P` is at distance `≥ 1/128` from `ℤ`.
-/

namespace CollatzConjecture.DropBlockMajorant

open Finset CollatzConjecture.BallotFreeBlockCount CollatzConjecture.DropFourierWeight
  CollatzConjecture.DropFourierExpansion

/-- The point of a word read from the state `(t, c)`: a letter `1` at time `t'` with `c'` ones
before it contributes `ρ t' c'`. -/
def xg {G : Type*} [AddCommMonoid G] (ρ : ℕ → ℕ → G) : ℕ → ℕ → List Bool → G
  | _, _, [] => 0
  | t, c, false :: w => xg ρ (t + 1) c w
  | t, c, true :: w => ρ t c + xg ρ (t + 1) (c + 1) w

theorem xg_append {G : Type*} [AddCommMonoid G] (ρ : ℕ → ℕ → G) :
    ∀ (u : List Bool) (t c : ℕ) (w : List Bool),
      xg ρ t c (u ++ w) = xg ρ t c u + xg ρ (t + u.length) (c + u.count true) w
  | [], t, c, w => by simp [xg]
  | false :: u, t, c, w => by
      rw [List.cons_append, xg, xg, xg_append ρ u]
      have h1 : t + 1 + u.length = t + (false :: u).length := by simp <;> omega
      have h2 : c + u.count true = c + (false :: u).count true := by simp
      rw [h1, h2]
  | true :: u, t, c, w => by
      rw [List.cons_append, xg, xg, xg_append ρ u, ← add_assoc]
      have h1 : t + 1 + u.length = t + (true :: u).length := by simp <;> omega
      have h2 : c + 1 + u.count true = c + (true :: u).count true := by simp <;> omega
      rw [h1, h2]

/-- The per-block factor at a free block starting at time `t` with `c` ones before it:
half the modulus of the sum of the two swap phases. -/
noncomputable def pairFactor {G : Type*} [AddCommMonoid G] (χ : G → ℂ) (ρ : ℕ → ℕ → G)
    (t c : ℕ) : ℝ :=
  ‖χ (ρ (t + 2) (c + 2)) + χ (ρ (t + 3) (c + 2))‖ / 2

theorem pairFactor_nonneg {G : Type*} [AddCommMonoid G] (χ : G → ℂ) (ρ : ℕ → ℕ → G) (t c : ℕ) :
    0 ≤ pairFactor χ ρ t c := by
  unfold pairFactor; positivity

theorem pairFactor_le_one {G : Type*} [AddCommMonoid G] (χ : G → ℂ) (hχ1 : ∀ a, ‖χ a‖ ≤ 1)
    (ρ : ℕ → ℕ → G) (t c : ℕ) : pairFactor χ ρ t c ≤ 1 := by
  unfold pairFactor
  have := (norm_add_le _ _).trans (add_le_add (hχ1 (ρ (t + 2) (c + 2))) (hχ1 (ρ (t + 3) (c + 2))))
  linarith

/-- One block of the domination, abstractly: the two free words `a`, `b` share the inner sum. -/
theorem step_le (S : Finset (List Bool)) (a b : List Bool) (hab : a ≠ b)
    (hS : S.filter isFree = {a, b}) (φ I : List Bool → ℂ) (R : List Bool → ℝ) (g : ℝ)
    (hφ : ∀ u, ‖φ u‖ ≤ 1) (hIR : ∀ u ∈ S, ‖I u‖ ≤ R u) (hI : I a = I b) (hR : R a = R b)
    (hg : ‖φ a + φ b‖ ≤ 2 * g) (haS : a ∈ S) :
    ‖∑ u ∈ S, φ u * I u‖ ≤ ∑ u ∈ S, (if isFree u then g else 1) * R u := by
  have hfa : isFree a := (mem_filter.mp (hS ▸ mem_insert_self a {b})).2
  have hfb : isFree b := (mem_filter.mp (hS ▸ mem_insert_of_mem (mem_singleton_self b))).2
  rw [← sum_filter_add_sum_filter_not S isFree (fun u => φ u * I u),
    ← sum_filter_add_sum_filter_not S isFree (fun u => (if isFree u then g else 1) * R u), hS,
    sum_pair hab, sum_pair hab, if_pos hfa, if_pos hfb]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← hI, ← hR, ← add_mul, norm_mul]
    have h1 := hIR a haS
    have h0 : 0 ≤ ‖I a‖ := norm_nonneg _
    nlinarith [norm_nonneg (φ a + φ b)]
  · refine (norm_sum_le _ _).trans (sum_le_sum fun u hu => ?_)
    rw [if_neg (mem_filter.mp hu).2, one_mul, norm_mul]
    have h1 := hIR u (mem_filter.mp hu).1
    have h0 : 0 ≤ ‖I u‖ := norm_nonneg _
    nlinarith [hφ u, norm_nonneg (φ u)]

/-- **§4, general form.** For a multiplicative `χ` with `‖χ‖ ≤ 1`, the `Q`-filtered sum of
`χ(x(w))` over the completions of `(t, c)` (blocks at offsets `4j`, `j < B`, `4B ≤ r`) is at most
`Σ_w ∏_j blockFactor f j w` with `f j q = pairFactor χ ρ (t + 4j) (c + |q|₁)`. -/
theorem norm_sum_le_blocks {G : Type*} [AddCommMonoid G] (χ : G → ℂ)
    (hχ : ∀ a b, χ (a + b) = χ a * χ b) (hχ1 : ∀ a, ‖χ a‖ ≤ 1)
    (ρ : ℕ → ℕ → G) (Q : ℕ → Prop) [DecidablePred Q] (B : ℕ) :
    ∀ r t c, 4 * B ≤ r →
      ‖∑ w ∈ (comp r t c).filter (fun w => Q (c + w.count true)), χ (xg ρ t c w)‖ ≤
        ∑ w ∈ comp r t c, ∏ j ∈ range B,
          blockFactor (fun j q => pairFactor χ ρ (t + 4 * j) (c + q.count true)) j w := by
  induction B with
  | zero =>
    intro r t c _
    simp only [range_zero, prod_empty, sum_const, nsmul_eq_mul, mul_one]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun w _ => hχ1 _).trans ?_)
    simp only [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_filter_le _ _
  | succ B ih =>
    intro r t c hr
    obtain ⟨r', rfl⟩ : ∃ r', r = 4 + r' := ⟨r - 4, by omega⟩
    have hr' : 4 * B ≤ r' := by omega
    by_cases h : 2 ^ t < 3 ^ c
    swap
    · simp [comp_eq_empty h]
    have hL : ∑ w ∈ (comp (4 + r') t c).filter (fun w => Q (c + w.count true)), χ (xg ρ t c w) =
        ∑ u ∈ comp 4 t c, χ (xg ρ t c u) *
          ∑ v ∈ (comp r' (t + 4) (c + u.count true)).filter
            (fun v => Q (c + u.count true + v.count true)),
            χ (xg ρ (t + 4) (c + u.count true) v) := by
      rw [sum_filter, sum_comp_add]
      refine sum_congr rfl fun u hu => ?_
      have hu4 : u.length = 4 := (mem_comp.mp hu).1
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [xg_append, hu4, hχ, List.count_append, Nat.add_assoc]
      by_cases hq : Q (c + (u.count true + v.count true)) <;> simp [hq]
    have hR : ∑ w ∈ comp (4 + r') t c, ∏ j ∈ range (B + 1),
          blockFactor (fun j q => pairFactor χ ρ (t + 4 * j) (c + q.count true)) j w =
        ∑ u ∈ comp 4 t c, (if isFree u then pairFactor χ ρ t c else 1) *
          ∑ v ∈ comp r' (t + 4) (c + u.count true), ∏ j ∈ range B,
            blockFactor (fun j q => pairFactor χ ρ (t + 4 + 4 * j) (c + u.count true + q.count true))
              j v := by
      rw [sum_comp_add]
      refine sum_congr rfl fun u hu => ?_
      have hu4 : u.length = 4 := (mem_comp.mp hu).1
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [prod_range_succ', mul_comm]
      congr 1
      · simp [blockFactor, block_zero_append hu4]
      · refine prod_congr rfl fun j _ => ?_
        simp only [blockFactor, block_succ_append hu4, take_succ_append hu4, List.count_append]
        congr 2 <;> ring
    rw [hL, hR]
    refine step_le (comp 4 t c) [true, true, true, false] [true, true, false, true] (by decide)
      (filter_isFree_comp h) _ _ _ _ (fun u => hχ1 _)
      (fun u _ => ih r' (t + 4) (c + u.count true) hr') rfl rfl ?_
      (mem_comp.mpr ⟨rfl, good_1110 h⟩)
    have e1 : xg ρ t c [true, true, true, false] = (ρ t c + ρ (t + 1) (c + 1)) + ρ (t + 2) (c + 2) := by
      simp [xg, add_assoc]
    have e2 : xg ρ t c [true, true, false, true] = (ρ t c + ρ (t + 1) (c + 1)) + ρ (t + 3) (c + 2) := by
      simp [xg, add_assoc]
    rw [e1, e2, hχ (ρ t c + ρ (t + 1) (c + 1)) (ρ (t + 2) (c + 2)),
      hχ (ρ t c + ρ (t + 1) (c + 1)) (ρ (t + 3) (c + 2)), ← mul_add, norm_mul]
    unfold pairFactor
    have := hχ1 (ρ t c + ρ (t + 1) (c + 1))
    nlinarith [norm_nonneg (χ (ρ (t + 2) (c + 2)) + χ (ρ (t + 3) (c + 2))),
      norm_nonneg (χ (ρ t c + ρ (t + 1) (c + 1)))]

/-! ## The concrete character and the white bound -/

/-- `ρ t c = -(u^(c+1) 2^t)`: with `3u ≡ 1 (mod 2^P)` this is `-3^{-(c+1)} 2^t`. -/
def rho (u : ℤ) (t c : ℕ) : ℤ := -(u ^ (c + 1) * 2 ^ t)

/-- The truncated 2-adic point `x(v) = -Σ_{v_j = 1} 3^{-(c_j+1)} 2^j` (mod `2^P`, for `3u ≡ 1`). -/
def xpt (u : ℤ) (v : List Bool) : ℤ := xg (rho u) 0 0 v

/-- `‖y‖_ℤ ≥ 1/128`. -/
def Far (y : ℝ) : Prop := ∀ n : ℤ, (1 : ℝ) / 128 ≤ |y - n|

/-- Whiteness of block `j` (at time `t₀ + 4j`) as a predicate of the prefix `q` before it: the
swap phase `z·ρ(t₀+4j+2, |q|₁+2)/2^P` is at distance `≥ 1/128` from `ℤ`. -/
def white (u : ℤ) (P z t₀ : ℕ) (j : ℕ) (q : List Bool) : Prop :=
  Far ((z : ℝ) * (rho u (t₀ + 4 * j + 2) (q.count true + 2) : ℝ) / (2 ^ P : ℕ))

noncomputable instance (u : ℤ) (P z t₀ j : ℕ) (q : List Bool) : Decidable (white u P z t₀ j q) :=
  Classical.propDecidable _

/-- `η = 1 - cos(π/128)`. -/
noncomputable def η : ℝ := 1 - Real.cos (Real.pi / 128)

theorem η_nonneg : 0 ≤ η := by
  unfold η; linarith [Real.cos_le_one (Real.pi / 128)]

theorem η_le_one : η ≤ 1 := by
  unfold η
  have : 0 ≤ Real.cos (Real.pi / 128) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  linarith

theorem norm_one_add_e (d : ℝ) : ‖1 + e d‖ = 2 * |Real.cos (Real.pi * d)| := by
  set x : ℂ := (Real.pi : ℂ) * d * Complex.I
  have hx : e (d / 2) = Complex.exp x := by
    unfold e; congr 1; simp only [x]; push_cast; ring
  have hx2 : e d = Complex.exp x * Complex.exp x := by
    rw [← Complex.exp_add]; unfold e; congr 1; simp only [x]; ring
  have hcos : ((Real.cos (Real.pi * d) : ℝ) : ℂ) = (Complex.exp x + Complex.exp (-x)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    simp only [x]; push_cast; ring_nf
  have h : 1 + e d = e (d / 2) * (2 * ((Real.cos (Real.pi * d) : ℝ) : ℂ)) := by
    rw [hcos, hx, hx2, Complex.exp_neg]
    have := Complex.exp_ne_zero x
    field_simp
    try ring
  rw [h, norm_mul, norm_e, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- **White bound.** If `‖y‖_ℤ ≥ 1/128` then `‖1 + e y‖ / 2 ≤ 1 - η`. -/
theorem norm_one_add_e_le {y : ℝ} (hy : Far y) : ‖1 + e y‖ / 2 ≤ 1 - η := by
  set n := round y
  set d := y - n with hd
  have hd1 : |d| ≤ 1 / 2 := abs_sub_round y
  have hd0 : (1 : ℝ) / 128 ≤ |d| := hy n
  have hey : e y = e d := by
    rw [show y = d + (n : ℝ) by rw [hd]; ring, e_add, e_int, mul_one]
  rw [hey, norm_one_add_e, η, sub_sub_cancel]
  have hpi := Real.pi_pos
  rw [← Real.cos_abs, abs_mul, abs_of_pos hpi]
  have hc0 : 0 ≤ Real.cos (Real.pi * |d|) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [abs_nonneg d], by nlinarith⟩
  rw [abs_of_nonneg hc0]
  have := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi / 128) (y := Real.pi * |d|)
    (by positivity) (by nlinarith) (by nlinarith)
  linarith

/-- The character `a ↦ e(z a / 2^P)` on `ℤ`. -/
noncomputable def chi (P z : ℕ) (a : ℤ) : ℂ := e ((z : ℝ) * (a : ℝ) / (2 ^ P : ℕ))

theorem chi_add (P z : ℕ) (a b : ℤ) : chi P z (a + b) = chi P z a * chi P z b := by
  unfold chi; rw [← e_add]; congr 1; push_cast; ring

theorem norm_chi (P z : ℕ) (a : ℤ) : ‖chi P z a‖ = 1 := norm_e _

/-- `e(z X / 2^P)` depends only on `X mod 2^P`. -/
theorem e_eq_chi {P z : ℕ} {X : ℕ} {a : ℤ} (h : (X : ℤ) ≡ a [ZMOD 2 ^ P]) :
    e ((z * X : ℝ) / (2 ^ P : ℕ)) = chi P z a := by
  obtain ⟨m, hm⟩ := (Int.modEq_iff_dvd.mp h.symm)
  unfold chi
  have hX : (X : ℝ) = a + 2 ^ P * m := by
    have := congrArg (fun x : ℤ => (x : ℝ)) hm
    push_cast at this; linarith
  have : (z * X : ℝ) / (2 ^ P : ℕ) = (z : ℝ) * (a : ℝ) / (2 ^ P : ℕ) + ((z * m : ℤ) : ℝ) := by
    rw [hX]; push_cast; field_simp; try ring
  rw [this, e_add, e_int, mul_one]

/-- At a white block the factor is at most `1 - η`. -/
theorem pairFactor_le_of_white {u : ℤ} {P z t₀ j : ℕ} {q : List Bool}
    (hw : white u P z t₀ j q) :
    pairFactor (chi P z) (rho u) (t₀ + 4 * j) (q.count true) ≤ 1 - η := by
  unfold pairFactor
  have h2 : rho u (t₀ + 4 * j + 3) (q.count true + 2) =
      rho u (t₀ + 4 * j + 2) (q.count true + 2) + rho u (t₀ + 4 * j + 2) (q.count true + 2) := by
    unfold rho; ring
  have key : ∀ a : ℤ, chi P z a + chi P z (a + a) = chi P z a * (1 + chi P z a) := by
    intro a; rw [chi_add]; ring
  rw [h2, key, norm_mul, norm_chi, one_mul]
  exact norm_one_add_e_le hw

theorem prod_range_le (B : ℕ) (f g : ℕ → ℝ) (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ g j) :
    ∏ j ∈ range B, f j ≤ ∏ j ∈ range B, g j := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [prod_range_succ, prod_range_succ]
    exact mul_le_mul ih (h1 B) (h0 B) (prod_nonneg fun j _ => (h0 j).trans (h1 j))

/-- **§4, assembly form.** Over `V = {p ++ w : w ∈ comp r |p| |p|₁}`, with `X v ≡ x(v) (mod 2^P)`
and `k v = |v|₁`, every `k`-filtered exponential sum at frequency `z` is at most
`Σ_{v ∈ V} ∏_{j<B} (if block j is free ∧ white then 1 - η else 1)`. The left side is the `hM`
of `DropFourierBound.norm_D_le` (`ι = List Bool`, `P = L + μ`); the right side is the left side of
`BallotFreeBlockCount.sum_prod_free_white_le_prefix` (with `t = |p|`, `c = |p|₁`). -/
theorem norm_filter_sum_le_free_white (p : List Bool) (u : ℤ) (P z r B : ℕ) (hr : 4 * B ≤ r)
    (X k : List Bool → ℕ)
    (hX : ∀ v ∈ (comp r p.length (p.count true)).image (p ++ ·),
      (X v : ℤ) ≡ xpt u v [ZMOD 2 ^ P])
    (hk : ∀ v ∈ (comp r p.length (p.count true)).image (p ++ ·), k v = v.count true)
    (Q : ℕ → Prop) [DecidablePred Q] :
    ‖∑ v ∈ ((comp r p.length (p.count true)).image (p ++ ·)).filter (fun v => Q (k v)),
        e ((z * X v : ℝ) / (2 ^ P : ℕ))‖ ≤
      ∑ v ∈ (comp r p.length (p.count true)).image (p ++ ·), ∏ j ∈ range B,
        (if isFree ((v.drop (p.length + 4 * j)).take 4) ∧
            white u P z p.length j (v.take (p.length + 4 * j)) then 1 - η else 1) := by
  classical
  have hinj : ∀ a ∈ comp r p.length (p.count true), ∀ b ∈ comp r p.length (p.count true),
      p ++ a = p ++ b → a = b := fun a _ b _ hab => List.append_cancel_left hab
  rw [filter_image, sum_image (fun a ha b hb hab => hinj a (mem_filter.mp ha).1 b
    (mem_filter.mp hb).1 hab), sum_image hinj]
  have hd : ∀ (w : List Bool) (j : ℕ), (p ++ w).drop (p.length + 4 * j) = w.drop (4 * j) := by
    intro w j
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 1
    omega
  have ht : ∀ (w : List Bool) (j : ℕ), (p ++ w).take (p.length + 4 * j) = p ++ w.take (4 * j) := by
    intro w j
    rw [List.take_append, List.take_of_length_le (by omega)]
    congr 2
    omega
  -- rewrite the phases through the prefix
  have hphase : ∀ w ∈ (comp r p.length (p.count true)).filter (fun w => Q (k (p ++ w))),
      e ((z * X (p ++ w) : ℝ) / (2 ^ P : ℕ)) =
        chi P z (xpt u p) * chi P z (xg (rho u) p.length (p.count true) w) := by
    intro w hw
    have hw' := (mem_filter.mp hw).1
    rw [e_eq_chi (hX _ (mem_image_of_mem _ hw')), ← chi_add, xpt, xg_append]
    simp [xpt]
  rw [sum_congr rfl hphase, ← mul_sum, norm_mul, norm_chi, one_mul]
  have hfilt : (comp r p.length (p.count true)).filter (fun w => Q (k (p ++ w))) =
      (comp r p.length (p.count true)).filter (fun w => Q (p.count true + w.count true)) := by
    refine filter_congr fun w hw => ?_
    rw [hk _ (mem_image_of_mem _ hw), List.count_append]
  rw [hfilt]
  refine (norm_sum_le_blocks (chi P z) (chi_add P z) (fun a => (norm_chi P z a).le) (rho u) Q B r
    p.length (p.count true) hr).trans (sum_le_sum fun w _ => prod_range_le B _ _ ?_ ?_)
  · intro j
    unfold blockFactor
    split_ifs
    · exact pairFactor_nonneg _ _ _ _
    · exact zero_le_one
  · intro j
    unfold blockFactor
    rw [hd, ht]
    split_ifs with h1 h2 h2
    · have := pairFactor_le_of_white h2.2
      rwa [List.count_append] at this
    · exact pairFactor_le_one _ (fun a => (norm_chi P z a).le) _ _ _
    · exact absurd h2.1 h1
    · exact le_refl _

/-- **§4 + §5.** If every word of `V` has at least `W` white blocks, the `k`-filtered sums are at
most `#comp · (1 - η/64)^W` (`norm_filter_sum_le_free_white` then
`BallotFreeBlockCount.sum_prod_free_white_le_prefix`). -/
theorem norm_filter_sum_le_pow (p : List Bool) (u : ℤ) (P z r B W : ℕ) (hr : 4 * B ≤ r)
    (X k : List Bool → ℕ)
    (hX : ∀ v ∈ (comp r p.length (p.count true)).image (p ++ ·),
      (X v : ℤ) ≡ xpt u v [ZMOD 2 ^ P])
    (hk : ∀ v ∈ (comp r p.length (p.count true)).image (p ++ ·), k v = v.count true)
    (hW : ∀ v ∈ (comp r p.length (p.count true)).image (p ++ ·),
      W ≤ ((range B).filter (fun j => white u P z p.length j (v.take (p.length + 4 * j)))).card)
    (Q : ℕ → Prop) [DecidablePred Q] :
    ‖∑ v ∈ ((comp r p.length (p.count true)).image (p ++ ·)).filter (fun v => Q (k v)),
        e ((z * X v : ℝ) / (2 ^ P : ℕ))‖ ≤
      ((comp r p.length (p.count true)).card : ℝ) * (1 - η / 64) ^ W :=
  (norm_filter_sum_le_free_white p u P z r B hr X k hX hk Q).trans
    (sum_prod_free_white_le_prefix p η η_nonneg η_le_one (white u P z p.length) B r p.length
      (p.count true) W hr hW)

end CollatzConjecture.DropBlockMajorant
