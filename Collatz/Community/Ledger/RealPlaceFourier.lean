import Mathlib
import Collatz.Community.Ledger.WedgeStart

/-! # Fourier decay of the real-place perpetuity: `‖E e(3^t R_m)‖ ≤ C t^{-A}` for `m ≥ 6t`

The hook-up of n-6e0dae270f §0 (Tao's (7.5)–(7.10) at the real place) for the pass-truncated
sum, combined with `WedgeStart.real_place_start`.

`Rv m x = E e(x Σ_{i ≤ m} 3^{i-1}/2^{n_i})` (first-step recursion; `n_i` partial sums of i.i.d. gaps
with `P(a) = 2^{-a}`, `a ≥ 1`), so `Rv m (3^t/2) = E e(3^t R_m)` with
`R_m = Σ_{i ≤ m} 3^{i-1}/2^{n_i+1}`, the `m`-pass truncation of the perpetuity
`R ↦ R/2` or `3R/2 + 1/4` of n-654253c9bb (addendum 1). Here `e(x) = exp(-2πix)` (`ce`).

* `Rv_two`: two steps regrouped by `b = a₁ + a₂`; `pair_three`: the `b = 3` pair is `2 f(x)` with
  `f(x) = (e(5x/8) + e(7x/8))/2`; `f3r_white`: `|f(x)| ≤ e^{-π²ε²/2}` when `|{x/4}| > ε`.
* `Rv_le_Qrec`: `‖Rv (2K + r) (3^{t+2j}/2^{l+1})‖ ≤ Qrec (wt (Wr t ε) (π²ε²/2)) 1 K j l`, where
  `Wr t ε J L ⇔ ε < |thZ t J L|` (`thZ_eq`: the weight's test point is `θ(j+1, l+3)`).
* `Qrec_horizon_mono`, `Qrec_shift`: longer horizons only lower `Qrec`; the walk from `(0,0)` with
  `Wr t eps` is the walk of `real_place_start` from `(1,3)` with `WB (BlackT t)`.
* `real_place_decay`: for every `A` there is `C` with `‖Rv m (3^t/2)‖ ≤ C t^{-A}`, `t ≥ 1`, `m ≥ 6t`.

Not covered: the level truncation and the conditioning on `S = s` of (D+) (n-654253c9bb §1, swap
variable of n-6e0dae270f §0); this file treats the pass-truncated, unconditioned sum.
Collatz is not proved; `noNontrivialCycle` and `noDivergentOrbit` are not discharged. -/

namespace CollatzConjecture.RealPlaceFourier
open Real CollatzConjecture.TaoGeom CollatzConjecture.TaoWalk CollatzConjecture.TaoCosine
open CollatzConjecture.RealPlaceBlocks
open CollatzConjecture.RealPlaceThetaCore (eps signedFrac)

/-! ### The additive character on `ℝ` -/

/-- `ce x = e^{-2πi x}`. -/
noncomputable def ce (x : ℝ) : ℂ := Complex.exp (-(2 * π * x : ℝ) * Complex.I)

lemma norm_ce (x : ℝ) : ‖ce x‖ = 1 := by
  unfold ce; rw [Complex.norm_exp]; simp

lemma ce_add (x y : ℝ) : ce (x + y) = ce x * ce y := by
  unfold ce; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ce_int (n : ℤ) : ce n = 1 := by
  unfold ce
  rw [show (-(2 * π * (n : ℝ) : ℝ) : ℂ) * Complex.I = ((-n : ℤ) : ℂ) * (2 * π * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I (-n)

lemma ce_signedFrac (x : ℝ) : ce x = ce (signedFrac x) := by
  unfold signedFrac
  rw [show x = (x - round x) + ((round x : ℤ) : ℝ) by ring, ce_add, ce_int, mul_one]
  congr 1; ring

lemma signedFrac_abs (x : ℝ) : |signedFrac x| ≤ 1 / 2 := by
  unfold signedFrac; exact abs_sub_round x

/-! ### `E e(x R_m)` by the first-step recursion -/

/-- `Rv m x = E e(x Σ_{i ≤ m} 3^{i-1} / 2^{n_i})`, `n_i = a_1 + … + a_i`, `a_i` i.i.d. with
`P(a) = 2^{-a}` (`a ≥ 1`), written as a first-step recursion. -/
noncomputable def Rv : ℕ → ℝ → ℂ
  | 0, _ => 1
  | k + 1, x => ∑' a : ℕ, (((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
      (ce (x / 2 ^ (a + 1)) * Rv k (3 * x / 2 ^ (a + 1)))

lemma summable_half : Summable fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) :=
  (summable_geometric_two).mul_left (1 / 2) |>.congr fun a => by ring

lemma tsum_half : ∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) = 1 := by
  rw [show (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1)) = fun a => 1 / 2 * (1 / 2) ^ a by
    funext a; ring, tsum_mul_left, tsum_geometric_two]; norm_num

lemma Rv_norm_le : ∀ (k : ℕ) (x : ℝ), ‖Rv k x‖ ≤ 1 := by
  intro k
  induction k with
  | zero => intro x; simp [Rv]
  | succ k ih =>
    intro x
    simp only [Rv]
    have hb : ∀ a : ℕ, ‖(((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
        (ce (x / 2 ^ (a + 1)) * Rv k (3 * x / 2 ^ (a + 1)))‖ ≤ (1 / 2 : ℝ) ^ (a + 1) := fun a => by
      rw [norm_mul, norm_mul, norm_ce, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), one_mul]
      exact mul_le_of_le_one_right (by positivity) (ih _)
    have hs : Summable fun a : ℕ => ‖(((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
        (ce (x / 2 ^ (a + 1)) * Rv k (3 * x / 2 ^ (a + 1)))‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb summable_half
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    exact (Summable.tsum_le_tsum hb hs summable_half).trans (le_of_eq tsum_half)

lemma tsum_regroup {F : ℕ × ℕ → ℂ} (hF : Summable F) :
    ∑' a, ∑' c, F (a, c) = ∑' N, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N, F kl := by
  rw [← hF.tsum_prod,
    ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq F]
  conv_rhs => enter [1, N]; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  exact (((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.mpr
    hF).tsum_sigma' fun N => (hasSum_fintype _).summable)

noncomputable def Fterm (m : ℕ) (x : ℝ) (p : ℕ × ℕ) : ℂ :=
  (((1 / 2 : ℝ) ^ (p.1 + 1) : ℝ) : ℂ) *
      (ce (x / 2 ^ (p.1 + 1)) * ((((1 / 2 : ℝ) ^ (p.2 + 1) : ℝ) : ℂ) *
        (ce (3 * x / 2 ^ (p.1 + 1) / 2 ^ (p.2 + 1)) *
          Rv m (3 * (3 * x / 2 ^ (p.1 + 1)) / 2 ^ (p.2 + 1)))))

/-- Two steps of the recursion, regrouped by `b = a₁ + a₂ = N + 2`. -/
lemma Rv_two (m : ℕ) (x : ℝ) :
    Rv (m + 2) x = ∑' N : ℕ, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N,
      (((1 / 2 : ℝ) ^ (N + 2) : ℝ) : ℂ) * (ce (x / 2 ^ (kl.1 + 1)) *
        ce (3 * x / 2 ^ (N + 2))) * Rv m (9 * x / 2 ^ (N + 2)) := by
  have hg : Summable fun p : ℕ × ℕ => (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2) ^ (p.2 + 1) :=
    Summable.mul_of_nonneg (f := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1))
      (g := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1)) summable_half summable_half
      (Pi.le_def.mpr fun a => pow_nonneg (by norm_num) _)
      (Pi.le_def.mpr fun a => pow_nonneg (by norm_num) _)
  have hF : Summable (Fterm m x) := by
    refine Summable.of_norm_bounded hg (fun p => ?_)
    simp only [Fterm, norm_mul, norm_ce, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 / 2) ^ (p.1 + 1)),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 / 2) ^ (p.2 + 1)), one_mul]
    have := Rv_norm_le m (3 * (3 * x / 2 ^ (p.1 + 1)) / 2 ^ (p.2 + 1))
    have h1 : (0:ℝ) ≤ (1 / 2) ^ (p.1 + 1) := by positivity
    have h2 : (0:ℝ) ≤ (1 / 2) ^ (p.2 + 1) := by positivity
    calc (1 / 2 : ℝ) ^ (p.1 + 1) * ((1 / 2) ^ (p.2 + 1) * ‖Rv m _‖)
        ≤ (1 / 2 : ℝ) ^ (p.1 + 1) * ((1 / 2) ^ (p.2 + 1) * 1) := by gcongr
      _ = _ := by ring
  have e1 : Rv (m + 2) x = ∑' a, ∑' c, Fterm m x (a, c) := by
    simp only [Rv, Fterm]
    congr 1; funext a
    rw [← tsum_mul_left, ← tsum_mul_left]
  rw [e1, tsum_regroup hF]
  congr 1; funext N
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  have hp : (2 : ℝ) ^ (kl.1 + 1) * 2 ^ (kl.2 + 1) = 2 ^ (N + 2) := by
    rw [← pow_add]; congr 1; omega
  have hq : ((1 / 2 : ℝ) ^ (kl.1 + 1) * (1 / 2) ^ (kl.2 + 1)) = (1 / 2 : ℝ) ^ (N + 2) := by
    rw [← pow_add]; congr 1; omega
  simp only [Fterm]
  rw [show 3 * x / 2 ^ (kl.1 + 1) / 2 ^ (kl.2 + 1) = 3 * x / 2 ^ (N + 2) by
      rw [div_div, hp],
    show 3 * (3 * x / 2 ^ (kl.1 + 1)) / 2 ^ (kl.2 + 1) = 9 * x / 2 ^ (N + 2) by
      rw [← hp]; field_simp; ring, ← hq]
  push_cast; ring

/-- The pair factor at `b = 3`: `f(x) = (e(5x/8) + e(7x/8))/2`. -/
noncomputable def f3r (x : ℝ) : ℂ := (ce (5 * x / 8) + ce (7 * x / 8)) / 2

lemma pair_three (x : ℝ) :
    ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal 1, ce (x / 2 ^ (kl.1 + 1)) *
      ce (3 * x / 2 ^ (1 + 2)) = 2 * f3r x := by
  rw [show Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide)]
  simp only
  rw [← ce_add, ← ce_add, f3r]
  have e7 : x / 2 ^ (0 + 1) + 3 * x / 2 ^ (1 + 2) = 7 * x / 8 := by norm_num; ring
  have e5 : x / 2 ^ (1 + 1) + 3 * x / 2 ^ (1 + 2) = 5 * x / 8 := by norm_num; ring
  rw [e7, e5]; ring

lemma f3r_norm_le_one (x : ℝ) : ‖f3r x‖ ≤ 1 := by
  unfold f3r
  rw [norm_div, Complex.norm_two]
  have := norm_add_le (ce (5 * x / 8)) (ce (7 * x / 8))
  rw [norm_ce, norm_ce] at this
  linarith

/-- **White cancellation at the real place.** If `|θ| > ε` for `θ = {x/4}` (signed), then
`|f(x)| ≤ e^{-π²ε²/2}`. -/
lemma f3r_white (x : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hw : ε < |signedFrac (x / 4)|) :
    ‖f3r x‖ ≤ exp (-(π ^ 2 * ε ^ 2 / 2)) := by
  have h : f3r x = ce (5 * x / 8) * ((1 + ce (signedFrac (x / 4))) / 2) := by
    rw [← ce_signedFrac, f3r, show 7 * x / 8 = 5 * x / 8 + x / 4 by ring, ce_add]; ring
  rw [h, norm_mul, norm_ce, one_mul]
  exact white_cancel (signedFrac_abs _) hε hw

lemma inner_norm_le (m : ℕ) (x : ℝ) (N : ℕ) (c : ℝ) (_hc0 : 0 ≤ c)
    (hc : N = 1 → ‖f3r x‖ ≤ c) (hc1 : 1 ≤ c ∨ N = 1) :
    ‖∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N,
      (((1 / 2 : ℝ) ^ (N + 2) : ℝ) : ℂ) * (ce (x / 2 ^ (kl.1 + 1)) *
        ce (3 * x / 2 ^ (N + 2))) * Rv m (9 * x / 2 ^ (N + 2))‖ ≤
      pas (N + 2) * c * ‖Rv m (9 * x / 2 ^ (N + 2))‖ := by
  rw [← Finset.sum_mul, ← Finset.mul_sum, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpas : pas (N + 2) = (N + 1) * (1 / 2 : ℝ) ^ (N + 2) := by
    unfold pas; rw [show N + 2 - 1 = N + 1 by omega]; push_cast; ring
  rw [hpas]
  have hS := norm_nonneg (Rv m (9 * x / 2 ^ (N + 2)))
  have key : ‖∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N, ce (x / 2 ^ (kl.1 + 1)) *
      ce (3 * x / 2 ^ (N + 2))‖ ≤ (N + 1) * c := by
    by_cases hN : N = 1
    · subst hN
      rw [pair_three, norm_mul]; norm_num
      exact hc rfl
    · have hc1' : 1 ≤ c := hc1.resolve_right hN
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, norm_ce, mul_one, Finset.sum_const, Finset.Nat.card_antidiagonal,
        nsmul_eq_mul]
      push_cast; nlinarith
  calc (1 / 2 : ℝ) ^ (N + 2) * ‖∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N,
        ce (x / 2 ^ (kl.1 + 1)) * ce (3 * x / 2 ^ (N + 2))‖ * ‖Rv m (9 * x / 2 ^ (N + 2))‖
      ≤ (1 / 2 : ℝ) ^ (N + 2) * ((N + 1) * c) * ‖Rv m (9 * x / 2 ^ (N + 2))‖ := by
        gcongr
    _ = _ := by ring

/-! ### The paired walk -/

/-- The state `3^{t+2j} / 2^{l+1}` of the paired walk. -/
noncomputable def st (t j l : ℕ) : ℝ := (3 : ℝ) ^ (t + 2 * j) / 2 ^ (l + 1)

/-- The white set at the real place: `|θ(J, L)| > ε`. -/
def Wr (t : ℕ) (ε : ℝ) : ℤ → ℤ → Prop := fun J L => ε < |thZ t J L|

/-- The white test of the weight at walk point `(j, l)` is `θ(j+1, l+3)`, the phase of the pair
factor at state `st t j l`. -/
lemma thZ_eq (t j l : ℕ) : thZ t ((j : ℤ) + 1) ((l : ℤ) + 3) = signedFrac (st t j l / 4) := by
  unfold thZ rawZ st
  congr 1
  have hex : ex t ((j : ℤ) + 1) = t + 2 * j := by unfold ex; omega
  rw [hex, show ((l : ℤ) + 3) = ((l + 3 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    div_div]
  congr 1; ring

/-- **Tao (7.5)–(7.10) at the real place.** `‖Rv (2K + r) (st t j l)‖` is at most the paired-walk
program with white weight `e^{-π²ε²/2}`. -/
theorem Rv_le_Qrec (t : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (r : ℕ) : ∀ (K j l : ℕ),
    ‖Rv (2 * K + r) (st t j l)‖ ≤
      Qrec (wt (Wr t ε) (π ^ 2 * ε ^ 2 / 2)) (fun _ _ => 1) K j l := by
  have hlam : (0:ℝ) ≤ π ^ 2 * ε ^ 2 / 2 := by positivity
  intro K
  induction K with
  | zero => intro j l; simpa [Qrec] using Rv_norm_le r _
  | succ K ih =>
    intro j l
    set w := wt (Wr t ε) (π ^ 2 * ε ^ 2 / 2)
    set Q := Qrec w (fun _ _ => (1:ℝ)) K
    have hQ : ∀ x y, 0 ≤ Q x y ∧ Q x y ≤ 1 := fun x y =>
      Qrec_bounds (fun _ _ _ => wt_nonneg _ _ _ _ _) (fun _ _ _ => wt_le_one _ hlam _ _ _)
        (fun _ _ => zero_le_one) (fun _ _ => le_rfl) K x y
    rw [show 2 * (K + 1) + r = (2 * K + r) + 2 by ring, Rv_two]
    have hterm : ∀ N : ℕ, ‖∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N,
        (((1 / 2 : ℝ) ^ (N + 2) : ℝ) : ℂ) * (ce (st t j l / 2 ^ (kl.1 + 1)) *
          ce (3 * st t j l / 2 ^ (N + 2))) *
          Rv (2 * K + r) (9 * st t j l / 2 ^ (N + 2))‖ ≤
        pas (N + 2) * (w j l (N + 2) * Q ((j : ℤ) + 1) ((l : ℤ) + (N + 2 : ℕ))) := by
      intro N
      have hst : 9 * st t j l / 2 ^ (N + 2) = st t (j + 1) (l + (N + 2)) := by
        unfold st
        field_simp; ring
      have hw0 := wt_nonneg (Wr t ε) (π ^ 2 * ε ^ 2 / 2) j l (N + 2)
      refine (inner_norm_le _ _ N (w j l (N + 2)) hw0 (fun hN => ?_) ?_).trans ?_
      · subst hN
        by_cases hW : Wr t ε ((j : ℤ) + 1) ((l : ℤ) + 3)
        · have : w j l (1 + 2) = exp (-(π ^ 2 * ε ^ 2 / 2)) := by
            simp only [w, wt]; rw [if_pos ⟨rfl, hW⟩]
          rw [this]
          refine f3r_white _ hε ?_
          rw [← thZ_eq]; exact hW
        · have : w j l (1 + 2) = 1 := by
            simp only [w, wt]; rw [if_neg (fun h => hW h.2)]
          rw [this]; exact f3r_norm_le_one _
      · by_cases hN : N = 1
        · exact Or.inr hN
        · left; simp only [w, wt]; rw [if_neg (fun h => hN (by omega))]
      · rw [hst, mul_assoc]
        have := ih (j + 1) (l + (N + 2))
        push_cast at this ⊢
        gcongr
        exact pas_nonneg _
    have hsum : Summable fun N : ℕ => pas (N + 2) * (w j l (N + 2) *
        Q ((j : ℤ) + 1) ((l : ℤ) + (N + 2 : ℕ))) :=
      Summable.of_nonneg_of_le
        (fun N => mul_nonneg (pas_nonneg _) (mul_nonneg (wt_nonneg _ _ _ _ _) (hQ _ _).1))
        (fun N => mul_le_of_le_one_right (pas_nonneg _)
          (mul_le_one₀ (wt_le_one _ hlam _ _ _) (hQ _ _).1 (hQ _ _).2))
        ((summable_nat_add_iff 2).mpr summable_pas)
    refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
      hsum)).trans ((Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le
        (fun _ => norm_nonneg _) hterm hsum) hsum).trans (le_of_eq ?_))
    simp only [Qrec, Ex]
    have hs2 : Summable fun b : ℕ => pas b * (w j l b * Q ((j : ℤ) + 1) ((l : ℤ) + b)) :=
      summable_mul (C := 1) (fun b => by
        rw [abs_of_nonneg (mul_nonneg (wt_nonneg _ _ _ _ _) (hQ _ _).1)]
        exact mul_le_one₀ (wt_le_one _ hlam _ _ _) (hQ _ _).1 (hQ _ _).2)
    rw [← hs2.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, pas]

/-! ### Horizon monotonicity and the shift to the wedge coordinates -/

lemma Qrec_horizon_mono (W : ℤ → ℤ → Prop) {lam : ℝ} (hlam : 0 ≤ lam) (d : ℕ) :
    ∀ (K : ℕ) (x y : ℤ), Qrec (wt W lam) (fun _ _ => 1) (K + d) x y ≤
      Qrec (wt W lam) (fun _ _ => 1) K x y := by
  have hw0 := wt_nonneg W lam
  have hw1 := wt_le_one W hlam
  have hb := Qrec_bounds hw0 hw1 (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  intro K
  induction K with
  | zero => intro x y; simpa [Qrec] using (hb d x y).2
  | succ K ih =>
    intro x y
    rw [show K + 1 + d = (K + d) + 1 by ring]
    simp only [Qrec]
    have hle : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → |u * v| ≤ 1 := fun u v h1 h2 h3 h4 => by
      rw [abs_of_nonneg (mul_nonneg h1 h3)]; exact mul_le_one₀ h2 h3 h4
    exact Ex_mono (C := 1) (fun b => mul_le_mul_of_nonneg_left (ih _ _) (hw0 x y b))
      (fun b => hle _ _ (hw0 x y b) (hw1 x y b) (hb _ _ _).1 (hb _ _ _).2)
      (fun b => hle _ _ (hw0 x y b) (hw1 x y b) (hb _ _ _).1 (hb _ _ _).2)

/-- The black set of `real_place_wedge`. -/
def BlackT (t : ℕ) : ℤ → ℤ → Prop := fun j l => 1 ≤ j ∧ 1 ≤ l ∧ |thZ t j l| ≤ eps

/-- From `(0, 0)` with the white set `Wr t eps` equals from `(1, 3)` with `WB (BlackT t)`. -/
lemma Qrec_shift (t : ℕ) (lam : ℝ) : ∀ (K : ℕ) (x y : ℤ), 0 ≤ x → 0 ≤ y →
    Qrec (wt (Wr t eps) lam) (fun _ _ => 1) K x y =
      Qrec (wt (WB (BlackT t)) lam) (fun _ _ => 1) K (x + 1) (y + 3) := by
  intro K
  induction K with
  | zero => intro x y _ _; rfl
  | succ K ih =>
    intro x y hx hy
    simp only [Qrec]
    congr 1; funext b
    rw [ih (x + 1) (y + b) (by omega) (by omega),
      show x + 1 + 1 = x + 1 + 1 by rfl, show y + 3 + (b : ℤ) = y + b + 3 by ring]
    congr 1
    unfold wt
    have hiff : Wr t eps (x + 1) (y + 3) ↔ WB (BlackT t) (x + 1 + 1) (y + 3 + 3) := by
      simp only [Wr, WB, BlackT, add_sub_cancel_right]
      constructor
      · rintro h ⟨-, -, h'⟩; linarith
      · intro h; by_contra h'; exact h ⟨by omega, by omega, le_of_not_gt h'⟩
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; tauto)

/-! ### Decay -/

/-- **Fourier decay of the real-place perpetuity.** For every `A` there is `C` with
`‖E e(3^t R_m)‖ ≤ C t^{-A}` for all `t ≥ 1` and all `m ≥ 6t`, where `R_m = Σ_{i ≤ m} 3^{i-1}/2^{n_i+1}`
(`n_i` the partial sums of i.i.d. `Geom(1/2)` gaps; `Rv m (3^t/2)`). -/
theorem real_place_decay (A : ℝ) : ∃ C : ℝ, ∀ t m : ℕ, 1 ≤ t → 6 * t ≤ m →
    ‖Rv m ((3 : ℝ) ^ t / 2)‖ ≤ C * (t : ℝ) ^ (-A) := by
  set lam : ℝ := π ^ 2 * eps ^ 2 / 2 with hlamd
  have hlam : 0 < lam := by have := RealPlaceThetaCore.eps_pos; positivity
  obtain ⟨C, hC⟩ := WedgeStart.real_place_start (A := 4 * max A 1) (lam := lam)
    (by linarith [le_max_right A 1]) hlam
  refine ⟨max C 0, fun t m ht hm => ?_⟩
  obtain ⟨K, htK, hK3, hQ⟩ := hC t ht
  have hst : (3 : ℝ) ^ t / 2 = st t 0 0 := by simp [st]
  have h1 := Rv_le_Qrec t RealPlaceThetaCore.eps_pos.le (m % 2) (m / 2) 0 0
  rw [show 2 * (m / 2) + m % 2 = m by omega, ← hst] at h1
  have hKm : K ≤ m / 2 := by omega
  have h2 := Qrec_horizon_mono (Wr t eps) hlam.le (m / 2 - K) K 0 0
  rw [show K + (m / 2 - K) = m / 2 by omega] at h2
  have h3 := Qrec_shift t lam K 0 0 le_rfl le_rfl
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hpow : (t : ℝ) ^ (-(4 * max A 1 / 4)) ≤ (t : ℝ) ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le htr (by linarith [le_max_left A 1])
  have hnn : 0 ≤ (t : ℝ) ^ (-(4 * max A 1 / 4)) := Real.rpow_nonneg (by linarith) _
  push_cast at h1 h2 h3
  calc ‖Rv m ((3 : ℝ) ^ t / 2)‖ ≤ Qrec (wt (Wr t eps) lam) (fun _ _ => 1) (m / 2) 0 0 := h1
    _ ≤ Qrec (wt (Wr t eps) lam) (fun _ _ => 1) K 0 0 := h2
    _ = Qrec (wt (WB (BlackT t)) lam) (fun _ _ => 1) K 1 3 := by simpa using h3
    _ ≤ C * (t : ℝ) ^ (-(4 * max A 1 / 4)) := hQ
    _ ≤ max C 0 * (t : ℝ) ^ (-(4 * max A 1 / 4)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
    _ ≤ max C 0 * (t : ℝ) ^ (-A) := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)

end CollatzConjecture.RealPlaceFourier
