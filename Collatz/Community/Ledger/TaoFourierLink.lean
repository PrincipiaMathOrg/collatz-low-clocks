import Mathlib
import Collatz.Community.Ledger.TaoWhiteCancel
import Collatz.Community.Ledger.TaoBlackTriangles
import Collatz.Community.Ledger.TaoWalkCases
import Collatz.Community.Ledger.TaoExitTime

/-! # Tao §7.1: the Fourier sum `S_χ(n)` is bounded by the paired-walk program

Tao (Almost all Collatz orbits attain almost bounded values, (7.2)) considers
`S_χ(n) = E χ(2^{-a₁} + 3·2^{-a_{[1,2]}} + ⋯ + 3^{n-1} 2^{-a_{[1,n]}})` with `aᵢ` iid `Geom(2)`
and `χ(x) = e^{-2πi ξ x / 3^n}`. Writing `X_k = Σ_{i ≤ k} 3^{i-1} 2^{-a_{[1,i]}}`, one has
`X_k = 2^{-a₁}(1 + 3 X'_{k-1})`, so `Sv k x := E χ(x X_k)` satisfies the recursion `Sv` below and
`S_χ(n) = Sv n 1`.

Main result `norm_Schi_le`: for every `ε ≥ 0`,
`‖S_χ(n)‖ ≤ Qrec (wt W (π²ε²/2)) 1 ⌊n/2⌋ 0 0`, where `W(j,l) ⇔ |θ(j,l)| > ε` is Tao's white set.
This is Tao's reduction (7.5)–(7.10) (Prop 7.1 ⇐ Prop 7.3), with the sharper weight
`e^{-π²ε²/2}` in place of `e^{-ε³}`. -/

namespace CollatzConjecture.TaoFourier
open Real CollatzConjecture.TaoCosine CollatzConjecture.TaoTriangles CollatzConjecture.TaoWalk

variable (n : ℕ) (ξ : ZMod (3 ^ n))

/-- `1/2` in `ZMod (3^n)`. -/
noncomputable def hf : ZMod (3 ^ n) := (((u2 n)⁻¹ : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n))

lemma two_mul_hf : (2 : ZMod (3 ^ n)) * hf n = 1 := by
  rw [hf, ← u2_coe n, Units.mul_inv]

/-- `Sv k x = E χ(x X_k)` via the first-step recursion. -/
noncomputable def Sv : ℕ → ZMod (3 ^ n) → ℂ
  | 0, _ => 1
  | k + 1, x => ∑' a : ℕ, (((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
      (eM (ξ * (x * hf n ^ (a + 1))) * Sv k (3 * x * hf n ^ (a + 1)))

/-- Tao's `S_χ(n)`, (7.2). -/
noncomputable def Schi : ℂ := Sv n ξ n 1

lemma summable_half : Summable fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) :=
  (summable_geometric_two).mul_left (1 / 2) |>.congr fun a => by ring

lemma tsum_half : ∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) = 1 := by
  rw [show (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1)) = fun a => 1 / 2 * (1 / 2) ^ a by
    funext a; ring, tsum_mul_left, tsum_geometric_two]; norm_num

lemma Sv_norm_le : ∀ (k : ℕ) (x : ZMod (3 ^ n)), ‖Sv n ξ k x‖ ≤ 1 := by
  intro k
  induction k with
  | zero => intro x; simp [Sv]
  | succ k ih =>
    intro x
    simp only [Sv]
    have hb : ∀ a : ℕ, ‖(((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
        (eM (ξ * (x * hf n ^ (a + 1))) * Sv n ξ k (3 * x * hf n ^ (a + 1)))‖ ≤
        (1 / 2 : ℝ) ^ (a + 1) := fun a => by
      rw [norm_mul, norm_mul, norm_eM, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), one_mul]
      exact mul_le_of_le_one_right (by positivity) (ih _)
    have hs : Summable fun a : ℕ => ‖(((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
        (eM (ξ * (x * hf n ^ (a + 1))) * Sv n ξ k (3 * x * hf n ^ (a + 1)))‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb summable_half
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    exact (Summable.tsum_le_tsum hb hs summable_half).trans (le_of_eq (tsum_half))

/-- Regrouping a double series along antidiagonals. -/
lemma tsum_regroup {F : ℕ × ℕ → ℂ} (hF : Summable F) :
    ∑' a, ∑' c, F (a, c) = ∑' N, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N, F kl := by
  rw [← hF.tsum_prod,
    ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq F]
  conv_rhs => enter [1, N]; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  exact (((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.mpr
    hF).tsum_sigma' fun N => (hasSum_fintype _).summable)

/-- The state `9^j 2^{-l}` of the paired walk. -/
noncomputable def st (j l : ℕ) : ZMod (3 ^ n) := 9 ^ j * hf n ^ l

/-- The white test of the weight is Tao's: `θ(j+1, l+3)` is the phase of `f(9^j 2^{-l}·2^{-3}, 3)`. -/
lemma theta_eq (j l : ℕ) :
    theta n ξ ((j : ℤ) + 1) ((l : ℤ) + 3) = sfr (ξ * (2 * (st n j l * hf n ^ 3))) := by
  have key : xph n ξ ((j : ℤ) + 1) ((l : ℤ) + 3) = ξ * (2 * (st n j l * hf n ^ 3)) := by
    unfold xph
    rw [show ((j : ℤ) + 1 - 1).toNat = j by omega, show (l : ℤ) + 3 - 1 = ((l + 2 : ℕ) : ℤ) by
      push_cast; ring, zpow_natCast, Units.val_pow_eq_pow_val, st, ← hf]
    have h2 := two_mul_hf n
    calc ξ * 9 ^ j * hf n ^ (l + 2) = ξ * (9 ^ j * hf n ^ (l + 2) * ((2 : ZMod (3 ^ n)) * hf n)) := by
          rw [h2, mul_one, mul_assoc]
      _ = ξ * (2 * (9 ^ j * hf n ^ l * hf n ^ 3)) := by ring
  unfold theta sfrac sfr; rw [key]

/-- The `(a₁-1, a₂-1)` term of two steps of the recursion. -/
noncomputable def Fterm (m : ℕ) (x : ZMod (3 ^ n)) (p : ℕ × ℕ) : ℂ :=
  (((1 / 2 : ℝ) ^ (p.1 + 1) : ℝ) : ℂ) *
      (eM (ξ * (x * hf n ^ (p.1 + 1))) * ((((1 / 2 : ℝ) ^ (p.2 + 1) : ℝ) : ℂ) *
        (eM (ξ * (3 * x * hf n ^ (p.1 + 1) * hf n ^ (p.2 + 1))) *
          Sv n ξ m (3 * (3 * x * hf n ^ (p.1 + 1)) * hf n ^ (p.2 + 1)))))

/-- Two steps of the recursion, regrouped by `b = a₁ + a₂ = N + 2`. -/
lemma Sv_two (m : ℕ) (x : ZMod (3 ^ n)) :
    Sv n ξ (m + 2) x = ∑' N : ℕ, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N,
      (((1 / 2 : ℝ) ^ (N + 2) : ℝ) : ℂ) * (eM (ξ * (x * hf n ^ (kl.1 + 1))) *
        eM (ξ * (3 * x * hf n ^ (N + 2)))) * Sv n ξ m (9 * x * hf n ^ (N + 2)) := by
  have hg : Summable fun p : ℕ × ℕ => (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2) ^ (p.2 + 1) :=
    Summable.mul_of_nonneg (f := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1))
      (g := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1)) summable_half summable_half
      (Pi.le_def.mpr fun a => pow_nonneg (by norm_num) _)
      (Pi.le_def.mpr fun a => pow_nonneg (by norm_num) _)
  have hF : Summable (Fterm n ξ m x) := by
    refine Summable.of_norm_bounded hg (fun p => ?_)
    simp only [Fterm, norm_mul, norm_eM, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 / 2) ^ (p.1 + 1)),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 / 2) ^ (p.2 + 1)), one_mul]
    have := Sv_norm_le n ξ m (3 * (3 * x * hf n ^ (p.1 + 1)) * hf n ^ (p.2 + 1))
    have h1 : (0:ℝ) ≤ (1 / 2) ^ (p.1 + 1) := by positivity
    have h2 : (0:ℝ) ≤ (1 / 2) ^ (p.2 + 1) := by positivity
    calc (1 / 2 : ℝ) ^ (p.1 + 1) * ((1 / 2) ^ (p.2 + 1) * ‖Sv n ξ m _‖)
        ≤ (1 / 2 : ℝ) ^ (p.1 + 1) * ((1 / 2) ^ (p.2 + 1) * 1) := by gcongr
      _ = _ := by ring
  have e1 : Sv n ξ (m + 2) x = ∑' a, ∑' c, Fterm n ξ m x (a, c) := by
    simp only [Sv, Fterm]
    congr 1; funext a
    rw [← tsum_mul_left, ← tsum_mul_left]
  rw [e1, tsum_regroup hF]
  congr 1; funext N
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  have hp : hf n ^ (kl.1 + 1) * hf n ^ (kl.2 + 1) = hf n ^ (N + 2) := by
    rw [← pow_add]; congr 1; omega
  have hq : ((1 / 2 : ℝ) ^ (kl.1 + 1) * (1 / 2) ^ (kl.2 + 1)) = (1 / 2 : ℝ) ^ (N + 2) := by
    rw [← pow_add]; congr 1; omega
  simp only [Fterm]
  rw [show 3 * x * hf n ^ (kl.1 + 1) * hf n ^ (kl.2 + 1) = 3 * x * hf n ^ (N + 2) by
      rw [mul_assoc, hp],
    show 3 * (3 * x * hf n ^ (kl.1 + 1)) * hf n ^ (kl.2 + 1) = 9 * x * hf n ^ (N + 2) by
      rw [← hp]; ring, ← hq]
  push_cast; ring

/-- The pair sum at `b = 3` is `2 f(x 2^{-3}, 3)`. -/
lemma pair_three (x : ZMod (3 ^ n)) :
    ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal 1, eM (ξ * (x * hf n ^ (kl.1 + 1))) *
      eM (ξ * (3 * x * hf n ^ (1 + 2))) = 2 * f3 ξ (x * hf n ^ 3) := by
  have h2 := two_mul_hf n
  rw [show Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} by decide, Finset.sum_pair (by decide)]
  simp only
  rw [← eM_add, ← eM_add, f3]
  have e7 : ξ * (x * hf n ^ (0 + 1)) + ξ * (3 * x * hf n ^ (1 + 2)) = ξ * (7 * (x * hf n ^ 3)) := by
    linear_combination (-(ξ * x * hf n) * (1 + 2 * hf n)) * h2
  have e5 : ξ * (x * hf n ^ (1 + 1)) + ξ * (3 * x * hf n ^ (1 + 2)) = ξ * (5 * (x * hf n ^ 3)) := by
    linear_combination (-(ξ * x * hf n ^ 2)) * h2
  rw [e7, e5]; ring

/-- Norm of the regrouped `N`-th term. -/
lemma inner_norm_le (m : ℕ) (x : ZMod (3 ^ n)) (N : ℕ) (c : ℝ) (_hc0 : 0 ≤ c)
    (hc : N = 1 → ‖f3 ξ (x * hf n ^ 3)‖ ≤ c) (hc1 : 1 ≤ c ∨ N = 1) :
    ‖∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N,
      (((1 / 2 : ℝ) ^ (N + 2) : ℝ) : ℂ) * (eM (ξ * (x * hf n ^ (kl.1 + 1))) *
        eM (ξ * (3 * x * hf n ^ (N + 2)))) * Sv n ξ m (9 * x * hf n ^ (N + 2))‖ ≤
      pas (N + 2) * c * ‖Sv n ξ m (9 * x * hf n ^ (N + 2))‖ := by
  rw [← Finset.sum_mul, ← Finset.mul_sum, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpas : pas (N + 2) = (N + 1) * (1 / 2 : ℝ) ^ (N + 2) := by
    unfold pas; rw [show N + 2 - 1 = N + 1 by omega]; push_cast; ring
  rw [hpas]
  have hS := norm_nonneg (Sv n ξ m (9 * x * hf n ^ (N + 2)))
  have key : ‖∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N, eM (ξ * (x * hf n ^ (kl.1 + 1))) *
      eM (ξ * (3 * x * hf n ^ (N + 2)))‖ ≤ (N + 1) * c := by
    by_cases hN : N = 1
    · subst hN
      rw [pair_three, norm_mul]; norm_num
      exact hc rfl
    · have hc1' : 1 ≤ c := hc1.resolve_right hN
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, norm_eM, mul_one, Finset.sum_const, Finset.Nat.card_antidiagonal,
        nsmul_eq_mul]
      push_cast; nlinarith
  calc (1 / 2 : ℝ) ^ (N + 2) * ‖∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N, eM (ξ * (x * hf n ^ (kl.1 + 1))) *
        eM (ξ * (3 * x * hf n ^ (N + 2)))‖ * ‖Sv n ξ m (9 * x * hf n ^ (N + 2))‖
      ≤ (1 / 2 : ℝ) ^ (N + 2) * ((N + 1) * c) * ‖Sv n ξ m (9 * x * hf n ^ (N + 2))‖ := by
        gcongr
    _ = _ := by ring

/-- Tao's white set at threshold `ε`. -/
def White (ε : ℝ) : ℤ → ℤ → Prop := fun J L => ε < |theta n ξ J L|

/-- **Tao (7.5)–(7.10), paired-walk form.** -/
theorem Sv_le_Qrec {ε : ℝ} (hε : 0 ≤ ε) (r : ℕ) : ∀ (K j l : ℕ),
    ‖Sv n ξ (2 * K + r) (st n j l)‖ ≤
      Qrec (wt (White n ξ ε) (π ^ 2 * ε ^ 2 / 2)) (fun _ _ => 1) K j l := by
  have hlam : (0:ℝ) ≤ π ^ 2 * ε ^ 2 / 2 := by positivity
  intro K
  induction K with
  | zero => intro j l; simpa [Qrec] using Sv_norm_le n ξ r _
  | succ K ih =>
    intro j l
    set w := wt (White n ξ ε) (π ^ 2 * ε ^ 2 / 2)
    set Q := Qrec w (fun _ _ => (1:ℝ)) K
    have hQ : ∀ x y, 0 ≤ Q x y ∧ Q x y ≤ 1 := fun x y =>
      Qrec_bounds (fun _ _ _ => wt_nonneg _ _ _ _ _) (fun _ _ _ => wt_le_one _ hlam _ _ _)
        (fun _ _ => zero_le_one) (fun _ _ => le_rfl) K x y
    rw [show 2 * (K + 1) + r = (2 * K + r) + 2 by ring, Sv_two]
    -- bound each regrouped term
    have hterm : ∀ N : ℕ, ‖∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N,
        (((1 / 2 : ℝ) ^ (N + 2) : ℝ) : ℂ) * (eM (ξ * (st n j l * hf n ^ (kl.1 + 1))) *
          eM (ξ * (3 * st n j l * hf n ^ (N + 2)))) *
          Sv n ξ (2 * K + r) (9 * st n j l * hf n ^ (N + 2))‖ ≤
        pas (N + 2) * (w j l (N + 2) * Q ((j : ℤ) + 1) ((l : ℤ) + (N + 2 : ℕ))) := by
      intro N
      have hst : 9 * st n j l * hf n ^ (N + 2) = st n (j + 1) (l + (N + 2)) := by
        unfold st; ring
      have hw0 := wt_nonneg (White n ξ ε) (π ^ 2 * ε ^ 2 / 2) j l (N + 2)
      refine (inner_norm_le n ξ _ _ N (w j l (N + 2)) hw0 (fun hN => ?_) ?_).trans ?_
      · subst hN
        by_cases hW : White n ξ ε ((j : ℤ) + 1) ((l : ℤ) + 3)
        · have : w j l (1 + 2) = exp (-(π ^ 2 * ε ^ 2 / 2)) := by
            simp only [w, wt]; rw [if_pos ⟨rfl, hW⟩]
          rw [this]
          refine (f3_white ξ _ hε ?_).trans (le_of_eq (by ring_nf))
          rw [← theta_eq]; exact hW
        · have : w j l (1 + 2) = 1 := by
            simp only [w, wt]; rw [if_neg (fun h => hW h.2)]
          rw [this, f3_norm]; exact abs_cos_le_one _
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
    refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum)).trans
      ((Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum)
        hsum).trans (le_of_eq ?_))
    simp only [Qrec, Ex]
    have hs2 : Summable fun b : ℕ => pas b * (w j l b * Q ((j : ℤ) + 1) ((l : ℤ) + b)) :=
      summable_mul (C := 1) (fun b => by
        rw [abs_of_nonneg (mul_nonneg (wt_nonneg _ _ _ _ _) (hQ _ _).1)]
        exact mul_le_one₀ (wt_le_one _ hlam _ _ _) (hQ _ _).1 (hQ _ _).2)
    rw [← hs2.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, pas]

/-- **Tao, Prop 7.1 ⇐ Prop 7.3.** `‖S_χ(n)‖` is at most the paired-walk program over `⌊n/2⌋`
steps with white weight `e^{-π²ε²/2}`. -/
theorem norm_Schi_le {ε : ℝ} (hε : 0 ≤ ε) :
    ‖Schi n ξ‖ ≤ Qrec (wt (White n ξ ε) (π ^ 2 * ε ^ 2 / 2)) (fun _ _ => 1) (n / 2) 0 0 := by
  have h := Sv_le_Qrec n ξ hε (n % 2) (n / 2) 0 0
  rw [show 2 * (n / 2) + n % 2 = n by omega] at h
  simpa [Schi, st] using h

end CollatzConjecture.TaoFourier
