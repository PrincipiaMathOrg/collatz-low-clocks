import Mathlib
import Collatz.Community.Ledger.RealPlaceFourier

/-! # (D+) at the real place for `L ≥ 20 t` levels: `Σ_s |E[e(3^t φ_L) ; S = s]| ≤ C_A t^{-A}`

n-654253c9bb §1: index `L` levels from the bottom; a path chooses pass or stay at each level
(probability `1/2` each); a pass at level `n` with `r` passes below contributes `3^{t+r}/2^{n+1}`.
`V_L(s, t) = 2^{-L} Σ_{s passes} e(φ_t)` and `ε_L(t) = Σ_s |V_L(s, t)|`. For `t ≥ 0`, `φ_t` is a
real number and here `H L (3^t/2) s` is `V_L(s, t)` up to complex conjugation (`e(y) = e^{-2πiy}`
in `ce`), so `TV L (3^t/2) = ε_L(t)`.

* `H`: the bottom-up recursion `H (L+1) x s = ½ H L (x/2) s + ½ e(x/2) H L (3x/2) (s-1)`.
* `one_pass`, `two_pass`: first pass, then the second pass, regrouped by `b = a₁ + a₂ + 2` (`AN`);
  this is the swap step of n-6e0dae270f §0 and n-654253c9bb addendum 2 (iv): `|·|` is taken after
  summing over the position of the first pass of each pair, before summing over `s`.
* `TV_pair`: `TV L x ≤ Σ_{N < L-1} ‖A_N(x)‖ TV (L-N-2) (9x/2^{N+2}) + (L+1) 2^{-L}`.
* `AN_norm_le`: `‖A_N(3^{t+2j}/2^{l+1})‖ ≤ pas (N+2) · wt (Wr t ε) (π²ε²/2) j l (N+2)`.
* `TV_le_Qrec`: `TV L (3^{t+2j}/2^{l+1}) ≤ Q_K(j, l) + 2·5^K (3/4)^L` (the paired walk of
  `RealPlaceFourier`, plus a Chernoff bound for `K` pairs using more than `L` levels).
* `real_place_Dplus`: for every `A` there is `C` with `ε_L(t) ≤ C t^{-A}` for `t ≥ 1`, `L ≥ 20 t`.

Not covered: `L < 20 t` (the window identity of n-654253c9bb §4 uses `ε_k(t)` for `|t|` up to about
`1.5 k`, so the range `2k/3 ≲ t ≤ k/20` is still open); `t ≤ 0` (Tao's Prop. 1.17, addendum 1 of
n-654253c9bb, not in Lean); (G). Collatz is not proved; `noNontrivialCycle` and
`noDivergentOrbit` are not discharged. -/

namespace CollatzConjecture.RealPlaceDplus
open Real CollatzConjecture.TaoGeom CollatzConjecture.TaoWalk CollatzConjecture.TaoCosine
open CollatzConjecture.RealPlaceBlocks CollatzConjecture.RealPlaceFourier
open CollatzConjecture.RealPlaceThetaCore (eps signedFrac)

/-! ### The level-truncated sum with the pass count -/

/-- `H L x s = E[e(φ) ; S = s]` over `L` levels, each a pass with probability `1/2`, where a pass at
the next level contributes `x/2` and multiplies the next contribution by `3` (levels halve it):
`H k (3^t/2) s = V_k(s, t)` of n-654253c9bb §1 for `t ≥ 0`. -/
noncomputable def H : ℕ → ℝ → ℤ → ℂ
  | 0, _, s => if s = 0 then 1 else 0
  | L + 1, x, s => (1 / 2 : ℂ) * H L (x / 2) s + (1 / 2 : ℂ) * (ce (x / 2) * H L (3 * x / 2) (s - 1))

lemma H_supp : ∀ (L : ℕ) (x : ℝ) (s : ℤ), (s < 0 ∨ (L : ℤ) < s) → H L x s = 0 := by
  intro L
  induction L with
  | zero => intro x s hs; simp only [H]; rw [if_neg (by omega)]
  | succ L ih =>
    intro x s hs
    simp only [H]
    rw [ih _ s (by omega), ih _ (s - 1) (by omega)]; simp

lemma H_summable (L : ℕ) (x : ℝ) : Summable fun s : ℤ => ‖H L x s‖ :=
  summable_of_ne_finset_zero (s := Finset.Icc 0 (L : ℤ)) fun s hs => by
    rw [Finset.mem_Icc] at hs
    rw [H_supp L x s (by omega), norm_zero]

/-- Total variation over the pass count: `Σ_s |V(s)|`. -/
noncomputable def TV (L : ℕ) (x : ℝ) : ℝ := ∑' s : ℤ, ‖H L x s‖

lemma TV_nonneg (L : ℕ) (x : ℝ) : 0 ≤ TV L x := tsum_nonneg fun _ => norm_nonneg _

lemma tsum_shift (f : ℤ → ℝ) (c : ℤ) : ∑' s : ℤ, f (s - c) = ∑' s : ℤ, f s :=
  (Equiv.subRight c).tsum_eq f

lemma summable_shift {f : ℤ → ℝ} (hf : Summable f) (c : ℤ) : Summable fun s : ℤ => f (s - c) :=
  (Equiv.subRight c).summable_iff.mpr hf

lemma TV_le_one : ∀ (L : ℕ) (x : ℝ), TV L x ≤ 1 := by
  intro L
  induction L with
  | zero =>
    intro x
    unfold TV
    have : (fun s : ℤ => ‖H 0 x s‖) = fun s => if s = 0 then 1 else 0 := by
      funext s; simp only [H]; split_ifs <;> simp
    rw [this, tsum_ite_eq]
  | succ L ih =>
    intro x
    unfold TV
    have hle : ∀ s : ℤ, ‖H (L + 1) x s‖ ≤ (1 / 2) * ‖H L (x / 2) s‖ + (1 / 2) * ‖H L (3 * x / 2) (s - 1)‖ := by
      intro s
      simp only [H]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_ce, one_mul]
      norm_num
    have h1 := H_summable L (x / 2)
    have h2 := summable_shift (H_summable L (3 * x / 2)) 1
    refine (Summable.tsum_le_tsum hle (H_summable _ _) ((h1.mul_left _).add (h2.mul_left _))).trans ?_
    rw [Summable.tsum_add (h1.mul_left _) (h2.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_shift (fun s => ‖H L (3 * x / 2) s‖) 1]
    have := ih (x / 2); have := ih (3 * x / 2)
    unfold TV at *
    linarith

/-- **One pass.** `H L x s = Σ_{a < L} 2^{-(a+1)} e(x/2^{a+1}) H (L-a-1) (3x/2^{a+1}) (s-1) + 2^{-L} [s = 0]`. -/
lemma one_pass : ∀ (L : ℕ) (x : ℝ) (s : ℤ), H L x s =
    ∑ a ∈ Finset.range L, (((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
      (ce (x / 2 ^ (a + 1)) * H (L - a - 1) (3 * x / 2 ^ (a + 1)) (s - 1)) +
    (((1 / 2 : ℝ) ^ L : ℝ) : ℂ) * (if s = 0 then 1 else 0) := by
  intro L
  induction L with
  | zero => intro x s; simp [H]
  | succ L ih =>
    intro x s
    rw [H, ih (x / 2) s, Finset.sum_range_succ']
    have e1 : ∀ a : ℕ, x / 2 / 2 ^ (a + 1) = x / 2 ^ (a + 1 + 1) := fun a => by
      rw [div_div, pow_succ (2 : ℝ) (a + 1)]; ring
    have e2 : ∀ a : ℕ, 3 * (x / 2) / 2 ^ (a + 1) = 3 * x / 2 ^ (a + 1 + 1) := fun a => by
      rw [pow_succ (2 : ℝ) (a + 1)]; ring
    have e3 : ∀ a : ℕ, L + 1 - (a + 1) - 1 = L - a - 1 := fun a => by omega
    simp only [e1, e2, e3]
    rw [show L + 1 - 0 - 1 = L by omega]
    push_cast
    rw [mul_add, Finset.mul_sum, pow_one, pow_one]
    have hs : ∀ a ∈ Finset.range L, (1 / 2 : ℂ) * ((1 / 2) ^ (a + 1) *
        (ce (x / 2 ^ (a + 1 + 1)) * H (L - a - 1) (3 * x / 2 ^ (a + 1 + 1)) (s - 1))) =
        (1 / 2) ^ (a + 1 + 1) *
        (ce (x / 2 ^ (a + 1 + 1)) * H (L - a - 1) (3 * x / 2 ^ (a + 1 + 1)) (s - 1)) :=
      fun a _ => by ring
    rw [Finset.sum_congr rfl hs]
    ring


lemma sum_regroup {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → M) (L : ℕ) :
    ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range (L - a - 1), F a b =
      ∑ N ∈ Finset.range (L - 1), ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N, F kl.1 kl.2 := by
  have key : ∀ M : ℕ, ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M - a), F a b =
      ∑ N ∈ Finset.range M, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N, F kl.1 kl.2 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, show M + 1 - (M + 1) = 0 by omega, Finset.range_zero,
        Finset.sum_empty, add_zero, Finset.sum_range_succ (fun N =>
          ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N, F kl.1 kl.2), ← ih,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      rw [show M + 1 - a = (M - a) + 1 by omega, Finset.sum_range_succ]
  rcases L with _ | M
  · simp
  · rw [show M + 1 - 1 = M by omega, ← key M]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show M + 1 - a - 1 = M - a by omega]

/-- The pair coefficient: `A_N(x) = 2^{-(N+2)} Σ_{a₁+a₂=N} e(x/2^{a₁+1}) e(3x/2^{N+2})`. -/
noncomputable def AN (x : ℝ) (N : ℕ) : ℂ :=
  ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N,
    (((1 / 2 : ℝ) ^ (N + 2) : ℝ) : ℂ) * (ce (x / 2 ^ (kl.1 + 1)) * ce (3 * x / 2 ^ (N + 2)))

/-- The single-pass remainder. -/
noncomputable def Bs (L : ℕ) (x : ℝ) (s : ℤ) : ℂ :=
  ∑ a ∈ Finset.range L, (((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
    (ce (x / 2 ^ (a + 1)) * ((((1 / 2 : ℝ) ^ (L - a - 1) : ℝ) : ℂ) * (if s - 1 = 0 then 1 else 0)))

/-- **Two passes**, regrouped by `b = a₁ + a₂ + 2`. -/
lemma two_pass (L : ℕ) (x : ℝ) (s : ℤ) : H L x s =
    ∑ N ∈ Finset.range (L - 1), AN x N * H (L - N - 2) (9 * x / 2 ^ (N + 2)) (s - 2) +
      Bs L x s + (((1 / 2 : ℝ) ^ L : ℝ) : ℂ) * (if s = 0 then 1 else 0) := by
  rw [one_pass L x s]
  congr 1
  have hin : ∀ a ∈ Finset.range L, (((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
      (ce (x / 2 ^ (a + 1)) * H (L - a - 1) (3 * x / 2 ^ (a + 1)) (s - 1)) =
      ∑ b ∈ Finset.range (L - a - 1), (((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
        (ce (x / 2 ^ (a + 1)) * ((((1 / 2 : ℝ) ^ (b + 1) : ℝ) : ℂ) *
          (ce (3 * x / 2 ^ (a + 1) / 2 ^ (b + 1)) *
            H (L - a - 1 - b - 1) (3 * (3 * x / 2 ^ (a + 1)) / 2 ^ (b + 1)) (s - 1 - 1)))) +
      (((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
        (ce (x / 2 ^ (a + 1)) * ((((1 / 2 : ℝ) ^ (L - a - 1) : ℝ) : ℂ) *
          (if s - 1 = 0 then 1 else 0))) := by
    intro a _
    rw [one_pass (L - a - 1) _ (s - 1), mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, sum_regroup, Bs]
  congr 1
  refine Finset.sum_congr rfl fun N hN => ?_
  rw [Finset.mem_range] at hN
  unfold AN
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  have hp : (2 : ℝ) ^ (kl.1 + 1) * 2 ^ (kl.2 + 1) = 2 ^ (N + 2) := by
    rw [← pow_add]; congr 1; omega
  have hq : ((1 / 2 : ℝ) ^ (kl.1 + 1) * (1 / 2) ^ (kl.2 + 1)) = (1 / 2 : ℝ) ^ (N + 2) := by
    rw [← pow_add]; congr 1; omega
  rw [show L - kl.1 - 1 - kl.2 - 1 = L - N - 2 by omega, show s - 1 - 1 = s - 2 by ring,
    show 3 * x / 2 ^ (kl.1 + 1) / 2 ^ (kl.2 + 1) = 3 * x / 2 ^ (N + 2) by rw [div_div, hp],
    show 3 * (3 * x / 2 ^ (kl.1 + 1)) / 2 ^ (kl.2 + 1) = 9 * x / 2 ^ (N + 2) by
      rw [← hp]; field_simp; ring, ← hq]
  push_cast; ring

lemma Bs_norm (L : ℕ) (x : ℝ) (s : ℤ) :
    ‖Bs L x s‖ ≤ L * (1 / 2 : ℝ) ^ L * (if s = 1 then 1 else 0) := by
  unfold Bs
  refine (norm_sum_le _ _).trans ?_
  have : ∀ a ∈ Finset.range L, ‖(((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
      (ce (x / 2 ^ (a + 1)) * ((((1 / 2 : ℝ) ^ (L - a - 1) : ℝ) : ℂ) *
        (if s - 1 = 0 then (1 : ℂ) else 0)))‖ = (1 / 2 : ℝ) ^ L * (if s = 1 then 1 else 0) := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [norm_mul, norm_mul, norm_mul, norm_ce, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), one_mul, ← mul_assoc, ← pow_add,
      show a + 1 + (L - a - 1) = L by omega]
    congr 1
    by_cases h : s = 1
    · rw [if_pos (by omega), if_pos h]; simp
    · rw [if_neg (by omega), if_neg h]; simp
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring_nf; exact le_rfl

/-- `TV L x ≤ Σ_{N < L-1} ‖A_N(x)‖ TV (L-N-2) (9x/2^{N+2}) + (L+1) 2^{-L}`. -/
lemma TV_pair (L : ℕ) (x : ℝ) : TV L x ≤
    ∑ N ∈ Finset.range (L - 1), ‖AN x N‖ * TV (L - N - 2) (9 * x / 2 ^ (N + 2)) +
      (L + 1) * (1 / 2 : ℝ) ^ L := by
  have hpt : ∀ s : ℤ, ‖H L x s‖ ≤
      ∑ N ∈ Finset.range (L - 1), ‖AN x N‖ * ‖H (L - N - 2) (9 * x / 2 ^ (N + 2)) (s - 2)‖ +
        (L * (1 / 2 : ℝ) ^ L * (if s = 1 then 1 else 0) +
          (1 / 2 : ℝ) ^ L * (if s = 0 then 1 else 0)) := by
    intro s
    rw [two_pass]
    have h1 := (norm_sum_le (Finset.range (L - 1)) fun N =>
      AN x N * H (L - N - 2) (9 * x / 2 ^ (N + 2)) (s - 2)).trans (le_of_eq (Finset.sum_congr rfl
        fun N _ => norm_mul _ _))
    have h2 := Bs_norm L x s
    have h3 : ‖(((1 / 2 : ℝ) ^ L : ℝ) : ℂ) * (if s = 0 then (1 : ℂ) else 0)‖ ≤
        (1 / 2 : ℝ) ^ L * (if s = 0 then 1 else 0) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      split_ifs <;> simp
    have h4 := norm_add₃_le (a := ∑ N ∈ Finset.range (L - 1),
      AN x N * H (L - N - 2) (9 * x / 2 ^ (N + 2)) (s - 2)) (b := Bs L x s)
      (c := (((1 / 2 : ℝ) ^ L : ℝ) : ℂ) * (if s = 0 then (1 : ℂ) else 0))
    linarith
  have hsN : ∀ N ∈ Finset.range (L - 1), Summable fun s : ℤ =>
      ‖AN x N‖ * ‖H (L - N - 2) (9 * x / 2 ^ (N + 2)) (s - 2)‖ :=
    fun N _ => (summable_shift (H_summable _ _) 2).mul_left _
  have hs1 : Summable fun s : ℤ => (L * (1 / 2 : ℝ) ^ L * (if s = 1 then 1 else 0) +
      (1 / 2 : ℝ) ^ L * (if s = 0 then 1 else 0)) :=
    summable_of_ne_finset_zero (s := {0, 1}) fun s hs => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      rw [if_neg hs.2, if_neg hs.1]; ring
  have hsum := (summable_sum hsN).add hs1
  unfold TV
  refine (Summable.tsum_le_tsum hpt (H_summable _ _) hsum).trans (le_of_eq ?_)
  rw [Summable.tsum_add (summable_sum hsN) hs1, Summable.tsum_finsetSum hsN]
  congr 1
  · refine Finset.sum_congr rfl fun N _ => ?_
    rw [tsum_mul_left, tsum_shift (fun s => ‖H (L - N - 2) (9 * x / 2 ^ (N + 2)) s‖) 2]
  · rw [Summable.tsum_add, tsum_mul_left, tsum_mul_left, tsum_ite_eq, tsum_ite_eq]
    · ring
    · exact (summable_of_ne_finset_zero (s := {1}) fun s hs => by
        rw [Finset.mem_singleton] at hs; rw [if_neg hs]; ring)
    · exact (summable_of_ne_finset_zero (s := {0}) fun s hs => by
        rw [Finset.mem_singleton] at hs; rw [if_neg hs]; ring)


/-! ### The paired walk dominates the total variation -/

lemma AN_norm_le (t j l N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖AN (st t j l) N‖ ≤ pas (N + 2) * wt (Wr t ε) (π ^ 2 * ε ^ 2 / 2) j l (N + 2) := by
  set w := wt (Wr t ε) (π ^ 2 * ε ^ 2 / 2)
  have hw0 := wt_nonneg (Wr t ε) (π ^ 2 * ε ^ 2 / 2) j l (N + 2)
  have h := inner_norm_le 0 (st t j l) N (w j l (N + 2)) hw0 (fun hN => by
      subst hN
      by_cases hW : Wr t ε ((j : ℤ) + 1) ((l : ℤ) + 3)
      · have : w j l (1 + 2) = exp (-(π ^ 2 * ε ^ 2 / 2)) := by
          simp only [w, wt]; rw [if_pos ⟨rfl, hW⟩]
        rw [this]
        refine f3r_white _ hε ?_
        rw [← thZ_eq]; exact hW
      · have : w j l (1 + 2) = 1 := by
          simp only [w, wt]; rw [if_neg (fun h => hW h.2)]
        rw [this]; exact f3r_norm_le_one _) (by
      by_cases hN : N = 1
      · exact Or.inr hN
      · left; simp only [w, wt]; rw [if_neg (fun h => hN (by omega))])
  simp only [Rv, mul_one, norm_one] at h
  exact h

lemma Qrec_succ_eq (W : ℤ → ℤ → Prop) {lam : ℝ} (hlam : 0 ≤ lam) (K : ℕ) (j l : ℕ) :
    Qrec (wt W lam) (fun _ _ => 1) (K + 1) j l = ∑' N : ℕ, pas (N + 2) *
      (wt W lam j l (N + 2) * Qrec (wt W lam) (fun _ _ => 1) K ((j : ℤ) + 1) ((l : ℤ) + (N + 2 : ℕ))) := by
  have hQ := Qrec_bounds (wt_nonneg W lam) (wt_le_one W hlam) (fun _ _ => zero_le_one)
    (fun _ _ => le_rfl) K
  simp only [Qrec, Ex]
  have hs2 : Summable fun b : ℕ => pas b * (wt W lam j l b *
      Qrec (wt W lam) (fun _ _ => 1) K ((j : ℤ) + 1) ((l : ℤ) + b)) :=
    summable_mul (C := 1) (fun b => by
      rw [abs_of_nonneg (mul_nonneg (wt_nonneg _ _ _ _ _) (hQ _ _).1)]
      exact mul_le_one₀ (wt_le_one _ hlam _ _ _) (hQ _ _).1 (hQ _ _).2)
  rw [← hs2.sum_add_tsum_nat_add 2]
  simp [Finset.sum_range_succ, pas]

lemma sum_lin_geom (M : ℕ) :
    ∑ N ∈ Finset.range M, ((N : ℝ) + 1) * (2 / 3 : ℝ) ^ N = 9 - (3 * M + 9) * (2 / 3 : ℝ) ^ M := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring

lemma pas_tilt_sum (L : ℕ) :
    ∑ N ∈ Finset.range (L - 1), pas (N + 2) * (3 / 4 : ℝ) ^ (L - N - 2) ≤ 4 * (3 / 4 : ℝ) ^ L := by
  have hterm : ∀ N ∈ Finset.range (L - 1), pas (N + 2) * (3 / 4 : ℝ) ^ (L - N - 2) =
      (4 / 9) * (3 / 4 : ℝ) ^ L * (((N : ℝ) + 1) * (2 / 3 : ℝ) ^ N) := by
    intro N hN
    rw [Finset.mem_range] at hN
    have hL : (3 / 4 : ℝ) ^ L = (3 / 4 : ℝ) ^ (L - N - 2) * (3 / 4) ^ (N + 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hL]
    unfold pas
    rw [show N + 2 - 1 = N + 1 by omega]
    push_cast
    have h : (3 / 4 : ℝ) ^ (N + 2) * (2 / 3) ^ N = 9 / 16 * (1 / 2) ^ N := by
      rw [pow_add, mul_right_comm, ← mul_pow]; norm_num; ring
    linear_combination (-(4 / 9) * ((N : ℝ) + 1) * (3 / 4 : ℝ) ^ (L - N - 2)) * h
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_lin_geom]
  have : 0 ≤ (3 * ((L - 1 : ℕ) : ℝ) + 9) * (2 / 3 : ℝ) ^ (L - 1) := by positivity
  have h0 : 0 ≤ (3 / 4 : ℝ) ^ L := by positivity
  nlinarith

lemma lin_half_le (L : ℕ) : ((L : ℝ) + 1) * (1 / 2 : ℝ) ^ L ≤ 2 * (3 / 4 : ℝ) ^ L := by
  have hb := one_add_mul_le_pow (a := (1 / 2 : ℝ)) (by norm_num) L
  have h1 : (1 / 2 : ℝ) ^ L * (3 / 2) ^ L = (3 / 4) ^ L := by rw [← mul_pow]; norm_num
  have h2 : (0 : ℝ) ≤ (1 / 2) ^ L := by positivity
  norm_num at hb
  nlinarith

/-- **The paired walk dominates `Σ_s |V_L(s, t)|`**, up to the event that `K` pairs use more than
`L` levels: `TV L (3^{t+2j}/2^{l+1}) ≤ Q_K(j, l) + 2·5^K (3/4)^L`. -/
theorem TV_le_Qrec (t : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : ∀ (K j l L : ℕ),
    TV L (st t j l) ≤ Qrec (wt (Wr t ε) (π ^ 2 * ε ^ 2 / 2)) (fun _ _ => 1) K j l +
      2 * 5 ^ K * (3 / 4 : ℝ) ^ L := by
  have hlam : (0:ℝ) ≤ π ^ 2 * ε ^ 2 / 2 := by positivity
  intro K
  induction K with
  | zero =>
    intro j l L
    simp only [Qrec, pow_zero, mul_one]
    have := TV_le_one L (st t j l)
    have : (0 : ℝ) ≤ (3 / 4) ^ L := by positivity
    linarith
  | succ K ih =>
    intro j l L
    set w := wt (Wr t ε) (π ^ 2 * ε ^ 2 / 2)
    set Q := Qrec w (fun _ _ => (1:ℝ)) K
    have hQ : ∀ x y, 0 ≤ Q x y ∧ Q x y ≤ 1 := fun x y =>
      Qrec_bounds (fun _ _ _ => wt_nonneg _ _ _ _ _) (fun _ _ _ => wt_le_one _ hlam _ _ _)
        (fun _ _ => zero_le_one) (fun _ _ => le_rfl) K x y
    have hst : ∀ N : ℕ, 9 * st t j l / 2 ^ (N + 2) = st t (j + 1) (l + (N + 2)) := fun N => by
      unfold st; field_simp; ring
    have hterm : ∀ N ∈ Finset.range (L - 1),
        ‖AN (st t j l) N‖ * TV (L - N - 2) (9 * st t j l / 2 ^ (N + 2)) ≤
        pas (N + 2) * (w j l (N + 2) * Q ((j : ℤ) + 1) ((l : ℤ) + (N + 2 : ℕ))) +
          2 * 5 ^ K * (pas (N + 2) * (3 / 4 : ℝ) ^ (L - N - 2)) := by
      intro N _
      rw [hst]
      have h1 := AN_norm_le t j l N hε
      have h2 := ih (j + 1) (l + (N + 2)) (L - N - 2)
      push_cast at h2
      have hw1 := wt_le_one (Wr t ε) hlam j l (N + 2)
      have hw0 := wt_nonneg (Wr t ε) (π ^ 2 * ε ^ 2 / 2) j l (N + 2)
      have hp := pas_nonneg (N + 2)
      have hT := TV_nonneg (L - N - 2) (st t (j + 1) (l + (N + 2)))
      have hE : (0 : ℝ) ≤ 2 * 5 ^ K * (3 / 4 : ℝ) ^ (L - N - 2) := by positivity
      calc ‖AN (st t j l) N‖ * TV (L - N - 2) (st t (j + 1) (l + (N + 2)))
          ≤ pas (N + 2) * w j l (N + 2) * TV (L - N - 2) (st t (j + 1) (l + (N + 2))) :=
            mul_le_mul_of_nonneg_right h1 hT
        _ ≤ pas (N + 2) * w j l (N + 2) * (Q ((j : ℤ) + 1) ((l : ℤ) + (N + 2 : ℕ)) +
              2 * 5 ^ K * (3 / 4 : ℝ) ^ (L - N - 2)) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp hw0)
            convert h2 using 2; push_cast; ring
        _ ≤ _ := by
            have : pas (N + 2) * w j l (N + 2) * (2 * 5 ^ K * (3 / 4 : ℝ) ^ (L - N - 2)) ≤
                pas (N + 2) * (2 * 5 ^ K * (3 / 4 : ℝ) ^ (L - N - 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp hw1) hE
            nlinarith
    have hsum : Summable fun N : ℕ => pas (N + 2) * (w j l (N + 2) *
        Q ((j : ℤ) + 1) ((l : ℤ) + (N + 2 : ℕ))) :=
      Summable.of_nonneg_of_le
        (fun N => mul_nonneg (pas_nonneg _) (mul_nonneg (wt_nonneg _ _ _ _ _) (hQ _ _).1))
        (fun N => mul_le_of_le_one_right (pas_nonneg _)
          (mul_le_one₀ (wt_le_one _ hlam _ _ _) (hQ _ _).1 (hQ _ _).2))
        ((summable_nat_add_iff 2).mpr summable_pas)
    have hpart : ∑ N ∈ Finset.range (L - 1), pas (N + 2) * (w j l (N + 2) *
        Q ((j : ℤ) + 1) ((l : ℤ) + (N + 2 : ℕ))) ≤ Qrec w (fun _ _ => 1) (K + 1) j l := by
      rw [Qrec_succ_eq (Wr t ε) hlam K j l]
      exact hsum.sum_le_tsum _ (fun N _ =>
        mul_nonneg (pas_nonneg _) (mul_nonneg (wt_nonneg _ _ _ _ _) (hQ _ _).1))
    have hpair := TV_pair L (st t j l)
    have hS := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hS
    have htilt := pas_tilt_sum L
    have hlin := lin_half_le L
    have h5 : (0 : ℝ) ≤ 2 * 5 ^ K := by positivity
    have hT := mul_le_mul_of_nonneg_left htilt h5
    have h51 : (1 : ℝ) ≤ 5 ^ K := one_le_pow₀ (by norm_num)
    have h34 : (0 : ℝ) ≤ (3 / 4) ^ L := by positivity
    have hX : (3 / 4 : ℝ) ^ L ≤ 5 ^ K * (3 / 4) ^ L := le_mul_of_one_le_left h34 h51
    rw [pow_succ]
    linarith

/-! ### (D+) for `t ≥ 1`, `L ≥ 20 t` -/

lemma pow_half_le (A : ℝ) : ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t → (1 / 2 : ℝ) ^ t ≤ C * (t : ℝ) ^ (-A) := by
  refine ⟨2 ^ (max A 0) * (1 + (Nat.factorial ⌈max A 0⌉₊ : ℝ)), fun t ht => ?_⟩
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htp : (0 : ℝ) < t := by linarith
  set B := max A 0
  have hB : 0 ≤ B := le_max_right _ _
  have key := WedgeStart.rpow_mul_exp_neg_le hB (u := (t : ℝ) / 2) (by positivity)
  have he : (1 / 2 : ℝ) ^ t ≤ exp (-((t : ℝ) / 2)) := by
    rw [← Real.rpow_natCast, Real.rpow_natCast]
    rw [show (1 / 2 : ℝ) ^ t = exp (-(t * Real.log 2)) by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]; simp [inv_pow]]
    apply exp_le_exp.mpr
    have := Real.log_two_gt_d9
    nlinarith
  have hdiv : ((t : ℝ) / 2) ^ B = (t : ℝ) ^ B / 2 ^ B := Real.div_rpow htp.le (by norm_num) B
  have hpos : 0 < (t : ℝ) ^ B := Real.rpow_pos_of_pos htp B
  have h2B : 0 < (2 : ℝ) ^ B := Real.rpow_pos_of_pos (by norm_num) B
  have hneg : (t : ℝ) ^ (-B) ≤ (t : ℝ) ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le htr (by linarith [le_max_left A 0])
  have hinv : (t : ℝ) ^ (-B) = ((t : ℝ) ^ B)⁻¹ := Real.rpow_neg htp.le B
  rw [hdiv] at key
  have hexp : exp (-((t : ℝ) / 2)) ≤ 2 ^ B * (1 + (Nat.factorial ⌈B⌉₊ : ℝ)) * (t : ℝ) ^ (-B) := by
    rw [hinv]
    rw [div_mul_eq_mul_div, div_le_iff₀ h2B] at key
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    linarith
  have hC : 0 ≤ 2 ^ B * (1 + (Nat.factorial ⌈B⌉₊ : ℝ)) := by positivity
  exact he.trans (hexp.trans (mul_le_mul_of_nonneg_left hneg hC))

/-- **(D+) at the real place, for `L ≥ 20 t`.** For every `A` there is `C` with
`Σ_s |E[e(3^t φ_L) ; S = s]| ≤ C t^{-A}` for all `t ≥ 1` and all `L ≥ 20 t` levels
(`TV L (3^t/2) = ε_L(t)` of n-654253c9bb §1). -/
theorem real_place_Dplus (A : ℝ) : ∃ C : ℝ, ∀ t L : ℕ, 1 ≤ t → 20 * t ≤ L →
    TV L ((3 : ℝ) ^ t / 2) ≤ C * (t : ℝ) ^ (-A) := by
  set lam : ℝ := π ^ 2 * eps ^ 2 / 2 with hlamd
  have hlam : 0 < lam := by have := RealPlaceThetaCore.eps_pos; positivity
  obtain ⟨C, hC⟩ := WedgeStart.real_place_start (A := 4 * max A 1) (lam := lam)
    (by linarith [le_max_right A 1]) hlam
  obtain ⟨C2, hC2⟩ := pow_half_le A
  refine ⟨max C 0 + 2 * max C2 0, fun t L ht hL => ?_⟩
  obtain ⟨K, htK, hK3, hQ⟩ := hC t ht
  have hst : (3 : ℝ) ^ t / 2 = st t 0 0 := by simp [st]
  have h1 := TV_le_Qrec t RealPlaceThetaCore.eps_pos.le K 0 0 L
  rw [← hst] at h1
  have h3 := Qrec_shift t lam K 0 0 le_rfl le_rfl
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hpow : (t : ℝ) ^ (-(4 * max A 1 / 4)) ≤ (t : ℝ) ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le htr (by linarith [le_max_left A 1])
  have hnn : 0 ≤ (t : ℝ) ^ (-(4 * max A 1 / 4)) := Real.rpow_nonneg (by linarith) _
  have hnA : 0 ≤ (t : ℝ) ^ (-A) := Real.rpow_nonneg (by linarith) _
  -- the level-overflow term
  have herr : (5 : ℝ) ^ K * (3 / 4 : ℝ) ^ L ≤ (1 / 2 : ℝ) ^ t := by
    have e1 : (5 : ℝ) ^ K ≤ 5 ^ (3 * t) := pow_le_pow_right₀ (by norm_num) hK3
    have e2 : (3 / 4 : ℝ) ^ L ≤ (3 / 4) ^ (20 * t) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hL
    have e3 : (5 : ℝ) ^ (3 * t) * (3 / 4) ^ (20 * t) = (125 * (3 / 4) ^ 20) ^ t := by
      rw [mul_pow, pow_mul, pow_mul]; norm_num
    have e4 : (125 * (3 / 4 : ℝ) ^ 20) ^ t ≤ (1 / 2) ^ t :=
      pow_le_pow_left₀ (by positivity) (by norm_num) t
    calc (5 : ℝ) ^ K * (3 / 4 : ℝ) ^ L ≤ 5 ^ (3 * t) * (3 / 4) ^ (20 * t) :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = _ := e3
      _ ≤ _ := e4
  have hh := hC2 t ht
  have hQ' : Qrec (wt (Wr t eps) lam) (fun _ _ => 1) K 0 0 ≤ C * (t : ℝ) ^ (-(4 * max A 1 / 4)) := by
    have := h3; push_cast at this; rw [this]; exact hQ
  have hm1 : C * (t : ℝ) ^ (-(4 * max A 1 / 4)) ≤ max C 0 * (t : ℝ) ^ (-A) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn).trans
      (mul_le_mul_of_nonneg_left hpow (le_max_right _ _))
  have hm2 : C2 * (t : ℝ) ^ (-A) ≤ max C2 0 * (t : ℝ) ^ (-A) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hnA
  have h1' : TV L ((3 : ℝ) ^ t / 2) ≤ Qrec (wt (Wr t eps) lam) (fun _ _ => 1) K 0 0 +
      2 * ((5 : ℝ) ^ K * (3 / 4 : ℝ) ^ L) := by
    have := h1; push_cast at this; linarith
  nlinarith

end CollatzConjecture.RealPlaceDplus
