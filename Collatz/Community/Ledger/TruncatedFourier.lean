import Collatz.Community.Ledger.CrossingScales
import Collatz.Community.Ledger.TritMixingPowers

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# Short Syracuse walks, with arbitrary tests on the total gap length

For each integer A >= 0 there exist a positive integer B and C > 0
such that for n >= 1, any unit frequency at modulus 3^n and k geometric
gaps with B*(n-k) <= n, the Fourier coefficient is at most C/n^A
in norm. Any complex multiplier of modulus <= 1 on the sum of those
k gaps is allowed, including an exact total-weight indicator. This
is a subprobability estimate. There is no division by the mass of
the test event. See brine_truncated.

* The pairing comparison adapts jtsonis's TaoFourierLink and his
  proof of tao_prop117 from TaoFourierDecay, including the geometry
  and the weight normalization. The recursion salt_next is from
  TritMixingPowers. Each antidiagonal has a common remaining test.
* Apply CrossingScales.frost_truncated at the shorter horizon. The
  fraction lost is fixed in n, and may be extremely small.
* brine_tail handles the scaled tail and all frequencies outside the
  lower-resolution subgroup in the head split of TritMixingLift.
  Uses the project's port of Lech Mazur's Section6 conductor lemmas.

This result does not yet compare landing laws on arithmetic progressions.
-/

namespace CollatzConjecture.Ceiling.TruncatedFourier
open Finset Filter Topology InvariantDensity TaoDensity CrossingScales TritMixingPowers
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier TaoTriangles TaoWalk TaoGeom Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ u₀ v₀ : ZMod (3 ^ n)} {w : List ℕ+}

/-- Adapt jtsonis's Sv_norm_le to a gap sum test. -/
theorem brine_bound (n : ℕ) (ξ : ZMod (3^n)) : ∀ (k : ℕ) (x : ZMod (3 ^ n))
    (f : ℕ → ℂ), (∀ t, ‖f t‖ ≤ 1) → ‖saltFourier n ξ k x f‖ ≤ 1 := by
  intro k
  induction k with
  | zero => intro x f h; rw [salt_zero]; exact h _
  | succ k ih =>
    intro x f h
    rw [salt_next ξ x k f h]
    simp only [salt_half_power]
    have hb : ∀ a : ℕ, ‖(((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
        (eM (ξ * (x * hf n ^ (a + 1))) * saltFourier n ξ k (3 * x * hf n ^ (a + 1)) (fun t => f (a+1+t)))‖ ≤
        (1 / 2 : ℝ) ^ (a + 1) := fun a => by
      rw [norm_mul, norm_mul, norm_eM, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), one_mul]
      exact mul_le_of_le_one_right (by positivity) (ih _ _ (fun _ => h _))
    have hs : Summable fun a : ℕ => ‖(((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
        (eM (ξ * (x * hf n ^ (a + 1))) * saltFourier n ξ k (3 * x * hf n ^ (a + 1)) (fun t => f (a+1+t)))‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb summable_half
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    exact (Summable.tsum_le_tsum hb hs summable_half).trans (le_of_eq (tsum_half))

end CollatzConjecture.Ceiling.TruncatedFourier

namespace CollatzConjecture.Ceiling.TruncatedFourier
open Finset Filter Topology InvariantDensity TaoDensity CrossingScales TritMixingPowers
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier TaoTriangles TaoWalk TaoGeom Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ u₀ v₀ : ZMod (3 ^ n)} {w : List ℕ+}

/-- Expansion adapted from jtsonis's Fterm and Sv_two. -/
noncomputable def saltTerm (n : ℕ) (ξ : ZMod (3^n)) (m : ℕ) (x : ZMod (3 ^ n)) (f : ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  (((1 / 2 : ℝ) ^ (p.1 + 1) : ℝ) : ℂ) *
      (eM (ξ * (x * hf n ^ (p.1 + 1))) * ((((1 / 2 : ℝ) ^ (p.2 + 1) : ℝ) : ℂ) *
        (eM (ξ * (3 * x * hf n ^ (p.1 + 1) * hf n ^ (p.2 + 1))) *
          saltFourier n ξ m (3 * (3 * x * hf n ^ (p.1 + 1)) * hf n ^ (p.2 + 1))
            (fun t => f (p.1 + 1 + (p.2 + 1 + t))))))

/-- Two steps of the recursion, regrouped by `b = a₁ + a₂ = N + 2`. -/
theorem brine_two (n : ℕ) (ξ : ZMod (3^n)) (m : ℕ) (x : ZMod (3 ^ n)) (f : ℕ → ℂ) (h : ∀ t, ‖f t‖ ≤ 1) :
    saltFourier n ξ (m + 2) x f = ∑' N : ℕ, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N,
      (((1 / 2 : ℝ) ^ (N + 2) : ℝ) : ℂ) * (eM (ξ * (x * hf n ^ (kl.1 + 1))) *
        eM (ξ * (3 * x * hf n ^ (N + 2)))) * saltFourier n ξ m (9 * x * hf n ^ (N + 2))
          (fun t => f (N + 2 + t)) := by
  have hg : Summable fun p : ℕ × ℕ => (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2) ^ (p.2 + 1) :=
    Summable.mul_of_nonneg (f := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1))
      (g := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1)) summable_half summable_half
      (Pi.le_def.mpr fun a => pow_nonneg (by norm_num) _)
      (Pi.le_def.mpr fun a => pow_nonneg (by norm_num) _)
  have hF : Summable (saltTerm n ξ m x f) := by
    refine Summable.of_norm_bounded hg (fun p => ?_)
    simp only [saltTerm, norm_mul, norm_eM, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 / 2) ^ (p.1 + 1)),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 / 2) ^ (p.2 + 1)), one_mul]
    have hB := brine_bound n ξ m (3 * (3 * x * hf n ^ (p.1 + 1)) * hf n ^ (p.2 + 1))
      (fun t => f (p.1 + 1 + (p.2 + 1 + t))) (fun _ => h _)
    have h1 : (0:ℝ) ≤ (1 / 2) ^ (p.1 + 1) := by positivity
    have h2 : (0:ℝ) ≤ (1 / 2) ^ (p.2 + 1) := by positivity
    calc (1 / 2 : ℝ) ^ (p.1 + 1) * ((1 / 2) ^ (p.2 + 1) * ‖saltFourier n ξ m _ (fun t => f (p.1 + 1 + (p.2 + 1 + t)))‖)
        ≤ (1 / 2 : ℝ) ^ (p.1 + 1) * ((1 / 2) ^ (p.2 + 1) * 1) := by gcongr
      _ = _ := by ring
  have e1 : saltFourier n ξ (m + 2) x f = ∑' a, ∑' c, saltTerm n ξ m x f (a, c) := by
    rw [salt_next ξ x _ f h]
    refine tsum_congr fun a => ?_
    rw [salt_half_power, salt_next _ _ m _ (fun _ => h _), ← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun c => by simp only [saltTerm,salt_half_power]
  rw [e1, tsum_regroup hF]
  congr 1; funext N
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  have hp : hf n ^ (kl.1 + 1) * hf n ^ (kl.2 + 1) = hf n ^ (N + 2) := by
    rw [← pow_add]; congr 1; omega
  have hq : ((1 / 2 : ℝ) ^ (kl.1 + 1) * (1 / 2) ^ (kl.2 + 1)) = (1 / 2 : ℝ) ^ (N + 2) := by
    rw [← pow_add]; congr 1; omega
  simp only [saltTerm]
  rw [show 3 * x * hf n ^ (kl.1 + 1) * hf n ^ (kl.2 + 1) = 3 * x * hf n ^ (N + 2) by
      rw [mul_assoc, hp],
    show 3 * (3 * x * hf n ^ (kl.1 + 1)) * hf n ^ (kl.2 + 1) = 9 * x * hf n ^ (N + 2) by
      rw [← hp]; ring, ← hq]
  rw [show (fun t : ℕ => f (kl.1+1+(kl.2+1+t))) = (fun t => f (N+2+t)) by
    funext t; congr 1; omega]
  push_cast; ring

end CollatzConjecture.Ceiling.TruncatedFourier

namespace CollatzConjecture.Ceiling.TruncatedFourier
open Finset Filter Topology InvariantDensity TaoDensity CrossingScales TritMixingPowers
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier TaoTriangles TaoWalk TaoGeom Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ u₀ v₀ : ZMod (3 ^ n)} {w : List ℕ+}

/-- Factor out the tail after pairing. Its total-weight test is
the same for every summand on the antidiagonal. -/
theorem brine_inner (n : ℕ) (ξ : ZMod (3^n)) (u : ℂ)
    (x : ZMod (3^n)) (N : ℕ) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : N = 1 → ‖f3 ξ (x * hf n ^ 3)‖ ≤ c) (hc1 : 1 ≤ c ∨ N = 1) :
    ‖∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N,
      (((1 / 2 : ℝ) ^ (N + 2) : ℝ) : ℂ) * (eM (ξ * (x * hf n ^ (kl.1 + 1))) *
        eM (ξ * (3 * x * hf n ^ (N + 2)))) * u‖ ≤ pas (N + 2) * c * ‖u‖ := by
  have hh := inner_norm_le n ξ 0 x N c hc0 hc hc1
  simp only [Sv,mul_one,norm_one] at hh
  rw [← sum_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

end CollatzConjecture.Ceiling.TruncatedFourier

namespace CollatzConjecture.Ceiling.TruncatedFourier
open Finset Filter Topology InvariantDensity TaoDensity CrossingScales TritMixingPowers
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier TaoTriangles TaoWalk TaoGeom Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ u₀ v₀ : ZMod (3 ^ n)} {w : List ℕ+}

/-- The comparison of jtsonis (Sv_le_Qrec) with the weight test carried along. -/
theorem brine_Qrec (n : ℕ) (ξ : ZMod (3^n)) {ε : ℝ} (hε : 0 ≤ ε) (r : ℕ) : ∀ (K j l : ℕ) (f : ℕ → ℂ), (∀ t, ‖f t‖ ≤ 1) →
    ‖saltFourier n ξ (2 * K + r) (st n j l) f‖ ≤
      Qrec (wt (White n ξ ε) (π ^ 2 * ε ^ 2 / 2)) (fun _ _ => 1) K j l := by
  have hlam : (0:ℝ) ≤ π ^ 2 * ε ^ 2 / 2 := by positivity
  intro K
  induction K with
  | zero => intro j l f h; simpa [Qrec] using brine_bound n ξ r (st n j l) f h
  | succ K ih =>
    intro j l f h
    set w := wt (White n ξ ε) (π ^ 2 * ε ^ 2 / 2)
    set Q := Qrec w (fun _ _ => (1:ℝ)) K
    have hQ : ∀ x y, 0 ≤ Q x y ∧ Q x y ≤ 1 := fun x y =>
      Qrec_bounds (fun _ _ _ => wt_nonneg _ _ _ _ _) (fun _ _ _ => wt_le_one _ hlam _ _ _)
        (fun _ _ => zero_le_one) (fun _ _ => le_rfl) K x y
    rw [show 2 * (K + 1) + r = (2 * K + r) + 2 by ring, brine_two n ξ _ _ f h]
    -- bound each regrouped term
    have hterm : ∀ N : ℕ, ‖∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N,
        (((1 / 2 : ℝ) ^ (N + 2) : ℝ) : ℂ) * (eM (ξ * (st n j l * hf n ^ (kl.1 + 1))) *
          eM (ξ * (3 * st n j l * hf n ^ (N + 2)))) *
          saltFourier n ξ (2 * K + r) (9 * st n j l * hf n ^ (N + 2))
            (fun t => f (N + 2 + t))‖ ≤
        pas (N + 2) * (w j l (N + 2) * Q ((j : ℤ) + 1) ((l : ℤ) + (N + 2 : ℕ))) := by
      intro N
      have hst : 9 * st n j l * hf n ^ (N + 2) = st n (j + 1) (l + (N + 2)) := by
        unfold st; ring
      have hw0 := wt_nonneg (White n ξ ε) (π ^ 2 * ε ^ 2 / 2) j l (N + 2)
      refine (brine_inner n ξ _ _ N (w j l (N + 2)) hw0 (fun hN => ?_) ?_).trans ?_
      · subst hN
        by_cases hW : White n ξ ε ((j : ℤ) + 1) ((l : ℤ) + 3)
        · have : w j l (1 + 2) = exp (-(π ^ 2 * ε ^ 2 / 2)) := by
            simp only [w, wt]; rw [ite_eq_left ⟨trivial, hW⟩]
          rw [this]
          refine (f3_white ξ _ hε ?_).trans (le_of_eq (by ring_nf))
          rw [← theta_eq]; exact hW
        · have : w j l (1 + 2) = 1 := by
            simp only [w, wt]; rw [ite_eq_right (fun h => hW h.2)]
          rw [this, f3_norm]; exact abs_cos_le_one _
      · by_cases hN : N = 1
        · exact Or.inr hN
        · left; simp only [w, wt]; rw [ite_eq_right (fun h => hN (by omega))]
      · rw [hst, mul_assoc]
        have := ih (j + 1) (l + (N + 2)) (fun t => f (N+2+t)) (fun _ => h _)
        push_cast at this ⊢
        gcongr
        exact pas_nonneg _
    have hsum : Summable fun N : ℕ => pas (N + 2) * (w j l (N + 2) *
        Q ((j : ℤ) + 1) ((l : ℤ) + (N + 2 : ℕ))) :=
      Summable.of_nonneg_of_le
        (fun N => mul_nonneg (pas_nonneg _) (mul_nonneg (wt_nonneg _ _ _ _ _) (hQ _ _).1))
        (fun N => mul_le_of_le_one_right (pas_nonneg _)
          ((mul_le_of_le_one_left (hQ _ _).1 (wt_le_one _ hlam _ _ _)).trans (hQ _ _).2))
        ((summable_nat_add_iff 2).mpr summable_pas)
    refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum)).trans
      ((Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum)
        hsum).trans (le_of_eq ?_))
    simp only [Qrec, Ex]
    have hs2 : Summable fun b : ℕ => pas b * (w j l b * Q ((j : ℤ) + 1) ((l : ℤ) + b)) :=
      summable_mul (C := 1) (fun b => by
        rw [abs_of_nonneg (mul_nonneg (wt_nonneg _ _ _ _ _) (hQ _ _).1)]
        exact (mul_le_of_le_one_left (hQ _ _).1 (wt_le_one _ hlam _ _ _)).trans (hQ _ _).2)
    rw [← hs2.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, pas]

end CollatzConjecture.Ceiling.TruncatedFourier

namespace CollatzConjecture.Ceiling.TruncatedFourier
open Finset Filter Topology InvariantDensity TaoDensity CrossingScales TritMixingPowers
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier TaoTriangles TaoWalk TaoGeom Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ u₀ v₀ : ZMod (3 ^ n)} {w : List ℕ+}

theorem brine_room {D J K : ℕ} (hK : K=(n+1)/2) (hJ : J=min k n /2)
    (hn : 4*16^D ≤ n) (hk : 2*16^D*(n-k) ≤ n) :
    16^D*(K-J) ≤ K := by
  have hh : 2*(K-J) ≤ (n-k)+2 := by omega
  have he := Nat.mul_le_mul_left (16^D) hh
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (16^D) 2] at he
  rw [Nat.mul_assoc 2] at he hk
  omega

theorem brine_scale {C : ℝ} (hC : 0 < C) (A : ℕ) {K : ℕ} (hn : 0 < n)
    (hk : K=(n+1)/2) :
    C/(K:ℝ)^A ≤ (C*2^A)/(n:ℝ)^A := by
  have hp : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast (show n ≤ 2*K by omega)) _) hC.le

theorem brine_tiny (A D : ℕ) (hn : 0 < n) (hs : n ≤ 4*16^D) :
    (1:ℝ) ≤ (((4:ℝ)*16^D)^A)/(n:ℝ)^A := by
  rw [le_div_iff₀ (by positivity),one_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs) _

end CollatzConjecture.Ceiling.TruncatedFourier

namespace CollatzConjecture.Ceiling.TruncatedFourier
open Finset Filter Topology InvariantDensity TaoDensity CrossingScales TritMixingPowers
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier TaoTriangles TaoWalk TaoGeom Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ u₀ v₀ : ZMod (3 ^ n)} {w : List ℕ+}

/-- As in jtsonis's tao_prop117, pass from the phase geometry to the walk.
Only the columns used by the shorter walk are compared. -/
theorem brine_top {ε : ℝ} (hε : 0 ≤ ε) {J : ℕ} (hj : 2*J ≤ k) (hj' : 2*J ≤ n)
    (ξ : ZMod (3^n)) (f : ℕ → ℂ) (h : ∀ t, ‖f t‖ ≤ 1) :
    ‖saltFourier n ξ k 1 f‖ ≤ Qrec (wt (WB (ThBad n ξ ε)) (π^2*ε^2/2))
      (fun _ _ => 1) J 0 0 := by
  have hb := brine_Qrec n ξ hε (k-2*J) J 0 0 f h
  rw [show 2*J+(k-2*J)=k by omega, show st n 0 0 = 1 by simp [st],
    Nat.cast_zero] at hb
  refine hb.trans (le_of_eq ?_)
  apply Qrec_congr_W
  intro x' y' h3 h4
  have e : WB (ThBad n ξ ε) (x'+1) y' ↔ ¬ThBad n ξ ε x' (y'-3) := by simp [WB]
  rw [e]; unfold White ThBad
  rw [show y'-3+3=y' by ring]
  constructor
  · intro h h'; exact absurd h'.2.2 (not_le.mpr h)
  · intro h; by_contra hc; exact h ⟨h3, by omega, not_lt.mp hc⟩

theorem brine_truncated (A : ℕ) :
    ∃ (B : ℕ) (C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ (n k : ℕ) (ξ : ZMod (3^n)), 1 ≤ n → IsUnit ξ → B*(n-k) ≤ n →
      ∀ f : ℕ → ℂ, (∀ t, ‖f t‖ ≤ 1) → ‖saltFourier n ξ k 1 f‖ ≤ C/(n:ℝ)^A := by
  set ε : ℝ := 1/(100*18^5) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1/100 := by rw [hε]; norm_num
  have hεR : (18:ℝ)^5*ε ≤ 1/100 := by rw [hε]; norm_num
  obtain ⟨D,C,hC,h⟩ := frost_truncated A (lam:=π^2*ε^2/2) (by positivity)
  refine ⟨2*16^D,max (C*2^A) (((4:ℝ)*16^D)^A),by positivity,by positivity,?_⟩
  intro n k ξ hn hξ hk f hf
  by_cases hs : n ≤ 4*16^D
  · exact (brine_bound _ _ _ _ _ hf).trans ((brine_tiny A D hn hs).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))
  let K := (n+1)/2
  let J := min k n /2
  have hj : 2*J ≤ k := by unfold J; omega
  have hj' : 2*J ≤ n := by unfold J; omega
  refine (brine_top hε0.le hj hj' ξ f hf).trans ?_
  have hw := h (ThBad n ξ ε) K 0 0 K J
    (fun x y h => by
      obtain ⟨j,l,u,_,B,T⟩ := theta_blk n ξ ε hn hξ hε0 hε1 5 hεR h
      exact ⟨j,l,u,B,T⟩)
    (fun x y h => by have := h.2.1; unfold K; omega)
    (by simp) (by unfold K; omega) (brine_room rfl rfl (by omega) hk)
  exact hw.trans ((brine_scale hC A hn rfl).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))

end CollatzConjecture.Ceiling.TruncatedFourier

namespace CollatzConjecture.Ceiling.TruncatedFourier
open Finset Filter Topology InvariantDensity TaoDensity CrossingScales TritMixingPowers
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier TaoTriangles TaoWalk TaoGeom Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ u₀ v₀ : ZMod (3 ^ n)} {w : List ℕ+}

/-- Any number of gaps is allowed when projecting, including fewer
than the conductor depth. -/
theorem brine_project (h : r ≤ n) (k : ℕ) (w : List ℕ+) :
    taoZModThreeProjection h (taoSection7OffsetPrefix n k w) =
      taoSection7OffsetPrefix r k w := by
  unfold taoSection7OffsetPrefix
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  unfold taoSection7OffsetSummand
  rw [map_mul,taoZModThreeProjection_three_pow,taoZModThreeProjection_inv_two_pow]

theorem brine_drop (r j k : ℕ) (η : ZMod (3^(r+j))) (f : ℕ → ℂ) :
    saltFourier (r+j) ((3:ZMod (3^(r+j)))^j*η) k 1 f =
      saltFourier r (taoZModThreeProjection (Nat.le_add_right r j) η) k 1 f := by
  unfold saltFourier
  apply tsum_congr
  intro w
  simp only [one_mul,← kernel_eM,taoForwardDFTKernel_three_pow_mul_eq_projection,brine_project]

theorem brine_unit (n l : ℕ) : IsUnit (((2:ZMod (3^n))^l)⁻¹) := by
  have h := taoZModThreePow_inv_two_pow_mul n l
  exact ⟨⟨_,_,h,by rw [mul_comm]; exact h⟩,rfl⟩

theorem brine_factor {ξ : ZMod (3^n)} (hξ : ¬zmodThreePowMultiple n (n-m) ξ)
    (hk : k ≤ m) (l : ℕ) :
    ∃ (r : ℕ) (η : ZMod (3^r)), 1 ≤ r ∧ m < k+r ∧ k+r ≤ n ∧ IsUnit η ∧
      ∀ (T : ℕ) (f : ℕ → ℂ),
        saltFourier n ξ T (3^k*((2:ZMod (3^n))^l)⁻¹) f = saltFourier r η T 1 f := by
  obtain ⟨j,a,hj,ha,hr⟩ := exists_three_pow_mul_not_dvd_of_not_pow_multiple hξ
  subst ξ
  obtain ⟨r,he⟩ : ∃ r : ℕ, n=r+(k+j) ∧ 1 ≤ r ∧ m < k+r :=
    ⟨n-(k+j),by omega⟩
  obtain ⟨rfl,hp,hm⟩ := he
  refine ⟨r,(a:ZMod (3^r))*((2:ZMod (3^r))^l)⁻¹,hp,hm,by omega,
    (primitive_unit (zmodThreePrimitive_natCast_of_not_dvd hp ha)).mul (brine_unit _ _),?_⟩
  intro T f
  have hh := brine_drop r (k+j) T ((a:ZMod (3^(r+(k+j))))*((2:ZMod (3^(r+(k+j))))^l)⁻¹) f
  rw [map_mul,map_natCast,taoZModThreeProjection_inv_two_pow] at hh
  refine Eq.trans ?_ hh
  unfold saltFourier
  refine tsum_congr fun w => ?_
  rw [pow_add (3 : ZMod (3^(r+(k+j)))) k j]
  congr 3
  ring

end CollatzConjecture.Ceiling.TruncatedFourier

namespace CollatzConjecture.Ceiling.TruncatedFourier
open Finset Filter Topology InvariantDensity TaoDensity CrossingScales TritMixingPowers
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier TaoTriangles TaoWalk TaoGeom Real
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ u₀ v₀ : ZMod (3 ^ n)} {w : List ℕ+}

/-- The head is close to 17n/20. Factor the scaled frequency and use
the same estimate at its actual conductor, uniformly in the multiplier. -/
theorem brine_tail (A : ℕ) :
    ∃ (B : ℕ) (C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ (n m k T l : ℕ), 9*n ≤ 10*m → 20*k ≤ 17*n → B*(n-(k+T)) ≤ n →
      ∀ ξ : ZMod (3^n), ¬zmodThreePowMultiple n (n-m) ξ →
      ∀ f : ℕ → ℂ, (∀ t, ‖f t‖ ≤ 1) →
        ‖saltFourier n ξ T (3^k*((2:ZMod (3^n))^l)⁻¹) f‖ ≤ taoSection6TailDecayDelta C A n := by
  obtain ⟨B,C,hB,hC,h⟩ := brine_truncated A
  refine ⟨20*B,C,by positivity,hC,?_⟩
  intro n m k T l hm hk ht ξ hξ f hf
  obtain ⟨r,η,hr,hrm,hrn,hu,hf'⟩ := brine_factor hξ (show k ≤ m by omega) l
  have hn : n ≤ 20*r := by omega
  have hs : B*(r-T) ≤ r := by
    have hh := Nat.mul_le_mul_left B (show r-T ≤ n-(k+T) by omega)
    rw [Nat.mul_assoc] at ht
    omega
  have hn' : 0 < n := by omega
  rw [hf']
  refine (h r T η hr hu hs f hf).trans ?_
  unfold taoSection6TailDecayDelta
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast hn) _) hC.le

end CollatzConjecture.Ceiling.TruncatedFourier
