import Collatz.Community.Ledger.LateParityMajority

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
# The signed parity imbalance and the two open steps

Apply LateParityMajority at two moving cuts. For 1 <= x <= N let s be
any observation length at least eight times the bit length of N and
w = 2*shortcutOddCount s x / s - 1. Put d = density visiting 1.

* fern_band. (1-d)/256 - o(1) <= mean w <= mean |w| <= 1-d+o(1).
  Both errors are uniform in the lengths, even if chosen per start.
* fern_test. A cofinal upper bound 0+o(1) on the signed mean is
  equivalent to all of Collatz.
* fern_sign. A cofinal upper bound delta+o(1) with
  2*branches K*(256*delta)^2 <= 1 implies targetExcess K <= 0.
* fern_prefix, fern_dyadic_test. For N=2^k the first k columns of
  physicalOddCountMean cancel exactly. A cofinal upper bound o(k)
  on the excess in the next 7k+8 columns suffices, and is necessary.
* fern_lock, fern_personal. The earlier majority test can use the
  bit length of the start itself without changing any vote at a
  fixed offset, even before taking a limit.

Uses the project's PhysicalOddCountMean, ShortcutOddCountMoment,
FirstHitGaussian and LateParityMajority. The upper bound is open.
-/

namespace CollatzConjecture.Ceiling.ParityImbalanceMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


/-- Once the observation is long enough relative to the start, every
later block of two steps has the same vote for nonpositive imbalance. -/
lemma fern_step (p : 0 < x) (h : 8*crocusBits x ≤ s) :
    2*shortcutOddCount (s+2) x ≤ s+2 ↔ 2*shortcutOddCount s x ≤ s := by
  by_cases v : CrocusMiss x s
  · have z := crocus_margin p le_rfl h v
    have q : ¬2*shortcutOddCount s x ≤ s := by
      intro g
      have l : (2:ℝ)*shortcutOddCount s x ≤ s := by exact_mod_cast g
      unfold crocusGap at z
      linarith only [z,l,Nat.cast_nonneg (α:=ℝ) s]
    rw [iff_false_right q]
    intro b
    have l : (2:ℝ)*shortcutOddCount (s+2) x ≤ ((s+2:ℕ):ℝ) := by exact_mod_cast b
    have u : crocusGap x (s+2) ≤ 0 := sub_nonpos.mpr l
    obtain ⟨r,_⟩ := crocus_visits p le_rfl (show 8*crocusBits x ≤ s+2 by omega)
      (u.trans (by positivity))
    have w := (crocus_loop (mem_singleton.mp (cedar_first r).1)
      (crocus_visits p le_rfl (show 8*crocusBits x ≤ s+2 by omega)
        (u.trans (by positivity))).2).1.trans u
    have n : s ≤ cedarTime {1} x := le_of_not_gt fun t =>
      v _ t (mem_singleton.mp (cedar_first r).1)
    have m : CrocusMiss x (cedarTime {1} x) := fun j u e =>
      (cedar_first r).2 j u (mem_singleton.mpr e)
    exact (crocus_margin p le_rfl (h.trans n) m).not_ge (w.trans (by positivity))
  unfold CrocusMiss at v
  push Not at v
  obtain ⟨j,l,b⟩ := v
  have g : shortcutStep^[j] x = 1 := b
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l.le
  rw [Nat.add_assoc,shortcutOddCount_iterate_add,shortcutOddCount_iterate_add j r,
    g,crocus_ones,crocus_ones]
  omega

theorem fern_lock (p : 0 < x) (h : 8*crocusBits x ≤ s) (k : ℕ) :
    2*shortcutOddCount (s+2*k) x ≤ s+2*k ↔ 2*shortcutOddCount s x ≤ s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show s+2*(k+1)=s+2*k+2 by omega,fern_step p (by omega),ih]

end CollatzConjecture.Ceiling.ParityImbalanceMean

namespace CollatzConjecture.Ceiling.ParityImbalanceMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


def fernEven (x : ℕ) := 8*crocusBits x
def fernOdd (x : ℕ) := 8*crocusBits x+1

lemma fern_increase (h : x ≤ N) : crocusBits x ≤ crocusBits N :=
  Nat.add_le_add_right (Nat.log_mono_right h) _

lemma fern_match (N r : ℕ) :
    crocusCount N (fun x => 8*crocusBits x + r) =
    crocusCount N (fun _ => 8*crocusBits N + r) := by
  rw [crocusCount,crocusCount]
  congr 1
  apply filter_congr
  intro x h
  have b := fern_increase (show x+1 ≤ N from mem_range.mp h)
  let k := 4*(crocusBits N - crocusBits (x+1))
  have g : 8*crocusBits N + r = 8*crocusBits (x+1) + r + 2*k := by unfold k;omega
  rw [g,fern_lock (x:=x+1) (Nat.succ_pos x) (Nat.le_add_right _ r)]

theorem fern_even (N : ℕ) : crocusCount N fernEven = crocusFixed N := by
  exact fern_match N 0

theorem fern_odd (N : ℕ) :
    crocusCount N fernOdd = crocusCount N (fun _ => 8*crocusBits N+1) :=
  fern_match N 1

theorem fern_personal (a : Tendsto basinOneFraction atTop (𝓝 ρ)) (r : ℕ) :
    Tendsto (fun N => (crocusCount N (fun x => 8*crocusBits x+r):ℝ)/N)
      atTop (𝓝 (ρ/2)) := by
  simp_rw [fern_match]
  exact crocus_half a (fun N _ => 8*crocusBits N+r)
    (Eventually.of_forall fun _ _ _ _ => Nat.le_add_right _ r)

end CollatzConjecture.Ceiling.ParityImbalanceMean

namespace CollatzConjecture.Ceiling.ParityImbalanceMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


/-- Odd share minus even share. -/
noncomputable def fernShare (x s : ℕ) := crocusGap x s / s

noncomputable def fernMean (N : ℕ) (dates : ℕ → ℕ) :=
  (∑ x ∈ range N, fernShare (x+1) (dates (x+1)))/N

noncomputable def fernAbs (N : ℕ) (dates : ℕ → ℕ) :=
  (∑ x ∈ range N, |fernShare (x+1) (dates (x+1))|)/N

noncomputable def fernCut (N : ℕ) (b : ℝ) :=
  256*b*crocusCap N

lemma fern_share (x : ℕ) (p : 0 < s) : |fernShare x s| ≤ 1 := by
  rw [fernShare,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s),crocusGap,
    div_le_iff₀ (by positivity),one_mul,abs_le]
  have g : (shortcutOddCount s x:ℝ) ≤ s := by exact_mod_cast shortcutOddCount_le s x
  constructor <;> linarith only [g,Nat.cast_nonneg (α:=ℝ) (shortcutOddCount s x)]

lemma fern_positive (h : 8*crocusBits N ≤ s) : 0 < s := by
  unfold crocusBits at h
  omega

lemma fern_miss (q : 0 < x) (h : x ≤ N) (l : 8*crocusBits N ≤ s)
    (v : ¬AshReach {1} x) : (1:ℝ)/256 ≤ fernShare x s := by
  have b := crocus_margin q h l (fun i _ u => v ⟨i,mem_singleton.mpr u⟩)
  have f := fern_positive l
  rw [fernShare,le_div_iff₀ (by positivity)]
  linarith only [b]

lemma fern_cut_pos (q : 1 < N) (p : 0 < ε) : 0 ≤ fernCut N ε :=
  mul_nonneg (mul_nonneg (by norm_num) p.le)
    (mul_nonneg (by positivity) (crocus_pos q).le)

lemma fern_cut (q : 1 < N) (p : 0 < ε) (l : 8*crocusBits N ≤ s) :
    fernCut N ε ≤ ε*s*crocusRoot N := by
  rw [fernCut,crocusCap,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (crocus_pos q).le
  have b : (8:ℝ)*crocusBits N ≤ s := by exact_mod_cast l
  linarith only [mul_le_mul_of_nonneg_left b p.le]

end CollatzConjecture.Ceiling.ParityImbalanceMean

namespace CollatzConjecture.Ceiling.ParityImbalanceMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma fern_small (q : 1 < N) (p : 0 < ε) (l : 8*crocusBits N ≤ s)
    (u : crocusGap x s*crocusRoot N ≤ fernCut N ε) : fernShare x s ≤ ε := by
  have b := fern_positive l
  exact (div_le_iff₀ (by positivity : (0:ℝ) < s)).mpr
    (le_of_mul_le_mul_right (u.trans (fern_cut q p l)) (crocus_pos q))

lemma fern_large (q : 1 < N) (p : 0 < ε) (l : 8*crocusBits N ≤ s)
    (u : ¬crocusGap x s*crocusRoot N ≤ -fernCut N ε) : -ε ≤ fernShare x s := by
  have b := fern_positive l
  rw [fernShare,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (crocus_pos q)
  rw [neg_mul,neg_mul]
  exact (neg_le_neg (fern_cut q p l)).trans (lt_of_not_ge u).le

lemma fern_point_high (q : 1 < N) (p : 0 < ε) (l : 8*crocusBits N ≤ s) (x : ℕ) :
    |fernShare x s| ≤ (1+ε -
      (if crocusGap x s*crocusRoot N ≤ fernCut N ε then (1:ℝ) else 0)) +
      (if crocusGap x s*crocusRoot N ≤ -fernCut N ε then (1:ℝ) else 0) := by
  have b := fern_share x (fern_positive l)
  split
  next r =>
    split
    · linarith only [b,p]
    next e =>
      rw [abs_le]
      exact ⟨le_trans (by linarith) (fern_large q p l e),
        le_trans (fern_small q p l r) (by linarith)⟩
  split <;> linarith only [b,p]

lemma fern_point_low (q : 1 < N) (p : 0 < ε) (l : 8*crocusBits N ≤ s)
    (h : 0 < x) (m : x ≤ N) :
    ((1-(if AshReach {1} x then (1:ℝ) else 0))/256-ε) -
      (if crocusGap x s*crocusRoot N ≤ -fernCut N ε then (1:ℝ) else 0) ≤ fernShare x s := by
  split
  · split
    · linarith only [p,(abs_le.mp (fern_share x (fern_positive l))).1]
    next u => linarith only [fern_large q p l u]
  next v =>
    have w := fern_miss h m l v
    split <;> linarith only [w,p]

end CollatzConjecture.Ceiling.ParityImbalanceMean

namespace CollatzConjecture.Ceiling.ParityImbalanceMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


variable {dates : ℕ → ℕ}

lemma fern_high (q : 1 < N) (p : 0 < ε) (l : CrocusLong N dates) :
    fernAbs N dates ≤ 1+ε-crocusLaw N dates (fernCut N ε) +
      crocusLaw N dates (-fernCut N ε) := by
  have b : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have f := sum_le_sum (s:=range N) fun x hx =>
    fern_point_high q p (l (x+1) (by omega) (mem_range.mp hx)) (x+1)
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_boole,sum_boole] at f
  have t := div_le_div_of_nonneg_right f (Nat.cast_nonneg N)
  rw [add_div,sub_div,mul_comm (N:ℝ),mul_div_cancel_right₀ _ b] at t
  exact t

lemma fern_low (q : 1 < N) (p : 0 < ε) (l : CrocusLong N dates) :
    (1-basinOneFraction N)/256 - ε - crocusLaw N dates (-fernCut N ε) ≤ fernMean N dates := by
  have b : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have f := sum_le_sum (s:=range N) fun x hx =>
    fern_point_low q p (l (x+1) (by omega) (mem_range.mp hx)) (Nat.succ_pos x) (mem_range.mp hx)
  rw [sum_sub_distrib,sum_sub_distrib,← sum_div,sum_sub_distrib,sum_const,card_range,
    nsmul_eq_mul,mul_one,sum_const,card_range,nsmul_eq_mul,sum_boole,sum_boole] at f
  have t := div_le_div_of_nonneg_right f (Nat.cast_nonneg N)
  rw [sub_div,sub_div,div_right_comm (b:=(256:ℝ)),sub_div,div_self b,
    mul_comm (N:ℝ),mul_div_cancel_right₀ _ b,ash_home] at t
  exact t

lemma fern_between (N : ℕ) (dates : ℕ → ℕ) :
    |fernMean N dates| ≤ fernAbs N dates := by
  rw [fernMean,fernAbs,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (Nat.cast_nonneg N)

end CollatzConjecture.Ceiling.ParityImbalanceMean

namespace CollatzConjecture.Ceiling.ParityImbalanceMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma fern_limit (p : 0 < ε) : Tendsto (fun N => fernCut N ε) atTop atTop :=
  crocus_unbounded.const_mul_atTop (by positivity)

lemma fern_tails (a : Tendsto basinOneFraction atTop (𝓝 ρ))
    (p : 0 < ε) (b : ε ≤ 1/256) (r : 0 < η) :
    ∀ᶠ N in atTop, ∀ dates : ℕ → ℕ, CrocusLong N dates →
      |crocusLaw N dates (fernCut N ε)-ρ| < η ∧
      |crocusLaw N dates (-fernCut N ε)| < η := by
  have t := fern_limit p
  have w := (gauge_top.comp t).const_mul ρ
  have v := (gauge_bot.comp (tendsto_neg_atTop_atBot.comp t)).const_mul ρ
  rw [mul_one] at w
  rw [mul_zero] at v
  filter_upwards [eventually_gt_atTop 1,crocus_uniform a (half_pos r),
    Metric.tendsto_nhds.mp w _ (half_pos r),Metric.tendsto_nhds.mp v _ (half_pos r)]
    with N l q h g
  rw [Real.dist_eq] at h g
  rw [sub_zero] at g
  change |ρ * harborPhi (fernCut N ε) - ρ| < η/2 at h
  change |ρ * harborPhi (-fernCut N ε)| < η/2 at g
  intro dates d
  have u : fernCut N ε ≤ crocusCap N :=
    mul_le_of_le_one_left (mul_nonneg (by positivity) (crocus_pos l).le) (by linarith only [b])
  have s := abs_le.mp (q dates d _ u)
  have f := abs_le.mp (q dates d _ ((neg_le_self (fern_cut_pos l p)).trans u))
  rw [abs_lt] at g h ⊢
  constructor
  · constructor <;> linarith only [s,h]
  rw [abs_lt]
  constructor <;> linarith only [f,g]

end CollatzConjecture.Ceiling.ParityImbalanceMean

namespace CollatzConjecture.Ceiling.ParityImbalanceMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- The nonvisiting density bounds the absolute mean, and the signed
mean, up to a fixed factor, detects the entire nonvisiting density. -/
theorem fern_band (a : Tendsto basinOneFraction atTop (𝓝 ρ)) (r : 0 < η) :
    ∀ᶠ N in atTop, ∀ dates : ℕ → ℕ, CrocusLong N dates →
      (1-ρ)/256 - η < fernMean N dates ∧ fernAbs N dates < 1-ρ+η := by
  let c := min ((1:ℝ)/256) (η/5)
  have p : 0 < c := by unfold c; positivity
  have b : c ≤ 1/256 := min_le_left _ _
  have g : c ≤ η/5 := min_le_right _ _
  filter_upwards [eventually_gt_atTop 1,fern_tails a p b p,
    Metric.tendsto_nhds.mp a c p] with N l v w
  rw [Real.dist_eq,abs_lt] at w
  intro dates d
  obtain ⟨u,h⟩ := v dates d
  rw [abs_lt] at u h
  constructor
  · linarith only [fern_low l p d,g,p,h,w]
  linarith only [fern_high l p d,g,p,h,u]

def FernUpper (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ N ≥ A, ∃ dates : ℕ → ℕ,
    CrocusLong N dates ∧ fernMean N dates < δ+ε

theorem fern_force (a : Tendsto basinOneFraction atTop (𝓝 ρ))
    (h : FernUpper δ) : 1-ρ ≤ 256*δ := by
  by_contra! p
  let c := ((1-ρ)/256 - δ)/3
  have b : 0 < c := by unfold c; linarith only [p]
  obtain ⟨A,u⟩ := eventually_atTop.1 (fern_band a b)
  obtain ⟨N,l,dates,d,w⟩ := h c b A
  linarith only [(u N l dates d).1,w,b,show 3*c = (1-ρ)/256 - δ by unfold c; ring]

end CollatzConjecture.Ceiling.ParityImbalanceMean

namespace CollatzConjecture.Ceiling.ParityImbalanceMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

theorem fern_sign (p : DensityList f) (k : 16 ≤ K)
    (z : 2*branches K*(256*δ)^2 ≤ (1:ℝ)) (h : FernUpper δ) :
    targetExcess K f ≤ 0 := by
  have a : Tendsto basinOneFraction atTop (𝓝 (f 1)) := p 1
  have g : 0 ≤ 1-f 1 := sub_nonneg.mpr (le_of_tendsto' a fun n => prob_le n _)
  exact certified_by_density p k ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ g (fern_force a h) 2) (by positivity)).trans z)

theorem fern_all (q : ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1)
    (r : 0 < η) :
    ∀ᶠ N in atTop, ∀ dates : ℕ → ℕ, CrocusLong N dates →
      fernAbs N dates < η := by
  obtain ⟨f,p⟩ := density_list
  have a : Tendsto basinOneFraction atTop (𝓝 (f 1)) := p 1
  have v := (crocus_lower a 0).mp (crocus_flexible.mpr q)
  filter_upwards [fern_band a r] with N h
  intro dates d
  linarith only [(h dates d).2,v]

theorem fern_test : FernUpper 0 ↔
    ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  constructor
  · intro h
    obtain ⟨f,p⟩ := density_list
    have a : Tendsto basinOneFraction atTop (𝓝 (f 1)) := p 1
    apply crocus_flexible.mp
    apply (crocus_lower a 0).mpr
    simpa using fern_force a h
  intro q ε c A
  obtain ⟨N,l,v⟩ := ((eventually_ge_atTop A).and (fern_all q c)).exists
  refine ⟨N,l,fun _ => 8*crocusBits N,fun _ _ _ => le_rfl,?_⟩
  rw [zero_add]
  exact ((le_abs_self _).trans (fern_between N _)).trans_lt (v _ fun _ _ _ => le_rfl)

end CollatzConjecture.Ceiling.ParityImbalanceMean

namespace CollatzConjecture.Ceiling.ParityImbalanceMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma fern_physical (p : 0 < N) (s : ℕ) :
    fernMean N (fun _ => s) = (2 * physicalOddCountMean s N - s) / s := by
  have b : (N:ℝ) ≠ 0 := by positivity
  rw [fernMean,physicalOddCountMean]
  simp only [fernShare,crocusGap]
  rw [← sum_div,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    div_right_comm,sub_div,mul_div_assoc,mul_div_cancel_left₀ _ b]

/-- Differentiate the existing fair binary generating function at 1.
The positive block includes 2^k instead of zero. -/
lemma fern_prefix (k : ℕ) : 2 * physicalOddCountMean k (2^k) = k := by
  have t := sum_shortcutOddCount_pow_dyadic (Polynomial.X : Polynomial ℝ) k 1
  rw [mul_one,one_smul] at t
  have h := congrArg (fun p : Polynomial ℝ =>
    Polynomial.eval 1 (Polynomial.derivative p)) t
  simp only [Polynomial.derivative_sum,
    Polynomial.derivative_pow,Polynomial.derivative_add,Polynomial.derivative_one,
    Polynomial.derivative_X,zero_add,mul_one,Polynomial.eval_finsetSum,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    one_pow,Polynomial.eval_add,Polynomial.eval_one,one_add_one_eq_two] at h
  have g := sum_range_sub (fun n => (shortcutOddCount k n : ℝ)) (2^k)
  have f : shortcutOddCount k (2^k) = shortcutOddCount k 0 := by
    simpa only [zero_add,mul_one] using shortcutOddCount_add_pow k 0 1
  rw [sum_sub_distrib,f,sub_self,sub_eq_zero,h] at g
  rw [physicalOddCountMean,g,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,
    div_eq_iff (by positivity)]
  cases k with
  | zero => norm_num
  | succ k => rw [Nat.add_sub_cancel,pow_succ];ring

end CollatzConjecture.Ceiling.ParityImbalanceMean

namespace CollatzConjecture.Ceiling.ParityImbalanceMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- Aggregate only the columns after the first k binary inputs. -/
noncomputable def fernSuffix (k t : ℕ) :=
  ∑ j ∈ range t,
    (2 * positiveStartsFraction (fun x => Odd (shortcutStep^[k+j] x)) (2^k) - 1)

lemma fern_split (k t : ℕ) :
    fernSuffix k t = 2 * physicalOddCountMean (k+t) (2^k) - (k+t:ℕ) := by
  have b := fern_prefix k
  rw [physicalOddCountMean_eq_sum_odd_input_fractions] at b
  rw [fernSuffix,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one,
    physicalOddCountMean_eq_sum_odd_input_fractions,sum_range_add,Nat.cast_add]
  linarith only [b]

lemma fern_dyadic (k t : ℕ) :
    fernMean (2^k) (fun _ => k+t) = fernSuffix k t / (k+t:ℕ) := by
  rw [fern_physical (by positivity),fern_split]

def FernDyadic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ k ≥ A, fernSuffix k (7*k+8) < ε*(8*(k+1):ℕ)

theorem fern_dyadic_test : FernDyadic ↔
    ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  have p (k : ℕ) : 8*crocusBits (2^k) = k+(7*k+8) := by
    rw [crocusBits,Nat.log_pow (by decide : 1 < 2)];omega
  have b (k : ℕ) : 8*(k+1) = k+(7*k+8) := by omega
  constructor
  · intro h
    apply fern_test.mp
    intro ε e A
    obtain ⟨k,l,v⟩ := h ε e A
    rw [b] at v
    refine ⟨2^k,l.trans Nat.lt_two_pow_self.le,fun _ => k+(7*k+8),
      fun _ _ _ => (p k).le,?_⟩
    rw [zero_add,fern_dyadic,div_lt_iff₀ (by positivity)]
    exact v
  intro q ε e A
  obtain ⟨R,g⟩ := eventually_atTop.1 (fern_all q e)
  let k := R+A
  have t := g (2^k) ((show R ≤ k by unfold k;omega).trans Nat.lt_two_pow_self.le)
    (fun _ => k+(7*k+8)) (fun _ _ _ => (p k).le)
  have f := ((le_abs_self _).trans (fern_between _ _)).trans_lt t
  rw [fern_dyadic,div_lt_iff₀ (by positivity)] at f
  refine ⟨k,by unfold k;omega,?_⟩
  rw [b]
  exact f

end CollatzConjecture.Ceiling.ParityImbalanceMean
