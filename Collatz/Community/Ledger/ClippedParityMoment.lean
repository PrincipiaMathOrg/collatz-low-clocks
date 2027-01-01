import Collatz.Community.Ledger.TerminalParityCertificates
import Collatz.Community.Ledger.SixLogPhysicalMean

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
# The clipped parity moment at five times the binary logarithm

For DreamingOfClouds on KL'. The tilt is changed to 251/500.
The clipped mean on all original starts tends uniformly to the mass
missing 1, even with arbitrarily chosen individual observation dates.
The unclipped moment has a finite exponential lower bound on failures.

The clock comparison adapts SixLogPhysicalMean. The final fixed-list
test uses the margin of StoppingDateMargin and LocalVisitTests.
The cofinal upper bound needed for the conjecture remains open.
-/

namespace CollatzConjecture.Ceiling.ClippedParityMoment
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean SixLogPhysicalMean TerminalParityCertificates
open CertifiedTargetMargin (branches prob_le excess_mono_list)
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

/-- Five times the integer binary logarithm, starting at date zero. -/
def tiffanyDate (N : ℕ) := 5*N.log2

lemma tiffany_ratio (u : 500*j ≤ 251*t) :
    193^(500*j) ≤ 2^(400*t)*64^(500*j) := by
  exact paduasoy_ratio u

set_option exponentiation.threshold 550 in
theorem tiffany_home (h : 0 < x) (q : x ≤ N)
    (l : tiffanyDate N ≤ t) (u : 500*shortcutOddCount t x ≤ 251*t) :
    One x := by
  let j := shortcutOddCount t x
  have b : x < 2^(N.log2+1) := q.trans_lt Nat.lt_log2_self
  have r : 2^(400*t)*x^500 < 2^(500*t)*64^500 := by
    have d : 400*t+(N.log2+1)*500 < 500*t+6*500 := by
      unfold tiffanyDate at l
      omega
    calc
      _ ≤ 2^(400*t)*(2^(N.log2+1))^500 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left b.le 500)
      _ = 2^(400*t+(N.log2+1)*500) := by rw [← pow_mul,← pow_add]
      _ < 2^(500*t+6*500) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr d
      _ = _ := by rw [pow_add,pow_mul 2 6];rfl
  apply paduasoy_home (t:=t) h
  apply (Nat.pow_lt_pow_iff_left (by decide : 500 ≠ 0)).mp
  simp only [mul_pow,← pow_mul]
  change 193^(j*500)*x^500 < 2^(t*500)*64^500*64^(j*500)
  rw [mul_comm j 500,mul_comm t 500]
  calc
    _ ≤ _ := Nat.mul_le_mul_right _ (tiffany_ratio u)
    _ = (2^(400*t)*x^500)*64^(500*j) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right r (by positivity)

end CollatzConjecture.Ceiling.ClippedParityMoment

namespace CollatzConjecture.Ceiling.ClippedParityMoment
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean SixLogPhysicalMean TerminalParityCertificates
open CertifiedTargetMargin (branches prob_le excess_mono_list)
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

/-- The fair likelihood ratio for the tilt p = 251/500. -/
noncomputable def tiffanyW (t x : ℕ) :=
  ((249:ℝ)/250)^t * ((251:ℝ)/249)^shortcutOddCount t x

lemma tiffany_pos (t x : ℕ) : 0 < tiffanyW t x := by unfold tiffanyW; positivity

theorem tiffany_weight (t x : ℕ) :
    tiffanyW t x = ((251:ℝ)/250)^shortcutOddCount t x *
      ((249:ℝ)/250)^(t-shortcutOddCount t x) := by
  let j := shortcutOddCount t x
  have v : j ≤ t := shortcutOddCount_le t x
  unfold tiffanyW
  rw [show ((249:ℝ)/250)^t = ((249:ℝ)/250)^j*((249:ℝ)/250)^(t-j) from
    by rw [← pow_add,Nat.add_sub_of_le v]]
  rw [mul_right_comm,← mul_pow,show ((249:ℝ)/250)*(251/249) = 251/250 by norm_num]

noncomputable def tiffanyB := ((249:ℝ)/250)^500 * ((251:ℝ)/249)^251
noncomputable def tiffanyA := ((249:ℝ)/250)^2000 * ((251:ℝ)/249)^1001

lemma tiffany_collapse (n : ℕ) :
    ((249:ℝ)/250)^(n+n+2) * ((251:ℝ)/249)^(n+2) =
      (62499/62500)^n * (251/250)^2 := by
  rw [pow_add _ (n+n),pow_add _ n 2,mul_mul_mul_comm,pow_add _ n n,← mul_pow,
    ← mul_pow,← mul_pow]
  norm_num

set_option maxRecDepth 8192 in
lemma tiffany_large : 1003/1000 < tiffanyB := by
  have g : (1:ℝ)+249*(-1/62500) ≤ (62499/62500)^249 := by
    have q := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ -1/62500) 249
    rw [show 1+(-1:ℝ)/62500=62499/62500 by norm_num] at q
    exact_mod_cast q
  rw [tiffanyB,tiffany_collapse 249]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ ((251:ℝ)/250)^2))
  norm_num

lemma tiffany_a_pos : 0 < tiffanyA := by unfold tiffanyA; positivity

set_option maxRecDepth 8192 in
lemma tiffany_small : tiffanyA < 1 := by
  have g : ((251:ℝ)/250)^2 < (62500/62499)^999 := by
    have q := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/62499) 999
    rw [show 1+(1:ℝ)/62499=62500/62499 by norm_num] at q
    refine lt_of_lt_of_le ?_ q
    norm_num
  rw [tiffanyA,tiffany_collapse 999]
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left g
    (by positivity : 0 < ((62499:ℝ)/62500)^999)) ?_
  rw [← mul_pow,show ((62499:ℝ)/62500)*(62500/62499)=1 by norm_num,one_pow]

end CollatzConjecture.Ceiling.ClippedParityMoment

namespace CollatzConjecture.Ceiling.ClippedParityMoment
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean SixLogPhysicalMean TerminalParityCertificates
open CertifiedTargetMargin (branches prob_le excess_mono_list)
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

set_option maxRecDepth 8192 in
lemma tiffany_b_pos : 1 < tiffanyB :=
  lt_trans (by norm_num) tiffany_large

theorem tiffany_upper (b : 2000*shortcutOddCount t x ≤ 1001*t) :
    tiffanyW t x ^ 2000 ≤ tiffanyA ^ t := by
  rw [tiffanyW,tiffanyA,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    mul_comm t 2000,mul_comm (shortcutOddCount t x) 2000]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_iff_right₀ (by norm_num :
    (1:ℝ) < 251/249)).mpr b) (by positivity)

/-- Each permanent failure forces a positive exponential rate.
The prior floor test supplies the strict lower bound on the count. -/
theorem tiffany_lower (p : 0 < x) (q : x ≤ N)
    (l : tiffanyDate N ≤ t) (u : ¬ One x) :
    tiffanyB ^ t ≤ tiffanyW t x ^ 500 := by
  have b : 251*t ≤ 500*shortcutOddCount t x :=
    (lt_of_not_ge (fun e => u (tiffany_home p q l e))).le
  rw [tiffanyW,tiffanyB,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    mul_comm t 500,mul_comm (shortcutOddCount t x) 500]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_iff_right₀ (by norm_num :
    (1:ℝ) < 251/249)).mpr b) (by positivity)

/-- A bounded summand on the original integer sample. -/
noncomputable def tiffanyClip (t x : ℕ) := min 1 (tiffanyW t x)

lemma tiffany_clip (p : 0 < x) (q : x ≤ N)
    (l : tiffanyDate N ≤ t) (u : ¬ One x) :
    tiffanyClip t x = 1 := by
  have a : 1^500 ≤ tiffanyW t x^500 := by
    rw [one_pow]
    exact (one_le_pow₀ tiffany_b_pos.le).trans (tiffany_lower p q l u)
  exact min_eq_left ((pow_le_pow_iff_left₀ zero_le_one
    (tiffany_pos t x).le (by decide : 500 ≠ 0)).mp a)

lemma tiffany_good (b : 2000*shortcutOddCount t x ≤ 1001*t)
    (p : 0 < ε) (e : tiffanyA^t ≤ ε^2000) :
    tiffanyClip t x ≤ ε :=
  (min_le_right ..).trans ((pow_le_pow_iff_left₀
    (tiffany_pos t x).le p.le (by decide : 2000 ≠ 0)).mp ((tiffany_upper b).trans e))

end CollatzConjecture.Ceiling.ClippedParityMoment

namespace CollatzConjecture.Ceiling.ClippedParityMoment
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean SixLogPhysicalMean TerminalParityCertificates
open CertifiedTargetMargin (branches prob_le excess_mono_list)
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

/-- The gap at five binary digits of time per bit is already linear. -/
lemma tiffany_margin (h : 2^100 ≤ N) :
    (crocusBits N:ℝ)*scale/32 ≤ scale*tiffanyDate N - Real.log N := by
  have a : 10*Real.log 2 < 49*scale := by
    have q := Real.log_lt_log (by positivity : (0:ℝ) < 2^20)
      (by norm_num : (2:ℝ)^20 < (4/3)^49)
    rw [Real.log_pow,Real.log_pow] at q
    norm_num at q
    rw [scale]
    linarith only [q]
  have b := crocus_height (show 0 < N by omega) le_rfl
  have v := mul_le_mul_of_nonneg_left a.le (Nat.cast_nonneg (α:=ℝ) (crocusBits N))
  have p := (Nat.le_log2 (by omega : N ≠ 0)).2 h
  have t := mul_le_mul_of_nonneg_right
    (by exact_mod_cast p : (100:ℝ) ≤ N.log2) scale_pos.le
  rw [tiffanyDate]
  rw [crocusBits,← Nat.log2_eq_log_two] at b v ⊢
  push_cast at b v ⊢
  linarith only [v,b,t,scale_pos]

theorem tiffany_late : Tendsto (fun N => gaugeDate N (tiffanyDate N)) atTop atTop := by
  have s := scale_pos
  have p := Real.log_pos (by norm_num : (1:ℝ)<3)
  have t := crocus_unbounded.const_mul_atTop
    (by positivity : 0 < scale/(Real.log 3/2))
  refine tendsto_atTop_mono' atTop ?_ t
  filter_upwards [eventually_ge_atTop (2^100:ℕ)] with N h
  rw [gaugeDate,harborTime,div_mul_eq_mul_div,div_le_div_iff_of_pos_right
    (half_pos p),crocusCap,crocusRoot]
  have v := mul_le_mul_of_nonneg_right (tiffany_margin h) (crocus_pos (show 1<N by omega)).le
  rw [crocusRoot] at v
  linarith only [v]

noncomputable def tiffanyEarly (N : ℕ) :=
  positiveStartsFraction (GaugeHit {1} (tiffanyDate N)) N

/-- Apply the uniform first-hit theorem at the new date. -/
theorem tiffany_early (a : Tendsto basinOneFraction atTop (𝓝 ρ)) :
    Tendsto tiffanyEarly atTop (𝓝 ρ) := by
  have v : Tendsto (positiveStartsFraction (AshReach {1})) atTop (𝓝 ρ) := by
    rw [ash_home];exact a
  have g := (gauge_top.comp tiffany_late).const_mul ρ
  rw [mul_one] at g
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [eventually_gt_atTop 1,gauge_first ash_one v (half_pos e),
    Metric.tendsto_nhds.mp g _ (half_pos e)] with N l q h
  rw [Real.dist_eq] at h
  change |ρ * harborPhi (gaugeDate N (tiffanyDate N))-ρ| < ε/2 at h
  rw [Real.dist_eq,tiffanyEarly,gauge_fraction l]
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt (q _) h).trans_eq (add_halves ε))

end CollatzConjecture.Ceiling.ClippedParityMoment

namespace CollatzConjecture.Ceiling.ClippedParityMoment
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean SixLogPhysicalMean TerminalParityCertificates
open CertifiedTargetMargin (branches prob_le excess_mono_list)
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

/-- Once a visitor reaches 1, any subsequent odd excess
differs from that at the six-log date by at most one. -/
lemma tiffany_high (k : 500 ≤ N.log2) (l : tiffanyDate N ≤ t)
    (b : 1001*t < 2000*shortcutOddCount t x)
    (v : GaugeHit {1} (tiffanyDate N) x) :
    1 ≤ 2400*mintPart (mintDate N) x := by
  have a := (gauge_hit _ _ _).mp v |>.1
  obtain ⟨i,u,h⟩ := v
  have d := mem_singleton.mp h
  have q := (crocus_loop d (u.trans l)).2
  have e := (crocus_loop d (show i ≤ mintDate N by
    unfold mintDate;unfold tiffanyDate at u;omega)).1
  have z : (t:ℝ) < 1000*crocusGap x t := by
    have r : 1001*(t:ℝ) < 2000*shortcutOddCount t x := by exact_mod_cast b
    rw [crocusGap]
    linarith only [r]
  have s : 2000+mintDate N ≤ 2*t := by
    unfold mintDate;unfold tiffanyDate at l;omega
  have w : (2000:ℝ)+mintDate N ≤ 2*t := by exact_mod_cast s
  have g : (0:ℝ) < mintDate N := by
    have f : 0 < mintDate N := by unfold mintDate;omega
    exact_mod_cast f
  rw [mintPart,ite_eq_left a,fernShare,abs_div,abs_of_pos g,← mul_div_assoc,
    le_div_iff₀ g,one_mul]
  linarith only [w,z,q,e,g,le_abs_self (crocusGap x (mintDate N))]

lemma tiffany_point (k : 500 ≤ N.log2) (l : tiffanyDate N ≤ t)
    (p : 0 < ε) (e : tiffanyA^t ≤ ε^2000) (x : ℕ) :
    tiffanyClip t x ≤ 2400*mintPart (mintDate N) x + (ε+1) -
      (if GaugeHit {1} (tiffanyDate N) x then (1:ℝ) else 0) := by
  have v := mint_nn (mintDate N) x
  have r : tiffanyClip t x ≤ 1 := min_le_left ..
  split
  next h =>
    rcases le_or_gt (2000*shortcutOddCount t x) (1001*t) with b|b
    · linarith only [tiffany_good b p e,v]
    linarith only [tiffany_high k l b h,r,p]
  next => linarith only [r,v,p]

end CollatzConjecture.Ceiling.ClippedParityMoment

namespace CollatzConjecture.Ceiling.ClippedParityMoment
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean SixLogPhysicalMean TerminalParityCertificates
open CertifiedTargetMargin (branches prob_le excess_mono_list)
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

/-- Each starting value may be observed at its own date. -/
noncomputable def tiffanyMean (N : ℕ) (dates : ℕ → ℕ) : ℝ :=
  (∑ x ∈ range N, tiffanyClip (dates (x+1)) (x+1))/N

def TiffanyLong (N : ℕ) (dates : ℕ → ℕ) : Prop :=
  ∀ x, 0 < x → x ≤ N → tiffanyDate N ≤ dates x

theorem tiffany_squeeze (q : 0 < N) {dates : ℕ → ℕ} (d : TiffanyLong N dates) :
    1-basinOneFraction N ≤ tiffanyMean N dates := by
  have b := Finset.sum_le_sum (s:=range N) (f:=fun i =>
    (1:ℝ)-(if ReachesOne (i+1) then 1 else 0)) (g:=fun i =>
    tiffanyClip (dates (i+1)) (i+1)) (by
      intro i l
      have h := mem_range.mp l
      split
      · rw [sub_self]
        exact le_min zero_le_one (tiffany_pos _ _).le
      next a =>
        rw [sub_zero,tiffany_clip (N:=N) (by omega) (by omega)
          (d _ (by omega) (by omega)) a])
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,mul_one,sum_boole] at b
  have a := div_le_div_of_nonneg_right b (Nat.cast_nonneg N)
  rw [sub_div,div_self (by positivity : (N:ℝ) ≠ 0)] at a
  exact a

theorem tiffany_bound (q : 0 < N) (k : 500 ≤ N.log2) {dates : ℕ → ℕ}
    (d : TiffanyLong N dates) (p : 0 < ε) (e : tiffanyA^(tiffanyDate N) ≤ ε^2000) :
    tiffanyMean N dates ≤ 2400*mintCost N (mintDate N) + (ε+1) - tiffanyEarly N := by
  have b := Finset.sum_le_sum (s:=range N) fun i l => by
    have a := d (i+1) (by omega) (mem_range.mp l)
    exact tiffany_point k a p ((pow_le_pow_of_le_one tiffany_a_pos.le tiffany_small.le a).trans e)
      (i+1)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_range,
    sum_boole] at b
  have a := div_le_div_of_nonneg_right b (Nat.cast_nonneg N)
  rw [sub_div,add_div,mul_div_assoc,mul_div_cancel_left₀ _
    (by positivity : (N:ℝ) ≠ 0)] at a
  exact a

end CollatzConjecture.Ceiling.ClippedParityMoment

namespace CollatzConjecture.Ceiling.ClippedParityMoment
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean SixLogPhysicalMean TerminalParityCertificates
open CertifiedTargetMargin (branches prob_le excess_mono_list)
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

lemma tiffany_grows : Tendsto tiffanyDate atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (2^k:ℕ)] with N n
  have v := (Nat.le_log2 (by
    exact (lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^k) n).ne')).mpr n
  unfold tiffanyDate
  omega

attribute [local irreducible] tiffanyA

set_option maxRecDepth 8192 in
/-- Uniform in every date for every member, with no upper time cap
and with no assumption that the observer has fixed the dates in advance. -/
theorem tiffany_uniform (a : Tendsto basinOneFraction atTop (𝓝 ρ)) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ dates, TiffanyLong N dates →
      |tiffanyMean N dates - (1-ρ)| < ε := by
  have p := show 0 < ε/4 by positivity
  have aux (r : ℝ) (p : 0 < r) (q : r < 1) : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one p.le q
  have c := aux tiffanyA tiffany_a_pos tiffany_small
  have low (n : ℕ) : ∀ᶠ N in atTop, tiffanyA^(tiffanyDate N) ≤ (ε/4)^n := by
    filter_upwards [(c.comp tiffany_grows).eventually (gt_mem_nhds (pow_pos p n))] with N h
    exact h.le
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (2^500:ℕ),
    a.eventually (gt_mem_nhds (show ρ<ρ+ε by linarith)),
    (tiffany_early a).eventually (lt_mem_nhds (show ρ-ε/4 < ρ by linarith)),
    (mint_limit a).eventually (gt_mem_nhds (show (0:ℝ)<ε/4800 by positivity)),
    low 2000] with N q h w b f g
  intro dates d
  have k := (Nat.le_log2 q.ne').mpr h
  have z := tiffany_bound q k d p g
  have u := tiffany_squeeze q d
  rw [abs_lt]
  constructor
  · linarith only [u,w]
  · change mintCost N (mintDate N) < ε/4800 at f
    linarith only [z,b,f]

/-- Clipped moment of the tilt 251/500 on all positive starts up to N. -/
theorem tiffany_limit (a : Tendsto basinOneFraction atTop (𝓝 ρ))
    (dates : ℕ → ℕ → ℕ) (h : ∀ᶠ N in atTop, TiffanyLong N (dates N)) :
    Tendsto (fun N => tiffanyMean N (dates N)) atTop (𝓝 (1-ρ)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [h,tiffany_uniform a e] with N l w
  rw [Real.dist_eq]
  exact w _ l

noncomputable def tiffanyScore (N : ℕ) : ℝ :=
  tiffanyMean N (fun _ => tiffanyDate N)

theorem tiffany_score (a : Tendsto basinOneFraction atTop (𝓝 ρ)) :
    Tendsto tiffanyScore atTop (𝓝 (1-ρ)) :=
  tiffany_limit a (fun N _ => tiffanyDate N) (Eventually.of_forall fun _ _ _ _ => le_rfl)

end CollatzConjecture.Ceiling.ClippedParityMoment

namespace CollatzConjecture.Ceiling.ClippedParityMoment
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean SixLogPhysicalMean TerminalParityCertificates
open CertifiedTargetMargin (branches prob_le excess_mono_list)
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

/-- The same branch margin as the original parent test. -/
theorem tiffany_sign (p : DensityList f) (k : 16 ≤ K)
    (u : ∀ L : ℕ, ∃ N ≥ L, 2 * branches K * tiffanyScore N ^ 2 ≤ 1) :
    targetExcess K f ≤ 0 := by
  apply certified_by_density p k
  by_contra! h
  have v := ((tiffany_score (ρ:=f 1) (p 1)).pow 2).const_mul (2*(branches K:ℝ))
  obtain ⟨L,w⟩ := eventually_atTop.1 (v.eventually (lt_mem_nhds h))
  obtain ⟨N,l,e⟩ := u L
  exact e.not_gt (w N l)

theorem tiffany_exact :
    (∀ K : ℕ, 16 ≤ K → ∀ L : ℕ, ∃ N ≥ L, 2 * branches K * tiffanyScore N ^ 2 ≤ 1) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨b,p⟩ := density_list
  constructor
  · intro h
    apply (target_test p).mp
    intro K
    have e : 16 ≤ max K 16 := le_max_right ..
    exact sub_nonpos.mp ((excess_mono_list b (le_max_left K 16)).trans
      (tiffany_sign p e (h _ e)))
  intro h K _ L
  have s : b 1 = 1 := by
    refine tendsto_nhds_unique (p 1) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n a
    have g : ∀ i : ℕ, reachesTarget 1 (i+1) := fun i => h _ (by omega)
    simp [predecessorFraction,positiveStartsFraction,g,a.ne']
  have v := ((tiffany_score (ρ:=b 1) (p 1)).pow 2).const_mul (2*(branches K:ℝ))
  rw [s,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero] at v
  obtain ⟨N,l,w⟩ :=
    ((eventually_ge_atTop L).and (v.eventually (gt_mem_nhds (zero_lt_one: (0:ℝ)<1)))).exists
  exact ⟨N,l,le_of_lt w⟩

end CollatzConjecture.Ceiling.ClippedParityMoment

namespace CollatzConjecture.Ceiling.ClippedParityMoment
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean SixLogPhysicalMean TerminalParityCertificates
open CertifiedTargetMargin (branches prob_le excess_mono_list)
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

attribute [local irreducible] tiffanyB

noncomputable def tiffanyRaw (N : ℕ) (dates : ℕ → ℕ) : ℝ :=
  (∑ x ∈ range N, tiffanyW (dates (x+1)) (x+1))/N

lemma tiffany_pay (p : 0 < x) (q : x ≤ N)
    (l : tiffanyDate N ≤ t) (u : ¬ One x) (g : 500*k ≤ t) :
    tiffanyB ^ k ≤ tiffanyW t x := by
  have b := tiffany_b_pos
  have r := ((pow_le_pow_iff_right₀ b).mpr g).trans (tiffany_lower p q l u)
  rw [mul_comm 500 k,pow_mul] at r
  exact (pow_le_pow_iff_left₀ (pow_nonneg (zero_le_one.trans b.le) _)
    (tiffany_pos t x).le (by decide : 500 ≠ 0)).mp r

/-- Finite lower bound on the unclipped moment. -/
theorem tiffany_raw (q : 0 < N) {dates : ℕ → ℕ} (d : TiffanyLong N dates)
    (g : 500*k ≤ tiffanyDate N) :
    tiffanyB^k * (1-basinOneFraction N) ≤ tiffanyRaw N dates := by
  have b := Finset.sum_le_sum (s:=range N) (f:=fun i =>
    tiffanyB^k*((1:ℝ)-(if ReachesOne (i+1) then 1 else 0))) (g:=fun i =>
    tiffanyW (dates (i+1)) (i+1)) (by
      intro i l
      have h := mem_range.mp l
      split
      · rw [sub_self,mul_zero]
        exact (tiffany_pos _ _).le
      next a =>
        rw [sub_zero,mul_one]
        have c := d (i+1) (by omega) (by omega)
        exact tiffany_pay (by omega) (by omega) c a (g.trans c))
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,mul_one,sum_boole] at b
  have a := div_le_div_of_nonneg_right b (Nat.cast_nonneg N)
  rw [mul_div_assoc,sub_div,div_self (by positivity : (N:ℝ) ≠ 0)] at a
  exact a

/-- A raw upper bound along a subsequence suffices. No such upper
bound is assumed for the clipped moment limit. -/
theorem tiffany_raw_test
    (h : ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∃ N ≥ L, ∃ dates, TiffanyLong N dates ∧
      tiffanyRaw N dates < tiffanyB^(tiffanyDate N/500) * ε) :
    ∀ x : ℕ, 0 < x → ∃ t, collatzStep^[t] x = 1 := by
  obtain ⟨b,p⟩ := density_list
  have a : Tendsto basinOneFraction atTop (𝓝 (b 1)) := p 1
  have r : 1 ≤ b 1 := by
    by_contra! e
    have z : 0 < (1-b 1)/2 := by linarith
    obtain ⟨L,u⟩ := eventually_atTop.1 (a.eventually
      (gt_mem_nhds (show b 1 < 1-(1-b 1)/2 by linarith)))
    obtain ⟨N,l,dates,d,g⟩ := h _ z (L+1)
    have f := (tiffany_raw (by omega : 0 < N) d (Nat.mul_div_le (tiffanyDate N) 500)).trans_lt g
    have w := lt_of_mul_lt_mul_left f
      (pow_nonneg (zero_le_one.trans tiffany_b_pos.le) _)
    linarith only [w,u N (by omega)]
  have v := le_of_tendsto' a (fun n => prob_le n _)
  have f := tiffany_score a
  rw [le_antisymm v r,sub_self] at f
  apply tiffany_exact.mp
  intro K _ L
  have t := (f.pow 2).const_mul (2*(branches K:ℝ))
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at t
  obtain ⟨N,l,w⟩ := ((eventually_ge_atTop L).and
    (t.eventually (gt_mem_nhds (zero_lt_one: (0:ℝ)<1)))).exists
  exact ⟨N,l,w.le⟩

end CollatzConjecture.Ceiling.ClippedParityMoment
