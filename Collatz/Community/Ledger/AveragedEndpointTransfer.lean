import Collatz.Community.Ledger.UnrestrictedDateAgreement
import Collatz.Community.Ledger.RelativeOctaveMean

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
# Uniform transfer for time averages of physical endpoints

Take positive x < exp X with mass exp(-X) per start. Compare with
exp X <= x < 3 exp X with mass 1/(x log 3). Read the shortcut
endpoint at a uniformly chosen date in r,...,r+t-1.

* jasmine_uniform. The two averages agree up to o(1) as X,r,t
  tend to infinity at arbitrary relative speeds. The bound is
  uniform over all endpoint tests of absolute value at most one.
* jasmine_single. If t=o(sqrt k), where k tends to infinity,
  2k <= r and 7k <= X, the entire first average can be compared
  with the second law at the single date r.

Adapt the interval estimates from UnrestrictedDateAgreement and
EndpointVariation to varying tests. Averaging over dates costs
only two boundary terms on a shift. Every limiting short interval
therefore has both log 3 and -log 2 as periods, so its value is
independent of the starting scale. Divide the log 3 interval into
arbitrarily many equal pieces. The ordinary prefix then satisfies
a contracting recurrence that identifies the exact constant.

The upper bound on the central parity bias remains open.
-/

namespace CollatzConjecture.Ceiling.AveragedEndpointTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstHitGaussian CentralParityBit EndpointVariation UnrestrictedDateAgreement
open PhaseVariation (forward_gap)
open RelativeOctaveMean (windAlong wind_take)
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

/-- Average a bounded endpoint test over dates r,...,r+t-1. -/
noncomputable def jasmineRead (f : ℕ → ℝ) (r t x : ℕ) :=
  (∑ j ∈ range t, shoalRead f (r+j) x)/t

noncomputable def jasmineBand (f : ℕ → ℝ) (Y : ℝ) (r t : ℕ) (X : ℝ) :=
  shoalBand (jasmineRead f r t) (strandCut X) (strandCut (X+Y))

lemma jasmine_average {g : ℕ → ℝ} (p : 0 ≤ C) (t : ℕ)
    (b : ∀ j < t, |g j| ≤ C) : |(∑ j ∈ range t, g j)/(t:ℝ)| ≤ C := by
  by_cases q : t = 0
  · simpa only [q,Nat.cast_zero,div_zero,abs_zero] using p
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) t),div_le_iff₀ (by positivity)]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (fun j h => b j (mem_range.mp h))).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]))

lemma jasmine_read (b : ∀ i, |f i| ≤ 1) (r t x : ℕ) : |jasmineRead f r t x| ≤ 1 :=
  jasmine_average zero_le_one _ fun _ _ => b _

lemma jasmine_window (f : ℕ → ℝ) (Y : ℝ) (r t : ℕ) (X : ℝ) :
    jasmineBand f Y r t X = (∑ j ∈ range t, shoalWindow f Y (r+j) X)/t := by
  unfold jasmineBand jasmineRead shoalWindow shoalBand
  simp_rw [div_right_comm (b:=(t:ℝ)),sum_div]
  rw [sum_comm]

lemma jasmine_bound (b : ∀ i, |f i| ≤ 1) (u : 0 ≤ Y) (v : Y ≤ shoreWidth)
    (r t : ℕ) (X : ℝ) : |jasmineBand f Y r t X| ≤ 2 := by
  rw [jasmine_window]
  exact jasmine_average (by norm_num) _ fun _ _ => shoal_bound b u v _ _

end CollatzConjecture.Ceiling.AveragedEndpointTransfer

namespace CollatzConjecture.Ceiling.AveragedEndpointTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstHitGaussian CentralParityBit EndpointVariation UnrestrictedDateAgreement
open PhaseVariation (forward_gap)
open RelativeOctaveMean (windAlong wind_take)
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

lemma jasmine_trit (e : 0 < ε) :
    ∃ A : ℕ, ∀ r ≥ A, ∀ X : ℝ, A ≤ X → ∀ Y : ℝ, 0 ≤ Y → Y ≤ shoreWidth →
    ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) → |shoalWindow f Y r (X+shoreWidth)-shoalWindow f Y r X| ≤ ε := by
  obtain ⟨D,C,d,c,a⟩ := shoal_step
  obtain ⟨k,w,h⟩ := ((eventually_ge_atTop D).and (bight_rate e (4+2*C))).exists
  have v : 0 < k := by omega
  refine ⟨6*k,?_⟩
  intro r t X p Y i j f b
  rw [Nat.cast_mul,Nat.cast_ofNat] at p
  apply le_trans _ h
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact shoal_smooth a c.le b i j w (by omega) p v

lemma jasmine_rule (e : 0 < ε) :
    ∃ A : ℕ, ∀ r ≥ A, ∀ X : ℝ, A ≤ X → ∀ Y : ℝ, 0 ≤ Y → Y ≤ shoreWidth →
    ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) → |shoalWindow f Y (r+1) X-shoalWindow f Y r (X-harborLeft)| ≤ ε := by
  obtain ⟨D,C,d,c,a⟩ := shoal_step
  have l : Tendsto (fun k : ℕ => C/(k:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  obtain ⟨k,w,h⟩ := ((eventually_ge_atTop D).and
    (l.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))).exists
  obtain ⟨B,z⟩ := jasmine_trit e
  refine ⟨5*k+B+1,?_⟩
  intro r t X p Y i j f b
  push_cast at p
  have u := z r (by omega) (X-harborLeft) (by linarith only [p,shore_const.2.1,Nat.cast_nonneg (α:=ℝ) k]) Y i j f b
  rw [show X-harborLeft+shoreWidth=X+harborRight by
    linarith only [shore_const.2.2.2.2.2.2.1]] at u
  have v := a k r w (by omega) X Y (by linarith only [p,Nat.cast_nonneg (α:=ℝ) B]) i j f b
  rw [abs_le] at u v ⊢
  constructor <;> linarith only [v.1,v.2,u.1,u.2,h]

end CollatzConjecture.Ceiling.AveragedEndpointTransfer

namespace CollatzConjecture.Ceiling.AveragedEndpointTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstHitGaussian CentralParityBit EndpointVariation UnrestrictedDateAgreement
open PhaseVariation (forward_gap)
open RelativeOctaveMean (windAlong wind_take)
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

lemma jasmine_diff (f : ℕ → ℝ) (Y : ℝ) (r t : ℕ) (X Z : ℝ) :
    jasmineBand f Y r t (X+Z)-jasmineBand f Y r t X =
      (∑ j ∈ range t, (shoalWindow f Y (r+j) (X+Z)-shoalWindow f Y (r+j) X))/t := by
  rw [jasmine_window,jasmine_window,← sub_div,sum_sub_distrib]

lemma jasmine_small (b : ∀ i, |f i| ≤ 1) (e : 0 < ε) (p : 1/ε ≤ X)
    (u : 0 ≤ Z) (v : Z ≤ Real.log (1+ε)) (r t : ℕ) (l : 0 ≤ Y) :
    |jasmineBand f Y r t (X+Z)-jasmineBand f Y r t X| ≤ 4*ε := by
  rw [jasmine_diff]
  exact jasmine_average (by positivity) _ fun _ _ => bight_small b e p u v _ l

lemma jasmine_three (e : 0 < ε) :
    ∃ A : ℕ, ∀ r ≥ A, ∀ X : ℝ, A ≤ X → ∀ t : ℕ, ∀ Y : ℝ, 0 ≤ Y → Y ≤ shoreWidth →
    ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) → |jasmineBand f Y r t (X+shoreWidth)-jasmineBand f Y r t X| ≤ ε := by
  obtain ⟨A,h⟩ := jasmine_trit e
  refine ⟨A,?_⟩
  intro r p X q t Y u v f b
  rw [jasmine_diff]
  exact jasmine_average e.le _ fun j _ => h (r+j) (by omega) _ q Y u v f b

lemma jasmine_date (b : ∀ i, |f i| ≤ 1) (u : 0 ≤ Y) (v : Y ≤ shoreWidth)
    (r t : ℕ) (X : ℝ) :
    |jasmineBand f Y (r+1) t X-jasmineBand f Y r t X| ≤ 4/t := by
  rw [jasmine_window,jasmine_window,← sub_div,← sum_sub_distrib,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) t)]
  simp_rw [show ∀ j, r+1+j=r+(j+1) by intro j;omega]
  rw [sum_range_sub (fun j => shoalWindow f Y (r+j) X)]
  exact div_le_div_of_nonneg_right ((abs_sub ..).trans
    ((add_le_add (shoal_bound b u v _ _) (shoal_bound b u v _ _)).trans (by norm_num)))
    (Nat.cast_nonneg _)

end CollatzConjecture.Ceiling.AveragedEndpointTransfer

namespace CollatzConjecture.Ceiling.AveragedEndpointTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstHitGaussian CentralParityBit EndpointVariation UnrestrictedDateAgreement
open PhaseVariation (forward_gap)
open RelativeOctaveMean (windAlong wind_take)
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

lemma jasmine_two (e : 0 < ε) :
    ∃ A : ℕ, ∀ r ≥ A, ∀ X : ℝ, A ≤ X → ∀ t ≥ A, ∀ Y : ℝ, 0 ≤ Y → Y ≤ shoreWidth →
    ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) → |jasmineBand f Y r t (X-harborLeft)-jasmineBand f Y r t X| ≤ ε := by
  obtain ⟨A,h⟩ := jasmine_rule (half_pos e)
  obtain ⟨B,v⟩ := exists_nat_gt (4/(ε/2))
  refine ⟨max A B,?_⟩
  intro r p X q t m Y u l f b
  rw [Nat.cast_max,max_le_iff] at q
  have g : |jasmineBand f Y (r+1) t X-jasmineBand f Y r t (X-harborLeft)| ≤ ε/2 := by
    rw [jasmine_window,jasmine_window,← sub_div,← sum_sub_distrib]
    apply jasmine_average (half_pos e).le
    intro j _
    rw [show r+1+j = r+j+1 by omega]
    exact h _ (by omega) _ q.1 _ u l f b
  have w := (div_lt_iff₀ (half_pos e)).mp (v.trans_le
    (by exact_mod_cast (show B ≤ t by omega) : (B:ℝ) ≤ t))
  have z : 0 < (t:ℝ) := by
    by_contra! a;linarith only [w,mul_nonpos_of_nonpos_of_nonneg a (half_pos e).le]
  have y := (jasmine_date b u l r t X).trans ((div_le_iff₀ z).mpr (show 4 ≤ (ε/2)*t by linarith only [w]))
  rw [abs_le] at g y ⊢
  constructor <;> linarith only [g,y]

lemma jasmine_width : 0 < shoreWidth :=
  Real.log_pos (by norm_num : (1:ℝ)<3)

end CollatzConjecture.Ceiling.AveragedEndpointTransfer

namespace CollatzConjecture.Ceiling.AveragedEndpointTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstHitGaussian CentralParityBit EndpointVariation UnrestrictedDateAgreement
open PhaseVariation (forward_gap)
open RelativeOctaveMean (windAlong wind_take)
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

/-- No prescribed relation between the date, the number of dates,
and the logarithm of the starting scale. -/
structure JasmineRow where
  start : ℕ → ℕ
  width : ℕ → ℕ
  base : ℕ → ℝ
  startLarge : Tendsto start windAlong atTop
  widthLarge : Tendsto width windAlong atTop
  baseLarge : Tendsto base windAlong atTop

noncomputable def jasmineAt (R : JasmineRow) (F₂ : ℕ → ℕ → ℝ) (Y Z : ℝ) (i : ℕ) :=
  jasmineBand (F₂ i) Y (R.start i) (R.width i) (R.base i + Z)

def JasmineLimits (R : JasmineRow) (F₂ : ℕ → ℕ → ℝ) (Y : ℝ) (G₁ : ℝ → ℝ) :=
  ∀ Z : ℝ, Tendsto (jasmineAt R F₂ Y Z) windAlong (𝓝 (G₁ Z))

variable {F₂ : ℕ → ℕ → ℝ}
variable {R : JasmineRow} {G₁ : ℝ → ℝ}

lemma jasmine_large (R : JasmineRow) (A : ℕ) (Z : ℝ) :
    ∀ᶠ i in windAlong, A ≤ R.start i ∧ A ≤ R.width i ∧ A ≤ R.base i+Z := by
  filter_upwards [R.startLarge.eventually (eventually_ge_atTop A),
    R.widthLarge.eventually (eventually_ge_atTop A),
    R.baseLarge.eventually (eventually_ge_atTop ((A:ℝ)-Z))] with i l r h
  exact ⟨l,r,by linarith only [h]⟩

lemma jasmine_limits (R : JasmineRow) (b : ∀ i j, |F₂ i j| ≤ 1) (u : 0 ≤ Y) (v : Y ≤ shoreWidth) :
    ∃ G₁, JasmineLimits R F₂ Y G₁ := by
  have g (Z : ℝ) := wind_take (f:=jasmineAt R F₂ Y Z) (C:=2)
    (Eventually.of_forall fun i => jasmine_bound (b i) u v _ _ _)
  choose H _ h using g
  exact ⟨H,h⟩

lemma jasmine_tiny (b : ∀ i j, |F₂ i j| ≤ 1) (u : 0 ≤ Y) (h : JasmineLimits R F₂ Y G₁)
    (e : 0 < ε) (p : 0 ≤ W) (q : W ≤ Real.log (1+ε)) (Z : ℝ) :
    |G₁ (Z+W)-G₁ Z| ≤ 4*ε := by
  apply le_of_tendsto (((h (Z+W)).sub (h Z)).abs)
  filter_upwards [R.baseLarge.eventually (eventually_ge_atTop (1/ε-Z))] with i d
  simp only [jasmineAt,← add_assoc]
  exact jasmine_small (b i) e (by linarith only [d]) p q _ _ u

end CollatzConjecture.Ceiling.AveragedEndpointTransfer

namespace CollatzConjecture.Ceiling.AveragedEndpointTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstHitGaussian CentralParityBit EndpointVariation UnrestrictedDateAgreement
open PhaseVariation (forward_gap)
open RelativeOctaveMean (windAlong wind_take)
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

variable {F₂ : ℕ → ℕ → ℝ}
variable {R : JasmineRow} {G₁ : ℝ → ℝ}

lemma jasmine_equal (h : ∀ ε : ℝ, 0 < ε → |X-Y| ≤ ε) : X = Y := by
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  exact le_antisymm (le_of_forall_pos_le_add fun ε e => by rw [zero_add];exact h _ e)
    (abs_nonneg _)

lemma jasmine_periods (b : ∀ i j, |F₂ i j| ≤ 1) (u : 0 ≤ Y) (v : Y ≤ shoreWidth)
    (h : JasmineLimits R F₂ Y G₁) :
    Function.Periodic G₁ shoreWidth ∧ Function.Periodic G₁ (-harborLeft) := by
  constructor
  · intro Z
    apply jasmine_equal
    intro ε e
    obtain ⟨A,g⟩ := jasmine_three e
    apply le_of_tendsto (((h (Z+shoreWidth)).sub (h Z)).abs)
    filter_upwards [jasmine_large R A Z] with i t
    simp only [jasmineAt,← add_assoc]
    exact g _ t.1 _ t.2.2 _ _ u v _ (b i)
  intro Z
  apply jasmine_equal
  intro ε e
  obtain ⟨A,g⟩ := jasmine_two e
  apply le_of_tendsto (((h (Z+ -harborLeft)).sub (h Z)).abs)
  filter_upwards [jasmine_large R A Z] with i t
  simp only [jasmineAt,← add_assoc]
  rw [← sub_eq_add_neg (R.base i + Z) harborLeft]
  exact g _ t.1 _ t.2.2 _ t.2.1 _ u v _ (b i)

lemma jasmine_seed (a : Function.Periodic G₁ shoreWidth)
    (b : Function.Periodic G₁ (-harborLeft)) (e : 0 < ε) :
    ∃ Z : ℝ, 0 < Z ∧ Z < ε ∧ Function.Periodic G₁ Z := by
  obtain ⟨i,j,_,v,w⟩ := forward_gap e
  refine ⟨_,v,w,fun X => ?_⟩
  rw [show X+(j*Real.log 3-i*Real.log 2) =
    X+j*shoreWidth+i*(-harborLeft) by unfold shoreWidth harborLeft;ring]
  rw [b.nat_mul i,a.nat_mul j]

end CollatzConjecture.Ceiling.AveragedEndpointTransfer

namespace CollatzConjecture.Ceiling.AveragedEndpointTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstHitGaussian CentralParityBit EndpointVariation UnrestrictedDateAgreement
open PhaseVariation (forward_gap)
open RelativeOctaveMean (windAlong wind_take)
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

variable {F₂ : ℕ → ℕ → ℝ}
variable {R : JasmineRow} {G₁ : ℝ → ℝ}

lemma jasmine_rise (b : ∀ i j, |F₂ i j| ≤ 1) (u : 0 ≤ Y) (v : Y ≤ shoreWidth)
    (h : JasmineLimits R F₂ Y G₁) (q : 0 ≤ W) (X : ℝ) : G₁ (X+W) = G₁ X := by
  obtain ⟨a,c⟩ := jasmine_periods b u v h
  apply jasmine_equal
  intro ε e
  have g : 0 < ε/4 := by positivity
  obtain ⟨Z,l,m,s⟩ := jasmine_seed a c
    (Real.log_pos (by linarith only [g] : 1 < 1+ε/4))
  let j := ⌊W/Z⌋₊
  let D := (j:ℝ)*Z
  have d : D ≤ W := (le_div_iff₀ l).mp (Nat.floor_le (by positivity))
  have p : W-D ≤ Real.log (1+ε/4) := by
    have r := (div_lt_iff₀ l).mp (Nat.lt_floor_add_one (W/Z))
    unfold D j
    linarith only [m,r]
  have z := jasmine_tiny b u h g (sub_nonneg.mpr d) p (X+D)
  rw [show X+D+(W-D)=X+W by ring,show G₁ (X+D) = G₁ X from s.nat_mul j X] at z
  exact z.trans_eq (by ring)

lemma jasmine_flat (b : ∀ i j, |F₂ i j| ≤ 1) (u : 0 ≤ Y) (v : Y ≤ shoreWidth)
    (h : JasmineLimits R F₂ Y G₁) (X : ℝ) : G₁ X = G₁ 0 := by
  rcases le_total 0 X with p|p
  · simpa only [zero_add] using jasmine_rise b u v h p 0
  simpa only [add_neg_cancel] using (jasmine_rise b u v h (neg_nonneg.mpr p) X).symm

lemma jasmine_common (R : JasmineRow) (b : ∀ i j, |F₂ i j| ≤ 1) (u : 0 ≤ Y) (v : Y ≤ shoreWidth) :
    ∃ B, |B| ≤ 2 ∧ ∀ Z : ℝ, Tendsto (jasmineAt R F₂ Y Z) windAlong (𝓝 B) := by
  obtain ⟨G,h⟩ := jasmine_limits R b u v
  refine ⟨G 0,le_of_tendsto' (h 0).abs (fun i => jasmine_bound (b i) u v _ _ _),?_⟩
  intro Z
  rw [← jasmine_flat b u v h Z]
  exact h Z

end CollatzConjecture.Ceiling.AveragedEndpointTransfer

namespace CollatzConjecture.Ceiling.AveragedEndpointTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstHitGaussian CentralParityBit EndpointVariation UnrestrictedDateAgreement
open PhaseVariation (forward_gap)
open RelativeOctaveMean (windAlong wind_take)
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

variable {F₂ : ℕ → ℕ → ℝ}
variable {R : JasmineRow} {G₁ : ℝ → ℝ}

lemma jasmine_join (f : ℕ → ℝ) (r t : ℕ) (X : ℝ) (u : 0 ≤ Y) (v : 0 ≤ Z) :
    jasmineBand f (Y+Z) r t X = jasmineBand f Y r t X +
      jasmineBand f Z r t (X+Y) := by
  unfold jasmineBand shoalBand
  rw [← add_assoc,← sum_Ico_consecutive _
    (shoal_le (by linarith only [u] : X ≤ X+Y))
    (shoal_le (by linarith only [v] : X+Y ≤ X+Y+Z))]

lemma jasmine_tiles (u : 0 ≤ Y)
    (h : ∀ Z : ℝ, Tendsto (jasmineAt R F₂ Y Z) windAlong (𝓝 B)) (n : ℕ) :
    Tendsto (jasmineAt R F₂ (n*Y) 0) windAlong (𝓝 (n*B)) := by
  induction n with
  | zero =>
    have e : jasmineAt R F₂ 0 0 = fun _ => 0 := by
      funext i
      simp only [jasmineAt,jasmineBand,shoalBand,add_zero,Ico_self,sum_empty]
    rw [Nat.cast_zero,zero_mul,zero_mul,e]
    exact tendsto_const_nhds
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
    refine (ih.add (h (n*Y))).congr' (Eventually.of_forall fun i => ?_)
    simp only [jasmineAt,add_zero]
    exact (jasmine_join _ _ _ _ (by positivity) u).symm

lemma jasmine_tile (b : ∀ i j, |F₂ i j| ≤ 1) (p : 0 < n)
    (h : Tendsto (jasmineAt R F₂ shoreWidth 0) windAlong (𝓝 B)) :
    ∀ Z : ℝ, Tendsto (jasmineAt R F₂ (shoreWidth/n) Z) windAlong (𝓝 (B/n)) := by
  have g : 0 < shoreWidth := jasmine_width
  have v : shoreWidth/n ≤ shoreWidth :=
    div_le_self g.le (by exact_mod_cast p)
  obtain ⟨y,_,l⟩ := jasmine_common R b (by positivity) v
  have w := jasmine_tiles (by positivity) l n
  rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at w
  have e := tendsto_nhds_unique h w
  rw [e,mul_div_cancel_left₀ _ (by positivity)]
  exact l

end CollatzConjecture.Ceiling.AveragedEndpointTransfer

namespace CollatzConjecture.Ceiling.AveragedEndpointTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstHitGaussian CentralParityBit EndpointVariation UnrestrictedDateAgreement
open PhaseVariation (forward_gap)
open RelativeOctaveMean (windAlong wind_take)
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

/-- Strict upper endpoint. Normalising by exp X keeps the inverse
change of scale exact without any rounding inside the recurrence. -/
noncomputable def jasminePlain (f : ℕ → ℝ) (r t : ℕ) (X : ℝ) :=
  (∑ x ∈ Ico 1 (strandCut X), jasmineRead f r t x)/Real.exp X

lemma jasmine_plain_bound (b : ∀ i, |f i| ≤ 1) (r t : ℕ) (X : ℝ) :
    |jasminePlain f r t X| ≤ 1 := by
  have g : 1 ≤ strandCut X := strand_cut_pos X
  rw [jasminePlain,abs_div,abs_of_pos (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _),one_mul]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (fun x _ => jasmine_read b r t x)).trans ?_)
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,Nat.cast_sub g,Nat.cast_one]
  linarith only [(strand_ceil X).2]

lemma jasmine_coin (b : |C| ≤ 1) (p : 0 < X)
    (u : X ≤ Z) (v : Z ≤ X*Y) :
    |C/(X*Y)-C/Z| ≤ (1-Y⁻¹)/X := by
  have z : 0 < Z := p.trans_le u
  have h : (X*Y)⁻¹ ≤ Z⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le z v
  rw [div_eq_mul_inv C,div_eq_mul_inv C,← mul_sub,abs_mul,
    abs_of_nonpos (sub_nonpos.mpr h)]
  have l := one_div_le_one_div_of_le p u
  have w := one_div_le_one_div_of_le z v
  simp only [one_div] at l w
  refine (mul_le_of_le_one_left (by linarith only [w] : 0 ≤ -((X*Y)⁻¹-Z⁻¹)) b).trans ?_
  rw [mul_inv,div_eq_mul_inv]
  linarith only [l]

end CollatzConjecture.Ceiling.AveragedEndpointTransfer

namespace CollatzConjecture.Ceiling.AveragedEndpointTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstHitGaussian CentralParityBit EndpointVariation UnrestrictedDateAgreement
open PhaseVariation (forward_gap)
open RelativeOctaveMean (windAlong wind_take)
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

lemma jasmine_price (b : ∀ i, |f i| ≤ 1) (r t : ℕ) (X : ℝ) (u : 0 ≤ Y) :
    |jasminePlain f r t (X+Y) - (Real.exp Y)⁻¹*jasminePlain f r t X -
      jasmineBand f Y r t X| ≤ (1-(Real.exp Y)⁻¹)*(Real.exp Y-1+(Real.exp X)⁻¹) := by
  let L := strandCut X
  let M := strandCut (X+Y)
  have p := Real.exp_pos X
  have q := Real.exp_pos Y
  have d : 0 ≤ 1-(Real.exp Y)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (Real.one_le_exp_iff.mpr u))
  have g : 1 ≤ L := strand_cut_pos X
  have h : L ≤ M := shoal_le (by linarith only [u])
  have z : ((M-L:ℕ):ℝ) ≤ Real.exp X*Real.exp Y-Real.exp X+1 := by
    have e := (strand_ceil (X+Y)).2
    rw [Real.exp_add] at e
    rw [Nat.cast_sub h]
    unfold M L
    linarith only [e,(strand_ceil X).1]
  rw [jasminePlain,jasminePlain,Real.exp_add,jasmineBand,shoalBand]
  have e (U : ℝ) : (Real.exp Y)⁻¹*(U/Real.exp X) = U/(Real.exp X*Real.exp Y) := by
    rw [mul_comm,← div_eq_mul_inv,div_div]
  rw [e,← sub_div,← sum_Ico_consecutive _ g h,add_sub_cancel_left,
    sum_div,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (g:=fun _ => (1-(Real.exp Y)⁻¹)/Real.exp X) fun i m => ?_).trans ?_)
  · obtain ⟨l,w⟩ := mem_Ico.mp m
    have a := (strand_ceil X).1.trans (Nat.cast_le.mpr l)
    have c := (Nat.lt_ceil.mp w).le
    rw [Real.exp_add] at c
    exact jasmine_coin (jasmine_read b r t i) p a c
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right z (div_nonneg d p.le)).trans_eq ?_
  field_simp

end CollatzConjecture.Ceiling.AveragedEndpointTransfer

namespace CollatzConjecture.Ceiling.AveragedEndpointTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstHitGaussian CentralParityBit EndpointVariation UnrestrictedDateAgreement
open PhaseVariation (forward_gap)
open RelativeOctaveMean (windAlong wind_take)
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

variable {F₂ : ℕ → ℕ → ℝ}
variable {R : JasmineRow} {G₁ : ℝ → ℝ}

noncomputable def jasmineValue (R : JasmineRow) (F₂ : ℕ → ℕ → ℝ) (Z : ℝ) (i : ℕ) :=
  jasminePlain (F₂ i) (R.start i) (R.width i) (R.base i+Z)

def JasmineValues (R : JasmineRow) (F₂ : ℕ → ℕ → ℝ) (G₁ : ℝ → ℝ) :=
  ∀ Z : ℝ, Tendsto (jasmineValue R F₂ Z) windAlong (𝓝 (G₁ Z))

lemma jasmine_values (R : JasmineRow) (b : ∀ i j, |F₂ i j| ≤ 1) :
    ∃ G₁, (∀ Z, |G₁ Z| ≤ 1) ∧ JasmineValues R F₂ G₁ := by
  have g (Z : ℝ) := wind_take (f:=jasmineValue R F₂ Z) (C:=1)
    (Eventually.of_forall fun i => jasmine_plain_bound (b i) _ _ _)
  choose H p h using g
  exact ⟨H,p,h⟩

lemma jasmine_round (R : JasmineRow) (X : ℝ) :
    Tendsto (fun i => (Real.exp (R.base i + X))⁻¹) windAlong (𝓝 0) := by
  have h : Tendsto (fun i => R.base i+X) windAlong atTop := by
    refine tendsto_atTop.2 fun Z => ?_
    filter_upwards [R.baseLarge.eventually (eventually_ge_atTop (Z-X))] with i l
    exact sub_le_iff_le_add.mp l
  exact (Real.tendsto_exp_atTop.comp h).inv_tendsto_atTop

lemma jasmine_compare (b : ∀ i j, |F₂ i j| ≤ 1) (u : 0 ≤ Y) (v : JasmineValues R F₂ G₁)
    (h : ∀ Z : ℝ, Tendsto (jasmineAt R F₂ Y Z) windAlong (𝓝 B)) (X : ℝ) :
    |G₁ (X+Y) - (Real.exp Y)⁻¹*G₁ X - B| ≤
      (1-(Real.exp Y)⁻¹)*(Real.exp Y-1) := by
  have p := ((jasmine_round R X).const_add (Real.exp Y-1)).const_mul (1-(Real.exp Y)⁻¹)
  rw [add_zero] at p
  apply le_of_tendsto_of_tendsto
    ((((v (X+Y)).sub ((v X).const_mul (Real.exp Y)⁻¹)).sub (h X)).abs) p
  apply Eventually.of_forall
  intro i
  simp only [jasmineValue,jasmineAt,← add_assoc]
  exact jasmine_price (b i) _ _ _ u

end CollatzConjecture.Ceiling.AveragedEndpointTransfer

namespace CollatzConjecture.Ceiling.AveragedEndpointTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstHitGaussian CentralParityBit EndpointVariation UnrestrictedDateAgreement
open PhaseVariation (forward_gap)
open RelativeOctaveMean (windAlong wind_take)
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

variable {G₁ : ℝ → ℝ}

lemma jasmine_contract (p : 0 ≤ α) (q : α < 1)
    (b : ∀ X, |G₁ X| ≤ 1)
    (l : ∀ X, |G₁ (X+Y) - α*G₁ X - B| ≤ C) (Z : ℝ) :
    |(1-α)*G₁ Z-B| ≤ C := by
  let H (X : ℝ) := |(1-α)*G₁ X-B|
  let M := sSup (Set.range H)
  have w : 0 < 1-α := sub_pos.mpr q
  have t : BddAbove (Set.range H) := by
    refine ⟨(1-α)+|B|,?_⟩
    rintro _ ⟨X,rfl⟩
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_of_pos w]
    exact add_le_add_left (mul_le_of_le_one_right w.le (b X)) _
  have g (X : ℝ) : H X ≤ M := le_csSup t (Set.mem_range_self X)
  have d : M ≤ α*M+(1-α)*C := by
    apply csSup_le (Set.range_nonempty H)
    rintro _ ⟨X,rfl⟩
    let V := X-Y
    have e : V+Y=X := sub_add_cancel _ _
    have m := l V
    rw [e] at m
    unfold H
    rw [show (1-α)*G₁ X-B = α*((1-α)*G₁ V-B)+(1-α)*(G₁ X-α*G₁ V-B) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg p,abs_of_pos w]
    exact add_le_add (mul_le_mul_of_nonneg_left (g V) p) (mul_le_mul_of_nonneg_left m w.le)
  exact (g Z).trans (le_of_mul_le_mul_left (by linarith only [d] : (1-α)*M ≤ (1-α)*C) w)

end CollatzConjecture.Ceiling.AveragedEndpointTransfer

namespace CollatzConjecture.Ceiling.AveragedEndpointTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstHitGaussian CentralParityBit EndpointVariation UnrestrictedDateAgreement
open PhaseVariation (forward_gap)
open RelativeOctaveMean (windAlong wind_take)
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

lemma jasmine_exp (u : 0 < Y) :
    0 < 1-(Real.exp Y)⁻¹ ∧ 1-(Real.exp Y)⁻¹ ≤ Y ∧
      Y ≤ Real.exp Y*(1-(Real.exp Y)⁻¹) := by
  have p := Real.exp_pos Y
  have h := Real.add_one_le_exp (-Y)
  rw [Real.exp_neg] at h
  refine ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr u)),
    by linarith only [h],?_⟩
  rw [mul_sub,mul_one,mul_inv_cancel₀ p.ne']
  linarith only [Real.add_one_le_exp Y]

lemma jasmine_algebra (u : 0 < Y) (b : |C| ≤ 1)
    (h : |(1-(Real.exp Y)⁻¹)*C - Y*B| ≤ (1-(Real.exp Y)⁻¹)*(Real.exp Y-1)) :
    |C-B| ≤ 2*(Real.exp Y-1) := by
  let d := 1-(Real.exp Y)⁻¹
  obtain ⟨p,q,z⟩ := jasmine_exp u
  have w : 0 ≤ Y-d := sub_nonneg.mpr q
  have g : Y-d ≤ d*(Real.exp Y-1) := by unfold d;linarith only [z]
  have r : d*(Real.exp Y-1) ≤ Y*(Real.exp Y-1) :=
    mul_le_mul_of_nonneg_right q (sub_nonneg.mpr (Real.one_lt_exp_iff.mpr u).le)
  apply le_of_mul_le_mul_left _ u
  rw [← abs_of_pos u,← abs_mul,abs_of_pos u,
    show Y*(C-B) = (Y-d)*C+(d*C-Y*B) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg w]
  have v := (mul_le_of_le_one_right w b).trans (g.trans r)
  have f : |d*C-Y*B| ≤ Y*(Real.exp Y-1) := h.trans r
  linarith only [v,f]

end CollatzConjecture.Ceiling.AveragedEndpointTransfer

namespace CollatzConjecture.Ceiling.AveragedEndpointTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstHitGaussian CentralParityBit EndpointVariation UnrestrictedDateAgreement
open PhaseVariation (forward_gap)
open RelativeOctaveMean (windAlong wind_take)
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

variable {F₂ : ℕ → ℕ → ℝ}
variable {R : JasmineRow} {G₁ : ℝ → ℝ}

lemma jasmine_identity (b : ∀ i j, |F₂ i j| ≤ 1) (d : ∀ Z, |G₁ Z| ≤ 1)
    (v : JasmineValues R F₂ G₁) (h : Tendsto (jasmineAt R F₂ shoreWidth 0) windAlong (𝓝 B))
    (Z : ℝ) : G₁ Z = B/shoreWidth := by
  apply jasmine_equal
  intro ε e
  have y : Tendsto (fun n : ℕ => shoreWidth/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have s := ((y.rexp.sub_const 1).const_mul 2)
  rw [Real.exp_zero,sub_self,mul_zero] at s
  obtain ⟨n,p,g⟩ := ((eventually_gt_atTop 0).and
    (s.eventually (gt_mem_nhds e))).exists
  have w := jasmine_width
  let L := shoreWidth/n
  have u : 0 < L := by unfold L; positivity
  have a := jasmine_compare b u.le v (jasmine_tile b p h)
  have f₁ := jasmine_contract (by positivity)
    (inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr u)) d a Z
  have z : B/n=L*(B/shoreWidth) := by unfold L;field_simp
  rw [z] at f₁
  exact (jasmine_algebra u (d _) f₁).trans (le_of_lt g)

theorem jasmine_agree (R : JasmineRow) (b : ∀ i j, |F₂ i j| ≤ 1) :
    Tendsto (fun i => jasmineValue R F₂ 0 i - jasmineAt R F₂ shoreWidth 0 i/shoreWidth)
      windAlong (𝓝 0) := by
  obtain ⟨B,_,h⟩ := jasmine_common R b jasmine_width.le le_rfl
  obtain ⟨G,d,v⟩ := jasmine_values R b
  have w := (v 0).sub ((h 0).div_const shoreWidth)
  rw [jasmine_identity b d v (h 0),sub_self] at w
  exact w

end CollatzConjecture.Ceiling.AveragedEndpointTransfer

namespace CollatzConjecture.Ceiling.AveragedEndpointTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstHitGaussian CentralParityBit EndpointVariation UnrestrictedDateAgreement
open PhaseVariation (forward_gap)
open RelativeOctaveMean (windAlong wind_take)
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

/-- Uniform over all bounded endpoint tests, including moving tests.
The three sizes can tend to infinity at completely unrelated speeds. -/
theorem jasmine_uniform (e : 0 < ε) :
    ∃ A : ℕ, ∀ r ≥ A, ∀ t ≥ A, ∀ X : ℝ, A ≤ X →
      ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) → |jasminePlain f r t X - jasmineBand f shoreWidth r t X/shoreWidth| < ε := by
  by_contra! h
  choose r u t v X a f b z using h
  let R : JasmineRow := {
    start := r
    width := t
    base := X
    startLarge := (tendsto_atTop_mono u tendsto_id).mono_left (Ultrafilter.of_le _)
    widthLarge := (tendsto_atTop_mono v tendsto_id).mono_left (Ultrafilter.of_le _)
    baseLarge := (tendsto_atTop_mono a tendsto_natCast_atTop_atTop).mono_left
      (Ultrafilter.of_le _) }
  obtain ⟨i,l⟩ := (Metric.tendsto_nhds.mp (jasmine_agree R b) ε e).exists
  rw [Real.dist_eq,sub_zero] at l
  simp only [jasmineValue,jasmineAt,add_zero] at l
  exact (z i).not_gt l

theorem jasmine_transfer {start width : ℕ → ℕ} {base : ℕ → ℝ}
    {F₂ : ℕ → ℕ → ℝ} (b : ∀ i x, |F₂ i x| ≤ 1) (u : Tendsto start atTop atTop)
    (v : Tendsto width atTop atTop) (w : Tendsto base atTop atTop) :
    Tendsto (fun i => jasminePlain (F₂ i) (start i) (width i) (base i) -
      jasmineBand (F₂ i) shoreWidth (start i) (width i) (base i)/shoreWidth) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨A,h⟩ := jasmine_uniform e
  filter_upwards [u.eventually (eventually_ge_atTop A),v.eventually (eventually_ge_atTop A),
    w.eventually (eventually_ge_atTop (A:ℝ))] with i p q s
  rw [Real.dist_eq,sub_zero]
  exact h _ p _ q _ s _ (b i)

end CollatzConjecture.Ceiling.AveragedEndpointTransfer

namespace CollatzConjecture.Ceiling.AveragedEndpointTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstHitGaussian CentralParityBit EndpointVariation UnrestrictedDateAgreement
open PhaseVariation (forward_gap)
open RelativeOctaveMean (windAlong wind_take)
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

lemma jasmine_span (v : ShoalVariation D C) (d : 2 ≤ D) (p : D ≤ k) (q : 2*k ≤ r)
    (w : 7*k ≤ X) (b : ∀ i, |f i| ≤ 1) (j : ℕ) :
    |shoalMass f (r+j) X - shoalMass f r X| ≤ j * (C/Real.sqrt k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have u : 0 < k := by omega
    have t : |shoalMass f (r+j+1) X-shoalMass f (r+j) X| ≤ C/Real.sqrt k := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact v k _ p (by omega) _ w f b
    rw [← Nat.add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm ((j:ℝ)*(C/Real.sqrt k))]
    exact (abs_sub_le _ _ _).trans (add_le_add t ih)

lemma jasmine_freeze (v : ShoalVariation D C) (d : 2 ≤ D) (c : 0 < C)
    (p : D ≤ k) (q : 2*k ≤ r) (w : 7*k ≤ X) (b : ∀ i, |f i| ≤ 1) (a : 0 < t) :
    |jasmineBand f shoreWidth r t X - shoalMass f r X| ≤ (t:ℝ)*(C/Real.sqrt k) := by
  have g : (t:ℝ) ≠ 0 := by positivity
  have j : (∑ _i ∈ range t, shoalMass f r X)/(t:ℝ) = shoalMass f r X := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ g]
  rw [jasmine_window,← j,← sub_div,← sum_sub_distrib]
  apply jasmine_average (by positivity)
  intro i l
  exact (jasmine_span v d p q w b i).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast l.le) (by positivity))

end CollatzConjecture.Ceiling.AveragedEndpointTransfer

namespace CollatzConjecture.Ceiling.AveragedEndpointTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstHitGaussian CentralParityBit EndpointVariation UnrestrictedDateAgreement
open PhaseVariation (forward_gap)
open RelativeOctaveMean (windAlong wind_take)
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

/-- For short but growing windows, a single harmonic date suffices.
The endpoint test can depend on the whole row. -/
theorem jasmine_single {start width depth : ℕ → ℕ} {base : ℕ → ℝ}
    (u : Tendsto start atTop atTop) (v : Tendsto width atTop atTop)
    (w : Tendsto base atTop atTop) (l : Tendsto depth atTop atTop)
    (z : ∀ᶠ i in atTop, 2*depth i ≤ start i ∧ 7*depth i ≤ base i)
    (h : Tendsto (fun i => (width i:ℝ)/Real.sqrt (depth i)) atTop (𝓝 0)) (e : 0 < ε) :
    ∀ᶠ i in atTop, ∀ f : ℕ → ℝ, (∀ x, |f x| ≤ 1) →
      |jasminePlain f (start i) (width i) (base i) -
       shoalMass f (start i) (base i)/shoreWidth| < ε := by
  obtain ⟨A,a⟩ := jasmine_uniform (half_pos e)
  obtain ⟨D,C,d,c,g⟩ := shoal_variation
  have t := (h.mul_const C).div_const shoreWidth
  rw [zero_mul,zero_div] at t
  filter_upwards [u.eventually (eventually_ge_atTop A),v.eventually (eventually_ge_atTop A),
    w.eventually (eventually_ge_atTop (A:ℝ)),l.eventually (eventually_ge_atTop D),z,
    v.eventually (eventually_gt_atTop 0),t.eventually (gt_mem_nhds (half_pos e))]
    with i p q s j k n m
  intro f b
  have r := jasmine_freeze g d c j k.1 k.2 b n
  refine (abs_sub_le _ _ _).trans_lt ((add_lt_add (a _ p _ q _ s f b) ?_).trans_eq (add_halves ε))
  rw [← sub_div,abs_div,abs_of_pos jasmine_width]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right r jasmine_width.le)
  change (width i:ℝ)/Real.sqrt (depth i)*C/shoreWidth < ε/2 at m
  convert! m using 1
  ring

end CollatzConjecture.Ceiling.AveragedEndpointTransfer
