import Collatz.Community.Ledger.RareOctaveFlux
import Collatz.Community.Ledger.PhaseVariation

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
# Relative precision for rare stable events on every wide dyadic octave

Build on RareOctaveFlux, in particular the signed estimate using
Sven Ullrich's mask, the project density results and the endpoint
comparisons. For any fixed a>=0, write p=rho+t^(-a). Let 0<=f<=1
satisfy f(T x)=f(x) above H (inclusive) with natural mean rho.
Take j>=5t and 2^(2t) H <= 2^j.

* wind_octave. The unweighted average on [2^j,2^(j+1)) is
  rho + o(p) uniformly as t tends to infinity.
* wind_relative. In particular its ratio to rho tends to one
  uniformly when rho >= t^(-a). The test, height and mean may vary.

Proof. Divide all observations by p and take simultaneous limits
on the grid indexed by i,q, at 2^(j-i)3^q. The old constants give
boundedness. The signed flux divided by p tends to a constant
independent of the site. Its difference at successive binary
scales gives an exact two-neighbor average. Two adjacent squares
force the bounded array to be constant. Monotonicity then fixes
the value of every reciprocal interval on the grid. A partition
by powers of a fixed ratio 3^q/2^i just above one, available from
PhaseVariation.forward_gap, removes the reciprocal weights.

This improves the comparison, without an estimate of the mean
itself or an effective threshold for the relative tolerance.
-/

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
/-- The two neighboring squares pay for one more step of the
difference. Only an exact average at each position is needed. -/
lemma wind_local (A B C : ℝ) (n : ℕ) :
    2 * (((A+B)/2)^2 + ((B+C)/2)^2) + (n+1:ℝ) * (((A+B)/2)-((B+C)/2))^2 ≤
      ((2 * (A^2 + B^2) + n * (A-B)^2) + (2 * (B^2 + C^2) + n * (B-C)^2))/2 := by
  nlinarith only [sq_nonneg (A-2*B+C),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (A-2*B+C))]

variable {B : ℕ → ℕ → ℝ}

lemma wind_squares (h : ∀ i j, |B i j| ≤ X)
    (r : ∀ i j, B i j = (B (i+1) j + B (i+1) (j+1))/2) (n i j : ℕ) :
    2 * ((B i j)^2 + (B i (j+1))^2) + n * (B i j-B i (j+1))^2 ≤ 4 * X^2 := by
  induction n generalizing i j with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    have p (k : ℕ) : B i k ^ 2 ≤ X^2 :=
      sq_le_sq.mpr ((h i k).trans (le_abs_self _))
    linarith only [p j,p (j+1)]
  | succ n ih =>
    rw [Nat.cast_succ,r i j,r i (j+1)]
    exact (wind_local ..).trans (by linarith only [ih (i+1) j,ih (i+1) (j+1)])

theorem wind_constant (h : ∀ i j, |B i j| ≤ X)
    (r : ∀ i j, B i j = (B (i+1) j + B (i+1) (j+1))/2) (i j : ℕ) :
    B i j = B 0 0 := by
  have t (k m : ℕ) : B k m = B k (m+1) := by
    by_contra v
    have d := sq_pos_of_ne_zero (sub_ne_zero.mpr v)
    obtain ⟨n,l⟩ := exists_nat_gt (4*X^2/(B k m-B k (m+1))^2)
    linarith only [(div_lt_iff₀ d).mp l,wind_squares h r n k m,
      sq_nonneg (B k m),sq_nonneg (B k (m+1))]
  have u (k : ℕ) : B k j = B (k+1) j := by
    rw [r k j,← t (k+1) j]
    ring
  have q : B i j = B 0 j := by
    induction i with
    | zero => rfl
    | succ i ih => exact (u i).symm.trans ih
  refine q.trans ?_
  clear q u
  induction j with
  | zero => rfl
  | succ j ih => exact (t 0 j).symm.trans ih

end CollatzConjecture.Ceiling.RelativeOctaveMean

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
/-- A family with a moving defect cutoff. The small parameter for a row
is its limiting mean plus an arbitrary inverse power of the scale. -/
structure WindRow where
  t : ℕ
  j : ℕ
  H : ℕ
  f : ℕ → ℝ
  ρ : ℝ
  ht : 1 ≤ t
  hj : 5*t ≤ j
  hh : 2^(2*t)*H ≤ 2^j
  nn : ∀ i, 0 ≤ f i
  bd : ∀ i, |f i| ≤ 1
  st : HeadlandStable H f
  pos : 0 ≤ ρ
  lim : Tendsto (Av f) atTop (𝓝 ρ)

noncomputable def windPrice (a : ℕ) (w : WindRow) := w.ρ + 1/(w.t:ℝ)^a

def windSite (w : WindRow) (i j : ℕ) := 2^(w.j-i)*3^j

lemma wind_price (a : ℕ) (w : WindRow) : 0 < windPrice a w := by
  have t := w.ht
  exact add_pos_of_nonneg_of_pos w.pos (by positivity)

lemma wind_basic (a : ℕ) (w : WindRow) :
    0 ≤ w.ρ / windPrice a w ∧ w.ρ / windPrice a w ≤ 1 :=
  ⟨div_nonneg w.pos (wind_price a w).le,(div_le_one (wind_price a w)).mpr
    (le_add_of_nonneg_right (by positivity))⟩

lemma wind_site (w : WindRow) (i j : ℕ) : 0 < windSite w i j := by
  unfold windSite
  positivity

lemma wind_site_two (w : WindRow) (l : i < w.j) (j : ℕ) :
    2 * windSite w (i+1) j = windSite w i j := by
  rw [windSite,windSite,← mul_assoc,← pow_succ',show w.j-(i+1)+1=w.j-i by omega]

lemma wind_site_three (w : WindRow) (i j : ℕ) :
    3 * windSite w i j = windSite w i (j+1) := by
  rw [windSite,windSite,pow_succ]
  ring

lemma wind_wide (w : WindRow) (l : i ≤ w.t) (j : ℕ) :
    16^w.t ≤ windSite w i j ∧ 2^w.t*w.H ≤ windSite w i j := by
  have g : 2^(w.j-i) ≤ windSite w i j := Nat.le_mul_of_pos_right _ (by positivity)
  have h := w.hj
  constructor
  · rw [show (16:ℕ) = 2^4 by decide,← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans g
  apply le_trans _ g
  apply Nat.le_of_mul_le_mul_left _ (show (0:ℕ)<2^i by positivity)
  rw [← mul_assoc,← pow_add,← pow_add,Nat.add_sub_of_le (by omega : i ≤ w.j)]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (by omega : i+w.t ≤ 2*w.t))).trans w.hh

end CollatzConjecture.Ceiling.RelativeOctaveMean

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
/-- A common filter lets us take every bounded grid limit together. -/
noncomputable abbrev windAlong : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

lemma wind_take (g : ∀ᶠ n in windAlong, |f n| ≤ C) :
    ∃ b : ℝ, |b| ≤ C ∧ Tendsto f windAlong (𝓝 b) := by
  let v := Ultrafilter.of (atTop : Filter ℕ)
  have h : ((v.map f : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
    apply le_principal_iff.mpr
    change {n | f n ∈ Set.Icc (-C) C} ∈ windAlong
    exact g.mono fun _ t => abs_le.mp t
  obtain ⟨b,t,d⟩ := isCompact_Icc.ultrafilter_le_nhds _ h
  exact ⟨b,abs_le.mpr t,d⟩

def WindLarge (w : ℕ → WindRow) := Tendsto (fun n => (w n).t) windAlong atTop

lemma wind_row_limit (w : ℕ → WindRow) (h : ∀ i, i ≤ (w i).t) : WindLarge w :=
  (show Tendsto (fun n => (w n).t) atTop atTop from
    tendsto_atTop_mono h tendsto_id).mono_left (Ultrafilter.of_le _)

variable {w : ℕ → WindRow}

noncomputable def windRatio (a : ℕ) (w : WindRow) := w.ρ / windPrice a w

lemma wind_ratio_limit (a : ℕ) (w : ℕ → WindRow) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ Tendsto (fun n => windRatio a (w n)) windAlong (𝓝 r) := by
  have t (n : ℕ) : 0 ≤ windRatio a (w n) ∧ windRatio a (w n) ≤ 1 := wind_basic _ _
  obtain ⟨r,l,d⟩ := wind_take (f:=fun n => windRatio a (w n)) (C:=1)
    (Eventually.of_forall fun n => by rw [abs_of_nonneg (t n).1];exact (t n).2)
  exact ⟨r,ge_of_tendsto' d (fun n => (t n).1),(le_abs_self _).trans l,d⟩

lemma wind_divisor (b : WindLarge w) (C : ℝ) :
    Tendsto (fun n => C/((w n).t:ℝ)) windAlong (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp b)

lemma wind_pay (w : WindRow) (a : ℕ) (p : 0 < C) :
    C / (w.t:ℝ)^(a+1) / windPrice a w ≤ C / (w.t:ℝ) := by
  have t := w.ht
  calc
    _ ≤ C / (w.t:ℝ)^(a+1) / (1/(w.t:ℝ)^a) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (le_add_of_nonneg_left w.pos)
    _ = _ := by
      have u : (0:ℝ) < w.t := by positivity
      rw [pow_succ]
      field_simp

end CollatzConjecture.Ceiling.RelativeOctaveMean

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
noncomputable def windFlux (a : ℕ) (w : WindRow) (i j : ℕ) :=
  headlandFlux w.f (windSite w i j) / windPrice a w

noncomputable def windBand (a : ℕ) (w : WindRow) (i j : ℕ) :=
  shoalBand w.f (windSite w i j) (2 * windSite w i j) / windPrice a w

noncomputable def windThird (a : ℕ) (w : WindRow) (i j : ℕ) :=
  shoalBand w.f (windSite w i j) (3 * windSite w i j) / windPrice a w

noncomputable def windRaw (a : ℕ) (w : WindRow) (i j : ℕ) :=
  ((∑ x ∈ Ico (windSite w i j) (2*windSite w i j), w.f x) / windSite w i j) /
    windPrice a w

variable {w : ℕ → WindRow}

lemma wind_flux_error (b : WindLarge w) (a i j : ℕ) :
    Tendsto (fun n => windFlux a (w n) i j - 2*scale*windRatio a (w n))
      windAlong (𝓝 0) := by
  obtain ⟨D,C,_,p,h⟩ := headland_flux (show 0 < a+1 by omega)
  rw [Metric.tendsto_nhds]
  intro ε e
  have t : Tendsto (fun n => (w n).t) windAlong atTop := b
  filter_upwards [t.eventually (eventually_ge_atTop D),t.eventually (eventually_ge_atTop i),
    (wind_divisor b C).eventually (gt_mem_nhds e)] with n l d u
  obtain ⟨r,s⟩ := wind_wide (w n) d j
  have q := h _ _ _ l r s _ (w n).bd (w n).st _ (w n).lim
  rw [Real.dist_eq,sub_zero,windFlux,windRatio,← mul_div_assoc,← sub_div,
    abs_div,abs_of_pos (wind_price a _)]
  exact (div_le_div_of_nonneg_right q (wind_price a _).le).trans_lt
    ((wind_pay _ _ p).trans_lt u)

theorem wind_flux (b : WindLarge w)
    (t : Tendsto (fun n => windRatio a (w n)) windAlong (𝓝 ρ)) (i j : ℕ) :
    Tendsto (fun n => windFlux a (w n) i j) windAlong (𝓝 (2*scale*ρ)) := by
  have p := (wind_flux_error b a i j).add (t.const_mul (2*scale))
  simpa only [zero_add,sub_add_cancel] using p

end CollatzConjecture.Ceiling.RelativeOctaveMean

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
noncomputable def windCap : ℝ := 20*(2*scale+1)

lemma wind_band_bounds (a : ℕ) (w : WindRow) (i j : ℕ) :
    0 ≤ windBand a w i j ∧ windBand a w i j ≤ windRaw a w i j :=
  ⟨div_nonneg (headland_pos w.nn _ _) (wind_price a w).le,
    div_le_div_of_nonneg_right (headland_cut w.nn (wind_site ..)).2 (wind_price a w).le⟩

variable {w : ℕ → WindRow}

lemma wind_cap (b : WindLarge w) (a i j : ℕ) :
    ∀ᶠ n in windAlong, windRaw a (w n) i j ≤ windCap := by
  obtain ⟨D,C,_,p,h⟩ := headland_octave (show 0 < a+1 by omega)
  have t : Tendsto (fun n => (w n).t) windAlong atTop := b
  filter_upwards [t.eventually (eventually_ge_atTop D),t.eventually (eventually_ge_atTop i),
    (wind_divisor b C).eventually (gt_mem_nhds zero_lt_one)] with n l d u
  obtain ⟨r,s⟩ := wind_wide (w n) d j
  have q := (h _ _ _ l r s _ (w n).nn (w n).bd (w n).st _ (w n).pos (w n).lim).2
  refine (div_le_div_of_nonneg_right q (wind_price a _).le).trans ?_
  rw [mul_div_assoc,add_div,mul_div_assoc,windCap]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ((wind_pay _ _ p).trans (le_of_lt u)))
    (by norm_num)
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) scale_pos.le) (wind_basic _ _).2

lemma wind_bands (b : WindLarge w) (a i j : ℕ) :
    ∃ B, |B| ≤ windCap ∧ Tendsto (fun n => windBand a (w n) i j) windAlong (𝓝 B) := by
  apply wind_take
  filter_upwards [wind_cap b a i j] with n l
  obtain ⟨p,q⟩ := wind_band_bounds a (w n) i j
  rw [abs_of_nonneg p]
  exact q.trans l

lemma wind_raw_limit (b : WindLarge w) (a i j : ℕ) :
    ∃ B, |B| ≤ windCap ∧ Tendsto (fun n => windRaw a (w n) i j) windAlong (𝓝 B) := by
  apply wind_take
  filter_upwards [wind_cap b a i j] with n l
  obtain ⟨p,q⟩ := wind_band_bounds a (w n) i j
  rw [abs_of_nonneg (p.trans q)]
  exact l

end CollatzConjecture.Ceiling.RelativeOctaveMean

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
lemma wind_step (a : ℕ) (w : WindRow) (l : i < w.j) (j : ℕ) :
    windBand a w i j = (windBand a w (i+1) j + windBand a w (i+1) (j+1))/2 +
      (windFlux a w i j - windFlux a w (i+1) j)/2 := by
  let L := windSite w (i+1) j
  unfold windBand windFlux
  rw [← wind_site_two w l j,← wind_site_three w (i+1) j,
    ← sub_div,headland_balance,mul_left_comm 3 2 L]
  ring

lemma wind_triple (a : ℕ) (w : WindRow) (i j : ℕ) :
    windThird a w i j = 2 * windBand a w i j - windFlux a w i j := by
  let L := windSite w i j
  have t := headland_sum w.f (show L ≤ 2*L by omega) (show 2*L ≤ 3*L by omega)
  rw [windThird,windBand,windFlux,headlandFlux,← t]
  ring

variable {w : ℕ → WindRow}

lemma wind_apart (b : WindLarge w) (i : ℕ) : ∀ᶠ n in windAlong, i < (w n).j := by
  have t : Tendsto (fun n => (w n).t) windAlong atTop := b
  filter_upwards [t.eventually (eventually_gt_atTop i)] with n r
  have p := (w n).hj
  change i < (w n).t at r
  omega

theorem wind_common (b : WindLarge w)
    (t : Tendsto (fun n => windRatio a (w n)) windAlong (𝓝 ρ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i j,
      Tendsto (fun n => windBand a (w n) i j) windAlong (𝓝 B) ∧
      Tendsto (fun n => windThird a (w n) i j) windAlong (𝓝 (2*B-2*scale*ρ)) := by
  choose D l r using (wind_bands b a)
  have f : ∀ i j, D i j = (D (i+1) j + D (i+1) (j+1))/2 := by
    intro i j
    have q := (((r (i+1) j).add (r (i+1) (j+1))).div_const 2).add
      (((wind_flux b t i j).sub (wind_flux b t (i+1) j)).div_const 2)
    rw [sub_self,zero_div,add_zero] at q
    apply tendsto_nhds_unique (r i j)
    exact q.congr' ((wind_apart b i).mono fun n h => (wind_step a _ h j).symm)
  refine ⟨D 0 0,ge_of_tendsto' (r 0 0) fun n => (wind_band_bounds ..).1,?_⟩
  intro i j
  have h := r i j
  rw [wind_constant l f] at h
  exact ⟨h,((h.const_mul 2).sub (wind_flux b t i j)).congr fun _ =>
    (wind_triple ..).symm⟩

end CollatzConjecture.Ceiling.RelativeOctaveMean

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
noncomputable def windTotal (f : ℕ → ℝ) (N : ℕ) :=
  ∑ x ∈ range N, f x/(x:ℝ)

lemma wind_total (f : ℕ → ℝ) (h : L ≤ N) :
    windTotal f N - windTotal f L = shoalBand f L N := by
  rw [windTotal,windTotal,shoalBand,sum_Ico_eq_sub _ h]

lemma wind_mono (w : WindRow) : Monotone (windTotal w.f) := by
  intro i j h
  rw [← sub_nonneg,wind_total w.f h]
  exact headland_pos w.nn _ _

noncomputable def windGap (a : ℕ) (w : WindRow) (i j : ℕ) :=
  (windTotal w.f (windSite w i j) - windTotal w.f (windSite w 0 0)) / windPrice a w

lemma wind_gap_two (a : ℕ) (w : WindRow) (l : i < w.j) (j : ℕ) :
    windGap a w (i+1) j = windGap a w i j - windBand a w (i+1) j := by
  let L := windSite w (i+1) j
  rw [windGap,windGap,windBand,← wind_site_two w l j,← wind_total _ (show L ≤ 2*L by omega)]
  ring

lemma wind_gap_three (a : ℕ) (w : WindRow) (i j : ℕ) :
    windGap a w i (j+1) = windGap a w i j + windThird a w i j := by
  let L := windSite w i j
  rw [windGap,windGap,windThird,← wind_site_three w i j,← wind_total _ (show L ≤ 3*L by omega)]
  ring

end CollatzConjecture.Ceiling.RelativeOctaveMean

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
variable {w : ℕ → WindRow}

lemma wind_grid (b : WindLarge w) {B C : ℝ} (h : ∀ i j,
      Tendsto (fun n => windBand a (w n) i j) windAlong (𝓝 B) ∧
      Tendsto (fun n => windThird a (w n) i j) windAlong (𝓝 C)) (i j : ℕ) :
    Tendsto (fun n => windGap a (w n) i j) windAlong (𝓝 (j*C-i*B)) := by
  have v (k : ℕ) : Tendsto (fun n => windGap a (w n) k 0) windAlong (𝓝 (0-(k:ℝ)*B)) := by
    induction k with
    | zero =>
      simp only [windGap,sub_self,zero_div,Nat.cast_zero,zero_mul]
      exact tendsto_const_nhds
    | succ k ih =>
      have t := ih.sub (h (k+1) 0).1
      rw [Nat.cast_succ,show (0:ℝ)-(k+1:ℝ)*B=0-(k:ℝ)*B-B by ring]
      exact t.congr' ((wind_apart b k).mono fun n l => (wind_gap_two a _ l 0).symm)
  induction j with
  | zero => rw [Nat.cast_zero,zero_mul];exact v i
  | succ j ih =>
    rw [Nat.cast_succ,show (j+1:ℝ)*C-i*B=(j:ℝ)*C-i*B+C by ring]
    exact (ih.add (h i j).2).congr fun _ => (wind_gap_three ..).symm

noncomputable def windLog (i j : ℕ) := (j:ℝ)*Real.log 3-i*Real.log 2

lemma wind_zero (u : WindRow) : windSite u 0 0 = 2^u.j := by
  rw [windSite,Nat.sub_zero,pow_zero,mul_one]

lemma wind_exp (u : WindRow) (l : i ≤ u.j) (j : ℕ) :
    (windSite u i j:ℝ) = (2:ℝ)^u.j * Real.exp (windLog i j) := by
  rw [windSite,windLog,Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ)<3),Real.exp_log (by norm_num : (0:ℝ)<2)]
  push_cast
  rw [pow_sub₀ _ (by norm_num) l]
  ring

end CollatzConjecture.Ceiling.RelativeOctaveMean

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
lemma wind_order (u : WindRow) (p : i ≤ u.j) (h : k ≤ u.j) (j r : ℕ) :
    windSite u i j ≤ windSite u k r ↔ windLog i j ≤ windLog k r := by
  rw [← Nat.cast_le (α:=ℝ),wind_exp u p,wind_exp u h,
    mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^u.j),Real.exp_le_exp]

lemma wind_log_zero : windLog 0 0 = 0 := by simp [windLog]

variable {w : ℕ → WindRow}

lemma wind_orders (b : WindLarge w) {B C : ℝ} (h : ∀ i j,
    Tendsto (fun n => windGap a (w n) i j) windAlong (𝓝 (j*C-i*B))) (i j : ℕ) :
    (0 ≤ windLog i j → i*B ≤ j*C) ∧ (windLog i j ≤ 0 → j*C ≤ i*B) := by
  constructor
  · intro l
    apply sub_nonneg.mp
    refine ge_of_tendsto (h i j) ?_
    filter_upwards [wind_apart b i] with n q
    apply div_nonneg _ (wind_price a _).le
    apply sub_nonneg.mpr
    apply wind_mono
    exact (wind_order _ (Nat.zero_le _) q.le 0 j).mpr (by rwa [wind_log_zero])
  intro l
  apply sub_nonpos.mp
  refine le_of_tendsto (h i j) ?_
  filter_upwards [wind_apart b i] with n q
  apply div_nonpos_of_nonpos_of_nonneg _ (wind_price a _).le
  apply sub_nonpos.mpr
  apply wind_mono
  exact (wind_order _ q.le (Nat.zero_le _) j 0).mpr (by rwa [wind_log_zero])

end CollatzConjecture.Ceiling.RelativeOctaveMean

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
lemma wind_proportion {B C : ℝ} (p : 0 ≤ B)
    (h : ∀ i j : ℕ, (0 ≤ windLog i j → i*B ≤ j*C) ∧
      (windLog i j ≤ 0 → j*C ≤ i*B)) :
    C * Real.log 2 = B * Real.log 3 := by
  let d := Real.log 3 / Real.log 2
  have v := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have f : 0 < d := div_pos (Real.log_pos (by norm_num)) v
  have r (n : ℕ) : (n:ℝ) * |C-d*B| ≤ B := by
    let i := ⌊(n:ℝ)*d⌋₊
    have u : (i:ℝ) ≤ n*d := Nat.floor_le (by positivity)
    have w : (n:ℝ)*d < (i:ℝ)+1 := Nat.lt_floor_add_one _
    have a := mul_le_mul_of_nonneg_right u p
    have b := mul_le_mul_of_nonneg_right w.le p
    unfold d at u w
    rw [← mul_div_assoc,le_div_iff₀ v] at u
    rw [← mul_div_assoc,div_lt_iff₀ v] at w
    have g := (h i n).1 (sub_nonneg.mpr u)
    have s := (h (i+1) n).2 (by rw [windLog,Nat.cast_succ];exact sub_nonpos.mpr w.le)
    rw [Nat.cast_succ] at s
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),← abs_mul,abs_le]
    constructor <;> linarith only [a,b,g,s]
  have z : C = d*B := by
    by_contra v'
    have g := abs_pos.mpr (sub_ne_zero.mpr v')
    obtain ⟨n,t⟩ := exists_nat_gt (B / |C-d*B|)
    exact (r n).not_gt ((div_lt_iff₀ g).mp t)
  rw [z]
  unfold d
  field_simp

end CollatzConjecture.Ceiling.RelativeOctaveMean

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
lemma wind_lambda : 2*scale = 2*Real.log 2 - Real.log 3 := by
  rw [scale,Real.log_div (by norm_num) (by norm_num),
    show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  push_cast
  ring

lemma wind_size {B : ℝ} (t : (2*B-2*scale*ρ)*Real.log 2 = B*Real.log 3) :
    B = ρ * Real.log 2 ∧ 2*B-2*scale*ρ = ρ * Real.log 3 := by
  have v : B = ρ * Real.log 2 := by
    apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<2) scale_pos).ne'
    rw [wind_lambda] at t ⊢
    linarith only [t]
  exact ⟨v,by rw [v,wind_lambda];ring⟩

variable {w : ℕ → WindRow}

theorem wind_exact (b : WindLarge w)
    (t : Tendsto (fun n => windRatio a (w n)) windAlong (𝓝 ρ)) (i j : ℕ) :
    Tendsto (fun n => windGap a (w n) i j) windAlong (𝓝 (ρ * windLog i j)) := by
  obtain ⟨B,h,u⟩ := wind_common b t
  have v := wind_grid b u
  obtain ⟨y,z⟩ := wind_size (wind_proportion h (wind_orders b v))
  have g := v i j
  rw [z,y] at g
  rwa [windLog,mul_sub,mul_left_comm ρ (j:ℝ),mul_left_comm ρ (i:ℝ)]

end CollatzConjecture.Ceiling.RelativeOctaveMean

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
/-- Return to unweighted starts. All intervals are normalized by
the same initial length and the same small probability. -/
noncomputable def windPlain (a : ℕ) (u : WindRow) (L N : ℕ) :=
  ((∑ x ∈ Ico L N, u.f x) / (2:ℝ)^u.j) / windPrice a u

lemma wind_plain_raw (a : ℕ) (u : WindRow) :
    windPlain a u (2^u.j) (2*2^u.j) = windRaw a u 0 0 := by
  rw [windPlain,windRaw,wind_zero]
  push_cast
  rfl

lemma wind_plain_le (a : ℕ) (u : WindRow) (L : ℕ) (q : N ≤ M) :
    windPlain a u L N ≤ windPlain a u L M := by
  have g : Ico L N ⊆ Ico L M := Ico_subset_Ico le_rfl q
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg g (fun x _ _ => u.nn x)) (by positivity)) (wind_price a u).le

lemma wind_plain_add (a : ℕ) (u : WindRow) (l : L ≤ N) (r : N ≤ M) :
    windPlain a u L N + windPlain a u N M = windPlain a u L M := by
  rw [windPlain,windPlain,windPlain,← add_div,← add_div,sum_Ico_consecutive _ l r]

lemma wind_compare (a : ℕ) (u : WindRow) (p : 0 < L)
    (b : (L:ℝ) = (2:ℝ)^u.j * X) (c : (N:ℝ) = (2:ℝ)^u.j * Y) :
    X * (shoalBand u.f L N / windPrice a u) ≤ windPlain a u L N ∧
    windPlain a u L N ≤ Y * (shoalBand u.f L N / windPrice a u) := by
  rw [windPlain,← mul_div_assoc,← mul_div_assoc]
  have z := (wind_price a u).le
  constructor
  · apply div_le_div_of_nonneg_right _ z
    rw [le_div_iff₀ (by positivity),mul_right_comm,mul_comm X,← b,shoalBand,mul_sum]
    refine sum_le_sum fun x h => ?_
    have t : 0 < x := p.trans_le (mem_Ico.mp h).1
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Ico.mp h).1) (u.nn x)
  apply div_le_div_of_nonneg_right _ z
  rw [div_le_iff₀ (by positivity),mul_right_comm,mul_comm Y,← c,shoalBand,mul_sum]
  refine sum_le_sum fun x h => ?_
  have t : 0 < x := p.trans_le (mem_Ico.mp h).1
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Ico.mp h).2.le) (u.nn x)

end CollatzConjecture.Ceiling.RelativeOctaveMean

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
def windGrid (u : WindRow) (i j k : ℕ) := windSite u (i*k) (j*k)

noncomputable def windRise (a : ℕ) (u : WindRow) (i j k : ℕ) :=
  windGap a u (i*(k+1)) (j*(k+1)) - windGap a u (i*k) (j*k)

lemma wind_mul (i j k : ℕ) : windLog (i*k) (j*k) = k * windLog i j := by
  simp only [windLog,Nat.cast_mul]
  ring

lemma wind_first (u : WindRow) (i j : ℕ) : windGrid u i j 0 = 2^u.j := by
  rw [windGrid,mul_zero,mul_zero,wind_zero]

lemma wind_power (u : WindRow) (l : i*k ≤ u.j) (j : ℕ) :
    (windGrid u i j k:ℝ) = (2:ℝ)^u.j * Real.exp (windLog i j)^k := by
  rw [windGrid,wind_exp u l,wind_mul,Real.exp_nat_mul]

lemma wind_grid_le (u : WindRow) (l : i*r ≤ u.j) (z : 0 < windLog i j) (v : k ≤ r) :
    windGrid u i j k ≤ windGrid u i j r := by
  rw [windGrid,windGrid,wind_order _ ((Nat.mul_le_mul_left _ v).trans l) l,wind_mul,wind_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast v) z.le

lemma wind_rise (a : ℕ) (u : WindRow) (h : windGrid u i j k ≤ windGrid u i j (k+1)) :
    windRise a u i j k =
      shoalBand u.f (windGrid u i j k) (windGrid u i j (k+1)) / windPrice a u := by
  rw [windRise,windGap,windGap,← sub_div,sub_sub_sub_cancel_right]
  exact congrArg (fun s => s / windPrice a u) (wind_total _ h)

end CollatzConjecture.Ceiling.RelativeOctaveMean

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
noncomputable def windPack (a : ℕ) (u : WindRow) (i j h : ℕ) :=
  ∑ k ∈ range h, Real.exp (windLog i j)^k * windRise a u i j k

lemma wind_pack (a : ℕ) (u : WindRow) (z : 0 < windLog i j) (h : ℕ)
    (l : i*h ≤ u.j) :
    windPack a u i j h ≤ windPlain a u (2^u.j) (windGrid u i j h) ∧
    windPlain a u (2^u.j) (windGrid u i j h) ≤
      Real.exp (windLog i j) * windPack a u i j h := by
  induction h with
  | zero => simp [windPack,wind_first,windPlain]
  | succ h ih =>
    have v := (Nat.mul_le_mul_left i (Nat.le_succ h)).trans l
    have d := wind_grid_le u l z (Nat.le_succ h)
    have e := wind_grid_le u v z (Nat.zero_le h)
    rw [wind_first] at e
    have r := wind_compare a u (L:=windGrid u i j h) (wind_site ..) (wind_power u v j) (wind_power u l j)
    rw [← wind_rise a u d,pow_succ'] at r
    rw [windPack,sum_range_succ,← wind_plain_add a u e d,mul_add,← mul_assoc]
    exact ⟨add_le_add (ih v).1 r.1,add_le_add (ih v).2 r.2⟩

variable {w : ℕ → WindRow}

lemma wind_rise_limit (b : WindLarge w)
    (t : Tendsto (fun n => windRatio a (w n)) windAlong (𝓝 ρ)) (i j k : ℕ) :
    Tendsto (fun n => windRise a (w n) i j k) windAlong (𝓝 (ρ * windLog i j)) := by
  have g := (wind_exact b t (i*(k+1)) (j*(k+1))).sub (wind_exact b t (i*k) (j*k))
  rw [wind_mul,wind_mul,Nat.cast_succ,show ρ * ((k+1:ℝ) * windLog i j) -
    ρ * (k * windLog i j) = ρ * windLog i j by ring] at g
  exact g

lemma wind_pack_limit (b : WindLarge w)
    (t : Tendsto (fun n => windRatio a (w n)) windAlong (𝓝 ρ)) (i j h : ℕ) :
    Tendsto (fun n => windPack a (w n) i j h) windAlong
      (𝓝 ((∑ k ∈ range h, Real.exp (windLog i j)^k) * (ρ * windLog i j))) := by
  rw [sum_mul]
  exact tendsto_finsetSum (f:=fun k n => Real.exp (windLog i j)^k * windRise a (w n) i j k)
    (range h) (fun k _ => (wind_rise_limit b t i j k).const_mul _)

end CollatzConjecture.Ceiling.RelativeOctaveMean

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
lemma wind_cross (z : 0 < X) : ∃ h : ℕ, Real.exp X ^ h ≤ 2 ∧ 2 ≤ Real.exp X ^ (h+1) := by
  let d := Real.log 2 / X
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have f : 0 ≤ d := (div_pos p z).le
  have g : (↑⌊d⌋₊:ℝ)*X ≤ Real.log 2 := (le_div_iff₀ z).mp (Nat.floor_le f)
  have l := (div_lt_iff₀ z).mp (Nat.lt_floor_add_one (Real.log 2/X))
  refine ⟨⌊d⌋₊,?_,?_⟩
  · rw [← Real.exp_nat_mul]
    exact (Real.exp_le_exp.mpr g).trans (Real.exp_log (by norm_num : (0:ℝ)<2)).le
  · rw [← Real.exp_nat_mul,Nat.cast_succ]
    exact (Real.exp_log (by norm_num : (0:ℝ)<2)).symm.le.trans (Real.exp_le_exp.mpr l.le)

lemma wind_bracket (a : ℕ) (u : WindRow) (z : 0 < windLog i j) (h : ℕ)
    (l : i*(h+1) ≤ u.j) (p : Real.exp (windLog i j)^h ≤ 2)
    (q : 2 ≤ Real.exp (windLog i j)^(h+1)) :
    windPack a u i j h ≤ windRaw a u 0 0 ∧
    windRaw a u 0 0 ≤ Real.exp (windLog i j)*windPack a u i j (h+1) := by
  have v := (Nat.mul_le_mul_left i (Nat.le_succ h)).trans l
  have x : windGrid u i j h ≤ 2 * 2^u.j := by
    rw [← Nat.cast_le (α:=ℝ),wind_power u v]
    push_cast
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left p (by positivity)
  have y : 2 * 2^u.j ≤ windGrid u i j (h+1) := by
    rw [← Nat.cast_le (α:=ℝ),wind_power u l]
    push_cast
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left q (by positivity)
  rw [← wind_plain_raw]
  exact ⟨(wind_pack a u z h v).1.trans (wind_plain_le _ _ _ x),
    (wind_plain_le _ _ _ y).trans (wind_pack a u z (h+1) l).2⟩

end CollatzConjecture.Ceiling.RelativeOctaveMean

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
lemma wind_factor (x : ℝ) :
    Real.exp x - 1 ≤ Real.exp x * x ∧ x ≤ Real.exp x - 1 := by
  have v := Real.add_one_le_exp (-x)
  rw [Real.exp_neg,inv_eq_one_div,le_div_iff₀ (Real.exp_pos _)] at v
  constructor <;> linarith only [v,Real.add_one_le_exp x]

lemma wind_squeeze (p : 0 ≤ ρ) (x : ℝ) (h : ℕ)
    (l : Real.exp x ^ h ≤ 2) (u : 2 ≤ Real.exp x ^ (h+1))
    (v : (∑ k ∈ range h, Real.exp x^k) * (ρ*x) ≤ X)
    (w : X ≤ Real.exp x * ((∑ k ∈ range (h+1), Real.exp x^k) * (ρ*x))) :
    ρ * (2-Real.exp x) ≤ Real.exp x^2 * X ∧
      X ≤ Real.exp x * ρ * (2*Real.exp x-1) := by
  let A (m : ℕ) := ∑ k ∈ range m, Real.exp x^k
  have s (m : ℕ) : 0 ≤ A m := sum_nonneg fun _ _ => by positivity
  have r (m : ℕ) : A m * (Real.exp x - 1) = Real.exp x^m - 1 := geom_sum_mul _ _
  obtain ⟨b,c⟩ := wind_factor x
  constructor
  · calc
      _ ≤ ρ * (Real.exp x^(h+1) - Real.exp x) :=
        mul_le_mul_of_nonneg_left (sub_le_sub u le_rfl) p
      _ = Real.exp x * ρ * (A h*(Real.exp x-1)) := by rw [r,pow_succ];ring
      _ ≤ Real.exp x * ρ * (A h*(Real.exp x*x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (s _)) (by positivity)
      _ = Real.exp x^2 * (A h * (ρ*x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left v (sq_nonneg _)
  · calc
      _ ≤ Real.exp x * ρ * (A (h+1) * x) := w.trans_eq (by unfold A;ring)
      _ ≤ Real.exp x * ρ * (A (h+1)*(Real.exp x-1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c (s _)) (by positivity)
      _ ≤ _ := by
        rw [r,pow_succ]
        exact mul_le_mul_of_nonneg_left
          (sub_le_sub (mul_le_mul_of_nonneg_right l (Real.exp_pos x).le) le_rfl) (by positivity)

end CollatzConjecture.Ceiling.RelativeOctaveMean

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
lemma wind_seeds :
    ∃ i j : ℕ → ℕ, (∀ n, 0 < windLog (i n) (j n)) ∧
      Tendsto (fun n => windLog (i n) (j n)) atTop (𝓝 0) := by
  have b (n : ℕ) : ∃ i j, 0 < windLog i j ∧ windLog i j < 1 / ((n:ℝ)+1) := by
    obtain ⟨i,j,_,p,q⟩ := forward_gap (by positivity : 0 < 1 / ((n:ℝ)+1))
    exact ⟨i,j,p,q⟩
  choose i j p q using b
  have r : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact ⟨i,j,p,tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds r (fun n => (p n).le) (fun n => (q n).le)⟩

lemma wind_pin (h : ∀ i j, 0 < windLog i j →
    ρ * (2-Real.exp (windLog i j)) ≤ Real.exp (windLog i j)^2 * X ∧
      X ≤ Real.exp (windLog i j) * ρ * (2*Real.exp (windLog i j)-1)) :
    X = ρ := by
  obtain ⟨i,j,p,t⟩ := wind_seeds
  have e := t.rexp
  rw [Real.exp_zero] at e
  have a := le_of_tendsto_of_tendsto' ((e.const_sub 2).const_mul ρ)
    ((e.pow 2).mul_const X) (fun n => (h _ _ (p n)).1)
  have b := ge_of_tendsto' ((e.mul_const ρ).mul ((e.const_mul 2).sub_const 1))
    (fun n => (h _ _ (p n)).2)
  linarith only [a,b]

end CollatzConjecture.Ceiling.RelativeOctaveMean

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
variable {w : ℕ → WindRow}

theorem wind_read (b : WindLarge w) (p : 0 ≤ ρ)
    (t : Tendsto (fun n => windRatio a (w n)) windAlong (𝓝 ρ))
    (v : Tendsto (fun n => windRaw a (w n) 0 0) windAlong (𝓝 X)) : X = ρ := by
  apply wind_pin
  intro i j z
  obtain ⟨h,x,y⟩ := wind_cross z
  have g : ∀ᶠ n in windAlong, i*(h+1) < (w n).j := wind_apart b _
  apply wind_squeeze p _ h x y
  · exact le_of_tendsto_of_tendsto (wind_pack_limit b t i j h) v
      (g.mono fun n l => (wind_bracket a _ z h l.le x y).1)
  exact le_of_tendsto_of_tendsto v ((wind_pack_limit b t i j (h+1)).const_mul _)
    (g.mono fun n l => (wind_bracket a _ z h l.le x y).2)

/-- A loss of any fixed relative tolerance and an arbitrarily high
inverse power additive error, with the same threshold for all rows. -/
theorem wind_uniform (a : ℕ) (e : 0 < ε) :
    ∃ D : ℕ, ∀ u : WindRow, D ≤ u.t →
      |windRaw a u 0 0 - windRatio a u| ≤ ε := by
  by_contra! h
  choose v l g using h
  have b := wind_row_limit v l
  obtain ⟨r,p,_,t⟩ := wind_ratio_limit a v
  obtain ⟨Y,_,k⟩ := wind_raw_limit b a 0 0
  have q := (k.sub t).abs
  rw [wind_read b p t k,sub_self,abs_zero] at q
  exact e.not_ge (ge_of_tendsto' q fun n => (g n).le)

end CollatzConjecture.Ceiling.RelativeOctaveMean

namespace CollatzConjecture.Ceiling.RelativeOctaveMean
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Frontier Fork RareOctaveFlux
open PhaseVariation (forward_gap)
open EndpointVariation (shoalBand)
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
/-- Relative precision on a sharp dyadic octave. No lower bound on
the limiting mean, even when the test changes with the scale. -/
theorem wind_octave (a : ℕ) (e : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ t j H : ℕ, D ≤ t → 5*t ≤ j → 2^(2*t)*H ≤ 2^j →
    ∀ f : ℕ → ℝ, (∀ i, 0 ≤ f i) → (∀ i, |f i| ≤ 1) → HeadlandStable H f →
    ∀ ρ, 0 ≤ ρ → Tendsto (Av f) atTop (𝓝 ρ) →
      |(∑ x ∈ Ico (2^j) (2*2^j), f x) / ((2:ℝ)^j) - ρ| ≤ ε * (ρ+1/(t:ℝ)^a) := by
  obtain ⟨D,l⟩ := wind_uniform a e
  refine ⟨D+1,by omega,?_⟩
  intro t j H p h v f r s u ρ b g
  let w : WindRow := ⟨t,j,H,f,ρ,by omega,h,v,r,s,u,b,g⟩
  have q := l w (show D ≤ t by omega)
  rw [← wind_plain_raw,windPlain,windRatio,← sub_div,abs_div,
    abs_of_pos (wind_price a w),div_le_iff₀ (wind_price a w)] at q
  exact q

/-- Relative error when the mean is at least any fixed inverse power. -/
theorem wind_relative (a : ℕ) (e : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ t j H : ℕ, D ≤ t → 5*t ≤ j → 2^(2*t)*H ≤ 2^j →
    ∀ f : ℕ → ℝ, (∀ i, 0 ≤ f i) → (∀ i, |f i| ≤ 1) → HeadlandStable H f →
    ∀ ρ, 1/(t:ℝ)^a ≤ ρ → Tendsto (Av f) atTop (𝓝 ρ) →
      |(∑ x ∈ Ico (2^j) (2*2^j), f x) / ((2:ℝ)^j) - ρ| ≤ ε * ρ := by
  obtain ⟨D,p,h⟩ := wind_octave a (half_pos e)
  refine ⟨D,p,?_⟩
  intro t j H u v g f b q r ρ t₁ t₂
  have z : 0 ≤ ρ := le_trans (by positivity) t₁
  exact (h _ _ _ u v g _ b q r _ z t₂).trans
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl t₁) (half_pos e).le).trans_eq (by ring))

end CollatzConjecture.Ceiling.RelativeOctaveMean
