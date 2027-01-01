import Collatz.Community.Ledger.SwitchingCrossings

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
# Any sequence of octave directions captures asymptotically half

Continue SwitchingCrossings with Hart's flux_cancellation in the
project AffineCriterionFlux. No extra assumption on the rate
of growth of the total mass W.

* clary_curve, clary_diff. On harmonic prefixes at 3^j 2^k, couple
  the two children in opposite order. The L1 distance between the
  signed octave sequences at gap h satisfies a second difference
  inequality. Bound it by a comparison on a strip of width H.
* clary_transport, clary_skew. Compare 3^(3t) with the adjacent
  dyadic power 2^r, r <= 5t. Linearize both paths. The mismatch
  of at least t increments yields t S <= 2 W + 48000 E t^4,
  where S is the sum of absolute signed octave imbalances.
* clary_affine. On every prefix S <= B (1+W)^(3/4).
* clary_half. If W tends to infinity, choosing a direction separately
  for every octave and every cutoff always takes asymptotically half
  of W. clary_grow supplies divergence when both colours have positive
  upper density and the normalizations differ.

Uses no independence assumption on the labels. Both open steps remain.
-/

namespace CollatzConjecture.Ceiling.OctaveDirectionBalance
open Finset Filter Topology OrientedHarmonicMass SwitchingCrossings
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/-- Harmonic prefixes on the powers of two and three. -/
noncomputable def claryX (j k : ℕ) := (3:ℝ)^j*2^k
noncomputable def claryY (f : ℕ → ℝ) (j k : ℕ) := Hprefix f (claryX j k)
noncomputable def claryS (f : ℕ → ℝ) (j k : ℕ) := claryY f j (k+1) - claryY f j k
noncomputable def claryR (f : ℕ → ℝ) (j k : ℕ) :=
  2*claryY f j (k+1) - claryY f j k - claryY f (j+1) k

noncomputable def claryW (f : ℕ → ℝ) (N : ℕ) :=
  ∑ k ∈ range N, shisoW (shisoAbs f) (2^k)

noncomputable def claryL (f : ℕ → ℝ) (N h j : ℕ) :=
  ∑ k ∈ range N, |claryS f (j+h) k - claryS f j k|

def ClaryEstimate (f : ℕ → ℝ) (E : ℝ) :=
  ∀ j N, ∑ k ∈ range N, |claryR f j k| ≤ E

lemma clary_x (j k : ℕ) : 0 < claryX j k := by unfold claryX;positivity

lemma clary_two (j k : ℕ) : claryX j (k+1) = 2*claryX j k := by
  unfold claryX
  rw [pow_succ]
  ring

lemma clary_three (j k : ℕ) : claryX (j+1) k = 3*claryX j k := by
  unfold claryX
  rw [pow_succ]
  ring

lemma clary_s (f : ℕ → ℝ) (j k : ℕ) :
    claryS f j k = shisoW f (claryX j k) := by
  unfold claryS claryY shisoW
  rw [clary_two,Hsum_eq_Hprefix_sub f (by linarith only [clary_x j k])]

lemma clary_r (f : ℕ → ℝ) (j k : ℕ) :
    claryR f j k = fluxR f (claryX j (k+1)) := by
  unfold claryR claryY
  rw [fluxR_eq_Hprefix f (clary_x _ _).le,clary_two,clary_three]
  ring_nf

lemma clary_nonneg (f : ℕ → ℝ) (N : ℕ) : 0 ≤ claryW f N :=
  sum_nonneg fun _ _ => Hsum_nonneg (h:=shisoAbs f) (fun _ => abs_nonneg _) _ _

lemma clary_bound {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) (j k : ℕ) :
    |claryS f j k| ≤ 2 := by
  rw [clary_s]
  exact (shiso_abs ..).trans (shiso_bound b (clary_x ..))

end CollatzConjecture.Ceiling.OctaveDirectionBalance

namespace CollatzConjecture.Ceiling.OctaveDirectionBalance
open Finset Filter Topology OrientedHarmonicMass SwitchingCrossings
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

lemma clary_mono (j : ℕ) {a b : ℕ} (p : a ≤ b) : claryX j a ≤ claryX j b := by
  unfold claryX
  gcongr
  norm_num

lemma clary_interval (f : ℕ → ℝ) (N j : ℕ) :
    ∑ k ∈ range N, shisoW f (claryX j k) = Hsum f (claryX j 0) (claryX j N) := by
  simp_rw [← clary_s,claryS]
  rw [sum_range_sub (claryY f j),Hsum_eq_Hprefix_sub f (clary_mono _ (Nat.zero_le N))]
  rfl

lemma clary_zero (k : ℕ) : claryX 0 k = 2^k := by simp [claryX]

lemma clary_total (f : ℕ → ℝ) (N : ℕ) :
    claryW f N = Hsum (shisoAbs f) 1 (2^N) := by
  simpa only [claryW,clary_zero,pow_zero] using clary_interval (shisoAbs f) N 0

lemma clary_append {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) (N t : ℕ) :
    claryW f (N+t) ≤ claryW f N + 2*t := by
  unfold claryW
  rw [sum_range_add]
  refine add_le_add le_rfl ?_
  have h := sum_le_card_nsmul (range t) (fun k => shisoW (shisoAbs f) (2^(N+k))) 2
    (fun _ _ => shiso_bound b (by positivity))
  simpa only [card_range,nsmul_eq_mul,mul_comm] using h

lemma clary_top (j N : ℕ) : claryX j N ≤ 2^(N+2*j) := by
  rw [claryX,pow_add,pow_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)

lemma clary_list {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) (N j : ℕ) :
    ∑ k ∈ range N, |claryS f j k| ≤ claryW f N + 4*j := by
  have a : ∑ k ∈ range N, |claryS f j k| ≤ ∑ k ∈ range N, shisoW (shisoAbs f) (claryX j k) := by
    refine sum_le_sum fun k _ => ?_
    rw [clary_s]
    exact shiso_abs ..
  rw [clary_interval] at a
  have u : 1 ≤ claryX j 0 := by
    rw [claryX,pow_zero,mul_one]
    exact one_le_pow₀ (by norm_num)
  refine a.trans ((Hsum_mono_interval (h:=shisoAbs f) (fun _ => abs_nonneg _) u
    (clary_top j N)).trans ?_)
  rw [← clary_total]
  have t := clary_append b N (2*j)
  push_cast at t
  linarith

end CollatzConjecture.Ceiling.OctaveDirectionBalance

namespace CollatzConjecture.Ceiling.OctaveDirectionBalance
open Finset Filter Topology OrientedHarmonicMass SwitchingCrossings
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

lemma clary_flux_bound {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) (j k : ℕ) :
    |claryR f j k| ≤ 4 := by
  let x := claryX j k
  have p := clary_x j k
  have d : 0 < 2*x := mul_pos (by norm_num) p
  have a : |Hsum f x (2*x)| ≤ 2 := (shiso_abs ..).trans (shiso_bound b p)
  have z : |Hsum f (2*x) (3*x)| ≤ 2 :=
    (shiso_abs ..).trans ((Hsum_mono_interval (h:=shisoAbs f) (fun _ => abs_nonneg _)
      le_rfl (show 3*x ≤ 2*(2*x) by linarith)).trans (shiso_bound b d))
  rw [clary_r,clary_two,fluxR]
  change |Hsum f (2*x/2) (2*x) - Hsum f (2*x) (3*(2*x)/2)| ≤ 4
  rw [show 2*x/2=x by ring,show 3*(2*x)/2=3*x by ring]
  exact (abs_sub _ _).trans (by linarith)

lemma clary_large (j k : ℕ) : 2^k ≤ claryX j (k+1) := by
  have u : (2:ℝ)^k ≤ claryX j k :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  exact u.trans (clary_mono j (Nat.le_succ k))

lemma clary_estimate {g : ℕ → Bool} (hd : HasFinDefects g) (P Q : AffineForm) :
    ∃ E : ℝ, 1 ≤ E ∧ ClaryEstimate (shisoSign g P Q) E := by
  obtain ⟨C,hC,X,hX,t⟩ := flux_cancellation hd
    (oddModEquidist_of_transfer transfer_decay hd) P Q 2
  have v := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨L,w⟩ := eventually_atTop.mp (v.eventually (eventually_ge_atTop X))
  let p := fun k : ℕ => C/(Real.log 2)^2 * (1/(k:ℝ)^2)
  have a : Summable p :=
    (show Summable (fun k : ℕ => 1/(k:ℝ)^2) from
      Real.summable_one_div_nat_pow.mpr (by decide)).mul_left _
  have n (k : ℕ) : 0 ≤ p k := by unfold p;positivity
  have l : 0 ≤ ∑' k, p k := tsum_nonneg n
  refine ⟨1+4*L+∑' k, p k,by linarith [Nat.cast_nonneg (α:=ℝ) L],?_⟩
  intro j N
  have z : ∑ k ∈ range N, |claryR (shisoSign g P Q) j k| ≤
      ∑ k ∈ range (L+N), |claryR (shisoSign g P Q) j k| :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => abs_nonneg _)
  rw [← sum_range_add_sum_Ico _ (by omega : L ≤ L+N)] at z
  have m := sum_le_card_nsmul (range L) (fun k => |claryR (shisoSign g P Q) j k|) 4 (fun k _ => clary_flux_bound (shiso_sign g P Q) j k)
  rw [card_range,nsmul_eq_mul] at m
  have e : ∑ k ∈ Ico L (L+N), |claryR (shisoSign g P Q) j k| ≤ ∑' k, p k := by
    refine le_trans ?_ (a.sum_le_tsum (Ico L (L+N)) (fun k _ => n k))
    refine sum_le_sum fun k q => ?_
    have u : X ≤ (2:ℝ)^k := w k (mem_Ico.mp q).1
    rw [clary_r]
    change |fluxR (fun n => marjPull g P n - marjPull g Q n) _| ≤ _
    rw [fluxR_sub_fn]
    refine (t _ (u.trans (clary_large j k))).trans ?_
    calc _ ≤ C/(Real.log ((2:ℝ)^k))^2 := by
              have hp := Real.log_pos (show (1:ℝ) < 2^k by linarith)
              have hx := clary_large j k
              gcongr
         _ = _ := by unfold p;rw [Real.log_pow,mul_pow];ring
  linarith only [z,m,e]

end CollatzConjecture.Ceiling.OctaveDirectionBalance

namespace CollatzConjecture.Ceiling.OctaveDirectionBalance
open Finset Filter Topology OrientedHarmonicMass SwitchingCrossings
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

lemma clary_l {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) (N h j : ℕ) :
    claryL f N h j ≤ 2*claryW f N + 4*h + 8*j := by
  unfold claryL
  refine le_trans (sum_le_sum (s:=range N) fun k _ => abs_sub _ _) ?_
  rw [sum_add_distrib]
  have v := clary_list b N (j+h)
  rw [Nat.cast_add] at v
  linarith only [v,clary_list b N j]

lemma clary_identity (f : ℕ → ℝ) (j k : ℕ) :
    2*claryS f j (k+1) = claryS f j k + claryS f (j+1) k +
      claryR f j (k+1) - claryR f j k := by
  unfold claryS claryR
  ring

/-- Pair the children in opposite order. The two gaps h+2 and h
bound twice the gap h+1 at the next binary scale. -/
lemma clary_pair (f : ℕ → ℝ) (h j k : ℕ) :
    2*|claryS f (j+(h+1)) (k+1) - claryS f j (k+1)| ≤
      |claryS f (j+(h+2)) k - claryS f j k| + |claryS f (j+1+h) k - claryS f (j+1) k| +
      |claryR f (j+(h+1)) (k+1)| + |claryR f (j+(h+1)) k| +
      |claryR f j (k+1)| + |claryR f j k| := by
  have v := clary_identity f (j+(h+1)) k
  rw [Nat.add_assoc j (h+1) 1] at v
  rw [show j+1+h = j+(h+1) by omega]
  rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← abs_mul,abs_le]
  have e (x : ℝ) := abs_le.mp (le_refl |x|)
  constructor <;> linarith only [v,clary_identity f j k,
    e (claryS f (j+(h+2)) k - claryS f j k),e (claryS f (j+(h+1)) k - claryS f (j+1) k),
    e (claryR f (j+(h+1)) (k+1)),e (claryR f (j+(h+1)) k),
    e (claryR f j (k+1)),e (claryR f j k)]

end CollatzConjecture.Ceiling.OctaveDirectionBalance

namespace CollatzConjecture.Ceiling.OctaveDirectionBalance
open Finset Filter Topology OrientedHarmonicMass SwitchingCrossings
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

lemma clary_shift (f : ℕ → ℝ) {E : ℝ} (u : ClaryEstimate f E) (j N : ℕ) :
    ∑ k ∈ range N, |claryR f j (k+1)| ≤ E := by
  have t := u j (N+1)
  rw [sum_range_succ'] at t
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans t

lemma clary_curve {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) {E : ℝ} (u : ClaryEstimate f E)
    (N h j : ℕ) :
    2*claryL f N (h+1) j ≤ claryL f N (h+2) j + claryL f N h (j+1) + 4*E + 8 := by
  have p := sum_le_sum (s:=range N) fun k _ => clary_pair f h j k
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib] at p
  let d := fun k => |claryS f (j+(h+1)) k - claryS f j k|
  have v := sum_range_succ' d N
  rw [sum_range_succ] at v
  have a : d 0 ≤ 4 :=
    (abs_sub _ _).trans (by linarith only [clary_bound b (j+(h+1)) 0,clary_bound b j 0])
  have z : 0 ≤ d N := abs_nonneg _
  unfold claryL
  linarith only [v,p,z,a,u j N,clary_shift f u j N,u (j+(h+1)) N,clary_shift f u (j+(h+1)) N]

end CollatzConjecture.Ceiling.OctaveDirectionBalance

namespace CollatzConjecture.Ceiling.OctaveDirectionBalance
open Finset Filter Topology OrientedHarmonicMass SwitchingCrossings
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/-- A maximum principle on a strip, with a strict one-unit gain when
stepping to at least one of the neighbours. No supremum is needed. -/
lemma clary_barrier (F : ℕ → ℕ → ℝ) (H : ℕ) {M : ℝ}
    (b : ∀ i ≤ H, ∀ j, F i j ≤ M) (l : ∀ j, F 0 j ≤ 0) (r : ∀ j, F H j ≤ 0)
    (u : ∀ i, i+2 ≤ H → ∀ j, 2*F (i+1) j + 2 ≤ F (i+2) j + F i (j+1)) :
    ∀ i ≤ H, ∀ j, F i j ≤ 0 := by
  intro i e j
  by_contra! p
  have t (n : ℕ) : ∃ k ≤ H, ∃ z, (n:ℝ) < F k z := by
    induction n with
    | zero => exact ⟨i,e,j,by simpa using p⟩
    | succ n ih =>
      obtain ⟨k,d,z,w⟩ := ih
      have g : 0 < F k z := lt_of_le_of_lt (by positivity) w
      have a : k ≠ 0 := fun h => by subst k;exact g.not_ge (l z)
      have c : k ≠ H := fun h => by subst k;exact g.not_ge (r z)
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a
      have q := u m (by omega) z
      rw [Nat.cast_succ]
      by_cases h : (n:ℝ)+1 < F (m+2) z
      · exact ⟨m+2,by omega,z,h⟩
      exact ⟨m,by omega,z+1,by linarith⟩
  obtain ⟨n,d⟩ := exists_nat_gt M
  obtain ⟨k,f,z,m⟩ := t n
  exact (d.trans m).not_ge (b k f z)

end CollatzConjecture.Ceiling.OctaveDirectionBalance

namespace CollatzConjecture.Ceiling.OctaveDirectionBalance
open Finset Filter Topology OrientedHarmonicMass SwitchingCrossings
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

noncomputable def claryBar (f : ℕ → ℝ) (N H : ℕ) (E : ℝ) (i j : ℕ) :=
  claryL f N i j - 8*j - ((2*claryW f N + 4*H)/(H:ℝ))*i -
    (2*E+9)*i*((H:ℝ)-i)

lemma clary_strip {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) {E : ℝ}
    (p : 1 ≤ E) (u : ClaryEstimate f E) (N : ℕ) (t : 1 ≤ H) :
    ∀ i ≤ H, ∀ j, claryBar f N H E i j ≤ 0 := by
  have v := clary_nonneg f N
  have z : 0 < (H:ℝ) := by exact_mod_cast t
  have e : 0 ≤ E := by linarith
  apply clary_barrier _ _ (M:=2*claryW f N + 4*H)
  · intro i a j
    have d : (i:ℝ) ≤ H := by exact_mod_cast a
    have r := sub_nonneg.mpr d
    unfold claryBar
    refine le_trans (sub_le_self _ (by positivity)) ((sub_le_self _ (by positivity)).trans ?_)
    linarith only [d,clary_l b N i j]
  · intro j
    simp [claryBar,claryL]
  · intro j
    unfold claryBar
    rw [div_mul_cancel₀ _ z.ne',sub_self,mul_zero,sub_zero]
    linarith only [clary_l b N H j]
  intro i _ j
  unfold claryBar
  push_cast
  linarith only [clary_curve b u N i j]

end CollatzConjecture.Ceiling.OctaveDirectionBalance

namespace CollatzConjecture.Ceiling.OctaveDirectionBalance
open Finset Filter Topology OrientedHarmonicMass SwitchingCrossings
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

noncomputable def claryLine (W E : ℝ) (H : ℕ) :=
  (2*W+4*H)/(H:ℝ)+(2*E+9)*H

lemma clary_line {W E : ℝ} (a : 0 ≤ W) (p : 1 ≤ E) (H : ℕ) : 0 ≤ claryLine W E H := by
  have e : 0 ≤ E := by linarith
  unfold claryLine
  positivity

theorem clary_diff {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) {E : ℝ} (p : 1 ≤ E)
    (u : ClaryEstimate f E) (N : ℕ) (t : 1 ≤ H) (a : i ≤ H) :
    claryL f N i 0 ≤ claryLine (claryW f N) E H * i := by
  have h := clary_strip b p u N t i a 0
  unfold claryBar at h
  rw [Nat.cast_zero] at h
  have e : 0 ≤ E := by linarith
  unfold claryLine
  linarith only [h,show 0 ≤ (2*E+9)*i*(i:ℝ) by positivity]

lemma clary_delta {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) {E : ℝ} (p : 1 ≤ E)
    (u : ClaryEstimate f E) (N : ℕ) (t : 1 ≤ H) :
    ∑ k ∈ range N, |claryS f 0 (k+1) - claryS f 0 k| ≤
      claryLine (claryW f N) E H + E := by
  have a (k : ℕ) : 2*|claryS f 0 (k+1) - claryS f 0 k| ≤
      |claryS f 1 k - claryS f 0 k| + |claryR f 0 (k+1)| + |claryR f 0 k| := by
    rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← abs_mul,abs_le]
    have w (x : ℝ) := abs_le.mp (le_refl |x|)
    constructor <;> linarith only [clary_identity f 0 k,
      w (claryS f 1 k - claryS f 0 k),w (claryR f 0 (k+1)),w (claryR f 0 k)]
  have l := sum_le_sum (s:=range N) fun k _ => a k
  rw [← mul_sum,sum_add_distrib,sum_add_distrib] at l
  have v := clary_diff b p u N t t
  rw [Nat.cast_one,mul_one,claryL] at v
  linarith only [v,l,u 0 N,clary_shift f u 0 N,clary_line (clary_nonneg f N) p H]

end CollatzConjecture.Ceiling.OctaveDirectionBalance

namespace CollatzConjecture.Ceiling.OctaveDirectionBalance
open Finset Filter Topology OrientedHarmonicMass SwitchingCrossings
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/-- Translation of the binary clock costs the sum of the one-step
errors and a bounded endpoint for each step. -/
lemma clary_translate {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) {E : ℝ} (p : 1 ≤ E)
    (u : ClaryEstimate f E) (N : ℕ) (t : 1 ≤ H) (i : ℕ) :
    ∑ k ∈ range N, |claryS f 0 (k+i) - claryS f 0 k| ≤
      (claryLine (claryW f N) E H + E + 4)*i := by
  induction i with
  | zero => simp
  | succ i ih =>
    let d := fun k => |claryS f 0 (k+i) - claryS f 0 k|
    have v := sum_range_succ' d N
    rw [sum_range_succ] at v
    have q : ∑ k ∈ range N, d (k+1) ≤ (∑ k ∈ range N, d k) + 4 := by
      have a : d N ≤ 4 :=
        (abs_sub _ _).trans (by linarith only [clary_bound b 0 (N+i),clary_bound b 0 N])
      have z : 0 ≤ d 0 := abs_nonneg _
      linarith only [a,z,v]
    have a (k : ℕ) : |claryS f 0 (k+i.succ) - claryS f 0 k| ≤
        d (k+1) + |claryS f 0 (k+1) - claryS f 0 k| := by
      rw [show k+i.succ=k+1+i by omega]
      exact abs_sub_le _ _ _
    have w := sum_le_sum (s:=range N) fun k _ => a k
    rw [sum_add_distrib] at w
    rw [Nat.cast_succ]
    linarith only [ih,q,w,clary_delta b p u N t]

end CollatzConjecture.Ceiling.OctaveDirectionBalance

namespace CollatzConjecture.Ceiling.OctaveDirectionBalance
open Finset Filter Topology OrientedHarmonicMass SwitchingCrossings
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/-- Sum pointwise linearization costs along a rectangular path. -/
lemma clary_path (Y : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (N J : ℕ) {B : ℝ}
    (b : ∀ i < J, (∑ k ∈ range N, |Y (i+1) k - Y i k - s k|) ≤ B) :
    ∑ k ∈ range N, |Y J k - Y 0 k - J*s k| ≤ J*B := by
  calc _ ≤ ∑ k ∈ range N, ∑ i ∈ range J, |Y (i+1) k - Y i k - s k| := by
          refine sum_le_sum fun k _ => ?_
          have h := abs_sum_le_sum_abs (fun i => Y (i+1) k - Y i k - s k) (range J)
          rw [sum_sub_distrib,sum_range_sub (fun i => Y i k),sum_const,card_range,nsmul_eq_mul] at h
          exact h
       _ ≤ _ := by
          rw [sum_comm]
          simpa only [card_range,nsmul_eq_mul] using
            (sum_le_card_nsmul (range J) _ B (fun i e => b i (mem_range.mp e)))

lemma clary_vertical {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) {E : ℝ} (p : 1 ≤ E)
    (u : ClaryEstimate f E) (N : ℕ) (t : 1 ≤ H) (q : ℕ) (l : q ≤ H) :
    ∑ k ∈ range N, |claryY f q k - claryY f 0 k - q*(2*claryS f 0 k)| ≤
      q*(2*claryLine (claryW f N) E H*q + E) := by
  refine clary_path (claryY f) (fun k => 2*claryS f 0 k) _ _ ?_
  intro i e
  have a (k : ℕ) : |claryY f (i+1) k - claryY f i k - 2*claryS f 0 k| ≤
      2*|claryS f i k - claryS f 0 k| + |claryR f i k| := by
    have d : claryY f (i+1) k - claryY f i k - 2*claryS f 0 k =
        2*(claryS f i k - claryS f 0 k) - claryR f i k := by unfold claryS claryR;ring
    rw [d]
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have w := sum_le_sum (s:=range N) fun k _ => a k
  rw [sum_add_distrib,← mul_sum] at w
  have v := clary_diff b p u N t (e.le.trans l)
  rw [claryL,zero_add] at v
  have z := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr e.le)
    (clary_line (clary_nonneg f N) p H)
  linarith only [w,v,z,u i N]

end CollatzConjecture.Ceiling.OctaveDirectionBalance

namespace CollatzConjecture.Ceiling.OctaveDirectionBalance
open Finset Filter Topology OrientedHarmonicMass SwitchingCrossings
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

lemma clary_horizontal {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) {E : ℝ} (p : 1 ≤ E)
    (u : ClaryEstimate f E) (N : ℕ) (t : 1 ≤ H) (r : ℕ) :
    ∑ k ∈ range N, |claryY f 0 (k+r) - claryY f 0 k - r*claryS f 0 k| ≤
      r*((claryLine (claryW f N) E H + E + 4)*r) := by
  refine clary_path (fun i k => claryY f 0 (k+i)) (claryS f 0) _ _ ?_
  intro i e
  have q := clary_translate b p u N t i
  have a : 0 ≤ claryLine (claryW f N) E H + E + 4 := by
    linarith only [p,clary_line (clary_nonneg f N) p H]
  exact q.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e.le) a)

lemma clary_log (t : ℕ) :
    ∃ r : ℕ, r ≤ 5*t ∧ (2:ℝ)^r ≤ 3^(3*t) ∧ (3:ℝ)^(3*t) ≤ 2^(r+1) := by
  let r := Nat.log 2 (3^(3*t))
  have a : 2^r ≤ 3^(3*t) := Nat.pow_log_le_self _ (by positivity)
  have b : 3^(3*t) ≤ (2:ℕ)^(5*t) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) t
  refine ⟨r,?_,by exact_mod_cast a,?_⟩
  · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (a.trans b)
  exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3^(3*t))).le

end CollatzConjecture.Ceiling.OctaveDirectionBalance

namespace CollatzConjecture.Ceiling.OctaveDirectionBalance
open Finset Filter Topology OrientedHarmonicMass SwitchingCrossings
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

lemma clary_gap {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) (N : ℕ)
    (a : (2:ℝ)^r ≤ 3^q) (d : (3:ℝ)^q ≤ 2^(r+1)) :
    ∑ k ∈ range N, |claryY f q k - claryY f 0 (k+r)| ≤ claryW f N + 2*r := by
  let F := fun i : ℕ => shisoW (shisoAbs f) (2^i)
  have w (k : ℕ) : |claryY f q k - claryY f 0 (k+r)| ≤ F (k+r) := by
    have u : 2^(k+r) ≤ claryX q k := by
      rw [claryX,pow_add,mul_comm]
      exact mul_le_mul_of_nonneg_right a (by positivity)
    have v : claryX q k ≤ 2*2^(k+r) := by
      rw [claryX,pow_add (2:ℝ) k r,mul_comm ((2:ℝ)^k),← mul_assoc,← pow_succ']
      exact mul_le_mul_of_nonneg_right d (by positivity)
    rw [claryY,claryY,clary_zero,← Hsum_eq_Hprefix_sub f u]
    exact (shiso_abs ..).trans (Hsum_mono_interval (h:=shisoAbs f)
      (fun _ => abs_nonneg _) le_rfl v)
  have h : ∑ k ∈ range N, F (k+r) ≤ claryW f (N+r) := by
    simp_rw [add_comm _ r]
    unfold claryW
    rw [sum_range_add]
    exact le_add_of_nonneg_left (sum_nonneg (fun _ _ =>
      Hsum_nonneg (h:=shisoAbs f) (fun _ => abs_nonneg _) _ _))
  exact (sum_le_sum (fun k _ => w k)).trans (h.trans (clary_append b N r))

end CollatzConjecture.Ceiling.OctaveDirectionBalance

namespace CollatzConjecture.Ceiling.OctaveDirectionBalance
open Finset Filter Topology OrientedHarmonicMass SwitchingCrossings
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

lemma clary_compare (A B C S t q r : ℝ) (p : 0 ≤ t) (h : t ≤ 2*q-r) :
    t*|S| ≤ |A-C| + |A-B-q*(2*S)| + |C-B-r*S| := by
  refine le_trans (mul_le_mul_of_nonneg_right h (abs_nonneg S)) ?_
  rw [← abs_of_nonneg (p.trans h),← abs_mul,abs_le]
  have u (x : ℝ) := abs_le.mp (le_refl |x|)
  constructor <;> linarith only [u (A-C),u (A-B-q*(2*S)),u (C-B-r*S)]

noncomputable def clarySkew (f : ℕ → ℝ) (N : ℕ) :=
  ∑ k ∈ range N, |claryS f 0 k|

theorem clary_transport {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) {E : ℝ} (p : 1 ≤ E)
    (u : ClaryEstimate f E) (N : ℕ) (s : 1 ≤ H) (l : 3*t ≤ H) :
    (t:ℝ)*clarySkew f N ≤ claryW f N + 10*t +
      3*t*(2*claryLine (claryW f N) E H*(3*t)+E) +
      (5*t)*((claryLine (claryW f N) E H+E+4)*(5*t)) := by
  obtain ⟨r,h,a,d⟩ := clary_log t
  have v := clary_vertical b p u N s (3*t) l
  have z := clary_horizontal b p u N s r
  have g := clary_gap b N a d
  have hr : (r:ℝ) ≤ 5*t := by exact_mod_cast h
  have e : (t:ℝ) ≤ 2*((3*t:ℕ):ℝ)-r := by push_cast;linarith
  have y := sum_le_sum (s:=range N) fun k _ => clary_compare (claryY f (3*t) k)
    (claryY f 0 k) (claryY f 0 (k+r)) (claryS f 0 k) _ _ _ (by positivity) e
  rw [← mul_sum,sum_add_distrib,sum_add_distrib] at y
  have w := y.trans (add_le_add (add_le_add g v) z)
  unfold clarySkew
  push_cast at w
  have hu := clary_line (clary_nonneg f N) p H
  have : 0 ≤ E := by linarith
  refine w.trans ?_
  have t₀ : 0 ≤ claryLine (claryW f N) E H + E + 4 := by linarith
  exact add_le_add (add_le_add (add_le_add le_rfl (by linarith only [hr])) le_rfl)
    (mul_le_mul hr (mul_le_mul_of_nonneg_left hr t₀) (by positivity) (by positivity))

end CollatzConjecture.Ceiling.OctaveDirectionBalance

namespace CollatzConjecture.Ceiling.OctaveDirectionBalance
open Finset Filter Topology OrientedHarmonicMass SwitchingCrossings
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

lemma clary_price {w e t D : ℝ} (p : 0 ≤ w) (a : 1 ≤ e) (l : 1 ≤ t)
    (b : D = (2*w+4*(100*t^2))/(100*t^2)+(2*e+9)*(100*t^2)) :
    w + 10*t + 3*t*(2*D*(3*t)+e) + 5*t*((D+e+4)*(5*t)) ≤ 2*w+48000*e*t^4 := by
  have t0 : 0 < t := by linarith
  have e0 : 0 ≤ e := by linarith
  have d : D*(100*t^2) = 2*w+4*(100*t^2)+(2*e+9)*(100*t^2)^2 := by
    rw [b,add_mul,div_mul_cancel₀ _ (by positivity)]
    ring
  have v := pow_le_pow_right₀ l (by decide : 2 ≤ 4)
  have z : t ≤ t^2 := by simpa only [pow_one] using pow_le_pow_right₀ l (by decide : 1 ≤ 2)
  have m := le_mul_of_one_le_left (show 0 ≤ t^4 by positivity) a
  linarith only [p,d,v,z,m,mul_le_mul_of_nonneg_left v e0,
    mul_le_mul_of_nonneg_left z e0,show 0 ≤ e*t^4 by positivity]

/-- Absolute signed discrepancies are uniformly sublinear in the total
unsigned mass. No assumption on how fast the latter grows is needed. -/
theorem clary_skew {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) {E : ℝ} (p : 1 ≤ E)
    (u : ClaryEstimate f E) (N : ℕ) (s : 1 ≤ t) :
    (t:ℝ)*clarySkew f N ≤ 2*claryW f N + 48000*E*(t:ℝ)^4 := by
  have a : 3*t ≤ 100*t^2 := by nlinarith
  have d := clary_transport b p u N (show 1 ≤ 100*t^2 by omega) a
  refine d.trans (clary_price (clary_nonneg ..) p (by exact_mod_cast s) ?_)
  unfold claryLine
  push_cast
  rfl

end CollatzConjecture.Ceiling.OctaveDirectionBalance

namespace CollatzConjecture.Ceiling.OctaveDirectionBalance
open Finset Filter Topology OrientedHarmonicMass SwitchingCrossings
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

lemma clary_quarter {w a e : ℝ} (p : 0 ≤ w) (u : 1 ≤ e)
    (b : ∀ t : ℕ, 1 ≤ t → (t:ℝ)*a ≤ 2*w+48000*e*(t:ℝ)^4) :
    a ≤ 400000*e*(1+w)^(3/4:ℝ) := by
  let r := (1+w)^(1/4:ℝ)
  have f : 1 ≤ r := Real.one_le_rpow (by linarith) (by norm_num)
  have g : 0 < r := by linarith
  have h : r^4 = 1+w := by
    unfold r
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have d : r^3 = (1+w)^(3/4:ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  let t := ⌈r⌉₊
  have c : r ≤ t := Nat.le_ceil _
  have y : 1 ≤ t := by exact_mod_cast f.trans c
  have z : (t:ℝ) ≤ 2*r := by
    have v := Nat.ceil_lt_add_one g.le
    change (⌈r⌉₊:ℝ) ≤ _
    linarith
  have o := pow_le_pow_left₀ (Nat.cast_nonneg t) z 3
  have s := mul_le_mul_of_nonneg_left o (by linarith : 0 ≤ e)
  rw [← d]
  refine le_of_mul_le_mul_left ?_ (show 0 < (t:ℝ) by linarith)
  have m := mul_le_mul_of_nonneg_right c (show 0 ≤ r^3 by positivity)
  have l := le_mul_of_one_le_left (show 0 ≤ r^3 by positivity) u
  linarith only [b t y,h,m,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg t),
    mul_le_mul_of_nonneg_left s (Nat.cast_nonneg t),show 0 ≤ r^3*t by positivity]

end CollatzConjecture.Ceiling.OctaveDirectionBalance

namespace CollatzConjecture.Ceiling.OctaveDirectionBalance
open Finset Filter Topology OrientedHarmonicMass SwitchingCrossings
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

noncomputable def claryFull (g : ℕ → Bool) (P Q : AffineForm) (N : ℕ) :=
  ∑ k ∈ range N, (shisoPay g P Q k + shisoPay g Q P k)

noncomputable def claryLoss (g : ℕ → Bool) (P Q : AffineForm) (N : ℕ) :=
  ∑ k ∈ range N, |shisoPay g P Q k - shisoPay g Q P k|

lemma clary_full (g : ℕ → Bool) (P Q : AffineForm) (N : ℕ) :
    claryW (shisoSign g P Q) N = claryFull g P Q N := by
  simp only [claryW,shiso_both,claryFull]

lemma clary_loss (g : ℕ → Bool) (P Q : AffineForm) (N : ℕ) :
    clarySkew (shisoSign g P Q) N = claryLoss g P Q N := by
  simp only [clarySkew,clary_s,clary_zero,shiso_imbalance,claryLoss]

/-- Every prefix. The additive cost of choosing the direction separately
in every octave is sublinear in the total weight of disagreements. -/
theorem clary_affine {g : ℕ → Bool} (hd : HasFinDefects g) (P Q : AffineForm) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N, claryLoss g P Q N ≤ B*(1+claryFull g P Q N)^(3/4:ℝ) := by
  obtain ⟨E,p,u⟩ := clary_estimate hd P Q
  refine ⟨400000*E,by linarith,?_⟩
  intro N
  rw [← clary_full,← clary_loss]
  exact clary_quarter (clary_nonneg ..) p (fun _ s => clary_skew (shiso_sign g P Q) p u N s)

end CollatzConjecture.Ceiling.OctaveDirectionBalance

namespace CollatzConjecture.Ceiling.OctaveDirectionBalance
open Finset Filter Topology OrientedHarmonicMass SwitchingCrossings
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

noncomputable def claryPick (g : ℕ → Bool) (P Q : AffineForm) (c : ℕ → Bool) (N : ℕ) :=
  ∑ k ∈ range N, if c k then shisoPay g P Q k else shisoPay g Q P k

lemma clary_pick (g : ℕ → Bool) (P Q : AffineForm) (c : ℕ → Bool) (N : ℕ) :
    |2*claryPick g P Q c N - claryFull g P Q N| ≤ claryLoss g P Q N := by
  rw [claryPick,claryFull,claryLoss,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun k _ => ?_)
  cases c k
  · simp only [Bool.false_eq_true,↓reduceIte]
    rw [show 2*shisoPay g Q P k-(shisoPay g P Q k+shisoPay g Q P k) =
        -(shisoPay g P Q k-shisoPay g Q P k) by ring,abs_neg]
  simp only [↓reduceIte]
  congr 1
  ring

lemma clary_grow {g : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect g D₀)
    (u : HasPosUpperDensity g true) (v : HasPosUpperDensity g false)
    {P Q : AffineForm} (h : P.norm ≠ Q.norm) :
    Tendsto (claryFull g P Q) atTop atTop := by
  have t := (not_summable_iff_tendsto_nat_atTop_of_nonneg (shiso_weight g P Q 0)).mp
    (shiso_diverges hg u v h le_rfl (by norm_num))
  refine tendsto_atTop_mono (fun N => ?_) t
  unfold claryFull
  refine sum_le_sum fun k _ => ?_
  rw [shisoWeight,Real.rpow_zero,div_one]
  exact (min_le_left _ _).trans (le_add_of_nonneg_right (shiso_pay ..))

end CollatzConjecture.Ceiling.OctaveDirectionBalance

namespace CollatzConjecture.Ceiling.OctaveDirectionBalance
open Finset Filter Topology OrientedHarmonicMass SwitchingCrossings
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/-- The selected orientation may be chosen anew for every cutoff N
and every octave k, even with full knowledge of both masses. -/
theorem clary_half {g : ℕ → Bool} (hd : HasFinDefects g) {P Q : AffineForm}
    (l : Tendsto (claryFull g P Q) atTop atTop) (c : ℕ → ℕ → Bool) :
    Tendsto (fun N => claryPick g P Q (c N) N / claryFull g P Q N)
      atTop (𝓝 (1/2)) := by
  obtain ⟨E,p,u⟩ := clary_estimate hd P Q
  refine Metric.tendsto_nhds.mpr fun ε a => ?_
  obtain ⟨t,z⟩ := exists_nat_gt (2/ε)
  have w := (div_lt_iff₀ a).mp z
  have y : 1 ≤ t := by
    have d : 0 < (t:ℝ) := lt_trans (by positivity) z
    exact_mod_cast d
  filter_upwards [l.eventually (eventually_gt_atTop (48000*E*(t:ℝ)^4)),
    l.eventually (eventually_gt_atTop 0)] with N h v
  have e := clary_skew (shiso_sign g P Q) p u N y
  rw [clary_loss,clary_full] at e
  have q := mul_le_mul_of_nonneg_left (clary_pick g P Q (c N) N) (Nat.cast_nonneg t)
  have m : |2*claryPick g P Q (c N) N - claryFull g P Q N| <
      ε*(2*claryFull g P Q N) := by
    refine lt_of_mul_lt_mul_left ?_ (Nat.cast_nonneg t)
    linarith only [e,h,q,mul_lt_mul_of_pos_right w v,v]
  rw [Real.dist_eq,div_sub_div _ _ v.ne' (by norm_num : (2:ℝ) ≠ 0),abs_div,
    abs_of_pos (by positivity : 0 < claryFull g P Q N * 2),div_lt_iff₀ (by positivity),
    mul_comm (claryPick ..),mul_one,mul_comm (claryFull ..)]
  exact m

end CollatzConjecture.Ceiling.OctaveDirectionBalance
