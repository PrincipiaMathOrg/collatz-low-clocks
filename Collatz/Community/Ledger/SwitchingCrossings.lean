import Collatz.Community.Ledger.CumulativeSquareRoot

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
# Allow the cheaper direction to switch at each dyadic octave

Build on Hart's flux_cancellation in the community AffineCriterionFlux,
OrientedHarmonicMass, and CumulativeSquareRoot. The integer bins in
this file are (2^k, 2^(k+1)].

* shiso_step and shiso_sum. For any signed |f| <= 1, use three values
  of the project flux per octave to telescope away the contributions
  from any excess of one sign over the other.
* shiso_total. For any finitely defective Boolean label and any affine
  pair, total harmonic disagreement is at most B plus 26 times the
  sum of the cheaper directional masses, at every cutoff. No assumption
  about the rate of decay, the two densities or the normalizations.
* shiso_exceed and shiso_diverges. For distinct normalizations and both
  colours of positive upper density, even the sum of octave minima
  is not O(k^p) for 0 <= p < 1/2. Discounting each such minimum by
  (k+1)^p still leaves a divergent series.

Neither an endpoint nor an arithmetic upper bound is asserted.
-/

namespace CollatzConjecture.Ceiling.SwitchingCrossings
open Finset Filter Topology OrientedHarmonicMass CumulativeSquareRoot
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

/-- Three cuts of one dyadic octave. Hsum uses left-open intervals. -/
noncomputable def shisoA (f : ℕ → ℝ) (x : ℝ) := Hsum f x (9*x/8)
noncomputable def shisoB (f : ℕ → ℝ) (x : ℝ) := Hsum f (9*x/8) (3*x/2)
noncomputable def shisoC (f : ℕ → ℝ) (x : ℝ) := Hsum f (3*x/2) (2*x)
noncomputable def shisoW (f : ℕ → ℝ) (x : ℝ) := Hsum f x (2*x)

noncomputable def shisoAbs (f : ℕ → ℝ) (n : ℕ) := |f n|

noncomputable def shisoM (f : ℕ → ℝ) (x : ℝ) :=
  shisoW (shisoAbs f) x - |shisoW f x|

lemma shiso_abs (f : ℕ → ℝ) (x y : ℝ) :
    |Hsum f x y| ≤ Hsum (shisoAbs f) x y := by
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  simp only [shisoAbs,abs_div,Nat.abs_cast,Hsum]

lemma shiso_pos (f : ℕ → ℝ) (x : ℝ) : 0 ≤ shisoM f x :=
  sub_nonneg.mpr (shiso_abs ..)

lemma shiso_cut (f : ℕ → ℝ) {x : ℝ} (p : 0 ≤ x) :
    shisoW f x = shisoA f x + shisoB f x + shisoC f x := by
  unfold shisoW shisoA shisoB shisoC
  rw [← Hsum_add f (by linarith : x ≤ 9*x/8) (by linarith : 9*x/8 ≤ 3*x/2)]
  exact Hsum_add _ (by linarith) (by linarith)

lemma shiso_piece (f : ℕ → ℝ) (x : ℝ) :
    0 ≤ shisoA (shisoAbs f) x ∧ 0 ≤ shisoB (shisoAbs f) x ∧
    0 ≤ shisoC (shisoAbs f) x :=
  ⟨Hsum_nonneg (fun _ => abs_nonneg _) _ _,Hsum_nonneg (fun _ => abs_nonneg _) _ _,
    Hsum_nonneg (fun _ => abs_nonneg _) _ _⟩

end CollatzConjecture.Ceiling.SwitchingCrossings

namespace CollatzConjecture.Ceiling.SwitchingCrossings
open Finset Filter Topology OrientedHarmonicMass CumulativeSquareRoot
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

/-- The project flux at three pivots. x is the start of the PREVIOUS
octave. These identities are signed. -/
lemma shiso_left (f : ℕ → ℝ) {x : ℝ} (p : 0 ≤ x) :
    shisoW f x = shisoA f (2*x) + shisoB f (2*x) + fluxR f (2*x) := by
  unfold shisoW shisoA shisoB fluxR
  rw [← Hsum_add f (by linarith : 2*x ≤ 9*(2*x)/8)
    (by linarith : 9*(2*x)/8 ≤ 3*(2*x)/2),mul_div_cancel_left₀ x (two_ne_zero : (2:ℝ) ≠ 0)]
  ring

lemma shiso_middle (f : ℕ → ℝ) {x : ℝ} (p : 0 ≤ x) :
    shisoW f (2*x) =
      2*shisoC f (2*x) + shisoA f (2*(2*x)) - shisoC f x + fluxR f (3*x) := by
  unfold shisoW shisoA shisoC
  rw [fluxR_eq_Hprefix f (by linarith),Hsum_eq_Hprefix_sub f (by linarith : 2*x ≤ 2*(2*x)),
    Hsum_eq_Hprefix_sub f (by linarith : 3*(2*x)/2 ≤ 2*(2*x)),
    Hsum_eq_Hprefix_sub f (by linarith : 2*(2*x) ≤ 9*(2*(2*x))/8),
    Hsum_eq_Hprefix_sub f (by linarith : 3*x/2 ≤ 2*x)]
  ring_nf

lemma shiso_right (f : ℕ → ℝ) {x : ℝ} (p : 0 ≤ x) :
    shisoW f (2*x) =
      2*shisoB f (2*x) + shisoC f (2*x) + Hsum f (3*(2*x)/2) (27*x/8)
        - shisoB f x - shisoC f x + fluxR f (9*x/4) := by
  unfold shisoW shisoB shisoC
  rw [fluxR_eq_Hprefix f (by linarith),Hsum_eq_Hprefix_sub f (by linarith : 2*x ≤ 2*(2*x)),
    Hsum_eq_Hprefix_sub f (by linarith : 9*(2*x)/8 ≤ 3*(2*x)/2),
    Hsum_eq_Hprefix_sub f (by linarith : 3*(2*x)/2 ≤ 2*(2*x)),
    Hsum_eq_Hprefix_sub f (by linarith : 3*(2*x)/2 ≤ 27*x/8),
    Hsum_eq_Hprefix_sub f (by linarith : 9*x/8 ≤ 3*x/2),
    Hsum_eq_Hprefix_sub f (by linarith : 3*x/2 ≤ 2*x)]
  ring_nf

end CollatzConjecture.Ceiling.SwitchingCrossings

namespace CollatzConjecture.Ceiling.SwitchingCrossings
open Finset Filter Topology OrientedHarmonicMass CumulativeSquareRoot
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

lemma shiso_a (f : ℕ → ℝ) (x : ℝ) :
    |shisoA f x| ≤ shisoA (shisoAbs f) x := shiso_abs ..

lemma shiso_b (f : ℕ → ℝ) (x : ℝ) :
    |shisoB f x| ≤ shisoB (shisoAbs f) x := shiso_abs ..

lemma shiso_c (f : ℕ → ℝ) (x : ℝ) :
    |shisoC f x| ≤ shisoC (shisoAbs f) x := shiso_abs ..

lemma shiso_one (f : ℕ → ℝ) {x : ℝ} (p : 0 ≤ x) :
    shisoC (shisoAbs f) (2*x) ≤
      shisoW (shisoAbs f) (2*x) - shisoW (shisoAbs f) x + shisoM f x + |fluxR f (2*x)| := by
  have t := abs_le.mpr (show
      -(shisoA (shisoAbs f) (2*x) + shisoB (shisoAbs f) (2*x) + |fluxR f (2*x)|) ≤ shisoW f x ∧
      shisoW f x ≤ shisoA (shisoAbs f) (2*x) + shisoB (shisoAbs f) (2*x) + |fluxR f (2*x)| from by
    constructor <;> linarith only [shiso_left f p,abs_le.mp (shiso_a f (2*x)),
      abs_le.mp (shiso_b f (2*x)),abs_le.mp (le_refl |fluxR f (2*x)|)])
  unfold shisoM
  linarith only [t,shiso_cut (shisoAbs f) (show 0 ≤ 2*x by positivity)]

lemma shiso_two (f : ℕ → ℝ) {x : ℝ} (p : 0 ≤ x) :
    shisoB (shisoAbs f) (2*x) ≤
      shisoA (shisoAbs f) (2*(2*x)) - shisoA (shisoAbs f) (2*x) +
      shisoC (shisoAbs f) x + shisoC (shisoAbs f) (2*x) + shisoM f (2*x) + |fluxR f (3*x)| := by
  have t : |shisoW f (2*x)| ≤ 2*shisoC (shisoAbs f) (2*x) + shisoA (shisoAbs f) (2*(2*x)) +
      shisoC (shisoAbs f) x + |fluxR f (3*x)| := by
    rw [abs_le]
    constructor <;> linarith only [shiso_middle f p,abs_le.mp (shiso_a f (2*(2*x))),
      abs_le.mp (shiso_c f x),abs_le.mp (shiso_c f (2*x)),abs_le.mp (le_refl |fluxR f (3*x)|)]
  unfold shisoM
  linarith only [t,shiso_cut (shisoAbs f) (show 0 ≤ 2*x by positivity)]

end CollatzConjecture.Ceiling.SwitchingCrossings

namespace CollatzConjecture.Ceiling.SwitchingCrossings
open Finset Filter Topology OrientedHarmonicMass CumulativeSquareRoot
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

lemma shiso_three (f : ℕ → ℝ) {x : ℝ} (p : 0 ≤ x) :
    shisoW (shisoAbs f) (2*x) ≤
      shisoB (shisoAbs f) x + shisoC (shisoAbs f) x +
      2*shisoB (shisoAbs f) (2*x) + 2*shisoC (shisoAbs f) (2*x) +
      shisoM f (2*x) + |fluxR f (9*x/4)| := by
  have q : |Hsum f (3*(2*x)/2) (27*x/8)| ≤ shisoC (shisoAbs f) (2*x) :=
    (shiso_abs ..).trans (Hsum_mono_interval (h:=shisoAbs f) (fun _ => abs_nonneg _)
      le_rfl (by linarith))
  have t : |shisoW f (2*x)| ≤ shisoB (shisoAbs f) x + shisoC (shisoAbs f) x +
      2*shisoB (shisoAbs f) (2*x) + 2*shisoC (shisoAbs f) (2*x) + |fluxR f (9*x/4)| := by
    rw [abs_le]
    constructor <;> linarith only [shiso_right f p,abs_le.mp (shiso_b f x),
      abs_le.mp (shiso_c f x),abs_le.mp (shiso_b f (2*x)),abs_le.mp (shiso_c f (2*x)),
      abs_le.mp q,abs_le.mp (le_refl |fluxR f (9*x/4)|)]
  unfold shisoM
  linarith only [t]

noncomputable def shisoU (f : ℕ → ℝ) (x : ℝ) :=
  9*shisoW (shisoAbs f) x + 3*shisoA (shisoAbs f) (2*x) -
    shisoB (shisoAbs f) x - 4*shisoC (shisoAbs f) x

noncomputable def shisoE (f : ℕ → ℝ) (x : ℝ) :=
  9*|fluxR f (2*x)| + 3*|fluxR f (3*x)| + |fluxR f (9*x/4)|

/-- All three pivots telescope, with no restriction on the cheaper
direction from one octave to the next. -/
theorem shiso_step (f : ℕ → ℝ) {x : ℝ} (p : 0 ≤ x) :
    shisoW (shisoAbs f) (2*x) ≤ shisoU f (2*x) - shisoU f x +
      9*shisoM f x + 4*shisoM f (2*x) + shisoE f x := by
  unfold shisoU shisoE
  linarith only [shiso_one f p,shiso_two f p,shiso_three f p]

end CollatzConjecture.Ceiling.SwitchingCrossings

namespace CollatzConjecture.Ceiling.SwitchingCrossings
open Finset Filter Topology OrientedHarmonicMass CumulativeSquareRoot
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

lemma shiso_bound {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) {x : ℝ} (p : 0 < x) :
    shisoW (shisoAbs f) x ≤ 2 := by
  have t := (marj_dilate (fun _ => true) p (show (1:ℝ) ≤ 2 by norm_num)).2
  rw [← Hsum_eq_Hprefix_sub _ (show x ≤ 2*x by linarith)] at t
  refine le_trans ?_ t
  unfold shisoW Hsum
  apply sum_le_sum
  intro i _
  exact div_le_div_of_nonneg_right (show shisoAbs f i ≤ ind true from b i) (by positivity)

lemma shiso_potential {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) {x : ℝ} (p : 0 < x) :
    0 ≤ shisoU f x ∧ shisoU f x ≤ 24 := by
  have q : 0 < 2*x := by positivity
  unfold shisoU
  constructor <;> linarith only [shiso_cut (shisoAbs f) p.le,shiso_cut (shisoAbs f) q.le,
    shiso_bound b p,shiso_bound b q,shiso_piece f x,shiso_piece f (2*x)]

lemma shiso_end {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) {x : ℝ} (p : 0 < x) :
    shisoM f x ≤ 2 :=
  (sub_le_self _ (abs_nonneg _)).trans (shiso_bound b p)

end CollatzConjecture.Ceiling.SwitchingCrossings

namespace CollatzConjecture.Ceiling.SwitchingCrossings
open Finset Filter Topology OrientedHarmonicMass CumulativeSquareRoot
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

/-- A deterministic comparison for any signed function bounded by one.
The only error apart from the two boundaries is a nonnegative sum of
three absolute fluxes at each scale. -/
theorem shiso_sum {f : ℕ → ℝ} (b : ∀ n, |f n| ≤ 1) (N : ℕ) :
    ∑ i ∈ range N, shisoW (shisoAbs f) (2^i) ≤
      34 + 13*(∑ i ∈ range N, shisoM f (2^i)) + ∑ i ∈ range N, shisoE f (2^i) := by
  let F := fun i : ℕ => shisoW (shisoAbs f) (2^i)
  let M := fun i : ℕ => shisoM f (2^i)
  let U := fun i : ℕ => shisoU f (2^i)
  have t (i : ℕ) : F (i+1) ≤ U (i+1) - U i + 9*M i + 4*M (i+1) + shisoE f (2^i) := by
    dsimp only [F,M,U]
    rw [pow_succ']
    exact shiso_step f (by positivity)
  have a := sum_le_sum (s:=range N) fun i _ => t i
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_range_sub] at a
  have v := sum_range_succ' F N
  have w := sum_range_succ' M N
  rw [sum_range_succ] at v w
  have q : 0 ≤ F N := Hsum_nonneg (h:=shisoAbs f) (fun _ => abs_nonneg _) _ _
  have j : F 0 ≤ 2 := shiso_bound b (by positivity)
  have r : 0 ≤ M 0 := shiso_pos ..
  have s : M N ≤ 2 := shiso_end b (by positivity)
  have u : U N ≤ 24 := (shiso_potential b (by positivity)).2
  have z : 0 ≤ U 0 := (shiso_potential b (by positivity)).1
  change ∑ i ∈ range N, F i ≤ 34+13*(∑ i ∈ range N, M i)+∑ i ∈ range N, shisoE f (2^i)
  linarith only [v,w,q,j,r,s,u,z,a]

end CollatzConjecture.Ceiling.SwitchingCrossings

namespace CollatzConjecture.Ceiling.SwitchingCrossings
open Finset Filter Topology OrientedHarmonicMass CumulativeSquareRoot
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

noncomputable def shisoSign (g : ℕ → Bool) (P Q : AffineForm) (n : ℕ) :=
  marjPull g P n - marjPull g Q n

lemma shiso_sign (g : ℕ → Bool) (P Q : AffineForm) (n : ℕ) :
    |shisoSign g P Q n| ≤ 1 := by
  unfold shisoSign marjPull
  cases g (P.evalNat n) <;> cases g (Q.evalNat n) <;> norm_num [ind]

lemma shiso_cancel {g : ℕ → Bool} (hd : HasFinDefects g) (P Q : AffineForm)
    {c : ℝ} (hc : 1 ≤ c) :
    Summable (fun k : ℕ => |fluxR (shisoSign g P Q) (c*2^k)|) := by
  obtain ⟨C,hC,X,hX,t⟩ := flux_cancellation hd
    (oddModEquidist_of_transfer transfer_decay hd) P Q 2
  have v := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have f : Summable (fun k : ℕ => 1/(k:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  refine Summable.of_norm_bounded_eventually (f.mul_left (C/(Real.log 2)^2)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [v.eventually (eventually_ge_atTop X)] with k h
  have r : (2:ℝ)^k ≤ c*2^k := le_mul_of_one_le_left (by positivity) hc
  change ‖|fluxR (fun n => marjPull g P n - marjPull g Q n) (c*2^k)|‖ ≤ _
  rw [Real.norm_eq_abs,abs_abs,fluxR_sub_fn]
  refine (t _ (h.trans r)).trans ?_
  calc _ ≤ C/(Real.log ((2:ℝ)^k))^2 := by
            have := Real.log_pos (show (1:ℝ) < 2^k by linarith)
            gcongr
       _ = _ := by rw [Real.log_pow,mul_pow];ring

theorem shiso_error {g : ℕ → Bool} (hd : HasFinDefects g) (P Q : AffineForm) :
    Summable (fun k : ℕ => shisoE (shisoSign g P Q) (2^k)) := by
  have u := ((shiso_cancel hd P Q (by norm_num : (1:ℝ) ≤ 2)).mul_left 9).add
    ((shiso_cancel hd P Q (by norm_num : (1:ℝ) ≤ 3)).mul_left 3)
  refine (u.add (shiso_cancel hd P Q (by norm_num : (1:ℝ) ≤ 9/4))).congr (fun k => ?_)
  dsimp only [shisoE]
  rw [div_mul_eq_mul_div]

end CollatzConjecture.Ceiling.SwitchingCrossings

namespace CollatzConjecture.Ceiling.SwitchingCrossings
open Finset Filter Topology OrientedHarmonicMass CumulativeSquareRoot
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

noncomputable def shisoPay (g : ℕ → Bool) (P Q : AffineForm) (k : ℕ) :=
  ∑ n ∈ Ioc (2^k) (2^(k+1)), marjPay g P Q n

noncomputable def shisoMin (g : ℕ → Bool) (P Q : AffineForm) (k : ℕ) :=
  min (shisoPay g P Q k) (shisoPay g Q P k)

lemma shiso_pay (g : ℕ → Bool) (P Q : AffineForm) (k : ℕ) :
    0 ≤ shisoPay g P Q k := sum_nonneg fun _ _ => marj_nonneg ..

lemma shiso_min (g : ℕ → Bool) (P Q : AffineForm) (k : ℕ) :
    0 ≤ shisoMin g P Q k := le_min (shiso_pay ..) (shiso_pay ..)

lemma shiso_octave (f : ℕ → ℝ) (k : ℕ) :
    shisoW f (2^k) = ∑ n ∈ Ioc (2^k) (2^(k+1)), f n / (n:ℝ) := by
  unfold shisoW Hsum
  rw [← pow_succ']
  have e (i : ℕ) : ⌊(2:ℝ)^i⌋₊ = 2^i := by
    rw [← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_pow,Nat.floor_natCast]
  rw [e,e]

lemma shiso_both (g : ℕ → Bool) (P Q : AffineForm) (k : ℕ) :
    shisoW (shisoAbs (shisoSign g P Q)) (2^k) = shisoPay g P Q k + shisoPay g Q P k := by
  rw [shiso_octave,shisoPay,shisoPay,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold shisoAbs shisoSign marjPay marjPull
  cases g (P.evalNat n) <;> cases g (Q.evalNat n) <;> simp [ind]

lemma shiso_imbalance (g : ℕ → Bool) (P Q : AffineForm) (k : ℕ) :
    shisoW (shisoSign g P Q) (2^k) = shisoPay g P Q k - shisoPay g Q P k := by
  rw [shiso_octave,shisoPay,shisoPay,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold shisoSign marjPay marjPull
  cases g (P.evalNat n) <;> cases g (Q.evalNat n) <;> simp [ind,neg_div]

lemma shiso_cheaper (g : ℕ → Bool) (P Q : AffineForm) (k : ℕ) :
    shisoM (shisoSign g P Q) (2^k) = 2*shisoMin g P Q k := by
  rw [shisoM,shiso_both,shiso_imbalance,shisoMin]
  rcases le_total (shisoPay g P Q k) (shisoPay g Q P k) with l | l
  · rw [min_eq_left l,abs_of_nonpos (sub_nonpos.mpr l)]
    ring
  rw [min_eq_right l,abs_of_nonneg (sub_nonneg.mpr l)]
  ring

end CollatzConjecture.Ceiling.SwitchingCrossings

namespace CollatzConjecture.Ceiling.SwitchingCrossings
open Finset Filter Topology OrientedHarmonicMass CumulativeSquareRoot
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

/-- No directional consistency between octaves is needed. The coefficient
26 is absolute. The additive cost can depend on g, P and Q. -/
theorem shiso_total {g : ℕ → Bool} (hd : HasFinDefects g) (P Q : AffineForm) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N,
      (∑ k ∈ range N, (shisoPay g P Q k + shisoPay g Q P k)) ≤
        B + 26 * ∑ k ∈ range N, shisoMin g P Q k := by
  let e := fun k : ℕ => shisoE (shisoSign g P Q) (2^k)
  have p (k : ℕ) : 0 ≤ e k := by unfold e shisoE;positivity
  have t : Summable e := shiso_error hd P Q
  have w : 0 ≤ ∑' k, e k := tsum_nonneg p
  refine ⟨34 + ∑' k, e k,by positivity,?_⟩
  intro N
  have u := shiso_sum (shiso_sign g P Q) N
  simp only [shiso_both,shiso_cheaper,← mul_sum] at u
  linarith only [u,t.sum_le_tsum (range N) (fun k _ => p k)]

lemma shiso_telescope (g : ℕ → Bool) (P Q : AffineForm) (N : ℕ) :
    marjMass g P Q (2^N) ≤ 1 + ∑ k ∈ range N, shisoPay g P Q k := by
  have e (k : ℕ) : shisoPay g P Q k =
      marjMass g P Q (2^(k+1)+1) - marjMass g P Q (2^k+1) := by
    have d : 2^k ≤ (2:ℕ)^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have f : Ioc (2^k) (2^(k+1)) = Ico (2^k+1) (2^(k+1)+1) := by
      ext i
      simp only [mem_Ioc,mem_Ico]
      omega
    rw [shisoPay,f,sum_Ico_eq_sub _ (by omega)]
    rfl
  simp_rw [e]
  rw [sum_range_sub (fun k => marjMass g P Q (2^k+1)),pow_zero]
  have z : marjMass g P Q (1+1) ≤ 1 := by
    rw [marjMass,sum_range_succ,sum_range_one,marj_zero,zero_add]
    unfold marjPay
    split <;> norm_num
  have t : marjMass g P Q (2^N+1) = marjMass g P Q (2^N)+marjPay g P Q (2^N) :=
    sum_range_succ _ _
  linarith only [t,z,marj_nonneg g P Q (2^N)]

end CollatzConjecture.Ceiling.SwitchingCrossings

namespace CollatzConjecture.Ceiling.SwitchingCrossings
open Finset Filter Topology OrientedHarmonicMass CumulativeSquareRoot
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

lemma shiso_cost {g : ℕ → Bool} (hd : HasFinDefects g) (P Q : AffineForm) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N,
      marjMass g P Q (2^N) ≤ B + 26 * ∑ k ∈ range N, shisoMin g P Q k := by
  obtain ⟨B,h,t⟩ := shiso_total hd P Q
  refine ⟨B+1,by positivity,?_⟩
  intro N
  have v := t N
  rw [sum_add_distrib] at v
  have p := sum_nonneg (s:=range N) fun i _ => shiso_pay g Q P i
  linarith only [v,p,shiso_telescope g P Q N]

/-- Every octave can select the cheaper direction with full knowledge
of its crossings. No cumulative power saving remains possible. -/
theorem shiso_exceed {g : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect g D₀)
    (p : HasPosUpperDensity g true) (q : HasPosUpperDensity g false)
    {P Q : AffineForm} (h : P.norm ≠ Q.norm) (c : 0 ≤ C)
    (a : 0 < δ) (b : δ ≤ 1/2) (J : ℕ) :
    ∃ k ≥ J, C*(k:ℝ)^(1/2-δ) < ∑ i ∈ range k, shisoMin g P Q i := by
  obtain ⟨B,m,t⟩ := shiso_cost ⟨_,hg⟩ P Q
  obtain ⟨k,d,u⟩ := chive_oriented hg p q h (show 0 ≤ B+26*C by positivity) a b (J+1)
  have w : 1 ≤ (k:ℝ)^(1/2-δ) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ k by omega)) (sub_nonneg.mpr b)
  exact ⟨k,by omega,by linarith only [le_mul_of_one_le_right m w,t k,u]⟩

end CollatzConjecture.Ceiling.SwitchingCrossings

namespace CollatzConjecture.Ceiling.SwitchingCrossings
open Finset Filter Topology OrientedHarmonicMass CumulativeSquareRoot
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

noncomputable def shisoWeight (g : ℕ → Bool) (P Q : AffineForm) (p : ℝ) (k : ℕ) :=
  shisoMin g P Q k / ((k:ℝ)+1)^p

lemma shiso_weight (g : ℕ → Bool) (P Q : AffineForm) (p : ℝ) (k : ℕ) :
    0 ≤ shisoWeight g P Q p k := div_nonneg (shiso_min ..) (by positivity)

lemma shiso_discount (g : ℕ → Bool) (P Q : AffineForm) {p : ℝ} (a : 0 ≤ p) (k : ℕ) :
    ∑ i ∈ range k, shisoMin g P Q i ≤
      (∑ i ∈ range k, shisoWeight g P Q p i)*(k:ℝ)^p := by
  rw [sum_mul]
  refine sum_le_sum fun i e => ?_
  have u : (i:ℝ)+1 ≤ k := by exact_mod_cast mem_range.mp e
  calc _ = shisoWeight g P Q p i * ((i:ℝ)+1)^p :=
          (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) u a) (shiso_weight ..)

theorem shiso_diverges {g : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect g D₀)
    (u : HasPosUpperDensity g true) (v : HasPosUpperDensity g false)
    {P Q : AffineForm} (h : P.norm ≠ Q.norm) {p : ℝ} (a : 0 ≤ p) (b : p < 1/2) :
    ¬Summable (shisoWeight g P Q p) := by
  intro t
  have n : 0 ≤ ∑' i, shisoWeight g P Q p i := tsum_nonneg fun _ => shiso_weight ..
  obtain ⟨k,_,w⟩ := shiso_exceed hg u v h n (sub_pos.mpr b) (by linarith) 1
  rw [sub_sub_cancel] at w
  exact w.not_ge ((shiso_discount g P Q a k).trans (mul_le_mul_of_nonneg_right
    (t.sum_le_tsum (range k) (fun _ _ => shiso_weight ..)) (by positivity)))

end CollatzConjecture.Ceiling.SwitchingCrossings
