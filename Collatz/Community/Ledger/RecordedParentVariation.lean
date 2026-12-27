import Collatz.Community.Ledger.RecordedParentLimit
import Collatz.Community.Ledger.SharedArrowLimit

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
# Uniform approximation of the community parent tests

On [N,2*N) record n ordinary arrows per input until 8. Use the
integer torchRow from RecordedParentLimit. If 2*N <= 5*2^n then,
as N grows, dividing by N^2 gives the true signed balance in
total variation, uniformly over all such depths and all finite
lists of targets (spire_uniform). Lists and depths can be chosen
after observing all the counts.

The proof compares both total absolute masses, then charges the
error on an arbitrary list to the error on a fixed finite head.
The two tests of interest are spire_positive and spire_absolute.
The estimates do not establish the sign in either test.
-/

namespace CollatzConjecture.Ceiling.RecordedParentVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit SharedArrowLimit PositiveParentTest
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

noncomputable def spireNorm (N n : ℕ) := ∑ z ∈ wickWindow N n, |torchS N n z|

/-- All recorded signed rows in one finite sum. -/
theorem spire_norm (g : 4 < N) (n : ℕ) : spireNorm N n =
    ((onyxScan N n:ℝ)/N)^2 + (basaltSquare N n:ℝ)/(N:ℝ)^2 +
      (rubyRate N (GladeGate N n) + ((onyxScan N n:ℝ)/N)^2) := by
  simp only [spireNorm,torch_abs g n,sum_add_distrib,torchP,torchM,← sum_div,
    ← Nat.cast_sum,wick_plus,wick_minus,glade_gates]
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_pow,add_div,div_pow]

lemma spire_limit (p : DensityList f) (h : CommonLaw μ)
    (b : ∀ᶠ N in atTop, 2*N ≤ 5*2^(D N)) :
    Tendsto (fun N => spireNorm N (D N)) atTop (𝓝 (obstruction μ + 2*f 8^2)) := by
  have v : Tendsto (fun N => (basaltSquare N (D N):ℝ)/(N:ℝ)^2)
      atTop (𝓝 (opalValue μ)) := by
    rw [Metric.tendsto_nhds]
    intro ε e
    filter_upwards [b,glade_both h (half_pos e)] with N q w
    rw [Real.dist_eq]
    exact (w _ q).trans_lt (half_lt_self e)
  have w : Tendsto (fun N => rubyRate N (GladeGate N (D N)))
      atTop (𝓝 (μ OtherFork)) := by
    rw [Metric.tendsto_nhds]
    intro ε e
    filter_upwards [b,glade_cycles h (half_pos e)] with N q t
    rw [Real.dist_eq]
    exact (t _ q).trans_lt (half_lt_self e)
  have u := (torch_mark p b).pow 2
  have t := (u.add v).add (w.add u)
  rw [show f 8 ^ 2 + opalValue μ + (μ OtherFork + f 8 ^ 2) =
    obstruction μ + 2*f 8^2 by unfold obstruction opalValue;ring] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 4] with N g
  exact (spire_norm g _).symm

end CollatzConjecture.Ceiling.RecordedParentVariation

namespace CollatzConjecture.Ceiling.RecordedParentVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit SharedArrowLimit PositiveParentTest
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

lemma spire_reference (p : DensityList f) (g : 4 ≤ K) :
    (∑ z ∈ range (K+1), |targetBalance f z|) = targetExcess K f + 2*f 8^2 := by
  have t : 4 ∈ range (K+1) := mem_range.mpr (by omega)
  have b : targetBalance f 4 = -f 8^2 :=
    tendsto_nhds_unique (balance_limit p 4)
      (((p 8).pow 2).neg.congr fun N => (reference N).symm)
  rw [← sum_erase_add _ _ t,b,abs_neg,abs_of_nonneg (sq_nonneg _),targetExcess]
  ring

lemma spire_initial (p : DensityList f) (h : CommonLaw μ) :
    Tendsto (fun K => ∑ z ∈ range (K+1), |targetBalance f z|) atTop
      (𝓝 (obstruction μ + 2*f 8^2)) := by
  refine ((excess_limit p h).add_const (2*f 8^2)).congr' ?_
  filter_upwards [eventually_ge_atTop 4] with K k
  exact (spire_reference p k).symm

lemma spire_bound (p : DensityList f) (h : CommonLaw μ) (A : Finset ℕ) :
    ∑ z ∈ A, |targetBalance f z| ≤ obstruction μ + 2*f 8^2 := by
  refine ge_of_tendsto (spire_initial p h) ?_
  filter_upwards [eventually_ge_atTop (A.sup id)] with K k
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
  intro z b
  exact mem_range.mpr (Nat.lt_succ_of_le ((le_sup (f:=id) b).trans k))

lemma spire_table (A : Finset ℕ) (N n : ℕ) :
    ∑ z ∈ A, |torchS N n z| ≤ spireNorm N n := by
  have v : wickWindow N n ⊆ A ∪ wickWindow N n := subset_union_right
  refine (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂:=wickWindow N n))
    (fun _ _ _ => abs_nonneg _)).trans_eq ?_
  symm
  refine sum_subset v ?_
  intro z _ h
  obtain ⟨a,b⟩ := wick_support h
  simp [torchS,torchP,torchM,a,b]

end CollatzConjecture.Ceiling.RecordedParentVariation

namespace CollatzConjecture.Ceiling.RecordedParentVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit SharedArrowLimit PositiveParentTest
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

lemma spire_row (X Y : ℝ) :
    |X-Y| + 2*|Y| ≤ |X| + |Y| + 2*|X-Y| := by
  have t := abs_sub_le Y X 0
  rw [sub_zero,sub_zero,abs_sub_comm Y X] at t
  linarith only [t]

noncomputable def spireError (N n : ℕ) (f : ℕ → ℝ) (A : Finset ℕ) :=
  ∑ z ∈ A, |torchS N n z - targetBalance f z|

/-- Charge the arbitrary list against the whole table, subtract
a fixed head twice, and pay twice its pointwise differences. -/
theorem spire_compare (p : DensityList f) (h : CommonLaw μ) (A S : Finset ℕ) (N n : ℕ) :
    spireError N n f A + 2 * ∑ z ∈ S, |targetBalance f z| ≤
      spireNorm N n + (obstruction μ + 2*f 8^2) + 2 * spireError N n f S := by
  let L := A ∪ S
  let v := fun z => |torchS N n z|
  let u := fun z => |targetBalance f z|
  let d := fun z => |torchS N n z - targetBalance f z|
  have r : S ⊆ L := subset_union_right
  have t : ∑ z ∈ A, d z ≤ ∑ z ∈ L, d z :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => abs_nonneg _)
  have a : ∑ z ∈ L \ S, d z ≤ ∑ z ∈ L \ S, (v z + u z) :=
    sum_le_sum fun z _ => abs_sub _ _
  have b : ∑ z ∈ S, (d z + 2*u z) ≤ ∑ z ∈ S, (v z + u z + 2*d z) :=
    sum_le_sum fun z _ => spire_row _ _
  have g : ∑ z ∈ L, v z ≤ spireNorm N n := spire_table L N n
  have m : ∑ z ∈ L, u z ≤ obstruction μ + 2*f 8^2 := spire_bound p h L
  simp only [sum_add_distrib,← mul_sum] at a b
  rw [← sum_sdiff (f:=d) r] at t
  rw [← sum_sdiff (f:=v) r] at g
  rw [← sum_sdiff (f:=u) r] at m
  change (∑ z ∈ A, d z) + 2 * ∑ z ∈ S, u z ≤
    spireNorm N n + (obstruction μ + 2*f 8^2) + 2 * ∑ z ∈ S, d z
  linarith only [t,a,b,g,m]

end CollatzConjecture.Ceiling.RecordedParentVariation

namespace CollatzConjecture.Ceiling.RecordedParentVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit SharedArrowLimit PositiveParentTest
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

lemma spire_small (p : DensityList f) (b : ∀ᶠ N in atTop, 2*N ≤ 5*2^(D N))
    (S : Finset ℕ) : Tendsto (fun N => spireError N (D N) f S) atTop (𝓝 0) := by
  simpa only [spireError,sub_self,abs_zero,sum_const_zero] using
    (tendsto_finsetSum (f:=fun z N => |torchS N (D N) z - targetBalance f z|) S
      fun z _ => ((torch_signed p b z).sub_const (targetBalance f z)).abs)

theorem spire_profile (p : DensityList f) (h : CommonLaw μ)
    (b : ∀ᶠ N in atTop, 2*N ≤ 5*2^(D N)) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ A : Finset ℕ, spireError N (D N) f A ≤ ε := by
  obtain ⟨K,k⟩ := ((spire_initial p h).eventually (lt_mem_nhds
    (show obstruction μ + 2*f 8^2 - ε/6 < obstruction μ + 2*f 8^2 by linarith))).exists
  let S := range (K+1)
  change obstruction μ + 2*f 8^2 - ε/6 < ∑ z ∈ S, |targetBalance f z| at k
  filter_upwards [(spire_small p b S).eventually (gt_mem_nhds
    (show 0 < ε/6 by linarith)),(spire_limit p h b).eventually (gt_mem_nhds
    (show obstruction μ + 2*f 8^2 < obstruction μ + 2*f 8^2 + ε/3 by linarith))]
    with N l g A
  change spireError N (D N) f S < ε/6 at l
  change spireNorm N (D N) < obstruction μ + 2*f 8^2 + ε/3 at g
  linarith only [spire_compare p h A S N (D N),k,l,g]

/-- Passing all eventually open depth sequences gives a bound
uniform in the choice of depth at each size. -/
lemma spire_choose {P : ℕ → ℕ → Prop}
    (b : ∀ D : ℕ → ℕ, (∀ᶠ N in atTop, 2*N ≤ 5*2^(D N)) →
      ∀ᶠ N in atTop, P N (D N)) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 2*N ≤ 5*2^n → P N n := by
  have t (N : ℕ) : ∃ n : ℕ, 2*N ≤ 5*2^n ∧ (P N n → ∀ m : ℕ, 2*N ≤ 5*2^m → P N m) := by
    by_cases v : ∀ m : ℕ, 2*N ≤ 5*2^m → P N m
    · exact ⟨N,by have := Nat.lt_two_pow_self (n:=N); omega,fun _ => v⟩
    push Not at v
    obtain ⟨m,l,r⟩ := v
    exact ⟨m,l,fun p => (r p).elim⟩
  choose D l r using t
  filter_upwards [b D (Eventually.of_forall l)] with N q
  exact r N q

/-- Uniform in *both* the depth and the tested list, even when
the list depends on the very same table. -/
theorem spire_uniform (p : DensityList f) (h : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 2*N ≤ 5*2^n → ∀ A : Finset ℕ, spireError N n f A ≤ ε :=
  spire_choose fun _ b => spire_profile p h b e

end CollatzConjecture.Ceiling.RecordedParentVariation

namespace CollatzConjecture.Ceiling.RecordedParentVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit SharedArrowLimit PositiveParentTest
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

lemma spire_parts (X Y : ℝ) :
    |max X 0-max Y 0| + |max (-X) 0-max (-Y) 0| = |X-Y| := by
  rcases le_total 0 X with a|a <;> rcases le_total 0 Y with b|b
  · rw [max_eq_left a,max_eq_left b,max_eq_right (neg_nonpos.mpr a),
      max_eq_right (neg_nonpos.mpr b),sub_self,abs_zero,add_zero]
  · rw [max_eq_left a,max_eq_right b,max_eq_right (neg_nonpos.mpr a),
      max_eq_left (neg_nonneg.mpr b),sub_zero,zero_sub,neg_neg,
      abs_of_nonneg a,abs_of_nonpos b,abs_of_nonneg (sub_nonneg.mpr (b.trans a))]
    ring
  · rw [max_eq_right a,max_eq_left b,max_eq_left (neg_nonneg.mpr a),
      max_eq_right (neg_nonpos.mpr b),zero_sub,sub_zero,
      abs_neg,abs_neg,abs_of_nonneg b,abs_of_nonpos a,abs_of_nonpos (sub_nonpos.mpr (a.trans b))]
    ring
  rw [max_eq_right a,max_eq_right b,max_eq_left (neg_nonneg.mpr a),
      max_eq_left (neg_nonneg.mpr b),sub_self,abs_zero,zero_add,neg_sub_neg,abs_sub_comm]

lemma spire_component (φ : ℝ → ℝ) (v : ∀ X Y, |φ X - φ Y| ≤ |X-Y|)
    (A : Finset ℕ) (N n : ℕ) (f : ℕ → ℝ) :
    |(∑ z ∈ A, φ (torchS N n z)) - ∑ z ∈ A, φ (targetBalance f z)| ≤
      spireError N n f A := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => v _ _)

end CollatzConjecture.Ceiling.RecordedParentVariation

namespace CollatzConjecture.Ceiling.RecordedParentVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit SharedArrowLimit PositiveParentTest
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

noncomputable def spireRead (φ : ℝ → ℝ) (N n : ℕ) (A : Finset ℕ) :=
  (∑ z ∈ A, φ ((torchRow N n z:ℝ)/(N:ℝ)^2)) - ((onyxScan N n:ℝ)/N)^2

/-- A list and a scalar function with Lipschitz bound one can
both be chosen after all the integers have been evaluated. -/
theorem spire_lists (p : DensityList f) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 2*N ≤ 5*2^n → ∀ A : Finset ℕ,
    ∀ φ : ℝ → ℝ, (∀ X Y, |φ X - φ Y| ≤ |X-Y|) →
    |spireRead φ N n A - ((∑ z ∈ A, φ (targetBalance f z)) - f 8^2)| ≤ ε := by
  obtain ⟨μ,h⟩ := common_law
  have v : ∀ᶠ N in atTop, ∀ n : ℕ, 2*N ≤ 5*2^n →
      |((onyxScan N n:ℝ)/N)^2 - f 8^2| < ε/2 := by
    refine spire_choose ?_
    intro D b
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp ((torch_mark p b).pow 2) (ε/2) (half_pos e))
  filter_upwards [spire_uniform p h (half_pos e),v] with N u t n q A φ g
  have a := (spire_component φ g A N n f).trans (u n q A)
  have b := t n q
  simp only [spireRead,torch_real]
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith only [a,b])

theorem spire_positive (p : DensityList f) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 2*N ≤ 5*2^n → ∀ K : ℕ,
    |spireRead (fun x => max x 0) N n (range (K+1)) - opalList K f| ≤ ε := by
  filter_upwards [spire_lists p e] with N v n q K
  refine v n q _ _ ?_
  intro X Y
  rw [← spire_parts X Y]
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem spire_absolute (p : DensityList f) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 2*N ≤ 5*2^n → ∀ K : ℕ,
    |spireRead abs N n ((range (K+1)).erase 4) - targetExcess K f| ≤ ε := by
  filter_upwards [spire_lists p e] with N v n q K
  exact v n q _ abs abs_abs_sub_abs_le

end CollatzConjecture.Ceiling.RecordedParentVariation
