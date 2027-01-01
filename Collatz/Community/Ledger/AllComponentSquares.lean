import Collatz.Community.Ledger.BulkComponentLaw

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
# The two community obstructions on the ordinary diagonal graph

Retain every component, including singletons. Assign the square of
its size divided by the square of N to its least vertex. Compare this
histogram with the unrestricted one, on the same starts 1,...,N.

* fell_uniform, fell_square and fell_match. Uniform convergence of
  sizes and total absolute convergence of the squared histogram,
  with the diagonal calibration from DiagonalVisibility. Arbitrary
  finite lists of names may be selected after inspection.
* fell_open and fell_other. Separate the pieces with a missing arrow
  from those with a cycle away from 1. Their square sums converge to
  the two common-set events scaled by crestConstant squared.
* fell_away_zero. The combined square outside the component of 1
  vanishes in the limit iff both community obligations hold.
* fell_test. Equivalently, on arbitrarily large graphs every component
  outside the one containing 1 must have small relative size.

No assertion that either of the required limits is zero.
-/

namespace CollatzConjecture.Ceiling.AllComponentSquares
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

/-- The subgraph inside [1,H], indexed by component minimum,
measured on [1,N]. No size threshold. -/
noncomputable def fellGroup (N H a : ℕ) :=
  (Icc 1 N).filter (fun x => ridgeLabel H x=a)

noncomputable def fellShare (N H a : ℕ) := ((fellGroup N H a).card:ℝ)/N

lemma fell_join (g : x ≤ H) (h : y ≤ H) :
    ridgeLabel H x = ridgeLabel H y ↔ Join H x y := by
  constructor
  · intro p
    have t := ridge_join g
    rw [p] at t
    exact t.trans (ridge_join h).symm
  intro p
  exact le_antisymm (ridge_below (p.trans (ridge_join h)))
    (ridge_below (p.symm.trans (ridge_join g)))

lemma fell_same (s : N ≤ H) (u : x ∈ fellGroup N H a) :
    CollatzConjecture.Ceiling.piece N H x = fellGroup N H a := by
  obtain ⟨i,rfl⟩ := mem_filter.mp u
  ext y
  rw [mem_piece,fellGroup,mem_filter]
  exact and_congr_right fun h => ((fell_join ((mem_Icc.mp h).2.trans s)
    ((mem_Icc.mp i).2.trans s)).trans ⟨Join.symm,Join.symm⟩).symm

lemma fell_nn (N H a : ℕ) : 0 ≤ fellShare N H a := by
  unfold fellShare
  positivity

lemma fell_one (N H : ℕ) (A : Finset ℕ) : (∑ a ∈ A, fellShare N H a) ≤ 1 := by
  simpa only [fellShare,fellGroup,Nat.card_Icc,Nat.add_sub_cancel] using
    ridge_bound (Icc 1 N) A (ridgeLabel H)

lemma fell_cut (s : N ≤ H) (t a : ℕ) : ridgeLarge N H t a =
    if t ≤ (fellGroup N H a).card then fellShare N H a else 0 := by
  let S := (bulk N H t).filter (fun x => ridgeLabel H x=a)
  have f : S = (fellGroup N H a).filter (fun _ => t ≤ (fellGroup N H a).card) := by
    ext x
    constructor
    · intro p
      obtain ⟨b,v⟩ := mem_filter.mp p
      obtain ⟨i,h⟩ := mem_filter.mp b
      have m : x ∈ fellGroup N H a := mem_filter.mpr ⟨i,v⟩
      unfold CollatzConjecture.Ceiling.Heavy at h
      rw [fell_same s m] at h
      exact mem_filter.mpr ⟨m,h⟩
    intro p
    obtain ⟨m,h⟩ := mem_filter.mp p
    rw [← fell_same s m] at h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp m).1,h⟩,(mem_filter.mp m).2⟩
  change (S.card:ℝ)/N = _
  rw [f]
  split <;> rename_i b <;> simp [b,fellShare]

end CollatzConjecture.Ceiling.AllComponentSquares

namespace CollatzConjecture.Ceiling.AllComponentSquares
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

lemma fell_gap (s : N ≤ H) (t a : ℕ) :
    |fellShare N H a - ridgeLarge N H t a| ≤ (t:ℝ)/N := by
  rw [fell_cut s]
  split
  · rw [sub_self,abs_zero]
    positivity
  rename_i h
  rw [sub_zero,abs_of_nonneg (fell_nn ..)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge h)) (by positivity)

lemma fell_thin (w : RidgePlan D T₁) :
    Tendsto (fun N => (T₁ N:ℝ)/N) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨L,l⟩ := exists_nat_gt (1/ε)
  have f : 1 < L*ε := (div_lt_iff₀ e).mp l
  have p : 0 < (L:ℝ) := lt_trans (by positivity) l
  filter_upwards [eventually_gt_atTop 0,w.thin L] with N g u
  have d : 0 < (N:ℝ) := by positivity
  have a : (T₁ N:ℝ)*L ≤ N := by exact_mod_cast u
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity : 0 ≤ (T₁ N:ℝ)/N),div_lt_iff₀ d]
  exact lt_of_mul_lt_mul_left ((mul_comm _ _).le.trans_lt
    (a.trans_lt (by nlinarith only [mul_lt_mul_of_pos_right f d]))) p.le

theorem fell_uniform (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ a : ℕ, |fellShare N N a - crestConstant * ridgeMass a| ≤ ε := by
  let T₁ := Nat.sqrt
  have w : RidgePlan id T₁ := ridge_sqrt
  filter_upwards [ridge_large w (half_pos e), (fell_thin w).eventually
    (gt_mem_nhds (half_pos e))] with N v t a
  have d := v {a}
  rw [sum_singleton] at d
  exact (abs_sub_le _ (ridgeLarge N N (T₁ N) a) _).trans
    ((add_le_add ((fell_gap le_rfl _ _).trans t.le) d).trans_eq (add_halves ε))

end CollatzConjecture.Ceiling.AllComponentSquares

namespace CollatzConjecture.Ceiling.AllComponentSquares
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

lemma fell_product (r s : ℕ → ℝ) (u : ∀ a, 0 ≤ r a) (v : ∀ a, 0 ≤ s a)
    (b : ∀ a, |r a-s a| ≤ ε) (A : Finset ℕ)
    (g : ∑ a ∈ A, r a ≤ 1) (h : ∑ a ∈ A, s a ≤ 1) (e : 0 ≤ ε) :
    ∑ a ∈ A, |r a ^ 2 - s a ^ 2| ≤ 2*ε := by
  have t (a : ℕ) : |r a ^ 2 - s a ^ 2| ≤ ε * (r a+s a) := by
    rw [show r a ^ 2 - s a ^ 2 = (r a-s a)*(r a+s a) by ring,abs_mul,
      abs_of_nonneg (add_nonneg (u a) (v a))]
    exact mul_le_mul_of_nonneg_right (b a) (add_nonneg (u a) (v a))
  refine (sum_le_sum (s:=A) fun a _ => t a).trans ?_
  rw [← mul_sum,sum_add_distrib,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith only [g,h]) e

lemma fell_pos : 0 < crestConstant :=
  lt_of_lt_of_le (by norm_num) crest_constant_bounds.1

lemma fell_total (A : Finset ℕ) :
    ∑ a ∈ A, crestConstant * ridgeMass a ≤ 1 := by
  rw [← mul_sum]
  exact (mul_le_of_le_one_right fell_pos.le (ridge_le_one A)).trans crest_constant_bounds.2

/-- All components, including isolated vertices. The list may
be selected after the graph has been computed. -/
theorem fell_square (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ A : Finset ℕ,
    ∑ a ∈ A, |fellShare N N a ^ 2 - crestConstant^2 * ridgeMass a ^ 2| ≤ ε := by
  filter_upwards [fell_uniform (half_pos e)] with N h A
  have z := fell_product (fellShare N N) (fun a => crestConstant * ridgeMass a)
    (fell_nn N N) (fun a => mul_nonneg fell_pos.le (ridge_mass a).1) h A
    (fell_one _ _ A) (fell_total A) (half_pos e).le
  simp only [mul_pow,two_mul,add_halves] at z
  exact z

end CollatzConjecture.Ceiling.AllComponentSquares

namespace CollatzConjecture.Ceiling.AllComponentSquares
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

lemma fell_absent (a : ℕ) :
    ridgeMass a = 0 ↔ ∀ x, 0 < x → ridgeRoot x ≠ a :=
  (ridge_stable a).zero_iff (ridge_density a)

lemma fell_zero (h : 0 < x) : ridgeRoot x ≠ 0 := by
  intro u
  have v := ridge_true x
  rw [u] at v
  obtain ⟨i,j,r⟩ := Same.iff_paths.mp v
  rw [Function.iterate_fixed (show collatzStep 0 = 0 by rfl) j] at r
  exact (iterate_collatzStep_pos h i).ne' r

lemma fell_anchor : ridgeRoot 1 = 1 := by
  have u := ridge_le (Same.refl 1)
  have h := fell_zero (by decide : 0 < 1)
  omega

lemma fell_home (x : ℕ) : ridgeRoot x = 1 ↔ One x := by
  constructor
  · intro u
    have q := ridge_true x
    rw [u] at q
    exact (same_one q).mpr ⟨0,rfl⟩
  exact fun b => (ridge_same (same_ancestor (x:=x) (a:=1) b)).trans fell_anchor

theorem fell_test :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ N in atTop, ∀ a : ℕ, a ≠ 1 → fellShare N N a ≤ ε) ↔
      ∀ x, 0 < x → One x := by
  constructor
  · intro h x g
    by_contra v
    have a := mt (fell_home x).mp v
    have d : 0 < ridgeMass (ridgeRoot x) :=
      lt_of_le_of_ne (ridge_mass _).1 fun u => (fell_absent _).mp u.symm x g rfl
    have b := mul_pos fell_pos d
    have e : 0 < crestConstant * ridgeMass (ridgeRoot x) / 3 := by positivity
    obtain ⟨N,t,q⟩ := ((h _ e).and_eventually (fell_uniform e)).exists
    linarith only [t _ a,(abs_le.mp (q (ridgeRoot x))).1,b]
  intro h ε e
  apply Eventually.frequently
  filter_upwards [fell_uniform e] with N t a v
  have f : ridgeMass a = 0 := (fell_absent a).mpr
    fun x g q => v (q.symm.trans ((fell_home x).mpr (h x g)))
  have d := (abs_le.mp (t a)).2
  rwa [f,mul_zero,sub_zero] at d

end CollatzConjecture.Ceiling.AllComponentSquares

namespace CollatzConjecture.Ceiling.AllComponentSquares
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

noncomputable def fellTruth (N a : ℕ) :=
  (((Icc 1 N).filter (fun x => ridgeRoot x = a)).card:ℝ)/N

lemma fell_truth_one (N : ℕ) (A : Finset ℕ) :
    ∑ a ∈ A, fellTruth N a ≤ 1 := by
  simpa [fellTruth] using ridge_bound (Icc 1 N) A ridgeRoot

lemma fell_shift (N a : ℕ) :
    |fellTruth N a - ridgeRaw N a| ≤ 1/(N:ℝ) := by
  let f := fun x => flag (ridgeRoot x = a)
  have z : range (N+1) = insert 0 (Icc 1 N) := by
    ext x
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  have t := sum_range_succ f N
  rw [z,sum_insert (by simp)] at t
  have b (x) : 0 ≤ f x ∧ f x ≤ 1 := by
    unfold f flag
    split <;> norm_num
  have u : fellTruth N a = (∑ x ∈ Icc 1 N, f x)/N := by
    rw [fellTruth,← sum_boole]
    exact congrArg (· / (N:ℝ)) (sum_congr rfl fun x _ => by simp [f,flag])
  have v : ridgeRaw N a = (∑ x ∈ range N, f x)/N := by
    rw [ridgeRaw,← sum_boole]
    exact congrArg (· / (N:ℝ)) (sum_congr rfl fun x _ => by simp [f,flag])
  rw [u,v,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N:ℝ))]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  rw [abs_le]
  constructor <;> linarith only [t,(b N).1,(b N).2,(b 0).1,(b 0).2]

lemma fell_truth (a : ℕ) :
    Tendsto (fun N => fellTruth N a) atTop (𝓝 (ridgeMass a)) := by
  have v : Tendsto (fun N => fellTruth N a - ridgeRaw N a) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ tendsto_one_div_atTop_nhds_zero_nat
    exact Eventually.of_forall fun N => by rw [Real.norm_eq_abs]; exact fell_shift N a
  simpa only [sub_add_cancel,zero_add] using v.add (ridge_raw a)

lemma fell_truth_nn (N a : ℕ) : 0 ≤ fellTruth N a := by
  unfold fellTruth
  positivity

lemma fell_truth_all (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ A : Finset ℕ, ∑ a ∈ A, |fellTruth N a-ridgeMass a| ≤ ε :=
  ridge_list fell_truth_nn fell_truth_one fell_truth e

end CollatzConjecture.Ceiling.AllComponentSquares

namespace CollatzConjecture.Ceiling.AllComponentSquares
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

lemma fell_match_atom (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ a : ℕ, |fellShare N N a - crestConstant * fellTruth N a| ≤ ε := by
  filter_upwards [fell_uniform (half_pos e),fell_truth_all (half_pos e)] with N h u a
  have t := u {a}
  rw [sum_singleton,abs_sub_comm] at t
  refine (abs_sub_le _ (crestConstant * ridgeMass a) _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos fell_pos]
  exact (add_le_add (h a) ((mul_le_of_le_one_left (abs_nonneg _)
    crest_constant_bounds.2).trans t)).trans_eq (add_halves ε)

theorem fell_match (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ A : Finset ℕ,
    ∑ a ∈ A, |fellShare N N a ^ 2 - crestConstant^2 * fellTruth N a ^ 2| ≤ ε := by
  filter_upwards [fell_match_atom (half_pos e)] with N h A
  have v : ∑ a ∈ A, crestConstant * fellTruth N a ≤ 1 := by
    rw [← mul_sum]
    exact (mul_le_of_le_one_right fell_pos.le (fell_truth_one N A)).trans crest_constant_bounds.2
  have z := fell_product (fellShare N N) (fun a => crestConstant * fellTruth N a)
    (fell_nn N N) (fun a => mul_nonneg fell_pos.le (fell_truth_nn N a)) h A
    (fell_one _ _ A) v (half_pos e).le
  simp only [mul_pow,two_mul,add_halves] at z
  exact z

lemma fell_compare (A : ℕ → Finset ℕ) :
    Tendsto (fun N => (∑ a ∈ A N, fellShare N N a^2) -
      crestConstant^2 * ∑ a ∈ A N, fellTruth N a ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [fell_match (half_pos e)] with N h
  rw [Real.dist_eq,sub_zero,mul_sum,← sum_sub_distrib]
  exact lt_of_le_of_lt ((abs_sum_le_sum_abs ..).trans (h (A N))) (half_lt_self e)

end CollatzConjecture.Ceiling.AllComponentSquares

namespace CollatzConjecture.Ceiling.AllComponentSquares
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

lemma fell_pair_row (N a : ℕ) :
    fellTruth N a ^ 2 = (∑ t ∈ square N,
      flag (ridgeRoot t.1 = a) * flag (ridgeRoot t.2 = a))/(N:ℝ)^2 := by
  let f := fun x => flag (ridgeRoot x = a)
  have u : fellTruth N a = (∑ x ∈ Icc 1 N, f x)/N := by
    rw [fellTruth,← sum_boole]
    exact congrArg (· / (N:ℝ)) (sum_congr rfl fun x _ => by simp [f,flag])
  rw [u,div_pow,sq (∑ x ∈ Icc 1 N, f x),square_product f f N]

lemma fell_mask (A : Finset ℕ) (x y : ℕ) :
    (∑ a ∈ A, flag (ridgeRoot x = a) * flag (ridgeRoot y = a)) =
      flag (Same x y ∧ ridgeRoot x ∈ A) := by
  rw [← ridge_equal]
  by_cases q : ridgeRoot x = ridgeRoot y
  · rw [q]
    simp [flag]
  rw [sum_eq_zero]
  · simp [flag,q]
  intro a _
  by_cases t : ridgeRoot x = a
  · rw [t] at q
    simp [flag,Ne.symm q]
  simp [flag,t]

lemma fell_pairs (N : ℕ) (A : Finset ℕ) :
    (∑ a ∈ A, fellTruth N a ^ 2) =
      (∑ t ∈ square N, flag (Same t.1 t.2 ∧ ridgeRoot t.1 ∈ A))/(N:ℝ)^2 := by
  simp only [fell_pair_row]
  rw [← sum_div,sum_comm]
  simp only [fell_mask]

end CollatzConjecture.Ceiling.AllComponentSquares

namespace CollatzConjecture.Ceiling.AllComponentSquares
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

/-- Selection by the least member of the whole true component.
In particular no entrance gate has been specified. -/
def FellEvent (P : ℕ → Prop) (s : Set ℕ) := ∃ z ∈ s, P (ridgeRoot z)

lemma fell_event_iff :
    FellEvent P (Common x y) ↔ Same x y ∧ P (ridgeRoot x) := by
  constructor
  · rintro ⟨z,h,t⟩
    exact ⟨common_nonempty.mp ⟨z,h⟩,by
      rwa [ridge_same (same_ancestor (x:=x) (a:=z) h.1)]⟩
  rintro ⟨v,q⟩
  obtain ⟨z,m⟩ := common_nonempty.mpr v
  exact ⟨z,m,by
    rwa [← ridge_same (same_ancestor (x:=x) (a:=z) m.1)]⟩

noncomputable def fellList (P : ℕ → Prop) (N : ℕ) :=
  (range (N+1)).filter P

lemma fell_mean (N : ℕ) (Q : Set ℕ → Prop)
    (b : ∀ x y, Q (Common x y) ↔ Same x y ∧ P (ridgeRoot x)) :
    (∑ a ∈ fellList P N, fellTruth N a ^ 2) = mean N (fun s => flag (Q s)) := by
  rw [fell_pairs,mean]
  congr 1
  refine sum_congr rfl fun t g => ?_
  have h : t.1 ≤ N := (mem_Icc.mp (mem_product.mp g).1).2
  have v := (ridge_le (Same.refl t.1)).trans h
  simp only [fellList,mem_filter,mem_range,Nat.lt_succ_iff,v,true_and,b]

theorem fell_law (h : CommonLaw μ) (Q : Set ℕ → Prop)
    (v : ∀ x y, Q (Common x y) ↔ Same x y ∧ P (ridgeRoot x)) :
    Tendsto (fun N => ∑ a ∈ fellList P N, fellShare N N a^2)
      atTop (𝓝 (crestConstant^2 * μ Q)) := by
  have t := fell_compare (fellList P)
  have f := (event_limit h Q).const_mul (crestConstant^2)
  simp only [← fell_mean (P:=P) _ Q v] at f
  simpa only [sub_add_cancel,zero_add] using t.add f

end CollatzConjecture.Ceiling.AllComponentSquares

namespace CollatzConjecture.Ceiling.AllComponentSquares
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

lemma fell_small (u : 1-ε ≤ ∑ a ∈ range K, ridgeMass a) (l : K ≤ a) :
    ridgeMass a ≤ ε := by
  have t := ridge_le_one (insert a (range K))
  rw [sum_insert (by simpa only [mem_range] using not_lt.mpr l)] at t
  linarith only [t,u]

lemma fell_far (e : 0 < ε) : ∃ K : ℕ, ∀ᶠ N in atTop,
    ∀ a : ℕ, K ≤ a → fellShare N N a ≤ ε := by
  obtain ⟨K,v⟩ := ridge_head (half_pos e)
  refine ⟨K,?_⟩
  filter_upwards [fell_uniform (half_pos e)] with N h a b
  have d := (mul_le_of_le_one_left (ridge_mass a).1
    crest_constant_bounds.2).trans (fell_small v b)
  linarith only [(abs_le.mp (h a)).2,d]

lemma fell_tail_compare (P Q : ℕ → Prop) (b : ∀ a, K ≤ a → fellShare N N a ≤ ε)
    (h : ∀ a ∈ range K, P a ↔ Q a) (e : 0 ≤ ε) :
    |(∑ a ∈ fellList P N, fellShare N N a^2) -
      ∑ a ∈ fellList Q N, fellShare N N a^2| ≤ ε := by
  have r (a : ℕ) :
      |(if P a then fellShare N N a^2 else 0) -
        (if Q a then fellShare N N a^2 else 0)| ≤ ε * fellShare N N a := by
    have d := fell_nn N N a
    have u := mul_nonneg e d
    by_cases v : a < K
    · rw [propext (h a (mem_range.mpr v)),sub_self,abs_zero]
      exact u
    have f : fellShare N N a^2 ≤ ε * fellShare N N a := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (b a (le_of_not_gt v)) d
    split_ifs <;> simp only [sub_self,sub_zero,zero_sub,abs_neg,abs_zero,
      abs_of_nonneg (sq_nonneg (fellShare N N a))] <;> assumption
  rw [fellList,fellList,sum_filter,sum_filter,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun a _ => r a).trans ?_)
  rw [← mul_sum]
  exact mul_le_of_le_one_right e (fell_one ..)

end CollatzConjecture.Ceiling.AllComponentSquares

namespace CollatzConjecture.Ceiling.AllComponentSquares
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

lemma fell_stable (h : Stable P) (x : ℕ) : P x ↔ P (ridgeRoot x) := by
  obtain ⟨i,j,e⟩ := Same.iff_paths.mp (ridge_true x)
  rw [h.iter x i,h.iter (ridgeRoot x) j,e]

noncomputable def fellScore (N : ℕ) (Q : ℕ → Prop) :=
  ∑ a ∈ fellList Q N, fellShare N N a^2

lemma fell_change (R : ℕ → ℕ → Prop) (h : ∀ a, ∀ᶠ N in atTop, R N a ↔ P a) :
    Tendsto (fun N => fellScore N (R N) - fellScore N P) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨K,b⟩ := fell_far (half_pos e)
  have f : ∀ᶠ N in atTop, ∀ a ∈ range K, R N a ↔ P a :=
    (range K).eventually_all.mpr fun a _ => h a
  filter_upwards [b,f] with N u v
  rw [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt (fell_tail_compare _ _ u v (half_pos e).le) (half_lt_self e)

theorem fell_read (g : CommonLaw μ) (Q : Set ℕ → Prop) (R : ℕ → ℕ → Prop)
    (h : ∀ a, ∀ᶠ N in atTop, R N a ↔ P a) (b : Stable P)
    (v : ∀ x y, Q (Common x y) ↔ Same x y ∧ P x) :
    Tendsto (fun N => fellScore N (R N)) atTop (𝓝 (crestConstant^2 * μ Q)) := by
  have t := fell_change R h
  have f : Tendsto (fun N => fellScore N P) atTop (𝓝 (crestConstant^2 * μ Q)) :=
    fell_law g Q fun x y => (v x y).trans (and_congr_right fun _ => fell_stable b x)
  simpa only [sub_add_cancel,zero_add] using t.add f

end CollatzConjecture.Ceiling.AllComponentSquares

namespace CollatzConjecture.Ceiling.AllComponentSquares
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

lemma fell_stays (a : ℕ) : ∀ᶠ N in atTop, Stays N a ↔ Bounded a := by
  by_cases v : Bounded a
  · obtain ⟨H,h⟩ := v
    filter_upwards [eventually_ge_atTop H] with N u
    exact ⟨fun g => ⟨N,g⟩,fun _ i => (h i).trans u⟩
  exact Eventually.of_forall fun N => ⟨fun g => ⟨N,g⟩,fun q => (v q).elim⟩

lemma fell_inside (a : ℕ) : ∀ᶠ N in atTop, Inside N a 1 ↔ One a := by
  by_cases v : One a
  · obtain ⟨i,q⟩ := v
    let B := (range (i+1)).sup (fun j => collatzStep^[j] a)
    filter_upwards [eventually_ge_atTop B] with N u
    exact ⟨fun _ => ⟨i,q⟩,fun _ => ⟨i,q,fun j v =>
      (le_sup (s:=range (i+1)) (f:=fun k => collatzStep^[k] a)
        (mem_range.mpr (Nat.lt_succ_iff.mpr v))).trans u⟩⟩
  filter_upwards with N
  exact ⟨fun g => ⟨g.choose,g.choose_spec.1⟩,fun q => (v q).elim⟩

theorem fell_open (g : CommonLaw μ) :
    Tendsto (fun N => fellScore N (OpenAt N)) atTop
      (𝓝 (crestConstant^2 * μ Set.Infinite)) := by
  refine fell_read g Set.Infinite OpenAt ?_ open_stable (fun _ _ => common_infinite)
  intro a
  filter_upwards [fell_stays a] with N b
  exact not_congr b

theorem fell_other (g : CommonLaw μ) :
    Tendsto (fun N => fellScore N (OtherAt N)) atTop
      (𝓝 (crestConstant^2 * μ FiniteAway)) := by
  refine fell_read g FiniteAway OtherAt ?_ other_stable (fun _ _ => common_away)
  intro a
  filter_upwards [fell_stays a,fell_inside a] with N b t
  exact and_congr b (not_congr t)

def FellAway (s : Set ℕ) := s.Nonempty ∧ 1 ∉ s

lemma fell_not_home (x y : ℕ) :
    FellAway (Common x y) ↔ Same x y ∧ ridgeRoot x ≠ 1 := by
  have v : 1 ∈ Common x y ↔ One x ∧ One y := Iff.rfl
  rw [FellAway,common_nonempty,v,Ne,fell_home]
  exact and_congr_right fun h => not_congr ⟨fun t => t.1,fun t => ⟨t,(same_one h).mp t⟩⟩

theorem fell_away (g : CommonLaw μ) :
    Tendsto (fun N => fellScore N (fun a => a≠1)) atTop
      (𝓝 (crestConstant^2 * μ FellAway)) :=
  fell_law (P:=fun a => a≠1) g FellAway fell_not_home

theorem fell_all (g : CommonLaw μ) :
    Tendsto (fun N => fellScore N (fun _ => True)) atTop
      (𝓝 (crestConstant^2 * μ Set.Nonempty)) :=
  fell_law (P:=fun _ => True) g Set.Nonempty fun _ _ => by
    rw [and_true,common_nonempty]

end CollatzConjecture.Ceiling.AllComponentSquares

namespace CollatzConjecture.Ceiling.AllComponentSquares
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

lemma fell_split_row (x y : ℕ) :
    flag (FellAway (Common x y)) =
      flag (Common x y).Infinite + flag (FiniteAway (Common x y)) := by
  by_cases f : (Common x y).Finite
  · have g : ¬(Common x y).Infinite := Set.not_infinite.mpr f
    have q : FiniteAway (Common x y) = FellAway (Common x y) := by
      exact propext (by simp [FellAway,FiniteAway,f])
    have u : flag (Common x y).Infinite = 0 := flag_no g
    rw [q,u,zero_add]
  have i : (Common x y).Infinite := f
  have v : 1 ∉ Common x y := fun m => f (common_finite m
    (show Cyclic 1 from ⟨3,by decide,by rfl⟩))
  have a : FellAway (Common x y) := ⟨i.nonempty,v⟩
  have b : ¬FiniteAway (Common x y) := fun h => f h.2.1
  simp [flag,i,a,b]

theorem fell_split (g : CommonLaw μ) :
    μ FellAway = μ Set.Infinite + μ FiniteAway := by
  refine tendsto_nhds_unique (event_limit g FellAway)
    (((event_limit g Set.Infinite).add (event_limit g FiniteAway)).congr ?_)
  intro N
  rw [← mean_add,mean,mean]
  simp only [fell_split_row]

theorem fell_open_zero : Tendsto (fun N => fellScore N (OpenAt N)) atTop (𝓝 0) ↔
    NoDivergentOrbit := by
  obtain ⟨μ,g⟩ := common_law
  rw [← g.infinite_zero]
  have t := fell_open g
  constructor
  · intro h
    exact (mul_eq_zero.mp (tendsto_nhds_unique t h)).resolve_left (pow_ne_zero _ fell_pos.ne')
  intro u
  rwa [u,mul_zero] at t

theorem fell_other_zero : Tendsto (fun N => fellScore N (OtherAt N)) atTop (𝓝 0) ↔
    NoNontrivialCycle := by
  obtain ⟨μ,g⟩ := common_law
  rw [← g.away_zero]
  have t := fell_other g
  constructor
  · intro h
    exact (mul_eq_zero.mp (tendsto_nhds_unique t h)).resolve_left (pow_ne_zero _ fell_pos.ne')
  intro u
  rwa [u,mul_zero] at t

theorem fell_away_zero : Tendsto (fun N => fellScore N (fun a => a≠1)) atTop (𝓝 0) ↔
    NoDivergentOrbit ∧ NoNontrivialCycle := by
  obtain ⟨μ,g⟩ := common_law
  rw [← g.infinite_zero,← g.away_zero]
  have t := fell_away g
  rw [fell_split g] at t
  constructor
  · intro h
    have q := (mul_eq_zero.mp (tendsto_nhds_unique t h)).resolve_left
      (pow_ne_zero _ fell_pos.ne')
    constructor <;> linarith only [q,event_nonneg g Set.Infinite,event_nonneg g FiniteAway]
  rintro ⟨i,j⟩
  rwa [i,j,zero_add,mul_zero] at t

end CollatzConjecture.Ceiling.AllComponentSquares
