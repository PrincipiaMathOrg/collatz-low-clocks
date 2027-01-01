import Collatz.Community.Ledger.DecreasingVisitPrices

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
# Rossi's power comparison, both signs and the binary remainder

Following Alfred Rossi in Principia general
ee77c1ea6ea94f56b55a49898e0c0b1e and
277049923569413ea4ec26085deaa833, after n-ed802f51e8.
Uses DecreasingVisitPrices. All masses are natural ordinary visit
densities with date zero included.

* surah_jensen. A linear statistic L of unit prices obeying
  0 <= L(phi) <= phi(1) just for nonnegative increasing prices
  satisfies F(L(phi)) <= L(F o phi) for a differentiable convex
  transform F based at zero. Use the two monotone parts of the
  tangent remainder. The upper follows by complement.
* surah_rossi and surah_arbitrary. For any one subset, finite or
  infinite, compare powers s and r with 1 < s <= r. Put a=(r-1)/(s-1).
  Then U(s)^a <= U(r) <= 1-(1-U(s))^a for the sum of positive
  balances, negative magnitudes, half the sum of absolute values,
  or the unused part of the home versus other split. Summability
  of all three series is proved before passing to subsets.
* surah_score and surah_original. Rossi's comparison with the
  entropy deficit on any finite set, for every real power s>1
  and in particular the original square. Use the exponential
  as convex transform. surah_saved removes the binary entropy
  and charges only to the unused binary power budget.

No attainment, height bound or decay estimate for an individual
balance is assumed.
-/

namespace CollatzConjecture.Ceiling.VisitPowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover DecreasingVisitPrices
open RayAccounting (visit_along visit_nonneg)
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

/-- A linear statistic of prices. Bounds are required only on
nonnegative, nondecreasing prices. Positivity on all nonnegative
functions would be too strong for a merger. -/
def SurahBudget (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) :=
  ∀ φ : ℝ → ℝ, Monotone φ → (∀ x, 0 ≤ φ x) → 0 ≤ L φ ∧ L φ ≤ φ 1

noncomputable def surahEval (x : ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (φ := fun _ : ℝ => ℝ) x

lemma surah_complement {L : (ℝ → ℝ) →ₗ[ℝ] ℝ} (h : SurahBudget L) :
    SurahBudget (surahEval 1 - L) := by
  intro φ m n
  obtain ⟨a,b⟩ := h φ m n
  exact ⟨sub_nonneg.mpr b,sub_le_self _ a⟩

/-- Left and right secants relative to a tangent. -/
lemma surah_slope {D : ℝ} {F : ℝ → ℝ} (h : ConvexOn ℝ (Set.Ici 0) F)
    (b : 0 ≤ X) (d : HasDerivAt F D X) :
    (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ X → F y - F x ≤ D * (y-x)) ∧
    (∀ x y : ℝ, X ≤ x → x ≤ y → D * (y-x) ≤ F y - F x) := by
  constructor
  · intro x y a l g
    rcases l.eq_or_lt with rfl|e
    · simp
    apply (div_le_iff₀ (sub_pos.mpr e)).mp
    rcases g.eq_or_lt with rfl|i
    · exact (slope_def_field F x y) ▸ h.slope_le_of_hasDerivAt a b e d
    refine (h.slope_mono_adjacent a b e i).trans ?_
    rw [← slope_def_field]
    exact h.slope_le_of_hasDerivAt (a.trans e.le) b i d
  intro x y g l
  rcases l.eq_or_lt with rfl|e
  · simp
  apply (le_div_iff₀ (sub_pos.mpr e)).mp
  rcases g.eq_or_lt with rfl|i
  · rw [← slope_def_field]
    exact h.le_slope_of_hasDerivAt b (b.trans e.le) e d
  refine le_trans ?_ (h.slope_mono_adjacent b (b.trans (i.le.trans e.le)) i e)
  rw [← slope_def_field]
  exact h.le_slope_of_hasDerivAt b (b.trans i.le) i d

end CollatzConjecture.Ceiling.VisitPowerComparison

namespace CollatzConjecture.Ceiling.VisitPowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover DecreasingVisitPrices
open RayAccounting (visit_along visit_nonneg)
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

/-- A Jensen inequality from the budget on increasing prices.
The transform need only be convex and based at zero. -/
theorem surah_jensen {D : ℝ} {L : (ℝ → ℝ) →ₗ[ℝ] ℝ} (h : SurahBudget L)
    {φ : ℝ → ℝ} (m : Monotone φ) (n : ∀ x, 0 ≤ φ x)
    {F : ℝ → ℝ} (v : ConvexOn ℝ (Set.Ici 0) F) (z : F 0 = 0)
    (d : HasDerivAt F D (L φ)) : F (L φ) ≤ L (fun x => F (φ x)) := by
  obtain ⟨a,b⟩ := h φ m n
  obtain ⟨l,r⟩ := surah_slope v a d
  let G := fun x => D * min (φ x) (L φ) - F (min (φ x) (L φ))
  let H := fun x => F (max (φ x) (L φ)) - D * max (φ x) (L φ) - (F (L φ) - D * L φ)
  have g : L G ≤ G 1 := by
    refine (h G ?_ ?_).2
    · intro x y e
      have u := l _ _ (le_min (n x) a) (min_le_min_right (L φ) (m e)) (min_le_right ..)
      unfold G
      linarith only [u]
    intro x
    have u := l 0 _ le_rfl (le_min (n x) a) (min_le_right ..)
    unfold G
    linarith only [u,z]
  have q : 0 ≤ L H := by
    refine (h H ?_ ?_).1
    · intro x y e
      have u := r _ _ (le_max_right ..) (max_le_max_right (L φ) (m e))
      unfold H
      linarith only [u]
    intro x
    have u := r _ (max (φ x) (L φ)) le_rfl (le_max_right ..)
    unfold H
    linarith only [u]
  have t : H - G = (fun x => F (φ x)) - D • φ := by
    funext x
    simp only [H,G,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rcases le_total (φ x) (L φ) with u|u
    · rw [min_eq_left u,max_eq_right u]
      ring
    rw [min_eq_right u,max_eq_left u]
    ring
  have w := congrArg L t
  rw [map_sub,map_sub,map_smul,smul_eq_mul] at w
  unfold G at g w
  rw [min_eq_right b] at g
  linarith only [g,q,w]

theorem surah_convex {L : (ℝ → ℝ) →ₗ[ℝ] ℝ} (h : SurahBudget L)
    {φ : ℝ → ℝ} (m : Monotone φ) (n : ∀ x, 0 ≤ φ x)
    {F : ℝ → ℝ} (v : ConvexOn ℝ (Set.Ici 0) F) (z : F 0 = 0)
    (d : ∀ x : ℝ, 0 ≤ x → DifferentiableAt ℝ F x) :
    F (L φ) ≤ L (fun x => F (φ x)) ∧ L (fun x => F (φ x)) ≤ F (φ 1) - F (φ 1 - L φ) := by
  have q := surah_complement h
  refine ⟨surah_jensen h m n v z (d _ (h φ m n).1).hasDerivAt,?_⟩
  have t := surah_jensen q m n v z (d _ (q φ m n).1).hasDerivAt
  change F (φ 1 - L φ) ≤ F (φ 1) - L (fun x => F (φ x)) at t
  exact le_sub_comm.mp t

end CollatzConjecture.Ceiling.VisitPowerComparison

namespace CollatzConjecture.Ceiling.VisitPowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover DecreasingVisitPrices
open RayAccounting (visit_along visit_nonneg)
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

/-- A unit price for the exponent s, extended by zero to the left. -/
noncomputable def surahPrice (s x : ℝ) := (max x 0) ^ (s-1)

lemma surah_price (a : 1 < α) : Monotone (surahPrice α) ∧ (∀ x, 0 ≤ surahPrice α x) ∧
    surahPrice α 1 = 1 := by
  refine ⟨fun x y l => Real.rpow_le_rpow (le_max_right ..)
    (max_le_max_right 0 l) (sub_nonneg.mpr a.le),?_,?_⟩
  · intro x
    unfold surahPrice
    positivity
  simp [surahPrice]

lemma surah_weight (a : 1 < α) (b : 0 ≤ X) :
    X * surahPrice α X = X ^ α := by
  rw [surahPrice,max_eq_left b]
  have e : X ^ ((1:ℝ)+(α-1)) = X ^ (1:ℝ) * X ^ (α-1) :=
    Real.rpow_add_of_nonneg b zero_le_one (sub_nonneg.mpr a.le)
  rw [Real.rpow_one,show (1:ℝ)+(α-1) = α by ring] at e
  exact e.symm

lemma surah_raise (a : 1 < α) (b : α ≤ β) :
    1 ≤ (β-1)/(α-1) ∧
    (fun x => (surahPrice α x)^((β-1)/(α-1))) = surahPrice β := by
  refine ⟨(one_le_div (sub_pos.mpr a)).mpr (by linarith),?_⟩
  funext x
  unfold surahPrice
  rw [← Real.rpow_mul (le_max_right ..),mul_div_cancel₀ _ (sub_pos.mpr a).ne']

/-- Both sides of the comparison follow from one bound, used
with a linear statistic and its budget complement. -/
theorem surah_powers {L : (ℝ → ℝ) →ₗ[ℝ] ℝ} (h : SurahBudget L)
    (a : 1 < α) (b : α ≤ β) :
    (L (surahPrice α))^((β-1)/(α-1)) ≤ L (surahPrice β) ∧
    L (surahPrice β) ≤ 1 - (1 - L (surahPrice α))^((β-1)/(α-1)) := by
  obtain ⟨m,n,e⟩ := surah_price a
  obtain ⟨q,r⟩ := surah_raise a b
  have g : (0:ℝ) < (β-1)/(α-1) := zero_lt_one.trans_le q
  have u := surah_convex h m n (convexOn_rpow q) (Real.zero_rpow g.ne')
    (fun x _ => (Real.hasDerivAt_rpow_const (Or.inr q)).differentiableAt)
  rw [r,e,Real.one_rpow] at u
  exact u

end CollatzConjecture.Ceiling.VisitPowerComparison

namespace CollatzConjecture.Ceiling.VisitPowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover DecreasingVisitPrices
open RayAccounting (visit_along visit_nonneg)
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

/-- The gate criterion separates the two signs independently of
the unit reward. All ordinary parents count. -/
noncomputable def surahRow (f : ℕ → ℝ) (z : ℕ) : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  f z • surahEval (f z) - ∑ x ∈ parents (2*z) z, f x • surahEval (f x)

lemma surah_row (f : ℕ → ℝ) (φ : ℝ → ℝ) (z : ℕ) :
    surahRow f z φ = f z * φ (f z) - ∑ x ∈ parents (2*z) z, f x * φ (f x) := by
  simp only [surahRow,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rfl

lemma surah_noncyclic (p : DensityList f) {φ : ℝ → ℝ} (m : Monotone φ) (a : ¬Cyclic z) :
    0 ≤ surahRow f z φ := by
  have t := warp_fees p z
  rw [(felt_off p a).1] at t
  rw [surah_row,sub_nonneg,← sub_eq_zero.mp t,sum_mul]
  refine sum_le_sum fun x h => ?_
  have b : f x ≤ f z := visit_along p ⟨1,loom_par.mp h⟩
  exact mul_le_mul_of_nonneg_left (m (b.trans (sub_eq_zero.mp t).symm.le)) (visit_nonneg p x)

lemma surah_cycle (p : DensityList f) (φ : ℝ → ℝ) (a : Cyclic z) :
    surahRow f z φ = - ∑ x ∈ loomDoors z, f x * φ (f x) := by
  obtain ⟨i,m,v,_⟩ := loom_cycle a
  rw [surah_row,warp_doors m v,← sum_erase_add _ _ m,loom_cycle_eq p v (loom_par.mp m)]
  ring

lemma surah_nonpos (p : DensityList f) {φ : ℝ → ℝ} (n : ∀ x, 0 ≤ φ x) (a : Cyclic z) :
    surahRow f z φ ≤ 0 := by
  rw [surah_cycle p φ a]
  exact neg_nonpos.mpr (sum_nonneg fun x _ => mul_nonneg (visit_nonneg p x) (n _))

noncomputable def surahPlus (S : Finset ℕ) (f : ℕ → ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  ∑ z ∈ S with ¬Cyclic z, surahRow f z

noncomputable def surahMinus (S : Finset ℕ) (f : ℕ → ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  ∑ z ∈ S with Cyclic z, -(surahRow f z)

theorem surah_plus (p : DensityList f) {φ : ℝ → ℝ} (m : Monotone φ)
    (n : ∀ x, 0 ≤ φ x) (S : Finset ℕ) :
    surahPlus S f φ = ∑ z ∈ S, percalineGain f φ z := by
  rw [surahPlus,LinearMap.sum_apply,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  rw [percalineGain,← surah_row]
  split
  next h => exact (max_eq_left (surah_noncyclic p m h)).symm
  next h => exact (max_eq_right (surah_nonpos p n (not_not.mp h))).symm

theorem surah_minus (p : DensityList f) {φ : ℝ → ℝ} (m : Monotone φ)
    (n : ∀ x, 0 ≤ φ x) (S : Finset ℕ) :
    surahMinus S f φ = ∑ z ∈ S, max (-(surahRow f z φ)) 0 := by
  rw [surahMinus,LinearMap.sum_apply,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  rw [LinearMap.neg_apply]
  split
  next h => exact (max_eq_left (neg_nonneg.mpr (surah_nonpos p n h))).symm
  next h => exact (max_eq_right (neg_nonpos.mpr (surah_noncyclic p m h))).symm

end CollatzConjecture.Ceiling.VisitPowerComparison

namespace CollatzConjecture.Ceiling.VisitPowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover DecreasingVisitPrices
open RayAccounting (visit_along visit_nonneg)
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

lemma surah_binary (p : DensityList f) (S : Finset ℕ) {φ : ℝ → ℝ}
    (m : Monotone φ) (n : ∀ x, 0 ≤ φ x) :
    surahPlus S f φ ≤ f 1 * φ (f 1) + (1-f 1) * φ (1-f 1) := by
  rw [surah_plus p m n]
  exact percaline_binary p m n S

theorem surah_incoming (p : DensityList f) (S : Finset ℕ) : SurahBudget (surahPlus S f) := by
  intro φ m n
  constructor
  · rw [surah_plus p m n]
    exact sum_nonneg fun z _ => le_max_right _ _
  have g := visit_nonneg p 1
  have a := loom_one p 1
  refine (surah_binary p S m n).trans ?_
  calc
    _ ≤ f 1 * φ 1 + (1-f 1) * φ 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (m a) g)
        (mul_le_mul_of_nonneg_left (m (sub_le_self _ g)) (sub_nonneg.mpr a))
    _ = _ := by ring

lemma surah_fees (p : DensityList f) (S : Finset ℕ) : ∑ z ∈ S, loomFee f z ≤ 1 := by
  have h : (↑S : Set ℕ).PairwiseDisjoint loomDoors := by
    intro i _ j _ d
    exact disjoint_left.mpr fun x r t =>
      d ((loom_par.mp (mem_filter.mp r).1).symm.trans (loom_par.mp (mem_filter.mp t).1))
  unfold loomFee
  rw [← sum_biUnion h]
  apply loom_pack p
  intro a m
  obtain ⟨u,_,t⟩ := mem_biUnion.mp m
  exact (mem_filter.mp t).2

theorem surah_gates (p : DensityList f) (S : Finset ℕ) : SurahBudget (surahMinus S f) := by
  intro φ m n
  constructor
  · rw [surah_minus p m n]
    exact sum_nonneg fun z _ => le_max_right _ _
  rw [surahMinus,LinearMap.sum_apply]
  let A := S.filter Cyclic
  calc
    _ ≤ ∑ z ∈ A, loomFee f z * φ 1 := by
      refine sum_le_sum fun z u => ?_
      rw [LinearMap.neg_apply,surah_cycle p φ (mem_filter.mp u).2,neg_neg,loomFee,sum_mul]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (m (loom_one p x)) (visit_nonneg p x)
    _ ≤ 1 * φ 1 := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (surah_fees p A) (n 1)
    _ = _ := one_mul _

noncomputable def surahAverage (S : Finset ℕ) (f : ℕ → ℝ) :=
  (1/2:ℝ) • (surahPlus S f + surahMinus S f)

theorem surah_both (p : DensityList f) (S : Finset ℕ) : SurahBudget (surahAverage S f) := by
  intro φ m n
  obtain ⟨a,b⟩ := surah_incoming p S φ m n
  obtain ⟨c,d⟩ := surah_gates p S φ m n
  rw [surahAverage,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]
  constructor <;> linarith only [a,b,c,d]

end CollatzConjecture.Ceiling.VisitPowerComparison

namespace CollatzConjecture.Ceiling.VisitPowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover DecreasingVisitPrices
open RayAccounting (visit_along visit_nonneg)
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

/-- The order left after reserving the home versus other split
is itself a budget. -/
noncomputable def surahSplit (d : ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  d • surahEval d + (1-d) • surahEval (1-d)

lemma surah_split (d : ℝ) (φ : ℝ → ℝ) :
    surahSplit d φ = d * φ d + (1-d) * φ (1-d) := rfl

theorem surah_remainder (p : DensityList f) (S : Finset ℕ) :
    SurahBudget (surahSplit (f 1) - surahPlus S f) := by
  intro φ m n
  rw [LinearMap.sub_apply,surah_split]
  refine ⟨sub_nonneg.mpr (surah_binary p S m n),?_⟩
  have g := visit_nonneg p 1
  have a := loom_one p 1
  refine (sub_le_self _ (surah_incoming p S φ m n).1).trans ?_
  calc
    _ ≤ f 1 * φ 1 + (1-f 1) * φ 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (m a) g)
        (mul_le_mul_of_nonneg_left (m (sub_le_self _ g)) (sub_nonneg.mpr a))
    _ = _ := by ring

noncomputable def surahBalance (f : ℕ → ℝ) (s : ℝ) (z : ℕ) :=
  f z ^ s - ∑ x ∈ parents (2*z) z, f x ^ s

noncomputable def surahGain (S : Finset ℕ) (f : ℕ → ℝ) (s : ℝ) :=
  ∑ z ∈ S, max (surahBalance f s z) 0

noncomputable def surahLoss (S : Finset ℕ) (f : ℕ → ℝ) (s : ℝ) :=
  ∑ z ∈ S, max (-(surahBalance f s z)) 0

noncomputable def surahHalf (S : Finset ℕ) (f : ℕ → ℝ) (s : ℝ) :=
  (∑ z ∈ S, |surahBalance f s z|) / 2

noncomputable def surahLeft (S : Finset ℕ) (f : ℕ → ℝ) (s : ℝ) :=
  f 1 ^ s + (1-f 1)^s - surahGain S f s

lemma surah_balance (p : DensityList f) (a : 1 < α) (z : ℕ) :
    surahRow f z (surahPrice α) = surahBalance f α z := by
  rw [surah_row,surahBalance,surah_weight a (visit_nonneg p z)]
  exact congrArg (_ - ·) (sum_congr rfl fun x _ => surah_weight a (visit_nonneg p x))

lemma surah_gain (p : DensityList f) (a : 1 < α) (S : Finset ℕ) :
    surahPlus S f (surahPrice α) = surahGain S f α := by
  obtain ⟨m,n,_⟩ := surah_price a
  rw [surah_plus p m n,surahGain]
  refine sum_congr rfl fun z _ => ?_
  rw [percalineGain,← surah_row,surah_balance p a]

lemma surah_loss (p : DensityList f) (a : 1 < α) (S : Finset ℕ) :
    surahMinus S f (surahPrice α) = surahLoss S f α := by
  obtain ⟨m,n,_⟩ := surah_price a
  rw [surah_minus p m n,surahLoss]
  exact sum_congr rfl fun z _ => by rw [surah_balance p a]

lemma surah_half (p : DensityList f) (a : 1 < α) (S : Finset ℕ) :
    surahAverage S f (surahPrice α) = surahHalf S f α := by
  rw [surahAverage,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,surah_gain p a,
    surah_loss p a,surahGain,surahLoss,surahHalf,← sum_add_distrib,one_div,inv_mul_eq_div]
  refine congrArg (· / 2) (sum_congr rfl fun z _ => ?_)
  rcases le_total 0 (surahBalance f α z) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero,abs_of_nonneg h]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_add,abs_of_nonpos h]

lemma surah_left (p : DensityList f) (a : 1 < α) (S : Finset ℕ) :
    (surahSplit (f 1) - surahPlus S f) (surahPrice α) = surahLeft S f α := by
  rw [LinearMap.sub_apply,surah_split,surah_gain p a,surah_weight a (visit_nonneg p _),
    surah_weight a (sub_nonneg.mpr (loom_one p _)),surahLeft]

end CollatzConjecture.Ceiling.VisitPowerComparison

namespace CollatzConjecture.Ceiling.VisitPowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover DecreasingVisitPrices
open RayAccounting (visit_along visit_nonneg)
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

def SurahCompare (u : ℝ → ℝ) (s r : ℝ) :=
  (u s)^((r-1)/(s-1)) ≤ u r ∧ u r ≤ 1 - (1-u s)^((r-1)/(s-1))

/-- Rossi's comparison, with the same constants on both signs,
half the absolute sum, and the unused binary budget. -/
theorem surah_rossi (p : DensityList f) (S : Finset ℕ) (a : 1 < α) (b : α ≤ β) :
    SurahCompare (surahGain S f) α β ∧ SurahCompare (surahLoss S f) α β ∧
    SurahCompare (surahHalf S f) α β ∧ SurahCompare (surahLeft S f) α β := by
  have t := a.trans_le b
  have u := surah_powers (surah_incoming p S) a b
  have v := surah_powers (surah_gates p S) a b
  have w := surah_powers (surah_both p S) a b
  have x := surah_powers (surah_remainder p S) a b
  rw [surah_gain p a,surah_gain p t] at u
  rw [surah_loss p a,surah_loss p t] at v
  rw [surah_half p a,surah_half p t] at w
  rw [surah_left p a,surah_left p t] at x
  exact ⟨u,v,w,x⟩

/-- An upper using the actual home density, with no free
normalizing constant. -/
theorem surah_reserve (p : DensityList f) (S : Finset ℕ) (a : 1 < α) (b : α ≤ β) :
    surahGain S f β + (f 1 ^ α + (1-f 1)^α - surahGain S f α)^((β-1)/(α-1)) ≤
      f 1 ^ β + (1-f 1)^β := by
  have w := (surah_rossi p S a b).2.2.2.1
  unfold surahLeft at w
  exact add_le_of_le_sub_left w

lemma surah_square (f : ℕ → ℝ) (z : ℕ) : surahBalance f 2 z = targetBalance f z := by
  simp only [surahBalance,targetBalance,Real.rpow_two]

theorem surah_two (p : DensityList f) (S : Finset ℕ) (b : 2 ≤ β) :
    ((∑ z ∈ S, |targetBalance f z|) / 2)^(β-1) ≤ surahHalf S f β ∧
      surahHalf S f β ≤ 1 - (1 - (∑ z ∈ S, |targetBalance f z|) / 2)^(β-1) := by
  have w := (surah_rossi p S (by norm_num : (1:ℝ) < 2) b).2.2.1
  simpa only [SurahCompare,surahHalf,surah_square,show (2:ℝ)-1 = 1 by norm_num,div_one] using w

end CollatzConjecture.Ceiling.VisitPowerComparison

namespace CollatzConjecture.Ceiling.VisitPowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover DecreasingVisitPrices
open RayAccounting (visit_along visit_nonneg)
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

lemma surah_exp {L : (ℝ → ℝ) →ₗ[ℝ] ℝ} (h : SurahBudget L)
    {φ : ℝ → ℝ} (m : Monotone φ) (n : ∀ x, 0 ≤ φ x) (q : 0 ≤ α) :
    Real.exp (α * L φ) - 1 ≤ L (fun x => Real.exp (α * φ x) - 1) := by
  have v : ConvexOn ℝ (Set.Ici 0) (fun x => Real.exp x - 1) :=
    (convexOn_exp.sub (concaveOn_const 1 convex_univ)).subset (Set.subset_univ _) (convex_Ici _)
  have w : Monotone (α • φ) := fun _ _ e => mul_le_mul_of_nonneg_left (m e) q
  have y : ∀ x, 0 ≤ (α • φ) x := fun x => mul_nonneg q (n x)
  have g := surah_jensen h w y v (by simp) ((Real.hasDerivAt_exp _).sub_const 1)
  simp only [map_smul,Pi.smul_apply,smul_eq_mul] at g
  exact g

lemma surah_trunc (e : 0 < ε) (a : 1 < α) (x : ℝ) :
    surahPrice α x = min (surahPrice α x) (ε^(α-1)) +
      ε^(α-1) * (Real.exp ((α-1)*percalineLog ε x) - 1) := by
  have b := sub_pos.mpr a
  rcases le_total x ε with h|h
  · have l : surahPrice α x ≤ ε^(α-1) :=
      Real.rpow_le_rpow (le_max_right ..) (max_le h e.le) b.le
    rw [min_eq_left l,percalineLog,max_eq_left h,sub_self,mul_zero,
      Real.exp_zero,sub_self,mul_zero,add_zero]
  have g := e.trans_le h
  have l : ε^(α-1) ≤ surahPrice α x :=
    Real.rpow_le_rpow e.le (h.trans (le_max_left ..)) b.le
  rw [min_eq_right l,surahPrice,max_eq_left g.le,percalineLog,max_eq_right h,
    mul_sub (α-1) (Real.log x),Real.exp_sub,mul_comm (α-1) (Real.log x),mul_comm (α-1) (Real.log ε),
    ← Real.rpow_def_of_pos g,← Real.rpow_def_of_pos e]
  have r : 0 < ε^(α-1) := by positivity
  field_simp
  ring

end CollatzConjecture.Ceiling.VisitPowerComparison

namespace CollatzConjecture.Ceiling.VisitPowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover DecreasingVisitPrices
open RayAccounting (visit_along visit_nonneg)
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

/-- Clamping below one level changes the statistic by at
most the price at the level, for any of the budgets. -/
theorem surah_truncation {L : (ℝ → ℝ) →ₗ[ℝ] ℝ} (h : SurahBudget L)
    (e : 0 < ε) (a : 1 < α) :
    0 ≤ L (surahPrice α) - L (fun x => max (surahPrice α x - ε^(α-1)) 0) ∧
    L (surahPrice α) - L (fun x => max (surahPrice α x - ε^(α-1)) 0) ≤ ε^(α-1) := by
  obtain ⟨m,n,_⟩ := surah_price a
  let G := fun x => min (surahPrice α x) (ε^(α-1))
  have b : surahPrice α - (fun x => max (surahPrice α x - ε^(α-1)) 0) = G := by
    funext x
    simp only [Pi.sub_apply,G]
    rcases le_total (surahPrice α x) (ε^(α-1)) with g|g
    · rw [min_eq_left g,max_eq_right (sub_nonpos.mpr g),sub_zero]
    rw [min_eq_right g,max_eq_left (sub_nonneg.mpr g)]
    ring
  rw [← map_sub,b]
  have w := h G (fun _ _ l => min_le_min_right _ (m l)) (fun x => le_min (n x) (by positivity))
  exact ⟨w.1,w.2.trans (min_le_right ..)⟩

theorem surah_exponential {L : (ℝ → ℝ) →ₗ[ℝ] ℝ} (h : SurahBudget L)
    (e : 0 < ε) (a : 1 < α) :
    ε^(α-1) * (Real.exp ((α-1)*L (percalineLog ε)) - 1) ≤ L (surahPrice α) := by
  obtain ⟨g,b⟩ := percaline_log e
  obtain ⟨m,n,_⟩ := surah_price a
  let G := fun x => min (surahPrice α x) (ε^(α-1))
  let H := fun x => Real.exp ((α-1)*percalineLog ε x) - 1
  have t : surahPrice α = G + ε^(α-1) • H := funext (surah_trunc e a)
  have w := (h G (fun _ _ l => min_le_min_right _ (m l))
    (fun x => le_min (n x) (by positivity))).1
  rw [t,map_add,map_smul,smul_eq_mul]
  exact le_add_of_nonneg_of_le w (mul_le_mul_of_nonneg_left
    (surah_exp h g b (sub_nonneg.mpr a.le)) (by positivity))

lemma surah_log (e : 0 < ε) (l : 0 ≤ X)
    (b : ε^(α-1) * (Real.exp ((α-1)*Y) - 1) ≤ X) :
    (α-1)*Y ≤ Real.log (1 + X / ε^(α-1)) := by
  have v : 0 < ε^(α-1) := by positivity
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  rw [add_comm]
  exact sub_le_iff_le_add.mp ((le_div_iff₀ v).mpr (by rwa [mul_comm]))

end CollatzConjecture.Ceiling.VisitPowerComparison

namespace CollatzConjecture.Ceiling.VisitPowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover DecreasingVisitPrices
open RayAccounting (visit_along visit_nonneg)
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

/-- The entropy comparison works simultaneously with each real
power s>1. Here Y is the deficit from log(1/ε). -/
theorem surah_entropy {L : (ℝ → ℝ) →ₗ[ℝ] ℝ} (h : SurahBudget L)
    (e : 0 < ε) (l : ε ≤ 1) (a : 1 < α) :
    max 0 (-Real.log (ε^(α-1) + L (surahPrice α))) ≤
      (α-1) * (Real.log (1/ε) - L (percalineLog ε)) ∧
    (α-1) * (Real.log (1/ε) - L (percalineLog ε)) ≤
      Real.log (1 + (1 - L (surahPrice α))/ε^(α-1)) := by
  obtain ⟨m,n,q⟩ := surah_price a
  obtain ⟨t,u⟩ := percaline_log e
  have g : percalineLog ε 1 = Real.log (1/ε) := by
    rw [percalineLog,max_eq_right l,Real.log_div one_ne_zero e.ne']
  have v := surah_log e (h _ m n).1 (surah_exponential h e a)
  have hc := surah_complement h
  have w := surah_log e (hc _ m n).1 (surah_exponential hc e a)
  change (α-1) * (percalineLog ε 1 - L (percalineLog ε)) ≤
    Real.log (1 + (surahPrice α 1 - L (surahPrice α))/ε^(α-1)) at w
  rw [g,q] at w
  refine ⟨max_le (mul_nonneg (sub_nonneg.mpr a.le) (sub_nonneg.mpr ((h _ t u).2.trans_eq g))) ?_,w⟩
  have b : 0 < ε^(α-1) := by positivity
  have d := (h _ m n).1
  have r : 1 + L (surahPrice α) / ε^(α-1) = (ε^(α-1) + L (surahPrice α)) / ε^(α-1) := by
    rw [add_div,div_self b.ne']
  rw [r,Real.log_div (by positivity) b.ne',Real.log_rpow e] at v
  rw [one_div,Real.log_inv]
  linarith only [v]

theorem surah_score (p : DensityList f) (S : Finset ℕ) (e : 0 < ε) (l : ε ≤ 1) (a : 1 < α) :
    max 0 (-Real.log (ε^(α-1) + surahGain S f α)) ≤
      (α-1) * percalineDeficit S f ε ∧
    (α-1) * percalineDeficit S f ε ≤
      Real.log (1 + (1 - surahGain S f α)/ε^(α-1)) := by
  obtain ⟨t,u⟩ := percaline_log e
  have w := surah_entropy (surah_incoming p S) e l a
  rw [surah_gain p a,surah_plus p t u] at w
  exact w

end CollatzConjecture.Ceiling.VisitPowerComparison

namespace CollatzConjecture.Ceiling.VisitPowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover DecreasingVisitPrices
open RayAccounting (visit_along visit_nonneg)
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

lemma surah_binary_log (ε : ℝ) (d : ℝ) :
    surahSplit d (percalineLog ε) = Real.log (1/ε) - percalineEntropy ε d := by
  rw [surah_split,one_div,Real.log_inv]
  unfold percalineLog percalineEntropy
  ring

/-- Subtract the unavoidable home versus other split from the
entropy deficit, and the same reserve from the power budget. -/
theorem surah_saved (p : DensityList f) (S : Finset ℕ) (e : 0 < ε) (a : 1 < α) :
    0 ≤ (α-1) * (percalineDeficit S f ε - percalineEntropy ε (f 1)) ∧
    (α-1) * (percalineDeficit S f ε - percalineEntropy ε (f 1)) ≤
      Real.log (1 + surahLeft S f α/ε^(α-1)) := by
  refine ⟨mul_nonneg (sub_nonneg.mpr a.le) (sub_nonneg.mpr (percaline_rossi p e S)),?_⟩
  have h := surah_remainder p S
  obtain ⟨m,n,_⟩ := surah_price a
  obtain ⟨t,u⟩ := percaline_log e
  have g := surah_log e (h _ m n).1 (surah_exponential h e a)
  rw [surah_left p a,LinearMap.sub_apply,surah_binary_log,surah_plus p t u] at g
  unfold percalineDeficit
  rwa [sub_right_comm]

/-- At the square the logarithm compares directly with the
positive part of the original target balance on any finite set. -/
theorem surah_original (p : DensityList f) (S : Finset ℕ) (e : 0 < ε) (l : ε ≤ 1) :
    max 0 (-Real.log (ε + ∑ z ∈ S, max (targetBalance f z) 0)) ≤
      percalineDeficit S f ε ∧
    percalineDeficit S f ε ≤
      Real.log (1 + (1 - ∑ z ∈ S, max (targetBalance f z) 0)/ε) := by
  simpa only [surahGain,surah_square,show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one,one_mul]
    using surah_score p S e l (by norm_num : (1:ℝ) < 2)

end CollatzConjecture.Ceiling.VisitPowerComparison

namespace CollatzConjecture.Ceiling.VisitPowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover DecreasingVisitPrices
open RayAccounting (visit_along visit_nonneg)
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

/-- Summability is proved before passing to arbitrary subsets. -/
theorem surah_summable (p : DensityList f) (a : 1 < α) :
    Summable (fun z => max (surahBalance f α z) 0) ∧
    Summable (fun z => max (-(surahBalance f α z)) 0) ∧
    Summable (fun z => |surahBalance f α z|) := by
  obtain ⟨m,n,q⟩ := surah_price a
  refine ⟨summable_of_sum_le (c:=1) (fun _ => le_max_right ..) ?_,
    summable_of_sum_le (c:=1) (fun _ => le_max_right ..) ?_,
    summable_of_sum_le (c:=2) (fun _ => abs_nonneg _) ?_⟩
  · intro S
    have d := (surah_incoming p S _ m n).2
    rw [surah_gain p a,q] at d
    exact d
  · intro S
    have d := (surah_gates p S _ m n).2
    rw [surah_loss p a,q] at d
    exact d
  intro S
  have d := (surah_both p S _ m n).2
  rw [surah_half p a,q,surahHalf] at d
  simpa only [one_mul] using (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp d

lemma surah_limit (J : Set ℕ) {u : ℕ → ℝ} (h : Summable u) :
    Tendsto (fun S : Finset ℕ => ∑ z ∈ S with z ∈ J, u z) atTop
      (𝓝 (∑' z, J.indicator u z)) := by
  have t : Tendsto (fun S : Finset ℕ => ∑ z ∈ S, J.indicator u z)
      atTop (𝓝 (∑' z, J.indicator u z)) := (h.indicator J).hasSum
  refine t.congr fun S => ?_
  rw [sum_filter]
  exact sum_congr rfl fun z _ => by rw [Set.indicator]

lemma surah_pass {u : Finset ℕ → ℝ → ℝ} {w : ℝ → ℝ} (a : 1 < α) (b : α ≤ β)
    (h : ∀ S, SurahCompare (u S) α β)
    (r : Tendsto (fun S => u S α) atTop (𝓝 (w α)))
    (s : Tendsto (fun S => u S β) atTop (𝓝 (w β))) : SurahCompare w α β := by
  have g : 0 ≤ (β-1)/(α-1) := div_nonneg
    (sub_nonneg.mpr (a.le.trans b)) (sub_nonneg.mpr a.le)
  exact ⟨le_of_tendsto_of_tendsto' (r.rpow_const (Or.inr g)) s (fun S => (h S).1),
    le_of_tendsto_of_tendsto' s
      (((r.const_sub 1).rpow_const (Or.inr g)).const_sub 1) (fun S => (h S).2)⟩

end CollatzConjecture.Ceiling.VisitPowerComparison

namespace CollatzConjecture.Ceiling.VisitPowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover DecreasingVisitPrices
open RayAccounting (visit_along visit_nonneg)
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

noncomputable def surahAllGain (J : Set ℕ) (f : ℕ → ℝ) (s : ℝ) :=
  ∑' z, J.indicator (fun x => max (surahBalance f s x) 0) z

noncomputable def surahAllLoss (J : Set ℕ) (f : ℕ → ℝ) (s : ℝ) :=
  ∑' z, J.indicator (fun x => max (-(surahBalance f s x)) 0) z

noncomputable def surahAllHalf (J : Set ℕ) (f : ℕ → ℝ) (s : ℝ) :=
  (∑' z, J.indicator (fun x => |surahBalance f s x|) z) / 2

noncomputable def surahAllLeft (J : Set ℕ) (f : ℕ → ℝ) (s : ℝ) :=
  f 1 ^ s + (1-f 1)^s - surahAllGain J f s

/-- Rossi's comparison on an arbitrary subset of sites, even
when selection depends on the limiting masses. The same subset
is used on both sides. -/
theorem surah_arbitrary (p : DensityList f) (J : Set ℕ) (a : 1 < α) (b : α ≤ β) :
    SurahCompare (surahAllGain J f) α β ∧ SurahCompare (surahAllLoss J f) α β ∧
    SurahCompare (surahAllHalf J f) α β ∧ SurahCompare (surahAllLeft J f) α β := by
  let W := fun (S : Finset ℕ) => S.filter (· ∈ J)
  have h := fun S => surah_rossi p (W S) a b
  obtain ⟨g,i,t⟩ := surah_summable p a
  obtain ⟨v,j,k⟩ := surah_summable p (a.trans_le b)
  refine ⟨surah_pass (u:=fun S => surahGain (W S) f) a b (fun S => (h S).1)
      (surah_limit J g) (surah_limit J v),
    surah_pass (u:=fun S => surahLoss (W S) f) a b (fun S => (h S).2.1)
      (surah_limit J i) (surah_limit J j),
    surah_pass (u:=fun S => surahHalf (W S) f) a b (fun S => (h S).2.2.1)
      ((surah_limit J t).div_const 2) ((surah_limit J k).div_const 2),
    surah_pass (u:=fun S => surahLeft (W S) f) a b (fun S => (h S).2.2.2)
      ((surah_limit J g).const_sub _) ((surah_limit J v).const_sub _)⟩

end CollatzConjecture.Ceiling.VisitPowerComparison
