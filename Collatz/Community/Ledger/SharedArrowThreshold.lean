import Collatz.Community.Ledger.SharedArrowTable
import Collatz.Community.Ledger.DiagonalVisibility
import Collatz.Community.Ledger.RayAccounting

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
# Sharp recording depth for the shared-arrow sign test

Use the positive probability sample of depth t and L=2^h with
h >= 401t. Pool the ordinary arrows of the first n steps from
each positive start, stopping at 8. Allow any acyclic subtable.
Reuse arrows without imposing a limit on the composed length.

* jade_uniform. High meeting credit is uniformly o(1) as t,K
  grow, even when the observation depth depends on everything.
* topaz_clock. Maximum weight that can be marked through 8 is
    0 for n <= h-2, b(32) + o(1) for n=h-1,h and b(8)+o(1)
    for n >= h+1, uniformly in h,n as t tends to infinity.
  Both jumps are strict and b(32)+b(5)=b(8).
* topaz_window. Each table pays at least the square of the
  remaining limiting mass less o(1), and the canonical table
  reaches that bound up to o(1), jointly as t,K grow.
* topaz_sharp. For each sufficiently large fixed K, then for all
  sufficiently large t depending on K, for every h >= 401t and n,
  a passing table exists iff h<n AND Collatz holds. Existence at
  the first possible depth remains open.

Uses the community full common-set law, uniform_core, predecessor
positivity, diagonal visibility and the positive finite sampler.
Thanks to Ryan Sandford for the original unit-price question.
-/

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {μ : (Set ℕ → Prop) → ℝ}

/-- A common set with a point above K but no positive charge
through K. This allows a bare cycle, even if it straddles K. -/
def JadeHigh (K : ℕ) (s : Set ℕ) :=
  gain K s = 0 ∧ ∃ z ∈ s, K < z

lemma jade_cover (b : CoralMeet K n x y) : JadeHigh K (Common x y) := by
  refine ⟨opal_exclude b,?_⟩
  obtain ⟨i,_,j,_,e,v,_⟩ := b
  exact ⟨_,⟨⟨i,rfl⟩,j,e.symm⟩,v⟩

lemma jade_gone (x y : ℕ) :
    ∀ᶠ K in atTop, ¬ JadeHigh K (Common x y) := by
  by_cases b : (Common x y).Infinite
  · filter_upwards [gain_eventual (Or.inl b)] with K k h
    exact one_ne_zero (k.symm.trans h.1)
  obtain ⟨m,h⟩ := (Set.not_infinite.mp b).bddAbove
  filter_upwards [eventually_ge_atTop m] with K k u
  obtain ⟨z,u,v⟩ := u.2
  exact v.not_ge ((h u).trans k)

lemma jade_zero (N : ℕ) : ∀ᶠ K in atTop, observation N (JadeHigh K) = 0 := by
  have v : ∀ᶠ K in atTop, ∀ b ∈ square N, ¬ JadeHigh K (Common b.1 b.2) :=
    (eventually_all_finset _).mpr fun _ _ => jade_gone ..
  filter_upwards [v] with K k
  rw [← mean_event,mean,sum_eq_zero (fun b h => flag_no (k b h)),zero_div]

lemma jade_limit (p : CommonLaw μ) :
    Tendsto (fun K => μ (JadeHigh K)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨N,v⟩ := p _ (half_pos e)
  filter_upwards [jade_zero N] with K h
  rw [dist_comm,Real.dist_eq]
  have g := v N le_rfl (JadeHigh K)
  rw [h] at g
  exact g.trans_lt (half_lt_self e)

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {μ : (Set ℕ → Prop) → ℝ}

lemma jade_small (e : 0 < ε) :
    ∃ A : ℕ, ∀ t ≥ A, ∀ K ≥ A, ∀ L ≥ 2^(401*t),
      foamPair L L t (JadeHigh K) ≤ ε := by
  obtain ⟨μ,p⟩ := common_law
  obtain ⟨B,_,w⟩ := foam_law p 1 (by decide)
  have f : Tendsto (fun t : ℕ => B/(t:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨M,r⟩ := eventually_atTop.1 (w.and (f.eventually (gt_mem_nhds (half_pos e))))
  obtain ⟨N,q⟩ := eventually_atTop.1 ((jade_limit p).eventually (gt_mem_nhds (half_pos e)))
  refine ⟨max M N,?_⟩
  intro t a K k L l
  obtain ⟨i,u⟩ := r t (by omega)
  have v := i L L l l (JadeHigh K)
  rw [pow_one] at v
  change B/(t:ℝ) < ε / 2 at u
  have b : μ (JadeHigh K) < ε / 2 := q K (by omega)
  linarith only [u,b,(abs_le.mp v).2]

lemma jade_meet (L t K n : ℕ) :
    coralCredit L t n K ≤ foamPair L L t (JadeHigh K) := by
  change coralCredit L t n K ≤ pearlPair L t (fun x y => flag (JadeHigh K (Common x y)))
  refine pearl_order L t fun x y _ _ => ?_
  by_cases a : CoralMeet K n x y
  · rw [flag_yes a,flag_yes (jade_cover a)]
  rw [flag_no a]
  exact (flag_bounds _).1

lemma jade_table (q : Quartz r₀) (L t K : ℕ) :
    0 ≤ pearlPair L t (quartzHigh r₀ K) ∧
    pearlPair L t (quartzHigh r₀ K) ≤ foamPair L L t (JadeHigh K) := by
  constructor
  · rw [← pearl_zero L t]
    exact pearl_order L t fun x y _ _ => (quartz_bounds q K x y).1
  change _ ≤ pearlPair L t (fun x y => flag (JadeHigh K (Common x y)))
  refine pearl_order L t fun x y _ _ => ((quartz_bounds q K x y).2).trans ?_
  by_cases a : CoralMeet K (max (r₀ x) (r₀ y)) x y
  · rw [flag_yes a,flag_yes (jade_cover a)]
  rw [flag_no a]
  exact (flag_bounds _).1

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {μ : (Set ℕ → Prop) → ℝ}

lemma jade_price (r₀ : ℕ → ℕ) (L t K : ℕ) :
    quartzPrice r₀ L t K =
    (1-quartzMass r₀ L t 8)^2 - pearlPair L t (quartzHigh r₀ K) := by
  unfold quartzPrice quartzHigh
  rw [pearl_sub,quartz_bins,quartz_local_sum]

/-- At simultaneous large cutoffs and depths the credit vanishes
uniformly, even if every available arrow is used. -/
theorem jade_uniform (e : 0 < ε) :
    ∃ A : ℕ, ∀ t ≥ A, ∀ K ≥ A, ∀ L ≥ 2^(401*t),
      (∀ n, coralCredit L t n K ≤ ε) ∧
      ∀ r₀, Quartz r₀ → (1-quartzMass r₀ L t 8)^2 - ε ≤ quartzPrice r₀ L t K ∧
        quartzPrice r₀ L t K ≤ (1-quartzMass r₀ L t 8)^2 := by
  obtain ⟨A,b⟩ := jade_small e
  refine ⟨A,?_⟩
  intro t u K v L l
  have g := b t u K v L l
  refine ⟨fun n => (jade_meet ..).trans g,?_⟩
  intro r p
  rw [jade_price]
  obtain ⟨h,i⟩ := jade_table p L t K
  exact ⟨sub_le_sub_left (i.trans g) _,sub_le_self _ h⟩

lemma jade_one (L t : ℕ) (P : ℕ → Prop) (l : 0 < L) :
    0 ≤ foamRead L t P ∧ foamRead L t P ≤ 1 := by
  unfold foamRead
  constructor
  · rw [← spray_const l t 0]
    exact spray_order (fun i => (flag_bounds _).1) _ _
  rw [← spray_one l t]
  exact spray_order (fun i => (flag_bounds _).2) _ _

lemma jade_hit (z : ℕ) (p : DensityList f) (e : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ L ≥ 2^(401*t), |foamVisits L t z-f z| ≤ ε := by
  obtain ⟨B,_,w⟩ := foam_visits p 1 (by decide)
  have g : Tendsto (fun t : ℕ => B/(t:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [w,g.eventually (gt_mem_nhds (sq_pos_of_pos e))] with t b c L l
  have u := b L l z
  rw [pow_one] at u
  change B/(t:ℝ) < ε^2 at c
  have v := (jade_one L t (reachesTarget z) (lt_of_lt_of_le (by positivity) l)).1
  change 0 ≤ foamVisits L t z at v
  have r : 0 ≤ f z := by
    refine ge_of_tendsto' (p z) fun n => ?_
    unfold predecessorFraction positiveStartsFraction
    positivity
  have a := abs_le.mp u
  rw [abs_le]
  constructor
  · by_contra! h
    nlinarith only [c,a.1,sq_lt_sq' (show -(f z-foamVisits L t z) < ε by linarith)
      (show ε < f z-foamVisits L t z by linarith),
      mul_nonneg v (by linarith : 0 ≤ f z-foamVisits L t z)]
  by_contra! h
  nlinarith only [c,a.2,sq_lt_sq' (show -(foamVisits L t z-f z) < ε by linarith)
    h,mul_nonneg r (by linarith : 0 ≤ foamVisits L t z-f z)]

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

/-- Admissible arrow sources for recording depth n. A path need
only be generated through 8. Its earlier vertices can be reused. -/
def TopazArrow (L t n z : ℕ) :=
  ∃ x ∈ Ico (4*L) (sprayStop L t), 0 < sprayAtom L t x ∧
  ∃ i < n, collatzStep^[i] x = z ∧ ∀ j ≤ i, collatzStep^[j] x ≠ 8

def TopazWalk (P : ℕ → Prop) (x i : ℕ) :=
  collatzStep^[i] x = 8 ∧ ∀ j < i, P (collatzStep^[j] x)

noncomputable def topazRank (P : ℕ → Prop) (x : ℕ) :=
  if b : ∃ i, TopazWalk P x i then Nat.find b else 0

lemma topaz_spec (b : ∃ i, TopazWalk P x i) :
    TopazWalk P x (topazRank P x) ∧ ∀ j, TopazWalk P x j → topazRank P x ≤ j := by
  rw [topazRank,dite_eq_left b]
  exact ⟨Nat.find_spec b,fun _ => Nat.find_min' b⟩

lemma topaz_some (g : topazRank P x ≠ 0) : ∃ i, TopazWalk P x i := by
  by_contra v
  exact g (dite_eq_right v)

lemma topaz_arrow (g : topazRank P x ≠ 0) : P x :=
  (topaz_spec (topaz_some g)).1.2 0 (Nat.pos_of_ne_zero g)

lemma topaz_table (P : ℕ → Prop) : Quartz (topazRank P) := by
  constructor
  · have u : TopazWalk P 8 0 := ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    exact Nat.eq_zero_of_le_zero ((topaz_spec ⟨_,u⟩).2 0 u)
  intro x h
  obtain ⟨⟨a,b⟩,c⟩ := topaz_spec (topaz_some h)
  have f : TopazWalk P (collatzStep x) (topazRank P x-1) := by
    refine ⟨?_,?_⟩
    · rw [← Function.iterate_succ_apply,show (topazRank P x-1).succ=topazRank P x by omega,a]
    intro i u
    rw [← Function.iterate_succ_apply]
    exact b _ (by omega)
  obtain ⟨⟨e,g⟩,d⟩ := topaz_spec ⟨_,f⟩
  have v := d _ f
  have w : TopazWalk P x (topazRank P (collatzStep x)+1) := by
    refine ⟨by rw [Function.iterate_succ_apply,e],?_⟩
    intro i q
    cases i with
    | zero => exact topaz_arrow h
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact g i (by omega)
  have t := c _ w
  omega

lemma topaz_accept (P : ℕ → Prop) (x : ℕ) :
    quartzEnd (topazRank P) x = 8 ↔ ∃ i, TopazWalk P x i := by
  constructor
  · intro a
    by_cases b : topazRank P x = 0
    · rw [quartzEnd,b,Function.iterate_zero_apply] at a
      exact ⟨0,a,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    exact topaz_some b
  intro b
  exact (topaz_spec b).1.1

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

def TopazUses (P : ℕ → Prop) (r₀ : ℕ → ℕ) :=
  Quartz r₀ ∧ ∀ z, r₀ z ≠ 0 → P z

lemma topaz_best (u : TopazUses P r₀) (a : quartzEnd r₀ x = 8) :
    quartzEnd (topazRank P) x = 8 := by
  refine (topaz_accept P x).mpr ⟨r₀ x,a,?_⟩
  intro i b
  have v := quartz_rank u.1 b.le
  exact u.2 _ (by omega)

noncomputable def topazMass (L t n : ℕ) :=
  quartzMass (topazRank (TopazArrow L t n)) L t 8

theorem topaz_optimal (b : TopazUses (TopazArrow L t n) r₀) :
    quartzMass r₀ L t 8 ≤ topazMass L t n := by
  apply spray_order _ L t
  intro x
  by_cases a : quartzEnd r₀ x = 8
  · rw [flag_yes a,flag_yes (topaz_best b a)]
  rw [flag_no a]
  exact (flag_bounds _).1

lemma topaz_finite (b : TopazUses (TopazArrow L t n) r₀) : QuartzFinite r₀ := by
  refine ⟨4^n*sprayStop L t,?_⟩
  intro x h
  by_contra v
  obtain ⟨y,a,_,i,p,rfl,_⟩ := b.2 x v
  exact h.not_ge ((forward_magnitude y i).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) p.le) (mem_Ico.mp a).2.le))

lemma topaz_mono (L t : ℕ) (u : n ≤ m) : topazMass L t n ≤ topazMass L t m := by
  refine topaz_optimal (r₀:=topazRank (TopazArrow L t n)) ⟨topaz_table _,?_⟩
  intro z a
  obtain ⟨x,b,c,i,h,e,l⟩ := topaz_arrow a
  exact ⟨x,b,c,i,h.trans_le u,e,l⟩

lemma topaz_bound (L t n : ℕ) : topazMass L t n ≤ foamVisits L t 8 := by
  apply spray_order _ L t
  intro x
  by_cases a : reachesTarget 8 x
  · rw [flag_yes a]
    exact (flag_bounds _).2
  rw [flag_no a,flag_no (show quartzEnd (topazRank (TopazArrow L t n)) x ≠ 8 from fun p => a ⟨_,p⟩)]

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

lemma topaz_indicator (a : L ≤ x) (b : x < N) (u : 0 < x) :
    0 < shoalBand (fun y => if y=x then 1 else 0) L N := by
  refine sum_pos' (fun y _ => div_nonneg (by dsimp only;split <;> norm_num) (by positivity)) ?_
  exact ⟨x,mem_Ico.mpr ⟨a,b⟩,by simp;positivity⟩

lemma topaz_band (a : 4*L ≤ x) (b : x < 8*L) :
    0 < sprayG L (fun y => if y=x then 1 else 0) := by
  let f : ℕ → ℝ := fun y => if y=x then 1 else 0
  have v (p q : ℕ) := spray_band_nn (f:=f) (by intro i;unfold f;split <;> norm_num) (p*L) (q*L)
  have w {p q : ℕ} (s : p*L ≤ x) (d : x < q*L) : 0 < shoalBand f (p*L) (q*L) :=
    topaz_indicator s d (by omega)
  change 0 < sprayG L f
  rw [sprayG]
  have g : 0 < shoalBand f (4*L) (5*L)+2*shoalBand f (5*L) (6*L)+shoalBand f (6*L) (8*L) := by
    rcases lt_or_ge x (5*L) with u|u
    · linarith only [w a u,v 5 6,v 6 8]
    rcases lt_or_ge x (6*L) with q|q
    · linarith only [w u q,v 4 5,v 6 8]
    linarith only [w q b,v 4 5,v 5 6]
  linarith only [g,v 8 9,v 9 10,v 15 16]

lemma topaz_slice (a : 4*L ≤ x) (b : x < 4*(2^t*L)) :
    ∃ i < t, 4*(2^i*L) ≤ x ∧ x < 8*(2^i*L) := by
  induction t with
  | zero => simp only [pow_zero,one_mul] at b;omega
  | succ t ih =>
    rw [pow_succ',mul_assoc] at b
    rcases lt_or_ge x (4*(2^t*L)) with u|u
    · obtain ⟨i,p,q⟩ := ih u
      exact ⟨i,by omega,q⟩
    exact ⟨t,by omega,u,by omega⟩

lemma topaz_pos (a : 4*L ≤ x) (b : x < 4*(2^t*L)) : 0 < sprayAtom L t x := by
  let f : ℕ → ℝ := fun y => if y=x then 1 else 0
  have h (y : ℕ) : 0 ≤ f y := by unfold f;split <;> norm_num
  have l : 0 < L := Nat.pos_of_ne_zero (fun e => by simp [e] at b)
  obtain ⟨i,u,v,w⟩ := topaz_slice a b
  refine div_pos ?_ (spray_pos l t)
  change 0 < sprayWeight L t f
  have r : 0 ≤ sprayU L f := spray_nonneg h L 0
  rw [spray_series]
  refine add_pos_of_nonneg_of_pos r (sum_pos' (fun j _ =>
    mul_nonneg (by positivity) (spray_good h _)) ?_)
  exact ⟨i,mem_range.mpr u,mul_pos (by positivity) (topaz_band v w)⟩

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

lemma topaz_halves (z : ℕ) (u : 4 < z) (v : z ≠ 8) (i : ℕ) :
    collatzStep^[i] (2^i*z) = z ∧ ∀ j ≤ i, collatzStep^[j] (2^i*z) ≠ 8 := by
  induction i with
  | zero => simp [v]
  | succ i e =>
    have a : collatzStep (2^(i+1)*z) = 2^i*z := by
      rw [pow_succ',mul_assoc]
      simp [collatzStep]
    refine ⟨by rw [Function.iterate_succ_apply,a,e.1],?_⟩
    intro j h
    cases j with
    | zero =>
      have b : z ≤ 2^i*z := Nat.le_mul_of_pos_left _ (by positivity)
      rw [Function.iterate_zero_apply,pow_succ',mul_assoc]
      omega
    | succ j =>
      rw [Function.iterate_succ_apply,a]
      exact e.2 j (by omega)

lemma topaz_lift (a : 0 < t) (u : 4 < z) (v : z ≠ 8)
    (w : z < 4*(2^t*L)) (c : 4*L ≤ 2^i*z) (p : i < n) :
    TopazArrow L t n z := by
  have b : ∃ j : ℕ, 4*L ≤ 2^j*z := ⟨i,c⟩
  let j := Nat.find b
  have q : 4*L ≤ 2^j*z := Nat.find_spec b
  have r : j ≤ i := Nat.find_min' b c
  have l : 2^j*z < 4*(2^t*L) := by
    by_cases h : j=0
    · simpa only [h,pow_zero,one_mul] using w
    have d : 2^(j-1)*z < 4*L := lt_of_not_ge (Nat.find_min b (show j-1 < j by omega))
    have f : 2*L ≤ 2^t*L :=
      Nat.mul_le_mul_right L (Nat.le_self_pow a.ne' 2)
    rw [show j=j-1+1 by omega,pow_succ',mul_assoc]
    omega
  have d : 4*(2^t*L) ≤ sprayStop L t := by
    rw [sprayStop,mul_assoc]
    omega
  exact ⟨_,mem_Ico.mpr ⟨q,l.trans_le d⟩,topaz_pos q l,j,r.trans_lt p,topaz_halves z u v j⟩

lemma topaz_source (b : TopazArrow L t n z) :
    ∃ i < n, 4*L ≤ 2^i*z := by
  obtain ⟨x,h,_,i,p,rfl,_⟩ := b
  refine ⟨i,p,(mem_Ico.mp h).1.trans ?_⟩
  clear * - x i
  induction i generalizing x with
  | zero => simp
  | succ i e =>
    have a : x ≤ 2*collatzStep x := by
      rw [collatzStep]
      split
      · rename_i f
        have := Nat.even_iff.mp f
        omega
      omega
    rw [pow_succ',mul_assoc,Function.iterate_succ_apply]
    exact a.trans (Nat.mul_le_mul_left _ (e _))

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

lemma topaz_into (u : 16 < x) (q : TopazWalk P x i) :
    P 16 ∧ (P 5 ∨ reachesTarget 32 x) := by
  obtain ⟨a,b⟩ := q
  cases i with
  | zero => simp at a;omega
  | succ i =>
    have c := b i (Nat.lt_succ_self _)
    have v : collatzStep^[i] x = 16 := by
      rw [Function.iterate_succ_apply',collatzStep] at a
      split at a
      · rename_i p
        have := Nat.even_iff.mp p
        omega
      omega
    rw [v] at c
    refine ⟨c,?_⟩
    cases i with
    | zero => simp at v;omega
    | succ i =>
      have d := b i (by omega)
      rw [Function.iterate_succ_apply',collatzStep] at v
      split at v
      · rename_i p
        have := Nat.even_iff.mp p
        exact Or.inr ⟨i,by omega⟩
      exact Or.inl ((show collatzStep^[i] x = 5 by omega) ▸ d)

lemma topaz_sixteen (q : n+2 ≤ h) : ¬ TopazArrow (2^h) t n 16 := by
  intro b
  obtain ⟨i,a,c⟩ := topaz_source b
  have v : (2:ℕ)^(i+3) ≤ 2^h := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at v
  have g : 0 < (2:ℕ)^i := by positivity
  omega

lemma topaz_five (q : n ≤ h) : ¬ TopazArrow (2^h) t n 5 := by
  intro b
  obtain ⟨i,a,c⟩ := topaz_source b
  have v : (2:ℕ)^(i+1) ≤ 2^h := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at v
  have g : 0 < (2:ℕ)^i := by positivity
  omega

lemma topaz_order {g : ℕ → ℝ} (q : ∀ i ≥ 4*L, f i ≤ g i) (t : ℕ) :
    sprayMean L t f ≤ sprayMean L t g := by
  rw [spray_atoms,spray_atoms L t g]
  exact sum_le_sum fun x v => mul_le_mul_of_nonneg_left
    (q x (mem_Ico.mp v).1) (spray_atom_nn _ _ _)

lemma topaz_large (q : 3 ≤ h) : 16 < 4*2^h := by
  have v : (2:ℕ)^3 ≤ 2^h := Nat.pow_le_pow_right (by decide) q
  omega

theorem topaz_shut (a : 3 ≤ h) (q : n+2 ≤ h) (t : ℕ) :
    topazMass (2^h) t n = 0 := by
  refine le_antisymm ?_ (jade_one _ t _ (by positivity)).1
  let P := TopazArrow (2^h) t n
  rw [← spray_const (show 0 < (2:ℕ)^h by positivity) t 0]
  refine topaz_order (f:=fun i => flag (quartzEnd (topazRank P) i = 8)) ?_ t
  intro x v
  have e : quartzEnd (topazRank P) x ≠ 8 := by
    intro w
    obtain ⟨i,b⟩ := (topaz_accept P x).mp w
    exact topaz_sixteen q (topaz_into ((topaz_large a).trans_le v) b).1
  rw [flag_no e]

theorem topaz_middle (a : 3 ≤ h) (q : n ≤ h) (t : ℕ) :
    topazMass (2^h) t n ≤ foamVisits (2^h) t 32 := by
  let P := TopazArrow (2^h) t n
  refine topaz_order (f:=fun i => flag (quartzEnd (topazRank P) i = 8))
    (g:=fun i => flag (reachesTarget 32 i)) ?_ t
  intro x v
  by_cases e : quartzEnd (topazRank P) x = 8
  · obtain ⟨i,b⟩ := (topaz_accept P x).mp e
    have d := (topaz_into ((topaz_large a).trans_le v) b).2.resolve_left (topaz_five q)
    rw [flag_yes e,flag_yes d]
  rw [flag_no e]
  exact (flag_bounds _).1

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

lemma topaz_closed (S : Finset ℕ) (g : ∀ a ∈ S, collatzStep a ∈ S)
    (b : x ∈ S) (v : reachesTarget z x) : z ∈ S := by
  obtain ⟨i,rfl⟩ := v
  induction i with
  | zero => exact b
  | succ i e => rw [Function.iterate_succ_apply'];exact g _ e

lemma topaz_low (v : reachesTarget 32 x) : 16 ≤ x := by
  let S : Finset ℕ := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,20,22,23,26,28,34,35,40,46,52,53,70,80,106,160}
  have a : ∀ i ∈ range 16, i ∈ S := by decide
  have b : ∀ i ∈ S, collatzStep i ∈ S := by decide
  have c : 32 ∉ S := by decide
  exact le_of_not_gt fun h => c (topaz_closed _ b (a x (mem_range.mpr h)) v)

lemma topaz_tiny (v : reachesTarget 8 x) (q : x ≠ 3) : 4 < x := by
  let S : Finset ℕ := {0,1,2,4}
  have a : ∀ i ∈ range 5, i ≠ 3 → i ∈ S := by decide
  have b : ∀ i ∈ S, collatzStep i ∈ S := by decide
  have c : 8 ∉ S := by decide
  exact lt_of_not_ge fun h => c (topaz_closed _ b (a x (mem_range.mpr (by omega)) q) v)

lemma topaz_later (v : collatzStep^[i] x = z) (u : j ≤ i) :
    reachesTarget z (collatzStep^[j] x) :=
  ⟨i-j,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel u,v]⟩

lemma topaz_shift (z x i : ℕ) (h : reachesTarget z (collatzStep^[i] x)) :
    reachesTarget z x := by
  obtain ⟨j,rfl⟩ := h
  exact ⟨j+i,Function.iterate_add_apply ..⟩

lemma topaz_walk (p : ∀ z, 16 ≤ z → z ≤ H → P z)
    (v : Inside H x 32) : ∃ i, TopazWalk P x i := by
  obtain ⟨i,w,a⟩ := v
  refine ⟨2+i,by rw [Function.iterate_add_apply,w];decide,?_⟩
  intro j u
  rcases le_or_gt j i with g|g
  · exact p _ (topaz_low (topaz_later w g)) (a j g)
  have f := a i le_rfl
  rw [w] at f
  rw [show j=1+i by omega,Function.iterate_add_apply,w,show collatzStep^[1] 32=16 by decide]
  exact p _ le_rfl (by omega)

lemma topaz_almost (p : ∀ z, 4 < z → z ≠ 8 → z ≤ H → P z)
    (q : ¬ reachesTarget 3 x) (v : Inside H x 8) : ∃ i, TopazWalk P x i := by
  obtain ⟨j,w,a⟩ := v
  have r : ∃ i, collatzStep^[i] x = 8 := ⟨_,w⟩
  have b := Nat.find_min' r w
  refine ⟨Nat.find r,Nat.find_spec r,?_⟩
  intro i u
  have l := u.le.trans b
  exact p _ (topaz_tiny (topaz_later w l) (fun d => q ⟨_,d⟩))
    (Nat.find_min r u) (a i l)

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

noncomputable def topazInside (L t z : ℕ) :=
  foamRead L t (fun x => Inside (2^t*L) x z)

theorem topaz_catch (a : 0 < t) (u : 2 ≤ h) (v : h ≤ n+1) :
    topazInside (2^h) t 32 ≤ topazMass (2^h) t n := by
  let P := TopazArrow (2^h) t n
  have p (z : ℕ) (g : 16 ≤ z) (m : z ≤ 2^t*2^h) : P z := by
    refine topaz_lift (i:=h-2) a (by omega) (by omega) (by omega) ?_ (by omega)
    have e : (2:ℕ)^h = 2^(h-2)*4 := by
      conv => lhs;rw [← Nat.sub_add_cancel u,pow_add]
      rfl
    rw [e]
    have b := Nat.mul_le_mul_left ((2:ℕ)^(h-2)) g
    omega
  apply spray_order _ (2^h) t
  intro x
  by_cases b : Inside (2^t*2^h) x 32
  · have g := (topaz_accept P x).mpr (topaz_walk p b)
    rw [flag_yes b,flag_yes g]
  rw [flag_no b]
  exact (flag_bounds _).1

theorem topaz_full (a : 0 < t) (v : h < n) :
    topazInside (2^h) t 8 - foamVisits (2^h) t 3 ≤ topazMass (2^h) t n := by
  let P := TopazArrow (2^h) t n
  have p (z : ℕ) (g : 4 < z) (b : z ≠ 8) (m : z ≤ 2^t*2^h) : P z := by
    refine topaz_lift a g b (by omega) ?_ v
    rw [mul_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [topazInside,foamVisits,foamRead,foamRead,← spray_minus]
  apply spray_order _ (2^h) t
  intro x
  by_cases b : Inside (2^t*2^h) x 8
  · rw [flag_yes b]
    by_cases q : reachesTarget 3 x
    · rw [flag_yes q,sub_self]
      exact (flag_bounds _).1
    have d := (topaz_accept P x).mpr (topaz_almost p q b)
    rw [flag_no q,sub_zero,flag_yes d]
  rw [flag_no b]
  exact (sub_nonpos.mpr (flag_bounds _).1).trans (flag_bounds _).1

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

lemma topaz_dvd (a : reachesTarget 3 x) : 3 ∣ x := by
  obtain ⟨i,u⟩ := a
  induction i generalizing x with
  | zero => simp at u;omega
  | succ i e =>
    rw [Function.iterate_succ_apply] at u
    have v := e u
    rw [collatzStep] at v
    split at v
    · rename_i h
      have := Nat.even_iff.mp h
      omega
    omega

lemma topaz_three (p : DensityList f) : f 3 = 0 := by
  refine le_antisymm ?_ (visit_nonneg p _)
  refine le_of_tendsto_of_tendsto' (p 3) (target_calm 3 1) fun n => ?_
  have h : predecessorFraction 3 n = (∑ x ∈ range n, flag (reachesTarget 3 (x+1)))/(n:ℝ) := by
    simp only [predecessorFraction,positiveStartsFraction,flag,sum_boole]
  rw [h,InvariantDensity.dis]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  by_cases a : reachesTarget 3 (x+1)
  · have g : ¬reachesTarget 3 x := by
      intro b
      have := topaz_dvd a
      have := topaz_dvd b
      omega
    simp only [flag_yes a,flag_no g,sub_zero,abs_one,le_refl]
  rw [flag_no a]
  exact abs_nonneg _

lemma topaz_jump (p : DensityList f) : 0 < f 32 ∧ f 32 < f 8 ∧ 0 < f 5 := by
  have r := CertifiedTargetMargin.unit_anchor p (by decide : 0 < 5) (by decide)
  refine ⟨CertifiedTargetMargin.unit_anchor p (by decide) (by decide),?_,r⟩
  have e : ¬ Cyclic 16 := by
    rintro ⟨i,a,b⟩
    have v : collatzStep^[i] 16 ≤ 8 := by
      cases i with
      | zero => omega
      | succ i =>
        rw [Function.iterate_succ_apply,show collatzStep 16 = 8 by decide]
        exact quartz_eight _
    omega
  have t := visit_fork p e (by decide : 32 ≠ 5) (by decide) (by decide)
  have g : f 16 ≤ f 8 := visit_along p ⟨1,by decide⟩
  linarith only [r,t,g]

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

lemma topaz_partition (g : 16 < x) :
    flag (reachesTarget 8 x) - flag (reachesTarget 5 x) = flag (reachesTarget 32 x) := by
  by_cases a : reachesTarget 5 x
  · have v := follows a (show reachesTarget 8 5 from ⟨2,by decide⟩)
    have b : ¬ reachesTarget 32 x := by
      rintro ⟨j,e⟩
      obtain ⟨i,d⟩ := a
      rcases le_total i j with u|u
      · have f := topaz_low (topaz_later e u)
        omega
      let S : Finset ℕ := {1,2,4,8,16,32}
      have t : ∀ i ∈ S, collatzStep i ∈ S := by decide
      have l := topaz_later d u
      rw [e] at l
      exact (by decide : 5 ∉ S) (topaz_closed _ t (by decide) l)
    rw [flag_yes a,flag_yes v,flag_no b,sub_self]
  rw [flag_no a,sub_zero]
  have e : reachesTarget 8 x ↔ reachesTarget 32 x := by
    refine ⟨?_,fun b => follows b ⟨2,by decide⟩⟩
    rintro ⟨i,q⟩
    have d : TopazWalk (fun z => reachesTarget z x) x i := ⟨q,fun j _ => ⟨j,rfl⟩⟩
    exact (topaz_into g d).2.resolve_left a
  exact congrArg flag (propext e)

lemma topaz_pair (l : 16 < 4*L) (t : ℕ) :
    foamVisits L t 8 - foamVisits L t 5 = foamVisits L t 32 := by
  unfold foamVisits foamRead
  rw [← spray_minus,spray_atoms,spray_atoms L t (fun x => flag (reachesTarget 32 x))]
  exact sum_congr rfl fun x b =>
    congrArg (_ * ·) (topaz_partition (l.trans_le (mem_Ico.mp b).1))

theorem topaz_split (p : DensityList f) : f 32 + f 5 = f 8 := by
  by_contra b
  let δ := |f 32 + f 5 - f 8|
  have e : 0 < δ/4 := div_pos (abs_pos.mpr (sub_ne_zero.mpr b)) (by norm_num)
  obtain ⟨t,a,d,v⟩ := ((jade_hit 8 p e).and ((jade_hit 5 p e).and (jade_hit 32 p e))).exists
  let L : ℕ := max 5 (2^(401*t))
  have g : 2^(401*t) ≤ L := le_max_right ..
  have r := abs_le.mp (a L g)
  have s := abs_le.mp (d L g)
  have j := abs_le.mp (v L g)
  have y := topaz_pair (by unfold L;omega : 16 < 4*L) t
  change 0 < |f 32 + f 5 - f 8|/4 at e
  unfold δ at r s j
  rcases le_total 0 (f 32 + f 5 - f 8) with k|k
  · rw [abs_of_nonneg k] at r s j e
    linarith only [e,r.2,s.1,j.1,y]
  rw [abs_of_nonpos k] at r s j e
  linarith only [e,r.1,s.2,j.2,y]

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

lemma topaz_extra (L t : ℕ) (f : ℕ → ℝ) :
    sprayWeight L (t+1) f =
      sprayWeight L t f + (3/4:ℝ)^t*sprayG (2^t*L) f := by
  rw [spray_series,spray_series L t,sum_range_succ,add_assoc]

lemma topaz_cost (p : ∀ i j, L ≤ i → shoalBand f i j ≤ C)
    (b : L ≤ x) : sprayU x f ≤ 18*C ∧ sprayG x f ≤ 12*C := by
  have g (a d : ℕ) (u : 0 < a) := p (a*x) (d*x) (b.trans (Nat.le_mul_of_pos_left _ u))
  rw [sprayU,sprayG]
  constructor <;> linarith only [g 4 5 (by decide),g 5 6 (by decide),g 6 8 (by decide),
    g 8 9 (by decide),g 9 10 (by decide),g 15 16 (by decide)]

lemma topaz_price (p : ∀ i j, L ≤ i → shoalBand f i j ≤ C)
    (v : 0 ≤ C) (t : ℕ) :
    sprayWeight L t f ≤ 66*C := by
  suffices sprayWeight L t f + 48*((3/4:ℝ)^t*C) ≤ 66*C from
    (le_add_of_nonneg_right (by positivity)).trans this
  induction t with
  | zero =>
    rw [sprayWeight,pow_zero]
    linarith only [(topaz_cost p le_rfl).1]
  | succ t e =>
    have w := (topaz_cost p (show L ≤ 2^t*L from Nat.le_mul_of_pos_left _ (by positivity))).2
    have d := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (3/4:ℝ)^t)
    rw [topaz_extra,pow_succ]
    linarith only [e,d]

lemma topaz_cap (l : 0 < L) (p : ∀ i, |f i| ≤ 1) : sprayG L f ≤ 24 := by
  have b (a d : ℕ) (u : 0 < a) (v : a ≤ d) (w : d ≤ 3*a) :
      shoalBand f (a*L) (d*L) ≤ 2 :=
    (abs_le.mp (shoal_cap p (by positivity) (Nat.mul_le_mul_right L v)
      ((Nat.mul_le_mul_right L w).trans_eq (mul_assoc ..)))).2
  rw [sprayG]
  linarith only [b 4 5 (by decide) (by decide) (by decide),
    b 5 6 (by decide) (by decide) (by decide),b 6 8 (by decide) (by decide) (by decide),
    b 8 9 (by decide) (by decide) (by decide),b 9 10 (by decide) (by decide) (by decide),
    b 15 16 (by decide) (by decide) (by decide)]

lemma topaz_tail (l : 0 < L) (p : ∀ i, |f i| ≤ 1) (u : s ≤ t) :
    sprayWeight L t f ≤ sprayWeight L s f + 96*(3/4:ℝ)^s := by
  suffices sprayWeight L t f + 96*(3/4:ℝ)^t ≤ sprayWeight L s f + 96*(3/4:ℝ)^s
    from (le_add_of_nonneg_right (by positivity)).trans this
  induction t, u using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ e =>
    have v := mul_le_mul_of_nonneg_left (topaz_cap (by positivity : 0 < 2^t*L) p)
      (by positivity : 0 ≤ (3/4:ℝ)^t)
    rw [topaz_extra,pow_succ]
    linarith only [e,v]

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

lemma topaz_sparse (l : 0 < L) (S : Finset ℕ) (u : L ≤ i) (j : ℕ) :
    shoalBand (fun x => flag (x ∈ S)) i j ≤ (S.card:ℝ)/L := by
  let A := (Ico i j).filter (· ∈ S)
  have e : shoalBand (fun x => flag (x ∈ S)) i j = ∑ x ∈ A, (1:ℝ)/x := by
    unfold A shoalBand
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases v : x ∈ S <;> simp [v,flag]
  rw [e]
  have b : A ⊆ S := fun _ h => (mem_filter.mp h).2
  calc
    _ ≤ ∑ _x ∈ A, (1:ℝ)/L := by
      refine sum_le_sum fun x h => ?_
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast u.trans (mem_Ico.mp (mem_filter.mp h).1).1)
    _ = (A.card:ℝ)/L := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast card_le_card b) (by positivity)

lemma topaz_miss (l : 0 < L) (u : s ≤ t) (p : ∀ i, |f i| ≤ 1) (S : Finset ℕ)
    (b : ∀ x ≥ 4*L, x < sprayStop L s → x ∉ S → f x ≤ 0) :
    sprayWeight L t f ≤ 66*((S.card:ℝ)/L) + 96*(3/4:ℝ)^s := by
  refine (topaz_tail l p u).trans (add_le_add_left ?_ _)
  let g (x : ℕ) := if 4*L ≤ x ∧ x < sprayStop L s then f x else 0
  have a : ∀ x, g x ≤ flag (x ∈ S) := by
    intro x
    unfold g
    split
    · rename_i h
      by_cases v : x ∈ S
      · rw [flag_yes v]
        exact (abs_le.mp (p x)).2
      rw [flag_no v]
      exact b x h.1 h.2 v
    exact (flag_bounds _).1
  have e : sprayWeight L s f = sprayWeight L s g :=
    spray_local fun x h m => (ite_eq_left (And.intro h m)).symm
  rw [e]
  exact (spray_mono a L s).trans
    (topaz_price (fun _ j i => topaz_sparse l S i j) (by positivity) s)

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

/-- Starts in a fixed number of octaves that visit z but first
overshoot the growing ceiling cost o(L), with z fixed. -/
lemma topaz_escape (s z : ℕ) (e : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, 2^t ≤ L → ∃ S : Finset ℕ, (S.card:ℝ)/L ≤ ε ∧
      ∀ x ≥ 4*L, x < sprayStop L s → x ∉ S → reachesTarget z x → Inside (2^t*L) x z := by
  let c : ℕ := 9*2^s
  have d : 0 < c := by unfold c;positivity
  obtain ⟨J,R,B,w⟩ := uniform_core (ε/c) (by positivity)
  obtain ⟨A,b⟩ := eventually_atTop.1 (all_low_hits R z)
  have f : Tendsto (fun t : ℕ => (2:ℕ)^t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [f.eventually (eventually_ge_atTop B),
    f.eventually (eventually_ge_atTop A),f.eventually (eventually_ge_atTop (4^J*c))]
    with t r a g L l
  let N := c*L
  let H := 2^t*L
  have u : 0 < L := lt_of_lt_of_le (by positivity) l
  have v : L ≤ N := Nat.le_mul_of_pos_left L d
  have y : 4^J*N ≤ H := by
    unfold H N
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right L g
  have m : N ≤ H := (Nat.le_mul_of_pos_left N (by positivity : 0 < 4^J)).trans y
  obtain ⟨S,_,q,h⟩ := w N ((le_trans r l).trans v)
  refine ⟨S,(div_le_iff₀ (by positivity)).mpr ?_,?_⟩
  · have j : (N:ℝ) = (c:ℝ)*L := Nat.cast_mul _ _
    rw [j,← mul_assoc,div_mul_cancel₀ _ (by positivity : (c:ℝ) ≠ 0)] at q
    exact q
  intro x r₀ r₁ i p
  have q₀ : x ≤ N := Nat.le_of_lt r₁
  have o : Visible J H x := fun j k => (forward_magnitude x j).trans
    ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) k) q₀).trans y)
  have l₀ := (h H m).2 J le_rfl x (mem_Icc.mpr ⟨by omega,q₀⟩) i o
  exact low_hit l₀ (b H (((le_trans a l).trans v).trans m)) p

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

lemma topaz_cut (z : ℕ) (e : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ L ≥ 2^t, foamVisits L t z - topazInside L t z ≤ ε := by
  have v : Tendsto (fun s : ℕ => 96*(3/4:ℝ)^s) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
        (by norm_num)).const_mul 96
  obtain ⟨s,a⟩ := (v.eventually (gt_mem_nhds (show 0 < ε/10 by positivity))).exists
  change 96*(3/4:ℝ)^s < ε/10 at a
  filter_upwards [topaz_escape s z (show 0 < ε/660 by positivity),
    eventually_ge_atTop s] with t b c L l
  obtain ⟨S,h,d⟩ := b L l
  have g : 0 < L := lt_of_lt_of_le (by positivity) l
  let f := fun x => flag (reachesTarget z x) - flag (Inside (2^t*L) x z)
  have w (x : ℕ) : |f x| ≤ 1 := by
    obtain ⟨p,q⟩ := flag_bounds (reachesTarget z x)
    obtain ⟨u,i⟩ := flag_bounds (Inside (2^t*L) x z)
    unfold f
    rw [abs_le]
    constructor <;> linarith only [p,q,u,i]
  have r : ∀ x ≥ 4*L, x < sprayStop L s → x ∉ S → f x ≤ 0 := by
    intro x p q u
    unfold f
    by_cases v : reachesTarget z x
    · rw [flag_yes v,flag_yes (d x p q u v),sub_self]
    rw [flag_no v]
    exact sub_nonpos.mpr (flag_bounds _).1
  have m := topaz_miss g c w S r
  rw [foamVisits,topazInside,foamRead,foamRead,← spray_minus,sprayMean,
    div_le_iff₀ (spray_pos g t)]
  exact m.trans (by linarith only [e,a,h,mul_le_mul_of_nonneg_left (spray_mass g t) e.le])

lemma topaz_inside (p : DensityList f) (z : ℕ) (e : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ L ≥ 2^(401*t), f z - ε ≤ topazInside L t z := by
  filter_upwards [topaz_cut z (half_pos e),jade_hit z p (half_pos e)] with t b w L l
  have g : 2^t ≤ L := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t ≤ 401*t)).trans l
  linarith only [b L g,(abs_le.mp (w L l)).1]

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

/-- Three plateaux as a function of the recording depth, in
ordinary steps. Only the last is a candidate for the cofinal sign. -/
noncomputable def topazCurve (f : ℕ → ℝ) (h n : ℕ) :=
  if n+2 ≤ h then 0 else if n ≤ h then f 32 else f 8

/-- Uniform in *all* recording depths n, and all h above the
onset. The transitions occur at h-1 and h+1 exactly. -/
theorem topaz_clock (p : DensityList f) (e : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ h ≥ 401*t, ∀ n : ℕ,
      |topazMass (2^h) t n-topazCurve f h n| ≤ ε := by
  filter_upwards [topaz_inside p 8 (half_pos e),topaz_inside p 32 e,
    jade_hit 3 p (half_pos e),jade_hit 8 p e,jade_hit 32 p e,eventually_ge_atTop 1]
    with t a b c r s u h v n
  have g : (2:ℕ)^(401*t) ≤ 2^h := Nat.pow_le_pow_right (by decide) v
  have m : 3 ≤ h := by omega
  rw [topazCurve]
  split
  · rename_i w
    rw [topaz_shut m w,sub_self,abs_zero]
    exact e.le
  rename_i w
  rw [abs_le]
  split
  · rename_i k
    have d := topaz_catch (h:=h) (n:=n) (by omega : 0 < t) (by omega) (by omega)
    have j := topaz_middle m k t
    constructor <;> linarith only [b _ g,(abs_le.mp (s _ g)).2,d,j]
  rename_i k
  have y := (abs_le.mp (c _ g)).2
  rw [topaz_three p,sub_zero] at y
  have d := topaz_full (n:=n) (by omega : 0 < t) (by omega : h < n)
  have j := topaz_bound (2^h) t n
  constructor <;> linarith only [a _ g,y,d,j,(abs_le.mp (r _ g)).2]

lemma topaz_range (p : DensityList f) (h n : ℕ) :
    0 ≤ topazCurve f h n ∧ topazCurve f h n ≤ 1 := by
  rw [topazCurve]
  split
  · exact ⟨le_rfl,zero_le_one⟩
  split
  · exact unit_bounds p 32
  exact unit_bounds p 8

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

noncomputable def topazPrice (L t K n : ℕ) :=
  quartzPrice (topazRank (TopazArrow L t n)) L t K

lemma topaz_canonical (L t n : ℕ) :
    TopazUses (TopazArrow L t n) (topazRank (TopazArrow L t n)) :=
  ⟨topaz_table _,fun _ u => topaz_arrow u⟩

lemma topaz_square (b : 0 ≤ X ∧ X ≤ 1) (c : 0 ≤ Y ∧ Y ≤ 1)
    (g : |X-Y| ≤ ε/4) : |(1-X)^2-(1-Y)^2| ≤ ε/2 := by
  rw [show (1-X)^2-(1-Y)^2=(X-Y)*(X+Y-2) by ring,abs_mul]
  have z : |X+Y-2| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [b.1,b.2,c.1,c.2]
  exact (mul_le_mul g z (abs_nonneg _) ((abs_nonneg _).trans g)).trans_eq (by ring)

/-- No possible choice of acyclic subtable can beat the displayed
price curve by more than ε. The canonical successful-path table
gets within ε uniformly over depths and cutoffs. -/
theorem topaz_window (p : DensityList f) (e : 0 < ε) :
    ∃ A : ℕ, ∀ t ≥ A, ∀ h ≥ 401*t, ∀ K ≥ A, ∀ n : ℕ,
    ((∀ r₀, TopazUses (TopazArrow (2^h) t n) r₀ →
        (1-topazCurve f h n)^2-ε ≤ quartzPrice r₀ (2^h) t K) ∧
      topazPrice (2^h) t K n ≤ (1-topazCurve f h n)^2+ε) := by
  obtain ⟨M,q⟩ := jade_uniform (half_pos e)
  obtain ⟨N,r⟩ := eventually_atTop.1 (topaz_clock p (show 0 < ε/4 by positivity))
  refine ⟨max M N,?_⟩
  intro t u h b K k n
  have g : (2:ℕ)^(401*t) ≤ 2^h := Nat.pow_le_pow_right (by decide) b
  have c := (q t (by omega) K (by omega) _ g).2
  have d : 0 ≤ topazMass (2^h) t n ∧ topazMass (2^h) t n ≤ 1 :=
    jade_one (2^h) t _ (by positivity)
  have w := abs_le.mp (topaz_square d (topaz_range p h n) (r t (by omega) h b n))
  constructor
  · intro r a
    have j := pow_le_pow_left₀ (sub_nonneg.mpr d.2) (sub_le_sub_left (topaz_optimal a) 1) 2
    linarith only [j,w.1,(c r a.1).1]
  refine (c _ (topaz_canonical _ _ n).1).2.trans ?_
  change (1-topazMass (2^h) t n)^2 ≤ _
  linarith only [w.2,e]

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

/-- Last point strictly above K on the initial uninterrupted
segment, when the path subsequently reaches K or below. -/
noncomputable def topazDate (K x : ℕ) :=
  if b : ∃ i, collatzStep^[i] x ≤ K then Nat.find b else 0

noncomputable def topazLip (K x : ℕ) := collatzStep^[topazDate K x-1] x

lemma topaz_lip (a : K < x) (b : 8 ≤ K) (h : quartzEnd r₀ x = 8) :
    topazDate K x - 1 ≤ r₀ x ∧ topazLip K x ∈ Ioc K (2*K) ∧
    ∀ i ≤ topazDate K x - 1, K < collatzStep^[i] x := by
  have v : collatzStep^[r₀ x] x ≤ K := h.le.trans b
  have g : ∃ i, collatzStep^[i] x ≤ K := ⟨_,v⟩
  have e : topazDate K x = Nat.find g := dite_eq_left g
  have l := Nat.find_min' g v
  have s := Nat.find_spec g
  have q : Nat.find g ≠ 0 := by
    intro w
    rw [w,Function.iterate_zero_apply] at s
    omega
  have w (i : ℕ) (u : i ≤ topazDate K x-1) : K < collatzStep^[i] x :=
    lt_of_not_ge (Nat.find_min g (by omega))
  have p : collatzStep (topazLip K x) ≤ K := by
    unfold topazLip
    rw [e,← Function.iterate_succ_apply' collatzStep,show (Nat.find g-1).succ=Nat.find g by omega]
    exact s
  refine ⟨by omega,mem_Ioc.mpr ⟨w _ le_rfl,?_⟩,w⟩
  rw [collatzStep] at p
  split at p
  · rename_i d
    have := Nat.even_iff.mp d
    omega
  omega

lemma topaz_same (p : Quartz r₀) (a : K < x) (d : K < y) (b : 8 ≤ K)
    (u : quartzEnd r₀ x = 8) (v : quartzEnd r₀ y = 8)
    (e : topazLip K x = topazLip K y) : quartzHigh r₀ K x y = 1 := by
  obtain ⟨z,h⟩ := quartz_first (u.trans v.symm)
  rw [quartz_head p h]
  obtain ⟨i,_,_,_,rfl,_,s⟩ := h
  have c : i ≤ topazDate K x-1 := by
    apply le_of_not_gt
    intro f
    apply s _ f
    rw [← topazLip,e]
    exact quartz_walk y _ (topaz_lip d b v).1
  exact flag_yes ((topaz_lip a b u).2.2 i c)

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

def TopazBin (r₀ : ℕ → ℕ) (K z x : ℕ) :=
  quartzEnd r₀ x = 8 ∧ topazLip K x = z

noncomputable def topazBins (r₀ : ℕ → ℕ) (L t K z : ℕ) :=
  foamRead L t (TopazBin r₀ K z)

lemma topaz_diagonal (p : Quartz r₀) (a : K < x) (d : K < y) (b : 8 ≤ K) :
    ∑ z ∈ Ioc K (2*K), flag (TopazBin r₀ K z x)*flag (TopazBin r₀ K z y)
      ≤ quartzHigh r₀ K x y := by
  by_cases v : ∃ z, TopazBin r₀ K z x ∧ TopazBin r₀ K z y
  · obtain ⟨z,f,g⟩ := v
    have e := topaz_same p a d b f.1 g.1 (f.2.trans g.2.symm)
    have h : z ∈ Ioc K (2*K) := f.2 ▸ (topaz_lip a b f.1).2.1
    rw [sum_eq_single_of_mem _ h,flag_yes f,flag_yes g,e,one_mul]
    intro w _ u
    rw [flag_no (show ¬ TopazBin r₀ K w x from fun i => u (i.2.symm.trans f.2)),zero_mul]
  refine le_trans (le_of_eq (sum_eq_zero ?_)) (quartz_bounds p K x y).1
  intro z _
  by_cases f : TopazBin r₀ K z x
  · rw [flag_no (show ¬ TopazBin r₀ K z y from fun g => v ⟨_,f,g⟩),mul_zero]
  rw [flag_no f,zero_mul]

lemma topaz_sum (l : K < 4*L) (b : 8 ≤ K) (r₀ : ℕ → ℕ) (t : ℕ) :
    ∑ z ∈ Ioc K (2*K), topazBins r₀ L t K z = quartzMass r₀ L t 8 := by
  unfold topazBins quartzMass foamRead
  rw [← spray_sum_all L t (fun z x => flag (TopazBin r₀ K z x)),spray_atoms,
    spray_atoms L t (fun x => flag (quartzEnd r₀ x = 8))]
  refine sum_congr rfl fun x u => congrArg (sprayAtom L t x * ·) ?_
  by_cases h : quartzEnd r₀ x = 8
  · have c := (topaz_lip (l.trans_le (mem_Ico.mp u).1) b h).2.1
    rw [sum_eq_single_of_mem _ c,flag_yes h,flag_yes (show TopazBin r₀ K (topazLip K x) x
      from ⟨h,rfl⟩)]
    intro w _ q
    exact flag_no fun g => q g.2.symm
  rw [flag_no h,sum_eq_zero (fun z _ => flag_no (show ¬ TopazBin r₀ K z x from fun g => h g.1))]

lemma topaz_squares (l : K < 4*L) (b : 8 ≤ K) (p : Quartz r₀) (t : ℕ) :
    ∑ z ∈ Ioc K (2*K), topazBins r₀ L t K z ^ 2 ≤ pearlPair L t (quartzHigh r₀ K) := by
  refine le_trans ?_ (pearl_order L t fun x y u v =>
    topaz_diagonal p (l.trans_le u) (l.trans_le v) b)
  rw [pearl_sum L t _ (fun z x y => flag (TopazBin r₀ K z x)*flag (TopazBin r₀ K z y))]
  exact le_of_eq (sum_congr rfl fun z _ => by rw [pearl_product,sq];rfl)

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

/-- Distinct occupied high entries are enough. Keep all K
slots here, without using that the last high vertex is even. -/
theorem topaz_width (l : K < 4*L) (b : 8 ≤ K) (p : Quartz r₀) (t : ℕ) :
    quartzMass r₀ L t 8 ^ 2 ≤ (K:ℝ)*pearlPair L t (quartzHigh r₀ K) := by
  have v := sum_mul_sq_le_sq_mul_sq (Ioc K (2*K)) (fun _ => (1:ℝ)) (topazBins r₀ L t K)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,
    show 2*K-K=K by omega] at v
  rw [topaz_sum l b] at v
  exact v.trans (mul_le_mul_of_nonneg_left (topaz_squares l b p t) (by positivity))

lemma topaz_pass (l : K < 4*L) (b : 8 ≤ K) (p : Quartz r₀)
    (w : 1-quartzMass r₀ L t 8 < 1/((K:ℝ)+1)) :
    quartzPrice r₀ L t K < 0 := by
  let G := quartzMass r₀ L t 8
  have d : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have f : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have g : (K:ℝ)*(1-G) < G := by
    change 1-G < 1/((K:ℝ)+1) at w
    rw [lt_div_iff₀ (by positivity)] at w
    linarith only [w]
  have v : 0 ≤ 1-G := sub_nonneg.mpr (jade_one L t _ (by omega)).2
  have j := mul_self_lt_mul_self (mul_nonneg d.le v) g
  have q : (K:ℝ)*(1-G)^2 ≤ (K:ℝ)*(1-G)*((K:ℝ)*(1-G)) := by
    have m := mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ (K:ℝ)*(1-G)^2)
    linarith only [m]
  rw [jade_price,sub_neg]
  refine (mul_lt_mul_iff_right₀ d).mp (lt_of_lt_of_le (q.trans_lt j) ?_)
  rw [← sq]
  exact topaz_width l b p t

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

/-- Existence of a passing acyclic subtable using exclusively
witnessed arrows, with no prescribed way to select the subtable. -/
def TopazPass (t h K n : ℕ) :=
  ∃ r₀, TopazUses (TopazArrow (2^h) t n) r₀ ∧ quartzPrice r₀ (2^h) t K ≤ 0

theorem topaz_early :
    ∃ A : ℕ, ∀ t ≥ A, ∀ h ≥ 401*t, ∀ K ≥ A, ∀ n ≤ h, ¬ TopazPass t h K n := by
  obtain ⟨f,p⟩ := density_list
  obtain ⟨a,b,_⟩ := topaz_jump p
  have v := b.trans_le (unit_bounds p 8).2
  have g : 0 < (1-f 32)^2 := sq_pos_of_pos (sub_pos.mpr v)
  obtain ⟨A,u⟩ := topaz_window p (half_pos g)
  refine ⟨A,?_⟩
  rintro t q h c K k n w ⟨r,d,j⟩
  have y : topazCurve f h n ≤ f 32 := by
    rw [topazCurve,ite_eq_left w]
    split <;> first | exact a.le | exact le_rfl
  have z := pow_le_pow_left₀ (sub_nonneg.mpr v.le) (sub_le_sub_left y 1) 2
  linarith only [g,z,(u t q h c K k n).1 r d,j]

theorem topaz_failure (v : ¬ ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) :
    ∃ A : ℕ, ∀ t ≥ A, ∀ h ≥ 401*t, ∀ K ≥ A, ∀ n, ¬ TopazPass t h K n := by
  by_contra! h
  refine v (quartz_criterion ?_)
  intro ε e A
  obtain ⟨t,a,m,b,K,k,_,r,d,j⟩ := h A
  exact ⟨t,a,2^m,Nat.pow_le_pow_right (by decide) b,K,k,r,d.1,j.trans e.le⟩

end CollatzConjecture.Ceiling.SharedArrowThreshold

namespace CollatzConjecture.Ceiling.SharedArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable DiagonalVisibility RayAccounting EndpointVariation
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

theorem topaz_late (v : ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1)
    (b : 8 ≤ K) :
    ∀ᶠ t : ℕ in atTop, ∀ h ≥ 401*t, ∀ n > h, topazPrice (2^h) t K n < 0 := by
  obtain ⟨f,p⟩ := density_list
  have y : f 8 = 1 := by
    rw [CertifiedTargetMargin.same_density p]
    refine tendsto_nhds_unique (p 1) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with k a
    have g : ∀ i : ℕ, reachesTarget 1 (i+1) := fun i => v _ (by omega)
    simp [predecessorFraction,positiveStartsFraction,g,a.ne']
  have e : 0 < 1/((K:ℝ)+1) := by positivity
  have z : Tendsto (fun t : ℕ => (2:ℕ)^t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [topaz_clock p (half_pos e),z.eventually (eventually_gt_atTop K)]
    with t w c h r n s
  have g : (2:ℕ)^t ≤ 2^h := Nat.pow_le_pow_right (by decide) (by omega)
  have l : K < 4*2^h := (lt_of_lt_of_le c g).trans_le (by omega)
  have j := (abs_le.mp (w h r n)).1
  rw [topazCurve,ite_eq_right (by omega : ¬ n+2 ≤ h),ite_eq_right s.not_ge,y] at j
  refine topaz_pass l b (topaz_table _) ?_
  change 1-topazMass (2^h) t n < _
  linarith only [e,j]

/-- At each sufficiently large *fixed* cutoff, all sufficiently
large samples have the same sharp dichotomy at once for every
recording depth. Neither of the two cases is assumed. The onset
for t can depend on K. -/
theorem topaz_sharp :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ t : ℕ in atTop, ∀ h ≥ 401*t, ∀ n : ℕ,
    TopazPass t h K n ↔ h < n ∧
      (∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) := by
  by_cases v : ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1
  · obtain ⟨A,a⟩ := topaz_early
    filter_upwards [eventually_ge_atTop A,eventually_ge_atTop 8] with K k b
    filter_upwards [eventually_ge_atTop A,topaz_late v b] with t u w h r n
    exact ⟨fun l => ⟨lt_of_not_ge (fun d => a t u h r K k n d l),v⟩,
      fun l => ⟨_,topaz_canonical _ _ _,(w h r n l.1).le⟩⟩
  obtain ⟨A,a⟩ := topaz_failure v
  filter_upwards [eventually_ge_atTop A] with K k
  filter_upwards [eventually_ge_atTop A] with t u h r n
  exact ⟨fun l => (a t u h r K k n l).elim,fun l => (v l.2).elim⟩

end CollatzConjecture.Ceiling.SharedArrowThreshold
