import Collatz.Community.Ledger.VisitThresholdIndex
import Collatz.Community.Ledger.CertifiedTargetMargin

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
# Decreasing prices on visited sites and Alfred Rossi's entropy test

For the ordinary graph and natural visit densities, date zero included.
Uses VisitThresholdIndex for the cover and CertifiedTargetMargin for
the home density. Following Alfred Rossi's general message
277049923569413ea4ec26085deaa833 responding to n-0f6ebadc0e, and the
two-price proof in n-ed802f51e8.

* percaline_path. Pay a nonnegative amount at each distinct site of
  a single prefix, nonincreasing under the next step. For any test at
  most one, the cumulative weighted increase is at most the initial
  price times one minus the initial test. This includes repetitions.
* percaline_sum. For any finite choice of targets, a decreasing
  price times the mass has incoming less outgoing total bounded by
  the mean starting budget. This yields percaline_binary for the
  positive parent gains of any nonnegative nondecreasing unit reward.
* percaline_cap, percaline_total. The parent balances after clipping
  visit masses at t>0 have total absolute value at most 2t. Their
  signed sum on any list has absolute value at most t.
* percaline_rossi. Use x log(max(t,x)/t) at each mass. The shortfall
  of the positive parent gains from log(1/t) on any finite set is
  at least the truncated entropy of the home versus other split.
* percaline_test, percaline_cofinal. At any ONE fixed t in (0,1),
  attainment at some finite set is equivalent to convergence from
  all positive starts. Approximate attainment with thresholds free
  to vary below a fixed number less than one is also equivalent.

These criteria use true limiting visit densities. Attainment is
open. No trit asymptotic or rate estimate is assumed.
-/

namespace CollatzConjecture.Ceiling.DecreasingVisitPrices
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover
open CertifiedTargetMargin (unit_anchor same_density)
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

/-- Distinct sites strictly before date n, including any repeated
site only once. -/
def percalinePath (a n : ℕ) :=
  (range n).image (fun j => collatzStep^[j] a)

lemma percaline_mem :
    z ∈ percalinePath a n ↔ ∃ j < n, collatzStep^[j] a = z := by
  simp only [percalinePath,mem_image,mem_range]

lemma percaline_next (a n : ℕ) :
    percalinePath a (n+1) = insert (collatzStep^[n] a) (percalinePath a n) := by
  rw [percalinePath,range_add_one,image_insert]; rfl

lemma percaline_repeat (d : collatzStep^[n] a ∈ percalinePath a n) :
    collatzStep^[n+1] a ∈ percalinePath a (n+1) := by
  obtain ⟨j,l,e⟩ := percaline_mem.mp d
  exact percaline_mem.mpr ⟨j+1,by omega,by rw [Function.iterate_succ_apply',e,
    Function.iterate_succ_apply']⟩

/-- A nonnegative site price that never increases along the path. -/
def PercalinePrice (w : ℕ → ℝ) :=
  (∀ x, 0 ≤ w x) ∧ (∀ x, w (collatzStep x) ≤ w x)

noncomputable def percalineCost (w P : ℕ → ℝ) (x : ℕ) :=
  w x * (P (collatzStep x) - P x)

theorem percaline_path (u : PercalinePrice w) (b : ∀ x, f x ≤ 1) (a n : ℕ) :
    let C := ∑ x ∈ percalinePath a n, percalineCost w f x
    C ≤ w a * (1-f a) ∧
      (collatzStep^[n] a ∉ percalinePath a n →
        C + w (collatzStep^[n] a) * (1 - f (collatzStep^[n] a)) ≤ w a * (1-f a)) := by
  induction n with
  | zero =>
    simp only [percalinePath,range_zero,image_empty,sum_empty,Function.iterate_zero_apply,zero_add]
    exact ⟨mul_nonneg (u.1 _) (sub_nonneg.mpr (b _)), fun _ => le_rfl⟩
  | succ n ih =>
    dsimp only at ih ⊢
    by_cases d : collatzStep^[n] a ∈ percalinePath a n
    · refine ⟨?_,fun m => (m (percaline_repeat d)).elim⟩
      rw [percaline_next,insert_eq_of_mem d]
      exact ih.1
    rw [percaline_next,sum_insert d,Function.iterate_succ_apply',percalineCost]
    have l := ih.2 d
    have q := mul_le_mul_of_nonneg_right (u.2 (collatzStep^[n] a))
      (sub_nonneg.mpr (b (collatzStep (collatzStep^[n] a))))
    have p := mul_nonneg (u.1 (collatzStep^[n] a))
      (sub_nonneg.mpr (b (collatzStep (collatzStep^[n] a))))
    exact ⟨by linarith only [l,p],fun _ => by linarith only [l,q]⟩

end CollatzConjecture.Ceiling.DecreasingVisitPrices

namespace CollatzConjecture.Ceiling.DecreasingVisitPrices
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover
open CertifiedTargetMargin (unit_anchor same_density)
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

lemma percaline_hit (a : ℕ) (S : Finset ℕ) :
    ∃ n, ∀ z ∈ S, reachesTarget z a → z ∈ percalinePath a n := by
  suffices ∀ᶠ n : ℕ in atTop, ∀ z ∈ S, reachesTarget z a → z ∈ percalinePath a n from
    this.exists
  refine (Finset.eventually_all S).mpr fun z _ => ?_
  by_cases h : reachesTarget z a
  · obtain ⟨i,l⟩ := h
    filter_upwards [eventually_gt_atTop i] with n b
    exact fun _ => percaline_mem.mpr ⟨i,b,l⟩
  exact Eventually.of_forall fun _ p => (h p).elim

lemma percaline_one (u : PercalinePrice w) (b : ∀ x, f x ≤ 1)
    (l : ∀ x, 0 ≤ f x) (c : ∀ x ∉ S, percalineCost w f x = 0) (a : ℕ) :
    ∑ x ∈ S, flag (reachesTarget x a) * percalineCost w f x ≤ w a := by
  obtain ⟨n,h⟩ := percaline_hit a S
  let A := S.filter fun x => reachesTarget x a
  have d : A ⊆ percalinePath a n := by
    intro x m
    exact h x (mem_filter.mp m).1 (mem_filter.mp m).2
  have q : ∑ x ∈ S, flag (reachesTarget x a) * percalineCost w f x =
      ∑ x ∈ A, percalineCost w f x := by
    unfold A
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases v : reachesTarget x a
    · rw [flag_yes v,one_mul,ite_eq_left v]
    rw [flag_no v,zero_mul,ite_eq_right v]
  have r : ∀ x ∈ percalinePath a n, x ∉ A → percalineCost w f x = 0 := by
    intro x m v
    obtain ⟨i,_,e⟩ := percaline_mem.mp m
    exact c x fun s => v (mem_filter.mpr ⟨s,i,e⟩)
  rw [q,sum_subset d r]
  exact (percaline_path u b a n).1.trans
    (mul_le_of_le_one_right (u.1 _) (sub_le_self _ (l _)))

end CollatzConjecture.Ceiling.DecreasingVisitPrices

namespace CollatzConjecture.Ceiling.DecreasingVisitPrices
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover
open CertifiedTargetMargin (unit_anchor same_density)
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

lemma percaline_mean {B₀ : ℕ → ℝ} (p : DensityList f) (u : PercalinePrice w)
    (b : ∀ x, F x ≤ 1) (l : ∀ x, 0 ≤ F x)
    (c : ∀ x ∉ S, percalineCost w F x = 0)
    (d : ∀ n : ℕ, w n ≤ B₀ n)
    (a : Tendsto (Av (fun j => B₀ (j+1))) atTop (𝓝 C)) :
    ∑ x ∈ S, f x * percalineCost w F x ≤ C := by
  refine le_of_tendsto_of_tendsto
    (tendsto_finsetSum S (fun x _ => (p x).mul_const (percalineCost w F x))) a ?_
  apply Eventually.of_forall
  intro N
  have g (x : ℕ) : predecessorFraction x N =
      (∑ i ∈ range N, flag (reachesTarget x (i+1))) / N := by
    simp only [flag,sum_boole,predecessorFraction,positiveStartsFraction]
  simp only [Av,g,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
  rw [sum_comm]
  exact div_le_div_of_nonneg_right
    (sum_le_sum (fun i _ => (percaline_one u b l c (i+1)).trans (d _))) (Nat.cast_nonneg _)

lemma percaline_outgoing (S : Finset ℕ) (g : ℕ → ℝ) (N : ℕ) (m : S ⊆ range N) :
    ∑ z ∈ S, ∑ x ∈ parents (2*z) z, g x =
      ∑ x ∈ range (2*N), g x * flag (collatzStep x ∈ S) := by
  let A := (range (2*N)).filter fun i => collatzStep i ∈ S
  have q : ∀ i ∈ A, collatzStep i ∈ S := fun i h => (mem_filter.mp h).2
  have r (z : ℕ) (a : z ∈ S) :
      parents (2*z) z = A.filter fun i => collatzStep i = z := by
    ext x
    simp only [A,parents,mem_filter,mem_range]
    have b := surtout_below x
    have l := mem_range.mp (m a)
    constructor
    · rintro ⟨_,v⟩
      exact ⟨⟨by omega,v ▸ a⟩,v⟩
    rintro ⟨_,v⟩
    exact ⟨by omega,v⟩
  rw [sum_congr rfl (fun z hz => congrArg (fun T => ∑ i ∈ T, g i) (r z hz)),
    sum_fiberwise_of_maps_to q]
  unfold A
  simp only [sum_filter,flag,mul_ite,mul_one,mul_zero]

end CollatzConjecture.Ceiling.DecreasingVisitPrices

namespace CollatzConjecture.Ceiling.DecreasingVisitPrices
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover
open CertifiedTargetMargin (unit_anchor same_density)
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

/-- Incoming price minus outgoing price. -/
noncomputable def percalineRow (f w : ℕ → ℝ) (z : ℕ) :=
  (∑ x ∈ parents (2*z) z, f x * w x) - f z * w z

lemma percaline_nonneg (p : DensityList f) (u : PercalinePrice w) (z : ℕ) :
    0 ≤ percalineRow f w z := by
  apply sub_nonneg.mpr
  have a : f z ≤ ∑ x ∈ parents (2*z) z, f x := sub_nonneg.mp (surtout_extra p z).1
  refine (mul_le_mul_of_nonneg_right a (u.1 _)).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun i m => mul_le_mul_of_nonneg_left ?_ (visit_nonneg p i)
  rw [← (mem_filter.mp m).2]
  exact u.2 i

/-- This holds on any list, even if a path enters and leaves it many
times or contains a cycle. The budget can depend on the input. -/
theorem percaline_sum {B₀ : ℕ → ℝ} (p : DensityList f) (u : PercalinePrice w)
    (d : ∀ n : ℕ, w n ≤ B₀ n)
    (a : Tendsto (Av (fun j => B₀ (j+1))) atTop (𝓝 C)) (S : Finset ℕ) :
    ∑ z ∈ S, percalineRow f w z ≤ C := by
  obtain ⟨N,m⟩ := S.exists_nat_subset_range
  let F (i : ℕ) := flag (i ∈ S)
  have b (x : ℕ) : F x ≤ 1 := by unfold F flag; split <;> norm_num
  have l (x : ℕ) : 0 ≤ F x := by unfold F flag; split <;> norm_num
  have c (x : ℕ) (g : x ∉ range (2*N)) : percalineCost w F x = 0 := by
    rw [mem_range] at g
    have r : x ∉ S := fun h => g (lt_of_lt_of_le (mem_range.mp (m h)) (by omega))
    have s : collatzStep x ∉ S := by
      intro h
      have := mem_range.mp (m h)
      have := surtout_below x
      omega
    unfold percalineCost F
    rw [flag_no r,flag_no s,sub_self,mul_zero]
  have z : ((range (2*N)).filter fun i => i ∈ S) = S := by
    ext x
    rw [mem_filter,mem_range]
    exact ⟨And.right,fun h => ⟨lt_of_lt_of_le (mem_range.mp (m h)) (by omega),h⟩⟩
  have t : ∑ x ∈ S, f x * w x = ∑ x ∈ range (2*N), f x*w x*F x := by
    have q := Finset.sum_filter (s:=range (2*N)) (fun i => i ∈ S) (fun x => f x*w x)
    rw [z] at q
    simpa only [F,flag,mul_ite,mul_one,mul_zero] using q
  have h := percaline_mean p u b l c d a
  simp only [percalineRow,sum_sub_distrib]
  rw [percaline_outgoing _ (fun x => f x*w x) _ m,t]
  simpa only [percalineCost,mul_sub,← mul_assoc,sum_sub_distrib,F] using h

end CollatzConjecture.Ceiling.DecreasingVisitPrices

namespace CollatzConjecture.Ceiling.DecreasingVisitPrices
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover
open CertifiedTargetMargin (unit_anchor same_density)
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

/-- The two prices according to membership in the home basin. -/
noncomputable def percalineTwo (X Y : ℝ) (x : ℕ) :=
  if reachesTarget 1 x then X else Y

lemma percaline_home (x : ℕ) :
    reachesTarget 1 (collatzStep x) ↔ reachesTarget 1 x := by
  refine ⟨fun h => follows ⟨1,rfl⟩ h,?_⟩
  rintro ⟨i,h⟩
  cases i with
  | zero =>
    change x = 1 at h
    subst x
    exact ⟨2,by decide⟩
  | succ i =>
    exact ⟨i,by rwa [Function.iterate_succ_apply] at h⟩

lemma percaline_invariant (X Y : ℝ) (x : ℕ) :
    percalineTwo X Y (collatzStep x) = percalineTwo X Y x := by
  simp only [percalineTwo,percaline_home]

lemma percaline_average (p : DensityList f) (X Y : ℝ) :
    Tendsto (Av (fun j => percalineTwo X Y (j+1))) atTop (𝓝 (f 1*X+(1-f 1)*Y)) := by
  have d := ((p 1).mul_const X).add (((tendsto_const_nhds (x:=(1:ℝ))).sub (p 1)).mul_const Y)
  apply d.congr'
  filter_upwards [eventually_gt_atTop 0] with n l
  have h : (n:ℝ) ≠ 0 := by positivity
  have b (x : ℕ) : percalineTwo X Y x = flag (reachesTarget 1 x)*(X-Y)+Y := by
    by_cases v : reachesTarget 1 x
    · rw [percalineTwo,ite_eq_left v,flag_yes v]; ring
    rw [percalineTwo,ite_eq_right v,flag_no v]; ring
  have u : (∑ i ∈ range n, flag (reachesTarget 1 (i+1))) / n = predecessorFraction 1 n :=
    by simp only [flag,sum_boole,predecessorFraction,positiveStartsFraction]
  simp only [Av,b,sum_add_distrib,← Finset.sum_mul,sum_const,card_range,nsmul_eq_mul,← u]
  field_simp
  ring

lemma percaline_outside (p : DensityList f) (o : ¬reachesTarget 1 x) : f x ≤ 1 - f 1 := by
  have h (a : ℕ) : flag (reachesTarget x a) ≤ percalineTwo 0 1 a := by
    by_cases v : reachesTarget 1 a
    · have r : ¬reachesTarget x a := by
        rintro ⟨j,rfl⟩
        have q (i : ℕ) : reachesTarget 1 (collatzStep^[i] a) := by
          induction i with
          | zero => exact v
          | succ i b => rw [Function.iterate_succ_apply',percaline_home]; exact b
        exact o (q j)
      rw [flag_no r,percalineTwo,ite_eq_left v]
    rw [percalineTwo,ite_eq_right v]
    unfold flag
    split <;> norm_num
  have c := percaline_average p 0 1
  rw [mul_zero,zero_add,mul_one] at c
  apply le_of_tendsto_of_tendsto (p x) c
  apply Eventually.of_forall
  intro N
  have d : predecessorFraction x N =
      (∑ i ∈ range N, flag (reachesTarget x (i+1))) / N := by
    simp only [flag,sum_boole,predecessorFraction,positiveStartsFraction]
  rw [d,Av]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h _)) (Nat.cast_nonneg _)

end CollatzConjecture.Ceiling.DecreasingVisitPrices

namespace CollatzConjecture.Ceiling.DecreasingVisitPrices
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover
open CertifiedTargetMargin (unit_anchor same_density)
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

/-- Positive part of the parent balance with a variable unit reward. -/
noncomputable def percalineGain (f : ℕ → ℝ) (φ : ℝ → ℝ) (z : ℕ) :=
  max (f z * φ (f z) - ∑ x ∈ parents (2*z) z, f x * φ (f x)) 0

lemma percaline_price (p : DensityList f) {φ : ℝ → ℝ} (m : Monotone φ)
    (b : ∀ x, φ (f x) ≤ w x) (q : ∀ x, w (collatzStep x) = w x) :
    PercalinePrice (fun x => w x - φ (f x)) := by
  refine ⟨fun x => sub_nonneg.mpr (b x),fun x => ?_⟩
  simp only [q]
  exact sub_le_sub_left (m (visit_along p ⟨1,rfl⟩)) _

lemma percaline_local (p : DensityList f) {φ : ℝ → ℝ} (m : Monotone φ)
    (l : ∀ x, 0 ≤ w x) (b : ∀ x, φ (f x) ≤ w x)
    (q : ∀ x, w (collatzStep x) = w x) (z : ℕ) :
    percalineGain f φ z ≤ percalineRow f (fun x => w x - φ (f x)) z := by
  refine max_le ?_ (percaline_nonneg p (percaline_price p m b q) z)
  have a : ∑ x ∈ parents (2*z) z, f x * w x =
      (∑ x ∈ parents (2*z) z, f x) * w z := by
    rw [Finset.sum_mul]
    refine sum_congr rfl fun x u => ?_
    have r := q x
    rw [(mem_filter.mp u).2] at r
    rw [r]
  have g : f z ≤ ∑ x ∈ parents (2*z) z, f x := sub_nonneg.mp (surtout_extra p z).1
  simp only [percalineRow,mul_sub,sum_sub_distrib,a]
  linarith only [mul_le_mul_of_nonneg_right g (l z)]

/-- Any nondecreasing nonnegative unit reward has a finite-list
upper bound given by the two masses of the home split. -/
theorem percaline_binary (p : DensityList f) {φ : ℝ → ℝ}
    (m : Monotone φ) (n : ∀ x, 0 ≤ φ x) (S : Finset ℕ) :
    ∑ z ∈ S, percalineGain f φ z ≤ f 1 * φ (f 1) + (1-f 1) * φ (1-f 1) := by
  let V := percalineTwo (φ (f 1)) (φ (1-f 1))
  have b (x : ℕ) : φ (f x) ≤ V x := by
    unfold V percalineTwo
    split
    next h => exact m (visit_along p h)
    next h => exact m (percaline_outside p h)
  have l (x : ℕ) : 0 ≤ V x := (n (f x)).trans (b x)
  have q (x : ℕ) : V (collatzStep x) = V x := percaline_invariant _ _ x
  exact (sum_le_sum (fun z _ => percaline_local p m l b q z)).trans
    (percaline_sum p (percaline_price p m b q)
      (fun x => sub_le_self _ (n _)) (percaline_average p _ _) S)

end CollatzConjecture.Ceiling.DecreasingVisitPrices

namespace CollatzConjecture.Ceiling.DecreasingVisitPrices
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover
open CertifiedTargetMargin (unit_anchor same_density)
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

lemma percaline_uniform (p : DensityList f) (u : PercalinePrice w)
    (b : ∀ x, w x ≤ ε) (S : Finset ℕ) :
    ∑ z ∈ S, percalineRow f w z ≤ ε := by
  apply percaline_sum p u (B₀:=fun _ => ε) b
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n a
  have t : (n:ℝ) ≠ 0 := by positivity
  simp only [Av,sum_const,card_range,nsmul_eq_mul]
  field_simp

noncomputable def percalineUpper (f : ℕ → ℝ) (ε : ℝ) (x : ℕ) :=
  ε^2 / max ε (f x)

noncomputable def percalineLower (f : ℕ → ℝ) (ε : ℝ) (x : ℕ) :=
  ε - min ε (f x)

lemma percaline_upper (p : DensityList f) (e : 0 < ε) :
    PercalinePrice (percalineUpper f ε) ∧ ∀ x, percalineUpper f ε x ≤ ε := by
  have d (x : ℕ) : 0 < max ε (f x) := e.trans_le (le_max_left ..)
  refine ⟨⟨fun x => div_nonneg (sq_nonneg _) (d x).le,fun x => ?_⟩,fun x => ?_⟩
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (d x)
      (max_le_max_left _ (visit_along p ⟨1,rfl⟩))
  apply (div_le_iff₀ (d x)).mpr
  rw [sq]
  exact mul_le_mul_of_nonneg_left (le_max_left ..) e.le

lemma percaline_lower (p : DensityList f) (e : 0 ≤ ε) :
    PercalinePrice (percalineLower f ε) ∧ ∀ x, percalineLower f ε x ≤ ε := by
  refine ⟨⟨fun x => sub_nonneg.mpr (min_le_left ..),fun x => ?_⟩,
    fun x => sub_le_self _ (le_min e (visit_nonneg p x))⟩
  exact sub_le_sub_left (min_le_min_left _ (visit_along p ⟨1,rfl⟩)) _

lemma percaline_split (f : ℕ → ℝ) (e : 0 < ε) (x : ℕ) :
    (min (f x) ε)^2 =
      f x * percalineUpper f ε x - f x * percalineLower f ε x := by
  unfold percalineUpper percalineLower
  rcases le_total (f x) ε with t|t
  · rw [min_eq_left t,max_eq_left t,min_eq_right t]
    field_simp
    ring
  have h := e.trans_le t
  rw [min_eq_right t,max_eq_right t,min_eq_left t]
  field_simp
  ring

end CollatzConjecture.Ceiling.DecreasingVisitPrices

namespace CollatzConjecture.Ceiling.DecreasingVisitPrices
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover
open CertifiedTargetMargin (unit_anchor same_density)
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

lemma percaline_identity (f : ℕ → ℝ) (e : 0 < ε) (z : ℕ) :
    targetBalance (fun x => min (f x) ε) z =
      percalineRow f (percalineLower f ε) z - percalineRow f (percalineUpper f ε) z := by
  simp only [targetBalance,percalineRow,percaline_split f e,sum_sub_distrib]
  ring

/-- On any selection the signed sum of the omitted layers has
absolute value at most ε. Their total absolute value is at most 2ε. -/
theorem percaline_cap (p : DensityList f) (e : 0 < ε) (S : Finset ℕ) :
    |∑ z ∈ S, targetBalance (fun x => min (f x) ε) z| ≤ ε ∧
    ∑ z ∈ S, |targetBalance (fun x => min (f x) ε) z| ≤ 2*ε := by
  obtain ⟨l,u⟩ := percaline_lower p e.le
  obtain ⟨b,v⟩ := percaline_upper p e
  have g := percaline_nonneg p l
  have h := percaline_nonneg p b
  have x := percaline_uniform p l u S
  have y := percaline_uniform p b v S
  simp only [percaline_identity f e,sum_sub_distrib]
  constructor
  · have c := sum_nonneg (s:=S) (fun z _ => g z)
    have d := sum_nonneg (s:=S) (fun z _ => h z)
    rw [abs_le]
    constructor <;> linarith only [x,y,c,d]
  have r (z : ℕ) : |percalineRow f (percalineLower f ε) z -
      percalineRow f (percalineUpper f ε) z| ≤
      percalineRow f (percalineLower f ε) z + percalineRow f (percalineUpper f ε) z := by
    rw [abs_le]
    constructor <;> linarith only [g z,h z]
  refine (sum_le_sum (fun z _ => r z)).trans ?_
  rw [sum_add_distrib,two_mul]
  exact add_le_add x y

theorem percaline_total (p : DensityList f) (e : 0 < ε) :
    Summable (fun z => |targetBalance (fun x => min (f x) ε) z|) ∧
    ∑' z, |targetBalance (fun x => min (f x) ε) z| ≤ 2*ε :=
  ⟨summable_of_sum_le (fun _ => abs_nonneg _) (fun S => (percaline_cap p e S).2),
    Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) (fun S => (percaline_cap p e S).2)⟩

end CollatzConjecture.Ceiling.DecreasingVisitPrices

namespace CollatzConjecture.Ceiling.DecreasingVisitPrices
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover
open CertifiedTargetMargin (unit_anchor same_density)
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

/-- Alfred Rossi's reward per unit of mass. It is zero at and
below the level, and the natural log of x/ε above the level. -/
noncomputable def percalineLog (ε x : ℝ) :=
  Real.log (max ε x) - Real.log ε

noncomputable def percalineDeficit (S : Finset ℕ) (f : ℕ → ℝ) (ε : ℝ) :=
  Real.log (1/ε) - ∑ z ∈ S, percalineGain f (percalineLog ε) z

noncomputable def percalineEntropy (ε d : ℝ) :=
  -(d * Real.log (max ε d) + (1-d) * Real.log (max ε (1-d)))

lemma percaline_log (e : 0 < ε) :
    Monotone (percalineLog ε) ∧ ∀ x, 0 ≤ percalineLog ε x := by
  refine ⟨fun x y l => sub_le_sub (show Real.log (max ε x) ≤ Real.log (max ε y) from ?_) le_rfl,fun x => sub_nonneg.mpr
    (Real.log_le_log e (le_max_left ..))⟩
  exact Real.log_le_log (e.trans_le (le_max_left ..)) (max_le_max_left _ l)

lemma percaline_valid (p : DensityList f) (e : 0 < ε) (l : ε ≤ 1) :
    0 ≤ percalineEntropy ε (f 1) := by
  have b := visit_nonneg p 1
  have h := loom_one p 1
  apply neg_nonneg.mpr
  refine add_nonpos (mul_nonpos_of_nonneg_of_nonpos b ?_)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) ?_)
  · exact Real.log_nonpos (e.le.trans (le_max_left ..)) (max_le l h)
  exact Real.log_nonpos (e.le.trans (le_max_left ..)) (max_le l (sub_le_self _ b))

/-- The entropy remaining on the two classes is a lower bound for
the deficit on every finite list. No cycle decision is required. -/
theorem percaline_rossi (p : DensityList f) (e : 0 < ε) (S : Finset ℕ) :
    percalineEntropy ε (f 1) ≤ percalineDeficit S f ε := by
  obtain ⟨m,n⟩ := percaline_log e
  have b := percaline_binary p m n S
  unfold percalineLog at b
  unfold percalineDeficit percalineEntropy percalineLog
  rw [one_div,Real.log_inv]
  linarith only [b]

theorem percaline_ceiling (p : DensityList f) (e : 0 < ε) (l : ε ≤ 1) (S : Finset ℕ) :
    ∑ z ∈ S, percalineGain f (percalineLog ε) z ≤ Real.log (1/ε) :=
  sub_nonneg.mp ((percaline_valid p e l).trans (percaline_rossi p e S))

end CollatzConjecture.Ceiling.DecreasingVisitPrices

namespace CollatzConjecture.Ceiling.DecreasingVisitPrices
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover
open CertifiedTargetMargin (unit_anchor same_density)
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

lemma percaline_full (p : DensityList f) :
    f 1 = 1 ↔ ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  constructor
  · intro l x b
    obtain ⟨y,h,g⟩ := surtout_seen p b
    have d : reachesTarget 1 y := by
      by_contra v
      have u := percaline_outside p v
      rw [l,sub_self] at u
      exact g.not_ge u
    exact follows h d
  intro h
  refine tendsto_nhds_unique (p 1) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n a
  have g : ∀ i : ℕ, reachesTarget 1 (i+1) := fun i => h _ (by omega)
  simp [predecessorFraction,positiveStartsFraction,g,a.ne']

lemma percaline_cover (p : DensityList f) (e : 0 < ε) (a : f 1 = 1) :
    ∀ᶠ K : ℕ in atTop, ∀ x, K < x → f x ≤ ε := by
  obtain ⟨M,h⟩ := hem_many p e
  have g : ∀ᶠ K : ℕ in atTop, ∀ x ∈ Icc 1 M, Stays K x := by
    refine (Finset.eventually_all _).mpr fun x m => ?_
    have q : reachesTarget 1 x := (percaline_full p).mp a x (mem_Icc.mp m).1
    obtain ⟨H,d⟩ := (ancestor_bounded q).mpr
      (Cyclic.bounded ⟨3,by decide,by decide⟩)
    filter_upwards [eventually_ge_atTop H] with K l
    exact fun i => (d i).trans l
  filter_upwards [g] with K l
  intro y u
  by_contra! r
  obtain ⟨x,m,i,v⟩ := h y r
  exact u.not_ge (v ▸ l x m i)

lemma percaline_finite (g : ∀ x, K < x → f x = 0) :
    ∑ z ∈ range (K+1), (f z - ∑ x ∈ parents (2*z) z, f x) =
      ∑ x ∈ surtoutOut K, f x := by
  have b : ∀ x ∈ surtoutIn K, f x = 0 := fun x u => g x (surtout_even.mp u).1
  rw [← surtout_flux,sum_eq_zero b,sub_zero]

end CollatzConjecture.Ceiling.DecreasingVisitPrices

namespace CollatzConjecture.Ceiling.DecreasingVisitPrices
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover
open CertifiedTargetMargin (unit_anchor same_density)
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

lemma percaline_four (p : DensityList f) (φ : ℝ → ℝ) :
    f 4 * φ (f 4) - ∑ x ∈ parents (2*4) 4, f x * φ (f x) = -(f 1 * φ (f 1)) := by
  have b : f 4 = f 1 := le_antisymm (visit_along p ⟨2,by decide⟩)
    (visit_along p ⟨1,by decide⟩)
  have a : parents (2*4) 4 = {1,8} := by
    ext x
    simp only [loom_par,mem_insert,mem_singleton,collatzStep,Nat.even_iff]
    split <;> omega
  rw [a,sum_pair (by decide : (1:ℕ) ≠ 8),b,same_density p]
  ring

lemma percaline_from_home (p : DensityList f) (k : 4 ≤ K) {φ : ℝ → ℝ}
    (n : ∀ x, 0 ≤ φ x) (h : ∀ x, K < x → φ (f x) = 0) :
    f 1 * φ (f 1) ≤ ∑ z ∈ range (K+1), percalineGain f φ z := by
  have w (x : ℕ) (u : K < x) : f x * φ (f x) = 0 := by rw [h _ u,mul_zero]
  have b := percaline_finite w
  have c : 0 ≤ ∑ x ∈ surtoutOut K, f x * φ (f x) :=
    sum_nonneg fun x _ => mul_nonneg (visit_nonneg p _) (n _)
  have d := c.trans_eq b.symm
  have a : 4 ∈ range (K+1) := mem_range.mpr (by omega)
  rw [← sum_erase_add _ _ a,percaline_four p,← sub_eq_add_neg,sub_nonneg] at d
  rw [← sum_erase_add _ _ a]
  exact d.trans (le_add_of_le_of_nonneg
    (sum_le_sum (fun z _ => le_max_left _ _)) (le_max_right _ _))

/-- The ceiling is attained on every sufficiently large list of
initial targets at any fixed positive level below one, if all
positive starts reach home. -/
theorem percaline_attain (p : DensityList f) (e : 0 < ε) (l : ε ≤ 1) (a : f 1 = 1) :
    ∀ᶠ K : ℕ in atTop, percalineDeficit (range (K+1)) f ε = 0 := by
  filter_upwards [percaline_cover p e a,eventually_ge_atTop 4] with K h k
  have d (x : ℕ) (q : K < x) : percalineLog ε (f x) = 0 := by
    rw [percalineLog,max_eq_left (h _ q),sub_self]
  have b := percaline_from_home p k (percaline_log e).2 d
  have g : percalineLog ε 1 = Real.log (1/ε) := by
    rw [percalineLog,max_eq_right l,Real.log_one,zero_sub,one_div,Real.log_inv]
  rw [a,one_mul,g] at b
  exact sub_eq_zero.mpr (le_antisymm b (percaline_ceiling p e l _))

end CollatzConjecture.Ceiling.DecreasingVisitPrices

namespace CollatzConjecture.Ceiling.DecreasingVisitPrices
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover
open CertifiedTargetMargin (unit_anchor same_density)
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

lemma percaline_gap (p : DensityList f) (e : 0 < ε) (l : ε < 1)
    (b : f 1 < 1) : 0 < percalineEntropy ε (f 1) := by
  have a : 0 < f 1 := unit_anchor p (by decide : 0 < 1) (by decide)
  apply neg_pos.mpr
  refine add_neg (mul_neg_of_pos_of_neg a (Real.log_neg
    (e.trans_le (le_max_left ..)) (max_lt l b))) ?_
  exact mul_neg_of_pos_of_neg (sub_pos.mpr b)
    (Real.log_neg (e.trans_le (le_max_left ..)) (max_lt l (sub_lt_self _ a)))

lemma percaline_mono (p : DensityList f) (e : 0 < ε) (d : ε ≤ δ) :
    percalineEntropy δ (f 1) ≤ percalineEntropy ε (f 1) := by
  have b (x : ℝ) : Real.log (max ε x) ≤ Real.log (max δ x) :=
    Real.log_le_log (e.trans_le (le_max_left ..)) (max_le_max_right x d)
  exact neg_le_neg (add_le_add (mul_le_mul_of_nonneg_left (b _) (visit_nonneg p _))
    (mul_le_mul_of_nonneg_left (b _) (sub_nonneg.mpr (loom_one p _))))

/-- One fixed level suffices. Attainment is a statement about the
true visit densities, not a certificate from finitely many starts. -/
theorem percaline_test (p : DensityList f) (e : 0 < ε) (l : ε < 1) :
    (∃ S : Finset ℕ, percalineDeficit S f ε ≤ 0) ↔
      ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  rw [← percaline_full p]
  constructor
  · rintro ⟨S,u⟩
    exact le_antisymm (loom_one p 1) (le_of_not_gt fun g =>
      (percaline_gap p e l g).not_ge ((percaline_rossi p e S).trans u))
  intro a
  obtain ⟨K,b⟩ := (percaline_attain p e l.le a).exists
  exact ⟨_,b.le⟩

/-- Even approaching the ceiling along arbitrary lists forces the
conjecture, with freely varying levels bounded away from one. -/
theorem percaline_cofinal (p : DensityList f) (d : 0 < δ) (l : δ < 1) :
    (∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧
      ∃ S : Finset ℕ, percalineDeficit S f ε < η) ↔
      ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  constructor
  · intro h
    rw [← percaline_full p]
    refine le_antisymm (loom_one p 1) (le_of_not_gt fun g => ?_)
    obtain ⟨ε,e,b,S,w⟩ := h _ (percaline_gap p d l g)
    exact w.not_ge ((percaline_mono p e b).trans (percaline_rossi p e S))
  intro h η a
  obtain ⟨S,q⟩ := (percaline_test p d l).mpr h
  exact ⟨δ,d,le_rfl,S,q.trans_lt a⟩

end CollatzConjecture.Ceiling.DecreasingVisitPrices
