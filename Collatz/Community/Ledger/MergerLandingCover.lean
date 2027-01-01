import Collatz.Community.Ledger.OpenComponentPotential
import Collatz.Community.Ledger.FirstLandingSurvival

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
# First-landing cover simultaneously for every merger in a block

Second part of n-9e0baebdb7. In a block with old heights
2^(d*j) <= H < 2^(d*(j+1)), d >= 350, use any clocks >=140*j.
For 1 <= r <= j put R=2^(d*r).

* jacquardSite r k x uses the first dyadic size >=2^r where
  the start sees a low site within every ceiling passing its
  k-step crest check. The site works at every counted height.
* jacquard_covered, jacquard_error. At cutoff R twice the
  natural law of first landings plus one nonnegative error
  gives a simultaneous cover of all counted fractions. The
  fractional moment of the error is at most a constant times
  (2^(d*(1-alpha)-5*alpha))^r under the stated separation.
  The constants are supplied by jacquard_fall and jacquard_pool.
* jacquard_block applies the actual component potential. The
  normalization is the top height of this block. Only the
  difference of the natural-law potentials is left to telescope.

The adjacent-cutoff comparison is separate. This does not
estimate the full merger product away from the component of 1.
-/

namespace CollatzConjecture.Ceiling.MergerLandingCover
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential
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

open MovingLanding (entry immediate entry_above entry_le)

lemma jacquard_ordinary (v : R < x) : entry R (collatzStep x) = entry R x := by
  by_cases g : Even x
  · have t : collatzStep x = T x := by simp [collatzStep,T,g]
    rw [t,entry_above v]
  have e : collatzStep x = 3*x+1 := by simp [collatzStep,g]
  have b : R < collatzStep x := by omega
  have p : Even (collatzStep x) := by
    rw [e,Nat.even_iff]
    rw [Nat.even_iff] at g
    omega
  have c : T (collatzStep x) = T x := by
    simp only [T,ite_eq_left p,ite_eq_right g]
    rw [e]
  rw [← entry_above b,c,entry_above v]

lemma jacquard_first {i : ℕ} (a : Visible i H x) (t : collatzStep^[i] x ≤ R) :
    Inside H x (entry R x) := by
  induction i generalizing x with
  | zero =>
    rw [show entry R x=x from immediate t]
    exact Inside.refl (a 0 le_rfl)
  | succ i ih =>
    have u : x ≤ H := a 0 (Nat.zero_le _)
    rcases le_or_gt x R with v|v
    · rw [immediate v]
      exact Inside.refl u
    rw [← jacquard_ordinary v]
    refine (Inside.step u (a 1 (by omega))).trans (ih ?_ ?_)
    · intro j g
      rw [← Function.iterate_succ_apply]
      exact a _ (by omega)
    rw [← Function.iterate_succ_apply]
    exact t

lemma jacquard_entry (a : Low H R x) : Inside H x (entry R x) := by
  obtain ⟨y,e,⟨j,rfl,h⟩⟩ := a
  exact jacquard_first h e

lemma jacquard_nest (v : R ≤ K) (x : ℕ) :
    entry R (entry K x) = entry R x := by
  by_cases g : ∃ t, T^[t] x ≤ K
  · obtain ⟨t,h⟩ := g
    induction t generalizing x with
    | zero => rw [show entry K x = x from immediate h]
    | succ t ih =>
      rcases le_or_gt x K with a|a
      · rw [immediate a]
      rw [← entry_above a,ih (T x) (by rwa [← Function.iterate_succ_apply]),entry_above (v.trans_lt a)]
  have p : ¬∃ t, T^[t] x ≤ R := fun ⟨i,u⟩ => g ⟨i,u.trans v⟩
  have b : entry K x = 0 := by rw [entry,dite_eq_right g]
  have c : entry R x = 0 := by rw [entry,dite_eq_right p]
  rw [b,c,immediate (Nat.zero_le _)]

end CollatzConjecture.Ceiling.MergerLandingCover

namespace CollatzConjecture.Ceiling.MergerLandingCover
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential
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

open MovingLanding (entry immediate entry_le)

/-- The first size at which x has a low visit in every ceiling
passing its initial k-step crest check, subject to the minimum r. -/
def JacquardAllows (r k x d : ℕ) :=
  r ≤ d ∧ ∀ H, x ≤ H → UnderCrest k H x → Low H (2^d) x

lemma jacquard_all (k : ℕ) (u : r ≤ d) (v : x ≤ 2^d) : JacquardAllows r k x d :=
  ⟨u,fun _ e _ => ⟨x,v,Inside.refl e⟩⟩

lemma jacquard_has (r k x : ℕ) : ∃ d, JacquardAllows r k x d := by
  refine ⟨r+x,jacquard_all k (by omega) ?_⟩
  exact (Nat.lt_two_pow_self (n:=x)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

noncomputable def jacquardLevel (r k x : ℕ) := Nat.find (jacquard_has r k x)

noncomputable def jacquardSite (r k x : ℕ) := entry (2^jacquardLevel r k x) x

lemma jacquard_spec (r k x : ℕ) : JacquardAllows r k x (jacquardLevel r k x) :=
  Nat.find_spec (jacquard_has r k x)

lemma jacquard_le (p : JacquardAllows r k x d) : jacquardSite r k x ≤ 2^d :=
  (entry_le _ _).trans (Nat.pow_le_pow_right (by decide)
    (show jacquardLevel r k x ≤ d from Nat.find_min' (jacquard_has r k x) p))

lemma jacquard_small (u : jacquardSite r k x ≤ 2^r) :
    entry (2^r) x = jacquardSite r k x :=
  (jacquard_nest (Nat.pow_le_pow_right (by decide : 0 < 2) (jacquard_spec r k x).1) x).symm.trans
    (immediate u)

lemma jacquard_high (v : r ≤ d) (a : 2^d < jacquardSite r k x) (L : ℕ) :
    ¬TimedFall d L k x := by
  intro t
  exact a.not_ge (jacquard_le ⟨v,fun _ _ q => q.low t⟩)

lemma jacquard_fit (v : k ≤ t) (u : x ≤ H) (p : UnderCrest t H x) (r : ℕ) :
    Inside H x (jacquardSite r k x) :=
  jacquard_entry ((jacquard_spec r k x).2 H u fun i b => p i (b.trans v))

lemma jacquard_counts (v : k ≤ t) (u : H ≤ N) (p : x ∈ crestRows H H t) (r : ℕ) :
    jacquardSite r k x ∈ Icc 1 N ∧
    nankeenHead H (jacquardSite r k x) = nankeenHead H x := by
  obtain ⟨m,e⟩ := mem_filter.mp p
  obtain ⟨i,j⟩ := mem_Icc.mp m
  have b := jacquard_fit v j e r
  refine ⟨mem_Icc.mpr ⟨?_,(inside_end b).trans u⟩,nankeen_join (joins b).symm⟩
  obtain ⟨l,g,_⟩ := b
  rw [← g]
  exact iterate_collatzStep_pos i l

end CollatzConjecture.Ceiling.MergerLandingCover

namespace CollatzConjecture.Ceiling.MergerLandingCover
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential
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

open MovingLanding (entry)

noncomputable def jacquardW (r k N : ℕ) :=
  nankeenPush N (jacquardSite r k) (fun _ => 1/N)

lemma jacquard_nn (r k N y : ℕ) : 0 ≤ jacquardW r k N y :=
  nankeen_nn (fun _ => by positivity) _ _ _

lemma jacquard_read (r k N : ℕ) (S : Finset ℕ) :
    ∑ y ∈ S, jacquardW r k N y =
      positiveStartsFraction (fun x => jacquardSite r k x ∈ S) N := by
  rw [← population_rate,population,← sum_boole,sum_div]
  unfold jacquardW nankeenPush
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq S (jacquardSite r k i) (fun _ => (1:ℝ)/N),ite_div,zero_div]
  split <;> rfl

lemma jacquard_sub (u : ∀ i ∈ Icc 1 N, jacquardSite r k i ∈ S → P i) :
    ∑ y ∈ S, jacquardW r k N y ≤ positiveStartsFraction P N := by
  rw [jacquard_read,← population_rate,← population_rate]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i m
  obtain ⟨e,g⟩ := crest_pop.mp m
  exact crest_pop.mpr ⟨e,u _ e g⟩

lemma jacquard_low (k N : ℕ) (s : S ⊆ Icc 1 (2^r)) :
    (∑ y ∈ S, jacquardW r k N y) ≤
      positiveStartsFraction (fun x => entry (2^r) x ∈ S) N := by
  apply jacquard_sub
  intro i _ m
  rwa [jacquard_small (mem_Icc.mp (s m)).2]

theorem jacquard_cover (r : ℕ) (v : k ≤ t) (u : H ≤ N)
    (d : ∀ i ∈ Icc 1 N, jacquardW r k N i ≤ w i) :
    NankeenCover H t N N w := by
  intro y _ _
  let S := (Icc 1 N).filter (fun i => nankeenHead H i = nankeenHead H y)
  have f : (nankeenSize H t y:ℝ)/N ≤ ∑ i ∈ S, jacquardW r k N i := by
    rw [jacquard_read,← population_rate]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x m
    obtain ⟨e,h⟩ := mem_filter.mp m
    obtain ⟨l,c⟩ := mem_Icc.mp (mem_filter.mp e).1
    obtain ⟨q,b⟩ := jacquard_counts v u e r
    exact crest_pop.mpr ⟨mem_Icc.mpr ⟨l,c.trans u⟩,
      mem_filter.mpr ⟨q,b.trans (nankeen_join h.symm)⟩⟩
  refine f.trans ?_
  rw [nankeenPush,← sum_filter]
  exact sum_le_sum fun i m => d i (mem_filter.mp m).1

end CollatzConjecture.Ceiling.MergerLandingCover

namespace CollatzConjecture.Ceiling.MergerLandingCover
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential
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

def JacquardFall (C : ℝ) :=
  ∀ d i j N : ℕ, 350 ≤ d → 1 ≤ i → i ≤ j → 0 < N →
    positiveStartsFraction (fun x => ¬TimedFall (d*i) N (140*j) x) N ≤ C/2^(5*i)

lemma jacquard_rate (l : i ≤ j) : crestRatio^(140*j) ≤ 1/2^(5*i) := by
  have t : crestRatio^28 ≤ 1/2 := by norm_num [crestRatio]
  have u : 0 ≤ crestRatio := by norm_num [crestRatio]
  rw [show 140*j=28*(5*j) by omega,pow_mul]
  have z := pow_le_pow_left₀ (by positivity) t (5*j)
  rw [div_pow,one_pow] at z
  exact z.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem jacquard_fall : ∃ C, 0 < C ∧ JacquardFall C := by
  obtain ⟨B,h,b⟩ := timed_fall_power
  refine ⟨480+B,by positivity,fun d i j N u v l a => ?_⟩
  have g : 350*i ≤ d*i := Nat.mul_le_mul_right _ u
  have e := b (d*i) N (140*j) N (by omega) Nat.lt_two_pow_self
  rw [← population_rate,div_le_iff₀ (by positivity)]
  have w : i ≤ d*i/350 := by omega
  have c := div_le_div_of_nonneg_left h.le (by positivity : 0 < (2:ℝ)^(5*i))
    (pow_le_pow_right₀ (by norm_num) (show 5*i ≤ 5*(d*i/350) by omega))
  refine e.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [add_div]
  refine add_le_add ?_ c
  simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left (jacquard_rate l)
    (by norm_num : (0:ℝ) ≤ 480)

lemma jacquard_tail (f : JacquardFall C) (a : 350 ≤ d) (v : 1 ≤ i) (l : i ≤ j)
    (b : r ≤ d*i) (n : 0 < N) (s : ∀ y ∈ S, 2^(d*i) < y) :
    (∑ y ∈ S, jacquardW r (140*j) N y) ≤ C/2^(5*i) :=
  (jacquard_sub fun _ _ m => jacquard_high b (s _ m) N).trans (f d i j N a v l n)

end CollatzConjecture.Ceiling.MergerLandingCover

namespace CollatzConjecture.Ceiling.MergerLandingCover
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential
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

open MovingLanding (entry EntryLaw entry_positive entryCell entry_totals)
variable {π : ℕ → ℕ → ℝ}

noncomputable def jacquardLaw (π : ℕ → ℕ → ℝ) (R y : ℕ) :=
  if y ≤ R then 2*π R y else 0

lemma jacquard_pos (a : EntryLaw π) (R y : ℕ) : 0 ≤ jacquardLaw π R y :=
  ite_nonneg (mul_nonneg (by norm_num) (entry_positive a ..)) le_rfl

lemma jacquard_vanish (π : ℕ → ℕ → ℝ) (v : R < y) : jacquardLaw π R y = 0 :=
  ite_eq_right v.not_ge

lemma jacquard_mean (a : EntryLaw π) (R : ℕ) (S : Finset ℕ) :
    facetMean (fun x => entry R x ∈ S) (∑ z ∈ S, π R z) :=
  (tendsto_finsetSum (f:=fun z n => entryCell R n z) S fun z _ => a R z).congr
    fun _ => (entry_totals ..).symm

def JacquardPool (π : ℕ → ℕ → ℝ) (a D : ℕ) (B : ℝ) :=
  ∀ j N R : ℕ, D ≤ j → 2^(6*j) ≤ N → 2^(4*j)*(R+1) ≤ N →
    ∀ S : Finset ℕ, |positiveStartsFraction (fun x => entry R x ∈ S) N -
      ∑ z ∈ S, π R z| ≤ (1/2)*(∑ z ∈ S, π R z) + B/(j:ℝ)^a

lemma jacquard_pool (a : EntryLaw π) (n : ℕ) :
    ∃ (D : ℕ) (B : ℝ), 0 < D ∧ 0 < B ∧ JacquardPool π n D B := by
  obtain ⟨D,B,h,t,q⟩ := pool_law n (show (0:ℝ)<1/2 by norm_num)
  exact ⟨D,B,h,t,fun j N R u v l S => q j N _ u v l _ (facet_entry_test R S)
    _ (jacquard_mean a R S)⟩

noncomputable def jacquardError (π : ℕ → ℕ → ℝ) (r k N y : ℕ) :=
  max (jacquardW r k N y - jacquardLaw π (2^r) y) 0

lemma jacquard_error_nn (π : ℕ → ℕ → ℝ) (r k N y : ℕ) :
    0 ≤ jacquardError π r k N y := le_max_right ..

lemma jacquard_covered (π : ℕ → ℕ → ℝ) (r : ℕ) (v : k ≤ t) (u : H ≤ N) :
    NankeenCover H t N N (jacquardLaw π (2^r) + jacquardError π r k N) := by
  refine jacquard_cover r v u fun i _ => ?_
  rw [Pi.add_apply,add_comm]
  exact sub_le_iff_le_add.mp (le_max_left ..)

lemma jacquard_out (r k N y : ℕ) (v : 2^r < y) (π : ℕ → ℕ → ℝ) :
    jacquardError π r k N y = jacquardW r k N y := by
  rw [jacquardError,jacquard_vanish π v,sub_zero,max_eq_left (jacquard_nn ..)]

end CollatzConjecture.Ceiling.MergerLandingCover

namespace CollatzConjecture.Ceiling.MergerLandingCover
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential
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

open MovingLanding (entry EntryLaw entry_positive)
variable {π : ℕ → ℕ → ℝ}

lemma jacquard_early (p : EntryLaw π) (f : JacquardPool π a D B)
    (u : D ≤ j) (v : 2^(6*j) ≤ N) (l : 2^(4*j)*(2^r+1) ≤ N) (k : ℕ) :
    (∑ y ∈ Icc 1 (2^r), jacquardError π r k N y) ≤ B/(j:ℝ)^a := by
  let S := (Icc 1 (2^r)).filter fun i => jacquardLaw π (2^r) i < jacquardW r k N i
  have g : S ⊆ Icc 1 (2^r) := filter_subset ..
  have h : (∑ y ∈ Icc 1 (2^r), jacquardError π r k N y) =
      (∑ i ∈ S, jacquardW r k N i) - 2*∑ i ∈ S, π (2^r) i := by
    rw [mul_sum,← sum_sub_distrib]
    refine Eq.trans (sum_subset (f:=jacquardError π r k N) g ?_).symm (sum_congr rfl ?_)
    · intro i m b
      have t : jacquardW r k N i ≤ jacquardLaw π (2^r) i :=
        le_of_not_gt fun x => b (mem_filter.mpr ⟨m,x⟩)
      exact max_eq_right (sub_nonpos.mpr t)
    intro i m
    have q := (mem_filter.mp m).2
    rw [jacquardError,max_eq_left (sub_nonneg.mpr q.le),jacquardLaw,
      ite_eq_left (mem_Icc.mp (g m)).2]
  rw [h]
  have z := (abs_le.mp (f j N _ u v l S)).2
  have e : 0 ≤ ∑ i ∈ S, π (2^r) i := sum_nonneg fun _ _ => entry_positive p ..
  linarith only [jacquard_low k N g,z,e]

lemma jacquard_layer (a : 0 < α) (b : α < 1) (p : ∀ i, 0 ≤ w i)
    (l : L ≤ M) (v : ∑ i ∈ Icc 1 M \ Icc 1 L, w i ≤ X) :
    nankeenPower M α w - nankeenPower L α w ≤ (M:ℝ)^(1-α)*X^α := by
  let F := fun i => if i ∈ Icc 1 L then (0:ℝ) else w i
  have h : ∀ i, 0 ≤ F i := fun i => ite_nonneg le_rfl (p _)
  have e : Icc 1 L ⊆ Icc 1 M := Icc_subset_Icc le_rfl l
  have j : (∑ i ∈ Icc 1 M, F i) ≤ X := by
    rw [← sum_sdiff e]
    simpa [F] using (show (∑ i ∈ Icc 1 M \ Icc 1 L, F i)+(∑ i ∈ Icc 1 L, F i) ≤ X from by
      rw [sum_eq_zero (s:=Icc 1 L) (f:=F) (fun i m => ite_eq_left m),add_zero]
      exact le_trans (sum_le_sum fun i m => (ite_eq_right (mem_sdiff.mp m).2).le) v)
  have z : nankeenPower M α w - nankeenPower L α w = nankeenPower M α F := by
    unfold nankeenPower
    rw [← sum_sdiff_eq_sub e,← sum_sdiff e (f:=fun i => (F i)^α)]
    rw [sum_eq_zero (s:=Icc 1 L) (f:=fun i => (F i)^α)
      (fun i m => by rw [show F i=0 from ite_eq_left m,Real.zero_rpow a.ne']),add_zero]
    exact sum_congr rfl fun i m => by rw [show F i=w i from ite_eq_right (mem_sdiff.mp m).2]
  exact z.trans_le ((nankeen_holder a b h _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sum_nonneg fun _ _ => h _) j a.le) (by positivity)))

end CollatzConjecture.Ceiling.MergerLandingCover

namespace CollatzConjecture.Ceiling.MergerLandingCover
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential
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

noncomputable def jacquardRatio (d : ℕ) (α : ℝ) :=
  (2:ℝ)^((d:ℝ)*(1-α)-5*α)

lemma jacquard_ratio_pos (d : ℕ) (α : ℝ) : 0 < jacquardRatio d α := by
  unfold jacquardRatio
  positivity

lemma jacquard_ratio (v : (d:ℝ)*(1-α)<5*α) : jacquardRatio d α < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr v)

lemma jacquard_scale (c : 0 ≤ C) (d i n : ℕ) (α : ℝ) :
    ((2^(d*(i+n)):ℕ):ℝ)^(1-α) * (C/2^(5*i))^α =
      ((2:ℝ)^(d*n))^(1-α) * C^α * (jacquardRatio d α)^i := by
  have t : (0:ℝ) < 2 := by norm_num
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.div_rpow c (by positivity),jacquardRatio,
    ← Real.rpow_mul_natCast t.le,← Real.rpow_natCast_mul t.le,← Real.rpow_natCast_mul t.le,
    ← Real.rpow_natCast_mul t.le]
  push_cast
  rw [← mul_div_assoc,mul_right_comm (2^(_*(1-α)) : ℝ) (C^α),mul_comm _ (C^α),
    mul_div_assoc,← Real.rpow_sub t,mul_comm _ (C^α),mul_assoc,← Real.rpow_add t]
  congr 2
  ring

lemma jacquard_geometry (n : 0 ≤ X) (p : 0 < ρ) (l : ρ < 1)
    (u : r ≤ j) (b : w r ≤ Y*ρ^r) (g : ∀ i ∈ Ico r (j+1), w (i+1)-w i ≤ X*ρ^i) :
    w (j+1) ≤ (Y + X/(1-ρ))*ρ^r := by
  have z := sum_le_sum g
  rw [sum_Ico_sub w (show r ≤ j+1 by omega),← mul_sum] at z
  have t := mul_le_mul_of_nonneg_left
    (geom_sum_Ico_le_of_lt_one (m:=r) (n:=j+1) p.le l) n
  rw [add_mul,div_mul_eq_mul_div, mul_div_assoc]
  linarith only [b,z,t]

end CollatzConjecture.Ceiling.MergerLandingCover

namespace CollatzConjecture.Ceiling.MergerLandingCover
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential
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

open MovingLanding (EntryLaw)
variable {π : ℕ → ℕ → ℝ}

noncomputable def jacquardPrice (d : ℕ) (α B C : ℝ) :=
  B^α + (((2:ℝ)^d)^(1-α)*C^α)/(1-jacquardRatio d α)

lemma jacquard_error_base (p : EntryLaw π) (f : JacquardPool π a D B)
    (b : 0 < B) (v : 0 < α) (e : α < 1) (u : D ≤ j)
    (h : 2^(6*j) ≤ N) (l : 2^(4*j)*(2^(d*r)+1) ≤ N)
    (g : 2^(5*r) ≤ j^a) (k : ℕ) :
    nankeenPower (2^(d*r)) α (jacquardError π (d*r) k N) ≤
      B^α * (jacquardRatio d α)^r := by
  have t := (jacquard_early p f u h l k).trans (div_le_div_of_nonneg_left b.le
    (by positivity : 0 < (2:ℝ)^(5*r)) (by exact_mod_cast g))
  refine (nankeen_holder v e (jacquard_error_nn π (d*r) k N) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (sum_nonneg (fun _ _ => jacquard_error_nn ..)) t v.le) (by positivity)).trans_eq ?_
  simpa only [add_zero,mul_zero,pow_zero,Real.one_rpow,one_mul] using
    jacquard_scale b.le d r 0 α

lemma jacquard_error_band (f : JacquardFall C) (c : 0 < C)
    (v : 0 < α) (e : α < 1) (t : 350 ≤ d) (u : 1 ≤ r) (s : r ≤ i)
    (h : i ≤ j) (l : 0 < N) (π : ℕ → ℕ → ℝ) :
    let F := jacquardError π (d*r) (140*j) N
    nankeenPower (2^(d*(i+1))) α F - nankeenPower (2^(d*i)) α F ≤
      ((2:ℝ)^d)^(1-α)*C^α*(jacquardRatio d α)^i := by
  have b : d*r ≤ d*i := Nat.mul_le_mul_left _ s
  have m : 2^(d*i) ≤ 2^(d*(i+1)) := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.le_succ i))
  let S := Icc 1 (2^(d*(i+1))) \ Icc 1 (2^(d*i))
  have w (y : ℕ) (g : y ∈ S) : 2^(d*i) < y := by
    obtain ⟨a,z⟩ := mem_sdiff.mp g
    rw [mem_Icc] at a z
    omega
  have z := jacquard_tail f t (u.trans s) h b l w
  have y : (∑ x ∈ S, jacquardError π (d*r) (140*j) N x) ≤ C/2^(5*i) := by
    refine le_trans (sum_le_sum fun x g => ?_) z
    exact (jacquard_out _ _ _ _ ((Nat.pow_le_pow_right (by decide : 0<2) b).trans_lt (w x g)) π).le
  refine (jacquard_layer v e (jacquard_error_nn π (d*r) (140*j) N) m y).trans_eq ?_
  simpa only [mul_one] using jacquard_scale c.le d i 1 α

theorem jacquard_error (p : EntryLaw π) (f : JacquardPool π a D B) (b : 0 < B)
    (q : JacquardFall C) (c : 0 < C) (v : 0 < α) (e : α < 1) (z : (d:ℝ)*(1-α)<5*α)
    (t : 350 ≤ d) (u : 1 ≤ r) (s : r ≤ j) (l : D ≤ j)
    (h : 2^(4*j)*(2^(d*r)+1) ≤ 2^(d*(j+1))) (g : 2^(5*r) ≤ j^a) :
    nankeenPower (2^(d*(j+1))) α (jacquardError π (d*r) (140*j) (2^(d*(j+1)))) ≤
      jacquardPrice d α B C * (jacquardRatio d α)^r := by
  have m : 2^(6*j) ≤ 2^(d*(j+1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) (by omega))
  let F := jacquardError π (d*r) (140*j) (2^(d*(j+1)))
  exact jacquard_geometry (w:=fun i => nankeenPower (2^(d*i)) α F)
    (X:=((2:ℝ)^d)^(1-α)*C^α) (by positivity)
    (jacquard_ratio_pos ..) (jacquard_ratio z) s (jacquard_error_base p f b v e l m h g _)
    (fun _ k => jacquard_error_band q c v e t u (mem_Ico.mp k).1
      (Nat.le_of_lt_succ (mem_Ico.mp k).2) (by positivity) π)

end CollatzConjecture.Ceiling.MergerLandingCover

namespace CollatzConjecture.Ceiling.MergerLandingCover
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential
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

open MovingLanding (EntryLaw)
variable {π : ℕ → ℕ → ℝ} {clock : ℕ → ℕ}

noncomputable def jacquardV (π : ℕ → ℕ → ℝ) (α : ℝ) (R H : ℕ) :=
  nankeenV H H α (jacquardLaw π R)

lemma jacquard_V_nn (p : EntryLaw π) (α : ℝ) (R H : ℕ) : 0 ≤ jacquardV π α R H :=
  sum_nonneg (s:=Icc 1 H) fun i _ => Real.rpow_nonneg (nankeen_nn (jacquard_pos p R) H (nankeenHead H) i) α

lemma jacquard_wide (h : R ≤ H) (u : H ≤ N) (a : 0 < α) (π : ℕ → ℕ → ℝ) :
    nankeenV N H α (jacquardLaw π R) = jacquardV π α R H :=
  nankeen_widen a (fun _ l => jacquard_vanish π (h.trans_lt l)) u le_rfl

/-- Proved for each increasing block without assuming a height
bound, convergence to 1, or knowledge of any closed component. -/
theorem jacquard_block (p : EntryLaw π) (f : JacquardPool π a D B) (b : 0 < B)
    (q : JacquardFall C) (c : 0 < C) (v : 0 < α) (e : α < 1) (z : (d:ℝ)*(1-α)<5*α)
    (t : 350 ≤ d) (u : 1 ≤ r) (s : r ≤ j) (l : D ≤ j)
    (h : 2^(4*j)*(2^(d*r)+1) ≤ 2^(d*(j+1))) (g : 2^(5*r) ≤ j^a)
    (ct : ∀ H ∈ Ico (2^(d*j)) (2^(d*(j+1))), 140*j ≤ clock H) :
    nankeenGain α * (∑ H ∈ Ico (2^(d*j)) (2^(d*(j+1))),
      ((nankeenCost H (clock H):ℝ)/((2^(d*(j+1)):ℕ):ℝ))^α) ≤
        jacquardV π α (2^(d*r)) (2^(d*j)) - jacquardV π α (2^(d*r)) (2^(d*(j+1))) +
        jacquardPrice d α B C * (jacquardRatio d α)^r := by
  let L : ℕ := 2^(d*j)
  let N : ℕ := 2^(d*(j+1))
  have y : L ≤ N := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left d (Nat.le_succ j))
  have w : 2^(d*r) ≤ L := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ s)
  have a₀ : 0 < (N:ℝ) := by unfold N; positivity
  have b₀ := nankeen_budget v e (jacquard_pos p (2^(d*r)))
    (jacquard_error_nn π (d*r) (140*j) N) a₀ y le_rfl
    (clock:=clock) (fun H m => jacquard_covered π _ (ct H m) (mem_Ico.mp m).2.le)
  rw [jacquard_wide w y v π] at b₀
  exact b₀.trans (add_le_add le_rfl (jacquard_error p f b q c v e z t u s l h g))

end CollatzConjecture.Ceiling.MergerLandingCover
