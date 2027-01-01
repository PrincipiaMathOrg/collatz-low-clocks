import Collatz.Community.Ledger.MergerLandingCover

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
# Summable late sides over all ordinary merger heights

Cumulative assertion of n-9e0baebdb7. For H=m-1 define
nankeenCost as in OpenComponentPotential. It counts the smaller
crest-surviving population at a merger of two open components
and the entire incoming surviving population at absorption
or cycle closure. Use all starts through H. Divide by H+1.

* chenille_shift. On replacing the low cutoff R with a larger
  cutoff K, any first landing in K reaching R in the box gives
  the same label as the first landing in R. Test the missed
  sites with an intermediate starting sample to bound the
  change in the power sum of the natural first-landing law.
* chenille_series. For d>=350 use any clocks >=140*j throughout
  each sufficiently late block 2^(d*j) <= H < 2^(d*(j+1)).
  For d/(d+5)<s<1 the series of normalized s powers is summable.
  The proof increases the low cutoff on a logarithmic schedule
  and absorbs the errors in a telescoping reserve.
* chenille_odd and chenille_magnet. At floor(log_3 H) shortcut
  steps, all 70/71<s<1 work, including 71/72.
* chenille_short. Even at floor((log_2 H)/200), the first
  powers have finite sum.

These are uniform upper estimates on actual merger events.
They do not exclude repeated shallow accessions to a large
component and do not close either community obligation.
-/

namespace CollatzConjecture.Ceiling.SummableLateMergers
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential MergerLandingCover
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

open MovingLanding (entry EntryLaw entry_le)
variable {π : ℕ → ℕ → ℝ} {Q : ℕ → Prop}

/-- Pull a set back from the new entry cutoff. This comparison
uses the actual natural first-landing law, before any normalization. -/
lemma chenille_subset (p : EntryLaw π)
    (f : ∀ x > 0, entry K x ∈ S → entry R x ∈ A) :
    (∑ i ∈ S, π K i) ≤ ∑ i ∈ A, π R i := by
  apply le_of_tendsto_of_tendsto' (jacquard_mean p K S) (jacquard_mean p R A)
  intro N
  rw [← population_rate,← population_rate]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i m
  obtain ⟨e,g⟩ := crest_pop.mp m
  exact crest_pop.mpr ⟨e,f i (mem_Icc.mp e).1 g⟩

noncomputable def chenilleSelect (π : ℕ → ℕ → ℝ) (K : ℕ) (Q : ℕ → Prop) (i : ℕ) :=
  if Q i then jacquardLaw π K i else 0

lemma chenille_nn (p : EntryLaw π) (K : ℕ) (Q : ℕ → Prop) (i : ℕ) :
    0 ≤ chenilleSelect π K Q i := ite_nonneg (jacquard_pos p ..) le_rfl

lemma chenille_none (π : ℕ → ℕ → ℝ) (Q : ℕ → Prop) (l : K < i) :
    chenilleSelect π K Q i = 0 := by
  simp [chenilleSelect,jacquard_vanish π l]

lemma chenille_all (π : ℕ → ℕ → ℝ) (K : ℕ) (Q : ℕ → Prop) :
    jacquardLaw π K = chenilleSelect π K Q + chenilleSelect π K (fun i => ¬Q i) := by
  funext i
  by_cases q : Q i <;> simp [chenilleSelect,q]

lemma chenille_read (l : K ≤ H) (π : ℕ → ℕ → ℝ) (Q : ℕ → Prop) :
    ∑ i ∈ Icc 1 H, chenilleSelect π K Q i =
      2*∑ i ∈ (Icc 1 K).filter Q, π K i := by
  rw [← sum_subset (f:=chenilleSelect π K Q) (Icc_subset_Icc le_rfl l) (by
    intro i m b
    rw [mem_Icc] at m b
    exact chenille_none π Q (by omega))]
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun i m => ?_
  have z := (mem_Icc.mp m).2
  simp [chenilleSelect,jacquardLaw,z,mul_ite]

def ChenilleFiber (H z : ℕ) (Q : ℕ → Prop) (i : ℕ) := Q i ∧ nankeenHead H i = z

lemma chenille_column (l : K ≤ H) (π : ℕ → ℕ → ℝ) (Q : ℕ → Prop) (z : ℕ) :
    nankeenPush H (nankeenHead H) (chenilleSelect π K Q) z =
      2*∑ i ∈ (Icc 1 K).filter (ChenilleFiber H z Q), π K i := by
  rw [← chenille_read l π (ChenilleFiber H z Q)]
  unfold nankeenPush
  refine sum_congr rfl fun i _ => ?_
  by_cases q : nankeenHead H i = z <;> simp [chenilleSelect,ChenilleFiber,q]

end CollatzConjecture.Ceiling.SummableLateMergers

namespace CollatzConjecture.Ceiling.SummableLateMergers
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential MergerLandingCover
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

open MovingLanding (entry EntryLaw entry_le)
variable {π : ℕ → ℕ → ℝ}

lemma chenille_same (g : R ≤ K) (l : K ≤ H) (p : EntryLaw π) (z : ℕ) :
    nankeenPush H (nankeenHead H) (chenilleSelect π K (Low H R)) z ≤
      nankeenPush H (nankeenHead H) (jacquardLaw π R) z := by
  have b : jacquardLaw π R = chenilleSelect π R (fun _ => True) := by
    funext x
    simp [chenilleSelect]
  rw [b,chenille_column l,chenille_column (g.trans l)]
  refine mul_le_mul_of_nonneg_left (chenille_subset p ?_) (by norm_num)
  intro x _ m
  obtain ⟨e,q⟩ := mem_filter.mp m
  obtain ⟨i,_⟩ := mem_Icc.mp e
  obtain ⟨t,a⟩ := q
  have u := jacquard_entry t
  rw [jacquard_nest g] at u
  have h : 0 < entry R x := by
    obtain ⟨j,f,_⟩ := u
    rw [← f]
    exact iterate_collatzStep_pos i j
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h,entry_le ..⟩,trivial,(nankeen_join (joins u)).symm.trans a⟩

noncomputable def chenilleMiss (π : ℕ → ℕ → ℝ) (H R K : ℕ) :=
  chenilleSelect π K (fun x => ¬Low H R x)

theorem chenille_change (g : R ≤ K) (l : K ≤ H) (p : EntryLaw π)
    (a : 0 < α) (b : α < 1) :
    jacquardV π α K H ≤ jacquardV π α R H + nankeenPower H α (chenilleMiss π H R K) := by
  unfold jacquardV nankeenV
  rw [chenille_all π K (Low H R),nankeen_push_add]
  have u := chenille_nn p K (Low H R)
  have v := chenille_nn p K (fun x => ¬Low H R x)
  exact (nankeen_power_add a b (nankeen_nn u _ _) (nankeen_nn v _ _) _).trans
    (add_le_add (nankeen_power_le a (nankeen_nn u _ _) fun i _ => chenille_same g l p i)
      (nankeen_mono a b v (nankeen_map le_rfl)))

lemma chenille_trace (g : R ≤ K) (u : Visible i H x) (f : collatzStep^[i] x ≤ R) :
    Low H R (entry K x) := by
  induction i generalizing x with
  | zero =>
    rw [show entry K x = x from MovingLanding.immediate (f.trans g)]
    exact ⟨x,f,Inside.refl (u _ le_rfl)⟩
  | succ i ih =>
    rcases le_or_gt x K with k|k
    · rw [MovingLanding.immediate k]
      exact ⟨_,f,⟨_,rfl,u⟩⟩
    rw [← jacquard_ordinary k]
    apply ih
    · intro j p
      rw [← Function.iterate_succ_apply]
      exact u _ (by omega)
    rw [← Function.iterate_succ_apply]
    exact f

lemma chenille_below (g : R ≤ K) (e : Low H R x) : Low H R (entry K x) := by
  obtain ⟨y,d,i,rfl,z⟩ := e
  exact chenille_trace g z d

end CollatzConjecture.Ceiling.SummableLateMergers

namespace CollatzConjecture.Ceiling.SummableLateMergers
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential MergerLandingCover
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

open MovingLanding (entry EntryLaw)
variable {π : ℕ → ℕ → ℝ}

lemma chenille_bounds (v : 1 ≤ j) (u : 2^(350*j) ≤ H) (l : x ≤ 2^(150*j)) :
    x ≤ H ∧ UnderCrest (140*j) H x := by
  have b : 0 < (2:ℕ) := by decide
  refine ⟨l.trans ((Nat.pow_le_pow_right b (by omega : 150*j ≤ 350*j)).trans u),fun i s => ?_⟩
  have t := Nat.mul_le_mul (show crestFactor i ≤ 2 by unfold crestFactor; split <;> omega)
    ((T_pow_bound x i).trans (Nat.mul_le_mul_left _ l))
  rw [← pow_add,← pow_succ'] at t
  exact t.trans ((Nat.pow_le_pow_right b (by omega : i+150*j+1 ≤ 350*j)).trans u)

def ChenilleFails (H R i : ℕ) := ¬ Low H R i

lemma chenille_rare (q : JacquardFall C) (t : 350 ≤ d) (v : 1 ≤ r) (s : r ≤ j)
    (u : 2^(350*j) ≤ H) (g : 2^(d*r) ≤ K) :
    let S := (Icc 1 K).filter (ChenilleFails H (2^(d*r)))
    positiveStartsFraction (fun x => entry K x ∈ S) (2^(150*j)) ≤ C/2^(5*r) := by
  let S := (Icc 1 K).filter (ChenilleFails H (2^(d*r)))
  have f := q d r j (2^(150*j)) t v s (by positivity)
  refine le_trans ?_ f
  rw [← population_rate,← population_rate]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i m
  obtain ⟨e,b⟩ := crest_pop.mp m
  obtain ⟨a,h⟩ := chenille_bounds (v.trans s) u (mem_Icc.mp e).2
  exact crest_pop.mpr ⟨e,fun c => (mem_filter.mp b).2 (chenille_below g (h.low c))⟩

lemma chenille_mass (f : JacquardPool π a D B) (b : 0 < B)
    (q : JacquardFall C) (t : 350 ≤ d) (v : 1 ≤ r) (s : r ≤ j) (l : D ≤ j)
    (u : 2^(350*j) ≤ H) (g : 2^(d*r) ≤ K) (y : K ≤ H)
    (h : 2^(4*j)*(K+1) ≤ 2^(150*j)) (z : 2^(5*r) ≤ j^a) :
    ∑ i ∈ Icc 1 H, chenilleMiss π H (2^(d*r)) K i ≤ (4*(C+B))/2^(5*r) := by
  let S := (Icc 1 K).filter (ChenilleFails H (2^(d*r)))
  have x : 2^(6*j) ≤ (2:ℕ)^(150*j) := Nat.pow_le_pow_right (by decide) (by omega)
  have e := (abs_le.mp (f j _ K l x h S)).1
  have p := chenille_rare q t v s u g
  have d₁ := div_le_div_of_nonneg_left b.le (by positivity : 0 < (2:ℝ)^(5*r))
    (show (2:ℝ)^(5*r) ≤ (j:ℝ)^a by exact_mod_cast z)
  rw [chenilleMiss,chenille_read y, mul_div_assoc,add_div]
  change 2 * ∑ i ∈ S, π K i ≤ _
  linarith only [e,p,d₁]

end CollatzConjecture.Ceiling.SummableLateMergers

namespace CollatzConjecture.Ceiling.SummableLateMergers
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential MergerLandingCover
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

noncomputable def chenillePrice (α B C : ℝ) (d k : ℕ) :=
  ((2:ℝ)^(d*k))^(1-α) * (4*(C+B))^α

theorem chenille_shift (p : EntryLaw π) (f : JacquardPool π a D B) (b : 0 < B)
    (q : JacquardFall C) (c : 0 < C) (t : 350 ≤ d) (v : 1 ≤ r) (s : r ≤ j)
    (l : D ≤ j) (u : 2^(350*j) ≤ H) (g : r ≤ n) (w : n ≤ r+k)
    (y : 2^(d*n) ≤ H) (h : 2^(4*j)*(2^(d*n)+1) ≤ 2^(150*j)) (z : 2^(5*r) ≤ j^a)
    (e : 0 < α) (m : α < 1) :
    jacquardV π α (2^(d*n)) H ≤ jacquardV π α (2^(d*r)) H +
      chenillePrice α B C d k * (jacquardRatio d α)^r := by
  have i : (2:ℕ)^(d*r) ≤ 2^(d*n) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ g)
  have x := chenille_mass f b q t v s l u i y h z
  have a₀ := nankeen_small e m (chenille_nn p (2^(d*n)) (fun v => ¬Low H (2^(d*r)) v))
    (fun _ q => chenille_none π _ q) y x
  have h₀ : ((2^(d*n):ℕ):ℝ) ≤ ((2^(d*(r+k)):ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ w))
  have g₀ := Real.rpow_le_rpow (by positivity) h₀ (sub_nonneg.mpr m.le)
  refine (chenille_change i y p e m).trans (add_le_add le_rfl (a₀.trans ?_))
  exact (mul_le_mul_of_nonneg_right g₀ (by positivity)).trans_eq (jacquard_scale
    (by positivity : 0 ≤ 4*(C+B)) d r k α)

end CollatzConjecture.Ceiling.SummableLateMergers

namespace CollatzConjecture.Ceiling.SummableLateMergers
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential MergerLandingCover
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

def chenilleR (k j : ℕ) := k * Nat.log 2 j

lemma chenille_log (j : ℕ) : Nat.log 2 (j+1) ≤ Nat.log 2 j + 1 := by
  have v := Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
  have p := Nat.log_mono_right (show j+1 ≤ 2^(Nat.log 2 j+1) from v) (b:=2)
  rwa [Nat.log_pow (by decide : 1<2)] at p

lemma chenille_step (k j : ℕ) :
    chenilleR k j ≤ chenilleR k (j+1) ∧ chenilleR k (j+1) ≤ chenilleR k j+k := by
  unfold chenilleR
  exact ⟨Nat.mul_le_mul_left k (Nat.log_mono_right (Nat.le_succ j)),
    (Nat.mul_le_mul_left k (chenille_log j)).trans_eq (by ring)⟩

lemma chenille_high (a : 1 ≤ k) (v : 2 ≤ j) : 1 ≤ chenilleR k j :=
  Nat.mul_pos a (Nat.le_log_of_pow_le (x:=1) (by decide : 1<2) v)

lemma chenille_inv (a : 0 < j) (k : ℕ) : 2^(5*chenilleR k j) ≤ j^(5*k) := by
  rw [chenilleR,← mul_assoc,mul_comm (5*k),pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ a.ne') _

lemma chenille_sq (b : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, b using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ (2:ℕ) n]
    nlinarith only [ih,h,Nat.mul_le_mul_left n h]

lemma chenille_gap (d k : ℕ) :
    ∀ᶠ j : ℕ in atTop, d*chenilleR k (j+1) ≤ j := by
  filter_upwards [eventually_ge_atTop (2^(4+2*(d*k)))] with j h
  have g : 4+2*(d*k) ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by decide) h
  have t := chenille_sq (show 4 ≤ Nat.log 2 j by omega)
  have n : 0 < j := lt_of_lt_of_le (by positivity) h
  have b : d*k*(Nat.log 2 j+1) ≤ Nat.log 2 j ^ 2 := by
    have e : d*k*2 ≤ Nat.log 2 j := by omega
    have z := Nat.mul_le_mul_right (Nat.log 2 j) e
    nlinarith only [g,z,Nat.mul_le_mul_left (d*k) (show 1 ≤ Nat.log 2 j by omega)]
  rw [chenilleR,← mul_assoc]
  exact (Nat.mul_le_mul_left _ (chenille_log j)).trans
    (b.trans (t.trans (Nat.pow_log_le_self _ n.ne')))

lemma chenille_pool (l : n ≤ j) (t : 1 ≤ j) :
    2^(4*j)*(2^n+1) ≤ (2:ℕ)^(150*j) := by
  have b : (2:ℕ)^n+1 ≤ 2^(n+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos n
    omega
  exact (Nat.mul_le_mul_left _ b).trans (by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega))

end CollatzConjecture.Ceiling.SummableLateMergers

namespace CollatzConjecture.Ceiling.SummableLateMergers
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential MergerLandingCover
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

lemma chenille_pick (p : 0 < ρ) (l : ρ < 1) : ∃ k : ℕ, 1 ≤ k ∧ ρ^k ≤ 1/4 :=
  ((eventually_ge_atTop 1).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one p.le l).eventually
      (ge_mem_nhds (show (0:ℝ) < 1/4 by norm_num)))).exists

lemma chenille_square_price (p : 0 < ρ) (q : ρ^k ≤ 1/4) (v : 0 < j) :
    ρ^(chenilleR k j) ≤ 4/(j:ℝ)^2 := by
  let i := Nat.log 2 j
  have x : (j:ℝ) ≤ 2^i*2 := by
    exact_mod_cast (show j ≤ 2^i*2 by rw [← pow_succ]; exact
      (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le)
  rw [chenilleR,pow_mul]
  refine (pow_le_pow_left₀ (by positivity) q i).trans ?_
  have e : ((1/4:ℝ)^i)*(2^i*2)^2=4 := by
    rw [mul_pow,← pow_mul,mul_comm i, pow_mul,← mul_assoc,← mul_pow]
    norm_num
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) x 2)
    (by positivity)).trans_eq e

lemma chenille_telescope (p : 0 < ρ) (q : ρ^k ≤ 1/4) (v : 0 < j) (c : 0 ≤ C) :
    C*ρ^(chenilleR k j) ≤ 8*C/(j:ℝ) - 8*C/((j+1:ℕ):ℝ) := by
  refine (mul_le_mul_of_nonneg_left (chenille_square_price p q v) c).trans ?_
  push_cast
  have y : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j from v)
  have z : 0 < (j:ℝ) := by positivity
  field_simp
  nlinarith only [c,mul_le_mul_of_nonneg_left y c]

lemma chenille_normalize (a : 0 < α) (d H j n : ℕ) (u : 2^(d*j) ≤ H) :
    ((n:ℝ)/(H+1:ℕ))^α ≤ ((2:ℝ)^d)^α * ((n:ℝ)/((2^(d*(j+1)):ℕ):ℝ))^α := by
  have z : 0 < (2:ℝ)^d := by positivity
  rw [← Real.mul_rpow z.le (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ a.le
  rw [Nat.mul_succ,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  have h : (0:ℝ)< 2^(d*j) := by positivity
  have e : (2:ℝ)^(d*j) ≤ ((H+1:ℕ):ℝ) := by exact_mod_cast u.trans (Nat.le_succ H)
  refine (div_le_div_of_nonneg_left (by positivity) h e).trans_eq ?_
  field_simp

end CollatzConjecture.Ceiling.SummableLateMergers

namespace CollatzConjecture.Ceiling.SummableLateMergers
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential MergerLandingCover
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

lemma chenille_long (d j : ℕ) : (2:ℕ)^(d*j) ≤ 2^(d*(j+1)) :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_succ j))

lemma chenille_sum
    (g : ∀ j ≥ L, C*(∑ H ∈ Ico (2^(d*j)) (2^(d*(j+1))), w H) ≤ F j - F (j+1))
    (h : L ≤ M) :
    C * (∑ H ∈ Ico (2^(d*L)) (2^(d*M)), w H) ≤ F L - F M := by
  induction M,h using Nat.le_induction with
  | base => simp
  | succ M h ih =>
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left d h)
    rw [← sum_Ico_consecutive w u (chenille_long d M),mul_add]
    exact (add_le_add ih (g _ h)).trans_eq (by ring)

lemma chenille_summable (x : 1 ≤ d) (c : 0 < C) (p : ∀ i, 0 ≤ w i) (v : ∀ i, 0 ≤ F i)
    (g : ∀ᶠ j : ℕ in atTop, C*(∑ H ∈ Ico (2^(d*j)) (2^(d*(j+1))), w H) ≤ F j - F (j+1)) :
    Summable w := by
  obtain ⟨L,h⟩ := eventually_atTop.1 g
  apply summable_of_sum_range_le (c:=(∑ H ∈ range (2^(d*L)), w H)+F L/C) p
  intro n
  let M := n+L
  have b : n ≤ 2^(d*M) := by
    exact (Nat.lt_two_pow_self (n:=n)).le.trans (Nat.pow_le_pow_right (by decide)
      ((show n≤M by unfold M; omega).trans (Nat.le_mul_of_pos_left _ x)))
  have f : L ≤ M := by unfold M; omega
  have t := chenille_sum h f
  have u := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left d f)
  refine (sum_le_sum_of_subset_of_nonneg (range_mono b) (fun i _ _ => p i)).trans ?_
  rw [← sum_range_add_sum_Ico w u]
  refine add_le_add le_rfl ((le_div_iff₀ c).mpr ?_)
  rw [mul_comm]
  exact t.trans (sub_le_self _ (v _))

end CollatzConjecture.Ceiling.SummableLateMergers

namespace CollatzConjecture.Ceiling.SummableLateMergers
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential MergerLandingCover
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

def ChenilleClock (d : ℕ) (clock : ℕ → ℕ) :=
  ∀ᶠ j : ℕ in atTop, ∀ H ∈ Ico (2^(d*j)) (2^(d*(j+1))), 140*j ≤ clock H

noncomputable def chenilleV (π : ℕ → ℕ → ℝ) (α : ℝ) (d k j : ℕ) :=
  jacquardV π α (2^(d*chenilleR k j)) (2^(d*j))

noncomputable def chenilleLoss (d k : ℕ) (α B C : ℝ) :=
  jacquardPrice d α B C + chenillePrice α B C d k

lemma chenille_loss_nn (z : (d:ℝ)*(1-α)<5*α) (k : ℕ) (b : 0 < B) (c : 0 < C) :
    0 ≤ chenilleLoss d k α B C := by
  have t := sub_pos.mpr (jacquard_ratio z)
  unfold chenilleLoss jacquardPrice chenillePrice
  positivity

lemma chenille_distance (t : 350 ≤ d) (v : 2 ≤ j) (u : d*chenilleR k (j+1) ≤ j) :
    chenilleR k j ≤ j ∧
    2^(4*j)*(2^(d*chenilleR k j)+1) ≤ (2:ℕ)^(d*(j+1)) ∧
    2^(4*j)*(2^(d*chenilleR k (j+1))+1) ≤ (2:ℕ)^(150*j) ∧
    2^(d*chenilleR k (j+1)) ≤ (2:ℕ)^(d*(j+1)) ∧
    2^(350*j) ≤ (2:ℕ)^(d*(j+1)) := by
  have b := (Nat.mul_le_mul_left d (chenille_step k j).1).trans u
  have m : (2:ℕ)^(350*j) ≤ 2^(d*(j+1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul t (by omega))
  have a : ∀ i ≤ 350*j, (2:ℕ)^i ≤ 2^(d*(j+1)) :=
    fun _ p => (Nat.pow_le_pow_right (by decide) p).trans m
  exact ⟨(Nat.le_mul_of_pos_left _ (show 0<d by omega)).trans b,
    (chenille_pool b (by omega)).trans (a _ (by omega)),chenille_pool u (by omega),a _ (by omega),m⟩

lemma chenille_combine (p : EntryLaw π) (f : JacquardPool π (5*k) D B) (b : 0 < B)
    (q : JacquardFall C) (c : 0 < C) (t : 350 ≤ d) (a : 0 < α) (e : α < 1)
    (z : (d:ℝ)*(1-α)<5*α) (v : 1 ≤ k) (s : 2 ≤ j) (l : D ≤ j)
    (u : d*chenilleR k (j+1) ≤ j)
    (h : ∀ H ∈ Ico (2^(d*j)) (2^(d*(j+1))), 140*j ≤ clock H) :
    nankeenGain α * (∑ H ∈ Ico (2^(d*j)) (2^(d*(j+1))),
      ((nankeenCost H (clock H):ℝ)/((2^(d*(j+1)):ℕ):ℝ))^α) ≤
        chenilleV π α d k j - chenilleV π α d k (j+1) +
        chenilleLoss d k α B C * (jacquardRatio d α)^(chenilleR k j) := by
  obtain ⟨w,o,r,y,g⟩ := chenille_distance t s u
  obtain ⟨x₁,x₂⟩ := chenille_step k j
  have n := chenille_high v s
  have i := chenille_inv (show 0<j by omega) k
  have h₀ := jacquard_block p f b q c a e z t n w l o i h
  have h₁ := chenille_shift p f b q c t n w l g x₁ x₂ y r i a e
  unfold chenilleV chenilleLoss
  rw [add_mul]
  linarith only [h₀,h₁]

end CollatzConjecture.Ceiling.SummableLateMergers

namespace CollatzConjecture.Ceiling.SummableLateMergers
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential MergerLandingCover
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

open MovingLanding (EntryLaw has_entry_law)
variable {π : ℕ → ℕ → ℝ} {clock : ℕ → ℕ}

noncomputable def chenilleCost (clock : ℕ → ℕ) (H : ℕ) : ℝ :=
  (nankeenCost H (clock H):ℝ)/((H+1:ℕ):ℝ)

lemma chenille_cost_nn (clock : ℕ → ℕ) (H : ℕ) : 0 ≤ chenilleCost clock H := by
  unfold chenilleCost
  positivity

lemma chenille_cover (d j : ℕ) (a : 0 < α) (e : α < 1) (clock : ℕ → ℕ) :
    nankeenGain α / ((2:ℝ)^d)^α *
      (∑ H ∈ Ico (2^(d*j)) (2^(d*(j+1))), (chenilleCost clock H)^α) ≤
    nankeenGain α * (∑ H ∈ Ico (2^(d*j)) (2^(d*(j+1))),
      ((nankeenCost H (clock H):ℝ)/((2^(d*(j+1)):ℕ):ℝ))^α) := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_right_comm _ _ (((2:ℝ)^d)^α),
    mul_assoc,mul_sum (a:=((2:ℝ)^d)^α)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (nankeen_pos e).le
  intro H m
  exact chenille_normalize a d H j _ (mem_Ico.mp m).1

/-- All insertions together. The clock can be chosen independently
at each height, subject only to the initial crest check. -/
theorem chenille_series (t : 350 ≤ d) (a : 0 < α) (e : α < 1)
    (z : (d:ℝ)*(1-α)<5*α) (h : ChenilleClock d clock) :
    Summable fun H => (chenilleCost clock H)^α := by
  obtain ⟨π,p⟩ := has_entry_law
  obtain ⟨k,v,q⟩ := chenille_pick (jacquard_ratio_pos ..) (jacquard_ratio z)
  obtain ⟨D,B,_,b,f⟩ := jacquard_pool p (5*k)
  obtain ⟨C,c,g⟩ := jacquard_fall
  let X := chenilleLoss d k α B C
  have x : 0 ≤ X := chenille_loss_nn z k b c
  let F := fun j => chenilleV π α d k j + 8*X/(j:ℝ)
  have w (j : ℕ) : 0 ≤ F j :=
    add_nonneg (jacquard_V_nn p _ _ _) (by positivity)
  have y := div_pos (nankeen_pos e) (by positivity : 0<((2:ℝ)^d)^α)
  refine chenille_summable (show 1 ≤ d by omega) y
    (fun H => Real.rpow_nonneg (chenille_cost_nn clock H) α) w ?_
  unfold ChenilleClock at h
  filter_upwards [h,chenille_gap d k,eventually_ge_atTop D,eventually_ge_atTop 2] with j m u l s
  refine (chenille_cover d j a e clock).trans ((chenille_combine p f b g c t a e z v s l u m).trans ?_)
  have d₀ := chenille_telescope (jacquard_ratio_pos ..) q (show 0<j by omega) x
  dsimp only [F]
  rw [add_sub_add_comm]
  exact add_le_add le_rfl d₀

set_option exponentiation.threshold 400 in
lemma chenille_clock : ChenilleClock 350 (Nat.log 3) := by
  refine Eventually.of_forall fun j H m => Nat.le_log_of_pow_le (by decide : 1<3) ?_
  have h : (3:ℕ)^(140*j) ≤ 2^(350*j) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) j
  exact h.trans (mem_Ico.mp m).1

theorem chenille_odd (a : (70:ℝ)/71 < α) (b : α < 1) :
    Summable fun H => (chenilleCost (Nat.log 3) H)^α := by
  refine chenille_series le_rfl (by linarith only [a]) b ?_ chenille_clock
  push_cast
  linarith only [a]

theorem chenille_magnet :
    Summable fun H => (chenilleCost (Nat.log 3) H)^((71:ℝ)/72) :=
  chenille_odd (by norm_num) (by norm_num)

end CollatzConjecture.Ceiling.SummableLateMergers

namespace CollatzConjecture.Ceiling.SummableLateMergers
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival OpenComponentPotential MergerLandingCover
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

def chenilleShort (H : ℕ) := Nat.log 2 H / 200

lemma chenille_size (H k y : ℕ) : nankeenSize H k y ≤ H := by
  have t : nankeenSize H k y ≤ (Icc 1 H).card :=
    card_le_card ((filter_subset ..).trans (filter_subset ..))
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using t

lemma chenille_unit (clock : ℕ → ℕ) (H : ℕ) : chenilleCost clock H ≤ 1 := by
  unfold chenilleCost
  rw [div_le_one (by positivity)]
  apply Nat.cast_le.mpr
  rw [nankeenCost]
  split
  · have u := chenille_size H (clock H) ((H+1)/3)
    split <;> omega
  omega

lemma chenille_short_clock : ChenilleClock 30000 chenilleShort := by
  refine Eventually.of_forall fun j H m => ?_
  have t := Nat.le_log_of_pow_le (by decide : 1<2) (mem_Ico.mp m).1
  unfold chenilleShort
  omega

theorem chenille_short_moment :
    Summable fun H => (chenilleCost chenilleShort H)^((9999:ℝ)/10000) := by
  exact chenille_series (by decide) (by norm_num) (by norm_num)
    (by norm_num) chenille_short_clock

theorem chenille_short : Summable (chenilleCost chenilleShort) :=
  Summable.of_nonneg_of_le (chenille_cost_nn chenilleShort)
    (fun H => Real.self_le_rpow_of_le_one (chenille_cost_nn _ H)
      (chenille_unit _ H) (by norm_num : (9999:ℝ)/10000 ≤ 1)) chenille_short_moment

end CollatzConjecture.Ceiling.SummableLateMergers
