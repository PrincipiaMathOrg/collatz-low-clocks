import Collatz.Community.Ledger.RelativeEndpointTripling
import Collatz.Community.Ledger.RelativeCommonOrbit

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
# Survival after a first landing at the identical deadline

For Eric Hou's question in #general. On uniform positive starts through
N, stop on first entry at or below R. Count a start if it enters and
remains above K for n further shortcut steps, including the entry
itself and the last date. No renormalization on entry.

* pool_law. For 2^(4t) H <= N and 2^(6t) <= N, any event stable at
  and above H has frequency within epsilon times its limiting
  probability plus O(t^(-a)) for each fixed epsilon>0, a>=0.
* pool_compare. Put k>=(5t)^5. Suppose n>=2k, R>=2^(5k),
  R>=2^(3k)(K+2), N>=2^(4t)(R+1). The count divided by N is
  at most 1+epsilon times survival through the same date n
  from uniform starts up to R, plus O(t^(-a)).

Pass to the intermediate sample 3^(5t)*R using pool_law. Survival
from an entry implies survival from the source at the SAME date.
Apply RelativeEndpointTripling by reading the first 2k steps as
an endpoint and taking survival through the remaining n-2k as test.
Only a negligible initial interval can have met [0,K] earlier.

Thanks to Eric Hou, Matthew Hart, Sven Ullrich, jtsonis, Lech Mazur
and the density group. No upper bound on the survival tail itself.
-/

namespace CollatzConjecture.Ceiling.FirstLandingSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison RelativeCommonOrbit PassageCount UniformPassagePower RelativeEndpointTripling
open CertifiedTargetMargin (prob_le)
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

theorem pool_dyadic (a : ℕ) (e : 0 < ε) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧
    ∀ t L H, D ≤ t → 6*t ≤ L → 2^(3*t)*H ≤ 2^L →
      ∀ P : ℕ → Prop, facetStable H P → ∀ ρ, facetMean P ρ →
        |positiveStartsFraction P (2^L) - ρ| ≤ ε*ρ + C/(t:ℝ)^a := by
  obtain ⟨D,l,h⟩ := wind_octave a e
  obtain ⟨A,p,g⟩ := gulf_exp a 1 (by decide)
  refine ⟨D,ε+2*A,l,by positivity,?_⟩
  intro t L H d u v P s ρ b
  have z : ρ ≤ 1 := le_of_tendsto' (show Tendsto (positiveStartsFraction P) atTop (𝓝 ρ) from b)
    (fun n => prob_le n P)
  have f : ∀ i ≥ L-t,
      |(∑ x ∈ Ico (2^i) (2*2^i), flag (P x)) / ((2:ℝ)^i) - ρ| ≤ ε*(ρ+1/(t:ℝ)^a) := by
    intro i r
    have q : 2^(2*t)*H ≤ 2^i := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^t)
      rw [← mul_assoc,← pow_add,← pow_add,show t+2*t=3*t by omega]
      exact v.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact h _ _ _ d (by omega) q _ (fun x => (flag_bounds _).1) (delta_flag P) (skerry_stable s)
      _ b.nn (skerry_mean b)
  have y := gust_total (P:=P) (L:=L) (t:=t) b.nn z
    (mul_nonneg e.le (add_nonneg b.nn (by positivity))) f (by omega)
  have t₀ : 0 < t := by omega
  have o := (gulf_one t₀ t).trans (g t t t₀ (by omega))
  rw [add_div,mul_div_assoc]
  rw [mul_add,mul_one_div] at y
  rw [show (2:ℝ)/2^t = 2 * (1/2^t) by ring] at y
  linarith only [o,y]

end CollatzConjecture.Ceiling.FirstLandingSurvival

namespace CollatzConjecture.Ceiling.FirstLandingSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison RelativeCommonOrbit PassageCount UniformPassagePower RelativeEndpointTripling
open CertifiedTargetMargin (prob_le)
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

lemma pool_slice (a : ℕ) (e : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ t j H N, D ≤ t → 6*t ≤ j → 2^(3*t)*H ≤ 2^j →
    2^j ≤ N → N ≤ 2*2^j → ∀ P : ℕ → Prop, facetStable H P → ∀ ρ, facetMean P ρ →
    |(∑ x ∈ Ico (2^j) N, flag (P x)) - ρ*((N:ℝ)-2^j)| ≤
      (ε*ρ + ε/(t:ℝ)^a)*2^j := by
  obtain ⟨D,s⟩ := breeze_uniform a e
  refine ⟨D+1,by omega,?_⟩
  intro t j H N p q v l h P f ρ u
  have g : 2^(2*t)*H ≤ 2^j := by
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*t ≤ 3*t))).trans v
  let w : WindRow := ⟨t,j,H,fun x => flag (P x),ρ,by omega,by omega,g,
    fun _ => (flag_bounds _).1,delta_flag P,skerry_stable f,u.nn,skerry_mean u⟩
  exact breeze_clear w a N (s w (show D ≤ t by omega) _ l h)



/-- Relative precision as soon as the ratio N/H is sufficiently large. -/
theorem pool_law (a : ℕ) (e : 0 < ε) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧
    ∀ t N H, D ≤ t → 2^(6*t) ≤ N → 2^(4*t)*H ≤ N →
      ∀ P : ℕ → Prop, facetStable H P → ∀ ρ, facetMean P ρ →
        |positiveStartsFraction P N - ρ| ≤ ε*ρ + C/(t:ℝ)^a := by
  obtain ⟨D,C,d,q,w⟩ := pool_dyadic a (half_pos e)
  obtain ⟨E,_,v⟩ := pool_slice a (half_pos e)
  obtain ⟨A,h,b⟩ := gulf_exp a 1 (by decide)
  refine ⟨D+E,C+ε/2+2*A,by omega,by positivity,?_⟩
  intro t N H u l f P s ρ r
  let j := Nat.log 2 N
  have t₀ : 0 < t := by omega
  have m : 0 < N := lt_of_lt_of_le (by positivity) l
  have i : 6*t ≤ j := Nat.le_log_of_pow_le (by decide) l
  have n : 2^j ≤ N := Nat.pow_log_le_self _ m.ne'
  have k : N ≤ 2*2^j := by
    rw [← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  have G : 2^(3*t)*H ≤ 2^j := by
    apply le_of_mul_le_mul_left _ (by decide : 0 < (2:ℕ))
    rw [← mul_assoc,← pow_succ']
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : 3*t+1 ≤ 4*t))).trans (f.trans k)
  have z := r.nn
  have p := w t j H (by omega) i G _ s _ r
  have y := v t j H N (by omega) i G n k _ s _ r
  have o := breeze_add (by positivity) (by positivity) n p y
  have g : (1:ℝ)/N ≤ A/(t:ℝ)^a := by
    have L : (2:ℝ)^j ≤ N := by exact_mod_cast n
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) L).trans
      ((gulf_one t₀ j).trans (b t j t₀ (by omega)))
  rw [add_div,add_div,mul_div_assoc]
  rw [show (2:ℝ)/N = 2*(1/N) by ring] at o
  linarith only [o,g]

end CollatzConjecture.Ceiling.FirstLandingSurvival

namespace CollatzConjecture.Ceiling.FirstLandingSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison RelativeCommonOrbit PassageCount UniformPassagePower RelativeEndpointTripling
open CertifiedTargetMargin (prob_le)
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

open MovingLanding (entry entry_above)

def PoolStay (K n x : ℕ) := ∀ i ≤ n, K < T^[i] x

def PoolDelay (R K n x : ℕ) := PoolStay K n (entry R x)

lemma pool_delay (l : K ≤ R) (u : PoolDelay R K n x) : PoolStay K n x := by
  unfold PoolDelay entry at u
  split at u
  next b =>
    intro i p
    by_cases g : i < Nat.find b
    · exact l.trans_lt (lt_of_not_ge (Nat.find_min b g))
    have v := u (i-Nat.find b) (by omega)
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)] at v
    exact v
  next =>
    have := u 0 (Nat.zero_le n)
    simp at this

lemma pool_floor (x i : ℕ) : x ≤ 2^i*T^[i] x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,mul_assoc,Function.iterate_succ_apply']
    refine ih.trans (Nat.mul_le_mul_left _ ?_)
    change T^[i] x ≤ 2*shortcutStep (T^[i] x)
    rw [shortcutStep_eq_ite_mod]
    split <;> omega

lemma pool_past (g : 2^s*K < x) (h : PoolStay K (n-s) (T^[s] x)) : PoolStay K n x := by
  intro i p
  by_cases a : i < s
  · by_contra! r
    exact g.not_ge ((pool_floor x i).trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) a.le) r))
  have v := h (i-s) (by omega)
  rwa [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)] at v

lemma pool_next (l : s ≤ n) (p : PoolStay K n x) :
    PoolStay K (n-s) (T^[s] x) := by
  intro i u
  rw [← Function.iterate_add_apply]
  exact p _ (by omega)

end CollatzConjecture.Ceiling.FirstLandingSurvival

namespace CollatzConjecture.Ceiling.FirstLandingSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison RelativeCommonOrbit PassageCount UniformPassagePower RelativeEndpointTripling
open CertifiedTargetMargin (prob_le)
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

noncomputable def poolRead (K n s : ℕ) (_j y : ℕ) := flag (PoolStay K (n-s) y)

noncomputable def poolProb (N K n : ℕ) := positiveStartsFraction (PoolStay K n) N

lemma pool_mono {Q : ℕ → Prop} (d : ∀ x, P x → Q x) (N : ℕ) :
    positiveStartsFraction P N ≤ positiveStartsFraction Q N := by
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  exact fun _ u => mem_filter.mpr ⟨(mem_filter.mp u).1,d _ (mem_filter.mp u).2⟩

lemma pool_before (l : s ≤ n) (K b N : ℕ) :
    poolProb N K n ≤ Av (weirRead (poolRead K n s) s b) N + 1/(N:ℝ) := by
  have t := (abs_le.mp (gust_difference (PoolStay K n) N)).2
  have e : Av (fun x => flag (PoolStay K n x)) N ≤ Av (weirRead (poolRead K n s) s b) N := by
    refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
    change flag (PoolStay K n x) ≤ flag (PoolStay K (n-s) (T^[s] x))
    by_cases v : PoolStay K n x
    · rw [flag_yes v,flag_yes (pool_next l v)]
    rw [flag_no v];exact (flag_bounds _).1
  unfold poolProb
  linarith only [e,t]

lemma pool_after (s K b n N : ℕ) :
    Av (weirRead (poolRead K n s) s b) N ≤
      poolProb N K n + (((2^s*K+2:ℕ):ℝ))/(N:ℝ) := by
  have y : (∑ x ∈ range N, weirRead (poolRead K n s) s b x) ≤
      (∑ x ∈ range N, flag (PoolStay K n x)) + ((2^s*K+1:ℕ):ℝ) := by
    have q : ∑ x ∈ range N, (if x < 2^s*K+1 then (1:ℝ) else 0) ≤ ((2^s*K+1:ℕ):ℝ) := by
      rw [sum_boole]
      simpa only [card_range] using (Nat.cast_le.mpr (card_le_card (show
        ((range N).filter (fun x => x < 2^s*K+1)) ⊆ range (2^s*K+1) from
          fun _ g => mem_range.mpr (mem_filter.mp g).2)) :
        (((range N).filter (fun x => x < 2^s*K+1)).card:ℝ) ≤ ((range (2^s*K+1)).card:ℝ))
    refine le_trans ?_ (add_le_add le_rfl q)
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    change flag (PoolStay K (n-s) (T^[s] x)) ≤ _
    by_cases v : x < 2^s*K+1
    · rw [ite_eq_left v]
      exact (flag_bounds _).2.trans (le_add_of_nonneg_left (flag_bounds _).1)
    rw [ite_eq_right v,add_zero]
    by_cases a : PoolStay K (n-s) (T^[s] x)
    · rw [flag_yes a,flag_yes (pool_past (by omega) a)]
    rw [flag_no a];exact (flag_bounds _).1
  have t := (abs_le.mp (gust_difference (PoolStay K n) N)).1
  have g := div_le_div_of_nonneg_right y (Nat.cast_nonneg (α:=ℝ) N)
  unfold poolProb
  unfold Av at t ⊢
  rw [add_div] at g
  rw [show (2^s*K+2:ℕ)=2^s*K+1+1 by omega,Nat.cast_succ,add_div]
  linarith only [t,g]

end CollatzConjecture.Ceiling.FirstLandingSurvival

namespace CollatzConjecture.Ceiling.FirstLandingSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison RelativeCommonOrbit PassageCount UniformPassagePower RelativeEndpointTripling
open CertifiedTargetMargin (prob_le)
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

lemma pool_error (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t k K R L : ℕ,
    0 < t → t ≤ k → 2^(3*k)*(K+2) ≤ R → R ≤ L →
    1/(L:ℝ) ≤ B/(t:ℝ)^a ∧ (((2^(2*k)*K+2:ℕ):ℝ))/(R:ℝ) ≤ B/(t:ℝ)^a := by
  obtain ⟨B,h,z⟩ := gulf_exp a 1 (by decide)
  refine ⟨B,h,?_⟩
  intro t k K R L p b e i
  have r : 0 < R := lt_of_lt_of_le (by positivity) e
  have l := r.trans_le i
  have v := (gulf_one p k).trans (z t k p (by omega))
  have g : 2^k*(2^(2*k)*K+2) ≤ R := by
    refine le_trans ?_ e
    rw [show 3*k=k+2*k by omega,pow_add,mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    rw [mul_add]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by positivity)) _
  have f : 2^k ≤ L := (Nat.le_mul_of_pos_right _ (by positivity :
    0 < 2^(2*k)*K+2)).trans (g.trans i)
  refine ⟨(div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by exact_mod_cast f : (2:ℝ)^k ≤ L)).trans v,le_trans ?_ v⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast g

lemma pool_glue (d : 0 ≤ δ) (e : δ ≤ 1) (p : 0 ≤ U₀) (h : X ≤ L₀+W)
    (g : L₀-U₀ ≤ α*U₀+B) (v : α ≤ δ) (r : U₀ ≤ Y+W) (w : 0 ≤ W) :
    X ≤ (1+δ)*Y + (3*W+B) := by
  linarith only [h,g,mul_le_mul_of_nonneg_right v p,r,
    mul_le_mul_of_nonneg_left r d,mul_le_of_le_one_left w e]

end CollatzConjecture.Ceiling.FirstLandingSurvival

namespace CollatzConjecture.Ceiling.FirstLandingSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison RelativeCommonOrbit PassageCount UniformPassagePower RelativeEndpointTripling
open CertifiedTargetMargin (prob_le)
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

lemma pool_big (p : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, 4/((5*t:ℕ):ℝ) ≤ ε := by
  obtain ⟨m,h⟩ := exists_nat_gt (4/ε)
  filter_upwards [eventually_ge_atTop (m+1)] with t l
  have b : 0 < (5*t:ℕ) := by omega
  rw [div_le_iff₀ (by positivity)]
  have g : (m:ℝ) ≤ ((5*t:ℕ):ℝ) := by exact_mod_cast (show m ≤ 5*t by omega)
  rw [mul_comm]
  exact ((div_lt_iff₀ p).mp h).le.trans (mul_le_mul_of_nonneg_right g p.le)

lemma pool_prefix (a : ℕ) (u : 0 < δ) (o : δ ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ k R K n : ℕ,
    (5*t)^5 ≤ k → 2*k ≤ n → 2^(5*k) ≤ R → 2^(3*k)*(K+2) ≤ R →
    poolProb (3^(5*t)*R) K n ≤ (1+δ)*poolProb R K n+B/(t:ℝ)^a := by
  obtain ⟨A,h,v⟩ := weir_many a
  obtain ⟨C,c,d⟩ := pool_error a
  refine ⟨3*C+A,by positivity,?_⟩
  have m : Tendsto (fun t : ℕ => 5*t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left t (by decide)) tendsto_id
  filter_upwards [m.eventually v,pool_big u,eventually_ge_atTop 1] with t w j l
  intro k R K n i b e r
  let L := 3^(5*t)*R
  let g := poolRead K n (2*k)
  have f : t ≤ k := le_trans (by omega : t ≤ 5*t)
    ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans i)
  obtain ⟨x,y⟩ := d t k K R L l f r (Nat.le_mul_of_pos_left _ (by positivity))
  have g₁ : ∀ i y, 0 ≤ g i y := fun _ _ => (flag_bounds _).1
  have g₂ : ∀ i y, g i y ≤ 1 := fun _ _ => (flag_bounds _).2
  have z := (abs_le.mp (w k (2*k) R (5*t) i le_rfl e le_rfl g g₁ g₂)).2
  have v₀ : A/((5*t:ℕ):ℝ)^a ≤ A/(t:ℝ)^a :=
    div_le_div_of_nonneg_left h.le (by positivity) (by exact_mod_cast Nat.pow_le_pow_left (by omega : t ≤ 5*t) a)
  have X := (pool_before b K (5*t) L).trans (add_le_add le_rfl x)
  have Y := (pool_after (2*k) K 0 n R).trans (add_le_add le_rfl y)
  have Z : 0 ≤ Av (weirRead g (2*k) 0) R :=
    (weir_bounds (f:=weirRead g (2*k) 0) (fun _ => g₁ 0 _) (fun _ => g₂ 0 _) _).1
  rw [add_div,mul_div_assoc (3:ℝ)]
  exact pool_glue u.le o Z X (z.trans (add_le_add le_rfl v₀)) j Y (by positivity)

end CollatzConjecture.Ceiling.FirstLandingSurvival

namespace CollatzConjecture.Ceiling.FirstLandingSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison RelativeCommonOrbit PassageCount UniformPassagePower RelativeEndpointTripling
open CertifiedTargetMargin (prob_le)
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

noncomputable def poolTol (ε : ℝ) := ε/(4+ε)

lemma pool_tol (e : 0 < ε) :
    0 < poolTol ε ∧ poolTol ε < 1 ∧ (1+poolTol ε)^2 ≤ (1+ε)*(1-poolTol ε) := by
  unfold poolTol
  have p : 0 < 4+ε := by positivity
  refine ⟨by positivity,(div_lt_one p).mpr (by linarith),?_⟩
  field_simp
  linarith

lemma pool_algebra (v : δ < 1) (p : 0 ≤ δ) (h : (1+δ)^2 ≤ (1+ε)*(1-δ))
    (u : 0 ≤ Y) (j : X ≤ (1+δ)*ρ+B) (m : (1-δ)*ρ ≤ (1+δ)*Y+C) :
    X ≤ (1+ε)*Y + ((1+δ)/(1-δ)*C+B) := by
  have g : 0 < 1-δ := by linarith only [v]
  have z := mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 1+δ)
  have f : (1-δ)*((1+δ)/(1-δ)*C) = (1+δ)*C := by field_simp
  apply le_of_mul_le_mul_left _ g
  linarith only [z,f,mul_le_mul_of_nonneg_right h u,mul_le_mul_of_nonneg_left j g.le]

lemma pool_size (p : 1 ≤ t) (v : (5*t)^5 ≤ k) (h : 2^(5*k) ≤ R) :
    2^(6*t) ≤ 3^(5*t)*R ∧ 2^(4*t)*(R+1) ≤ 3^(5*t)*R := by
  have i : 5*t ≤ k := (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans v
  have r : 0 < R := lt_of_lt_of_le (by positivity) h
  have j : 2^(4*t)*2 ≤ 3^(5*t) := by
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4*t+1 ≤ 5*t)).trans
      (Nat.pow_le_pow_left (by decide) _)
  exact ⟨((Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 6*t ≤ 5*k)).trans h).trans (Nat.le_mul_of_pos_left _ (by positivity)),
    (Nat.mul_le_mul_left _ (by omega : R+1 ≤ 2*R)).trans
      (by rw [← mul_assoc];exact Nat.mul_le_mul_right _ j)⟩

end CollatzConjecture.Ceiling.FirstLandingSurvival

namespace CollatzConjecture.Ceiling.FirstLandingSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison RelativeCommonOrbit PassageCount UniformPassagePower RelativeEndpointTripling
open CertifiedTargetMargin (prob_le)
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

open MovingLanding (entry entry_above)

/-- At the identical deadline, the fraction still avoiding [0,K] after
first entry at or below R costs at most 1+epsilon times that from
uniform starts up to R, plus any fixed inverse power. The larger
sample may be arbitrarily large subject to the separation. -/
theorem pool_compare (a : ℕ) (u : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ k R K n N : ℕ,
    (5*t)^5 ≤ k → 2*k ≤ n → 2^(5*k) ≤ R → 2^(3*k)*(K+2) ≤ R →
    2^(4*t)*(R+1) ≤ N →
    positiveStartsFraction (PoolDelay R K n) N ≤
      (1+ε)*poolProb R K n+B/(t:ℝ)^a := by
  let δ := poolTol ε
  obtain ⟨p,h,v⟩ := pool_tol u
  change 0 < δ at p
  change δ < 1 at h
  obtain ⟨D,C,d,c,z⟩ := pool_law a p
  obtain ⟨A,b,g⟩ := pool_prefix a p h.le
  have f : 0 < 1-δ := by linarith only [h]
  refine ⟨(1+δ)/(1-δ)*(A+C)+C,by positivity,?_⟩
  filter_upwards [g,eventually_ge_atTop D] with t r l
  intro k R K n N i s e j y
  have t₀ : 0 < t := by omega
  have q : K ≤ R := by
    have := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(3*k))).trans j
    omega
  have x : 2^(6*t) ≤ N := by
    have w : 5*t ≤ k := (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans i
    exact ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 6*t ≤ 5*k)).trans e).trans ((by omega : R ≤ R+1).trans
        ((Nat.le_mul_of_pos_left _ (by positivity)).trans y))
  have U : AboveRule (R+1) (PoolDelay R K n) := by
    intro x h'
    unfold PoolDelay
    rw [entry_above h']
  obtain ⟨ρ,m⟩ := AboveRule.limit U
  have w := (abs_le.mp (z t N _ l x y _ U _ m)).2
  obtain ⟨l₁,l₂⟩ := pool_size t₀ i e
  have J := (abs_le.mp (z t _ _ l l₁ l₂ _ U _ m)).1
  have o := (pool_mono (P:=PoolDelay R K n) (fun _ => pool_delay q) (3^(5*t)*R)).trans
    (r k R K n i s e j)
  have L : (1-δ)*ρ ≤ (1+δ)*poolProb R K n + (A+C)/(t:ℝ)^a := by
    rw [add_div]
    linarith only [o,J]
  rw [add_div,mul_div_assoc]
  exact pool_algebra h p.le v (by unfold poolProb positiveStartsFraction;positivity)
    (by linarith only [w] : positiveStartsFraction (PoolDelay R K n) N ≤
      (1+δ)*ρ + C/(t:ℝ)^a) L

end CollatzConjecture.Ceiling.FirstLandingSurvival
