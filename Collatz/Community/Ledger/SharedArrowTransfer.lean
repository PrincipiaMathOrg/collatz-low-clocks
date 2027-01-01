import Collatz.Community.Ledger.MovingArrowThreshold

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
# Measure an arbitrary group of missing arrows on a much shorter prefix

Keep the recorded ordinary table from [N,2N) fixed while changing
the observing population to 1,...,M. Do not record new arrows.

* agate_transfer. Write H=2^(20j), n >= 33j, H*2^n >= 2N,
  N > 2^(24j), 2^(24j) <= M < 2N. Any predicate preserved on
  recorded arrows leaving [H,infinity) has frequencies x and y
  in the two samples with
        |x-y| <= epsilon*min(x,y) + C(a,epsilon)/j^a
  for large j. The predicate may depend on all parameters.
* agate_rule. In particular any group of first missing high
  sources, even selected after seeing the counts.
* agate_square. Same relative estimate for the collision probability
  at those high stops, paying no factor for the number of bins.
* agate_limit. If 2N <= 5*2^n and M < 2N then the square for the
  prefix tends to the infinite-common-set probability as M grows.
  No upper bound on N in terms of M.
* agate_all and agate_test. One cofinal choice with prefix peak
  fraction tending to zero would suffice for NoDivergentOrbit.

Uses the moving cutoff, the relative first-landing law, and the
ordinary missing-arrow square. The vanishing of the peak is open.
-/

namespace CollatzConjecture.Ceiling.SharedArrowTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival PassageCount UniformPassagePower OrdinarySurvivalLimit SharedArrowThreshold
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

/-- Only recorded edges above the low threshold must preserve the test. -/
def AgateRule (N n j : ℕ) (P : ℕ → Prop) :=
  ∀ x ∈ onyxSources N n, cragH j ≤ x → (P (collatzStep x) ↔ P x)

lemma agate_read (h : AgateRule N n j P) (r : ¬BerylAvoid N n j x) :
    BerylPull (cragH j) P x ↔ P x := by
  unfold BerylAvoid at r
  push Not at r
  obtain ⟨y,⟨i,rfl,q⟩,b⟩ := r
  have g : AboveRule (cragH j) (BerylPull (cragH j) P) := beryl_stable (cragH j) P
  induction i generalizing x with
  | zero => exact beryl_pull b
  | succ i ih =>
    rcases lt_or_ge x (cragH j) with u|u
    · exact beryl_pull u
    rw [← UniformPassagePower.AboveRule.ordinary g u,← h x (q 0 (Nat.zero_lt_succ i)) u]
    exact ih (fun k a => q (k+1) (Nat.succ_lt_succ a)) b

lemma agate_stop (N n j : ℕ) (A : ℕ → Prop) :
    AgateRule N n j (fun x => ∃ z, A z ∧ RubyStop (onyxSources N n) x z) := by
  intro x f _
  constructor
  · rintro ⟨z,g,q,i,e,r⟩
    refine ⟨z,g,q,i+1,e,?_⟩
    rintro (_|k) h
    · exact f
    exact r k (Nat.succ_lt_succ_iff.mp h)
  rintro ⟨z,g,q,_|i,e,r⟩
  · change x = z at e
    exact (q (e ▸ f)).elim
  exact ⟨z,g,q,i,e,fun k h => r (k+1) (Nat.succ_lt_succ h)⟩

lemma agate_branch (N n j : ℕ) (b : 1 ≤ j) :
    AgateRule N n j (OnyxMark N n) := by
  intro x a l
  have g := beryl_eight b
  rw [OnyxMark,OnyxMark,topaz_accept,topaz_accept]
  constructor
  · rintro ⟨i,h,f⟩
    refine ⟨i+1,h,?_⟩
    rintro (_|k) w
    · exact (onyx_sources ..).mp a
    exact f k (Nat.succ_lt_succ_iff.mp w)
  rintro ⟨_|i,e,r⟩
  · change x=8 at e
    omega
  exact ⟨i,e,fun k h => r (k+1) (Nat.succ_lt_succ h)⟩

end CollatzConjecture.Ceiling.SharedArrowTransfer

namespace CollatzConjecture.Ceiling.SharedArrowTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival PassageCount UniformPassagePower OrdinarySurvivalLimit SharedArrowThreshold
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma agate_point (h : AgateRule N n j P) (x : ℕ) :
    |flag (P x) - flag (BerylPull (cragH j) P x)| ≤ flag (BerylAvoid N n j x) := by
  by_cases r : BerylAvoid N n j x
  · rw [flag_yes r,abs_le]
    constructor <;> linarith only [(flag_bounds (P x)).1,(flag_bounds (P x)).2,
      (flag_bounds (BerylPull (cragH j) P x)).1,(flag_bounds (BerylPull (cragH j) P x)).2]
  rw [agate_read h r,sub_self,abs_zero,flag_no r]

lemma agate_onyx (h : AgateRule N n j P) :
    |onyxMean N P-onyxMean N (BerylPull (cragH j) P)| ≤ onyxMean N (BerylAvoid N n j) := by
  unfold onyxMean
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun x _ => agate_point h x)) (by positivity)

lemma agate_prefix (h : AgateRule N n j P) (M : ℕ) :
    |positiveStartsFraction P M-positiveStartsFraction (BerylPull (cragH j) P) M| ≤
      positiveStartsFraction (BerylAvoid N n j) M := by
  simp only [← MovingLanding.total_norm,MovingLanding.total]
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) M)]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun x _ => agate_point h x)) (by positivity)

lemma agate_total (h : |positiveStartsFraction P N - ρ| ≤ ε) (l : 0 < N) :
    |MovingLanding.total N P - (N:ℝ)*ρ| ≤ N*ε := by
  rw [← MovingLanding.total_norm] at h
  have g : 0 < (N:ℝ) := by exact_mod_cast l
  have v := mul_le_mul_of_nonneg_left h g.le
  rw [← show |(N:ℝ)| = N from abs_of_pos g,← abs_mul,mul_sub] at v
  simpa only [abs_of_pos g,mul_div_cancel₀ _ g.ne'] using v

end CollatzConjecture.Ceiling.SharedArrowTransfer

namespace CollatzConjecture.Ceiling.SharedArrowTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival PassageCount UniformPassagePower OrdinarySurvivalLimit SharedArrowThreshold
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma agate_octave (l : 1 < N) (g : |positiveStartsFraction P (N-1) - ρ| ≤ ε)
    (h : |positiveStartsFraction P (2*N-1) - ρ| ≤ ε) :
    |onyxMean N P-ρ| ≤ 3*ε := by
  have v := le_trans (abs_nonneg _) g
  have y := agate_total g (by omega)
  have w := agate_total h (by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at y
  rw [Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at w
  have r : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  change |facetOct N P/(N:ℝ)-ρ| ≤ _
  rw [facet_cut (by omega),abs_le,le_sub_iff_add_le,sub_le_iff_le_add,
    le_div_iff₀ r,div_le_iff₀ r]
  constructor <;> linarith only [v,(abs_le.mp y).1,(abs_le.mp y).2,
    (abs_le.mp w).1,(abs_le.mp w).2]

lemma agate_table (a : ℕ) (u : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop,
      ∀ P : ℕ → Prop, facetStable (cragH j) P → ∀ ρ, facetMean P ρ →
      (∀ M ≥ 2^(24*j), |positiveStartsFraction P M - ρ| ≤ ε*ρ+B/(j:ℝ)^a) ∧
      (∀ N > 2^(24*j), |onyxMean N P-ρ| ≤ 3*(ε*ρ+B/(j:ℝ)^a)) := by
  obtain ⟨D,B,f,b,h⟩ := pool_law a u
  refine ⟨B,b,?_⟩
  filter_upwards [eventually_ge_atTop D] with j v P p ρ r
  have e : 2^(6*j) ≤ (2:ℕ)^(24*j) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have z : 2^(4*j)*cragH j = 2^(24*j) := by
    unfold cragH
    rw [← pow_add,show 4*j+20*j=24*j by omega]
  have w (M : ℕ) (g : 2^(24*j) ≤ M) := h j M (cragH j) v (e.trans g) (z.le.trans g) P p ρ r
  refine ⟨w,fun N g => ?_⟩
  have : 0 < (2:ℕ)^(24*j) := by positivity
  exact agate_octave (by omega) (w _ (by omega)) (w _ (by omega))

end CollatzConjecture.Ceiling.SharedArrowTransfer

namespace CollatzConjecture.Ceiling.SharedArrowTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival PassageCount UniformPassagePower OrdinarySurvivalLimit SharedArrowThreshold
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma agate_short (l : 16 < N) (b : 1 ≤ j) (p : 2*N ≤ cragH j*2^n)
    (q : 33*j ≤ n) (a : M < 2*N) (w : M < 2^(81*j)) (r : 0 < M) :
    positiveStartsFraction (BerylAvoid N n j) M ≤ 10^14*(j:ℝ)^5*cragRate j := by
  rw [← population_rate,div_le_iff₀ (by positivity)]
  exact beryl_local l b p q a w

lemma agate_bad :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ N n M : ℕ, 16 < N →
      2*N ≤ cragH j*2^n → 33*j ≤ n → 0 < M → M < 2*N → M < 2^(81*j) →
      ∀ P : ℕ → Prop, AgateRule N n j P →
      |onyxMean N P-onyxMean N (BerylPull (cragH j) P)| ≤ B/2^j ∧
      |positiveStartsFraction P M - positiveStartsFraction (BerylPull (cragH j) P) M| ≤ B/2^j := by
  obtain ⟨B,h,v⟩ := beryl_scale
  obtain ⟨C,c,r⟩ := beryl_mass
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [v,r,eventually_ge_atTop 1] with j f g b N n M l p q y a w P d
  rw [add_div]
  exact ⟨(agate_onyx d).trans (le_add_of_nonneg_of_le (by positivity) (g N n l p q)),
    (agate_prefix d M).trans (le_add_of_le_of_nonneg
      ((agate_short l b p q a w y).trans f.1) (by positivity))⟩

lemma agate_small (a : ℕ) {B : ℝ} (g : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j → B/2^j ≤ C/(j:ℝ)^a := by
  obtain ⟨D,s,w⟩ := gulf_exp a 1 (by decide)
  refine ⟨B*D,by positivity,?_⟩
  intro j u
  have b : (1:ℝ) ≤ j := by exact_mod_cast u
  calc
    _ ≤ B*j/2^j := div_le_div_of_nonneg_right (le_mul_of_one_le_right g.le b) (by positivity)
    _ = _ := mul_div_assoc _ _ _
    _ ≤ B*(D/(j:ℝ)^a) := mul_le_mul_of_nonneg_left (w j j u (by omega)) g.le
    _ = _ := (mul_div_assoc _ _ _).symm

end CollatzConjecture.Ceiling.SharedArrowTransfer

namespace CollatzConjecture.Ceiling.SharedArrowTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival PassageCount UniformPassagePower OrdinarySurvivalLimit SharedArrowThreshold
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma agate_pay {U V : ℝ} (u : 0 ≤ δ) (w : 8*δ ≤ ε) (d : δ ≤ 1/8)
    (c : 0 ≤ C) (h : 0 ≤ ρ) (o : 0 ≤ X) (r : 0 ≤ Y)
    (g : |X-U| ≤ C) (f : |Y-V| ≤ C)
    (s : |U-ρ| ≤ 3*(δ*ρ+C)) (t : |V-ρ| ≤ δ*ρ+C) :
    |X-Y| ≤ ε*min X Y + 10*C := by
  have v := mul_le_mul_of_nonneg_right d h
  have b : ρ ≤ 2*min X Y + 8*C := by
    rcases le_total X Y with j|j
    · rw [min_eq_left j]
      linarith only [v,h,(abs_le.mp g).1,(abs_le.mp s).1]
    rw [min_eq_right j]
    linarith only [v,h,c,(abs_le.mp f).1,(abs_le.mp t).1]
  have z : 4*(δ*ρ) ≤ ε*min X Y + 4*C := by
    linarith only [mul_le_mul_of_nonneg_left b u,mul_le_mul_of_nonneg_right d c,
      mul_le_mul_of_nonneg_right w (le_min o r)]
  rw [abs_le]
  constructor <;> linarith only [z,(abs_le.mp g).1,(abs_le.mp g).2,
    (abs_le.mp f).1,(abs_le.mp f).2,(abs_le.mp s).1,(abs_le.mp s).2,
    (abs_le.mp t).1,(abs_le.mp t).2]

lemma agate_nn (P : ℕ → Prop) (N : ℕ) :
    0 ≤ onyxMean N P ∧ 0 ≤ positiveStartsFraction P N := by
  constructor
  · exact div_nonneg (sum_nonneg (fun _ _ => (flag_bounds _).1)) (by positivity)
  rw [← population_rate]
  positivity

end CollatzConjecture.Ceiling.SharedArrowTransfer

namespace CollatzConjecture.Ceiling.SharedArrowTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival PassageCount UniformPassagePower OrdinarySurvivalLimit SharedArrowThreshold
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

/-- Transfer an arbitrary label on a single shared table from the
original octave to a much shorter prefix, keeping relative precision
for events as small as any fixed inverse power of the bit length. -/
theorem agate_law (a : ℕ) (u : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ N n M : ℕ,
    2^(24*j) < N → 2*N ≤ cragH j*2^n → 33*j ≤ n →
    2^(24*j) ≤ M → M < 2*N → M < 2^(81*j) →
    ∀ P : ℕ → Prop, AgateRule N n j P →
      |onyxMean N P - positiveStartsFraction P M| ≤
        ε*min (onyxMean N P) (positiveStartsFraction P M) + B/(j:ℝ)^a := by
  let d := min (ε/8) (1/8)
  have e : 0 < d := by unfold d;positivity
  have v : 8*d ≤ ε := by linarith only [show d ≤ ε/8 from min_le_left ..]
  obtain ⟨B,h,w⟩ := agate_bad
  obtain ⟨C,c,k⟩ := agate_small a h
  obtain ⟨E,i,f⟩ := agate_table a e
  refine ⟨10*(C+E),by positivity,?_⟩
  filter_upwards [w,f,eventually_ge_atTop 1] with j g t b N n M l p q y s r P m
  have x : 16 ≤ (2:ℕ)^(24*j) := le_trans (by decide : 16 ≤ 2^4)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ 24*j))
  have d₀ := beryl_stable (cragH j) P
  obtain ⟨ρ,z⟩ := facet_mean d₀
  obtain ⟨t₁,t₂⟩ := t _ d₀ ρ z
  obtain ⟨a₁,a₂⟩ := g N n M (by omega) p q (by omega) s r P m
  let U := (C+E)/(j:ℝ)^a
  have d₁ : B/2^j ≤ U := (k j b).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right i.le) (by positivity))
  have d₂ : E/(j:ℝ)^a ≤ U :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_left c.le) (by positivity)
  have d₃ := add_le_add (le_refl (d*ρ)) d₂
  have c₀ : 0 ≤ U := by unfold U;positivity
  have t₃ : |onyxMean N (BerylPull (cragH j) P) - ρ| ≤ 3*(d*ρ+U) :=
    (t₂ N l).trans (mul_le_mul_of_nonneg_left d₃ (by norm_num : (0:ℝ) ≤ 3))
  have t₄ := (t₁ M y).trans d₃
  have t₅ := agate_pay (X:=onyxMean N P) (Y:=positiveStartsFraction P M)
    (U:=onyxMean N (BerylPull (cragH j) P)) (V:=positiveStartsFraction (BerylPull (cragH j) P) M)
    (δ:=d) (ρ:=ρ) (C:=U) e.le v (show d ≤ 1/8 from min_le_right _ _) c₀ z.nn
    (agate_nn P N).1 (agate_nn P M).2 (a₁.trans d₁) (a₂.trans d₁) t₃ t₄
  rw [mul_div_assoc (10:ℝ) (C+E)]
  exact t₅

end CollatzConjecture.Ceiling.SharedArrowTransfer

namespace CollatzConjecture.Ceiling.SharedArrowTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival PassageCount UniformPassagePower OrdinarySurvivalLimit SharedArrowThreshold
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

def AgateGroup (N n : ℕ) (A : ℕ → Prop) (x : ℕ) :=
  ∃ z, 2*N ≤ z ∧ A z ∧ RubyStop (onyxSources N n) x z

lemma agate_rule (N n j : ℕ) (A : ℕ → Prop) : AgateRule N n j (AgateGroup N n A) := by
  have v : AgateGroup N n A = (fun x => ∃ z, (2*N ≤ z ∧ A z) ∧ RubyStop (onyxSources N n) x z) := by
    funext x
    simp only [AgateGroup,and_assoc]
  rw [v]
  exact agate_stop N n j _

lemma agate_bin (h : z ∈ rubyBins N n) :
    onyxMean N (AgateGroup N n (· = z)) = (rubyCount N n z:ℝ)/N := by
  obtain ⟨_,v,a⟩ := mem_filter.mp h
  rw [onyxMean,← ruby_count]
  apply congrArg (fun r : ℝ => r / N)
  refine sum_congr rfl fun x _ => ?_
  have u : AgateGroup N n (· = z) x ↔ rubyEnd N n x = z := by
    constructor
    · rintro ⟨y,_,rfl,d⟩
      exact ((ruby_stop ..).mp d).1
    intro f
    exact ⟨z,v,rfl,(ruby_stop ..).mpr ⟨f,a⟩⟩
  rw [u]

end CollatzConjecture.Ceiling.SharedArrowTransfer

namespace CollatzConjecture.Ceiling.SharedArrowTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival PassageCount UniformPassagePower OrdinarySurvivalLimit SharedArrowThreshold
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma agate_support (v : RubyStop (onyxSources N n) x z)
    (b : 2*N ≤ z) (u : x < 2*N) : z ∈ rubyBins N n := by
  obtain ⟨q,i,e,r⟩ := v
  cases i with
  | zero =>
    change x=z at e
    omega
  | succ i =>
    obtain ⟨y,a,k,l,p,w⟩ := (onyx_sources ..).mp (r i (Nat.lt_succ_self _))
    have f : RubyStop (onyxSources N n) y z := by
      refine ⟨q,k+1,?_,?_⟩
      · rw [Function.iterate_succ_apply'] at e ⊢
        rw [p,e]
      intro t g
      have j : t ≤ k := by omega
      exact (onyx_sources ..).mpr ⟨y,a,t,by omega,rfl,fun _ h => w _ (h.trans j)⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨y,a,((ruby_stop ..).mp f).1⟩,b,q⟩

def agateSmall (N n M z : ℕ) :=
  ((Icc 1 M).filter (fun x => rubyEnd N n x = z)).card

lemma agate_low (h : z ∈ rubyBins N n) (M : ℕ) :
    positiveStartsFraction (AgateGroup N n (· = z)) M = (agateSmall N n M z:ℝ)/M := by
  obtain ⟨_,v,a⟩ := mem_filter.mp h
  have g : population (AgateGroup N n (· = z)) M =
      (Icc 1 M).filter (fun x => rubyEnd N n x = z) := by
    refine filter_congr fun x _ => ?_
    constructor
    · rintro ⟨y,_,rfl,d⟩
      exact ((ruby_stop ..).mp d).1
    intro f
    exact ⟨z,v,rfl,(ruby_stop ..).mpr ⟨f,a⟩⟩
  rw [← population_rate,g,agateSmall]

end CollatzConjecture.Ceiling.SharedArrowTransfer

namespace CollatzConjecture.Ceiling.SharedArrowTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival PassageCount UniformPassagePower OrdinarySurvivalLimit SharedArrowThreshold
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

def agatePeak (N n M : ℕ) := (rubyBins N n).sup (agateSmall N n M)
def agateSquare (N n M : ℕ) := ∑ z ∈ rubyBins N n, agateSmall N n M z ^ 2

lemma agate_total_small (N n M : ℕ) :
    (∑ z ∈ rubyBins N n, agateSmall N n M z) ≤ M := by
  unfold agateSmall
  have v : (∑ z ∈ rubyBins N n,
      ((Icc 1 M).filter (fun x => rubyEnd N n x = z)).card) =
      ∑ x ∈ Icc 1 M, if rubyEnd N n x ∈ rubyBins N n then 1 else 0 := by
    have f (z : ℕ) : ((Icc 1 M).filter (fun x => rubyEnd N n x = z)).card =
        ∑ x ∈ Icc 1 M, if rubyEnd N n x = z then 1 else 0 := by
      rw [← sum_filter]
      simp
    simp only [f]
    rw [sum_comm]
    simp
  rw [v]
  exact (sum_le_sum (g:=fun _ => 1) (fun _ _ => by split <;> decide)).trans
    (by simp [Nat.card_Icc])

lemma agate_bounds (N n M : ℕ) :
    agatePeak N n M ^ 2 ≤ agateSquare N n M ∧ agateSquare N n M ≤ M*agatePeak N n M := by
  constructor
  · by_cases b : (rubyBins N n).Nonempty
    · obtain ⟨z,h,e⟩ := Finset.exists_mem_eq_sup (rubyBins N n) b (agateSmall N n M)
      rw [agatePeak,e]
      exact single_le_sum (f:=fun i => (agateSmall N n M i)^2) (fun _ _ => Nat.zero_le _) h
    simp [agatePeak,not_nonempty_iff_eq_empty.mp b]
  calc
    _ ≤ ∑ z ∈ rubyBins N n, agateSmall N n M z * agatePeak N n M := by
      refine sum_le_sum fun z h => ?_
      rw [sq]
      exact Nat.mul_le_mul_left _ (le_sup (f:=agateSmall N n M) h)
    _ ≤ _ := by
      rw [← sum_mul]
      exact Nat.mul_le_mul_right _ (agate_total_small N n M)

end CollatzConjecture.Ceiling.SharedArrowTransfer

namespace CollatzConjecture.Ceiling.SharedArrowTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival PassageCount UniformPassagePower OrdinarySurvivalLimit SharedArrowThreshold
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma agate_cell (d : 0 ≤ δ) (e : δ ≤ 1) (u : 0 ≤ C)
    (a : 0 ≤ X) (b : 0 ≤ Y) (g : X-Y ≤ δ*Y+C) :
    X^2 - Y^2 ≤ 3*δ*Y^2 + C*(X+2*Y) := by
  have v : X ≤ 2*Y + C := by linarith only [g,mul_le_mul_of_nonneg_right e b]
  linarith only [mul_le_mul_of_nonneg_right g (add_nonneg a b),
    mul_le_mul_of_nonneg_left v (mul_nonneg d b),
    mul_le_mul_of_nonneg_right e (mul_nonneg u b)]

lemma agate_sum {f g : ℕ → ℝ} (d : 0 ≤ δ) (e : δ ≤ 1) (u : 0 ≤ C)
    (a : ∀ z, 0 ≤ f z) (b : ∀ z, 0 ≤ g z)
    (v : (∑ z ∈ S, f z) ≤ 1) (w : (∑ z ∈ S, g z) ≤ 1)
    (h : ∀ z ∈ S, f z - g z ≤ δ*g z + C) :
    (∑ z ∈ S, f z^2) - (∑ z ∈ S, g z^2) ≤ 3*δ*(∑ z ∈ S, g z^2) + 3*C := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ z ∈ S, (3*δ*g z^2+C*(f z+2*g z)) :=
      sum_le_sum fun z i => agate_cell d e u (a z) (b z) (h z i)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,← mul_sum]
      exact add_le_add (le_refl _) (by
        rw [mul_comm (3:ℝ) C]
        exact mul_le_mul_of_nonneg_left (by linarith only [v,w]) u)

end CollatzConjecture.Ceiling.SharedArrowTransfer

namespace CollatzConjecture.Ceiling.SharedArrowTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival PassageCount UniformPassagePower OrdinarySurvivalLimit SharedArrowThreshold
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma agate_pair {f g : ℕ → ℝ} (d : 0 ≤ δ) (e : δ ≤ 1) (u : 0 ≤ C)
    (a : ∀ z, 0 ≤ f z) (b : ∀ z, 0 ≤ g z)
    (v : (∑ z ∈ S, f z) ≤ 1) (w : (∑ z ∈ S, g z) ≤ 1)
    (h : ∀ z ∈ S, |f z - g z| ≤ δ*min (f z) (g z) + C) :
    |(∑ z ∈ S, f z^2) - (∑ z ∈ S, g z^2)| ≤
      3*δ*min (∑ z ∈ S, f z^2) (∑ z ∈ S, g z^2) + 3*C := by
  rcases le_total (∑ z ∈ S, g z^2) (∑ z ∈ S, f z^2) with i|i
  · rw [abs_of_nonneg (sub_nonneg.mpr i),min_eq_right i]
    apply agate_sum d e u a b v w
    intro z t
    exact (le_abs_self _).trans ((h z t).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (min_le_right _ _) d) _))
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr i),min_eq_left i]
  apply agate_sum d e u b a w v
  intro z t
  apply (le_abs_self _).trans
  rw [abs_sub_comm]
  exact (h z t).trans (add_le_add_left (mul_le_mul_of_nonneg_left (min_le_left _ _) d) _)

lemma agate_unit {f : ℕ → ℕ} (a : (∑ z ∈ S, f z) ≤ M) :
    (∑ z ∈ S, (f z:ℝ)/M) ≤ 1 := by
  by_cases b : M=0
  · simp [b]
  rw [← sum_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast a

end CollatzConjecture.Ceiling.SharedArrowTransfer

namespace CollatzConjecture.Ceiling.SharedArrowTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival PassageCount UniformPassagePower OrdinarySurvivalLimit SharedArrowThreshold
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma agate_cut (b : 2 ≤ j) (l : 2^(24*j) < N) (p : 2*N ≤ cragH j*2^n)
    (q : 33*j ≤ n) (y : 2^(24*j) ≤ M) (s : M < 2*N) :
    ∃ k ≥ j, 2^(24*k) < N ∧ 2*N ≤ cragH k*2^n ∧ 33*k ≤ n ∧
      2^(24*k) ≤ M ∧ M < 2^(81*k) := by
  by_cases f : M < 2^(81*j)
  · exact ⟨j,le_rfl,l,p,q,y,f⟩
  have g : ∃ k : ℕ, M < 2^(81*k) :=
    ⟨M,lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))⟩
  let k := Nat.find g
  have e : M < 2^(81*k) := Nat.find_spec g
  have h : j < k := by
    by_contra! h
    exact f (e.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have v : 2^(81*(k-1)) ≤ M := not_lt.mp (Nat.find_min g (show k-1 < k by omega))
  have a : 2*2^(24*k) ≤ M := by
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 24*k+1 ≤ 81*(k-1))).trans v
  have z : cragH j ≤ cragH k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  refine ⟨k,h.le,by omega,p.trans (Nat.mul_le_mul_right _ z),?_,by omega,e⟩
  unfold cragH at p
  rw [← pow_add] at p
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ((v.trans_lt s).trans_le p)
  omega

lemma agate_mono (h : AgateRule N n j P) (b : j ≤ k) : AgateRule N n k P := by
  intro x g l
  exact h x g ((show cragH j ≤ cragH k from
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans l)

end CollatzConjecture.Ceiling.SharedArrowTransfer

namespace CollatzConjecture.Ceiling.SharedArrowTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival PassageCount UniformPassagePower OrdinarySurvivalLimit SharedArrowThreshold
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

/-- The upper bound on the prefix can be removed entirely up to 2N. -/
theorem agate_transfer (a : ℕ) (u : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ N n M : ℕ,
    2^(24*j) < N → 2*N ≤ cragH j*2^n → 33*j ≤ n →
    2^(24*j) ≤ M → M < 2*N →
    ∀ P : ℕ → Prop, AgateRule N n j P →
      |onyxMean N P - positiveStartsFraction P M| ≤
        ε*min (onyxMean N P) (positiveStartsFraction P M) + B/(j:ℝ)^a := by
  obtain ⟨B,h,f⟩ := agate_law a u
  obtain ⟨A,t⟩ := eventually_atTop.1 f
  refine ⟨B,h,?_⟩
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop 2] with j v b N n M l p q y s P g
  obtain ⟨k,c,r₁,r₂,r₃,r₄,r₅⟩ := agate_cut b l p q y s
  have z : 0 < j := by omega
  exact (t k (v.trans c) N n M r₁ r₂ r₃ r₄ s r₅ P (agate_mono g c)).trans
    (add_le_add (le_refl _) (div_le_div_of_nonneg_left h.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr c) a)))

end CollatzConjecture.Ceiling.SharedArrowTransfer

namespace CollatzConjecture.Ceiling.SharedArrowTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival PassageCount UniformPassagePower OrdinarySurvivalLimit SharedArrowThreshold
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

noncomputable def agateRate (N n M : ℕ) := (agateSquare N n M:ℝ)/(M:ℝ)^2

lemma agate_compare (d : 0 ≤ δ) (e : δ ≤ 1) (u : 0 ≤ C)
    (h : ∀ P : ℕ → Prop, AgateRule N n j P →
      |onyxMean N P - positiveStartsFraction P M| ≤
        δ*min (onyxMean N P) (positiveStartsFraction P M) + C) :
    |rubyRate N (RubyMeet N n) - agateRate N n M| ≤
      3*δ*min (rubyRate N (RubyMeet N n)) (agateRate N n M) + 3*C := by
  have b (z : ℕ) (g : z ∈ rubyBins N n) :
      |(rubyCount N n z:ℝ)/N-(agateSmall N n M z:ℝ)/M| ≤
      δ*min ((rubyCount N n z:ℝ)/N) ((agateSmall N n M z:ℝ)/M) + C := by
    rw [← agate_bin g,← agate_low g]
    exact h _ (agate_rule N n j (· = z))
  have f := agate_pair d e u (fun _ => by positivity) (fun _ => by positivity)
    (agate_unit (ruby_total N n)) (agate_unit (agate_total_small N n M)) b
  simp only [div_pow,← sum_div] at f
  simp only [ruby_square,rubySquare,agateRate,agateSquare,Nat.cast_sum,Nat.cast_pow]
  exact f

/-- Transferring the square costs a constant independent of the number of bins. -/
theorem agate_square (a : ℕ) (u : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ N n M : ℕ,
    2^(24*j) < N → 2*N ≤ cragH j*2^n → 33*j ≤ n →
    2^(24*j) ≤ M → M < 2*N →
    |rubyRate N (RubyMeet N n) - agateRate N n M| ≤
      ε*min (rubyRate N (RubyMeet N n)) (agateRate N n M) + B/(j:ℝ)^a := by
  let d := min (ε/3) 1
  have e : 0 < d := by unfold d;positivity
  have v : 3*d ≤ ε := by linarith only [show d ≤ ε/3 from min_le_left ..]
  obtain ⟨C,c,k⟩ := agate_transfer a e
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [k] with j h N n M l p q y s
  rw [mul_div_assoc (3:ℝ) C]
  exact (agate_compare e.le (min_le_right _ _) (by positivity) (h N n M l p q y s)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right v
      (le_min (by rw [ruby_square];positivity) (by unfold agateRate;positivity))) _)

end CollatzConjecture.Ceiling.SharedArrowTransfer

namespace CollatzConjecture.Ceiling.SharedArrowTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival PassageCount UniformPassagePower OrdinarySurvivalLimit SharedArrowThreshold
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

/-- The measured prefix can grow as slowly as desired relative to the table. -/
theorem agate_limit {μ : (Set ℕ → Prop) → ℝ} (p : CommonLaw μ) (e : 0 < ε) :
    ∃ B, ∀ M ≥ B, ∀ N n : ℕ, M < 2*N → 2*N ≤ 5*2^n →
      |agateRate N n M - μ Set.Infinite| ≤ ε := by
  let r := μ Set.Infinite
  have g : 0 ≤ r := event_nonneg p _
  let d := (ε/4)/(r+1)
  have f : 0 < d := by unfold d;positivity
  have t : 0 < ε/4 := by positivity
  obtain ⟨C,c,k⟩ := agate_square 1 f
  have s : Tendsto (fun j : ℕ => C/(j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨j,⟨a,b⟩,w⟩ := ((k.and (eventually_ge_atTop 1)).and
    (s.eventually (gt_mem_nhds t))).exists
  change C/(j:ℝ) < ε/4 at w
  obtain ⟨A,u⟩ := eventually_atTop.1 (ruby_rate p (lt_min t zero_lt_one))
  refine ⟨2*A+2*2^(24*j)+5*2^(33*j),?_⟩
  intro M v N n l h
  have q : 33*j ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show 2^(33*j) ≤ 2^n by omega)
  have y := u N (by omega) n h
  have z : 5 ≤ cragH j := le_trans (by decide : 5 ≤ 8) (beryl_eight b).le
  have x := a N n M (by omega) (h.trans (Nat.mul_le_mul_right _ z)) q (by omega) l
  rw [pow_one] at x
  have i : min (rubyRate N (RubyMeet N n)) (agateRate N n M) ≤ r+1 :=
    (min_le_left _ _).trans (by
      have := (abs_le.mp (y.trans (min_le_right _ _))).2
      unfold r
      linarith only [this])
  have m : d*(r+1) = ε/4 := div_mul_cancel₀ _ (by positivity)
  have o := x.trans (add_le_add (mul_le_mul_of_nonneg_left i f.le) w.le)
  rw [m,abs_sub_comm] at o
  have u₁ := y.trans (min_le_left _ _)
  exact (abs_sub_le _ (rubyRate N (RubyMeet N n)) _).trans
    (by linarith only [o,u₁,e])

end CollatzConjecture.Ceiling.SharedArrowTransfer

namespace CollatzConjecture.Ceiling.SharedArrowTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival PassageCount UniformPassagePower OrdinarySurvivalLimit SharedArrowThreshold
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}
lemma agate_ratio (u : 0 < M) (N n : ℕ) :
    ((agatePeak N n M:ℝ)/M)^2 ≤ agateRate N n M ∧
    agateRate N n M ≤ (agatePeak N n M:ℝ)/M := by
  obtain ⟨a,b⟩ := agate_bounds N n M
  rw [agateRate,div_pow,sq (M:ℝ)]
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast a) (by positivity)
  have f : (agateSquare N n M:ℝ) ≤ M*(agatePeak N n M:ℝ) := by exact_mod_cast b
  exact (div_le_div_of_nonneg_right f (by positivity : 0 ≤ (M:ℝ)*M)).trans_eq
    (mul_div_mul_left _ _ (by positivity))

end CollatzConjecture.Ceiling.SharedArrowTransfer

namespace CollatzConjecture.Ceiling.SharedArrowTransfer
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival PassageCount UniformPassagePower OrdinarySurvivalLimit SharedArrowThreshold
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

theorem agate_all (h₀ : NoDivergentOrbit) (K : ℕ) :
    ∃ B, ∀ M ≥ B, ∀ N n : ℕ, M < 2*N → 2*N ≤ 5*2^n → K*agatePeak N n M < M := by
    obtain ⟨μ,p⟩ := common_law
    have j := p.infinite_zero.mpr h₀
    let r := 1/((K:ℝ)+1)
    have f : 0 < r := by unfold r;positivity
    obtain ⟨B,q⟩ := agate_limit p (half_pos (sq_pos_of_pos f))
    refine ⟨B+1,?_⟩
    intro M l N n s d
    have h : 0 < M := by omega
    have a := (abs_le.mp (q M (by omega) N n s d)).2
    rw [j,sub_zero] at a
    have u := (agate_ratio h N n).1.trans a
    have v : (agatePeak N n M:ℝ)/M < r := by
      by_contra! h
      have g := pow_le_pow_left₀ f.le h 2
      linarith only [sq_pos_of_pos f,g,u]
    unfold r at v
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at v
    have w : (K:ℝ)*agatePeak N n M < M := by
      linarith only [v,Nat.cast_nonneg (α:=ℝ) (agatePeak N n M)]
    exact_mod_cast w

/-- The testing prefix may be arbitrarily short compared to the interval. -/
theorem agate_test : NoDivergentOrbit ↔
    ∀ K B : ℕ, ∃ M ≥ B, ∃ N n : ℕ, M < 2*N ∧ 2*N ≤ 5*2^n ∧ K*agatePeak N n M < M := by
  constructor
  · intro j K B
    obtain ⟨A,h⟩ := agate_all j K
    let M := A+B+1
    have l : M < 2*M := by unfold M;omega
    have d : 2*M ≤ 5*2^M := by have : M < 2^M := Nat.lt_two_pow_self;omega
    exact ⟨M,by unfold M;omega,M,M,l,d,h M (by unfold M;omega) M M l d⟩
  intro b
  obtain ⟨μ,p⟩ := common_law
  rw [← p.infinite_zero]
  by_contra j
  have v := lt_of_le_of_ne (event_nonneg p Set.Infinite) (Ne.symm j)
  obtain ⟨K,w⟩ := exists_nat_gt (1/(μ Set.Infinite/2))
  have g : 0 < (K:ℝ) := lt_trans (by positivity) w
  rw [div_lt_iff₀ (half_pos v)] at w
  obtain ⟨B,h⟩ := agate_limit p (half_pos v)
  obtain ⟨M,l,N,n,s,d,u⟩ := b K (B+1)
  have z : 0 < M := by omega
  have a := (abs_le.mp (h M (by omega) N n s d)).1
  have f := (agate_ratio z N n).2
  have c : μ Set.Infinite/2 ≤ (agatePeak N n M:ℝ)/M := by linarith only [f,a]
  have y := w.trans_le (mul_le_mul_of_nonneg_left c g.le)
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul] at y
  exact u.not_ge (le_of_lt (by exact_mod_cast y))

end CollatzConjecture.Ceiling.SharedArrowTransfer
