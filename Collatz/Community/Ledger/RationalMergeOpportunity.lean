import Collatz.Community.Ledger.SublinearMergerPowers
import Collatz.Community.Ledger.FeeAgreementBounds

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
# A finite rational opportunity test for the two open steps

Continue Anton Shakov's component savings program (n-9dee0c0f3f).
Use SublinearMergerPowers and FeeAgreementBounds.

In each finite block choose a sample below the opening ceiling.
Let x be the least fraction whose deletion makes the opening and
closing partitions agree on all remaining pairs. Choose a positive
integer h and give the block credit h * min(x,1/h^21).

* mulberry_le and mulberry_scale. Optimizing over h measures the
  20/21 power of x within a factor two, using only rational credit.
* mulberry_pay. All the credit from any finite sequence of disjoint
  blocks starting after k is bounded by the remaining tail sum of
  the 20/21 powers of the one-step deletion prices.
* mulberry_hits. For a common H, count blocks with x at least
  H^(-21), and divide by H^20. The same bound applies.
* mulberry_test and mulberry_supply. At arbitrarily late openings
  it suffices to have a small fee or a fixed positive total at
  the requested tolerance. The arithmetic existence statement
  remains open.
-/

namespace CollatzConjecture.Ceiling.RationalMergeOpportunity
open Finset Filter Topology InvariantDensity TaoDensity SublinearMergerPowers FreeDeletionReserve LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge FeeAgreementBounds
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

/-- Rational credit for a rational deletion fraction. The integer
multiplier can be chosen separately on each resolution block. -/
noncomputable def mulberryCredit (h : ℕ) (x : ℝ) :=
  h*min x (1/(h:ℝ)^21)

lemma mulberry_le {x : ℝ} (a : 0 ≤ x) (h : ℕ) :
    mulberryCredit h x ≤ x^(20/21:ℝ) := by
  let t := min x (1/(h:ℝ)^21)
  have f : 0 ≤ t := le_min a (by positivity)
  have e : (h:ℝ)^21*t ≤ 1 := by
    rcases Nat.eq_zero_or_pos h with rfl|u
    · simp
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  apply (pow_le_pow_iff_left₀ (show 0 ≤ (h:ℝ)*t by positivity)
    (Real.rpow_nonneg a (20/21)) (by decide : (21:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast a,show (20/21:ℝ)*(↑(21:ℕ))=↑(20:ℕ) by norm_num,
    Real.rpow_natCast,mul_pow]
  calc
    _ = ((h:ℝ)^21*t)*t^20 := by ring
    _ ≤ 1*x^20 := mul_le_mul e (pow_le_pow_left₀ f (min_le_left ..) 20) (by positivity)
      zero_le_one
    _ = _ := one_mul _

lemma mulberry_scale {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) :
    ∃ h ≥ 1, x^(20/21:ℝ) ≤ 2*mulberryCredit h x := by
  rcases a.eq_or_lt with a|a
  · subst x
    exact ⟨1,le_rfl,by norm_num [mulberryCredit,Real.zero_rpow]⟩
  let y := (x^(1/21:ℝ))⁻¹
  have t : 1 ≤ y := by
    unfold y
    rw [one_le_inv₀ (by positivity)]
    simpa using Real.rpow_le_rpow a.le b (by norm_num : (0:ℝ) ≤ 1/21)
  let h := ⌊y⌋₊
  have u : (h:ℝ) ≤ y := Nat.floor_le (by linarith)
  have l : 1 ≤ h := Nat.le_floor (by simpa using t)
  have e : y ≤ 2*h := by
    have q : y < (h:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [show (1:ℝ) ≤ h by exact_mod_cast l]
  have z : y^21 = x⁻¹ := by
    unfold y
    rw [inv_pow,← Real.rpow_mul_natCast a.le]
    norm_num
  have g : x ≤ 1/(h:ℝ)^21 := by
    have v := pow_le_pow_left₀ (by positivity) u 21
    rw [z,← one_div,le_div_iff₀ a,mul_comm] at v
    exact (le_div_iff₀ (by positivity)).mpr v
  refine ⟨h,l,?_⟩
  rw [mulberryCredit,min_eq_left g,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e a.le)
  unfold y
  exact le_of_eq (by
    rw [← Real.rpow_neg a.le,show (20/21:ℝ) = -(1/21)+1 by norm_num,
      Real.rpow_add a,Real.rpow_one])

end CollatzConjecture.Ceiling.RationalMergeOpportunity

namespace CollatzConjecture.Ceiling.RationalMergeOpportunity
open Finset Filter Topology InvariantDensity TaoDensity SublinearMergerPowers FreeDeletionReserve LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge FeeAgreementBounds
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

noncomputable def mulberrySpent := salsifySpent (20/21)

noncomputable def mulberryLimit := ∑' i, (endivePrice i)^(20/21:ℝ)

lemma mulberry_le_limit (k : ℕ) : mulberrySpent k ≤ mulberryLimit :=
  (salsify_power (by norm_num : (19/20:ℝ)<20/21)).sum_le_tsum (range k)
    (fun i _ => Real.rpow_nonneg (endive_pos i) _)

lemma mulberry_limit : Tendsto mulberrySpent atTop (𝓝 mulberryLimit) :=
  (salsify_power (by norm_num : (19/20:ℝ)<20/21)).hasSum.tendsto_sum_nat

lemma mulberry_mono (h : k ≤ j) : mulberrySpent k ≤ mulberrySpent j :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => Real.rpow_nonneg (endive_pos i) _)

noncomputable def mulberryPay (u v w : ℕ → ℕ) (n : ℕ) :=
  ∑ i ∈ range n, mulberryCredit (w i) (endiveRatio (u i) (u (i+1)) (v i))

/-- This pays for every finite sequence, with no bound on its
length, block widths, multipliers or number of different samples. -/
theorem mulberry_pay (u v w : ℕ → ℕ) (n : ℕ) (b : k ≤ u 0)
    (h : ∀ i < n, u i ≤ u (i+1) ∧ v i < 2^u i) :
    mulberryPay u v w n ≤ mulberryLimit - mulberrySpent k := by
  calc
    _ ≤ ∑ i ∈ range n, (mulberrySpent (u (i+1)) - mulberrySpent (u i)) := by
      apply sum_le_sum
      intro i e
      obtain ⟨l,s⟩ := h i (mem_range.mp e)
      have p : 0 ≤ endiveRatio (u i) (u (i+1)) (v i) := by unfold endiveRatio;positivity
      refine (mulberry_le p _).trans ?_
      exact (Real.rpow_le_rpow p (endive_block l s) (by norm_num : (0:ℝ) ≤ 20/21)).trans
        (salsify_block (by norm_num) (by norm_num) l)
    _ = mulberrySpent (u n) - mulberrySpent (u 0) := sum_range_sub _ _
    _ ≤ _ := sub_le_sub (mulberry_le_limit _) (mulberry_mono b)

end CollatzConjecture.Ceiling.RationalMergeOpportunity

namespace CollatzConjecture.Ceiling.RationalMergeOpportunity
open Finset Filter Topology InvariantDensity TaoDensity SublinearMergerPowers FreeDeletionReserve LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge FeeAgreementBounds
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

/-- A finite rational alternative at arbitrarily late openings.
Both the number of blocks and the multipliers can depend on the
opening. A fixed positive total is required at each tolerance. -/
def MulberryOpportunity :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, ∃ k ≥ K,
    cardamomC k k ≤ ε ∨ ∃ (u v w : ℕ → ℕ) (n : ℕ), k ≤ u 0 ∧
      (∀ i < n, u i ≤ u (i+1) ∧ v i < 2^u i) ∧ c ≤ mulberryPay u v w n

theorem mulberry_vanish : MulberryOpportunity ↔ caperLimit = 0 := by
  constructor
  · intro test
    by_contra e
    have q := lt_of_le_of_ne caper_positive (Ne.symm e)
    obtain ⟨c,h,t⟩ := test (caperLimit/2) (half_pos q)
    have m := mulberry_limit.eventually
      (lt_mem_nhds (show mulberryLimit-c < mulberryLimit by linarith))
    obtain ⟨K,s⟩ := eventually_atTop.mp
      ((caper_diagonal.eventually (lt_mem_nhds (half_lt_self q))).and m)
    obtain ⟨k,a,g⟩ := t K
    obtain ⟨l,r⟩ := s k a
    obtain ⟨u,v,w,n,b,z,f⟩ := g.resolve_left l.not_ge
    have d := f.trans (mulberry_pay u v w n b z)
    linarith
  intro t ε e
  refine ⟨1,by norm_num,?_⟩
  intro K
  have v := caper_diagonal
  rw [t] at v
  obtain ⟨k,h,l⟩ := ((eventually_ge_atTop K).and (v.eventually (gt_mem_nhds e))).exists
  exact ⟨k,h,Or.inl l.le⟩

theorem mulberry_test : MulberryOpportunity ↔
    ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  rw [mulberry_vanish,← chicory_test]
  exact ⟨fun h => h ▸ caper_diagonal,fun h => tendsto_nhds_unique caper_diagonal h⟩

end CollatzConjecture.Ceiling.RationalMergeOpportunity

namespace CollatzConjecture.Ceiling.RationalMergeOpportunity
open Finset Filter Topology InvariantDensity TaoDensity SublinearMergerPowers FreeDeletionReserve LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge FeeAgreementBounds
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

/-- An arithmetic hit, entirely in integers. Empty samples earn
nothing. Every selected block may use its own test prefix. -/
def MulberryHit (h k j N : ℕ) :=
  0 < N ∧ N ≤ h^21 * endiveMin k j N

lemma mulberry_hit (p : 0 < H) (t : MulberryHit H k j N) :
    1/(H:ℝ)^20 ≤ mulberryCredit H (endiveRatio k j N) := by
  obtain ⟨a,b⟩ := t
  have g : 1/(H:ℝ)^21 ≤ endiveRatio k j N := by
    rw [endiveRatio,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast b
  rw [mulberryCredit,min_eq_right g]
  field_simp
  exact le_rfl

/-- The bound is uniform over the chosen multiplier, list length
and block widths. -/
theorem mulberry_hits (u v : ℕ → ℕ) (n : ℕ) (b : k ≤ u 0)
    (h : ∀ i < n, u i ≤ u (i+1) ∧ v i < 2^u i) (p : 0 < H) :
    (((range n).filter (fun i => MulberryHit H (u i) (u (i+1)) (v i))).card:ℝ) /
       (H:ℝ)^20 ≤ mulberryLimit - mulberrySpent k := by
  let P (i : ℕ) := MulberryHit H (u i) (u (i+1)) (v i)
  let A := (range n).filter P
  refine le_trans ?_ (mulberry_pay u v (fun _ => H) n b h)
  let f (i : ℕ) := mulberryCredit H (endiveRatio (u i) (u (i+1)) (v i))
  have g (i) : 0 ≤ f i := by unfold f mulberryCredit endiveRatio;positivity
  calc
    _ = ∑ _i ∈ A, 1/(H:ℝ)^20 := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ ∑ i ∈ A, f i := sum_le_sum (fun _ e => mulberry_hit p (mem_filter.mp e).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i _ _ => g i)

def MulberrySupply :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, ∃ k ≥ K,
    cardamomC k k ≤ ε ∨ ∃ (u v : ℕ → ℕ) (n H : ℕ), k ≤ u 0 ∧
      (∀ i < n, u i ≤ u (i+1) ∧ v i < 2^u i) ∧ 0 < H ∧
      c * (H:ℝ)^20 ≤ ((range n).filter (fun i => MulberryHit H (u i) (u (i+1)) (v i))).card

theorem mulberry_supply : MulberrySupply ↔
    ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  rw [← chicory_test]
  constructor
  · intro test
    have e : caperLimit = 0 := by
      by_contra f
      have q := lt_of_le_of_ne caper_positive (Ne.symm f)
      obtain ⟨c,h,t⟩ := test (caperLimit/2) (half_pos q)
      have m := mulberry_limit.eventually
        (lt_mem_nhds (show mulberryLimit-c < mulberryLimit by linarith))
      obtain ⟨K,s⟩ := eventually_atTop.mp
        ((caper_diagonal.eventually (lt_mem_nhds (half_lt_self q))).and m)
      obtain ⟨k,a,g⟩ := t K
      obtain ⟨l,r⟩ := s k a
      obtain ⟨u,v,n,H,b,z,y,w⟩ := g.resolve_left l.not_ge
      have d := ((le_div_iff₀ (by positivity : 0 < (H:ℝ)^20)).mpr w).trans
        (mulberry_hits u v n b z y)
      linarith
    exact e ▸ caper_diagonal
  intro t ε e
  refine ⟨1,by norm_num,?_⟩
  intro K
  obtain ⟨k,h,l⟩ := ((eventually_ge_atTop K).and (t.eventually (gt_mem_nhds e))).exists
  exact ⟨k,h,Or.inl l.le⟩

end CollatzConjecture.Ceiling.RationalMergeOpportunity
