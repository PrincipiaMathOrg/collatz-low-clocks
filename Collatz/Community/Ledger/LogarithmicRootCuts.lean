import Collatz.Community.Ledger.WeightedMergerClocks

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
# A square-root gain on separated pairs touching a rare free class

For Anton Shakov's forward sample and component savings programs.
Combines the first-entry method of RelativeMergerCost with the large
minimum tail in FreeLabelSavings.

Mark any set of class minima at resolution s >= 150*(k+3). Let p be
the fraction of 2^k <= x < 2^(k+1) with x,3x+2 distinct at s and
at least one of the classes marked. Let q be the ordinary fraction
on 1 <= z <= 2^(k+1) whose class at s is marked.

* rowan_transfer. For all large k, sqrt(k) p <= B q + C/k^2.
  All choices may depend on the data. No future merge is required.
* rowan_high. Mark all minima >= 2^(20*j). For 20*j <= s the cost
  p / sqrt(k) is O(1/(k*2^j) + 1/k^3).
* rowan_tail. Put d = 1 + floor(log2(1 + floor(log2 k))) and
  j = d + floor(d/a) + 1, any fixed positive integer a. The cost
  is summable by Cauchy condensation.
* rowan_cutoff. For a = 20 the threshold is at most
  2^41 (1 + floor(log2 k))^21. Larger a lowers the exponent.

This leaves the separated pairs with both minima small.
-/

namespace CollatzConjecture.Ceiling.LogarithmicRootCuts
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RelativeMergerCost WeightedMergerClocks SublinearMergerPowers FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount FreeLabelSavings CommonOrbitTwentieth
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


/-- Distinct free classes with at least one endpoint class stripped
of all its representatives in the given prefix. -/
noncomputable def rowanRows (k s : ℕ) (E : Finset ℕ) :=
  (inputRow k).filter (fun x => cardamomRoot s x ≠ cardamomRoot s (3*x+2) ∧
    (CashewGone s (2^(k+1)) E x ∨ CashewGone s (2^(k+1)) E (3*x+2)))

noncomputable def rowanTimely (k s : ℕ) (E : Finset ℕ) :=
  (rowanRows k s E).filter (fun x => x ∉ cashewLate k ∧ 3*x+2 ∉ cashewLate k)

/-- On timely rows one of the two first entries carries the label. -/
lemma rowan_row {E : Finset ℕ} (a : 150*(k+3) ≤ s) (i : x ∈ rowanTimely k s E) :
    x ∈ broadRows k (k/2) ∧
      (CashewMark k s (2^(k+1)) E x ∨ CashewMark k s (2^(k+1)) E (3*x+2)) := by
  obtain ⟨e,u,v⟩ := mem_filter.mp i
  obtain ⟨p,z,f⟩ := mem_filter.mp e
  obtain ⟨_,b,d⟩ := cashew_box p
  have y := cashew_good b u
  have w := cashew_good d v
  obtain ⟨a₁,t₁⟩ := cashew_launch (N:=2^(k+1)) (E:=E) a (cashew_free a b) y
  obtain ⟨a₂,t₂⟩ := cashew_launch (N:=2^(k+1)) (E:=E) a (cashew_free a d) w
  rw [t₁,t₂]
  refine ⟨mem_filter.mpr ⟨p,y,w,?_⟩,f⟩
  intro r
  exact z (a₁.trans ((congrArg (cardamomRoot s) r).trans a₂.symm))

lemma rowan_rest (k s : ℕ) (E : Finset ℕ) :
    ((rowanRows k s E).card:ℝ) ≤ (rowanTimely k s E).card + 2*(cashewLate k).card := by
  let A := (rowanRows k s E).filter (fun x => 3*x+2 ∈ cashewLate k)
  have f : A.card ≤ (cashewLate k).card :=
    card_le_card_of_injOn (fun x => 3*x+2) (fun _ i => (mem_filter.mp i).2)
      (fun x _ y _ h => by dsimp at h;omega)
  have b : rowanRows k s E ⊆ rowanTimely k s E ∪ cashewLate k ∪ A := by
    intro x h
    by_cases q : x ∈ cashewLate k
    · exact mem_union_left _ (mem_union_right _ q)
    by_cases r : 3*x+2 ∈ cashewLate k
    · exact mem_union_right _ (mem_filter.mpr ⟨h,r⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,q,r⟩))
  have y := (card_le_card b).trans (card_union_le ..)
  have z := card_union_le (rowanTimely k s E) (cashewLate k)
  exact_mod_cast (show (rowanRows k s E).card ≤ (rowanTimely k s E).card +
    2*(cashewLate k).card by omega)

end CollatzConjecture.Ceiling.LogarithmicRootCuts

namespace CollatzConjecture.Ceiling.LogarithmicRootCuts
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RelativeMergerCost WeightedMergerClocks SublinearMergerPowers FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount FreeLabelSavings CommonOrbitTwentieth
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

lemma rowan_split {E : Finset ℕ} (a : 150*(k+3) ≤ s) :
    let S := rowanTimely k s E
    let P := CashewMark k s (2^(k+1)) E
    (S.card:ℝ) ≤ facetCount S 0 0 P + facetCount S 1 2 P := by
  intro S P
  rw [cashew_count,cashew_count,← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) (card_union_le ..)
  intro x i
  simp only [mem_union,mem_filter,i,pow_zero,one_mul,add_zero,pow_one,true_and]
  exact (rowan_row a i).2

lemma rowan_charge :
    ∃ (L : ℕ) (B : ℝ), 0 < B ∧ ∀ k s : ℕ, L ≤ k → 150*(k+3) ≤ s →
      ∀ E, ∀ ρ, facetMean (CashewMark k s (2^(k+1)) E) ρ →
        Real.sqrt k * (rowanTimely k s E).card ≤
          2*(B*2^k*(scale*ρ+1/(k:ℝ)^3)) := by
  obtain ⟨L,D,B,_,t,h⟩ := skerry_select (show 0 < 3 by decide)
  refine ⟨L+D,B,t,?_⟩
  intro k s z a E ρ m
  let S := rowanTimely k s E
  have p : S ⊆ broadRows k (k/2) := fun _ i => (rowan_row a i).1
  have u := p.trans (broad_subset ..)
  have f (x : ℕ) (i : x ∈ S) : ferryApart (2^(k/2)) x := broad_apart (p i)
  have g (b c : ℕ) (v : L*b ≤ k) (e : c < 3^b) :=
    h k _ _ b c (by omega) v le_rfl le_rfl e S u f _ ρ (cashew_stable k s _ E) m
  refine (mul_le_mul_of_nonneg_left (rowan_split a) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_add,two_mul]
  exact add_le_add (g 0 0 (by simp) (by decide)) (g 1 2 (by omega) (by decide))

end CollatzConjecture.Ceiling.LogarithmicRootCuts

namespace CollatzConjecture.Ceiling.LogarithmicRootCuts
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RelativeMergerCost WeightedMergerClocks SublinearMergerPowers FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount FreeLabelSavings CommonOrbitTwentieth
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

theorem rowan_bound :
    ∃ (L : ℕ) (B C : ℝ), 0 < B ∧ 0 < C ∧
      ∀ k s : ℕ, L ≤ k → 150*(k+3) ≤ s →
      ∀ E : Finset ℕ,
        Real.sqrt k * (rowanRows k s E).card ≤ B*E.card + C*2^k/(k:ℝ)^2 := by
  obtain ⟨L,B,b,t⟩ := rowan_charge
  obtain ⟨J,C,c,d⟩ := cashew_flux
  obtain ⟨I,D,y,z⟩ := cashew_late
  refine ⟨L+J+I+1,B,B*(D+C+2)+2*D,b,by positivity,?_⟩
  intro k s e a E
  have p := cashew_stable k s (2^(k+1)) E
  obtain ⟨ρ,m⟩ := facet_mean p
  have w := t k s (by omega) a E ρ m
  have g := (d k (by omega) _ ρ p m).trans
    (add_le_add (cashew_donor s a E) le_rfl)
  exact cashew_scale b c y (by positivity) (by exact_mod_cast (show 1 ≤ k by omega))
    w g (z k (by omega) (by omega)) (rowan_rest k s E)

end CollatzConjecture.Ceiling.LogarithmicRootCuts

namespace CollatzConjecture.Ceiling.LogarithmicRootCuts
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RelativeMergerCost WeightedMergerClocks SublinearMergerPowers FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount FreeLabelSavings CommonOrbitTwentieth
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


/-- Select any family of opening classes by their minima, even after
the full forward sample has been seen. -/
noncomputable def rowanSelect (k s : ℕ) (P : ℕ → Prop) :=
  (inputRow k).filter (fun x => cardamomRoot s x ≠ cardamomRoot s (3*x+2) ∧
    (P (cardamomRoot s x) ∨ P (cardamomRoot s (3*x+2))))

noncomputable def rowanRate (k s : ℕ) (P : ℕ → Prop) :=
  Real.sqrt k * (rowanSelect k s P).card / 2^k

lemma rowan_sub (k s : ℕ) (P : ℕ → Prop) :
    rowanSelect k s P ⊆ rowanRows k s (population (fun x => P (cardamomRoot s x)) (2^(k+1))) := by
  have d {y : ℕ} (a : P (cardamomRoot s y)) :
      CashewGone s (2^(k+1)) (population (fun x => P (cardamomRoot s x)) (2^(k+1))) y :=
    fun x i l => crest_pop.mpr ⟨i,l.symm ▸ a⟩
  intro x h
  obtain ⟨i,j,r⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨i,j,r.imp d d⟩

theorem rowan_transfer :
    ∃ (L : ℕ) (B C : ℝ), 0 < B ∧ 0 < C ∧
      ∀ k s : ℕ, L ≤ k → 150*(k+3) ≤ s → ∀ P : ℕ → Prop,
      rowanRate k s P ≤
        B * positiveStartsFraction (fun x => P (cardamomRoot s x)) (2^(k+1)) + C/(k:ℝ)^2 := by
  obtain ⟨L,B,C,b,c,t⟩ := rowan_bound
  refine ⟨L,2*B,C,by positivity,c,?_⟩
  intro k s e a P
  let E := population (fun x => P (cardamomRoot s x)) (2^(k+1))
  have g := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (rowan_sub k s P)))
    (Real.sqrt_nonneg (k:ℝ))).trans (t k s e a E)
  refine (div_le_div_of_nonneg_right g (by positivity : 0 ≤ (2:ℝ)^k)).trans_eq ?_
  rw [← population_rate,Nat.cast_pow,Nat.cast_ofNat,pow_succ (2:ℝ),add_div,div_right_comm,
    mul_div_cancel_right₀ _ (by positivity)]
  dsimp only [E]
  congr 1
  field_simp

end CollatzConjecture.Ceiling.LogarithmicRootCuts

namespace CollatzConjecture.Ceiling.LogarithmicRootCuts
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RelativeMergerCost WeightedMergerClocks SublinearMergerPowers FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount FreeLabelSavings CommonOrbitTwentieth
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


noncomputable def rowanHigh (k s j : ℕ) :=
  rowanSelect k s (fun a => cragH j ≤ a)

noncomputable def rowanLoss (k s j : ℕ) :=
  ((rowanHigh k s j).card:ℝ)/(2^k * Real.sqrt k)

theorem rowan_high :
    ∃ (L : ℕ) (B C : ℝ), 0 < B ∧ 0 < C ∧
      ∀ k s j : ℕ, L ≤ k → 150*(k+3) ≤ s → 20*j ≤ s →
      rowanLoss k s j ≤ B * (1/((k:ℝ)*2^j)) + C*(1/(k:ℝ)^3) := by
  obtain ⟨L,B,C,b,c,t⟩ := rowan_transfer
  obtain ⟨D,d,q⟩ := sesame_tail
  refine ⟨L+1,B*D,C,by positivity,c,?_⟩
  intro k s j e h a
  have y : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have f := (t k s (by omega) h (fun a => cragH j ≤ a)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (q j s (2^(k+1)) a
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))) b.le) le_rfl)
  rw [rowanLoss,hawthorn_norm]
  refine (div_le_div_of_nonneg_right f y.le).trans_eq ?_
  field_simp


theorem rowan_summable {s j : ℕ → ℕ}
    (h : ∀ᶠ k in atTop, 150*(k+3) ≤ s k ∧ 20*j k ≤ s k)
    (a : Summable fun k : ℕ => 1/((k:ℝ)*2^(j k))) :
    Summable fun k => rowanLoss k (s k) (j k) := by
  obtain ⟨L,B,C,_,_,t⟩ := rowan_high
  have g := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)
  refine Summable.of_norm_bounded_eventually ((a.mul_left B).add (g.mul_left C)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h,eventually_ge_atTop L] with k v e
  rw [Real.norm_of_nonneg (by unfold rowanLoss;positivity)]
  exact t k _ _ e v.1 v.2

end CollatzConjecture.Ceiling.LogarithmicRootCuts

namespace CollatzConjecture.Ceiling.LogarithmicRootCuts
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RelativeMergerCost WeightedMergerClocks SublinearMergerPowers FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount FreeLabelSavings CommonOrbitTwentieth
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


def rowanBand (i : ℕ) := Nat.log 2 (i+1) + 1
def rowanLevel (a k : ℕ) :=
  let d := rowanBand (Nat.log 2 k)
  d + d/a + 1

lemma rowan_mono (a : ℕ) : Monotone (rowanLevel a) := by
  intro k l e
  have q : rowanBand (Nat.log 2 k) ≤ rowanBand (Nat.log 2 l) :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.succ_le_succ (Nat.log_mono_right e)))
  exact Nat.succ_le_succ (Nat.add_le_add q (Nat.div_le_div_right q))

lemma rowan_level (a k : ℕ) : 20 * rowanLevel a k ≤ 150*(k+3) := by
  have h := Nat.log_le_self 2 k
  have v := Nat.log_le_self 2 (Nat.log 2 k+1)
  have f := Nat.div_le_self (Nat.log 2 (Nat.log 2 k + 1) + 1) a
  simp only [rowanLevel,rowanBand]
  omega

lemma rowan_power (i : ℕ) (u : 0 < a) :
    ((i:ℝ)+1)^(1+1/(a:ℝ)) ≤ (2:ℝ)^(rowanLevel a (2^i)) := by
  let d := rowanBand i
  have f : (i:ℝ)+1 ≤ (2:ℝ)^d := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (i+1)).le
  have g : (d:ℝ)/(a:ℝ) ≤ (d/a:ℕ)+1 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (Nat.lt_mul_div_succ d u).le.trans_eq (Nat.mul_comm ..)
  refine (Real.rpow_le_rpow (by positivity) f (by positivity : 0 ≤ 1+1/(a:ℝ))).trans ?_
  rw [← Real.rpow_natCast_mul (by norm_num),← Real.rpow_natCast (2:ℝ) (rowanLevel ..)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  simp only [rowanLevel,Nat.log_pow (by decide : 1 < 2),Nat.cast_add,Nat.cast_one]
  rw [mul_add,mul_one,mul_one_div]
  dsimp only [d] at *
  linarith only [g]

end CollatzConjecture.Ceiling.LogarithmicRootCuts

namespace CollatzConjecture.Ceiling.LogarithmicRootCuts
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RelativeMergerCost WeightedMergerClocks SublinearMergerPowers FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount FreeLabelSavings CommonOrbitTwentieth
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


lemma rowan_condense (u : 0 < a) :
    Summable fun k : ℕ => 1 / ((k:ℝ) * 2^(rowanLevel a k)) := by
  apply (summable_condensed_iff_of_nonneg (fun _ => by positivity) ?_).mp
  · have g := Real.summable_one_div_nat_rpow.mpr (lt_add_of_pos_right 1 (by positivity : 0 < 1/(a:ℝ)))
    have y := g.comp_injective (fun i j (e : i+1 = j+1) => by omega)
    refine y.of_nonneg_of_le (fun i => by positivity) ?_
    intro i
    dsimp
    rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,← mul_div_assoc,
      mul_div_mul_left _ _ (by positivity : (2:ℝ)^i ≠ 0)]
    exact one_div_le_one_div_of_le (by positivity) (rowan_power i u)
  intro k l e f
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul (Nat.cast_le.mpr f)
    (pow_le_pow_right₀ (by norm_num) (rowan_mono a f)) (by positivity) (by positivity)

theorem rowan_tail {s : ℕ → ℕ} (u : 0 < a)
    (h : ∀ᶠ k in atTop, 150*(k+3) ≤ s k) :
    Summable fun k => rowanLoss k (s k) (rowanLevel a k) :=
  rowan_summable (h.mono fun _ e => ⟨e,(rowan_level ..).trans e⟩) (rowan_condense u)

end CollatzConjecture.Ceiling.LogarithmicRootCuts

namespace CollatzConjecture.Ceiling.LogarithmicRootCuts
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RelativeMergerCost WeightedMergerClocks SublinearMergerPowers FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount FreeLabelSavings CommonOrbitTwentieth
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


/-- A natural-number bound for a convenient instance of the threshold.
Here k is already a binary logarithm of the starting scale. -/
theorem rowan_cutoff (k : ℕ) :
    cragH (rowanLevel 20 k) ≤ 2^41 * (Nat.log 2 k+1)^21 := by
  let d := rowanBand (Nat.log 2 k)
  have f : 2^d ≤ 2*(Nat.log 2 k+1) := by
    dsimp only [d,rowanBand]
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have g : 20 * rowanLevel 20 k ≤ 20+d*21 := by
    change 20 * (d+d/20+1) ≤ 20+d*21
    omega
  calc
    _ ≤ 2^(20+d*21) := Nat.pow_le_pow_right (by decide) g
    _ = 2^20*(2^d)^21 := by rw [pow_add,pow_mul]
    _ ≤ 2^20*(2*(Nat.log 2 k+1))^21 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f 21)
    _ = _ := by rw [mul_pow,← mul_assoc,← pow_add]

lemma rowan_older (k j : ℕ) (u : s ≤ t) : rowanHigh k t j ⊆ rowanHigh k s j := by
  intro x h
  simp only [rowanHigh,rowanSelect,mem_filter] at h ⊢
  obtain ⟨i,p,q⟩ := h
  exact ⟨i,mt (endive_older u) p,
    q.imp (fun b => b.trans (linden_mono u _)) (fun b => b.trans (linden_mono u _))⟩

end CollatzConjecture.Ceiling.LogarithmicRootCuts
