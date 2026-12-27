import Collatz.Community.Ledger.UnweightedSurvivalTransfer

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
# Exact upper comparison for every nonnegative first-entry test

For the selected upper in Matthew Hart's reply to the ordinary
survival transfer (#general 0b4a436e962942bf847ea368876f03c4).
Uses Anton Shakov's landing floor n-e2e992da0f, Eric Hou's
progression and slow-site arguments, Sven Ullrich n-ec5c699490,
and the density and trit modules by jtsonis based on work by
Lech Mazur.

Let pi_R be the ordinary first-entry law at or below R. Take
any subset S of the k-bit octave on which the first values of
x,3x+2 strictly below K differ, and Q=2^k/sqrt(k).

* quay_cell. Each r in (R/2,R] prime to 3 has pi_R(r) >= c/R.
* quay_selected_cell. For fixed positive a and R <= k^a, every
  such first-entry value gets at most C_a Q pi_R(r) rows on either
  arm or a permitted affine arm. The arithmetic lower floor
  absorbs the entire additive error.
* quay_weight. On 3x+2 all positive entries are of that form.
  This bounds any nonnegative test with value 0 on blanks, with
  the same constant. No size, regularity, or time restriction.
* quay_layer and quay_stop. At R=k^100 each actual surviving
  layer j costs at most C Q times the probability of survival
  through 64j+63 under pi_R, and at most C' Q D_n when the
  indicated observation time fits.
* quay_score. For the actual signed selected upper the cumulative
  deficit at 4 suffices even for arbitrary M, without M/k loss.

Here K and R+1 are at most 2^(k/2). This proves the selected
upper up to the ordinary first-entry law, with no assertion on a
reverse comparison after arbitrary further selection, nor on
ordinary survival at large times.
-/

namespace CollatzConjecture.Ceiling.SelectedEntryDomination
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast UniformPassagePower RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour PrefixScoreComparison UnweightedSurvivalTransfer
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

/-- A unit in the upper half has a unit odd preimage within a bounded
multiple of the threshold. Only the choice of exponent uses mod 9. -/
lemma quay_unit (p : ¬3 ∣ r) :
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ 5 ∧ (2*2^d*r % 9 = 4 ∨ 2*2^d*r % 9 = 7) := by
  have t : r%9 = 1 ∨ r%9 = 2 ∨ r%9 = 4 ∨ r%9 = 5 ∨ r%9 = 7 ∨ r%9 = 8 := by omega
  rcases t with h|h|h|h|h|h
  · exact ⟨3,by decide,by decide,by omega⟩
  · exact ⟨2,by decide,by decide,by omega⟩
  · exact ⟨5,by decide,by decide,by omega⟩
  · exact ⟨2,by decide,by decide,by omega⟩
  · exact ⟨3,by decide,by decide,by omega⟩
  · exact ⟨4,by decide,by decide,by omega⟩

lemma quay_lift (p : ¬3 ∣ r) (q : R < 2*r) (u : r ≤ R) :
    ∃ x d : ℕ, R < x ∧ x ≤ 22*R ∧ Odd x ∧ ¬3 ∣ x ∧ T x = 2^d*r := by
  obtain ⟨d,l,v,w⟩ := quay_unit p
  let y := 2^d*r
  have a : 4*r ≤ y := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) l)
  have b : y ≤ 32*r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) v)
  simp only [mul_assoc] at w
  change 2*y%9=4 ∨ 2*y%9=7 at w
  let x := (2*y-1)/3
  have h : 3*x+1 = 2*y := by unfold x;omega
  have o : Odd x := ⟨x/2,by omega⟩
  refine ⟨x,d,by omega,by omega,o,by omega,?_⟩
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ((T_odd o).trans h)

end CollatzConjecture.Ceiling.SelectedEntryDomination

namespace CollatzConjecture.Ceiling.SelectedEntryDomination
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast UniformPassagePower RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour PrefixScoreComparison UnweightedSurvivalTransfer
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

open MovingLanding (entry immediate middle entry_above entry_le entry_at EntryLaw entry_positive entryCell entry_totals has_entry_law)

lemma quay_doubles (h : facetStable (R+1) P) (p : P r) (g : R < 2*r) (d : ℕ) :
    P (2^d*r) := by
  induction d with
  | zero => simpa
  | succ d ih =>
    rw [pow_succ',mul_assoc]
    have v : r ≤ 2^d*r := Nat.le_mul_of_pos_left _ (by positivity)
    rw [← h _ (by omega : R+1 ≤ 2*(2^d*r)),T_even]
    exact ih

theorem quay_floor :
    ∃ B : ℝ, 0 < B ∧ ∀ R r : ℕ, R < 2*r → r ≤ R → ¬3 ∣ r →
    ∀ P d, facetStable (R+1) P → facetMean P d → P r → 1 ≤ B*R*d := by
  obtain ⟨A,h,f⟩ := above_members_bound
  refine ⟨A*22,by positivity,?_⟩
  intro R r q u p F d v m g
  obtain ⟨x,i,t,l,o,e,z⟩ := quay_lift p q u
  have b : F x := (v x t).mp (z.symm ▸ quay_doubles v g q i)
  have w : x ∈ eligibleMembers (AbovePart (R+1) F) (22*R) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,l⟩,⟨t,b⟩,o,e⟩
  have a : (1:ℝ) ≤ ((eligibleMembers (AbovePart (R+1) F) (22*R)).card:ℝ) :=
    by exact_mod_cast (show 1 ≤ _ from card_pos.mpr ⟨x,w⟩)
  have b' := a.trans (f _ _ v _ m _)
  push_cast at b'
  linarith only [b']

theorem quay_cell :
    ∃ B : ℝ, 0 < B ∧ ∀ π, EntryLaw π → ∀ R r, R < 2*r → r ≤ R → ¬3 ∣ r →
      1 ≤ B*R*π R r := by
  obtain ⟨A,h,f⟩ := quay_floor
  refine ⟨A,h,?_⟩
  intro π p R r q u e
  exact f R r q u e (fun x => entry R x = r) _ (fun x h => by dsimp only;rw [entry_above h])
    (p R r) (immediate u)

end CollatzConjecture.Ceiling.SelectedEntryDomination

namespace CollatzConjecture.Ceiling.SelectedEntryDomination
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast UniformPassagePower RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour PrefixScoreComparison UnweightedSurvivalTransfer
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

open MovingLanding (entry immediate middle entry_above entry_le entry_at EntryLaw entry_positive entryCell entry_totals has_entry_law)

/-- Count a mark at any height up to k^a with no additive term if the
test meets the unit part of the upper half of the threshold. -/
theorem quay_select (v : 0 < a) :
    ∃ (L D : ℕ) (C : ℝ), 0 < L ∧ 0 < C ∧
    ∀ k R K p c : ℕ, D ≤ k → L*p ≤ k → R ≤ k^a → R+1 ≤ 2^(k/2) →
    K ≤ 2^(k/2) → c < 3^p → ∀ S, S ⊆ Ico (2^k) (2*2^k) →
    (∀ x ∈ S, ferryApart K x) → ∀ P d, facetStable (R+1) P → facetMean P d →
    (∃ r, R < 2*r ∧ r ≤ R ∧ ¬3 ∣ r ∧ P r) →
      Real.sqrt k * facetCount S p c P ≤ C*2^k*d := by
  obtain ⟨L,D,B,l,b,g⟩ := skerry_select v
  obtain ⟨A,h,f⟩ := quay_floor
  have t := scale_pos
  refine ⟨L,D+1,B*(scale+A),l,by positivity,?_⟩
  intro k R K p c u i r z w l₁ S s e F d q m y
  obtain ⟨x,a₀,a₁,a₂,a₃⟩ := y
  have e₁ := f R x a₀ a₁ a₂ _ _ q m a₃
  have e₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr r) h.le) m.nn
  push_cast at e₂
  have e₃ : 1/(k:ℝ)^a ≤ A*d := by
    have : 0 < k := by omega
    rw [div_le_iff₀ (by positivity)]
    exact e₁.trans (e₂.trans_eq (by ring))
  refine (g k _ K p c (by omega) i z w l₁ S s e F d q m).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add_right e₃ (scale*d))
    (show (0:ℝ) ≤ B*2^k by positivity)).trans_eq (by ring)

end CollatzConjecture.Ceiling.SelectedEntryDomination

namespace CollatzConjecture.Ceiling.SelectedEntryDomination
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast UniformPassagePower RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour PrefixScoreComparison UnweightedSurvivalTransfer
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

open MovingLanding (entry immediate middle entry_above entry_le entry_at EntryLaw entry_positive entryCell entry_totals has_entry_law)

theorem quay_selected_cell (v : 0 < a) :
    ∃ (L D : ℕ) (C : ℝ), 0 < L ∧ 0 < C ∧
    ∀ k R K p c : ℕ, D ≤ k → L*p ≤ k → R ≤ k^a → R+1 ≤ 2^(k/2) →
    K ≤ 2^(k/2) → c < 3^p → ∀ S, S ⊆ Ico (2^k) (2*2^k) →
    (∀ x ∈ S, ferryApart K x) → ∀ π, EntryLaw π → ∀ r, R < 2*r → r ≤ R → ¬3 ∣ r →
      Real.sqrt k * ((S.filter (fun x => entry R (ferryArm p c x) = r)).card:ℝ)
        ≤ C*2^k*π R r := by
  obtain ⟨L,D,C,l,b,g⟩ := quay_select v
  refine ⟨L,D,C,l,b,?_⟩
  intro k R K p c d i h q e w S s t π f r a u j
  have v₁ : facetStable (R+1) (fun x => entry R x = r) :=
    fun x z => by dsimp only;rw [entry_above z]
  have z := g k R K p c d i h q e w S s t _ _ v₁ (f R r) ⟨r,a,u,j,immediate u⟩
  rw [← sum_boole]
  refine le_trans (le_of_eq ?_) z
  apply congrArg ((Real.sqrt k)*·)
  unfold facetCount
  exact sum_congr rfl fun x _ => by unfold MovingLanding.flag;split_ifs <;>rfl

lemma quay_iterate (h : ¬3 ∣ x) (t : ℕ) : ¬3 ∣ T^[t] x := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases Nat.even_or_odd (T^[t] x) with ⟨s,w⟩|o
    · rw [← two_mul] at w
      rw [w,T_even]
      omega
    have := T_odd o
    omega

lemma quay_entry (h : R < 3*x+2) (p : 0 < entry R (3*x+2)) :
    R < 2*entry R (3*x+2) ∧ entry R (3*x+2) ≤ R ∧ ¬3 ∣ entry R (3*x+2) := by
  refine ⟨middle h p,entry_le ..,?_⟩
  by_cases g : ∃ t, T^[t] (3*x+2) ≤ R
  · rw [entry,dite_eq_left g]
    exact quay_iterate (by omega) _
  rw [entry,dite_eq_right g] at p
  omega

end CollatzConjecture.Ceiling.SelectedEntryDomination

namespace CollatzConjecture.Ceiling.SelectedEntryDomination
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast UniformPassagePower RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour PrefixScoreComparison UnweightedSurvivalTransfer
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

open MovingLanding (entry immediate middle entry_above entry_le entry_at EntryLaw entry_positive entryCell entry_totals has_entry_law)

theorem quay_positive (v : 0 < a) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ k R K : ℕ, D ≤ k → R ≤ k^a → R+1 ≤ 2^(k/2) →
    K ≤ 2^(k/2) → ∀ S, S ⊆ Ico (2^k) (2*2^k) →
    (∀ x ∈ S, ferryApart K x) → ∀ π, EntryLaw π → ∀ r, 0 < r →
      Real.sqrt k * ((S.filter (fun x => entry R (3*x+2) = r)).card:ℝ)
        ≤ C*2^k*π R r := by
  obtain ⟨L,D,C,l,b,g⟩ := quay_selected_cell v
  refine ⟨D+L,C,b,?_⟩
  intro k R K d h q e S s t π f r u
  rcases (S.filter (fun x => entry R (3*x+2) = r)).eq_empty_or_nonempty with z|z
  · rw [z,card_empty,Nat.cast_zero,mul_zero]
    exact mul_nonneg (by positivity) (entry_positive f _ _)
  obtain ⟨x,m⟩ := z
  obtain ⟨j,w⟩ := mem_filter.mp m
  have a₀ := q.trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.div_le_self _ _)).trans (mem_Ico.mp (s j)).1)
  have a₁ := quay_entry (by omega : R < 3*x+2) (u.trans_eq w.symm)
  rw [w] at a₁
  have y := g k R K 1 2 (by omega) (by omega) h q e (by decide) S s t π f r a₁.1 a₁.2.1 a₁.2.2
  simpa only [ferryArm,pow_one] using y

end CollatzConjecture.Ceiling.SelectedEntryDomination

namespace CollatzConjecture.Ceiling.SelectedEntryDomination
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast UniformPassagePower RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour PrefixScoreComparison UnweightedSurvivalTransfer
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

open MovingLanding (entry immediate middle entry_above entry_le entry_at EntryLaw entry_positive entryCell entry_totals has_entry_law)

/-- All positive landing weights simultaneously. No additive allowance
or restriction on the size of the weights. Blank entries weigh zero. -/
theorem quay_weight (v : 0 < a) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ k R K : ℕ, D ≤ k → R ≤ k^a → R+1 ≤ 2^(k/2) →
    K ≤ 2^(k/2) → ∀ S, S ⊆ Ico (2^k) (2*2^k) →
    (∀ x ∈ S, ferryApart K x) → ∀ π, EntryLaw π → ∀ w : ℕ → ℝ,
      w 0 = 0 → (∀ r, 0 ≤ w r) →
      Real.sqrt k * (∑ x ∈ S, w (entry R (3*x+2)))
        ≤ C*2^k*∑ r ∈ range (R+1), w r * π R r := by
  obtain ⟨D,C,b,g⟩ := quay_positive v
  refine ⟨D,C,b,?_⟩
  intro k R K d h q e S s t π f w z n
  let F (x : ℕ) := entry R (3*x+2)
  have he : ∀ x ∈ S, F x ∈ range (R+1) :=
    fun x _ => mem_range.mpr (Nat.lt_succ_of_le (entry_le ..))
  rw [← sum_fiberwise_of_maps_to he (fun x => w (F x)),mul_sum,mul_sum]
  apply sum_le_sum
  intro r _
  have j : ∑ x ∈ S.filter (fun x => F x = r), w (F x) =
      ((S.filter (fun x => F x = r)).card:ℝ)*w r := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun x u => congrArg w (mem_filter.mp u).2
  rw [j]
  rcases Nat.eq_zero_or_pos r with a|a
  · rw [a,z,mul_zero,mul_zero,zero_mul,mul_zero]
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (g k R K d h q e S s t π f r a)
    (n r)).trans_eq (by ring)

end CollatzConjecture.Ceiling.SelectedEntryDomination

namespace CollatzConjecture.Ceiling.SelectedEntryDomination
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast UniformPassagePower RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour PrefixScoreComparison UnweightedSurvivalTransfer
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

open MovingLanding (entry immediate middle entry_above entry_le entry_at EntryLaw entry_positive entryCell entry_totals has_entry_law)

lemma quay_restart (r : k^100+1 ≤ 2^U)
    (j : t < 64*blockNumber k U M x) : BankSafe t (entry (k^100) x) := by
  let v := launch k U x
  let y := restartAt k M v
  dsimp only [blockNumber] at j
  split at j
  · rename_i h
    have q : DropsBelow (2^U) (lag (2^U) (150*(k+3)) x) x v := lag_drops h.1
    have z : DropsBelow (k^100+1) (waitTime k M v) v y :=
      lag_drops (Nat.lt_succ_of_le h.2)
    have b := SingleProgression.DropsBelow.chain q z r
    have w : entry (k^100) x = y := by
      refine (entry_at (b.1.trans_le (Nat.le_of_lt_succ b.2.1))
        (fun i a => b.2.2 i a)).trans b.1
    rw [w]
    exact fun i u => (length_bounds k M v).2 i (u.trans_lt j)
  omega



noncomputable def quayLate (R n : ℕ) (π : ℕ → ℕ → ℝ) :=
  ∑ r ∈ range (R+1), flag (BankSafe n r)*π R r

lemma quay_none (n : ℕ) : ¬BankSafe n 0 := by
  intro p
  have t := p 0 (Nat.zero_le _)
  exact (by decide : ¬15 < 0) t

lemma quay_large (e : k^100+1 ≤ 2^U) (j : ℕ) :
    ((bankLayer k U M j S).card:ℝ) ≤
      ∑ x ∈ S, flag (BankSafe (64*j+63) (entry (k^100) (3*x+2))) := by
  rw [show (∑ x ∈ S, flag (BankSafe (64*j+63) (entry (k^100) (3*x+2)))) =
      ((S.filter (fun x => BankSafe (64*j+63) (entry (k^100) (3*x+2)))).card:ℝ)
      by simp only [flag,sum_boole]]
  refine Nat.cast_le.mpr (card_le_card fun x u => ?_)
  obtain ⟨m,l⟩ := mem_filter.mp u
  exact mem_filter.mpr ⟨m,quay_restart (M:=M) e (by omega)⟩

end CollatzConjecture.Ceiling.SelectedEntryDomination

namespace CollatzConjecture.Ceiling.SelectedEntryDomination
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast UniformPassagePower RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour PrefixScoreComparison UnweightedSurvivalTransfer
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

open MovingLanding (entry immediate middle entry_above entry_le entry_at EntryLaw entry_positive entryCell entry_totals has_entry_law)

/-- All survivor layers of the actual block score, uniformly with no
additive allowance. One may use the last step of block j itself. -/
theorem quay_layer :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ k U M j : ℕ, D ≤ k →
    k^100+1 ≤ 2^U → U ≤ k/2 → ∀ S, S ⊆ Ico (2^k) (2*2^k) →
    (∀ x ∈ S, ferryApart (2^U) x) → ∀ π, EntryLaw π →
      Real.sqrt k * (bankLayer k U M j S).card ≤ C*2^k*quayLate (k^100) (64*j+63) π := by
  obtain ⟨D,C,p,g⟩ := quay_weight (by decide : 0 < 100)
  refine ⟨D,C,p,?_⟩
  intro k U M j d e u S s w π a
  let f (r : ℕ) := flag (BankSafe (64*j+63) r)
  have i : f 0 = 0 := flag_no (quay_none _)
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) u
  have v := g k _ _ d le_rfl (e.trans h) h S s w π a f i (fun _ => (flag_bounds _).1)
  exact (mul_le_mul_of_nonneg_left (quay_large (S:=S) (M:=M) e j)
    (Real.sqrt_nonneg k)).trans v

lemma quay_mean (π : ℕ → ℕ → ℝ) (p : EntryLaw π) (R n : ℕ) :
    facetMean (fun x => BankSafe n (entry R x)) (quayLate R n π) := by
  let A := (range (R+1)).filter (BankSafe n)
  have h := tendsto_finsetSum (f:=fun r N => entryCell R N r) (a:=π R) A (fun r _ => p R r)
  have g : quayLate R n π = ∑ r ∈ A, π R r := by
    simp only [quayLate,A,sum_filter,flag,ite_mul,one_mul,zero_mul]
  rw [g]
  refine h.congr (fun N => ?_)
  rw [← entry_totals]
  exact congrArg (fun P => positiveStartsFraction P N) (funext fun x => propext (by
    simp only [A,mem_filter,mem_range,Nat.lt_succ_of_le (entry_le R x),true_and]))

end CollatzConjecture.Ceiling.SelectedEntryDomination

namespace CollatzConjecture.Ceiling.SelectedEntryDomination
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast UniformPassagePower RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour PrefixScoreComparison UnweightedSurvivalTransfer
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

open MovingLanding (entry immediate middle entry_above entry_le entry_at EntryLaw entry_positive entryCell entry_totals has_entry_law)

lemma quay_delay (π : ℕ → ℕ → ℝ) (p : EntryLaw π) (v : 2 ≤ R)
    (q : n+300*kk R ≤ t) :
    scale * quayLate R t π ≤ deltaDelay delta_gate n := by
  have a : facetStable (R+1) (EstuaryLate R t) := fun _ h => estuary_above h _
  obtain ⟨d,r⟩ := facet_mean a
  have b : quayLate R t π ≤ d := by
    refine le_of_tendsto_of_tendsto' (quay_mean _ p R t) r ?_
    intro N
    refine positiveStartsFraction_mono (fun x z => ?_) N
    intro w
    have := z t le_rfl
    unfold Settled at w
    omega
  exact (mul_le_mul_of_nonneg_left b scale_pos.le).trans (estuary_reduce v q r)

/-- A bound only by the actual residual stop mass. In particular there
is no error growing with the length of the chosen time interval. -/
theorem quay_stop :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ k U M j n : ℕ, D ≤ k →
    k^100+1 ≤ 2^U → U ≤ k/2 → n+300*kk (k^100) ≤ 64*j+63 →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart (2^U) x) →
      Real.sqrt k * (bankLayer k U M j S).card ≤ C*2^k*deltaDelay delta_gate n := by
  obtain ⟨D,C,p,g⟩ := quay_layer
  obtain ⟨π,r⟩ := has_entry_law
  have h := scale_pos
  refine ⟨D+2,C/scale,by positivity,?_⟩
  intro k U M j n d e u i S s w
  have f : 2 ≤ k^100 := (show 2 ≤ k by omega).trans (Nat.le_self_pow (by decide) k)
  have z := (le_div_iff₀' h).mpr (quay_delay π r f i)
  exact (g k U M j (by omega) e u S s w π r).trans
    ((mul_le_mul_of_nonneg_left z (by positivity)).trans_eq (by ring))

end CollatzConjecture.Ceiling.SelectedEntryDomination

namespace CollatzConjecture.Ceiling.SelectedEntryDomination
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast UniformPassagePower RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour PrefixScoreComparison UnweightedSurvivalTransfer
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

lemma quay_area_budget :
    ∃ B : ℝ, 0 < B ∧ ∀ k M,
      (↑(300*kk (k^100):ℕ):ℝ) + channelTail M ≤
        B*((kk k:ℝ) + max (channelGap M) 0) := by
  obtain ⟨A,t,g⟩ := channel_compare
  refine ⟨30000+A,by positivity,?_⟩
  intro k M
  have v := le_max_right (channelGap M) 0
  have l := le_max_left (channelGap M) 0
  have q := mul_le_mul_of_nonneg_left (show 1 ≤ (kk k:ℝ)+max (channelGap M) 0 by
    linarith only [v,delta_digit k]) t
  linarith only [q,v,l,(abs_le.mp (g M)).1,channel_stamp k]

theorem quay_area :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧
    ∀ k U M : ℕ, d ≤ k → k^100+1 ≤ 2^U → U ≤ k/2 →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart (2^U) x) →
      Real.sqrt k * channelArea k U M S ≤ C*2^k*((↑(300*kk (k^100):ℕ):ℝ) + channelTail M) := by
  obtain ⟨D,C,p,g⟩ := quay_stop
  obtain ⟨B,h,b⟩ := tide_rows
  refine ⟨D+1032,max B C,by positivity,?_⟩
  intro k U M d e u S s w
  let L := 300*kk (k^100)
  let f (i : ℕ) := ((channelRows k U M S i).card:ℝ)
  have a : M/64 ≤ L+M := by omega
  have r : channelArea k U M S ≤ ∑ i ∈ range (L+M), f i :=
    sum_le_sum_of_subset_of_nonneg (range_mono a) (fun _ _ _ => Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left r (Real.sqrt_nonneg _)).trans ?_
  rw [sum_range_add,mul_add,mul_add (max B C * (2:ℝ)^k)]
  refine add_le_add ?_ ?_
  · have j (i : ℕ) (_ : i ∈ range L) : Real.sqrt k*f i ≤ max B C*2^k :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset _ S)))
        (Real.sqrt_nonneg _)).trans ((b k U (by omega) u S s w).trans
          (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
    rw [mul_sum]
    exact (sum_le_sum j).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul,mul_comm])
  rw [channelTail,mul_sum,mul_sum]
  exact sum_le_sum fun i _ =>
    (g k U M (L+i) i (by omega) e u (by unfold L;omega) S s w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
        (by positivity)) (delta_tail_nn _ _))

/-- The selected signed upper, including clocks M much larger than k. -/
theorem quay_score :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧
    ∀ k U M : ℕ, d ≤ k → k^100+1 ≤ 2^U → U ≤ k/2 →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart (2^U) x) →
      Real.sqrt k * tideScore k U M S ≤ C*2^k*(kk k + max (channelGap M) 0) := by
  obtain ⟨d,C,hC,p⟩ := quay_area
  obtain ⟨B,hB,g⟩ := quay_area_budget
  refine ⟨d,3968*C*B,by positivity,?_⟩
  intro k U M h r u S l v
  refine (mul_le_mul_of_nonneg_left (channel_area k U M S).2 (Real.sqrt_nonneg _)).trans ?_
  rw [mul_left_comm]
  have z := (p k U M h r u S l v).trans
    (mul_le_mul_of_nonneg_left (g k M) (by positivity))
  exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 3968)).trans_eq (by ring)

end CollatzConjecture.Ceiling.SelectedEntryDomination
