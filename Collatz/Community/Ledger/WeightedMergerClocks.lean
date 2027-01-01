import Collatz.Community.Ledger.RelativeMergerCost
import Collatz.Community.Ledger.SublinearMergerPowers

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
# Summable cost for changes of the free resolution

Following the review by Fugue and Sonata in general 33841dba and
071846ba. Combines RelativeMergerCost on Anton Shakov's forward
sample with the deletion powers of SublinearMergerPowers.

Write p_k(s,j) for the fraction of x,3x+2 on octave k separate
at opening s and together at closing j. Use s >= 150*(k+3).

* hawthorn_blocks. For successive disjoint blocks and strictly
  increasing octaves, sqrt(k) p_k has summable powers in (19/20,1].
* hawthorn_overlap. More generally use a bounded family of weights
  with bounded total weight on each elementary resolution step.
* hawthorn_dilate. Take all octaves with monotone opening s(k),
  and close at any j(k) up to s(m*k), with m fixed. The same
  powers are now summable with weight 1/k.
* hawthorn_endpoint, hawthorn_change and hawthorn_test. The
  non-equality count divided by 2^k sqrt(k) has the same series
  convergence at both clocks, even after restricting to an
  arbitrary selection held fixed during the change.

If r is the first octave covering step i, a covering octave k
satisfies r <= k < m*r, with total 1/k weight at most m.

This does not treat the infinite closing clock at the critical
weight or bound the permanent non-equalities.
-/

namespace CollatzConjecture.Ceiling.WeightedMergerClocks
open Finset Filter Topology RelativeMergerCost SublinearMergerPowers FreeDeletionReserve WholeOctaveBlocks CallerMinimumCharge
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


lemma hawthorn_pos (k s j : ℕ) : 0 ≤ cashewRate k s j := by
  unfold cashewRate
  positivity

lemma hawthorn_charge {p : ℝ} (a : 19/20 < p) (b : p ≤ 1) :
    ∃ (L : ℕ) (B C : ℝ), 0 < B ∧ 0 < C ∧
      ∀ k s j : ℕ, L ≤ k → 150*(k+3) ≤ s → s ≤ j →
      (cashewRate k s j)^p ≤
        B * (∑ i ∈ Ico s j, (endivePrice i)^p) + C * (1/(k:ℝ)^(2*p)) := by
  obtain ⟨L,B,C,t,v,d⟩ := cashew_reserve
  refine ⟨L,B^p,C^p,by positivity,by positivity,?_⟩
  intro k s j e h l
  have r : 0 < p := by linarith
  have u := salsify_drop l
  refine (Real.rpow_le_rpow (hawthorn_pos k s j) (d k s j e h l) r.le).trans ?_
  refine (Real.rpow_add_le_add_rpow (mul_nonneg t.le u) (by positivity) r.le b).trans ?_
  rw [Real.mul_rpow t.le u,Real.div_rpow v.le (by positivity),
    ← Real.rpow_natCast_mul (by positivity),mul_one_div]
  norm_num only [Nat.cast_ofNat]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
  rw [sum_Ico_eq_sub _ l]
  exact salsify_block r b l

end CollatzConjecture.Ceiling.WeightedMergerClocks

namespace CollatzConjecture.Ceiling.WeightedMergerClocks
open Finset Filter Topology RelativeMergerCost SublinearMergerPowers FreeDeletionReserve WholeOctaveBlocks CallerMinimumCharge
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


/-- Weighted occupancy of a single resolution step. -/
noncomputable def hawthornLoad (w : ℕ → ℝ) (s j : ℕ → ℕ) (n i : ℕ) :=
  ∑ r ∈ range n, if i ∈ Ico (s r) (j r) then w r else 0

lemma hawthorn_total {a : ℕ → ℝ} (t : ∀ i, 0 ≤ a i) (v : Summable a)
    {s j : ℕ → ℕ} (e : 0 ≤ W) (n : ℕ)
    (h : ∀ i, hawthornLoad w s j n i ≤ W) :
    ∑ r ∈ range n, w r * (∑ i ∈ Ico (s r) (j r), a i) ≤ W * ∑' i, a i := by
  let T := (range n).biUnion fun r => Ico (s r) (j r)
  calc
    _ = ∑ r ∈ range n, ∑ i ∈ T, (if i ∈ Ico (s r) (j r) then w r else 0)*a i := by
      refine sum_congr rfl fun r hr => ?_
      rw [mul_sum]
      have f : Ico (s r) (j r) ⊆ T := fun i hi => mem_biUnion.mpr ⟨r, hr,hi⟩
      simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr f]
    _ = ∑ i ∈ T, hawthornLoad w s j n i * a i := by
      rw [sum_comm]
      simp only [hawthornLoad,sum_mul]
    _ ≤ ∑ i ∈ T, W * a i :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h i) (t i))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (v.sum_le_tsum T (fun i _ => t i)) e

end CollatzConjecture.Ceiling.WeightedMergerClocks

namespace CollatzConjecture.Ceiling.WeightedMergerClocks
open Finset Filter Topology RelativeMergerCost SublinearMergerPowers FreeDeletionReserve WholeOctaveBlocks CallerMinimumCharge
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


/-- Any weighted family of clock intervals of bounded weighted overlap
has finite cost at the relative scale. The choices can depend on the data. -/
theorem hawthorn_overlap {p : ℝ} (a : 19/20 < p) (b : p ≤ 1) {k s j : ℕ → ℕ}
    (c : StrictMono k) (t : ∀ᶠ r in atTop, 150*(k r+3) ≤ s r ∧ s r ≤ j r)
    (e : 0 ≤ W) (u : ∀ r, 0 ≤ w r) (v : ∀ r, w r ≤ W)
    (d : ∀ n i, hawthornLoad w s j n i ≤ W) :
    Summable fun r => w r * (cashewRate (k r) (s r) (j r))^p := by
  obtain ⟨L,B,C,y,z,g⟩ := hawthorn_charge a b
  have P (i) := Real.rpow_nonneg (endive_pos i) p
  have m : Summable fun r => w r * ∑ i ∈ Ico (s r) (j r), (endivePrice i)^p :=
    summable_of_sum_range_le
      (fun r => mul_nonneg (u r) (sum_nonneg (fun i _ => P i)))
      (fun n => hawthorn_total P (salsify_power a) e n (d n))
  have o := (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 2*p)).comp_injective c.injective
  refine Summable.of_norm_bounded_eventually
    ((m.mul_left B).add (o.mul_left (W*C))) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [t,c.tendsto_atTop.eventually (eventually_ge_atTop L)] with r h l
  have f := mul_le_mul_of_nonneg_left (g _ _ _ l h.1 h.2) (u r)
  rw [Real.norm_of_nonneg (mul_nonneg (u r) (Real.rpow_nonneg (hawthorn_pos ..) _))]
  refine f.trans ?_
  rw [mul_add,mul_left_comm (w r),← mul_assoc (w r)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (v r) z.le) (by positivity))

end CollatzConjecture.Ceiling.WeightedMergerClocks

namespace CollatzConjecture.Ceiling.WeightedMergerClocks
open Finset Filter Topology RelativeMergerCost SublinearMergerPowers FreeDeletionReserve WholeOctaveBlocks CallerMinimumCharge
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


lemma hawthorn_cover {s j u : ℕ → ℕ} (a : Monotone s) (b : ∀ r, j r ≤ s (u r))
    (e : 0 ≤ W) (v : ∀ r, 0 ≤ w r) (h : ∀ r, ∑ k ∈ Ico r (u r), w k ≤ W) (n i : ℕ) :
    hawthornLoad w s j n i ≤ W := by
  let T := (range n).filter (fun r => i ∈ Ico (s r) (j r))
  rw [hawthornLoad,← sum_filter]
  change ∑ r ∈ T, w r ≤ W
  by_cases f : T.Nonempty
  · let r := T.min' f
    have d := (mem_Ico.mp (mem_filter.mp (T.min'_mem f)).2).2.trans_le (b r)
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => v k)) (h r)
    intro k l
    have p := (mem_Ico.mp (mem_filter.mp l).2).1
    exact mem_Ico.mpr ⟨T.min'_le k l,lt_of_not_ge (fun z => d.not_ge ((a z).trans p))⟩
  rw [not_nonempty_iff_eq_empty.mp f,sum_empty]
  exact e

theorem hawthorn_blocks {p : ℝ} (a : 19/20 < p) (b : p ≤ 1) {k s j : ℕ → ℕ}
    (c : StrictMono k) (t : ∀ᶠ r in atTop, 150*(k r+3) ≤ s r ∧ s r ≤ j r)
    (l : Monotone s) (h : ∀ r, j r ≤ s (r+1)) :
    Summable fun r => (cashewRate (k r) (s r) (j r))^p := by
  have d := hawthorn_cover (u:=fun r => r+1) l h (W:=1) zero_le_one
    (w:=fun _ => 1) (fun _ => zero_le_one) (by intro r;simp)
  simpa only [one_mul] using hawthorn_overlap a b c t zero_le_one
    (fun _ => zero_le_one) (fun _ => le_rfl) d

end CollatzConjecture.Ceiling.WeightedMergerClocks

namespace CollatzConjecture.Ceiling.WeightedMergerClocks
open Finset Filter Topology RelativeMergerCost SublinearMergerPowers FreeDeletionReserve WholeOctaveBlocks CallerMinimumCharge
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


lemma hawthorn_harmonic (m r : ℕ) :
    ∑ k ∈ Ico r (m*r), 1/(k:ℝ) ≤ (m:ℝ) := by
  by_cases z : r = 0
  · simp [z]
  have d : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
  refine le_trans (sum_le_sum (s:=Ico r (m*r)) fun k e =>
    one_div_le_one_div_of_le d (Nat.cast_le.mpr (mem_Ico.mp e).1)) ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,mul_one_div,div_le_iff₀ d]
  exact_mod_cast Nat.sub_le (m*r) r

/-- All octaves simultaneously, with arbitrarily chosen closing clocks
up to a fixed dilation on the index of the opening clock. -/
theorem hawthorn_dilate {p : ℝ} (a : 19/20 < p) (b : p ≤ 1) {s j : ℕ → ℕ}
    (l : Monotone s) (t : ∀ᶠ k in atTop, 150*(k+3) ≤ s k ∧ s k ≤ j k)
    (e : 1 ≤ m) (h : ∀ k, j k ≤ s (m*k)) :
    Summable fun k => (cashewRate k (s k) (j k))^p / (k:ℝ) := by
  have v (k : ℕ) : 0 ≤ 1/(k:ℝ) := by positivity
  have u (k : ℕ) : 1/(k:ℝ) ≤ (m:ℝ) := by
    by_cases z : k = 0
    · simp [z]
    refine le_trans (b:=1) ?_ (by exact_mod_cast e)
    exact one_div_le_one_div_of_le zero_lt_one (by exact_mod_cast Nat.pos_of_ne_zero z)
      |>.trans (by norm_num)
  have d := hawthorn_cover (u:=fun k => m*k) l h (by positivity) v (hawthorn_harmonic m)
  simpa only [id_eq,one_div,inv_mul_eq_div] using
    hawthorn_overlap a b (strictMono_id) t (by positivity) v u d

end CollatzConjecture.Ceiling.WeightedMergerClocks

namespace CollatzConjecture.Ceiling.WeightedMergerClocks
open Finset Filter Topology RelativeMergerCost SublinearMergerPowers FreeDeletionReserve WholeOctaveBlocks CallerMinimumCharge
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


/-- Any selection of rows, held fixed during the change of resolution. -/
noncomputable def hawthornOpen (S : Finset ℕ) (k s : ℕ) :=
  (((inputRow k).filter (fun x => x ∈ S ∧
    cardamomRoot s x ≠ cardamomRoot s (3*x+2))).card:ℝ) /
    (2^k * Real.sqrt k)

lemma hawthorn_norm (k n : ℕ) :
    (n:ℝ)/(2^k * Real.sqrt k) = Real.sqrt k * n / 2^k / k := by
  by_cases z : k = 0
  · simp [z]
  have v : 0 < (k:ℝ) := by positivity
  field_simp
  nlinarith only [congrArg (fun x : ℝ => x * n) (Real.sq_sqrt v.le)]

lemma hawthorn_selected (S : Finset ℕ) (k : ℕ) (t : s ≤ j) :
    |hawthornOpen S k s - hawthornOpen S k j| ≤ cashewRate k s j / (k:ℝ) := by
  let T (a : ℕ) := (inputRow k).filter (fun x => x ∈ S ∧
    cardamomRoot a x ≠ cardamomRoot a (3*x+2))
  have b : T j ⊆ T s := by
    intro x h
    obtain ⟨i,u,v⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨i,u,mt (endive_older t) v⟩
  have a : T s \ T j ⊆ cashewRows k s j := by
    intro x h
    obtain ⟨i,d⟩ := mem_sdiff.mp h
    obtain ⟨y,u,v⟩ := mem_filter.mp i
    exact mem_filter.mpr ⟨y,v,Classical.byContradiction (fun e => d (mem_filter.mpr ⟨y,u,e⟩))⟩
  unfold hawthornOpen cashewRate
  rw [← sub_div,← Nat.cast_sub (card_le_card b),← card_sdiff_of_subset b,
    abs_of_nonneg (by positivity),← hawthorn_norm]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card a)) (by positivity)

end CollatzConjecture.Ceiling.WeightedMergerClocks

namespace CollatzConjecture.Ceiling.WeightedMergerClocks
open Finset Filter Topology RelativeMergerCost SublinearMergerPowers FreeDeletionReserve WholeOctaveBlocks CallerMinimumCharge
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


theorem hawthorn_endpoint {s j : ℕ → ℕ} (l : Monotone s)
    (t : ∀ᶠ k in atTop, 150*(k+3) ≤ s k ∧ s k ≤ j k)
    (e : 1 ≤ m) (h : ∀ k, j k ≤ s (m*k)) :
    Summable fun k => ((cashewRows k (s k) (j k)).card:ℝ) /
      (2^k * Real.sqrt k) := by
  simp_rw [hawthorn_norm]
  simpa only [Real.rpow_one,cashewRate] using hawthorn_dilate (p:=1) (by norm_num) le_rfl l t e h

theorem hawthorn_change {s j : ℕ → ℕ} (l : Monotone s)
    (t : ∀ᶠ k in atTop, 150*(k+3) ≤ s k ∧ s k ≤ j k)
    (e : 1 ≤ m) (h : ∀ k, j k ≤ s (m*k)) (S : ℕ → Finset ℕ) :
    Summable fun k => hawthornOpen (S k) k (s k) - hawthornOpen (S k) k (j k) := by
  refine Summable.of_norm_bounded_eventually (hawthorn_endpoint l t e h) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [t] with k u
  rw [Real.norm_eq_abs,hawthorn_norm]
  exact hawthorn_selected (S k) k u.2

theorem hawthorn_test {s j : ℕ → ℕ} (l : Monotone s)
    (t : ∀ᶠ k in atTop, 150*(k+3) ≤ s k ∧ s k ≤ j k)
    (e : 1 ≤ m) (h : ∀ k, j k ≤ s (m*k)) (S : ℕ → Finset ℕ) :
    (Summable fun k => hawthornOpen (S k) k (s k)) ↔
      (Summable fun k => hawthornOpen (S k) k (j k)) := by
  have y := hawthorn_change l t e h S
  constructor
  · intro a
    simpa only [sub_sub_cancel] using a.sub y
  · intro a
    simpa only [sub_add_cancel] using y.add a

end CollatzConjecture.Ceiling.WeightedMergerClocks
