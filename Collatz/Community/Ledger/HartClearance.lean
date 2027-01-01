import Collatz.Community.Ledger.PermanentComponentFees
import Collatz.Community.Ledger.AffineCriterion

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
# Frozen rank clearance on an affine tail

For the Principia campaign m-f1ff178b9a74. Independent proof of
section 1 in Anton's Findings n-9dee0c0f3f, using the official
AffineCriterion and the free labels of CallerMinimumCharge.

* hart_clear. Take affine forms with distinct normalizations, fixed
  shift s and eligible n > 0 with cut n <= 2^k. Compare at n+s.
  Charge 1/n and order by (W n,n), for any fixed natural rank W.
  If every fixed caller ceases to be a pivot the two open steps
  follow by well-founded induction and the affine criterion.
* hart_injective, hart_head_count. Assign a pivot to the larger
  of the two minima just before its edge is inserted. Every such
  free minimum is lost at most once in the forest. The square-root
  tilt bounds the number at every stage by 5*(2*rho)^k.
* hart_loss_sum, hart_divergence. The total old weight cleared at
  successive openings is summable. Divergence of the sum of cleared
  fractions forces clearance of each fixed caller. Use fraction 1
  at an empty opening.
* hart_clear_nine, hart_divergence_nine. Compare n and 9n-1 without
  shifting the index, with 9n <= 2^k.

There is no claim of unconditional divergence or clearance.
-/

namespace CollatzConjecture.Ceiling.HartClearance
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw PermanentComponentFees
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

open AffineCriterion (AffineForm)

/-- Call n = 1,2,... compares the two affine forms at n + offset.
The convention for eligibility permits any linear envelope, with
both endpoints strictly below it. The price is always 1/n. -/
structure HartScheme where
  left : AffineForm
  right : AffineForm
  distinct : left.norm ≠ right.norm
  offset : ℕ
  cut : ℕ → ℕ
  size : ℕ
  small : ∀ n : ℕ, 0 < n → n ≤ cut n ∧ left.evalNat (n+offset) < cut n ∧
    right.evalNat (n+offset) < cut n ∧ cut n ≤ size*n

variable {p₀ : HartScheme} {W₀ : ℕ → ℕ}

def hartLeft (p₀ : HartScheme) (n : ℕ) := p₀.left.evalNat (n+p₀.offset)
def hartRight (p₀ : HartScheme) (n : ℕ) := p₀.right.evalNat (n+p₀.offset)
def hartKey (W₀ : ℕ → ℕ) (n : ℕ) := toLex (W₀ n,n)

noncomputable def hartCalls (p₀ : HartScheme) (k : ℕ) :=
  (range (2^k+1)).filter (fun n => 0 < n ∧ p₀.cut n ≤ 2^k)

lemma hart_eligible : n ∈ hartCalls p₀ k ↔ 0 < n ∧ p₀.cut n ≤ 2^k := by
  rw [hartCalls,mem_filter,mem_range]
  exact ⟨fun h => h.2,fun h => ⟨Nat.lt_succ_iff.mpr ((p₀.small n h.1).1.trans h.2),h⟩⟩

lemma hart_more (s : k ≤ j) : hartCalls p₀ k ⊆ hartCalls p₀ j :=
  fun _ v => by
    obtain ⟨h,e⟩ := hart_eligible.mp v
    exact hart_eligible.mpr ⟨h,e.trans (Nat.pow_le_pow_right (by decide) s)⟩

/-- Connectivity after the free steps and all eligible edges
strictly earlier in the fixed lexicographic order. -/
def HartOld (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k n : ℕ) :=
  Relation.EqvGen (fun x y => CardamomFree k x y ∨
    ∃ m ∈ hartCalls p₀ k, hartKey W₀ m < hartKey W₀ n ∧
      x = hartLeft p₀ m ∧ y = hartRight p₀ m)

def HartPivot (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k n : ℕ) :=
  ¬ HartOld p₀ W₀ k n (hartLeft p₀ n) (hartRight p₀ n)

noncomputable def hartPivots (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k : ℕ) :=
  (hartCalls p₀ k).filter (HartPivot p₀ W₀ k)

lemma hart_old_mono (s : k ≤ j) (b : hartKey W₀ n ≤ hartKey W₀ m)
    (u : HartOld p₀ W₀ k n x y) : HartOld p₀ W₀ j m x y := by
  refine Relation.EqvGen.mono ?_ _ _ u
  intro o h v
  rcases v with v|⟨t,a,d,f,g⟩
  · exact Or.inl (cardamom_mono s v)
  · exact Or.inr ⟨t,hart_more s a,d.trans_le b,f,g⟩

lemma hart_old_free (v : CardamomFree k x y) : HartOld p₀ W₀ k n x y :=
  .rel _ _ (Or.inl v)

lemma hart_earlier (u : n ∈ hartCalls p₀ k) (t : hartKey W₀ n < hartKey W₀ m) :
    HartOld p₀ W₀ k m (hartLeft p₀ n) (hartRight p₀ n) :=
  .rel _ _ (Or.inr ⟨n,u,t,rfl,rfl⟩)

end CollatzConjecture.Ceiling.HartClearance

namespace CollatzConjecture.Ceiling.HartClearance
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw PermanentComponentFees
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
open AffineCriterion (AffineForm)
variable {p₀ : HartScheme} {W₀ : ℕ → ℕ}

lemma hart_old_same (v : HartOld p₀ W₀ k n x y)
    (ih : ∀ m : ℕ, hartKey W₀ m < hartKey W₀ n → 0 < m →
      Same (hartLeft p₀ m) (hartRight p₀ m)) : Same x y := by
  induction v with
  | rel x y w =>
    rcases w with w|⟨m,e,l,rfl,rfl⟩
    · exact caper_true w
    · exact ih m l (hart_eligible.mp e).1
  | refl => exact Same.refl _
  | symm _ _ _ a => exact a.symm
  | trans _ _ _ _ _ a b => exact a.trans b

def HartClear (p₀ : HartScheme) (W₀ : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k : ℕ, ¬ HartPivot p₀ W₀ k n

theorem hart_all_same (h : HartClear p₀ W₀) (n : ℕ) (u : 0 < n) :
    Same (hartLeft p₀ n) (hartRight p₀ n) := by
  induction n using (InvImage.wf (hartKey W₀) wellFounded_lt).induction with
  | h n ih =>
    obtain ⟨k,v⟩ := h n u
    exact hart_old_same (not_not.mp v) ih

/-- Eventual clearance under one fixed natural rank. A caller that
is not yet eligible can be taken to any later eligible ceiling by
hart_old_mono. The two forms may have signed intercepts. -/
theorem hart_clear (h : HartClear p₀ W₀) : NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply AffineCriterion.collatz_of_affine_one_way_forward p₀.distinct (p₀.offset+1)
  intro n v
  obtain ⟨i,j,e⟩ := Same.iff_paths.mp (hart_all_same h (n-p₀.offset) (by omega))
  unfold hartLeft hartRight at e
  rw [Nat.sub_add_cancel (by omega : p₀.offset ≤ n)] at e
  rw [← reachesOne_iff_iterate i,← reachesOne_iff_iterate j (p₀.right.evalNat n),e]
  exact id

end CollatzConjecture.Ceiling.HartClearance

namespace CollatzConjecture.Ceiling.HartClearance
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw PermanentComponentFees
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
open AffineCriterion (AffineForm)
variable {p₀ : HartScheme} {W₀ : ℕ → ℕ}

lemma hart_equiv (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k n : ℕ) :
    Equivalence (HartOld p₀ W₀ k n) :=
  Relation.EqvGen.is_equivalence _

noncomputable def hartRoot (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k n x : ℕ) :=
  Nat.find (show ∃ a, HartOld p₀ W₀ k n x a from ⟨x,(hart_equiv _ _ _ _).refl _⟩)

lemma hart_root (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k n x : ℕ) :
    HartOld p₀ W₀ k n x (hartRoot p₀ W₀ k n x) :=
  Nat.find_spec (show ∃ a, HartOld p₀ W₀ k n x a from ⟨x,(hart_equiv _ _ _ _).refl _⟩)

lemma hart_min (v : HartOld p₀ W₀ k n x y) : hartRoot p₀ W₀ k n x ≤ y :=
  Nat.find_min' (show ∃ a, HartOld p₀ W₀ k n x a from ⟨x,(hart_equiv _ _ _ _).refl _⟩) v

/-- Each pivot kills the larger of the two current minima. The
victim was free-minimal, and no later pivot can kill it again. -/
noncomputable def hartKilled (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k n : ℕ) :=
  max (hartRoot p₀ W₀ k n (hartLeft p₀ n)) (hartRoot p₀ W₀ k n (hartRight p₀ n))

lemma hart_victim (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k n : ℕ) :
    ∀ x, HartOld p₀ W₀ k n (hartKilled p₀ W₀ k n) x → hartKilled p₀ W₀ k n ≤ x := by
  intro x v
  unfold hartKilled at v ⊢
  rcases le_total (hartRoot p₀ W₀ k n (hartLeft p₀ n))
    (hartRoot p₀ W₀ k n (hartRight p₀ n)) with l | l
  · rw [max_eq_right l] at v ⊢
    exact hart_min ((hart_equiv _ _ _ _).trans (hart_root _ _ _ _ _) v)
  · rw [max_eq_left l] at v ⊢
    exact hart_min ((hart_equiv _ _ _ _).trans (hart_root _ _ _ _ _) v)

lemma hart_victim_small (v : n ∈ hartCalls p₀ k) : hartKilled p₀ W₀ k n < 2^k := by
  obtain ⟨h,g⟩ := hart_eligible.mp v
  obtain ⟨_,l,r,_⟩ := p₀.small n h
  exact max_lt ((hart_min ((hart_equiv _ _ _ _).refl _)).trans_lt (l.trans_le g))
    ((hart_min ((hart_equiv _ _ _ _).refl _)).trans_lt (r.trans_le g))

lemma hart_free_min (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k n : ℕ) :
    cardamomRoot k (hartKilled p₀ W₀ k n) = hartKilled p₀ W₀ k n :=
  le_antisymm (cardamom_self _ _)
    (hart_victim _ _ _ _ _ (hart_old_free (cardamom_true _ _)))

end CollatzConjecture.Ceiling.HartClearance

namespace CollatzConjecture.Ceiling.HartClearance
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw PermanentComponentFees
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
open AffineCriterion (AffineForm)
variable {p₀ : HartScheme} {W₀ : ℕ → ℕ}

lemma hart_conflict (u : n ∈ hartPivots p₀ W₀ k) (v : hartKey W₀ n < hartKey W₀ m) :
    hartKilled p₀ W₀ k n ≠ hartKilled p₀ W₀ k m := by
  intro f
  obtain ⟨e,g⟩ := mem_filter.mp u
  have b := hart_old_mono le_rfl v.le (hart_root p₀ W₀ k n (hartLeft p₀ n))
  have c := hart_old_mono le_rfl v.le (hart_root p₀ W₀ k n (hartRight p₀ n))
  have r := hart_equiv p₀ W₀ k m
  have z := r.trans (r.symm b) (r.trans (hart_earlier e v) c)
  have w := hart_equiv p₀ W₀ k n
  have ne : hartRoot p₀ W₀ k n (hartLeft p₀ n) ≠ hartRoot p₀ W₀ k n (hartRight p₀ n) := by
    intro l
    have d := hart_root p₀ W₀ k n (hartLeft p₀ n)
    rw [l] at d
    exact g (w.trans d (w.symm (hart_root _ _ _ _ _)))
  have d := hart_victim p₀ W₀ k m
  rw [← f,hartKilled] at d
  rcases ne.lt_or_gt with l|l
  · rw [max_eq_right l.le] at d
    exact l.not_ge (d _ (r.symm z))
  · rw [max_eq_left l.le] at d
    exact l.not_ge (d _ z)

lemma hart_injective (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k : ℕ) :
    Set.InjOn (hartKilled p₀ W₀ k) ↑(hartPivots p₀ W₀ k) := by
  intro n u m h e
  rcases lt_trichotomy (hartKey W₀ n) (hartKey W₀ m) with l|l|l
  · exact (hart_conflict u l e).elim
  · exact congrArg (fun z : Lex (ℕ × ℕ) => (ofLex z).2) l
  · exact (hart_conflict h l e.symm).elim

noncomputable def hartHeads (k : ℕ) :=
  (range (2^k)).filter (fun a => cardamomRoot k a = a)

lemma hart_head_bound (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k : ℕ) :
    (hartPivots p₀ W₀ k).card ≤ (hartHeads k).card := by
  apply card_le_card_of_injOn _ _ (hart_injective p₀ W₀ k)
  intro n u
  exact mem_filter.mpr ⟨mem_range.mpr (hart_victim_small (mem_filter.mp u).1),hart_free_min _ _ _ _⟩

end CollatzConjecture.Ceiling.HartClearance

namespace CollatzConjecture.Ceiling.HartClearance
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw PermanentComponentFees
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
open AffineCriterion (AffineForm)
variable {p₀ : HartScheme} {W₀ : ℕ → ℕ}

noncomputable def hartNewHeads (k : ℕ) :=
  (hartHeads k).filter (fun a => 2^k ≤ 2*a)

lemma hart_head_weight (h : a ∈ hartNewHeads k) :
    (Real.sqrt 2)^k ≤ 2*(Real.sqrt 3)^shortcutOddCount k a := by
  obtain ⟨p,l⟩ := mem_filter.mp h
  obtain ⟨q,e⟩ := mem_filter.mp p
  have r := mem_range.mp q
  have g : a ≤ T^[k] a := by
    have v := cardamom_le (cardamom_segment (j:=k) r le_rfl)
    rw [e] at v
    exact v
  have t := (shortcut_affine_bounds a k).2
  rw [odds_count] at t
  have b : 2^k ≤ 4*3^shortcutOddCount k a := by
    have z : 0 < (2:ℕ)^k := by positivity
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a by omega)
    rw [mul_comm 4,mul_assoc]
    exact (Nat.mul_le_mul_left _ g).trans (t.trans (Nat.mul_le_mul_left _ (by omega)))
  apply le_of_sq_le_sq _ (by positivity)
  rw [pow_right_comm,mul_pow,pow_right_comm (Real.sqrt 3),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num
  exact_mod_cast b

lemma hart_new_count (k : ℕ) :
    ((hartNewHeads k).card : ℝ) ≤ 2*(2*cassiaRatio)^k := by
  have e : 2*cassiaRatio = (1+Real.sqrt 3)/Real.sqrt 2 := by
    unfold cassiaRatio
    field_simp
  rw [e,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _a ∈ hartNewHeads k, (Real.sqrt 2)^k := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ hartNewHeads k, 2*(Real.sqrt 3)^shortcutOddCount k a :=
      sum_le_sum fun _ p => hart_head_weight p
    _ ≤ ∑ a ∈ range (2^k*1), 2*(Real.sqrt 3)^shortcutOddCount k a := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro a p
      rw [mul_one]
      exact (mem_filter.mp (mem_filter.mp p).1).1
    _ = _ := by rw [← mul_sum,sum_shortcutOddCount_pow_dyadic,one_smul]

end CollatzConjecture.Ceiling.HartClearance

namespace CollatzConjecture.Ceiling.HartClearance
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw PermanentComponentFees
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
open AffineCriterion (AffineForm)
variable {p₀ : HartScheme} {W₀ : ℕ → ℕ}

lemma hart_cover (k : ℕ) :
    hartHeads (k+1) ⊆ hartHeads k ∪ hartNewHeads (k+1) := by
  intro a v
  obtain ⟨_,e⟩ := mem_filter.mp v
  rcases le_or_gt (2^(k+1)) (2*a) with u|u
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨v,u⟩))
  · rw [pow_succ] at u
    exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),
      cardamom_low (Nat.le_succ k) e⟩))

lemma hart_lower : 5 ≤ 3*(2*cassiaRatio) := by
  have p := (Real.le_sqrt (by norm_num) (by norm_num)).mpr
    (by norm_num : ((17:ℝ)/10)^2 ≤ 3)
  have f := Real.sqrt_le_iff.mpr (by norm_num : (0:ℝ) ≤ 3/2 ∧ 2 ≤ (3/2:ℝ)^2)
  unfold cassiaRatio
  field_simp
  linarith

theorem hart_head_count (k : ℕ) :
    ((hartHeads k).card : ℝ) ≤ 5*(2*cassiaRatio)^k := by
  induction k with
  | zero =>
    have l : hartHeads 0 ⊆ range (2^0) := filter_subset _ _
    have b := card_le_card l
    rw [card_range,pow_zero] at b
    rw [pow_zero,mul_one]
    exact_mod_cast b.trans (show 1 ≤ 5 by decide)
  | succ k ih =>
    have b : ((hartHeads (k+1)).card : ℝ) ≤
        (hartHeads k).card + ((hartNewHeads (k+1)).card : ℝ) := by
      exact_mod_cast (card_le_card (hart_cover k)).trans (card_union_le _ _)
    have h := mul_le_mul_of_nonneg_right hart_lower
      (pow_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) cassia_pos.le) k)
    have e := hart_new_count (k+1)
    rw [pow_succ] at e ⊢
    linarith only [b,h,e,ih]

end CollatzConjecture.Ceiling.HartClearance

namespace CollatzConjecture.Ceiling.HartClearance
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw PermanentComponentFees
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
open AffineCriterion (AffineForm)
variable {p₀ : HartScheme} {W₀ : ℕ → ℕ}

noncomputable def hartM (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k : ℕ) :=
  ∑ n ∈ hartPivots p₀ W₀ k, 1/(n:ℝ)

noncomputable def hartSurvivors (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k j : ℕ) :=
  (hartPivots p₀ W₀ j).filter (fun n => n ∈ hartCalls p₀ k)

noncomputable def hartO (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k j : ℕ) :=
  ∑ n ∈ hartSurvivors p₀ W₀ k j, 1/(n:ℝ)

noncomputable def hartNew (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k : ℕ) :=
  (hartPivots p₀ W₀ (k+1)).filter (fun n => n ∉ hartCalls p₀ k)

theorem hart_subset (s : k ≤ j) :
    hartSurvivors p₀ W₀ k j ⊆ hartPivots p₀ W₀ k := by
  intro n v
  obtain ⟨e,g⟩ := mem_filter.mp v
  exact mem_filter.mpr ⟨g,fun h => (mem_filter.mp e).2 (hart_old_mono s le_rfl h)⟩

lemma hart_O_le (s : k ≤ j) : hartO p₀ W₀ k j ≤ hartM p₀ W₀ k :=
  sum_le_sum_of_subset_of_nonneg (hart_subset s) (fun _ _ _ => by positivity)

lemma hart_M_nonneg (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k : ℕ) : 0 ≤ hartM p₀ W₀ k :=
  sum_nonneg fun _ _ => by positivity

lemma hart_new_price (v : n ∈ hartNew p₀ W₀ k) :
    1/(n:ℝ) ≤ p₀.size/(2:ℝ)^k := by
  obtain ⟨b,h⟩ := mem_filter.mp v
  obtain ⟨p,_⟩ := hart_eligible.mp (mem_filter.mp b).1
  have t : 2^k < p₀.cut n := lt_of_not_ge (fun e => h (hart_eligible.mpr ⟨p,e⟩))
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast t.le.trans (p₀.small n p).2.2.2

lemma hart_increment (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k : ℕ) :
    hartM p₀ W₀ (k+1) - hartO p₀ W₀ k (k+1) ≤ 10*p₀.size*cassiaRatio^k := by
  have v : ((hartNew p₀ W₀ k).card : ℝ) ≤ 5*(2*cassiaRatio)^(k+1) := by
    refine le_trans ?_ (hart_head_count (k+1))
    exact_mod_cast (card_le_card (filter_subset _ _)).trans (hart_head_bound p₀ W₀ (k+1))
  have g : hartM p₀ W₀ (k+1) - hartO p₀ W₀ k (k+1) = ∑ n ∈ hartNew p₀ W₀ k, 1/(n:ℝ) := by
    rw [sub_eq_iff_eq_add,add_comm _ (hartO _ _ _ _)]
    exact (sum_filter_add_sum_filter_not (hartPivots p₀ W₀ (k+1))
      (fun n => n ∈ hartCalls p₀ k) (fun n => 1/(n:ℝ))).symm
  rw [g]
  calc
    _ ≤ ∑ _n ∈ hartNew p₀ W₀ k, p₀.size/(2:ℝ)^k := sum_le_sum fun _ m => hart_new_price m
    _ = ((hartNew p₀ W₀ k).card : ℝ) * (p₀.size/2^k) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 5*(2*cassiaRatio)^(k+1)*(p₀.size/2^k) := mul_le_mul_of_nonneg_right v (by positivity)
    _ = 10*p₀.size*cassiaRatio^k*cassiaRatio := by
      rw [pow_succ,mul_pow]
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_of_le_one_right
      · exact mul_nonneg (by positivity) (pow_nonneg cassia_pos.le _)
      · exact cassia_le.trans (by norm_num)

end CollatzConjecture.Ceiling.HartClearance

namespace CollatzConjecture.Ceiling.HartClearance
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw PermanentComponentFees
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
open AffineCriterion (AffineForm)
variable {p₀ : HartScheme} {W₀ : ℕ → ℕ}

noncomputable def hartBalance (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k : ℕ) :=
  hartM p₀ W₀ k + 300*p₀.size*cassiaRatio^k

noncomputable def hartLoss (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k : ℕ) :=
  hartM p₀ W₀ k - hartO p₀ W₀ k (k+1)

lemma hart_debit (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k : ℕ) :
    hartLoss p₀ W₀ k ≤ hartBalance p₀ W₀ k - hartBalance p₀ W₀ (k+1) := by
  have t := mul_nonneg (Nat.cast_nonneg (α:=ℝ) p₀.size) (pow_nonneg cassia_pos.le k)
  have f := mul_le_mul_of_nonneg_left cassia_le t
  unfold hartLoss hartBalance
  rw [pow_succ]
  linarith only [hart_increment p₀ W₀ k,f,t]

lemma hart_loss_nonneg (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k : ℕ) : 0 ≤ hartLoss p₀ W₀ k :=
  sub_nonneg.mpr (hart_O_le (Nat.le_succ k))

theorem hart_loss_sum (p₀ : HartScheme) (W₀ : ℕ → ℕ) :
    Summable (hartLoss p₀ W₀) := by
  apply summable_of_sum_range_le (hart_loss_nonneg p₀ W₀) (c:=hartBalance p₀ W₀ 0)
  intro n
  apply le_trans (sum_le_sum (s:=range n) (fun i _ => hart_debit p₀ W₀ i))
  rw [sum_range_sub']
  exact sub_le_self _ (add_nonneg (hart_M_nonneg _ _ _)
    (mul_nonneg (by positivity) (pow_nonneg cassia_pos.le _)))

noncomputable def hartFraction (p₀ : HartScheme) (W₀ : ℕ → ℕ) (k : ℕ) :=
  if hartM p₀ W₀ k = 0 then 1 else hartLoss p₀ W₀ k / hartM p₀ W₀ k

lemma hart_floor (h : 0 < n) (g : ∀ k, HartPivot p₀ W₀ k n) (b : p₀.cut n ≤ 2^k) :
    1/(n:ℝ) ≤ hartM p₀ W₀ k :=
  single_le_sum (s:=hartPivots p₀ W₀ k) (f:=fun a : ℕ => 1/(a:ℝ)) (fun _ _ => by positivity)
    (mem_filter.mpr ⟨hart_eligible.mpr ⟨h,b⟩,g k⟩)

end CollatzConjecture.Ceiling.HartClearance

namespace CollatzConjecture.Ceiling.HartClearance
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw PermanentComponentFees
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
open AffineCriterion (AffineForm)
variable {p₀ : HartScheme} {W₀ : ℕ → ℕ}

/-- A caller that remains a pivot forces the sequence of
one-step cleared fractions to be summable, since the total
cleared weight is finite and the opening weight has a floor. -/
theorem hart_fraction_sum (h : 0 < n) (g : ∀ k, HartPivot p₀ W₀ k n) :
    Summable (hartFraction p₀ W₀) := by
  let K := p₀.cut n
  let c := 1/(n:ℝ)
  have q : 0 < c := by unfold c; positivity
  have b (i : ℕ) : c ≤ hartM p₀ W₀ (i+K) :=
    hart_floor h g (le_trans (Nat.le_add_left _ _) Nat.lt_two_pow_self.le)
  apply (summable_nat_add_iff K).mp
  have s := ((summable_nat_add_iff K).mpr (hart_loss_sum p₀ W₀)).mul_left c⁻¹
  apply s.of_nonneg_of_le
  · intro i
    rw [hartFraction,ite_eq_right (q.trans_le (b i)).ne']
    exact div_nonneg (hart_loss_nonneg _ _ _) (hart_M_nonneg _ _ _)
  · intro i
    rw [hartFraction,ite_eq_right (q.trans_le (b i)).ne',← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (hart_loss_nonneg _ _ _) q (b i)

/-- The one-step cleared fraction is 1 at an empty opening. -/
theorem hart_divergence (h : ¬Summable (hartFraction p₀ W₀)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply hart_clear (p₀:=p₀) (W₀:=W₀)
  intro n v
  by_contra e
  exact h (hart_fraction_sum v (fun k => Classical.byContradiction fun t => e ⟨k,t⟩))

end CollatzConjecture.Ceiling.HartClearance

namespace CollatzConjecture.Ceiling.HartClearance
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw PermanentComponentFees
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
open AffineCriterion (AffineForm)
variable {p₀ : HartScheme} {W₀ : ℕ → ℕ}

/-- The unshifted n versus 9n-1 instance has exactly the cutoff
9n ≤ 2^k, including every positive n in range. -/
def hartNine : HartScheme where
  left := ⟨1,0,by decide⟩
  right := ⟨9,-1,by decide⟩
  distinct := by
    rw [AffineForm.norm_of_odd (by decide),AffineForm.norm_of_odd (by decide)]
    decide
  offset := 0
  cut := fun n => 9*n
  size := 9
  small := by
    intro n p
    change n ≤ 9*n ∧ ((1:ℤ)*n+0).toNat < 9*n ∧ ((9:ℤ)*n+(-1)).toNat < 9*n ∧ 9*n ≤ 9*n
    omega

lemma hart_left (n : ℕ) : hartLeft hartNine n = n := by
  change ((1:ℤ)*n+0).toNat = n
  omega

lemma hart_right (n : ℕ) : hartRight hartNine n = 9*n-1 := by
  change ((9:ℤ)*n+(-1)).toNat = 9*n-1
  omega

lemma hart_calls_nine : n ∈ hartCalls hartNine k ↔ 0 < n ∧ 9*n ≤ 2^k :=
  hart_eligible

theorem hart_clear_nine (h : HartClear hartNine W₀) : NoNontrivialCycle ∧ NoDivergentOrbit :=
  hart_clear h

theorem hart_divergence_nine (h : ¬Summable (hartFraction hartNine W₀)) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  hart_divergence h

end CollatzConjecture.Ceiling.HartClearance
