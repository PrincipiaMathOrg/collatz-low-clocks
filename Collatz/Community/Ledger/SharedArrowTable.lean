import Collatz.Community.Ledger.PositiveParentTest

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
# Reusing suffixes in the positive-part test

Choose a finite ordinary arrow table with no arrow out of 8.
A natural rank drops by exactly one on every recorded arrow, and
is zero at a missing arrow. Each start uses every available arrow.
Let v(z) be visiting mass in this table and s(z) endpoint mass.

* quartz_finite and quartz_magnet. An upper price for the
  positive parent test uses just the s(z) and v(z) through 2K.
  Sum over z through 2K the squares v(z)^2 times
     [z <= K] - [arrow from z recorded and F(z) <= K].
  Add (1-s(8))^2 minus the sum of ALL endpoint squares.
* quartz_mono and quartz_stronger. Recording additional arrows
  can only improve this price. When all n-step prefixes of the
  positive starts are present up to 8, the price is at most the
  old unresolved square less high meetings at n, for K >= 8.
* quartz_criterion and quartz_iff. The cofinal sign question
  is still open. No global exclusion of cycles is assumed.

Thanks to Ryan Sandford for the unit-cost question and to the
community authors of the label, first-exit and common-orbit results.
-/

namespace CollatzConjecture.Ceiling.SharedArrowTable
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest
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

/-- Distances to the first missing arrow in a shared table. A
positive rank includes the arrow. The table stops at 8. -/
def Quartz (d : ℕ → ℕ) :=
  d 8 = 0 ∧ ∀ z, d z ≠ 0 → d (collatzStep z) + 1 = d z

def quartzEnd (d : ℕ → ℕ) (x : ℕ) := collatzStep^[d x] x

def quartzFoot (d : ℕ → ℕ) (x : ℕ) :=
  (range (d x + 1)).image (fun i => collatzStep^[i] x)

variable {r₀ : ℕ → ℕ}

lemma quartz_rank (p : Quartz r₀) (h : i ≤ r₀ x) :
    r₀ (collatzStep^[i] x) + i = r₀ x := by
  induction i with
  | zero => simp
  | succ i e =>
    have b := e (by omega)
    rw [Function.iterate_succ_apply']
    have a := p.2 (collatzStep^[i] x) (by omega)
    omega

lemma quartz_walk (x i : ℕ) (h : i ≤ r₀ x) :
    collatzStep^[i] x ∈ quartzFoot r₀ x :=
  mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩

lemma quartz_edge (x : ℕ) : quartzEnd r₀ x ∈ quartzFoot r₀ x :=
  quartz_walk x _ le_rfl

lemma quartz_path (h : z ∈ quartzFoot r₀ x) :
    ∃ i ≤ r₀ x, collatzStep^[i] x = z := by
  obtain ⟨i,u,v⟩ := mem_image.mp h
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp u),v⟩

lemma quartz_tail (p : Quartz r₀) (h : z ∈ quartzFoot r₀ x) :
    quartzEnd r₀ z = quartzEnd r₀ x ∧ quartzFoot r₀ z ⊆ quartzFoot r₀ x := by
  obtain ⟨i,u,rfl⟩ := quartz_path h
  have a := quartz_rank p u
  constructor
  · rw [quartzEnd,quartzEnd,← Function.iterate_add_apply,a]
  intro y v
  obtain ⟨j,b,rfl⟩ := quartz_path v
  rw [← Function.iterate_add_apply]
  exact quartz_walk _ _ (by omega)

lemma quartz_home (p : Quartz r₀) (x : ℕ) :
    (8 ∈ quartzFoot r₀ x) ↔ quartzEnd r₀ x = 8 := by
  constructor
  · intro h
    rw [← (quartz_tail p h).1,quartzEnd,p.1,Function.iterate_zero_apply]
  intro h
  exact h ▸ quartz_edge (r₀:=r₀) x

lemma quartz_known (r₀ : ℕ → ℕ) (x : ℕ) (h : quartzEnd r₀ x = 8) : One x :=
  pearl_known (r₀ x) x ⟨_,mem_range.mpr (Nat.lt_succ_self _),h⟩

end CollatzConjecture.Ceiling.SharedArrowTable

namespace CollatzConjecture.Ceiling.SharedArrowTable
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest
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

variable {r₀ : ℕ → ℕ}

def QuartzFirst (r₀ : ℕ → ℕ) (x y z : ℕ) :=
  ∃ i ≤ r₀ x, ∃ j ≤ r₀ y,
    collatzStep^[i] x = z ∧ collatzStep^[j] y = z ∧
    ∀ a < i, collatzStep^[a] x ∉ quartzFoot r₀ y

lemma quartz_overlap (p : Quartz r₀) (x y : ℕ) :
    (quartzFoot r₀ x ∩ quartzFoot r₀ y).Nonempty ↔ quartzEnd r₀ x = quartzEnd r₀ y := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨a,b⟩ := mem_inter.mp h
    exact (quartz_tail p a).1.symm.trans (quartz_tail p b).1
  intro h
  exact ⟨_,mem_inter.mpr ⟨quartz_edge x,by rw [h];exact quartz_edge y⟩⟩

lemma quartz_first (h : quartzEnd r₀ x = quartzEnd r₀ y) :
    ∃ z, QuartzFirst r₀ x y z := by
  have v : ∃ i, i ≤ r₀ x ∧ collatzStep^[i] x ∈ quartzFoot r₀ y :=
    ⟨r₀ x,le_rfl,by rw [← quartzEnd,h];exact quartz_edge y⟩
  obtain ⟨a,b⟩ := Nat.find_spec v
  obtain ⟨j,u,e⟩ := quartz_path b
  exact ⟨_,Nat.find v,a,j,u,rfl,e,fun k t s => Nat.find_min v t ⟨by omega,s⟩⟩

lemma quartz_inter (p : Quartz r₀) (h : QuartzFirst r₀ x y z) :
    quartzFoot r₀ x ∩ quartzFoot r₀ y = quartzFoot r₀ z := by
  obtain ⟨i,u,j,v,rfl,e,b⟩ := h
  have a := quartz_walk x i u
  refine Subset.antisymm ?_ (subset_inter (quartz_tail p a).2
    (quartz_tail p (e ▸ quartz_walk y j v : collatzStep^[i] x ∈ quartzFoot r₀ y)).2)
  intro w q
  obtain ⟨s,t⟩ := mem_inter.mp q
  obtain ⟨k,g,rfl⟩ := quartz_path s
  have l : i ≤ k := le_of_not_gt fun c => b _ c t
  have m := quartz_rank p u
  exact mem_image.mpr ⟨k-i,mem_range.mpr (by omega),by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel l]⟩

lemma quartz_high (h : QuartzFirst r₀ x y z) (v : K < z) :
    CoralMeet K (max (r₀ x) (r₀ y)) x y := by
  obtain ⟨i,a,j,b,rfl,g,t⟩ := h
  refine ⟨i,mem_range.mpr (by omega),j,mem_range.mpr (by omega),g.symm,v,?_⟩
  intro c u d w e
  have s := mem_range.mp w
  exact (t c (mem_range.mp u) (e.symm ▸ quartz_walk y d (by omega))).elim

end CollatzConjecture.Ceiling.SharedArrowTable

namespace CollatzConjecture.Ceiling.SharedArrowTable
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest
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

variable {r₀ : ℕ → ℕ}

lemma quartz_insert (p : Quartz r₀) (h : r₀ x ≠ 0) :
    quartzFoot r₀ x = insert x (quartzFoot r₀ (collatzStep x)) ∧
    x ∉ quartzFoot r₀ (collatzStep x) := by
  have v := p.2 x h
  constructor
  · ext z
    constructor
    · intro a
      obtain ⟨i,u,rfl⟩ := quartz_path a
      cases i with
      | zero => exact mem_insert_self _ _
      | succ i =>
        rw [Function.iterate_succ_apply]
        exact mem_insert_of_mem (quartz_walk _ _ (by omega))
    intro a
    rcases mem_insert.mp a with rfl|a
    · exact quartz_walk z 0 (Nat.zero_le _)
    obtain ⟨i,u,rfl⟩ := quartz_path a
    rw [← Function.iterate_succ_apply]
    exact quartz_walk _ _ (by omega)
  intro a
  obtain ⟨i,u,e⟩ := quartz_path a
  have d := quartz_rank p u
  rw [e] at d
  omega

noncomputable def quartzDiff (r₀ : ℕ → ℕ) (K z : ℕ) :=
  flag (z ≤ K) - flag (r₀ z ≠ 0 ∧ collatzStep z ≤ K)

lemma quartz_cancel (p : Quartz r₀) (K x : ℕ) :
    ∑ z ∈ quartzFoot r₀ x, quartzDiff r₀ K z = flag (x ≤ K) := by
  suffices ∀ n : ℕ, ∀ x, r₀ x ≤ n →
      ∑ z ∈ quartzFoot r₀ x, quartzDiff r₀ K z = flag (x ≤ K) from this _ x le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x h
    by_cases b : r₀ x = 0
    · have a : quartzFoot r₀ x = {x} := by simp [quartzFoot,b]
      rw [a,sum_singleton,quartzDiff,flag_no (show ¬(r₀ x ≠ 0 ∧ collatzStep x ≤ K) from fun e => e.1 b),sub_zero]
    obtain ⟨c,d⟩ := quartz_insert p b
    have e := p.2 x b
    rw [c,sum_insert d,ih _ (show r₀ (collatzStep x) < n by omega) _ le_rfl,quartzDiff]
    simp only [b,ne_eq,not_false_eq_true,true_and,sub_add_cancel]

lemma quartz_diff (r₀ : ℕ → ℕ) (h : 2*K < z) : quartzDiff r₀ K z = 0 := by
  have e : z ≤ 2*collatzStep z := by
    rw [collatzStep]
    split
    · rename_i f
      have := Nat.even_iff.mp f
      omega
    omega
  rw [quartzDiff,flag_no (show ¬z ≤ K by omega),flag_no (fun g => (show ¬collatzStep z ≤ K
    by omega) g.2),sub_zero]

end CollatzConjecture.Ceiling.SharedArrowTable

namespace CollatzConjecture.Ceiling.SharedArrowTable
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest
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

variable {r₀ : ℕ → ℕ}

noncomputable def quartzLow (r₀ : ℕ → ℕ) (K x y : ℕ) :=
  ∑ z ∈ quartzFoot r₀ x ∩ quartzFoot r₀ y, quartzDiff r₀ K z

noncomputable def quartzHigh (r₀ : ℕ → ℕ) (K x y : ℕ) :=
  flag (quartzEnd r₀ x = quartzEnd r₀ y) - quartzLow r₀ K x y

lemma quartz_scatter (p : Quartz r₀) (h : quartzEnd r₀ x ≠ quartzEnd r₀ y) (K : ℕ) :
    quartzHigh r₀ K x y = 0 := by
  have b := not_nonempty_iff_eq_empty.mp (mt (quartz_overlap p x y).mp h)
  rw [quartzHigh,flag_no h,quartzLow,b,sum_empty,sub_zero]

lemma quartz_head (p : Quartz r₀) (h : QuartzFirst r₀ x y z) (K : ℕ) :
    quartzHigh r₀ K x y = flag (K < z) := by
  have b : quartzEnd r₀ x = quartzEnd r₀ y :=
    (quartz_overlap p x y).mp (by rw [quartz_inter p h];exact ⟨_,quartz_edge z⟩)
  rw [quartzHigh,flag_yes b,quartzLow,quartz_inter p h,quartz_cancel p]
  rcases le_or_gt z K with r|r
  · rw [flag_yes r,flag_no r.not_gt,sub_self]
  rw [flag_no r.not_ge,flag_yes r,sub_zero]

lemma quartz_bounds (p : Quartz r₀) (K x y : ℕ) :
    0 ≤ quartzHigh r₀ K x y ∧
    quartzHigh r₀ K x y ≤ flag (CoralMeet K (max (r₀ x) (r₀ y)) x y) := by
  by_cases e : quartzEnd r₀ x = quartzEnd r₀ y
  · obtain ⟨z,h⟩ := quartz_first e
    rw [quartz_head p h]
    refine ⟨(flag_bounds _).1,?_⟩
    by_cases v : K < z
    · rw [flag_yes v,flag_yes (quartz_high h v)]
    rw [flag_no v]
    exact (flag_bounds _).1
  rw [quartz_scatter p e]
  exact ⟨le_rfl,(flag_bounds _).1⟩

noncomputable def quartzPay (r₀ : ℕ → ℕ) (K x y : ℕ) :=
  (1-flag (quartzEnd r₀ x = 8))*(1-flag (quartzEnd r₀ y = 8)) -
  quartzHigh r₀ K x y

lemma quartz_upper (p : Quartz r₀) (u : 4 < x) (v : 4 < y) (K : ℕ) :
    opalScore K (Common x y) ≤ quartzPay r₀ K x y :=
  (opal_upper (P:=fun z => quartzEnd r₀ z = 8) u v K _ (quartz_known r₀)).trans
    (sub_le_sub_left (quartz_bounds p K x y).2 _)

end CollatzConjecture.Ceiling.SharedArrowTable

namespace CollatzConjecture.Ceiling.SharedArrowTable
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest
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

variable {r₀ : ℕ → ℕ}

variable {r₁ : ℕ → ℕ}

lemma quartz_keep (p : Quartz r₁) (h : ∀ v, r₀ v ≤ r₁ v)
    (b : QuartzFirst r₀ x y z) : QuartzFirst r₁ x y z := by
  obtain ⟨i,u,j,v,rfl,e,a⟩ := b
  refine ⟨i,u.trans (h _),j,v.trans (h _),rfl,e,?_⟩
  intro t w q
  obtain ⟨s,m,g⟩ := quartz_path q
  have b₁ := quartz_rank p (u.trans (h _))
  have b₂ := quartz_rank p (v.trans (h _))
  have b₃ := quartz_rank p m
  have b₄ := quartz_rank p (w.le.trans (u.trans (h _)))
  rw [e] at b₂
  rw [g] at b₃
  exact a t w (mem_image.mpr ⟨s,mem_range.mpr (by omega),g⟩)

lemma quartz_credit_mono (p : Quartz r₀) (q : Quartz r₁)
    (h : ∀ v, r₀ v ≤ r₁ v) (K x y : ℕ) :
    quartzHigh r₀ K x y ≤ quartzHigh r₁ K x y := by
  by_cases b : quartzEnd r₀ x = quartzEnd r₀ y
  · obtain ⟨z,a⟩ := quartz_first b
    rw [quartz_head p a,quartz_head q (quartz_keep q h a)]
  rw [quartz_scatter p b]
  exact (quartz_bounds q K x y).1

lemma quartz_gain_mono (p : Quartz r₀) (q : Quartz r₁)
    (h : ∀ v, r₀ v ≤ r₁ v) (x : ℕ) :
    flag (quartzEnd r₀ x = 8) ≤ flag (quartzEnd r₁ x = 8) := by
  by_cases a : quartzEnd r₀ x = 8
  · have g := (quartz_home p x).mpr a
    obtain ⟨i,b,e⟩ := quartz_path g
    have d := (quartz_home q x).mp (e ▸ quartz_walk x i (b.trans (h _)))
    rw [flag_yes a,flag_yes d]
  rw [flag_no a]
  exact (flag_bounds _).1

theorem quartz_pay_mono (p : Quartz r₀) (q : Quartz r₁)
    (h : ∀ v, r₀ v ≤ r₁ v) (K x y : ℕ) :
    quartzPay r₁ K x y ≤ quartzPay r₀ K x y :=
  sub_le_sub (mul_le_mul (sub_le_sub_left (quartz_gain_mono p q h x) _)
    (sub_le_sub_left (quartz_gain_mono p q h y) _)
    (sub_nonneg.mpr (flag_bounds _).2) (sub_nonneg.mpr (flag_bounds _).2))
    (quartz_credit_mono p q h K x y)

end CollatzConjecture.Ceiling.SharedArrowTable

namespace CollatzConjecture.Ceiling.SharedArrowTable
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest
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

variable {r₀ : ℕ → ℕ}

noncomputable def quartzVisit (r₀ : ℕ → ℕ) (L t z : ℕ) :=
  foamRead L t (fun x => z ∈ quartzFoot r₀ x)

noncomputable def quartzList (r₀ : ℕ → ℕ) (L t K : ℕ) :=
  ∑ z ∈ range (2*K+1), quartzDiff r₀ K z * quartzVisit r₀ L t z ^ 2

lemma quartz_local (r₀ : ℕ → ℕ) (K x y : ℕ) :
    quartzLow r₀ K x y =
      ∑ z ∈ range (2*K+1), quartzDiff r₀ K z *
        (flag (z ∈ quartzFoot r₀ x) * flag (z ∈ quartzFoot r₀ y)) := by
  let S := quartzFoot r₀ x ∩ quartzFoot r₀ y
  let A := (range (2*K+1)).filter (· ∈ S)
  have e : ∑ z ∈ A, quartzDiff r₀ K z = quartzLow r₀ K x y := by
    refine sum_subset (fun z hz => (mem_filter.mp hz).2) ?_
    intro z b h
    exact quartz_diff _ (by
      by_contra! a
      exact h (mem_filter.mpr ⟨mem_range.mpr (by omega),b⟩))
  rw [← e,show A = (range (2*K+1)).filter (· ∈ S) from rfl,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  unfold S
  by_cases a : z ∈ quartzFoot r₀ x <;> by_cases b : z ∈ quartzFoot r₀ y <;>
    simp [a,b,flag]

theorem quartz_local_sum (r₀ : ℕ → ℕ) (L t K : ℕ) :
    pearlPair L t (quartzLow r₀ K) = quartzList r₀ L t K := by
  have v := funext (fun x => funext (quartz_local r₀ K x))
  rw [v,pearl_sum L t _ (fun z x y => quartzDiff r₀ K z *
    (flag (z ∈ quartzFoot r₀ x) * flag (z ∈ quartzFoot r₀ y)))]
  exact sum_congr rfl fun z _ => by rw [pearl_scale,pearl_product,sq]; rfl

end CollatzConjecture.Ceiling.SharedArrowTable

namespace CollatzConjecture.Ceiling.SharedArrowTable
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest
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

variable {r₀ : ℕ → ℕ}

def quartzSinks (r₀ : ℕ → ℕ) (L t : ℕ) :=
  (Ico (4*L) (sprayStop L t)).image (quartzEnd r₀)

noncomputable def quartzMass (r₀ : ℕ → ℕ) (L t s : ℕ) :=
  foamRead L t (fun x => quartzEnd r₀ x = s)

lemma quartz_diag (a : quartzEnd r₀ x ∈ S) (y : ℕ) :
    flag (quartzEnd r₀ x = quartzEnd r₀ y) =
      ∑ z ∈ S, flag (quartzEnd r₀ x = z)*flag (quartzEnd r₀ y = z) := by
  rw [sum_eq_single_of_mem _ a,flag_yes rfl,one_mul,eq_comm (a:=quartzEnd r₀ x)]
  intro z _ h
  rw [flag_no (Ne.symm h),zero_mul]

lemma quartz_bins (r₀ : ℕ → ℕ) (L t : ℕ) :
    pearlPair L t (fun x y => flag (quartzEnd r₀ x = quartzEnd r₀ y)) =
    ∑ z ∈ quartzSinks r₀ L t, quartzMass r₀ L t z ^ 2 := by
  let S := quartzSinks r₀ L t
  let g (z x y : ℕ) := flag (quartzEnd r₀ x = z)*flag (quartzEnd r₀ y = z)
  have e : pearlPair L t (fun x y => flag (quartzEnd r₀ x = quartzEnd r₀ y)) =
      pearlPair L t (fun x y => ∑ z ∈ S, g z x y) := by
    apply congrArg (sprayMean L t)
    ext y
    rw [spray_atoms,spray_atoms]
    exact sum_congr rfl fun x h =>
      congrArg (_ * ·) (quartz_diag (S:=S) (mem_image_of_mem _ h) y)
  rw [e,pearl_sum L t S g]
  refine sum_congr rfl fun z _ => ?_
  unfold g
  rw [pearl_product,sq]
  rfl

end CollatzConjecture.Ceiling.SharedArrowTable

namespace CollatzConjecture.Ceiling.SharedArrowTable
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest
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

variable {r₀ : ℕ → ℕ}

/-- Only one bin per endpoint and visiting masses through 2K
are used. Bins and visiting masses include the starting vertex. -/
noncomputable def quartzPrice (r₀ : ℕ → ℕ) (L t K : ℕ) :=
  (1-quartzMass r₀ L t 8)^2 -
    ((∑ z ∈ quartzSinks r₀ L t, quartzMass r₀ L t z ^ 2)-quartzList r₀ L t K)

lemma quartz_pair (r₀ : ℕ → ℕ) (l : 0 < L) (t K : ℕ) :
    quartzPrice r₀ L t K = pearlPair L t (quartzPay r₀ K) := by
  have g : 1-quartzMass r₀ L t 8 = sprayMean L t (fun x => 1-flag (quartzEnd r₀ x = 8)) := by
    rw [spray_minus,spray_one l,quartzMass,foamRead]
  unfold quartzPrice quartzPay quartzHigh
  rw [g,sq,pearl_sub,pearl_sub,pearl_product,quartz_bins,quartz_local_sum]

theorem quartz_finite (p : Quartz r₀) (l : 2 ≤ L) (t K : ℕ) :
    opalList K (foamVisits L t) ≤ quartzPrice r₀ L t K := by
  rw [← pearl_full,← opal_pair,pearlTest,quartz_pair _ (by omega : 0 < L)]
  simp only [flag_yes True.intro,one_mul]
  exact pearl_order L t fun x y u v => quartz_upper p (by omega) (by omega) K

theorem quartz_mono {r₁ : ℕ → ℕ} (p : Quartz r₀) (q : Quartz r₁)
    (h : ∀ v, r₀ v ≤ r₁ v) (l : 0 < L) (t K : ℕ) :
    quartzPrice r₁ L t K ≤ quartzPrice r₀ L t K := by
  rw [quartz_pair _ l,quartz_pair _ l]
  exact pearl_order L t fun x y _ _ => quartz_pay_mono p q h K x y

end CollatzConjecture.Ceiling.SharedArrowTable

namespace CollatzConjecture.Ceiling.SharedArrowTable
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest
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

variable {r₀ : ℕ → ℕ}

/-- Record n arrows per positive start, or stop at 8 if earlier.
This is a lower bound on the usable date, since suffixes are shared. -/
def QuartzCover (r₀ : ℕ → ℕ) (n x : ℕ) := n ≤ r₀ x ∨ quartzEnd r₀ x = 8

lemma quartz_due (p : Quartz r₀) (h : QuartzCover r₀ n x) :
    flag (PearlHit n x) ≤ flag (quartzEnd r₀ x = 8) := by
  by_cases a : PearlHit n x
  · have g : quartzEnd r₀ x = 8 := by
      rcases h with q|q
      · obtain ⟨i,u,v⟩ := a
        exact (quartz_home p x).mp (v ▸ quartz_walk x i ((Nat.le_of_lt_succ
          (mem_range.mp u)).trans q))
      exact q
    rw [flag_yes a,flag_yes g]
  rw [flag_no a]
  exact (flag_bounds _).1

lemma quartz_eight (n : ℕ) : collatzStep^[n] 8 ≤ 8 := by
  have v := (pearl_seen (n:=0) (x:=8) ⟨0,by decide,rfl⟩ (collatzStep^[n] 8)).mpr ⟨n,rfl⟩
  obtain ⟨i,u,e⟩ := v
  rw [← e]
  have h := mem_range.mp u
  interval_cases i <;> decide

lemma quartz_visit (h : QuartzCover r₀ n x) (q : i ∈ range (n+1))
    (v : 8 < collatzStep^[i] x) : i ≤ r₀ x := by
  have h₀ := mem_range.mp q
  rcases h with a|a
  · omega
  by_contra! e
  apply v.not_ge
  conv => lhs; rw [← Nat.sub_add_cancel e.le,Function.iterate_add_apply,← quartzEnd,a]
  exact quartz_eight _

lemma quartz_earlier (p : Quartz r₀) (a : QuartzCover r₀ n x) (b : QuartzCover r₀ n y)
    (k : 8 ≤ K) : flag (CoralMeet K n x y) ≤ quartzHigh r₀ K x y := by
  by_cases h : CoralMeet K n x y
  · rw [flag_yes h]
    obtain ⟨i,r,j,s,e,v,t⟩ := h
    have u := quartz_visit a r (k.trans_lt v)
    have w := quartz_visit b s (k.trans_lt (e ▸ v))
    have d := (quartz_overlap p x y).mp
      ⟨_,mem_inter.mpr ⟨quartz_walk x i u,mem_image.mpr ⟨j,mem_range.mpr (by omega),e.symm⟩⟩⟩
    obtain ⟨z,g⟩ := quartz_first d
    rw [quartz_head p g]
    suffices K < z by rw [flag_yes this]
    obtain ⟨m,c,l,q,rfl,f,o⟩ := g
    have l₀ : m ≤ i := le_of_not_gt fun h =>
      o i h (mem_image.mpr ⟨j,mem_range.mpr (by omega),e.symm⟩)
    rcases l₀.eq_or_lt with rfl|b₀
    · exact v
    have a₁ := quartz_rank p u
    have a₂ := quartz_rank p w
    have a₃ := quartz_rank p c
    have a₄ := quartz_rank p q
    rw [e] at a₁
    rw [f] at a₄
    exact t m (mem_range.mpr b₀) l (mem_range.mpr (by omega)) f.symm
  rw [flag_no h]
  exact (quartz_bounds p K x y).1

end CollatzConjecture.Ceiling.SharedArrowTable

namespace CollatzConjecture.Ceiling.SharedArrowTable
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest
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

variable {r₀ : ℕ → ℕ}

lemma quartz_cover_order {g h : ℕ → ℕ → ℝ}
    (c : ∀ x ∈ Ico (4*L) (sprayStop L t), 0 < sprayAtom L t x → QuartzCover r₀ n x)
    (b : ∀ x y, QuartzCover r₀ n x → QuartzCover r₀ n y → g x y ≤ h x y) :
    pearlPair L t g ≤ pearlPair L t h := by
  unfold pearlPair
  rw [spray_atoms,spray_atoms L t (fun y => sprayMean L t (fun x => h x y))]
  refine sum_le_sum fun y hy => ?_
  rcases (spray_atom_nn L t y).eq_or_lt with a|a
  · rw [← a,zero_mul,zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ a.le
  rw [spray_atoms,spray_atoms L t (fun x => h x y)]
  refine sum_le_sum fun x hx => ?_
  rcases (spray_atom_nn L t x).eq_or_lt with d|d
  · rw [← d,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (b x y (c x hx d) (c y hy a)) d.le

theorem quartz_stronger (p : Quartz r₀) (l : 0 < L) (k : 8 ≤ K)
    (c : ∀ x ∈ Ico (4*L) (sprayStop L t), 0 < sprayAtom L t x → QuartzCover r₀ n x) :
    quartzPrice r₀ L t K ≤ (1-foamRead L t (PearlHit n))^2-coralCredit L t n K := by
  have g : 1-foamRead L t (PearlHit n) = sprayMean L t (fun x => 1-flag (PearlHit n x)) := by
    rw [spray_minus,spray_one l,foamRead]
  rw [quartz_pair _ l,g,sq,← pearl_product,coralCredit,← pearl_sub]
  exact quartz_cover_order c fun x y u v =>
    sub_le_sub (mul_le_mul (sub_le_sub_left (quartz_due p u) _)
      (sub_le_sub_left (quartz_due p v) _)
      (sub_nonneg.mpr (flag_bounds _).2) (sub_nonneg.mpr (flag_bounds _).2))
      (quartz_earlier p u v k)

end CollatzConjecture.Ceiling.SharedArrowTable

namespace CollatzConjecture.Ceiling.SharedArrowTable
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest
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

variable {r₀ : ℕ → ℕ}

def QuartzFinite (r₀ : ℕ → ℕ) := ∃ H, ∀ x > H, r₀ x = 0

noncomputable def quartzTo (n x : ℕ) :=
  if h : ∃ i ∈ range (n+1), collatzStep^[i] x = 8 then Nat.find h else 0

lemma quartz_to (b : PearlHit n x) :
    quartzTo n x ≤ n ∧ collatzStep^[quartzTo n x] x = 8 ∧
      ∀ i ≤ n, collatzStep^[i] x = 8 → quartzTo n x ≤ i := by
  unfold PearlHit at b
  rw [quartzTo,dite_eq_left b]
  obtain ⟨i,u⟩ := Nat.find_spec b
  exact ⟨Nat.le_of_lt_succ (mem_range.mp i),u,
    fun j h v => Nat.find_min' b ⟨mem_range.mpr (by omega),v⟩⟩

lemma quartz_to_zero (h : quartzTo n x ≠ 0) : PearlHit n x := by
  by_contra b
  unfold PearlHit at b
  exact h (dite_eq_right b)

lemma quartz_table (n : ℕ) : Quartz (quartzTo n) := by
  constructor
  · exact Nat.eq_zero_of_le_zero ((quartz_to
      (show PearlHit n 8 from ⟨0,mem_range.mpr (by omega),rfl⟩)).2.2 0 (Nat.zero_le _) rfl)
  intro x h
  obtain ⟨a,b,c⟩ := quartz_to (quartz_to_zero h)
  have e : collatzStep^[quartzTo n x-1] (collatzStep x) = 8 := by
    rw [← Function.iterate_succ_apply,show (quartzTo n x-1).succ=quartzTo n x by omega,b]
  have z : PearlHit n (collatzStep x) := ⟨_,mem_range.mpr (by omega),e⟩
  obtain ⟨_,v,g⟩ := quartz_to z
  have t := g _ (by omega) e
  have d := c (quartzTo n (collatzStep x)+1) (by omega)
    (by rw [Function.iterate_succ_apply,v])
  omega

lemma quartz_small (n : ℕ) : QuartzFinite (quartzTo n) := by
  have v (x i : ℕ) : x ≤ 2^i*collatzStep^[i] x := by
    induction i generalizing x with
    | zero => simp
    | succ i e =>
      have a : x ≤ 2*collatzStep x := by
        rw [collatzStep]
        split
        · rename_i f
          have := Nat.even_iff.mp f
          omega
        omega
      rw [pow_succ',mul_assoc,Function.iterate_succ_apply]
      exact a.trans (Nat.mul_le_mul_left _ (e _))
  refine ⟨2^n*8,?_⟩
  intro x s
  by_contra b
  obtain ⟨t,e,_⟩ := quartz_to (quartz_to_zero b)
  have h := v x (quartzTo n x)
  rw [e] at h
  exact s.not_ge (h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) t)))

end CollatzConjecture.Ceiling.SharedArrowTable

namespace CollatzConjecture.Ceiling.SharedArrowTable
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest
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

variable {r₀ : ℕ → ℕ}

theorem quartz_magnet (p : DensityList f) (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ L ≥ 2^(401*t), ∀ K : ℕ,
    ∀ r₀ : ℕ → ℕ, Quartz r₀ → opalList K f ≤ quartzPrice r₀ L t K + B/(t:ℝ)^a := by
  obtain ⟨B,h,v⟩ := opal_magnet p a u
  refine ⟨B,h,?_⟩
  filter_upwards [v,eventually_ge_atTop 1] with t w q L l K r b
  have g : 2 ≤ L := le_trans (Nat.le_self_pow (by omega : 401*t ≠ 0) 2) l
  linarith only [quartz_finite b g t K,(abs_le.mp (w L l K)).1]

theorem quartz_criterion (h : ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ t ≥ A, ∃ L ≥ 2^(401*t),
    ∃ K ≥ A, ∃ r₀ : ℕ → ℕ, Quartz r₀ ∧ quartzPrice r₀ L t K ≤ ε) :
    ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  obtain ⟨b,p⟩ := density_list
  rw [← opal_test p]
  intro J
  by_contra! hJ
  obtain ⟨B,_,w⟩ := quartz_magnet p 1 (by decide)
  have e : Tendsto (fun t : ℕ => B/(t:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N,r⟩ := eventually_atTop.1 (w.and (e.eventually (gt_mem_nhds (half_pos hJ))))
  obtain ⟨t,a,L,l,K,k,f,b₀,g⟩ := h _ (half_pos hJ) (max J N)
  obtain ⟨i,u⟩ := r t (by omega)
  have v := i L l K f b₀
  rw [pow_one] at v
  have q : opalList J b ≤ opalList K b := opal_mono b (by omega : J ≤ K)
  change B/(t:ℝ) < opalList J b / 2 at u
  linarith only [v,g,q,u]

/-- Every proposed certificate can be taken to be a finite table.
Sharing suffixes is optional. Existence at unbounded scales is open. -/
theorem quartz_iff :
    (∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ↔
    ∀ A : ℕ, ∃ t ≥ A, ∃ L ≥ 2^(401*t), ∃ K ≥ A, ∃ r₀ : ℕ → ℕ,
      Quartz r₀ ∧ QuartzFinite r₀ ∧ quartzPrice r₀ L t K ≤ 0 := by
  constructor
  · intro h A
    let L : ℕ := max 2 (2^(401*A))
    have l : 2 ≤ L := le_max_left ..
    let S := Ico (4*L) (sprayStop L A)
    have v : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, PearlHit n x := by
      refine (eventually_all_finset S).mpr fun x p => ?_
      have a := (mem_Ico.mp p).1
      obtain ⟨i,u⟩ := CertifiedTargetMargin.at_eight (by omega : 4 < x) (h x (by omega))
      filter_upwards [eventually_ge_atTop i] with n q
      exact ⟨i,mem_range.mpr (by omega),u⟩
    obtain ⟨n,b,q⟩ := (v.and (pearl_settled l A h)).exists
    let K := max 8 A
    refine ⟨A,le_rfl,L,le_max_right ..,K,le_max_right ..,quartzTo n,quartz_table _,
      quartz_small _,?_⟩
    have d := quartz_stronger (quartz_table n) (by omega : 0 < L)
      (show 8 ≤ K from le_max_left ..) (n:=n) (t:=A)
      (fun x c _ => Or.inr (quartz_to (b x c)).2.1)
    rw [q,sub_self,zero_pow (by decide : 2 ≠ 0),zero_sub] at d
    refine d.trans (neg_nonpos.mpr ?_)
    rw [← pearl_zero L A,coralCredit]
    exact pearl_order L A fun _ _ _ _ => (flag_bounds _).1
  intro w
  refine quartz_criterion fun ε e A => ?_
  obtain ⟨t,a,L,l,K,k,r,b,_,g⟩ := w A
  exact ⟨t,a,L,l,K,k,r,b,g.trans e.le⟩

end CollatzConjecture.Ceiling.SharedArrowTable
