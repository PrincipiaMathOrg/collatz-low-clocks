import Collatz.Community.Ledger.BareCycleBalance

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
# Linear entrance counts on the finite ordinary graph

First part of n-16ba4bef50. Use starts in [1,N], ceiling H and visits
including the initial vertex. Extend the parent balance through 3H+1.

* gingham_square. The negative part of the quadratic balance at every
  vertex is the square of the positive parent excess of visit counts.
* gingham_source and gingham_linear. After erasing target 4 only odd
  m in (1,H] can contribute, at z = 3m+1. The count there is the
  positive part of c_m + c_{2z} - c_z. It is at most c_m.
* gingham_budget and gingham_loss. The sum of the linear counts
  is at most N when N <= H. A uniform cap C on omitted rows bounds
  the total loss of squares by C N for any selection of rows.
* gingham_all and gingham_outer. Total and exterior squares recover
  the positive parent sum minus c_8^2 and the ordinary open flow.
* gingham_escape, gingham_foreign, gingham_weighted. On H=N divide
  by N^2. The exterior and interior limits are the common-law masses
  of Infinite and OtherFork times crestConstant^2. Weighting the
  second list twice gives obstruction with this same factor.

Uses LocalVisitTests, BareCycleBalance and DiagonalVisibility. The
problem of bounding the largest entrance at large N remains open.
-/

namespace CollatzConjecture.Ceiling.LinearEntranceBalance
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility AllComponentSquares BareCycleBalance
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

/-- Linear excess of parent visits. The target may be above the ceiling. -/
noncomputable def ginghamBill (N H z : ℕ) :=
  max ((∑ u ∈ parents H z, visits N H u) - visits N H z) 0

lemma gingham_nonneg (N H z : ℕ) : 0 ≤ ginghamBill N H z := le_max_right _ _

lemma gingham_out (N : ℕ) (h : H < z) : visits N H z = 0 :=
  by
    unfold visits
    refine sum_eq_zero fun x _ => ?_
    exact Frontier.unmarked fun p => h.not_ge (inside_end (mem_path.mp p))

lemma gingham_edge (N H : ℕ) (k : z ≤ H) (t : collatzStep u = z) :
    visits N H u ≤ visits N H z := by
  by_cases a : u ≤ H
  · rw [← t] at k ⊢
    exact visits_mono N (Inside.step a k)
  rw [gingham_out N (lt_of_not_ge a)]
  exact visits_nonneg _ _ _

lemma gingham_double (N H z : ℕ) : visits N H (2*z) ≤ visits N H z := by
  by_cases k : z ≤ H
  · apply gingham_edge N H k
    simp [collatzStep]
  rw [gingham_out N (show H < 2*z by omega)]
  exact visits_nonneg _ _ _

lemma gingham_short (t : collatzStep u = z) : u ≤ 2*z := by
  simp only [collatzStep,Nat.even_iff] at t
  split at t <;> omega

lemma gingham_expand (N H z : ℕ) (F : ℝ → ℝ) (p : F 0 = 0) :
    (∑ u ∈ parents H z, F (visits N H u)) =
    ∑ u ∈ parents (2*z) z, F (visits N H u) := by
  refine sum_subset ?_ ?_
  · intro u e
    have t := (mem_filter.mp e).2
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (gingham_short t)),t⟩
  intro u e l
  have a : H < u := lt_of_not_ge fun b =>
    l (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le b),(mem_filter.mp e).2⟩)
  rw [gingham_out N a,p]

lemma gingham_parents (o : Odd x) :
    parents (2*(3*x+1)) (3*x+1) = {x,2*(3*x+1)} := by
  ext u
  simp only [parents,mem_filter,mem_range,mem_insert,mem_singleton,collatzStep,Nat.even_iff]
  have := Nat.odd_iff.mp o
  split <;> omega

theorem gingham_linear (N H : ℕ) (o : Odd x) :
    ginghamBill N H (3*x+1) =
      max (visits N H x + visits N H (2*(3*x+1)) - visits N H (3*x+1)) 0 := by
  have a := gingham_expand N H (3*x+1) (fun v => v) rfl
  rw [ginghamBill,a,gingham_parents o,sum_pair (show x ≠ 2*(3*x+1) by omega)]

lemma gingham_cap (N H : ℕ) (o : Odd x) :
    ginghamBill N H (3*x+1) ≤ visits N H x := by
  rw [gingham_linear N H o]
  exact max_le (by linarith [gingham_double N H (3*x+1)]) (visits_nonneg _ _ _)

end CollatzConjecture.Ceiling.LinearEntranceBalance

namespace CollatzConjecture.Ceiling.LinearEntranceBalance
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility AllComponentSquares BareCycleBalance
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

lemma gingham_single (N H : ℕ) (g : ¬∃ x, Odd x ∧ z = 3*x+1) :
    ginghamBill N H z = 0 ∧ 0 ≤ balanceAt N H z := by
  have t : parents (2*z) z = {2*z} := by
    ext u
    simp only [parents,mem_filter,mem_range,mem_singleton,collatzStep,Nat.even_iff]
    split
    · omega
    have d : 3*u+1 ≠ z := fun e => g ⟨u,Nat.odd_iff.mpr (by omega),e.symm⟩
    omega
  have a := gingham_expand N H z (fun v => v) rfl
  have b := gingham_expand N H z (fun v => v^2) (by norm_num)
  have d := gingham_double N H z
  rw [ginghamBill,balanceAt,a,b,t,sum_singleton,sum_singleton,max_eq_right (sub_nonpos.mpr d)]
  exact ⟨rfl,sub_nonneg.mpr (pow_le_pow_left₀ (visits_nonneg _ _ _) d _)⟩

lemma gingham_plain (N : ℕ) (k : z ≤ H) (h : ¬TarnBack H z) :
    ginghamBill N H z = 0 ∧ 0 ≤ balanceAt N H z := by
  constructor
  · apply max_eq_right
    apply sub_nonpos.mpr
    unfold visits
    rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [parent_marks (Frontier.path_limit H x)]
    have t := tarn_plus h k x x
    simpa only [net,core,inter_self,sub_nonneg] using t
  have e : balanceAt N H z = ∑ t ∈ square N, net H t.1 t.2 z := by
    simpa only [Frontier.flow,balanceAt,sum_singleton] using flow_pairs N H {z}
  rw [e]
  exact sum_nonneg fun t _ => tarn_plus h k t.1 t.2

lemma gingham_back (N : ℕ) (k : 3*x+1 ≤ H) (h : TarnBack H (3*x+1)) (o : Odd x) :
    visits N H x = visits N H (3*x+1) ∨
    visits N H (2*(3*x+1)) = visits N H (3*x+1) := by
  obtain ⟨u,d,t⟩ := h
  have e := le_antisymm (gingham_edge N H k t) (visits_mono N d)
  have a : u ∈ parents (2*(3*x+1)) (3*x+1) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (gingham_short t)),t⟩
  rw [gingham_parents o,mem_insert,mem_singleton] at a
  rcases a with rfl|rfl
  · exact Or.inl e
  exact Or.inr e

/-- At every vertex, including all exits, the negative square balance is an
    exact square of a linear count. -/
theorem gingham_square (N H z : ℕ) :
    ginghamBill N H z ^ 2 = max (-balanceAt N H z) 0 := by
  by_cases a : ∃ x, Odd x ∧ z = 3*x+1
  case neg =>
    obtain ⟨e,b⟩ := gingham_single N H a
    rw [e,max_eq_right (neg_nonpos.mpr b),zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨x,o,rfl⟩ := a
  by_cases d : 3*x+1 ≤ H ∧ ¬TarnBack H (3*x+1)
  · obtain ⟨e,b⟩ := gingham_plain N d.1 d.2
    rw [e,max_eq_right (neg_nonpos.mpr b),zero_pow (by decide : 2 ≠ 0)]
  have t : visits N H x = visits N H (3*x+1) ∨
      visits N H (2*(3*x+1)) = visits N H (3*x+1) := by
    by_cases k : 3*x+1 ≤ H
    · exact gingham_back N k (by by_contra l;exact d ⟨k,l⟩) o
    right
    rw [gingham_out N (show H < 2*(3*x+1) by omega),gingham_out N (lt_of_not_ge k)]
  have b := gingham_expand N H (3*x+1) (fun v => v^2) (by norm_num)
  rw [gingham_linear N H o,balanceAt,b,gingham_parents o,
    sum_pair (show x ≠ 2*(3*x+1) by omega)]
  rcases t with e|e
  · rw [e,add_sub_cancel_left,sub_add_cancel_left,neg_neg,
      max_eq_left (visits_nonneg _ _ _),max_eq_left (sq_nonneg _)]
  rw [e,add_sub_cancel_right,sub_add_cancel_right,neg_neg,
    max_eq_left (visits_nonneg _ _ _),max_eq_left (sq_nonneg _)]

end CollatzConjecture.Ceiling.LinearEntranceBalance

namespace CollatzConjecture.Ceiling.LinearEntranceBalance
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility AllComponentSquares BareCycleBalance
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

/-- Enough room to reinsert every outgoing ordinary edge. -/
def ginghamRange (H : ℕ) := range (3*H+2)

lemma gingham_include (H : ℕ) : range (H+1) ⊆ ginghamRange H :=
  range_mono (by omega)

lemma gingham_shift (N H : ℕ) (F : ℝ → ℝ) (p : F 0 = 0) :
    (∑ z ∈ ginghamRange H, ∑ u ∈ parents H z, F (visits N H u)) =
    ∑ z ∈ ginghamRange H, F (visits N H z) := by
  have a : ∀ u ∈ range (H+1), collatzStep u ∈ ginghamRange H := by
    intro u e
    have := mem_range.mp e
    rw [ginghamRange,mem_range,collatzStep]
    split <;> omega
  unfold parents
  rw [sum_fiberwise_of_maps_to a]
  refine sum_subset (gingham_include H) fun z _ b => ?_
  rw [mem_range] at b
  rw [gingham_out N (show H < z by omega),p]

lemma gingham_zero (N H : ℕ) : (∑ z ∈ ginghamRange H, balanceAt N H z) = 0 := by
  unfold balanceAt
  rw [sum_sub_distrib,gingham_shift N H (fun c => c^2) (by norm_num),sub_self]

lemma gingham_cost (N H z : ℕ) : ginghamBill N H z ≤ entrances N H z := by
  have a : 0 ≤ mark (Icc 1 N) z := by
    unfold mark flag
    split <;> norm_num
  apply max_le
  · unfold entrances
    gcongr
    exact le_add_of_nonneg_right a
  by_cases k : z ≤ H
  · rw [entry_column]
    exact sum_nonneg fun _ _ => Frontier.surplus_nonneg k
  rw [entrances,gingham_out N (lt_of_not_ge k),sub_zero]
  exact add_nonneg (sum_nonneg fun _ _ => visits_nonneg _ _ _) a

/-- All positive excesses, including those outside the box, cost at most N. -/
theorem gingham_budget (k : N ≤ H) :
    (∑ z ∈ ginghamRange H, ginghamBill N H z) ≤ (N:ℝ) := by
  have a : (∑ z ∈ ginghamRange H, mark (Icc 1 N) z) = (N:ℝ) := by
    have l : Icc 1 N ⊆ ginghamRange H := by
      intro z p
      have := (mem_Icc.mp p).2
      exact mem_range.mpr (by omega)
    rw [← sum_subset l (fun z _ b => Frontier.unmarked b)]
    simp [sum_congr rfl (fun z (b : z ∈ Icc 1 N) => marked b)]
  refine (sum_le_sum (s:=ginghamRange H) (fun z _ => gingham_cost N H z)).trans ?_
  unfold entrances
  rw [sum_sub_distrib,sum_add_distrib,gingham_shift N H (fun c => c) rfl,a,add_sub_cancel_left]

lemma gingham_nonpos (N : ℕ) (h : H < z) : balanceAt N H z ≤ 0 := by
  rw [balanceAt,gingham_out N h,zero_pow (by decide : 2 ≠ 0),sub_nonpos]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem gingham_total (N H : ℕ) :
    (∑ z ∈ ginghamRange H, ginghamBill N H z ^ 2) = tarnWeight N H := by
  have a : ∀ z, ginghamBill N H z ^ 2 =
      max (balanceAt N H z) 0 - balanceAt N H z := by
    intro z
    rw [gingham_square]
    rcases le_total (balanceAt N H z) 0 with l|l
    · rw [max_eq_right l,max_eq_left (neg_nonneg.mpr l),zero_sub]
    rw [max_eq_left l,max_eq_right (neg_nonpos.mpr l),sub_self]
  simp only [a,sum_sub_distrib,gingham_zero,sub_zero,tarnWeight]
  symm
  refine sum_subset (gingham_include H) (fun z _ b => ?_)
  rw [mem_range] at b
  exact max_eq_right (gingham_nonpos _ (by omega))

end CollatzConjecture.Ceiling.LinearEntranceBalance

namespace CollatzConjecture.Ceiling.LinearEntranceBalance
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility AllComponentSquares BareCycleBalance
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

/-- Exclude the entrance at 4. -/
def ginghamRows (H : ℕ) := (ginghamRange H).erase 4
def ginghamOuter (H : ℕ) := (ginghamRows H).filter (fun z => H < z)
def ginghamInner (H : ℕ) := (ginghamRows H).filter (fun z => z ≤ H)
noncomputable def ginghamSum (N H : ℕ) (S : Finset ℕ) :=
  ∑ z ∈ S, ginghamBill N H z ^ 2

theorem gingham_all (N : ℕ) (k : 8 ≤ H) :
    ginghamSum N H (ginghamRows H) = tarnWeight N H - visits N H 8 ^ 2 := by
  have t : 4 ∈ ginghamRange H := mem_range.mpr (by omega)
  rw [← gingham_total N H,← add_sum_erase _ _ t,gingham_square,four_exact N k,
    neg_neg,max_eq_left (sq_nonneg _),add_sub_cancel_left]
  rfl

theorem gingham_outer (N : ℕ) (k : 4 ≤ H) :
    ginghamSum N H (ginghamOuter H) = Frontier.flow N H (range (H+1)) := by
  have e : ginghamOuter H = ginghamRange H \ range (H+1) := by
    ext z
    simp only [ginghamOuter,ginghamRows,ginghamRange,mem_filter,mem_erase,Finset.mem_sdiff,mem_range]
    omega
  have a : (∑ z ∈ ginghamOuter H, balanceAt N H z) +
      (∑ z ∈ range (H+1), balanceAt N H z) = 0 := by
    rw [e,sum_sdiff (gingham_include H),gingham_zero]
  have b : ginghamSum N H (ginghamOuter H) = -∑ z ∈ ginghamOuter H, balanceAt N H z := by
    rw [ginghamSum,← sum_neg_distrib]
    refine sum_congr rfl fun z t => ?_
    rw [gingham_square,max_eq_left (neg_nonneg.mpr (gingham_nonpos N (mem_filter.mp t).2))]
  rw [b]
  exact neg_eq_iff_add_eq_zero.mpr a

theorem gingham_split (N H : ℕ) :
    ginghamSum N H (ginghamOuter H) + ginghamSum N H (ginghamInner H) =
      ginghamSum N H (ginghamRows H) := by
  simpa only [ginghamSum,ginghamOuter,ginghamInner,not_lt] using
    sum_filter_add_sum_filter_not (ginghamRows H) (fun z => H < z)
      (fun z => ginghamBill N H z ^ 2)

theorem gingham_inner (N : ℕ) (k : 8 ≤ H) :
    ginghamSum N H (ginghamInner H) =
      tarnWeight N H - visits N H 8 ^ 2 - Frontier.flow N H (range (H+1)) := by
  rw [← gingham_all N k,← gingham_split,gingham_outer N (by omega),add_sub_cancel_left]

end CollatzConjecture.Ceiling.LinearEntranceBalance

namespace CollatzConjecture.Ceiling.LinearEntranceBalance
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility AllComponentSquares BareCycleBalance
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → Prop}


lemma gingham_source (p : z ∈ ginghamRows H) (q : 0 < ginghamBill N H z) :
    ∃ x, Odd x ∧ 1 < x ∧ x ≤ H ∧ z = 3*x+1 := by
  by_cases a : ∃ x, Odd x ∧ z = 3*x+1
  case neg => exact False.elim (q.ne' (gingham_single N H a).1)
  obtain ⟨x,o,rfl⟩ := a
  have t := (mem_erase.mp p).1
  have b := Nat.odd_iff.mp o
  refine ⟨x,o,by omega,?_,rfl⟩
  by_contra! h
  have k := q.trans_le (gingham_cap N H o)
  rw [gingham_out N h] at k
  exact lt_irrefl _ k

lemma gingham_limit (g : CommonLaw μ) :
    Tendsto (fun N => ginghamSum N N (ginghamRows N) / (N:ℝ)^2) atTop
      (𝓝 (crestConstant^2 * (μ Set.Infinite + μ OtherFork))) := by
  obtain ⟨f,p⟩ := density_list
  have a := (tarn_positive g p).sub ((diagonal_visit p 8).pow 2)
  rw [show crestConstant^2 * (μ Set.Infinite + μ OtherFork + f 8 ^ 2) -
      (crestConstant * f 8)^2 = crestConstant^2 * (μ Set.Infinite + μ OtherFork)
      by ring] at a
  refine a.congr' ?_
  filter_upwards [eventually_ge_atTop 8] with N h
  rw [div_pow,← sub_div,gingham_all N h]

theorem gingham_escape (g : CommonLaw μ) :
    Tendsto (fun N => ginghamSum N N (ginghamOuter N) / (N:ℝ)^2) atTop
      (𝓝 (crestConstant^2 * μ Set.Infinite)) := by
  refine (tarn_flow g).congr' ?_
  filter_upwards [eventually_ge_atTop 4] with N h
  rw [gingham_outer N h]

theorem gingham_foreign (g : CommonLaw μ) :
    Tendsto (fun N => ginghamSum N N (ginghamInner N) / (N:ℝ)^2) atTop
      (𝓝 (crestConstant^2 * μ OtherFork)) := by
  have a := (gingham_limit g).sub (gingham_escape g)
  rw [mul_add,add_sub_cancel_left] at a
  exact a.congr fun N => by rw [← sub_div,← gingham_split,add_sub_cancel_left]

theorem gingham_weighted (g : CommonLaw μ) :
    Tendsto (fun N => (ginghamSum N N (ginghamOuter N) +
      2 * ginghamSum N N (ginghamInner N)) / (N:ℝ)^2) atTop
      (𝓝 (crestConstant^2 * obstruction μ)) := by
  have a := (gingham_escape g).add ((gingham_foreign g).const_mul 2)
  rw [show crestConstant ^ 2 * μ Set.Infinite + 2 * (crestConstant ^ 2 * μ OtherFork) =
      crestConstant ^ 2 * obstruction μ by unfold obstruction; ring] at a
  exact a.congr fun N => by rw [← mul_div_assoc,← add_div]

end CollatzConjecture.Ceiling.LinearEntranceBalance

namespace CollatzConjecture.Ceiling.LinearEntranceBalance
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility AllComponentSquares BareCycleBalance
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

lemma gingham_mono (N H : ℕ) (s : A ⊆ S) :
    ginghamSum N H A ≤ ginghamSum N H S :=
  sum_le_sum_of_subset_of_nonneg s fun _ _ _ => sq_nonneg _

lemma gingham_charge (k : N ≤ H) (s : S ⊆ ginghamRange H)
    (b : 0 ≤ C) (p : ∀ z ∈ S, ginghamBill N H z ≤ C) :
    ginghamSum N H S ≤ C * N := by
  calc
    _ ≤ C * ∑ z ∈ S, ginghamBill N H z := by
      rw [mul_sum]
      exact sum_le_sum fun z t => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (p z t) (gingham_nonneg ..)
    _ ≤ C * N := mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg s
      fun _ _ _ => gingham_nonneg ..).trans (gingham_budget k)) b

/-- Uniform loss for a list of labels selected independently of the visits. -/
theorem gingham_loss (k : N ≤ H) (s : S ⊆ ginghamRange H) (a : A ⊆ S)
    (b : 0 ≤ C) (p : ∀ z ∈ S, z ∉ A → ginghamBill N H z ≤ C) :
    0 ≤ ginghamSum N H S - ginghamSum N H A ∧
    ginghamSum N H S - ginghamSum N H A ≤ C * N := by
  refine ⟨sub_nonneg.mpr (gingham_mono N H a),?_⟩
  have t := gingham_charge k (sdiff_subset.trans s : S \ A ⊆ ginghamRange H)
    b (fun z hz => p z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
  simpa only [ginghamSum,sum_sdiff_eq_sub a] using t

lemma gingham_member (N H : ℕ) (h : z ∈ S) :
    ginghamBill N H z ^ 2 ≤ ginghamSum N H S := by
  simpa only [ginghamSum,sum_singleton] using
    gingham_mono N H (singleton_subset_iff.mpr h)

end CollatzConjecture.Ceiling.LinearEntranceBalance
