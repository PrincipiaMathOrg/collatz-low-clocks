import Collatz.Community.Ledger.AllComponentSquares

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
# Whole components minus positive parent balances count bare cycles

Use the ordinary graph on [1,H] with the sample [1,N], H >= N.
Take every ordered pair, including equal starts and pairs on a chain.

* tarn_row. Every pair contributes with the same weak sign at a
  fixed vertex. The positive part commutes with the sum over pairs.
* tarn_exact. Subtract the sum of the positive parent balances
  from the sum of the squares of component sample sizes. Exactly
  the pairs whose two paths stay inside and share only a cycle
  remain. No chain or diagonal exception is required.
* tarn_open. The signed parent total is the sum of component
  squares on the pieces with a missing arrow.
* tarn_bare, tarn_zero. On H=N divide the bare count by N^2. The
  limit is crestConstant^2 times the BareCycle probability, so it
  vanishes exactly for NoNontrivialCycle.
* tarn_gates. The FiniteAway probability splits into OtherFork
  and BareCycle. The cycle at 1 has a negligible bare contribution.

Uses the core and feed identities, the common-set law, and the
absolute balance limit of DiagonalVisibility. No assertion of
either open step.
-/

namespace CollatzConjecture.Ceiling.BareCycleBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw AllComponentSquares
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

/-- A parent of z reachable from z without leaving the box. -/
def TarnBack (H z : ℕ) := ∃ u, Inside H z u ∧ collatzStep u = z

lemma tarn_back (p : Inside H u v) (d : u ≠ v)
    (a : collatzStep u = z) (b : collatzStep v = z) : TarnBack H z := by
  obtain ⟨i,rfl,t⟩ := p
  have g : 0 < i := Nat.pos_of_ne_zero (fun e => d (by rw [e];rfl))
  refine ⟨_,?_,b⟩
  rw [← a]
  refine ⟨i-1,?_,?_⟩
  · rw [← Function.iterate_succ_apply,show (i-1).succ = i by omega]
  intro j l
  rw [← Function.iterate_succ_apply]
  exact t _ (by omega)

lemma tarn_plus (q : ¬TarnBack H z) (k : z ≤ H) (x y : ℕ) :
    0 ≤ net H x y z := by
  by_cases m : z ∈ core H x y
  case neg => exact (net_out k m).ge
  have l : (incoming (core H x y) z).card ≤ 1 := by
    refine card_le_one.mpr fun u hu v hv => ?_
    obtain ⟨r,a⟩ := mem_filter.mp hu
    obtain ⟨s,b⟩ := mem_filter.mp hv
    by_contra d
    rcases inside_order (mem_core.mp r).1 (mem_core.mp s).1 with g|g
    · exact q (tarn_back g d a b)
    exact q (tarn_back g (Ne.symm d) b a)
  rw [net,marked m,sub_nonneg]
  exact_mod_cast l

lemma tarn_minus (q : TarnBack H z) (k : z ≤ H) (x y : ℕ) :
    net H x y z ≤ 0 := by
  by_contra! h
  obtain ⟨m,e⟩ := Frontier.net_pos k h
  obtain ⟨u,v,b⟩ := q
  exact (card_pos.mpr ⟨u,mem_filter.mpr ⟨core_next m v,b⟩⟩).ne' e

theorem tarn_row (k : z ≤ H) (N : ℕ) :
    max (balanceAt N H z) 0 = ∑ t ∈ square N, max (net H t.1 t.2 z) 0 := by
  have e : balanceAt N H z = ∑ t ∈ square N, net H t.1 t.2 z := by
    simpa only [Frontier.flow,balanceAt,sum_singleton] using flow_pairs N H {z}
  rw [e]
  by_cases q : TarnBack H z
  · rw [max_eq_right (sum_nonpos fun t _ => tarn_minus q k t.1 t.2)]
    exact (sum_eq_zero fun t _ => max_eq_right (tarn_minus q k t.1 t.2)).symm
  rw [max_eq_left (sum_nonneg fun t _ => tarn_plus q k t.1 t.2)]
  exact sum_congr rfl fun t _ => (max_eq_left (tarn_plus q k t.1 t.2)).symm

end CollatzConjecture.Ceiling.BareCycleBalance

namespace CollatzConjecture.Ceiling.BareCycleBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw AllComponentSquares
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

lemma tarn_cut (H x y : ℕ) :
    (∑ z ∈ range (H+1), net H x y z) =
      flag (Join H x y ∧ OpenAt H x) := by
  by_cases m : Join H x y
  · by_cases s : Stays H x
    · have h : ¬(Join H x y ∧ OpenAt H x) := fun v => v.2 s
      rw [net_total,feed_closed s,sub_self,flag_no h]
    rw [net_total,← feed_open m s,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,
      flag_yes (show Join H x y ∧ OpenAt H x from ⟨m,s⟩)]
  have g : ¬(Join H x y ∧ OpenAt H x) := fun v => m v.1
  rw [flag_no g]
  exact sum_eq_zero fun z hz => net_out (Nat.le_of_lt_succ (mem_range.mp hz))
    fun f => m ⟨z,mem_core.mp f⟩

lemma tarn_closed (s : Stays H x) :
    (∑ z ∈ range (H+1), net H x y z) = 0 := by
  rw [net_total,feed_closed s,sub_self]

lemma tarn_inj (s : Stays H x) (t : Stays H y) (b : NoFork (Common x y)) :
    ∀ z ∈ range (H+1), net H x y z = 0 := by
  refine (sum_eq_zero_iff_of_nonneg ?_).mp (tarn_closed s)
  intro z hz
  by_cases u : z ∈ core H x y
  case neg => exact (net_out (Nat.le_of_lt_succ (mem_range.mp hz)) u).ge
  have v : (incoming (core H x y) z).card ≤ 1 := by
    rw [NoFork,← full_core s t] at b
    refine card_le_one.mpr fun p hp q hq => ?_
    obtain ⟨mp,ep⟩ := mem_filter.mp hp
    obtain ⟨mq,eq⟩ := mem_filter.mp hq
    exact b mp mq (ep.trans eq.symm)
  rw [net,marked u,sub_nonneg]
  exact_mod_cast v

lemma tarn_no_gain (s : Stays H x) (t : Stays H y)
    (b : ∀ z ∈ range (H+1), net H x y z ≤ 0) : NoFork (Common x y) := by
  have e := (sum_eq_zero_iff_of_nonpos b).mp (tarn_closed s)
  rw [NoFork,← full_core s t]
  intro p hp q hq d
  have m : p ∈ core H x y := hp
  have f : p ∈ feed (core H x y) (core H x y) := by rw [feed_closed s]; exact m
  have u := (mem_filter.mp f).2
  have v := e _ (core_limit H x y u)
  rw [net,marked u,sub_eq_zero] at v
  have w : (incoming (core H x y) (collatzStep p)).card ≤ 1 := by
    exact_mod_cast v.symm.le
  exact card_le_one.mp w p (mem_filter.mpr ⟨m,rfl⟩) q (mem_filter.mpr ⟨hq,d.symm⟩)

end CollatzConjecture.Ceiling.BareCycleBalance

namespace CollatzConjecture.Ceiling.BareCycleBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw AllComponentSquares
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

/-- The two paths meet inside a closed component, and their
common vertices form just the cycle. No chain exceptions are removed. -/
def TarnBare (H x y : ℕ) :=
  Stays H x ∧ Stays H y ∧ BareCycle (Common x y)

lemma tarn_one (h : ∃ z ∈ range (H+1), 0 < net H x y z) :
    (∑ z ∈ range (H+1), max (net H x y z) 0) = 1 := by
  obtain ⟨z,m,v⟩ := h
  have k := Nat.le_of_lt_succ (mem_range.mp m)
  obtain ⟨w,d⟩ := Frontier.net_pos k v
  rw [sum_eq_single_of_mem z m,max_eq_left v.le,net,marked w,d,Nat.cast_zero,sub_zero]
  intro a u b
  refine max_eq_right (le_of_not_gt fun t => b ?_)
  exact Frontier.net_pos_unique (Nat.le_of_lt_succ (mem_range.mp u)) k t v

lemma tarn_pair (H x y : ℕ) :
    flag (Join H x y) = (∑ z ∈ range (H+1), max (net H x y z) 0) +
      flag (TarnBare H x y) := by
  by_cases q : TarnBare H x y
  · obtain ⟨s,t,b⟩ := q
    obtain ⟨a,v⟩ := b.1
    rw [← full_core s t] at v
    have j : Join H x y := ⟨a,mem_core.mp v⟩
    rw [flag_yes j,flag_yes (show TarnBare H x y from ⟨s,t,b⟩),
      sum_eq_zero (fun z hz => by rw [tarn_inj s t b.2.2 z hz,max_self]),zero_add]
  rw [flag_no q,add_zero]
  by_cases j : Join H x y
  · rw [flag_yes j]
    refine (tarn_one ?_).symm
    by_contra! h
    by_cases s : Stays H x
    · have t := transfer_stays s j
      have m := common_nonempty.mpr j.same
      have f : (Common x y).Finite := by rw [← full_core s t];exact (core H x y).finite_toSet
      exact q ⟨s,t,m,f,tarn_no_gain s t h⟩
    have u := sum_nonpos h
    rw [tarn_cut,flag_yes (show Join H x y ∧ OpenAt H x from ⟨j,s⟩)] at u
    exact (by norm_num : ¬(1:ℝ) ≤ 0) u
  rw [flag_no j]
  refine (sum_eq_zero fun z hz => ?_).symm
  have d : z ∉ core H x y := fun m => j ⟨z,mem_core.mp m⟩
  rw [net_out (Nat.le_of_lt_succ (mem_range.mp hz)) d,max_self]

end CollatzConjecture.Ceiling.BareCycleBalance

namespace CollatzConjecture.Ceiling.BareCycleBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw AllComponentSquares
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

lemma tarn_square_row (N H a : ℕ) :
    fellShare N H a ^ 2 = (∑ t ∈ square N,
      flag (ridgeLabel H t.1 = a) * flag (ridgeLabel H t.2 = a))/(N:ℝ)^2 := by
  let f := fun x => flag (ridgeLabel H x = a)
  have u : fellShare N H a = (∑ x ∈ Icc 1 N, f x)/N := by
    rw [fellShare,fellGroup,← sum_boole]
    exact congrArg (· / (N:ℝ)) (sum_congr rfl fun x _ => by simp [f,flag])
  rw [u,div_pow,sq (∑ x ∈ Icc 1 N, f x),square_product f f N]

lemma tarn_mask (A : Finset ℕ) (g : x ≤ H) (h : y ≤ H) :
    (∑ a ∈ A, flag (ridgeLabel H x = a) * flag (ridgeLabel H y = a)) =
      flag (Join H x y ∧ ridgeLabel H x ∈ A) := by
  rw [← fell_join g h]
  by_cases q : ridgeLabel H x = ridgeLabel H y
  · rw [q]
    simp [flag]
  rw [sum_eq_zero]
  · simp [flag,q]
  intro a _
  by_cases t : ridgeLabel H x = a
  · rw [t] at q
    simp [flag,Ne.symm q]
  simp [flag,t]

theorem tarn_groups (u : N ≤ H) (Q : ℕ → Prop) :
    (∑ a ∈ fellList Q N, fellShare N H a ^ 2) =
      (∑ t ∈ square N, flag (Join H t.1 t.2 ∧ Q (ridgeLabel H t.1)))/(N:ℝ)^2 := by
  simp only [tarn_square_row]
  rw [← sum_div,sum_comm]
  congr 1
  refine sum_congr rfl fun t g => ?_
  have h := (mem_Icc.mp (mem_product.mp g).1).2
  have b := (mem_Icc.mp (mem_product.mp g).2).2
  have v := (ridge_below (Join.refl (h.trans u))).trans h
  rw [tarn_mask _ (h.trans u) (b.trans u)]
  simp only [fellList,mem_filter,mem_range,Nat.lt_succ_iff,v,true_and]

lemma tarn_stays (g : x ≤ H) : OpenAt H (ridgeLabel H x) ↔ OpenAt H x :=
  not_congr ⟨fun v => transfer_stays v (ridge_join g).symm,
    fun v => transfer_stays v (ridge_join g)⟩

end CollatzConjecture.Ceiling.BareCycleBalance

namespace CollatzConjecture.Ceiling.BareCycleBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw AllComponentSquares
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

noncomputable def tarnWeight (N H : ℕ) :=
  ∑ z ∈ range (H+1), max (balanceAt N H z) 0

noncomputable def tarnBare (N H : ℕ) :=
  ∑ t ∈ square N, flag (TarnBare H t.1 t.2)

lemma tarn_sum (N H : ℕ) :
    (∑ t ∈ square N, flag (Join H t.1 t.2)) = tarnWeight N H + tarnBare N H := by
  simp only [tarn_pair,sum_add_distrib,tarnBare]
  rw [sum_comm (s:=square N) (t:=range (H+1))]
  unfold tarnWeight
  exact congrArg (· + _) (sum_congr rfl fun z hz =>
    (tarn_row (Nat.le_of_lt_succ (mem_range.mp hz)) N).symm)

theorem tarn_exact (u : N ≤ H) :
    (∑ a ∈ fellList (fun _ => True) N, fellShare N H a^2) -
      tarnWeight N H / (N:ℝ)^2 = tarnBare N H / (N:ℝ)^2 := by
  rw [tarn_groups u]
  simp only [and_true,tarn_sum,add_div,add_sub_cancel_left]

theorem tarn_open (u : N ≤ H) :
    (∑ a ∈ fellList (OpenAt H) N, fellShare N H a^2) =
      Frontier.flow N H (range (H+1))/(N:ℝ)^2 := by
  rw [tarn_groups u,flow_pairs]
  congr 1
  refine sum_congr rfl fun t g => ?_
  have h := (mem_Icc.mp (mem_product.mp g).1).2
  rw [tarn_cut,propext (tarn_stays (h.trans u))]

lemma tarn_double (N H : ℕ) :
    2*tarnWeight N H = (∑ z ∈ range (H+1), |balanceAt N H z|) +
      Frontier.flow N H (range (H+1)) := by
  rw [tarnWeight,mul_sum,Frontier.flow,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  change 2 * max (balanceAt N H z) 0 = |balanceAt N H z| + balanceAt N H z
  rcases le_total (balanceAt N H z) 0 with l|l
  · rw [max_eq_right l,abs_of_nonpos l]
    ring
  rw [max_eq_left l,abs_of_nonneg l]
  ring

lemma tarn_excess (q : 8 ≤ H) (N : ℕ) :
    2*tarnWeight N H = excess H N H + 2*visits N H 8 ^ 2 +
      Frontier.flow N H (range (H+1)) := by
  have t : 4 ∈ range (H+1) := mem_range.mpr (by omega)
  rw [tarn_double,← add_sum_erase _ _ t,four_exact N q,abs_neg,
    abs_of_nonneg (sq_nonneg (visits N H 8)),excess]
  ring

end CollatzConjecture.Ceiling.BareCycleBalance

namespace CollatzConjecture.Ceiling.BareCycleBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw AllComponentSquares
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

lemma tarn_which (x y : ℕ) :
    flag (Common x y).Nonempty = flag (Common x y).Infinite +
      flag (OtherFork (Common x y)) + flag (8 ∈ Common x y) +
      flag (BareCycle (Common x y)) := by
  let s := Common x y
  have v : flag (¬NoFork s) = flag (OtherFork s) + flag (8 ∈ s) := by
    by_cases b : 8 ∈ s
    · have h : ¬OtherFork s := fun t => t.2 b
      rw [flag_yes (eight_forces_fork b),flag_no h,flag_yes b,zero_add]
    have h : OtherFork s = (¬NoFork s) := propext (by simp [OtherFork,b])
    rw [h,flag_no b,add_zero]
  change flag s.Nonempty = flag s.Infinite + flag (OtherFork s) + flag (8 ∈ s) +
    flag (BareCycle s)
  rw [add_assoc (flag s.Infinite),← v]
  by_cases a : s.Nonempty
  · rw [flag_yes a]
    by_cases i : s.Infinite
    · have q : ¬BareCycle s := fun t => i t.2.1
      rw [flag_yes i,flag_no (not_not.mpr (infinite_injective i)),flag_no q,add_zero,add_zero]
    rw [flag_no i,zero_add]
    by_cases d : NoFork s
    · rw [flag_no (not_not.mpr d),flag_yes (show BareCycle s from
        ⟨a,Set.not_infinite.mp i,d⟩),zero_add]
    rw [flag_yes d,flag_no (show ¬BareCycle s from fun h => d h.2.2),add_zero]
  have u : NoFork s := fun _ h => (a ⟨_,h⟩).elim
  have i : ¬s.Infinite := fun h => a h.nonempty
  have q : ¬BareCycle s := fun t => a t.1
  rw [flag_no a,flag_no i,flag_no (not_not.mpr u),flag_no q,add_zero,add_zero]

lemma tarn_visit (g : CommonLaw μ) (p : DensityList f) (z : ℕ) :
    μ (fun s => z ∈ s) = f z ^ 2 := by
  refine tendsto_nhds_unique (event_limit g (fun s => z ∈ s)) (((p z).pow 2).congr ?_)
  intro N
  exact (mean_visit N z).symm

theorem tarn_class (h : CommonLaw μ) (p : DensityList f) :
    μ Set.Nonempty = μ Set.Infinite + μ OtherFork + f 8 ^ 2 + μ BareCycle := by
  rw [← tarn_visit h p 8]
  have t := (((event_limit h Set.Infinite).add (event_limit h OtherFork)).add
    (event_limit h (fun s => 8 ∈ s))).add (event_limit h BareCycle)
  refine tendsto_nhds_unique (event_limit h Set.Nonempty) (t.congr ?_)
  intro N
  rw [← mean_add,← mean_add,← mean_add,mean,mean]
  simp only [tarn_which]

end CollatzConjecture.Ceiling.BareCycleBalance

namespace CollatzConjecture.Ceiling.BareCycleBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw AllComponentSquares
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

lemma tarn_flow (g : CommonLaw μ) :
    Tendsto (fun N => Frontier.flow N N (range (N+1))/(N:ℝ)^2) atTop
      (𝓝 (crestConstant^2 * μ Set.Infinite)) :=
  (fell_open g).congr fun _ => tarn_open le_rfl

theorem tarn_positive (g : CommonLaw μ) (p : DensityList f) :
    Tendsto (fun N => tarnWeight N N / (N:ℝ)^2) atTop
      (𝓝 (crestConstant^2 * (μ Set.Infinite + μ OtherFork + f 8 ^ 2))) := by
  have t := ((((diagonal_full p g).add
    (((diagonal_visit p 8).pow 2).const_mul 2)).add (tarn_flow g)).div_const 2)
  rw [show (crestConstant ^ 2 * obstruction μ + 2 * (crestConstant * f 8)^2 +
      crestConstant ^ 2 * μ Set.Infinite) / 2 =
      crestConstant ^ 2 * (μ Set.Infinite + μ OtherFork + f 8 ^ 2) by
        unfold obstruction; ring] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop 8] with N h
  rw [div_pow,← mul_div_assoc,← add_div,← add_div,← tarn_excess h]
  ring

theorem tarn_bare (g : CommonLaw μ) :
    Tendsto (fun N => tarnBare N N / (N:ℝ)^2) atTop
      (𝓝 (crestConstant^2 * μ BareCycle)) := by
  obtain ⟨f,p⟩ := density_list
  have t := (fell_all g).sub (tarn_positive g p)
  rw [tarn_class g p,mul_add,add_sub_cancel_left] at t
  exact t.congr fun N => tarn_exact le_rfl

theorem tarn_zero : Tendsto (fun N => tarnBare N N / (N:ℝ)^2) atTop (𝓝 0) ↔
    NoNontrivialCycle := by
  obtain ⟨μ,g⟩ := common_law
  rw [← g.bare_zero]
  have t := tarn_bare g
  constructor
  · intro h
    exact (mul_eq_zero.mp (tendsto_nhds_unique t h)).resolve_left (pow_ne_zero _ fell_pos.ne')
  intro u
  rwa [u,mul_zero] at t

end CollatzConjecture.Ceiling.BareCycleBalance

namespace CollatzConjecture.Ceiling.BareCycleBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility BulkComponentLaw AllComponentSquares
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

lemma tarn_home (g : CommonLaw μ) (p : DensityList f) :
    μ Set.Nonempty = μ FellAway + f 8 ^ 2 := by
  rw [CertifiedTargetMargin.same_density p,← tarn_visit g p 1]
  have t := (event_limit g FellAway).add (event_limit g (fun s => 1 ∈ s))
  refine tendsto_nhds_unique (event_limit g Set.Nonempty) (t.congr ?_)
  intro N
  rw [← mean_add,mean,mean]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  let s := Common v.1 v.2
  change flag (FellAway s) + flag (1 ∈ s) = flag s.Nonempty
  by_cases u : 1 ∈ s
  · have q : ¬FellAway s := fun h => h.2 u
    rw [flag_no q,flag_yes u,flag_yes (show s.Nonempty from ⟨1,u⟩),zero_add]
  rw [show FellAway s = s.Nonempty by exact propext (by simp [FellAway,u]),flag_no u,add_zero]

theorem tarn_gates (g : CommonLaw μ) :
    μ FiniteAway = μ OtherFork + μ BareCycle := by
  obtain ⟨f,p⟩ := density_list
  linarith only [fell_split g,tarn_home g p,tarn_class g p]

theorem tarn_away (g : CommonLaw μ) :
    μ FellAway = μ Set.Infinite + μ OtherFork + μ BareCycle := by
  rw [fell_split g,tarn_gates g,add_assoc]

theorem tarn_joint (g : CommonLaw μ) :
    Tendsto (fun N => fellScore N (fun a => a≠1) - tarnBare N N / (N:ℝ)^2) atTop
      (𝓝 (crestConstant^2 * (μ Set.Infinite + μ OtherFork))) := by
  have t := (fell_away g).sub (tarn_bare g)
  rwa [tarn_away g,mul_add,add_sub_cancel_right] at t

end CollatzConjecture.Ceiling.BareCycleBalance
