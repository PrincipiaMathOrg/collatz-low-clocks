import Collatz.Community.Ledger.EntrancePeakBounds
import Collatz.Community.Ledger.UniformLandingFloor
import Collatz.Community.Ledger.FirstEntranceSquare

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
# Polynomial comparison at one ceiling, with no restriction on time

The two-sided peak assertion of n-dcd4518e54. Use the same
two Boolean choices and the unnormalized count P of
EntrancePeakBounds. A start is good in the exterior version
if it stays at most N forever. In the full version it must
also reach 1. No orbit or cycle hypothesis.

* saxony_upper. If r <= N and all positive starts strictly
  below r are good, then P^70 r <= C N^70.
* jersey_lower. If any positive x fails at N >= 64, then
  N <= C x^101 P. In particular use the least such r for x.

For the upper, count both parents over an opening of 140n
shortcut steps, with a low cutoff at 2^(350n). For the lower,
three lifts give a nonperiodic odd unit y <= 21x. At scale
A y <= 2^(25n), UniformLandingFloor and FirstEntranceSquare
give a supply of marked starts of order at least 2^(-35n)
in a suitable sample. The small-sample bound of
EntrancePeakBounds takes the floor at 2^(2450n).
This proof uses the existing odd lifts of CertifiedTargetMargin.
It makes no numerical assertion about the constants.
-/

namespace CollatzConjecture.Ceiling.LeastFailurePeak
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw UpperTargetMaximal EntrancePeakBounds UniformLandingFloor PassageCount UniformPassagePower FirstEntranceSquare
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma raised_noncyclic (o : Odd x) (q : Cyclic x) : ¬Cyclic (raised x) :=
  fun p => (q.door o).1 (p.forward ⟨2,raised_path x⟩)

lemma raised_twice_noncyclic (o : Odd x) (q : Cyclic x) :
    ¬Cyclic (raised (raised x)) := by
  intro p
  have v : Cyclic (entrance (raised x)) := p.forward ⟨2,raised_path _⟩
  have t : collatzStep^[2] (entrance (raised x)) = entrance x := by
    rw [Function.iterate_succ_apply,entrance_step (raised_odd x),← Function.iterate_succ_apply,
      raised_path]
  exact (q.door o).1 (v.forward ⟨2,t⟩)

end CollatzConjecture.Ceiling.LeastFailurePeak

namespace CollatzConjecture.Ceiling.LeastFailurePeak
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw UpperTargetMaximal EntrancePeakBounds UniformLandingFloor PassageCount UniformPassagePower FirstEntranceSquare
open SquareRootClock (DepthBound)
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

/-- Keep the two parents distinct from the original list in
the size recurrence. This permits 3/4 of the trit logarithm
in the shortcut clock. -/
lemma saxony_tree (S : Finset ℕ) (j : ℕ) :
    (taffetaPre S j).card + S.card ≤ 2^(j+1)*S.card := by
  induction j with
  | zero => simp [taffetaPre,two_mul]
  | succ j ih =>
    have e : (∑ z ∈ taffetaPre S j, ({2*z,(z-1)/3} : Finset ℕ).card)
        ≤ (taffetaPre S j).card * 2 := by
      simpa using sum_le_sum (s:=taffetaPre S j) (fun z _ =>
        show ({2*z,(z-1)/3} : Finset ℕ).card ≤ 2 from
          (card_insert_le ..).trans (by simp))
    rw [taffetaPre,pow_succ (n:=j+1),mul_right_comm _ 2]
    have g := Nat.add_le_add_right ((card_union_le S _).trans
      (Nat.add_le_add (le_refl _) (card_biUnion_le.trans e))) S.card
    exact g.trans (by omega)

end CollatzConjecture.Ceiling.LeastFailurePeak

namespace CollatzConjecture.Ceiling.LeastFailurePeak
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw UpperTargetMaximal EntrancePeakBounds UniformLandingFloor PassageCount UniformPassagePower FirstEntranceSquare
open SquareRootClock (DepthBound)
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

theorem saxony_test :
    ∃ B : ℝ, 0 < B ∧ ∀ h k N : ℕ, 1 ≤ h → ∀ full : Bool,
      (∀ y, 0 < y → y ≤ 2^h → SilesiaGood full N y) →
        silesiaPeak full N ≤ 2^(2*k+1)+(480*crestRatio^k+B/2^(5*(h/350)))*N := by
  obtain ⟨B,p,b⟩ := fustian_avoid
  refine ⟨B,p,fun h k N u full a => ?_⟩
  have r : 0 < crestRatio := by norm_num [crestRatio]
  refine silesia_upper (by positivity) fun z v => ?_
  let A := (crestRows N N k).filter (fun x => 0 < velvetAt N x z)
  have t : A ⊆ Icc 1 N := (filter_subset ..).trans (filter_subset ..)
  have l := b h k N N u A t fun x m =>
    ⟨(mem_filter.mp (mem_filter.mp m).1).2,silesia_charge a (t m) v (mem_filter.mp m).2⟩
  rw [velvet_column]
  refine (sum_le_sum fun x m => silesia_row v m k).trans ?_
  rw [sum_add_distrib,taffeta_marker t]
  refine add_le_add ((taffeta_mark_le ..).trans ?_) l
  have e : (taffetaPre {z} (2*k)).card ≤ 2^(2*k+1) := by
    simpa using (Nat.le_add_right _ _).trans (saxony_tree {z} (2*k))
  exact_mod_cast e

end CollatzConjecture.Ceiling.LeastFailurePeak

namespace CollatzConjecture.Ceiling.LeastFailurePeak
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw UpperTargetMaximal EntrancePeakBounds UniformLandingFloor PassageCount UniformPassagePower FirstEntranceSquare
open SquareRootClock (DepthBound)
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

lemma saxony_ratio (n : ℕ) : crestRatio^(28*n) ≤ 1/2^n := by
  have t : crestRatio^28 ≤ 1/2 := by norm_num [crestRatio]
  have u : 0 ≤ crestRatio := by norm_num [crestRatio]
  rw [pow_mul]
  simpa only [div_pow,one_pow] using pow_le_pow_left₀ (by positivity) t n

theorem saxony_dyadic :
    ∃ B : ℝ, 0 < B ∧ ∀ n N : ℕ, 1 ≤ n → 2^(350*n) ≤ N → ∀ full : Bool,
      (∀ y, 0 < y → y ≤ 2^(350*n) → SilesiaGood full N y) →
        silesiaPeak full N * 2^(5*n) ≤ B*N := by
  obtain ⟨B,p,b⟩ := saxony_test
  refine ⟨1+480+B,by positivity,fun n N u a full g => ?_⟩
  have v := b (350*n) (28*(5*n)) N (by omega) full g
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 350)] at v
  have d : (2:ℝ)^(2*(28*(5*n))+1)*2^(5*n) ≤ N := by
    rw [← pow_add]
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2)
      (show 2*(28*(5*n))+1+5*n ≤ 350*n by omega)).trans a
  have e : (480*crestRatio^(28*(5*n))+B/2^(5*n))*N*2^(5*n) ≤ (480+B)*N := by
    have r := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^(5*n))).mp (saxony_ratio (5*n))
    rw [mul_right_comm,add_mul,mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith only [r]) (by positivity)
  have f := mul_le_mul_of_nonneg_right v (show 0 ≤ (2:ℝ)^(5*n) by positivity)
  linarith only [f,e,d]

end CollatzConjecture.Ceiling.LeastFailurePeak

namespace CollatzConjecture.Ceiling.LeastFailurePeak
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw UpperTargetMaximal EntrancePeakBounds UniformLandingFloor PassageCount UniformPassagePower FirstEntranceSquare
open SquareRootClock (DepthBound)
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

lemma saxony_cap (N : ℕ) (full : Bool) : silesiaPeak full N ≤ N := by
  apply silesia_upper (by positivity)
  intro z t
  exact (single_le_sum (f:=ginghamBill N N) (fun _ _ => gingham_nonneg ..)
    (silesia_sub _ _ t)).trans (gingham_budget le_rfl)

/-- A polynomial upper on the largest normalized row, at any
scale r through which the community conditions have been checked. -/
theorem saxony_upper :
    ∃ B : ℝ, 0 < B ∧ ∀ r N : ℕ, r ≤ N → ∀ full : Bool,
      (∀ y, 0 < y → y < r → SilesiaGood full N y) →
        silesiaPeak full N ^ 70 * r ≤ B*(N:ℝ)^70 := by
  obtain ⟨B,p,b⟩ := saxony_dyadic
  refine ⟨(B+1)^70*2^350,by positivity,fun r N a full g => ?_⟩
  let n := Nat.log 2 (r-1) / 350
  have v : (r:ℝ) ≤ 2^(350*n)*2^350 := by
    rw [← pow_add]
    have w := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r-1)
    have h := Nat.pow_le_pow_right (by decide : 0<2)
      (show Nat.log 2 (r-1)+1 ≤ 350*n+350 by unfold n;omega)
    exact_mod_cast (show r ≤ 2^(350*n+350) by omega)
  have e : silesiaPeak full N * 2^(5*n) ≤ (B+1)*N := by
    rw [add_mul,one_mul]
    by_cases q : n = 0
    · simp only [q,mul_zero,pow_zero,mul_one]
      exact (saxony_cap N full).trans (le_add_of_nonneg_left (by positivity))
    have m : 0 < r-1 := by
      by_contra! h
      simp [n,show r-1=0 by omega] at q
    have d := (Nat.pow_le_pow_right (by decide : 0<2)
      (show 350*n ≤ Nat.log 2 (r-1) from Nat.mul_div_le ..)).trans (Nat.pow_log_le_self _ m.ne')
    exact (b n N (by omega) (by omega) full (fun y l u => g y l (by omega))).trans
      (le_add_of_nonneg_right (by positivity))
  have s := silesia_nonneg full N
  have t := pow_le_pow_left₀ (by positivity) e 70
  rw [mul_pow,mul_pow,← pow_mul,show 5*n*70=350*n by ring] at t
  exact (mul_le_mul_of_nonneg_left v (pow_nonneg s 70)).trans
    (by rw [← mul_assoc,mul_right_comm ((B+1)^70)];exact mul_le_mul_of_nonneg_right t (by positivity))

end CollatzConjecture.Ceiling.LeastFailurePeak

namespace CollatzConjecture.Ceiling.LeastFailurePeak
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw UpperTargetMaximal EntrancePeakBounds UniformLandingFloor PassageCount UniformPassagePower FirstEntranceSquare
open SquareRootClock (DepthBound)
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

/-- The mark is a particular first odd landing. Retaining its
first-entry condition makes the density lower bound uniform. -/
def PlushMark (y x : ℕ) := firstOddLanding y x = some y

lemma plush_visits (a : PlushMark y x) : reachesTarget y x := by
  obtain ⟨i,u,_⟩ := cell_iff.mp a
  exact ⟨i,u⟩

lemma plush_rule (a : y < H) : ScaledRule (Nat.log 2 H + 1) H (PlushMark y) := by
  refine ⟨?_,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) H).le,fun x b =>
    cell_late (a.trans_le b)⟩
  simpa only [Nat.add_sub_cancel] using Nat.pow_log_le_self 2 (show H ≠ 0 by omega)

theorem plush_density :
    ∃ B : ℝ, 0 < B ∧ ∀ n H y : ℕ, 1 ≤ n → 2^(175*n) ≤ H →
      y < H → Odd y → ¬3 ∣ y →
      (2:ℝ)^(5*n) ≤ B*y*targetPrice H n (PlushMark y) := by
  obtain ⟨A,w,p,d⟩ := uniform_cells
  obtain ⟨C,c⟩ : ∃ C, DepthBound C := h_osc
  have t := c.1
  have e := scale_pos
  refine ⟨A*((10^20+41*C+2)/scale),by positivity,fun n H y u a g o z => ?_⟩
  have l := Nat.le_log_of_pow_le (by decide : 1 < 2) a
  have f := target_density (n:=n) (plush_rule g) (by omega) (by omega) (d y y).1 c
  calc
    _ ≤ A*y*w y y*2^(5*n) := le_mul_of_one_le_left (by positivity) ((d y y).2.2 o z le_rfl)
    _ = A*y*(w y y*2^(5*n)) := by ring
    _ ≤ A*y*(((10^20+41*C+2)/scale)*targetPrice H n (PlushMark y)) :=
        mul_le_mul_of_nonneg_left f (by positivity)
    _ = _ := by ring

end CollatzConjecture.Ceiling.LeastFailurePeak

namespace CollatzConjecture.Ceiling.LeastFailurePeak
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw UpperTargetMaximal EntrancePeakBounds UniformLandingFloor PassageCount UniformPassagePower FirstEntranceSquare
open SquareRootClock (DepthBound)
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


lemma plush_in (_v : 0 < H) : lowerMarks H (PlushMark y) ⊆ Icc 1 H := by
  intro x t
  obtain ⟨a,b,_⟩ := mem_filter.mp t
  have e := mem_range.mp a
  exact mem_Icc.mpr ⟨by omega,by omega⟩

lemma plush_marked (t : x ∈ lowerMarks H (PlushMark y)) : reachesTarget y x :=
  plush_visits (mem_filter.mp t).2.2

/-- K can be arbitrarily large, at the cost of the constant A.
The ratio between the two powers is 7/5. -/
theorem plush_marks (p : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ n H y : ℕ, 1 ≤ n → 2^(875*n) ≤ H →
      y < H → Odd y → ¬3 ∣ y → A*y ≤ (2:ℝ)^(25*n) →
      C*H ≤ ((lowerMarks H (PlushMark y)).card:ℝ)*2^(35*n) := by
  obtain ⟨B,t,b⟩ := plush_density
  refine ⟨(C+1)*B,by positivity,fun n H y u a g o z m => ?_⟩
  have f := b (5*n) H y (by omega) (by rwa [show 175*(5*n)=875*n by ring]) g o z
  rw [show 5*(5*n)=25*n by ring] at f
  have q : 0 < y := o.pos
  have v := le_of_mul_le_mul_right (show (C+1)*(B*y) ≤ targetPrice H (5*n) (PlushMark y)*(B*y)
    from (by rw [← mul_assoc,mul_comm (targetPrice ..)];exact m.trans f)) (by positivity)
  have e : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  rw [targetPrice,targetFraction,show 7*(5*n)=35*n by ring,div_mul_eq_mul_div] at v
  exact (le_div_iff₀ e).mp (by linarith only [v])

end CollatzConjecture.Ceiling.LeastFailurePeak

namespace CollatzConjecture.Ceiling.LeastFailurePeak
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw UpperTargetMaximal EntrancePeakBounds UniformLandingFloor PassageCount UniformPassagePower FirstEntranceSquare
open SquareRootClock (DepthBound)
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

variable {full : Bool}

lemma plush_time (n : ℕ) :
    3^(28*(35*n)) ≤ 2^(2525*n) := calc
  _ ≤ (2^2)^(28*(35*n)) := Nat.pow_le_pow_left (by decide) _
  _ ≤ _ := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

lemma plush_cost (n : ℕ) (f : H * 2^(35*n) ≤ N) (a : 64 ≤ N) (B : ℝ) :
    (16*(H:ℝ)^2/N+(480*crestRatio^(28*(35*n))+B/2^(5*(2450*n/350)))*H)*2^(35*n)
      ≤ (496+B)*H := by
  have e : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have g : (H:ℝ) * 2^(35*n) ≤ N := by exact_mod_cast f
  have q : 16*(H:ℝ)^2/N*2^(35*n) ≤ 16*H := by
    rw [div_mul_eq_mul_div,div_le_iff₀ e]
    linarith only [mul_le_mul_of_nonneg_left g (show (0:ℝ) ≤ 16*H by positivity)]
  have l := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^(35*n))).mp (saxony_ratio (35*n))
  rw [show 5*(2450*n/350)=35*n by omega,add_mul,mul_right_comm _ (H:ℝ),add_mul,
    mul_assoc 480,div_mul_cancel₀ _ (by positivity)]
  linarith only [q,mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) H)]

theorem plush_sample :
    ∃ A : ℝ, 0 < A ∧ ∀ n N H y : ℕ, 1 ≤ n → 64 ≤ N → 2^(2525*n) ≤ N →
      2^(875*n) ≤ H → H * 2^(35*n) ≤ N →
      y < H → y ≤ 2^(2450*n) → Odd y → ¬3 ∣ y → ¬Cyclic y →
      A*y ≤ (2:ℝ)^(25*n) → ∀ full : Bool, ¬SilesiaGood full N y →
      (H:ℝ) ≤ 2^(2485*n)*silesiaPeak full N := by
  obtain ⟨B,p,b⟩ := silesia_sample
  obtain ⟨A,t,g⟩ := plush_marks (show (0:ℝ) < 497+B by positivity)
  refine ⟨A,t,fun n N H y u a l r m e d o z q v full w => ?_⟩
  have s : 2^(2450*n) ≤ N :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2450*n ≤ 2525*n)).trans l
  have h : H ≤ N := (Nat.le_mul_of_pos_right _ (by positivity)).trans m
  have j := b (2450*n) (28*(35*n)) H N (by omega) a ((plush_time n).trans l)
    h s full y d q w _ (plush_in (by omega)) fun _ f => plush_marked f
  have k := (g n H y u r e o z v).trans
    (mul_le_mul_of_nonneg_right j (by positivity))
  rw [add_mul _ _ ((2:ℝ)^(35*n)),mul_right_comm _ (silesiaPeak ..),← pow_add,
    show 2450*n+35*n=2485*n by ring] at k
  linarith only [k,plush_cost n m a B]

end CollatzConjecture.Ceiling.LeastFailurePeak

namespace CollatzConjecture.Ceiling.LeastFailurePeak
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw UpperTargetMaximal EntrancePeakBounds UniformLandingFloor PassageCount UniformPassagePower FirstEntranceSquare
open SquareRootClock (DepthBound)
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

variable {full : Bool}

lemma jersey_step (a : x ≤ N) (t : ¬SilesiaGood full N x) :
    ¬SilesiaGood full N (collatzStep x) := by
  intro b
  exact t (silesia_low b (Inside.step a (b.1 0)))

lemma jersey_high (o : Odd x) (h : 3*raised x+1 ≤ N) (p : ¬SilesiaGood full N x) :
    ¬SilesiaGood full N (raised x) := by
  have a : x ≤ N := by unfold raised at h;omega
  have d : reachesTarget (collatzStep x) (raised x) :=
    ⟨3,by rw [Function.iterate_succ_apply',raised_path,entrance_step o]⟩
  exact fun b => jersey_step a p (silesia_tail b d)

/-- From an odd bad start make a nonperiodic odd unit by at most
two lifts. The three candidates have distinct trit residues. -/
lemma jersey_unit (o : Odd x) (h : 64*x ≤ N) (p : ¬SilesiaGood full N x) :
    ∃ y ≤ 21*x, Odd y ∧ ¬3 ∣ y ∧ ¬Cyclic y ∧ ¬SilesiaGood full N y := by
  have b := o.pos
  have q := jersey_high o (by unfold raised;omega) p
  have c := jersey_high (raised_odd x) (by unfold raised;omega) q
  have m : raised x ≤ 21*x := by unfold raised;omega
  have v : raised (raised x) ≤ 21*x := by unfold raised;omega
  by_cases a : Cyclic x
  · by_cases d : 3 ∣ raised x
    · exact ⟨_,v,raised_odd _,by unfold raised at *;omega,raised_twice_noncyclic o a,c⟩
    exact ⟨_,m,raised_odd _,d,raised_noncyclic o a,q⟩
  by_cases t : 3 ∣ x
  · by_cases e : Cyclic (raised x)
    · exact ⟨_,v,raised_odd _,by unfold raised;omega,raised_noncyclic (raised_odd x) e,c⟩
    exact ⟨_,m,raised_odd _,by unfold raised;omega,e,q⟩
  exact ⟨x,by omega,o,t,a,p⟩

end CollatzConjecture.Ceiling.LeastFailurePeak

namespace CollatzConjecture.Ceiling.LeastFailurePeak
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw UpperTargetMaximal EntrancePeakBounds UniformLandingFloor PassageCount UniformPassagePower FirstEntranceSquare
open SquareRootClock (DepthBound)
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

variable {full : Bool}

lemma jersey_odd (a : 0 < x) (h : x ≤ N) (p : ¬SilesiaGood full N x) :
    ∃ z ≤ x, Odd z ∧ ¬SilesiaGood full N z := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.even_or_odd x with e|o
    · have b := jersey_step h p
      rw [collatzStep,ite_eq_left e] at b
      rw [Nat.even_iff] at e
      obtain ⟨z,f,q,d⟩ := ih (x/2) (by omega) (by omega) (by omega) b
      exact ⟨z,by omega,q,d⟩
    exact ⟨x,le_rfl,o,p⟩

theorem jersey_witness (a : 0 < x) (h : 64*x ≤ N) (p : ¬SilesiaGood full N x) :
    ∃ y ≤ 21*x, Odd y ∧ ¬3 ∣ y ∧ ¬Cyclic y ∧ ¬SilesiaGood full N y := by
  obtain ⟨z,v,q,d⟩ := jersey_odd a (by omega) p
  obtain ⟨y,e,b⟩ := jersey_unit q (by omega) d
  exact ⟨y,by omega,b⟩

end CollatzConjecture.Ceiling.LeastFailurePeak

namespace CollatzConjecture.Ceiling.LeastFailurePeak
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw UpperTargetMaximal EntrancePeakBounds UniformLandingFloor PassageCount UniformPassagePower FirstEntranceSquare
open SquareRootClock (DepthBound)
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

variable {full : Bool}

lemma jersey_shrink (u : 1 ≤ n) (p : 0 ≤ C)
    (b : ((N / 2^(35*n) : ℕ):ℝ) ≤ 2^(2485*n)*C)
    (l : 2^(35*n) ≤ N) : (N:ℝ) ≤ 2^(2525*n)*C := by
  let H := N / 2^(35*n)
  have f : 1 ≤ H := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using l)
  have d := Nat.lt_mul_div_succ N (show 0<2^(35*n) by positivity)
  have v := Nat.mul_le_mul_left (2^(35*n)) (show H+1 ≤ 2*H by omega)
  calc
    _ ≤ (2:ℝ)^(35*n)*(2*H) := by exact_mod_cast d.le.trans v
    _ ≤ 2^(35*n)*(2*(2^(2485*n)*C)) := by gcongr
    _ = 2^(35*n+1+2485*n)*C := by rw [pow_add,pow_succ];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) p

theorem jersey_scale :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n N y : ℕ, 1 ≤ n → 64 ≤ N →
      Odd y → ¬3 ∣ y → ¬Cyclic y →
      B*y ≤ (2:ℝ)^(25*n) → ∀ full : Bool, ¬SilesiaGood full N y →
      (N:ℝ) ≤ 2^(2525*n)*silesiaPeak full N := by
  obtain ⟨A,p,b⟩ := plush_sample
  refine ⟨A+1,by linarith,fun n N y u a o z q g full w => ?_⟩
  rcases le_total N (2^(2525*n)) with v|v
  · exact (show (N:ℝ) ≤ 2^(2525*n) by exact_mod_cast v).trans
      (le_mul_of_one_le_right (by positivity) (silesia_one (by omega) full))
  rw [add_mul,one_mul] at g
  have t := mul_nonneg p.le (Nat.cast_nonneg (α:=ℝ) y)
  have r : y ≤ 2^(25*n) := by exact_mod_cast (show (y:ℝ) ≤ 2^(25*n) by linarith only [g,t])
  have e : y ≤ 2^(2450*n) :=
    r.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have s : 2^(2450*n+1) ≤ N / 2^(35*n) := by
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2450*n+1+35*n≤2525*n)).trans v
  have j := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 875*n≤2450*n+1)).trans s
  rw [pow_succ] at s
  have f := b n N _ y u a v j (Nat.div_mul_le_self ..) (by have := o.pos;omega) e o z q
    (by linarith only [g,Nat.cast_nonneg (α:=ℝ) y]) full w
  exact jersey_shrink u (silesia_nonneg ..) f
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 35*n≤2525*n)).trans v)

end CollatzConjecture.Ceiling.LeastFailurePeak

namespace CollatzConjecture.Ceiling.LeastFailurePeak
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw UpperTargetMaximal EntrancePeakBounds UniformLandingFloor PassageCount UniformPassagePower FirstEntranceSquare
open SquareRootClock (DepthBound)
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

/-- A single bad start at N, whether cyclic or transient,
forces an individual macroscopic row relative to its own scale. -/
theorem jersey_lower :
    ∃ B : ℝ, 0 < B ∧ ∀ x N : ℕ, 0 < x → 64 ≤ N → ∀ full : Bool,
      ¬SilesiaGood full N x →
        (N:ℝ) ≤ B*(x:ℝ)^101*silesiaPeak full N := by
  obtain ⟨A,p,b⟩ := jersey_scale
  have t : 0 < A := lt_of_lt_of_le zero_lt_one p
  refine ⟨(2^25*(A*64))^101,by positivity,fun x N u a full g => ?_⟩
  have v : (1:ℝ) ≤ x := by exact_mod_cast u
  have f : (64:ℝ)*x ≤ A*64*x := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) p
  obtain ⟨k,d,e⟩ := exists_nat_pow_near (show 1 ≤ A*64*x by linarith only [f,v])
    (by norm_num : (1:ℝ)<2^25)
  let n := k+1
  have r : A*64*x ≤ (2:ℝ)^(25*n) := by rw [pow_mul];exact e.le
  have c : (N:ℝ) ≤ 2^(2525*n)*silesiaPeak full N := by
    rcases le_total N (64*x) with h|h
    · have l : (N:ℝ) ≤ 64*x := by exact_mod_cast h
      exact (((l.trans f).trans r).trans
        (pow_le_pow_right₀ (by norm_num) (by omega : 25*n ≤ 2525*n))).trans
        (le_mul_of_one_le_right (by positivity) (silesia_one (by omega) full))
    obtain ⟨y,m,o,z,q,w⟩ := jersey_witness u h g
    refine b n N y (by unfold n;omega) a o z q ?_ full w
    have j : (y:ℝ) ≤ 64*x := by exact_mod_cast (show y ≤ 64*x by omega)
    rw [mul_assoc] at r
    exact (mul_le_mul_of_nonneg_left j t.le).trans r
  have l : (2:ℝ)^(25*n) ≤ 2^25*(A*64)*x := by
    rw [pow_mul,show n=k+1 from rfl,pow_succ',mul_assoc _ (A*64)]
    exact mul_le_mul_of_nonneg_left d (by positivity)
  have w := pow_le_pow_left₀ (by positivity) l 101
  rw [← pow_mul,show 25*n*101=2525*n by ring,mul_pow] at w
  exact c.trans (mul_le_mul_of_nonneg_right w (silesia_nonneg ..))

end CollatzConjecture.Ceiling.LeastFailurePeak
