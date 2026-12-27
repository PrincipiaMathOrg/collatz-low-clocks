import Collatz.Community.Ledger.UniformPassagePower
import Collatz.Community.Ledger.SquareRootClock
import Collatz.Community.Ledger.SingleProgression
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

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
# First-passage clocks at all lower cutoffs with square-root log error

Following Ryan Sandford n-180aded0aa and the shell-crossing and
half_power lemmas of UniformPassagePower (using Eric Hou's
progression argument) with the community shortcut affine and
exact parity counts. This sharpens the window on the original
population, at fixed requested power, and sums all higher shells.

Fix a natural A and lambda = log(4/3)/2. Except for at most B_A N/k^A
original starts in [1,N], simultaneously for every h >= k and
j >= h, if 2^j <= x < 2^(j+1) and L=j+1, the first date t with
T^t(x) < 2^h exists and satisfies
  |lambda t - (L-h) log 2| <= 240 (A+1) sqrt(L log L).
Here k must be sufficiently large depending on A, uniformly in N.
See drift_simultaneous and DriftWindow. No claim about convergence
to one, or the remaining time below the cutoff.

* drift_exp, drift_two_sided. Exact exponential moment of
  2J_i-i, both signs. The bound uses the real cosh inequality.
* drift_uniform. One set of charged original starts for every
  higher shell and every prefix. Apply half_power at depth
  (A+1)(1+floor(log2 L)) and sum a convergent tail.
* drift_clock. In the absence of these labels, restart at the
  first passage below exponent max(h,floor(9 L/10)). The next
  width fits at most 19/20 of the prior width, except at the
  final jump for which no further budget is needed.
-/

namespace CollatzConjecture.Ceiling.SimultaneousPassageClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

open NeighbourSlopeWalk

/-- Twice the signed excess of odd departures on a prefix. -/
noncomputable def driftBias (i x : ℕ) : ℝ := 2*shortcutOddCount i x - (i:ℝ)

lemma drift_exp (i n : ℕ) (u : ℝ) :
    (∑ x ∈ range (2^i*n), Real.exp (u * driftBias i x)) =
      (2:ℝ)^i*n * Real.cosh u^i := by
  have g (x : ℕ) : Real.exp (u * driftBias i x) =
      Real.exp (-u)^i * Real.exp (2*u)^shortcutOddCount i x := by
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,driftBias]
    congr 1
    ring
  have f : Real.exp (-u) * (1+Real.exp (2*u)) = 2*Real.cosh u := by
    rw [mul_add,mul_one,← Real.exp_add,show -u+2*u=u by ring,Real.cosh_eq]
    ring
  simp_rw [g]
  rw [← mul_sum,sum_shortcutOddCount_pow_dyadic,nsmul_eq_mul,
    mul_left_comm,← mul_pow,f,mul_pow]
  ring

lemma drift_moment (i n : ℕ) (u : ℝ) :
    (∑ x ∈ range (2^i*n), Real.exp (u * driftBias i x)) ≤
      (2:ℝ)^i*n * Real.exp (i*(u^2/2)) := by
  rw [drift_exp,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.cosh_pos _).le
    (Real.cosh_le_exp_half_sq _) _) (by positivity)

end CollatzConjecture.Ceiling.SimultaneousPassageClock

namespace CollatzConjecture.Ceiling.SimultaneousPassageClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

open NeighbourSlopeWalk

lemma drift_two_sided (p : S ⊆ range (2^i*n)) (d : i ≤ j) 
    (u : ∀ x ∈ S, B < |driftBias i x|) (v : 0 ≤ X) :
    (S.card:ℝ) * Real.exp (X*B-j*(X^2/2)) ≤ 2*((2:ℝ)^i*n) := by
  let f := fun x => Real.exp (X*driftBias i x) + Real.exp (-X*driftBias i x)
  have w (x : ℕ) (c : x ∈ S) : Real.exp (X*B) ≤ f x := by
    rcases lt_abs.mp (u x c) with a|a
    · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left a.le v)) (Real.exp_pos _).le
    apply le_add_of_nonneg_of_le (Real.exp_pos _).le
    rw [neg_mul,← mul_neg]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left a.le v)
  have q : (S.card:ℝ)*Real.exp (X*B) ≤ ∑ x ∈ range (2^i*n), f x :=
    calc
      _ = ∑ _x ∈ S, Real.exp (X*B) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, f x := sum_le_sum w
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg p fun _ _ _ =>
        add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  unfold f at q
  rw [sum_add_distrib] at q
  have r := drift_moment i n (-X)
  rw [neg_sq] at r
  have a := (q.trans (add_le_add (drift_moment i n X) r))
  rw [← two_mul,← mul_assoc] at a
  rw [Real.exp_sub,← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
  exact a.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr d) (by positivity))) (by positivity))

end CollatzConjecture.Ceiling.SimultaneousPassageClock

namespace CollatzConjecture.Ceiling.SimultaneousPassageClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

open NeighbourSlopeWalk

noncomputable def driftUnit (L : ℕ) := Real.sqrt ((L:ℝ)*Real.log L)
noncomputable def driftWidth (a L : ℕ) := (10:ℝ)*(a+1)*driftUnit L
def driftDepth (a L : ℕ) := (a+1)*(Nat.log 2 L+1)

lemma drift_nn (a L : ℕ) : 0 ≤ driftWidth a L := by
  unfold driftWidth driftUnit
  positivity

lemma drift_optimum (l : 1 ≤ L) (a : ℕ) :
    Real.exp (driftWidth a L/L*driftWidth a L - L*((driftWidth a L/L)^2/2)) =
      (L:ℝ)^(50*(a+1)^2) := by
  have g : (1:ℝ) ≤ L := by exact_mod_cast l
  have p := zero_lt_one.trans_le g
  have q : driftUnit L ^ 2 = (L:ℝ)*Real.log L :=
    Real.sq_sqrt (mul_nonneg p.le (Real.log_nonneg g))
  have b : driftWidth a L/L*driftWidth a L - L*((driftWidth a L/L)^2/2) =
      (↑(50*(a+1)^2:ℕ):ℝ)*Real.log L := by
    rw [show driftWidth a L/L*driftWidth a L-L*((driftWidth a L/L)^2/2)=
      (driftWidth a L)^2/(2*L) by field_simp;ring]
    rw [driftWidth,mul_pow,q]
    push_cast
    field_simp
    ring
  rw [b,Real.exp_nat_mul,Real.exp_log p]

noncomputable def driftSites (a j i : ℕ) :=
  (Ico (2^j) (2^(j+1))).filter fun x => i ≤ j ∧ driftWidth a (j+1) < |driftBias i x|

lemma drift_rare (a j i : ℕ) :
    ((driftSites a j i).card:ℝ) * (↑(j+1:ℕ):ℝ)^(50*(a+1)^2) ≤ 2*2^(j+1) := by
  by_cases u : i ≤ j
  · let n := 2^(j+1-i)
    have e : (2:ℕ)^i*n = 2^(j+1) := by
      unfold n
      rw [← pow_add,show i+(j+1-i)=j+1 by omega]
    have w : driftSites a j i ⊆ range (2^i*n) := by
      rw [e]
      exact fun _ h => mem_range.mpr (mem_Ico.mp (mem_filter.mp h).1).2
    have q := drift_two_sided w (show i ≤ j+1 by omega) (B:=driftWidth a (j+1))
      (fun _ h => (mem_filter.mp h).2.2)
      (div_nonneg (drift_nn a (j+1)) (Nat.cast_nonneg (j+1)))
    rw [drift_optimum (by omega)] at q
    exact q.trans_eq (by exact_mod_cast congrArg (fun z : ℕ => 2*z) e)
  simp [driftSites,u]

end CollatzConjecture.Ceiling.SimultaneousPassageClock

namespace CollatzConjecture.Ceiling.SimultaneousPassageClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

open NeighbourSlopeWalk

lemma drift_price (l : 2 ≤ L) (a : ℕ) :
    (2:ℕ)*2^(14*driftDepth a L) ≤ L^(50*(a+1)^2) := by
  have b : 2^(Nat.log 2 L+1) ≤ L^2 := by
    rw [pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) l
  have g : 14*driftDepth a L = (Nat.log 2 L+1)*(14*(a+1)) := by
    unfold driftDepth;ring
  rw [g,pow_mul]
  refine (Nat.mul_le_mul l (Nat.pow_le_pow_left b _)).trans ?_
  rw [← pow_mul,← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by nlinarith)

lemma drift_few (a : ℕ) (g : 1 ≤ j) (i : ℕ) :
    ((driftSites a j i).card:ℝ) * 2^(14*driftDepth a (j+1)) ≤ 2^(j+1) := by
  have p : (2:ℝ)*2^(14*driftDepth a (j+1)) ≤
      (↑(j+1:ℕ):ℝ)^(50*(a+1)^2) := by exact_mod_cast drift_price (by omega : 2 ≤ j+1) a
  linarith only [mul_le_mul_of_nonneg_left p
    (Nat.cast_nonneg (driftSites a j i).card),drift_rare a j i]

lemma drift_depth_lower (L : ℕ) (a : ℕ) :
    L^(a+1) ≤ 2^driftDepth a L ∧ L ≤ longDepth (driftDepth a L) := by
  have b : L ≤ 2^(Nat.log 2 L+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
  have u : L^(a+1) ≤ 2^driftDepth a L := by
    rw [driftDepth,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left b _
  have g := (Nat.le_self_pow (by omega : a+1 ≠ 0) L).trans u
  exact ⟨u,by unfold longDepth;omega⟩

end CollatzConjecture.Ceiling.SimultaneousPassageClock

namespace CollatzConjecture.Ceiling.SimultaneousPassageClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

open NeighbourSlopeWalk

lemma drift_log_limit : Tendsto (fun L : ℕ => Real.log L/(L:ℝ)) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

lemma drift_depth_upper (a : ℕ) :
    ∀ᶠ L : ℕ in atTop, 350*driftDepth a L ≤ L := by
  let m := 50*(a+1)^2
  have b : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have f := drift_log_limit.const_mul (350*(m:ℝ))
  rw [mul_zero] at f
  filter_upwards [eventually_ge_atTop 2, f.eventually (gt_mem_nhds b)] with L l v
  have p : 0 < (L:ℝ) := by exact_mod_cast show 0 < L by omega
  have g : (2:ℝ)^(driftDepth a L) ≤ (L:ℝ)^m := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : driftDepth a L ≤ 14*driftDepth a L)).trans
        ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (drift_price l a))
  have h := Real.log_le_log (by positivity) g
  rw [Real.log_pow,Real.log_pow] at h
  change 350*(m:ℝ)*(Real.log L/L) < Real.log 2 at v
  rw [← mul_div_assoc,div_lt_iff₀ p] at v
  have q : 350*(driftDepth a L:ℝ) ≤ L := by
    apply le_of_mul_le_mul_right _ b
    linarith only [v,h]
  exact_mod_cast q

end CollatzConjecture.Ceiling.SimultaneousPassageClock

namespace CollatzConjecture.Ceiling.SimultaneousPassageClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

open NeighbourSlopeWalk

def DriftAt (a j i : ℕ) :=
  HalfAbove (2^(j+1)) (SelectedBelow (2^(j+1)) (driftSites a j i))

lemma DriftAt.start (u : x ∈ driftSites a j i) : DriftAt a j i x := by
  obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp u).1
  exact ⟨by rw [pow_succ];omega,(selected_immediate r).mpr u⟩

lemma DriftAt.pull (p : DropsBelow (2^R) t x y) (l : j < R) (u : DriftAt a j i y) :
    DriftAt a j i x := by
  have v := p.record.start
  exact ⟨u.1.trans (Nat.mul_le_mul_left _ v),
    (UniformPassagePower.DropsBelow.carries p (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt l))
      (selected_rule _ _)).mp u.2⟩

theorem drift_site (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ i N : ℕ,
      ((population (DriftAt a j i) N).card:ℝ) * (↑(j+1:ℕ):ℝ)^(a+4) ≤ B*N := by
  obtain ⟨A,t,g⟩ := half_power
  refine ⟨A,t,?_⟩
  filter_upwards [eventually_ge_atTop 150,(tendsto_add_atTop_nat 1).eventually
    (drift_depth_upper a)] with j l e i N
  let n := driftDepth a (j+1)
  have v : FewMarks (j+1) n (SelectedBelow (2^(j+1)) (driftSites a j i)) :=
    selected_few (drift_few a (by omega) i)
  have u := drift_depth_lower (j+1) a
  have q : (j+1)^(a+4) ≤ (2:ℕ)^(5*n) := by
    refine (Nat.pow_le_pow_right (by omega : 0 < j+1)
      (by omega : a+4 ≤ (a+1)*5)).trans ?_
    rw [pow_mul,mul_comm 5 n,pow_mul]
    exact Nat.pow_le_pow_left u.1 _
  exact (mul_le_mul_of_nonneg_left (show (↑(j+1:ℕ):ℝ)^(a+4) ≤ 2^(5*n) by
    exact_mod_cast q) (Nat.cast_nonneg _)).trans
    (g _ _ (by omega) e u.2 _ (selected_rule _ _) v N)

end CollatzConjecture.Ceiling.SimultaneousPassageClock

namespace CollatzConjecture.Ceiling.SimultaneousPassageClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

open NeighbourSlopeWalk

def DriftMark (a j x : ℕ) := ∃ i ≤ j, DriftAt a j i x

def DriftBad (a k x : ℕ) := ∃ j ≥ k, DriftMark a j x

lemma drift_mark (j a N : ℕ)
    (u : ∀ i : ℕ, ((population (DriftAt a j i) N).card:ℝ) *
      (↑(j+1:ℕ):ℝ)^(a+4) ≤ B*N) :
    ((population (DriftMark a j) N).card:ℝ) * (↑(j+1:ℕ):ℝ)^(a+3) ≤ B*N := by
  have v : population (DriftMark a j) N ⊆
      (range (j+1)).biUnion fun i => population (DriftAt a j i) N := by
    intro x h
    obtain ⟨r,i,b,w⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨r,w⟩⟩
  have g := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card v).trans card_biUnion_le)
  rw [Nat.cast_sum] at g
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (↑(j+1:ℕ):ℝ))
  rw [mul_assoc,← pow_succ]
  refine (mul_le_mul_of_nonneg_right g (by positivity)).trans ?_
  rw [sum_mul]
  exact (sum_le_sum (s:=range (j+1)) fun i _ => u i).trans_eq (by
    rw [sum_const,nsmul_eq_mul,card_range,mul_comm])

lemma drift_rows (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ N k : ℕ, k ≤ j →
      ((population (DriftMark a j) N).card:ℝ)*(k:ℝ)^a ≤
        (B*N)*(1/(↑(j+1:ℕ):ℝ)^2) := by
  obtain ⟨B,h,v⟩ := drift_site a
  refine ⟨B,h,?_⟩
  filter_upwards [v] with j u N k l
  have g := drift_mark j a N (fun i => u i N)
  have f : (k:ℝ)^a * (↑(j+1:ℕ):ℝ)^2 ≤ (↑(j+1:ℕ):ℝ)^(a+3) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg k)
      (Nat.cast_le.mpr (show k ≤ j+1 by omega)) a) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by exact_mod_cast show 1 ≤ j+1 by omega) (by omega)
  rw [mul_one_div,le_div_iff₀ (by positivity),mul_assoc]
  exact (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg _)).trans g

end CollatzConjecture.Ceiling.SimultaneousPassageClock

namespace CollatzConjecture.Ceiling.SimultaneousPassageClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

open NeighbourSlopeWalk

lemma drift_cover (a k N : ℕ) :
    population (DriftBad a k) N ⊆
      (Ico k N).biUnion fun j => population (DriftMark a j) N := by
  intro x u
  obtain ⟨p,j,r,i,v,b⟩ := mem_filter.mp u
  have g : 2^(j+1) ≤ 2*x := b.1
  rw [pow_succ] at g
  have l := (mem_Icc.mp p).2
  have t := Nat.lt_two_pow_self (n:=j)
  exact mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨r,by omega⟩,mem_filter.mpr ⟨p,i,v,b⟩⟩

/-- All prefix tests in all higher shells on the original
population. One exceptional family works for all lower cutoffs >= k. -/
theorem drift_uniform (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ,
      ((population (DriftBad a k) N).card:ℝ)*(k:ℝ)^a ≤ B*N := by
  obtain ⟨A,h,v⟩ := drift_rows a
  obtain ⟨K,t⟩ := eventually_atTop.mp v
  let f := fun j : ℕ => 1/(↑(j+1:ℕ):ℝ)^2
  have s : Summable f := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have p : 0 ≤ ∑' j, f j := tsum_nonneg fun j => by unfold f;positivity
  refine ⟨A*((∑' j, f j)+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop K] with k u N
  have g := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (drift_cover a k N)).trans card_biUnion_le)
  rw [Nat.cast_sum] at g
  refine (mul_le_mul_of_nonneg_right g (by positivity)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (g:=fun j => A*N*f j) (fun j r =>
    t j (u.trans (mem_Ico.mp r).1) N k (mem_Ico.mp r).1)).trans ?_
  rw [← mul_sum]
  have z := s.sum_le_tsum (Ico k N) (fun j _ => by unfold f;positivity)
  exact (mul_le_mul_of_nonneg_left (z.trans (le_add_of_nonneg_right zero_le_one))
    (by positivity)).trans_eq (by ring)

end CollatzConjecture.Ceiling.SimultaneousPassageClock

namespace CollatzConjecture.Ceiling.SimultaneousPassageClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

open NeighbourSlopeWalk

lemma drift_sq (l : 1 ≤ L) :
    driftUnit L ^ 2 = (L:ℝ)*Real.log L :=
  Real.sq_sqrt (mul_nonneg (by positivity)
    (Real.log_nonneg (by exact_mod_cast l)))

lemma drift_unit_nn (L : ℕ) : 0 ≤ driftUnit L := Real.sqrt_nonneg _

lemma drift_growth (C : ℝ) (e : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, C * driftUnit L < ε*L := by
  have t := drift_log_limit.const_mul (C^2)
  rw [mul_zero] at t
  filter_upwards [eventually_gt_atTop 0,t.eventually (gt_mem_nhds (sq_pos_of_pos e))]
    with L l v
  have d : 0 < (L:ℝ) := by positivity
  change C^2 * (Real.log L/L) < ε^2 at v
  rw [← mul_div_assoc,div_lt_iff₀ d] at v
  have g : (C*driftUnit L)^2 < (ε*L)^2 := by
    rw [mul_pow,mul_pow,drift_sq l]
    linarith only [mul_lt_mul_of_pos_right v d]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) g

lemma drift_unit_large (l : 3 ≤ L) : 1 ≤ driftUnit L := by
  have v : (3:ℝ) ≤ L := by exact_mod_cast l
  have h : 1 ≤ Real.log L := le_trans (by linarith only [Real.log_three_gt_d9])
    (Real.log_le_log (by norm_num) v)
  have f := one_le_mul_of_one_le_of_one_le (by linarith only [v] : (1:ℝ) ≤ L) h
  rw [← drift_sq (by omega)] at f
  nlinarith only [f,drift_unit_nn L]

lemma drift_shrink (l : 1 ≤ R) (u : 10*R ≤ 9*L) :
    driftUnit R ≤ (19/20)*driftUnit L := by
  have b : (1:ℝ) ≤ R := by exact_mod_cast l
  have t : 10*(R:ℝ) ≤ 9*L := by exact_mod_cast u
  have g := Real.log_le_log (by linarith only [b] : 0 < (R:ℝ))
    (by linarith only [t,b] : (R:ℝ) ≤ L)
  have f := Real.log_nonneg b
  have a : (driftUnit R)^2 ≤ ((19/20)*driftUnit L)^2 := by
    rw [mul_pow,drift_sq l,drift_sq (by omega : 1 ≤ L)]
    linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg R),
      mul_le_mul_of_nonneg_right t (f.trans g),mul_nonneg (Nat.cast_nonneg L) (f.trans g)]
  nlinarith only [a,drift_unit_nn R,drift_unit_nn L]

end CollatzConjecture.Ceiling.SimultaneousPassageClock

namespace CollatzConjecture.Ceiling.SimultaneousPassageClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

open NeighbourSlopeWalk

lemma drift_scale : scale = Real.log 2 - Real.log 3 / 2 := by
  rw [scale,Real.log_div (by norm_num) (by norm_num),show (4:ℝ)=2*2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  ring

lemma drift_lower : (14:ℝ)/100 ≤ scale := by
  rw [drift_scale]
  linarith only [Real.log_two_gt_d9,Real.log_three_lt_d9]

lemma drift_log_bound (q : 2^j ≤ x) (v : x < 2^(j+1)) (l : i ≤ j) :
    |Real.log (T^[i] x) - (((j:ℝ)+1)*Real.log 2-scale*i) -
      Real.log 3/2*driftBias i x| ≤ 1 := by
  obtain ⟨g,b⟩ := shortcut_affine_bounds x i
  rw [odds_count] at g b
  have t : x+2^i ≤ 2^(j+2) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ j+1)
    rw [pow_succ 2 (j+1)]
    omega
  have a : (3:ℝ)^shortcutOddCount i x * 2^j ≤ 2^i * (T^[i] x:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left _ q).trans g
  have c : (2:ℝ)^i * (T^[i] x:ℝ) ≤ 3^shortcutOddCount i x * 2^(j+2) := by
    exact_mod_cast b.trans (Nat.mul_le_mul_left _ t)
  have f := lt_of_lt_of_le (by positivity) a
  have d : 0 < (T^[i] x:ℝ) := pos_of_mul_pos_right f (by positivity)
  have r := Real.log_le_log (by positivity) a
  have s := Real.log_le_log f c
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at r s
  rw [driftBias,drift_scale]
  push_cast at s
  exact abs_le.mpr ⟨by linarith only [r,Real.log_two_lt_d9],
    by linarith only [s,Real.log_two_lt_d9]⟩

end CollatzConjecture.Ceiling.SimultaneousPassageClock

namespace CollatzConjecture.Ceiling.SimultaneousPassageClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

open NeighbourSlopeWalk

lemma drift_good (q : 2^j ≤ x) (v : x < 2^(j+1)) (l : i ≤ j)
    (w : ¬DriftMark a j x) :
    |Real.log (T^[i] x) - (((j:ℝ)+1)*Real.log 2-scale*i)| ≤
      1+driftWidth a (j+1) := by
  have b : |driftBias i x| ≤ driftWidth a (j+1) := le_of_not_gt fun h =>
    w ⟨i,l,DriftAt.start (mem_filter.mpr ⟨mem_Ico.mpr ⟨q,v⟩,l,h⟩)⟩
  have g : |Real.log 3/2*driftBias i x| ≤ driftWidth a (j+1) := by
    rw [abs_mul,abs_of_pos (by linarith only [Real.log_three_gt_d9] :
      (0:ℝ) < Real.log 3/2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [Real.log_three_lt_d9])).trans b
  have f := abs_le.mp (drift_log_bound q v l)
  have h := abs_le.mp g
  exact abs_le.mpr ⟨by linarith only [f.1,h.1],by linarith only [f.2,h.2]⟩

lemma drift_crossing (q : 2^j ≤ x) (v : x < 2^(j+1)) (l : i ≤ j)
    (w : ¬DriftMark a j x) (u : DropsBelow (2^R) i x y) (r : 2^R ≤ 2*y) :
    |scale*i - (((j:ℝ)+1)-R)*Real.log 2| ≤ 2+driftWidth a (j+1) := by
  have p : 0 < (y:ℝ) := by
    have := (by positivity : 0 < (2:ℕ)^R)
    exact_mod_cast show 0 < y by omega
  have g : (y:ℝ) < 2^R := by exact_mod_cast u.2.1
  have t : (2:ℝ)^R ≤ 2*y := by exact_mod_cast r
  have b := Real.log_le_log p g.le
  have c := Real.log_le_log (by positivity) t
  rw [Real.log_mul (by norm_num) p.ne',Real.log_pow] at c
  rw [Real.log_pow] at b
  have f := drift_good q v l w
  rw [u.1] at f
  exact abs_le.mpr ⟨by linarith only [b,(abs_le.mp f).1],
    by linarith only [c,Real.log_two_lt_d9,(abs_le.mp f).2]⟩

end CollatzConjecture.Ceiling.SimultaneousPassageClock

namespace CollatzConjecture.Ceiling.SimultaneousPassageClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

open NeighbourSlopeWalk

lemma drift_drop (q : 2^j ≤ x) (v : x < 2^(j+1)) (l : 100 ≤ j)
    (w : ¬DriftMark a j x) (b : driftWidth a (j+1) < (1/50)*↑(j+1:ℕ))
    (p : 9*(j+1) ≤ 10*R+9) (c : R ≤ j) :
    T^[j] x < 2^R := by
  by_contra! h
  have g : (2:ℝ)^R ≤ (T^[j] x:ℝ) := by exact_mod_cast h
  have f := Real.log_le_log (by positivity) g
  rw [Real.log_pow] at f
  have d : 9*((j:ℝ)+1) ≤ 10*R+9 := by exact_mod_cast p
  have s : 0 ≤ (j:ℝ)+1-R := by linarith only [Nat.cast_le (α:=ℝ) |>.mpr c]
  push_cast at b
  linarith only [b,d,f,(abs_le.mp (drift_good q v le_rfl w)).2,
    mul_le_mul_of_nonneg_right drift_lower (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le s,show (100:ℝ) ≤ j by exact_mod_cast l]

noncomputable def driftBudget (a L : ℕ) := (240:ℝ)*(a+1)*driftUnit L

lemma drift_short (h : 3 ≤ L) (a : ℕ) :
    2+driftWidth a L ≤ driftBudget a L := by
  have g := drift_unit_large h
  rw [driftWidth,driftBudget]
  linarith only [g,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (drift_unit_nn L)]

lemma drift_pay (h : 3 ≤ L) (l : 1 ≤ R) (u : 10*R ≤ 9*L) (a : ℕ) :
    2+driftWidth a L+driftBudget a R ≤ driftBudget a L := by
  have g := drift_unit_large h
  rw [driftWidth,driftBudget,driftBudget]
  linarith only [g,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (drift_unit_nn L),
    mul_le_mul_of_nonneg_left (drift_shrink l u)
      (by positivity : 0 ≤ (a:ℝ)+1)]

end CollatzConjecture.Ceiling.SimultaneousPassageClock

namespace CollatzConjecture.Ceiling.SimultaneousPassageClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

open NeighbourSlopeWalk

lemma drift_pull (p : DropsBelow (2^R) t x y) (q : ¬DriftBad a k x) : ¬DriftBad a k y := by
  rintro ⟨j,l,i,v,b⟩
  have g : 2^(j+1) ≤ 2*y := b.1
  rw [pow_succ] at g
  have f : j < R := by
    by_contra! h
    have d := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have t := p.2.1
    omega
  exact q ⟨j,l,i,v,DriftAt.pull p f b⟩

/-- Two-sided clock on an actual path, with the original start
charged at most once. At each stage restart at the FIRST drop. -/
theorem drift_clock (l : 100 ≤ k)
    (b : ∀ L ≥ k, driftWidth a L < (1/50)*(L:ℝ))
    (h : k ≤ j) (q : 2^j ≤ x) (v : x < 2^(j+1))
    (w : ¬DriftBad a k x) :
    ∃ t y : ℕ, DropsBelow (2^k) t x y ∧
      |scale*t-(((j:ℝ)+1)-k)*Real.log 2| ≤ driftBudget a (j+1) := by
  induction j using Nat.strong_induction_on generalizing x with
  | ind j ih =>
    let R := max k (9*(j+1)/10)
    have c : R ≤ j := by unfold R;omega
    have r : k ≤ R := le_max_left ..
    have z : ¬DriftMark a j x := fun u => w ⟨j,h,u⟩
    have g := drift_drop q v (by omega) z (b (j+1) (by omega))
      (show 9*(j+1) ≤ 10*R+9 by unfold R;omega) c
    have d : 2^R ≤ x := (Nat.pow_le_pow_right (by decide) c).trans q
    obtain ⟨i,u,y,p,s⟩ := drops_first d (D:=j) ⟨j,le_rfl,g⟩
    have f := drift_crossing q v u z p s
    by_cases e : R = k
    · rw [e] at p f
      exact ⟨i,y,p,f.trans (drift_short (by omega) _)⟩
    have m : R-1+1=R := by omega
    have o : 2^(R-1) ≤ y := by
      rw [← m,pow_succ'] at s
      omega
    have n : y < 2^(R-1+1) := by rw [m];exact p.2.1
    obtain ⟨t,z',a',v'⟩ :=
      ih (R-1) (by omega) (by omega) o n (drift_pull p w)
    have E : ((R-1:ℕ):ℝ)+1=R := by exact_mod_cast m
    rw [m,E] at v'
    refine ⟨t+i,z',SingleProgression.DropsBelow.chain p a' (Nat.pow_le_pow_right (by decide) r),?_⟩
    have J := drift_pay (show 3 ≤ j+1 by omega) (by omega : 1 ≤ R)
      (by unfold R at *;omega) a
    rw [Nat.cast_add,show scale*((t:ℝ)+i)-(((j:ℝ)+1)-k)*Real.log 2 =
      (scale*i-(((j:ℝ)+1)-R)*Real.log 2)+(scale*t-((R:ℝ)-k)*Real.log 2) by ring]
    exact (abs_add_le ..).trans ((add_le_add f v').trans J)

end CollatzConjecture.Ceiling.SimultaneousPassageClock

namespace CollatzConjecture.Ceiling.SimultaneousPassageClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

open NeighbourSlopeWalk

/-- An original start x in the jth binary shell has the predicted
clock to a cutoff below it. The shell is [2^j, 2^(j+1)). -/
def DriftWindow (a k j x : ℕ) :=
  ∃ t y : ℕ, DropsBelow (2^k) t x y ∧
    |scale*t-(((j:ℝ)+1)-k)*Real.log 2| ≤ driftBudget a (j+1)

lemma drift_onset (a : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ j ≥ k, ∀ x : ℕ, 2^j ≤ x → x < 2^(j+1) →
      ¬DriftBad a k x → DriftWindow a k j x := by
  obtain ⟨K,b⟩ := eventually_atTop.mp (drift_growth (10*(a+1:ℝ))
    (by norm_num : (0:ℝ)<1/50))
  exact ⟨max 100 K,fun k h _ _ _ q v w =>
    drift_clock (by omega) (fun L u => b L (by omega)) (by omega) q v w⟩

def DriftOutside (a k x : ℕ) :=
  ∃ h ≥ k, ∃ j ≥ h, 2^j ≤ x ∧ x < 2^(j+1) ∧ ¬DriftWindow a h j x

/-- One exceptional set for EVERY upper bit length j+1 and EVERY
lower cutoff h >= k. Uniform also in the size of the sample. -/
theorem drift_simultaneous (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ,
      ((population (DriftOutside a k) N).card:ℝ)*(k:ℝ)^a ≤ B*N := by
  obtain ⟨B,h,v⟩ := drift_uniform a
  obtain ⟨K,b⟩ := drift_onset a
  refine ⟨B,h,?_⟩
  filter_upwards [eventually_ge_atTop K,v] with k l u N
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_))
    (by positivity)).trans (u N)
  intro x g
  obtain ⟨p,r,e,j,f,q,t,w⟩ := mem_filter.mp g
  have z : DriftBad a r x := by
    by_contra n
    exact w (b r (by omega) j f x q t n)
  obtain ⟨s,a',v'⟩ := z
  exact mem_filter.mpr ⟨p,s,by omega,v'⟩

end CollatzConjecture.Ceiling.SimultaneousPassageClock
