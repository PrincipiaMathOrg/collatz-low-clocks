import Collatz.Community.Ledger.FirstHardTail
import Collatz.Community.Ledger.SimultaneousPassageClock
import Collatz.Community.Ledger.DistinctPathBudget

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
First hard dates and their odd counts on the same square-root window.

A shorter route to the marginal estimate of n-b477bcfa6a. This combines
the simultaneous first-passage clock (following Ryan Sandford and Eric
Hou) with the marginal hard-site bound for Anton's stops, and the ratio
estimate on high segments of distinct departures. The concentration
estimate needs no assumptions on the fates of the starts.

At bit length L = j+1 and any natural power a, write
  B = (480(4a+1)+6) sqrt(L ln L), lambda = ln(4/3)/2.
For the first hard date s, the two conclusions of warpWindow are
  |lambda s - L ln 2| <= B and |2 J_s - s| <= B.
Theorem warp_hard_clock charges the entire exceptional family above
any sufficiently large lower octave index k on [1,N] by O_a(N/(k+1)^a).
Theorem warp_hard_deadline_power gives the 4.9 b deadline with the
same power on [2^b,2^(b+5)), covering both affine callers.

These arguments are marginal. No relative independence of the two
labels, signed physical upper, or Collatz conclusion is asserted.
-/

namespace CollatzConjecture.Ceiling.FirstHardClocks
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail SimultaneousPassageClock DistinctPathBudget PassageCount FourthLevelFlux ComponentContrast
open NeighbourSlopeWalk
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

lemma warp_tally (x n : ℕ) : warppOdds x n = shortcutOddCount n x := by
  induction n with
  | zero => simp [warppOdds,shortcutOddCount]
  | succ n ih =>
    rw [shortcutOddCount_succ_last,← ih,warppOdds,warppOdds,range_add_one,
      filter_insert]
    change _ = _ + T^[n] x % 2
    split
    · rename_i h
      rw [card_insert_of_notMem,h]
      intro u
      exact notMem_range_self (mem_filter.mp u).1
    · rename_i h
      have u : T^[n] x % 2 = 0 := by omega
      rw [u,Nat.add_zero]

lemma warp_distinct (h : DropsBelow K t x y) :
    Set.InjOn (fun i => T^[i] x) (↑(range t) : Set ℕ) := by
  have g : ∀ i j : ℕ, i < j → j ≤ t → T^[i] x ≠ T^[j] x := by
    intro i j p v e
    have d := congrArg (T^[t-j]) e
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,
      Nat.sub_add_cancel v,h.1] at d
    have u := h.2.2 (t-j+i) (by omega)
    exact (not_lt.mpr u) (d.trans_lt h.2.1)
  intro i p j q a
  have u := mem_range.mp p
  have v := mem_range.mp q
  exact le_antisymm (le_of_not_gt fun l => g j i l u.le a.symm)
    (le_of_not_gt fun l => g i j l v.le a)

end CollatzConjecture.Ceiling.FirstHardClocks

namespace CollatzConjecture.Ceiling.FirstHardClocks
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail SimultaneousPassageClock DistinctPathBudget PassageCount FourthLevelFlux ComponentContrast
open NeighbourSlopeWalk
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

lemma warp_high_drop (a : 34 ≤ k) (s : 2^k ≤ x) (h : DropsBelow (2^k) t x y) :
    3^shortcutOddCount t x * x ≤ 2^t * y ∧
    2^t * y ≤ 2 * (3^shortcutOddCount t x * x) := by
  have v : ∀ i ≤ t, 2^33 ≤ T^[i] x := by
    intro i p
    have d := Nat.pow_le_pow_right (by decide : 0 < 2) a
    rcases p.eq_or_lt with r|r
    · have g := h.half s
      rw [r,h.1]
      omega
    · have := h.2.2 i r
      omega
  obtain ⟨p,q⟩ := warpp_ratio v (warp_distinct h)
  rw [warp_tally,h.1] at p q
  exact ⟨p, by omega⟩

lemma warp_hit_log (a : 34 ≤ k) (s : k ≤ j)
    (p : 2^j ≤ x) (q : x < 2^(j+1)) (h : DropsBelow (2^k) t x y) :
    |(shortcutOddCount t x:ℝ)*Real.log 3 +
      ((j:ℝ)+1-k)*Real.log 2-t*Real.log 2| ≤ 2 := by
  have u := (Nat.pow_le_pow_right (by decide : 0 < 2) s).trans p
  have r := h.half u
  obtain ⟨v,w⟩ := warp_high_drop a u h
  have c : (3:ℝ)^shortcutOddCount t x * 2^j ≤ 2^t*2^k := by
    exact_mod_cast (Nat.mul_le_mul_left _ p).trans
      (v.trans (Nat.mul_le_mul_left _ h.2.1.le))
  have d : (2:ℝ)^t * 2^k ≤ 2^2 * (3^shortcutOddCount t x * 2^(j+1)) := by
    have e : (2:ℕ)^t * 2^k ≤ 2^2 * (3^shortcutOddCount t x * 2^(j+1)) :=
      calc
        _ ≤ 2^t*(2*y) := Nat.mul_le_mul_left _ r
        _ = 2*(2^t*y) := mul_left_comm ..
        _ ≤ 2*(2*(3^shortcutOddCount t x * 2^(j+1))) :=
          Nat.mul_le_mul_left _ (w.trans (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ q.le)))
        _ = _ := by ring
    exact_mod_cast e
  have m := Real.log_le_log (by positivity) c
  have n := Real.log_le_log (by positivity) d
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at m
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at n
  simp only [Real.log_pow] at m n
  push_cast at n
  rw [abs_le]
  constructor <;> linarith only [m,n,Real.log_two_lt_d9]

end CollatzConjecture.Ceiling.FirstHardClocks

namespace CollatzConjecture.Ceiling.FirstHardClocks
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail SimultaneousPassageClock DistinctPathBudget PassageCount FourthLevelFlux ComponentContrast
open NeighbourSlopeWalk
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

/-- The gap to the first hard date after the high cutoff is short
whenever the first hard value itself lies below that cutoff. -/
lemma warp_stop_remainder (h : DropsBelow (2^k) t x y) (a : warpFirst x s)
    (b : T^[s] x < 2^k) : ∃ i ≤ k^2, s = t+i ∧
    shortcutOddCount s x = shortcutOddCount t x + shortcutOddCount i y := by
  have p : t ≤ s := le_of_not_gt fun v => (not_lt.mpr (h.2.2 s v)) b
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le p
  obtain ⟨j,l,w⟩ := warp_first_exists h.2.1
  have u : i ≤ j := by
    by_contra! e
    apply a.2 (j+t) (by omega)
    rw [Function.iterate_add_apply,h.1]
    exact w.1
  refine ⟨i,u.trans l,rfl,?_⟩
  rw [shortcutOddCount_add]
  change _ + shortcutOddCount i (T^[t] x) = _
  rw [h.1]

lemma warp_stop_bias (h : DropsBelow (2^k) t x y) (a : warpFirst x s)
    (b : T^[s] x < 2^k) :
    |(2*(shortcutOddCount s x:ℝ)-s)-(2*(shortcutOddCount t x:ℝ)-t)| ≤ (k:ℝ)^2 ∧
      (t:ℝ) ≤ s ∧ (s:ℝ) ≤ t + (k:ℝ)^2 := by
  obtain ⟨i,r,u,v⟩ := warp_stop_remainder h a b
  have d : (i:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast r
  have w : (shortcutOddCount i y:ℝ) ≤ i := by exact_mod_cast shortcutOddCount_le i y
  rw [v,u,Nat.cast_add,Nat.cast_add,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;>
    linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) (shortcutOddCount i y)]

end CollatzConjecture.Ceiling.FirstHardClocks

namespace CollatzConjecture.Ceiling.FirstHardClocks
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail SimultaneousPassageClock DistinctPathBudget PassageCount FourthLevelFlux ComponentContrast
open NeighbourSlopeWalk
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

/-- Record the errors in the two coordinates separately. -/
def warpClose (j x s : ℕ) (B : ℝ) :=
  |scale*(s:ℝ)-((j:ℝ)+1)*Real.log 2| ≤ B ∧
  |2*(shortcutOddCount s x:ℝ)-s| ≤ B

lemma warp_hit_odd (p : DriftWindow a k j x)
    (u : 34 ≤ k) (v : k ≤ j) (l : 2^j ≤ x) (r : x < 2^(j+1))
    (h : warpFirst x s) (w : T^[s] x < 2^k) :
    warpClose j x s (2*driftBudget a (j+1)+4+2*(k:ℝ)^2) := by
  obtain ⟨t,y,e,g⟩ := p
  have B := warp_hit_log u v l r e
  have q : |2*(shortcutOddCount t x:ℝ)-t| ≤ 2*driftBudget a (j+1)+4 := by
    have d : |Real.log 3*(2*(shortcutOddCount t x:ℝ)-t)| ≤ 2*driftBudget a (j+1)+4 := by
      rw [drift_scale,abs_le] at g
      rw [abs_le] at B ⊢
      constructor <;> linarith only [g.1,g.2,B.1,B.2]
    rw [abs_mul,abs_of_pos (Real.log_pos (by norm_num : (1:ℝ)<3))] at d
    exact (le_mul_of_one_le_left (abs_nonneg _)
      (by linarith only [Real.log_three_gt_d9])).trans d
  obtain ⟨d,f,z⟩ := warp_stop_bias e h w
  have a1 : (k:ℝ) ≤ (k:ℝ)^2 := by
    nlinarith [show (34:ℝ) ≤ k by exact_mod_cast u]
  have o : 0 ≤ scale := by linarith [drift_lower]
  have C : scale ≤ 1 := by rw [drift_scale]; linarith [Real.log_three_gt_d9,Real.log_two_lt_d9]
  have k1 := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith
    [Real.log_two_lt_d9]) (Nat.cast_nonneg (α:=ℝ) k)
  have k2 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k)
    (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have g0 := (abs_nonneg _).trans g
  rw [warpClose,abs_le,abs_le]
  rw [abs_le] at d q g
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith [mul_le_mul_of_nonneg_left f o, mul_le_mul_of_nonneg_left z o,
      mul_le_mul_of_nonneg_right C (sq_nonneg (k:ℝ)),sq_nonneg (k:ℝ)]

end CollatzConjecture.Ceiling.FirstHardClocks

namespace CollatzConjecture.Ceiling.FirstHardClocks
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail SimultaneousPassageClock DistinctPathBudget PassageCount FourthLevelFlux ComponentContrast
open NeighbourSlopeWalk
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

lemma warp_j_root (p : 34 ≤ k) (v : k^4 ≤ j) :
    (k:ℝ)^2 ≤ driftUnit (j+1) := by
  have a : 1 ≤ Real.log (↑(j+1:ℕ):ℝ) := by
    have d : 3 ≤ j+1 := by
      have := Nat.pow_le_pow_left p 4
      omega
    exact (by linarith [Real.log_three_gt_d9] : (1:ℝ) ≤ Real.log 3).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast d))
  unfold driftUnit
  apply Real.le_sqrt_of_sq_le
  have f : ((k:ℝ)^2)^2 ≤ (↑(j+1:ℕ):ℝ) := by
    rw [← pow_mul]
    exact_mod_cast v.trans (Nat.le_succ j)
  exact f.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) a)

def warpWindow (a j x : ℕ) :=
  ∃ s : ℕ, warpFirst x s ∧ warpClose j x s (2*driftBudget (4*a) (j+1)+6*driftUnit (j+1))

lemma warp_window_of_low (p : 34 ≤ k) (v : k^4 ≤ j) (l : 2^j ≤ x) (r : x < 2^(j+1))
    (h : warpFirst x s) (w : T^[s] x < 2^k) (e : DriftWindow (4*a) k j x) :
    warpWindow a j x := by
  have d : k ≤ j := (Nat.le_self_pow (by decide : 4 ≠ 0) k).trans v
  obtain ⟨f,g⟩ := warp_hit_odd e p d l r h w
  have z : (1:ℝ) ≤ (k:ℝ)^2 := by
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  exact ⟨s,h,by linarith [warp_j_root p v],by linarith [warp_j_root p v]⟩

end CollatzConjecture.Ceiling.FirstHardClocks

namespace CollatzConjecture.Ceiling.FirstHardClocks
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail SimultaneousPassageClock DistinctPathBudget PassageCount FourthLevelFlux ComponentContrast
open NeighbourSlopeWalk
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

/-- No upper cutoff on the bit index in the exceptional set. -/
def warpOutside (a m x : ℕ) :=
  ∃ j ≥ (233*m)^4, 2^j ≤ x ∧ x < 2^(j+1) ∧ ¬warpWindow a j x

def warpBig (m x : ℕ) :=
  ∃ s : ℕ, warpFirst x s ∧ warpBlock m ≤ T^[s] x

lemma warp_cover (p : 0 < m) (a N : ℕ) :
    population (warpOutside a m) N ⊆
      population (DriftOutside (4*a) m) N ∪ population (warpBig m) N := by
  intro x b
  obtain ⟨xN,j,v,l,r,w⟩ := mem_filter.mp b
  by_cases e : DriftWindow (4*a) (233*m) j x
  · obtain ⟨s,_,h⟩ := warp_first_exists r
    have d : 34 ≤ 233*m := by omega
    have u : warpBlock m ≤ T^[s] x := le_of_not_gt fun f =>
      w (warp_window_of_low d v l r h f e)
    exact mem_union_right _ (mem_filter.mpr ⟨xN,s,h,u⟩)
  have f : 233*m ≤ j := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans v
  exact mem_union_left _ (mem_filter.mpr ⟨xN,233*m,by omega,j,f,l,r,e⟩)

set_option maxRecDepth 4096 in
lemma warp_big_rate (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ m : ℕ in atTop, ∀ N : ℕ,
      ((population (warpBig m) N).card : ℝ)*(m:ℝ)^a ≤ B*N := by
  obtain ⟨B,h,f⟩ := warp_hard_tail
  have g := tendsto_pow_const_mul_const_pow_of_lt_one a warpRate_pos.le warpRate_small
  refine ⟨B,h,?_⟩
  filter_upwards [g.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with m d N
  have v := f m N (population (warpBig m) N) (filter_subset ..) (fun _ z =>
    (mem_filter.mp z).2)
  change (m:ℝ)^a * warpRate^m < 1 at d
  rw [mul_comm] at d
  exact (mul_le_mul_of_nonneg_right v (by positivity)).trans (by
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by positivity) d.le)

end CollatzConjecture.Ceiling.FirstHardClocks

namespace CollatzConjecture.Ceiling.FirstHardClocks
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail SimultaneousPassageClock DistinctPathBudget PassageCount FourthLevelFlux ComponentContrast
open NeighbourSlopeWalk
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

theorem warp_any_shell (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ m : ℕ in atTop, ∀ N : ℕ,
      ((population (warpOutside a m) N).card : ℝ)*(m:ℝ)^(4*a) ≤ B*N := by
  obtain ⟨B,h,f⟩ := warp_big_rate (4*a)
  obtain ⟨C,c,g⟩ := drift_simultaneous (4*a)
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,f,g] with m d e b N
  have p := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (warp_cover d a N)).trans (card_union_le _ _))
  rw [Nat.cast_add] at p
  refine (mul_le_mul_of_nonneg_right p (by positivity)).trans ?_
  rw [add_mul,add_mul]
  exact add_le_add (b N) (e N)

/-- Pass from the actual bit index to a multiple of 233 below
its fourth root, without a real-power rounding convention. -/
lemma warp_fourth_floor (j : ℕ) :
    let m := (Nat.sqrt (Nat.sqrt j))/233
    (233*m)^4 ≤ j ∧ j < (233*(m+1))^4 := by
  dsimp only
  let k := Nat.sqrt (Nat.sqrt j)
  have f : k^4 ≤ j := by
    have d : k*k ≤ Nat.sqrt j := Nat.sqrt_le _
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq,sq]
    exact (Nat.mul_le_mul d d).trans (Nat.sqrt_le _)
  have g : j < (k+1)^4 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq,sq,← Nat.sqrt_lt,← Nat.sqrt_lt]
    exact Nat.lt_succ_self k
  constructor
  · exact (Nat.pow_le_pow_left (Nat.mul_div_le k 233) 4).trans f
  · exact g.trans_le (Nat.pow_le_pow_left (by unfold k; omega) 4)

end CollatzConjecture.Ceiling.FirstHardClocks

namespace CollatzConjecture.Ceiling.FirstHardClocks
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail SimultaneousPassageClock DistinctPathBudget PassageCount FourthLevelFlux ComponentContrast
open NeighbourSlopeWalk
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

def warpBeyond (a k x : ℕ) :=
  ∃ j ≥ k, 2^j ≤ x ∧ x < 2^(j+1) ∧ ¬warpWindow a j x

/-- All first hard dates AND their odd counts obey the same
square-root log windows, with an exceptional set charged once
on the original sample, simultaneously for every octave index
at least k. The clock uses natural logs. -/
theorem warp_hard_clock (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ,
      ((population (warpBeyond a k) N).card : ℝ)*((k:ℝ)+1)^a ≤ B*N := by
  obtain ⟨B,h,f⟩ := warp_any_shell a
  obtain ⟨M,u⟩ := eventually_atTop.mp f
  refine ⟨B * 466^(4*a),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((233*(M+1))^4)] with k b N
  let m := (Nat.sqrt (Nat.sqrt k))/233
  have p : (233*m)^4 ≤ k ∧ k < (233*(m+1))^4 := warp_fourth_floor k
  have e : M < m := by
    by_contra! q
    exact (not_lt.mpr b) (p.2.trans_le (Nat.pow_le_pow_left (by omega) 4))
  have g : k+1 ≤ (466*m)^4 :=
    Nat.le_trans p.2 (Nat.pow_le_pow_left (by omega) _)
  have w : ((k:ℝ)+1)^a ≤ (466:ℝ)^(4*a) * (m:ℝ)^(4*a) := by
    rw [← mul_pow,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast g) _
  have sub : population (warpBeyond a k) N ⊆ population (warpOutside a m) N := by
    intro x z
    obtain ⟨i,j,r,v,l,o⟩ := mem_filter.mp z
    exact mem_filter.mpr ⟨i,j,p.1.trans r,v,l,o⟩
  refine (mul_le_mul (Nat.cast_le.mpr (card_le_card sub)) w (by positivity)
    (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm, show B*466^(4*a)*N=(466:ℝ)^(4*a)*(B*N) by ring]
  exact mul_le_mul_of_nonneg_left (u m e.le N) (by positivity)

end CollatzConjecture.Ceiling.FirstHardClocks

namespace CollatzConjecture.Ceiling.FirstHardClocks
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail SimultaneousPassageClock DistinctPathBudget PassageCount FourthLevelFlux ComponentContrast
open NeighbourSlopeWalk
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

/-- The window leaves a linear reserve before date 5b, for
all arguments in the two caller ranges [2^b, 2^(b+5)). -/
lemma warp_reserve (a : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ j : ℕ, b ≤ j → j ≤ b+4 → ∀ x : ℕ,
      warpWindow a j x → ∃ t, warpFirst x t ∧ 10*t ≤ 49*b := by
  let C := (2:ℝ)*(240*(↑(4*a:ℕ)+1))+6
  obtain ⟨K,u⟩ := eventually_atTop.mp (drift_growth C
    (by norm_num : (0:ℝ) < 1/1000))
  filter_upwards [eventually_ge_atTop (max 1000 K)] with b d j l r x p
  obtain ⟨t,h,v,_⟩ := p
  refine ⟨t,h,?_⟩
  have g : (1000:ℝ) ≤ b := by exact_mod_cast show 1000 ≤ b by omega
  have z : (j:ℝ) ≤ (b:ℝ)+4 := by exact_mod_cast r
  have e := u (j+1) (by omega)
  rw [driftBudget,abs_le] at v
  have f : scale*t ≤ ((j:ℝ)+1)*(Real.log 2+1/1000) := by
    unfold C at e
    push_cast at e v
    linarith only [e,v.2]
  have s : 143/1000 ≤ scale := by
    rw [drift_scale]
    linarith only [Real.log_two_gt_d9,Real.log_three_lt_d9]
  have t1 := mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α:=ℝ) t)
  have t2 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (show (0:ℝ) ≤ (j:ℝ)+1 by positivity)
  have w : 10*(t:ℝ) ≤ 49*(b:ℝ) := by linarith only [t1,t2,g,z,f]
  exact_mod_cast w

end CollatzConjecture.Ceiling.FirstHardClocks

namespace CollatzConjecture.Ceiling.FirstHardClocks
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail SimultaneousPassageClock DistinctPathBudget PassageCount FourthLevelFlux ComponentContrast
open NeighbourSlopeWalk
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

def warpLag (b x : ℕ) :=
  2^b ≤ x ∧ x < 2^(b+5) ∧ ¬∃ t, warpFirst x t ∧ 10*t ≤ 49*b

theorem warp_hard_deadline_power (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ b : ℕ in atTop, ∀ N : ℕ,
      ((population (warpLag b) N).card : ℝ)*((b:ℝ)+1)^a ≤ B*N := by
  obtain ⟨B,h,f⟩ := warp_hard_clock a
  refine ⟨B,h,?_⟩
  filter_upwards [f,warp_reserve a] with b u d N
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_))
    (by positivity)).trans (u N)
  intro x r
  obtain ⟨g,l,v,w⟩ := mem_filter.mp r
  let j := Nat.log 2 x
  have p := Nat.pow_log_le_self 2 (show x ≠ 0 from (lt_of_lt_of_le
    (by positivity : 0 < (2:ℕ)^b) l).ne')
  have q := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  have i : b < j+1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (l.trans_lt q)
  have e : j < b+5 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (p.trans_lt v)
  exact mem_filter.mpr ⟨g,j,by omega,p,q,fun z => w (d j (by omega) (by omega) x z)⟩

end CollatzConjecture.Ceiling.FirstHardClocks
