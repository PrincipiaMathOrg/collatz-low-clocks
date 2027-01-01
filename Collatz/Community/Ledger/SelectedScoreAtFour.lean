import Collatz.Community.Ledger.SelectedLandingRates
import Collatz.Community.Ledger.SelectedBlockTime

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
# One direction of the selected 64-step criterion at 4

For Matthew Hart n-9443a4ec93, Anton Shakov n-a9bd8a5d1a and
Ryan Sandford n-00a7c0ba54. Uses the trit and density modules
by jtsonis based on work by Lech Mazur, the progression argument
of Eric Hou, the signed comparison of Sven Ullrich n-ec5c699490,
and the proofs in SelectedBlockTime and SelectedLandingRates.

Use the actual block count and score of WholeOctaveBlocks, with
B=3x+2 on every original x from the selected subset of the octave.
Only unequal first entries below 2^U are needed for the upper.
Let H_n be the reciprocal sum on the unrestricted level T^n x=4
and L(M) the sum of scale-H_n up to but excluding M.

* channel_used. Keep the 64 steps of each complete block.
  Their total is bounded in Q units by the sum of the fixed
  delay tails D_n up to M, plus O(log k + M/k).
* channel_compare. That delay sum differs from L(M) by O(1).
* channel_score, channel_log. Uniformly for k^100+1 <= 2^U
  and U <= k/2, score <= C Q (log k + max(L(M),0) + M/k).
  In particular the unproved L(M) <= A kk(M) upper implies
  the required logarithmic score bound for M <= k.
* channel_area. The actual sum of surviving complete-block
  counts over ALL layers is equivalent to the signed score at
  the logarithmic scale. No final-date converse is assumed.

No comparison inputs from the paper are assumed. The reverse
implication and the needed arithmetic upper are not proved here.
-/

namespace CollatzConjecture.Ceiling.SelectedScoreAtFour
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount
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

open MovingLanding (entry entry_at)

/-- At every retained complete-block position, the vertex from
which the score starts is the actual first entry of the original
B arm at or below k^100. No use of the later A suffix. -/
lemma channel_restart (r : k^100+1 ≤ 2^U)
    (j : t < 64*blockNumber k U M x) : EstuaryLate (k^100) t x := by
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
    have a : 15 < T^[t] y := (length_bounds k M v).2 t j
    rw [EstuaryLate,w,Settled]
    omega
  omega

lemma channel_block (r : k^100+1 ≤ 2^U) (M x h : ℕ) :
    64*(blockNumber k U M x:ℝ) ≤
      h+∑ n ∈ range M, MovingLanding.flag (EstuaryLate (k^100) (n+h) x) := by
  let b := 64*blockNumber k U M x
  have v : b ≤ M := number_le ..
  have e : (∑ n ∈ range (b-h), MovingLanding.flag (EstuaryLate (k^100) (n+h) x)) = (↑(b-h:ℕ):ℝ) := by
    refine (sum_congr rfl (g:=fun _ => (1:ℝ)) (fun n m => MovingLanding.flag_yes (channel_restart (M:=M) r ?_))).trans ?_
    · have a := mem_range.mp m
      change n+h < b
      omega
    rw [sum_const,card_range,nsmul_eq_mul,mul_one]
  refine le_trans (b:=(h:ℝ)+(↑(b-h:ℕ):ℝ)) ?_ ?_
  · exact_mod_cast (show b ≤ h+(b-h) by omega)
  rw [← e]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
    (range_mono (by omega)) (fun _ _ _ => (MovingLanding.flag_bounds _).1))

end CollatzConjecture.Ceiling.SelectedScoreAtFour

namespace CollatzConjecture.Ceiling.SelectedScoreAtFour
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount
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

lemma channel_time (r : k^100+1 ≤ 2^U) (M h : ℕ) (S : Finset ℕ) :
    tideUsed k U M S ≤ S.card*(h:ℝ) +
    ∑ n ∈ range M, facetCount S 1 2 (EstuaryLate (k^100) (n+h)) := by
  refine (sum_le_sum (s:=S) (fun x _ => channel_block r M (3*x+2) h)).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  simp only [facetCount,ferryArm,pow_one]

lemma channel_price {B : ℝ} (D : ℕ → ℝ)
    (h : ∀ i, Real.sqrt k * w i ≤ B*2^k*(D i + 1/(k:ℝ))) :
    Real.sqrt k * (∑ i ∈ range M, w i) ≤
      B*2^k*((∑ i ∈ range M, D i) + (M:ℝ)/k) := by
  rw [mul_sum]
  refine (sum_le_sum (fun i _ => h i)).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one_div]

end CollatzConjecture.Ceiling.SelectedScoreAtFour

namespace CollatzConjecture.Ceiling.SelectedScoreAtFour
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount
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

noncomputable def channelTail (M : ℕ) := ∑ n ∈ range M, deltaDelay delta_gate n

lemma channel_nn (M : ℕ) : 0 ≤ channelTail M :=
  sum_nonneg fun _ _ => delta_tail_nn _ _

/-- All complete-block positions on the selected rows, keeping the
original normalization, both orders and arbitrary further selection. -/
theorem channel_used :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧
    ∀ k U M : ℕ, d ≤ k → k^100+1 ≤ 2^U → U ≤ k/2 →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart (2^U) x) →
      Real.sqrt k * tideUsed k U M S ≤ C*2^k*
        ((↑(300*kk (k^100):ℕ):ℝ) + (channelTail M + (M:ℝ)/k)) := by
  obtain ⟨L,D,B,_,hB,z⟩ := estuary_select (by decide : 0 < 1)
  obtain ⟨J,hJ,p⟩ := tide_rows
  refine ⟨1032+L+D,max J B,by positivity,?_⟩
  intro k U M h r u S g f
  let R := k^100
  let q := 300*kk R
  have i : 2^U ≤ (2:ℕ)^(k/2) := Nat.pow_le_pow_right (by decide) u
  have l : 2 ≤ R := (show 2 ≤ k by omega).trans (Nat.le_self_pow (by decide : 100 ≠ 0) k)
  have w (n : ℕ) : Real.sqrt k * facetCount S 1 2 (EstuaryLate R (n+q)) ≤
      B*2^k*(deltaDelay delta_gate n + 1/(k:ℝ)) := by
    simpa only [pow_one] using z k R (2^U) 1 2 (n+q) n
      (by omega) (by omega) l (r.trans i) i (by decide) le_rfl S g f
  have t := channel_price (M:=M) _ w
  refine (mul_le_mul_of_nonneg_left (channel_time r M q S) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_add,mul_add (max J B * (2:ℝ)^k),← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right
    ((p k U (by omega) u S g f).trans (mul_le_mul_of_nonneg_right
      (le_max_left ..) (by positivity))) (by positivity)) ?_
  refine t.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) ?_)
  exact add_nonneg (channel_nn M) (by positivity)

end CollatzConjecture.Ceiling.SelectedScoreAtFour

namespace CollatzConjecture.Ceiling.SelectedScoreAtFour
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount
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

/-- The signed cumulative deficit of the actual reciprocal levels at 4. -/
noncomputable def channelGap (M : ℕ) := ∑ n ∈ range M, (scale-lakeLevel n)

lemma channel_compare :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M, |channelGap M-channelTail M| ≤ B := by
  let e := fun n => scale - lakeLevel n - deltaDelay delta_gate n
  have v : Summable (fun n => |e n|) := (delta_comparison delta_gate).abs
  refine ⟨∑' i, |e i|,tsum_nonneg (fun i => abs_nonneg (e i)),fun M => ?_⟩
  rw [channelGap, channelTail, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (v.sum_le_tsum (range M) (fun _ _ => abs_nonneg _))

lemma channel_digits (k : ℕ) : kk (k^100) ≤ 100 * kk k := by
  rcases Nat.eq_zero_or_pos k with v|v
  · rw [v];decide
  have a : k < 3^kk k := Nat.lt_pow_succ_log_self (by decide : 1 < 3) _
  have g : k^100 < 3^(100*kk k) := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_lt_pow_left a (by decide)
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by positivity) g)

lemma channel_stamp (k : ℕ) : (↑(300*kk (k^100):ℕ):ℝ) ≤ 30000*kk k := by
  exact_mod_cast (show 300*kk (k^100) ≤ 30000*kk k by have := channel_digits k;omega)

end CollatzConjecture.Ceiling.SelectedScoreAtFour

namespace CollatzConjecture.Ceiling.SelectedScoreAtFour
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount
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

lemma channel_lower (k U M x : ℕ) :
    7/16*(64*(blockNumber k U M (3*x+2):ℝ)) - 48*kk (k^100) ≤
      armScore k U M (3*x+2) := by
  let v := launch k U (3*x+2)
  have p := armed k M (launched k U (show 0 < 3*x+2 by omega))
  unfold armScore
  dsimp only [blockNumber]
  split
  · rename_i h
    have r : k^100 ≤ 2^(2*kk (k^100)) := by
      rw [pow_mul]
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 3) (k^100)).le.trans
        (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
    have z := (signed_blocks p (h.2.trans r) (length_bounds k M v).2).1
    push_cast at z
    dsimp only [v] at z
    linarith only [z]
  simp [blockScore]

theorem channel_sandwich (k U M : ℕ) (S : Finset ℕ) :
    7/16*tideUsed k U M S - S.card*(48*kk (k^100)) ≤ tideScore k U M S ∧
    tideScore k U M S ≤ 62*tideUsed k U M S := by
  refine ⟨?_,(tide_bands k U M S).2⟩
  have v := sum_le_sum (s:=S) (fun n _ => channel_lower k U M n)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at v
  exact v

end CollatzConjecture.Ceiling.SelectedScoreAtFour

namespace CollatzConjecture.Ceiling.SelectedScoreAtFour
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount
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

lemma channel_budget :
    ∃ B : ℝ, 0 < B ∧ ∀ k M : ℕ,
    (↑(300*kk (k^100):ℕ):ℝ) + (channelTail M + (M:ℝ)/k) ≤
      B*(kk k + max (channelGap M) 0 + (M:ℝ)/k) := by
  obtain ⟨A,hA,h⟩ := channel_compare
  refine ⟨30000+A,by positivity,?_⟩
  intro k M
  have v := le_max_left (channelGap M) 0
  have m := le_max_right (channelGap M) 0
  have g : 0 ≤ (M:ℝ)/k := by positivity
  have a : (1:ℝ) ≤ kk k := delta_digit k
  have j := mul_le_mul_of_nonneg_left (show 1 ≤ kk k + max (channelGap M) 0 + (M:ℝ)/k by
    linarith only [a,m,g]) hA
  linarith only [j,g,v,m,(abs_le.mp (h M)).1,channel_stamp k]

/-- An upper bound for the actual signed score from the cumulative
deficit of the one unrestricted inverse level at 4. -/
theorem channel_score :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧
    ∀ k U M : ℕ, d ≤ k → k^100+1 ≤ 2^U → U ≤ k/2 →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart (2^U) x) →
      Real.sqrt k * tideScore k U M S ≤ C*2^k*
        (kk k + max (channelGap M) 0 + (M:ℝ)/k) := by
  obtain ⟨d,C,hC,p⟩ := channel_used
  obtain ⟨B,hB,g⟩ := channel_budget
  refine ⟨d,62*C*B,by positivity,?_⟩
  intro k U M h r u S l v
  refine (mul_le_mul_of_nonneg_left (channel_sandwich k U M S).2 (Real.sqrt_nonneg _)).trans ?_
  rw [mul_left_comm]
  have z := (p k U M h r u S l v).trans
    (mul_le_mul_of_nonneg_left (g k M) (by positivity))
  exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 62)).trans_eq (by ring)

end CollatzConjecture.Ceiling.SelectedScoreAtFour

namespace CollatzConjecture.Ceiling.SelectedScoreAtFour
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount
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

/-- The arithmetic condition touches only the reciprocal level.
The selected signed upper follows for every M up to k. -/
theorem channel_log {A : ℝ} (v : 0 ≤ A) (w : ∀ M, channelGap M ≤ A*kk M) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧
    ∀ k U M : ℕ, d ≤ k → k^100+1 ≤ 2^U → U ≤ k/2 → M ≤ k →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart (2^U) x) →
      Real.sqrt k * tideScore k U M S ≤ C*2^k*kk k := by
  obtain ⟨d,C,hC,p⟩ := channel_score
  refine ⟨d+1,C*(A+2),by positivity,?_⟩
  intro k U M h r u l S g b
  have a : max (channelGap M) 0 ≤ A*kk k := by
    refine max_le ((w M).trans (mul_le_mul_of_nonneg_left ?_ v)) (by positivity)
    exact_mod_cast (show kk M ≤ kk k from Nat.succ_le_succ (Nat.log_mono_right l))
  have j : (M:ℝ)/k ≤ 1 :=
    (div_le_one (by exact_mod_cast (show 0 < k by omega))).mpr (by exact_mod_cast l)
  have f : (kk k:ℝ) + max (channelGap M) 0 + (M:ℝ)/k ≤ (A+2)*kk k := by
    linarith only [a,j,delta_digit k]
  exact ((p k U M (by omega) r u S g b).trans
    (mul_le_mul_of_nonneg_left f (by positivity))).trans_eq (by ring)

end CollatzConjecture.Ceiling.SelectedScoreAtFour

namespace CollatzConjecture.Ceiling.SelectedScoreAtFour
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount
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

/-- Each layer keeps the *same* rows, restart decisions and clock as the
original score. The index is the completed block count, starting at one. -/
noncomputable def channelRows (k U M : ℕ) (S : Finset ℕ) (i : ℕ) :=
  S.filter (fun x => i < blockNumber k U M (3*x+2))

noncomputable def channelArea (k U M : ℕ) (S : Finset ℕ) :=
  ∑ i ∈ range (M/64), ((channelRows k U M S i).card:ℝ)

lemma channel_layers (k U M : ℕ) (S : Finset ℕ) :
    tideUsed k U M S = 64*channelArea k U M S := by
  let f := fun x => blockNumber k U M (3*x+2)
  have w (x : ℕ) : (f x:ℝ) = ∑ i ∈ range (M/64), if i < f x then (1:ℝ) else 0 := by
    have e : f x ≤ M/64 := (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
      (by rw [mul_comm];exact number_le ..)
    have g : (range (M/64)).filter (fun i => i < f x) = range (f x) := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [sum_boole,g,card_range]
  unfold tideUsed channelArea
  rw [← mul_sum]
  change 64*(∑ x ∈ S, (f x:ℝ)) = _
  simp_rw [w]
  rw [sum_comm]
  simp only [channelRows,f,sum_boole]

theorem channel_area (k U M : ℕ) (S : Finset ℕ) :
    28*channelArea k U M S - S.card*(48*kk (k^100)) ≤ tideScore k U M S ∧
    tideScore k U M S ≤ 3968*channelArea k U M S := by
  have q := channel_sandwich k U M S
  rw [channel_layers] at q
  constructor <;> linarith only [q.1,q.2]

end CollatzConjecture.Ceiling.SelectedScoreAtFour
