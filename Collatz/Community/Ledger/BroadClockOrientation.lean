import Collatz.Community.Ledger.SelectedScoreAtFour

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
# A finite orientation bound on two arms with the broad upper clock

For Ryan Sandford n-5d936fa00b and n-0f15084d1a on the assembly
from Anton Shakov n-a9bd8a5d1a and Matthew Hart's square-root route.
Based on the finite merger via jtsonis's folded chain and the slow
records of Eric Hou. Uses the existing SelectedBlockTime,
UniformPassagePower and SelectedScoreAtFour.

The sample changes from a window around the center to an upper
clock of 150(k+3) on each arm. Keep unequal first entries below
2^U in either order. The B arm alone pays the actual signed sum
P from complete 64-blocks in WholeOctaveBlocks. A missed restart
costs zero in P and is included in the separate errors.

* broad_estimate bounds V, the count reaching 1 from x but failing
  from 3x+2. With Q=2^k/sqrt k,
    M V <= 10 P + O(Q (log k + M/sqrt k)).
  The estimate enforces its finite time and power conditions.
* broad_brief at U=floor(k^(1/4)), M=ceil(k^(1/3)) gives
  V << 2^k/k^(3/4) from just k^(3/4) P << M 2^k.
  The stronger sqrt k P << 2^k log k suffices as well.
* broad_linear at U=700 floor((log_2 k)/7), M=k gives
  V << 2^k/k from P << 2^k. Here the restart is immediate.

Neither signed upper is proved. The broad-clock score can differ
from a narrower score and can have either sign.
-/

namespace CollatzConjecture.Ceiling.BroadClockOrientation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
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

/-- Both upper entries are observed through the common broad clock.
No window around the mean, and no restriction on the order. -/
noncomputable def broadRows (k U : ℕ) :=
  (inputRow k).filter (fun x =>
    launch k U x < 2^U ∧ launch k U (3*x+2) < 2^U ∧
    launch k U x ≠ launch k U (3*x+2))

noncomputable def broadScore (k U M : ℕ) := tideScore k U M (broadRows k U)

noncomputable def broadViolations (k : ℕ) :=
  (inputRow k).filter (fun x => ReachesOne x ∧ ¬ ReachesOne (3*x+2))

def broadHeight (k : ℕ) := 700*(Nat.log 2 k/7)

lemma broad_subset (k U : ℕ) : broadRows k U ⊆ Ico (2^k) (2*2^k) := by
  rw [← pow_succ']
  exact filter_subset ..

lemma broad_apart (h : x ∈ broadRows k U) : ferryApart (2^U) x := by
  obtain ⟨_,i,j,w⟩ := mem_filter.mp h
  exact ⟨_,_,_,_,lag_drops i,lag_drops j,w⟩

lemma broad_rows :
    ∃ B : ℝ, 0 < B ∧ ∀ k U : ℕ, 1032 ≤ k → U ≤ k/2 →
      Real.sqrt k * (broadRows k U).card ≤ B*2^k := by
  obtain ⟨B,h,b⟩ := tide_rows
  exact ⟨B,h,fun k U v q => b k U v q _ (broad_subset ..) (fun _ z => broad_apart z)⟩

lemma broad_launch (k U x : ℕ) : ReachesOne (launch k U x) ↔ ReachesOne x :=
  (one_after x _).symm

lemma broad_differ (v : x ∈ broadViolations k) (U : ℕ) :
    launch k U x ≠ launch k U (3*x+2) := by
  obtain ⟨_,a,b⟩ := mem_filter.mp v
  intro e
  have g := (broad_launch k U x).mpr a
  rw [e] at g
  exact b ((broad_launch ..).mp g)

end CollatzConjecture.Ceiling.BroadClockOrientation

namespace CollatzConjecture.Ceiling.BroadClockOrientation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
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

/-- Failure to see A, or either a late launch or a slow restart on B. -/
noncomputable def broadLoss (k U : ℕ) :=
  population (LateThrough U (k+3)) (2^(k+1)) ∪ exceptionalArms k U (broadHeight k)

lemma broad_loss :
    ∃ B : ℝ, 0 < B ∧ ∀ k U : ℕ, broadHeight k ≤ U →
      (k:ℝ) * (broadLoss k U).card ≤ B*2^k := by
  obtain ⟨A,t,g⟩ := late_power
  obtain ⟨B,h,b⟩ := exceptional_power
  refine ⟨128*(2*A+B),by positivity,?_⟩
  intro k U q
  let D := (2:ℝ)^(5*(broadHeight k/350))
  have a : (k:ℝ) ≤ 128*D :=
    (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) k)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=3*(Nat.log 2 k/7)))).trans (scale_gap k)
  have z := g U (k+3) (2^(k+1)) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
  let S := population (LateThrough U (k+3)) (2^(k+1))
  let W := exceptionalArms k U (broadHeight k)
  have w : (S.card:ℝ)*D ≤ A*2^(k+1) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : 5*(broadHeight k/350) ≤ 5*(U/350))) (Nat.cast_nonneg (α:=ℝ) S.card)).trans ?_
    exact_mod_cast z
  have y : (W.card:ℝ)*D ≤ B*2^k := by
    have d := b k U (broadHeight k) q
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at d
    exact d
  have e : ((broadLoss k U).card:ℝ) ≤ S.card+W.card := by
    exact_mod_cast card_union_le S W
  rw [pow_succ] at w
  exact (mul_le_mul a e (by positivity) (by unfold D;positivity)).trans (by linarith only [w,y])

end CollatzConjecture.Ceiling.BroadClockOrientation

namespace CollatzConjecture.Ceiling.BroadClockOrientation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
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

lemma broad_kept (v : x ∈ broadViolations k) (e : x ∉ broadLoss k U) :
    x ∈ broadRows k U ∧ ¬ armDelay k U (broadHeight k) (3*x+2) := by
  have a := (mem_filter.mp v).1
  have h : ¬ armDelay k U (broadHeight k) (3*x+2) := fun g =>
    e (mem_union_right _ (mem_filter.mpr ⟨a,g⟩))
  refine ⟨mem_filter.mpr ⟨a,?_,(no_delay h).1,broad_differ v _⟩,h⟩
  have g := mem_Ico.mp a
  have z : x ∈ Icc 1 (2^(k+1)) :=
    mem_Icc.mpr ⟨(Nat.two_pow_pos k).trans_le g.1,g.2.le⟩
  exact lt_of_not_ge fun f =>
    e (mem_union_left _ (mem_filter.mpr ⟨z,lag_none (H:=2^U) (L:=150*(k+3)) (x:=x) f⟩))

lemma broad_fast (t : 0 < k) (q : 150*U ≤ M/2 ∨ 2^U ≤ k^100)
    (g : ¬armDelay k U (broadHeight k) x) :
    waitTime k M (launch k U x) ≤ M/2 ∧ restartAt k M (launch k U x) ≤ k^100 := by
  obtain ⟨a,i,b,h⟩ := no_delay g
  rcases q with q|q
  · obtain ⟨w,z⟩ := wait_enough (scale_700 t) (b.trans q) h
    exact ⟨w.trans (b.trans q),z⟩
  obtain ⟨w,z⟩ := wait_enough (v:=launch k U x) q (Nat.zero_le (M/2)) a
  exact ⟨w.trans (Nat.zero_le _),z⟩

lemma broad_long (t : 0 < k) (p : 252 ≤ M) (q : 150*U ≤ M/2 ∨ 2^U ≤ k^100)
    (v : x ∈ broadViolations k) (e : x ∉ broadLoss k U) :
    M ≤ 4*(64*blockNumber k U M (3*x+2)) := by
  have h := (broad_kept v e).2
  obtain ⟨w,z⟩ := broad_fast t q h
  have d : ¬ ReachesOne (launch k U (3*x+2)) :=
    mt (broad_launch ..).mp (mem_filter.mp v).2.2
  have y := blocks_survive (k:=k) (M:=M) (launched k U (by omega : 0 < 3*x+2)) d
  dsimp only [blockNumber]
  rw [ite_eq_left (And.intro (no_delay h).1 z)]
  omega

end CollatzConjecture.Ceiling.BroadClockOrientation

namespace CollatzConjecture.Ceiling.BroadClockOrientation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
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

lemma broad_count (t : 0 < k) (p : 252 ≤ M) (q : 150*U ≤ M/2 ∨ 2^U ≤ k^100) :
    (M:ℝ)*(broadViolations k).card ≤
      M*(↑(broadLoss k U).card:ℝ) + 4*tideUsed k U M (broadRows k U) := by
  let V := broadViolations k \ broadLoss k U
  have b : V ⊆ broadRows k U := by
    intro x h
    obtain ⟨v,e⟩ := mem_sdiff.mp h
    exact (broad_kept v e).1
  have a (x : ℕ) (u : x ∈ V) :
      (M:ℝ) ≤ 4*(64*(blockNumber k U M (3*x+2):ℝ)) := by
    obtain ⟨v,e⟩ := mem_sdiff.mp u
    exact_mod_cast broad_long t p q v e
  have y := sum_le_sum a
  rw [sum_const,nsmul_eq_mul,← mul_sum] at y
  have w : (↑(broadViolations k).card:ℝ) ≤ (broadLoss k U).card+V.card := by
    have d := card_sdiff_add_card_inter (broadViolations k) (broadLoss k U)
    have g := card_le_card (show broadViolations k ∩ broadLoss k U ⊆ broadLoss k U from inter_subset_right)
    have z : (broadViolations k).card ≤ (broadLoss k U).card+V.card := by unfold V;omega
    exact_mod_cast z
  have k₀ : (M:ℝ)*V.card ≤ 4*tideUsed k U M (broadRows k U) := by
    rw [mul_comm]
    exact y.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg b
      (fun x _ _ => by positivity)) (by norm_num))
  exact (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (M:ℝ))).trans
    (by rw [mul_add];exact add_le_add le_rfl k₀)

end CollatzConjecture.Ceiling.BroadClockOrientation

namespace CollatzConjecture.Ceiling.BroadClockOrientation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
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

lemma broad_toll (k U M : ℕ) :
    4*tideUsed k U M (broadRows k U) ≤ 10*broadScore k U M +
      48000*(↑(broadRows k U).card:ℝ)*kk k := by
  let S := broadRows k U
  have t : 0 ≤ tideUsed k U M S := sum_nonneg fun _ _ => by positivity
  have y := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (channel_digits k))
    (Nat.cast_nonneg (α:=ℝ) S.card)
  push_cast at y
  unfold broadScore
  linarith only [t,y,(channel_sandwich k U M S).1]

lemma broad_root (t : 0 < k) {V C : ℝ} (p : (k:ℝ)*V ≤ C) :
    Real.sqrt k * V ≤ C / Real.sqrt k := by
  have v : 0 < Real.sqrt k := by positivity
  rw [le_div_iff₀ v,mul_comm _ (Real.sqrt k),← mul_assoc,Real.mul_self_sqrt (by positivity)]
  exact p

/-- A finite estimate for the actual oriented count. The only
term involving the low trajectories is an explicitly computed sum. -/
theorem broad_estimate :
    ∃ B : ℝ, 0 < B ∧ ∀ k U M : ℕ, 1032 ≤ k → broadHeight k ≤ U → U ≤ k/2 →
    252 ≤ M → (150*U ≤ M/2 ∨ 2^U ≤ k^100) →
      M * Real.sqrt k * (broadViolations k).card ≤
        B * 2^k * ((kk k:ℝ)+M/Real.sqrt k) + 10*Real.sqrt k*broadScore k U M := by
  obtain ⟨A,u,a⟩ := broad_loss
  obtain ⟨C,c,d⟩ := broad_rows
  refine ⟨A+48000*C,by positivity,?_⟩
  intro k U M t l y p q
  have h : 0 < k := by omega
  have i := mul_le_mul_of_nonneg_left (broad_root h (a k U l)) (Nat.cast_nonneg (α:=ℝ) M)
  have f := mul_le_mul_of_nonneg_right (d k U t y) (Nat.cast_nonneg (α:=ℝ) (kk k))
  have g := mul_le_mul_of_nonneg_left ((broad_count h p q).trans
    (add_le_add le_rfl (broad_toll k U M))) (Real.sqrt_nonneg (k:ℝ))
  have e : 0 ≤ A * 2^k * (kk k:ℝ) := by positivity
  have w : 0 ≤ C * 2^k * ((M:ℝ)/Real.sqrt k) := by positivity
  simp only [div_eq_mul_inv] at i w ⊢
  linarith only [i,f,g,e,w]

end CollatzConjecture.Ceiling.BroadClockOrientation

namespace CollatzConjecture.Ceiling.BroadClockOrientation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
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

/-- Any saving in the total price of the retained scores gives
the same saving in the oriented count, within the two stated costs. -/
theorem broad_pay (B C : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ k U M : ℕ, 1032 ≤ k → broadHeight k ≤ U → U ≤ k/2 →
    252 ≤ M → (150*U ≤ M/2 ∨ 2^U ≤ k^100) →
    ∀ W : ℝ, 0 < W → W ≤ Real.sqrt k → W*kk k ≤ B*M →
      W*Real.sqrt k*broadScore k U M ≤ C*2^k*M →
      W*Real.sqrt k*(broadViolations k).card ≤ D*2^k := by
  obtain ⟨A,u,b⟩ := broad_estimate
  refine ⟨A*(|B|+1)+10*|C|,by positivity,?_⟩
  intro k U M h q w p r W z e t s
  have g : 0 < M := by omega
  have y : 0 < k := by omega
  have i : W*((M:ℝ)/Real.sqrt k) ≤ M :=
    (mul_le_mul_of_nonneg_right e (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have a : W*((kk k:ℝ)+M/Real.sqrt k) ≤ (|B|+1)*M := by
    rw [mul_add,add_mul,one_mul]
    exact add_le_add (t.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))) i
  have x := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ A*2^k)
  have f := mul_le_mul_of_nonneg_left (b k U M h q w p r) z.le
  have l := s.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (by positivity))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (M:ℝ))
  linarith only [x,f,l]

end CollatzConjecture.Ceiling.BroadClockOrientation

namespace CollatzConjecture.Ceiling.BroadClockOrientation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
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

lemma broad_log (a b : ℕ) (u : 1 < b) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 0 < k → (↑(Nat.log b k + 1):ℝ)^a ≤ B*k := by
  have v : (1:ℝ) < b := by exact_mod_cast u
  obtain ⟨A,t,g⟩ := headland_exp a (by positivity : (0:ℝ) ≤ 1/b)
    ((div_lt_one (by positivity)).mpr v)
  refine ⟨A*b,by positivity,?_⟩
  intro k p
  let i := Nat.log b k
  have h := g (i+1) (by omega)
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ'] at h
  have z : (b:ℝ)^i ≤ k := by exact_mod_cast Nat.pow_log_le_self b p.ne'
  exact h.trans (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_left z (by positivity))

lemma broad_budget :
    ∃ B : ℝ, 0 < B ∧ ∀ k M : ℕ, 0 < k → k ≤ 8*M^3 →
      (k:ℝ)^(1/4:ℝ)*kk k ≤ B*M := by
  obtain ⟨A,h,b⟩ := broad_log 12 3 (by decide)
  refine ⟨max (A*8^4) 1,by positivity,?_⟩
  intro k M p q
  have w : (k:ℝ) ≤ 8*(M:ℝ)^3 := by exact_mod_cast q
  have i : ((k:ℝ)^(1/4:ℝ))^12 = (k:ℝ)^3 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have l : A*8^4 ≤ (max (A*8^4) 1)^12 :=
    (le_max_left ..).trans (le_self_pow₀ (le_max_right ..) (by decide))
  apply le_of_pow_le_pow_left₀ (by decide : (12:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,i,mul_pow]
  calc
    _ ≤ (k:ℝ)^3 * (A*k) := mul_le_mul_of_nonneg_left (b k p) (by positivity)
    _ = A * (k:ℝ)^4 := by ring
    _ ≤ A * (8*(M:ℝ)^3)^4 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) w _) h.le
    _ = A*8^4*(M:ℝ)^12 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right l (by positivity)

end CollatzConjecture.Ceiling.BroadClockOrientation

namespace CollatzConjecture.Ceiling.BroadClockOrientation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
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

lemma broad_height : ∃ L : ℕ, ∀ k ≥ L, (broadHeight k)^4 ≤ k := by
  obtain ⟨A,t,g⟩ := broad_log 8 2 (by decide)
  obtain ⟨L,h⟩ := exists_nat_gt ((700:ℝ)^8*A)
  refine ⟨L+1,?_⟩
  intro k p
  have v : (700:ℝ)^8*A ≤ k := h.le.trans (by exact_mod_cast (show L ≤ k by omega))
  have a : (broadHeight k:ℝ) ≤ 700*(↑(Nat.log 2 k+1:ℕ):ℝ) := by
    exact_mod_cast (show broadHeight k ≤ 700*(Nat.log 2 k+1) by unfold broadHeight;omega)
  have w : (broadHeight k:ℝ)^8 ≤ (k:ℝ)^2 := by
    refine (pow_le_pow_left₀ (by positivity) a 8).trans ?_
    rw [mul_pow,sq]
    exact (mul_le_mul_of_nonneg_left (g k (by omega)) (by norm_num : (0:ℝ) ≤ 700^8)).trans
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right v (by positivity))
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [← pow_mul]
  exact_mod_cast w

lemma broad_small (t : 1032 ≤ k) (p : U^4 ≤ k) : U ≤ k/2 := by
  by_cases a : U < 2
  · omega
  have b : 2*U ≤ U^4 :=
    (Nat.mul_le_mul_right _ (le_of_not_gt a)).trans ((sq U).ge.trans
      (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)))
  omega

end CollatzConjecture.Ceiling.BroadClockOrientation

namespace CollatzConjecture.Ceiling.BroadClockOrientation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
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

def broadU (k : ℕ) := Nat.sqrt (Nat.sqrt k)
def broadM (k : ℕ) := Nat.nthRoot 3 (k-1)+1

lemma broad_fourth (k : ℕ) : broadU k ^ 4 ≤ k ∧ k < (broadU k+1)^4 := by
  let l := Nat.sqrt k
  have a : (broadU k)^2 ≤ l := by rw [sq];exact Nat.sqrt_le _
  have g : l^2 ≤ k := by rw [sq];exact Nat.sqrt_le _
  have b : l+1 ≤ (broadU k+1)^2 := Nat.lt_succ_sqrt' l
  have v : k < (l+1)^2 := Nat.lt_succ_sqrt' k
  rw [show 4=2*2 by decide,pow_mul,pow_mul _ 2 2]
  exact ⟨(Nat.pow_le_pow_left a 2).trans g,v.trans_le (Nat.pow_le_pow_left b 2)⟩

lemma broad_cube (p : 0 < k) : (broadM k - 1)^3 < k ∧ k ≤ broadM k ^ 3 := by
  have a : (Nat.nthRoot 3 (k-1))^3 ≤ k-1 := Nat.pow_nthRoot_le (Or.inl (by decide))
  have b := Nat.lt_pow_nthRoot_add_one (by decide : (3:ℕ)≠0) (k-1)
  unfold broadM
  rw [Nat.add_sub_cancel]
  exact ⟨by omega,by omega⟩

lemma broad_calendar :
    ∃ L : ℕ, ∀ k ≥ L, 1032 ≤ k ∧ broadHeight k ≤ broadU k ∧ broadU k ≤ k/2 ∧
      252 ≤ broadM k ∧ 150*broadU k ≤ broadM k/2 := by
  obtain ⟨L,h⟩ := broad_height
  refine ⟨L+300^12,?_⟩
  intro k p
  have t : 1032 ≤ k := by omega
  have a := (broad_fourth k).1
  have u : broadHeight k ≤ broadU k := by
    have d := (h k (by omega)).trans_lt (broad_fourth k).2
    exact le_of_not_gt fun g => d.not_ge (Nat.pow_le_pow_left g 4)
  have f := (broad_cube (by omega : 0 < k)).2
  have e : 252 ≤ broadM k := by
    by_contra! h
    have := Nat.pow_le_pow_left (show broadM k ≤ 251 by omega) 3
    omega
  have i : k < (broadM k+1)^3 := f.trans_lt (Nat.pow_lt_pow_left (by omega) (by decide))
  exact ⟨t,u,broad_small t a,e,late_enough (by omega : 300^12 ≤ k) a i⟩

end CollatzConjecture.Ceiling.BroadClockOrientation

namespace CollatzConjecture.Ceiling.BroadClockOrientation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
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

noncomputable def broadBrief (k : ℕ) := broadScore k (broadU k) (broadM k)

lemma broad_quarter (p : 0 < k) :
    (k:ℝ)^(1/4:ℝ)*Real.sqrt k = (k:ℝ)^(1/2+1/4:ℝ) := by
  rw [Real.sqrt_eq_rpow,Real.rpow_add (by positivity),mul_comm]

/-- At the fourth-root launch and ceiling cube-root restart horizon,
a k^(-3/4) saving in score per available date transfers directly
to the oriented count. -/
theorem broad_brief (C : ℝ) :
    ∃ (L : ℕ) (D : ℝ), 0 < D ∧ ∀ k ≥ L,
    (k:ℝ)^(1/2+1/4:ℝ)*broadBrief k ≤ C*2^k*broadM k →
      (↑(broadViolations k).card:ℝ) ≤ D*2^k/(k:ℝ)^(1/2+1/4:ℝ) := by
  obtain ⟨B,h,b⟩ := broad_budget
  obtain ⟨D,t,d⟩ := broad_pay B C
  obtain ⟨L,u⟩ := broad_calendar
  refine ⟨L,D,t,?_⟩
  intro k p e
  obtain ⟨a,v,f,s,r⟩ := u k p
  have g : 0 < k := by omega
  have y : (k:ℝ)^(1/4:ℝ) ≤ Real.sqrt k := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast g) (by norm_num)
  have w := b k (broadM k) g (by have := (broad_cube g).2;omega)
  have z := d k _ _ a v f s (Or.inl r) _ (by positivity) y w
  rw [broad_quarter g] at z
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact z e

theorem broad_logarithmic (C : ℝ) (u : 0 < C) :
    ∃ (L : ℕ) (D : ℝ), 0 < D ∧ ∀ k ≥ L,
    Real.sqrt k*broadBrief k ≤ C*2^k*kk k →
      (↑(broadViolations k).card:ℝ) ≤ D*2^k/(k:ℝ)^(1/2+1/4:ℝ) := by
  obtain ⟨B,h,b⟩ := broad_budget
  obtain ⟨L,D,t,d⟩ := broad_brief (C*B)
  refine ⟨L+1,D,t,?_⟩
  intro k p e
  have g : 0 < k := by omega
  apply d k (by omega)
  rw [← broad_quarter g,mul_assoc]
  have z := b k (broadM k) g (by have := (broad_cube g).2;omega)
  have w := mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ C*2^k)
  exact (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (k:ℝ)^(1/4:ℝ))).trans
    (by linarith only [w])

end CollatzConjecture.Ceiling.BroadClockOrientation

namespace CollatzConjecture.Ceiling.BroadClockOrientation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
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

/-- A second test where every successful launch already lies
in the restart range, so no additional wait is needed. -/
noncomputable def broadLinear (k : ℕ) := broadScore k (broadHeight k) k

lemma broad_immediate (h : 0 < k) (v : x ∈ broadRows k (broadHeight k)) :
    waitTime k M (launch k (broadHeight k) (3*x+2)) = 0 := by
  have a := (mem_filter.mp v).2.2.1
  apply Nat.eq_zero_of_le_zero
  exact (wait_enough (v:=launch k (broadHeight k) (3*x+2)) (scale_700 h)
    (Nat.zero_le (M/2)) a).1

lemma broad_sqrt :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 0 < k → Real.sqrt k * kk k ≤ B*k := by
  obtain ⟨A,h,b⟩ := broad_log 2 3 (by decide)
  refine ⟨max A 1,by positivity,?_⟩
  intro k p
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have g : A ≤ max A 1 ^ 2 := (le_max_left ..).trans (le_self_pow₀ (le_max_right ..) (by decide))
  exact (mul_le_mul_of_nonneg_left (b k p) (Nat.cast_nonneg (α:=ℝ) k)).trans
    (by rw [← mul_assoc,mul_comm (k:ℝ),mul_assoc,← sq];exact mul_le_mul_of_nonneg_right g (by positivity))

theorem broad_linear (C : ℝ) :
    ∃ (L : ℕ) (D : ℝ), 0 < D ∧ ∀ k ≥ L,
    broadLinear k ≤ C*2^k → (k:ℝ)*(broadViolations k).card ≤ D*2^k := by
  obtain ⟨B,h,b⟩ := broad_sqrt
  obtain ⟨D,t,d⟩ := broad_pay B C
  obtain ⟨L,u⟩ := broad_height
  refine ⟨L+1032,D,t,?_⟩
  intro k p e
  have g : 0 < k := by omega
  have a : 1032 ≤ k := by omega
  have z := d k _ k a le_rfl (broad_small a (u k (by omega))) (by omega)
    (Or.inr (scale_700 g)) (Real.sqrt k) (by positivity) le_rfl (b k g)
  rw [Real.mul_self_sqrt (by positivity)] at z
  apply z
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right e (by positivity)

end CollatzConjecture.Ceiling.BroadClockOrientation
