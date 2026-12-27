import Collatz.Community.Ledger.LandingDelayComparison
import Collatz.Community.Ledger.SelectedScoreAtFour
import Collatz.Community.Ledger.SquareRootClock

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
# Compare the actual 64-block score to ANY complete short prefix

For Matthew Hart n-9443a4ec93, Anton Shakov n-a9bd8a5d1a and
Ryan Sandford n-070bb2b0c9. Uses RareOctaveFlux based on Sven
Ullrich n-ec5c699490, the prefix and restart estimates from Eric
Hou's approach, and the community trit and density modules by
jtsonis based on work by Lech Mazur.

Let G be any union of s-bit residue classes on the original octave
including just one. Let W be the original starts in G. The points
scored are 3x+2. Both the launch and the restart deadlines are kept.
Write L(M) for channelGap M, the signed sum of the reciprocal deficits
at 4 for dates 0 through M-1.

* pilot_rows. Both deadlines succeed except on O(|W|/k) original
  rows provided 300 U <= M. The constants are simultaneous in G.
* pilot_score. On W the signed sum per original start is between
  (7/16)L(M) - C kk(k) and 2480 L(M) + C kk(k).
* pilot_transfer. For ANY further sample S with unequal first entries
  of x and 3x+2 below 2^U, the signed sum divided by 2^k/sqrt(k)
  is at most C times kk(k) plus C times the positive part of the
  score per original start on W. No need for S and W to intersect.

Assume k sufficiently large, s+1 at most a sufficiently small fixed
fraction of k, k^100+1 <= 2^U <= 2^(k/2), 300 U <= M <= k.
There is no lower claim after arbitrary further selection. The
arithmetic deficit bound and the signed upper remain open.
-/

namespace CollatzConjecture.Ceiling.PrefixScoreComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount UniformPassagePower ComponentContrast LandingDelayComparison SelectedScoreAtFour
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

/-- The project slow-site cutoff leaves more room than is used by
the linear deadline. The intercept costs at most one bit. -/
lemma pilot_drop (u : x < 2^L) (a : 150*m ≤ L) (v : L+1 ≤ R+2*m)
    (q : shortcutOddCount (150*m) x ≤ 93*m) : T^[150*m] x < 2^R := by
  have b := (shortcut_affine_bounds x (150*m)).2
  rw [odds_count] at b
  have e : 3^shortcutOddCount (150*m) x ≤ 2^(148*m) :=
    (Nat.pow_le_pow_right (by decide : 0 < 3) q).trans
      (by rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide : 3^93 ≤ 2^148) _)
  have f : x + 2^(150*m) < 2^(L+1) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) a
    rw [pow_succ]
    omega
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^(150*m)))
  refine b.trans_lt ((Nat.mul_lt_mul_of_le_of_lt e f (by positivity)).trans_le ?_)
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end CollatzConjecture.Ceiling.PrefixScoreComparison

namespace CollatzConjecture.Ceiling.PrefixScoreComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount UniformPassagePower ComponentContrast LandingDelayComparison SelectedScoreAtFour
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

/-- Missing the upper part of the clock. -/
def PilotSlow (h L x : ℕ) := ∀ t ≤ 100*(L-h)+L, 2^h ≤ T^[t] x

theorem pilot_cross (u : 300 ≤ k) (q : x < 2^L) (late : PilotSlow k L x) :
    ∃ j ∈ Ico k L, SlowAt j x := by
  induction L using Nat.strong_induction_on generalizing x with
  | ind L ih =>
    have e : 2^k ≤ x := late 0 (Nat.zero_le _)
    have v := Nat.lt_of_not_ge (fun a : L ≤ k => q.not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < 2) a).trans e))
    let j := L-1
    have d : j+1=L := by unfold j;omega
    by_cases c : x < 2^j
    · obtain ⟨i,r,b⟩ := ih j (by omega) c (fun t l => late t (by omega))
      obtain ⟨s,t⟩ := mem_Ico.mp r
      exact ⟨i,mem_Ico.mpr ⟨s,by omega⟩,b⟩
    let m := j/150
    have a : 2 ≤ m := by unfold m;omega
    have b : 150*m ≤ j := Nat.mul_div_le _ _
    rcases lt_or_ge (93*m) (shortcutOddCount (150*m) x) with f|f
    · exact ⟨j,mem_Ico.mpr ⟨by omega,by omega⟩,
        SlowAt.start (mem_filter.mpr ⟨mem_Ico.mpr ⟨not_lt.mp c,by rwa [d]⟩,f⟩)⟩
    let R := L+1-2*m
    have r : R ≤ j := by unfold R;omega
    have z := pilot_drop q (by omega : 150*m ≤ L) (by unfold R;omega : L+1 ≤ R+2*m) f
    have w : k < R := lt_of_not_ge (fun l => z.not_ge ((Nat.pow_le_pow_right
      (by decide : 0 < 2) l).trans (late _ (by omega))))
    obtain ⟨i,g,y,p,_⟩ := drops_first ((Nat.pow_le_pow_right (by decide) r).trans (not_lt.mp c))
      (D:=150*m) ⟨_,le_rfl,z⟩
    have h : PilotSlow k R y := by
      intro t o
      rw [← p.1,← Function.iterate_add_apply]
      exact late _ (by unfold R at *;omega)
    obtain ⟨t,l,A⟩ := ih R (by omega) p.2.1 h
    obtain ⟨s,t'⟩ := mem_Ico.mp l
    exact ⟨t,mem_Ico.mpr ⟨s,by omega⟩,SlowAt.pull p t' A⟩

end CollatzConjecture.Ceiling.PrefixScoreComparison

namespace CollatzConjecture.Ceiling.PrefixScoreComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount UniformPassagePower ComponentContrast LandingDelayComparison SelectedScoreAtFour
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

theorem pilot_power :
    ∃ B : ℝ, 0 < B ∧ ∀ k L N : ℕ, 1050 ≤ k → k ≤ L → N < 2^L →
      ((population (PilotSlow k L) N).card : ℝ)*2^(5*(k/350)) ≤ B*N := by
  obtain ⟨A,t,g⟩ := slow_uniform
  refine ⟨370*A,by positivity,fun k L N f e v => ?_⟩
  have h : population (PilotSlow k L) N ⊆
      (Ico k L).biUnion fun j => population (SlowAt j) N := by
    intro x r
    obtain ⟨l,p⟩ := mem_filter.mp r
    obtain ⟨j,a,b⟩ := pilot_cross (by omega : 300 ≤ k) ((mem_Icc.mp l).2.trans_lt v) p
    exact mem_biUnion.mpr ⟨j,a,mem_filter.mpr ⟨l,b⟩⟩
  have w := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card h).trans card_biUnion_le)
  rw [Nat.cast_sum] at w
  have p := w.trans (slow_sum t g f e N)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at p
  linarith only [p]

noncomputable def pilotMiss (k : ℕ) (S : Finset ℕ) :=
  S.filter (fun x => PilotSlow (k/2) (k+3) (3*x+2))

lemma pilot_count (u : S ⊆ Ico (2^k) (2*2^k)) :
    (pilotMiss k S).card ≤ (population (PilotSlow (k/2) (k+3)) (6*2^k)).card := by
  apply card_le_card_of_injOn (fun x => 3*x+2)
  · intro x r
    obtain ⟨m,a⟩ := mem_filter.mp r
    have d := (mem_Ico.mp (u m)).2
    have l : 3*x+2 ∈ Icc 1 (6*2^k) := mem_Icc.mpr ⟨by omega,by omega⟩
    exact mem_filter.mpr ⟨l,a⟩
  intro x _ y _ e
  dsimp at e
  omega

end CollatzConjecture.Ceiling.PrefixScoreComparison

namespace CollatzConjecture.Ceiling.PrefixScoreComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount UniformPassagePower ComponentContrast LandingDelayComparison SelectedScoreAtFour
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

lemma pilot_size (v : 7000 ≤ k) (p : 350*s ≤ k) (a : G ⊆ range (2^s)) (u : G.Nonempty) :
    2^k*(k:ℝ) ≤ ((facetRows (2^k) s G).card:ℝ)*2^(5*(k/2/350)) := by
  let m := k/700
  have b : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have e : k ≤ 2^(m+10) := by
    rw [pow_add]
    unfold m at *
    omega
  have r : 2^k*k ≤ 2^(k-s)*2^(5*(k/2/350)) := by
    refine (Nat.mul_le_mul_left _ e).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold m;omega)
  have f : 2^(k-s) ≤ (facetRows (2^k) s G).card := by
    rw [show (2:ℕ)^k = 2^s*2^(k-s) by rw [← pow_add];congr 1;omega,facet_card _ a]
    exact Nat.le_mul_of_pos_left _ (card_pos.mpr u)
  exact_mod_cast r.trans (Nat.mul_le_mul_right _ f)

theorem pilot_prefix :
    ∃ B : ℝ, 0 < B ∧ ∀ k s : ℕ, 7000 ≤ k → 350*s ≤ k → ∀ G, G ⊆ range (2^s) →
    let S := facetRows (2^k) s G
    ((pilotMiss k S).card:ℝ) * k ≤ B*S.card := by
  obtain ⟨B,hB,f⟩ := pilot_power
  refine ⟨B*6,by positivity,?_⟩
  intro k s v p G a S
  rcases G.eq_empty_or_nonempty with u|u
  · simp [S,facetRows,pilotMiss,u]
  have z : 6*2^k < (2:ℕ)^(k+3) := by
    rw [pow_add]
    exact (Nat.mul_lt_mul_of_pos_right (by decide : 6 < 2^3) (by positivity : 0 < 2^k)).trans_eq
      (mul_comm ..)
  have h := f (k/2) _ _ (by omega) (by omega) z
  push_cast at h
  have g : ((pilotMiss k S).card:ℝ)*2^(5*(k/2/350)) ≤ B*(6*2^k) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (pilot_count (show S ⊆ Ico (2^k) (2*2^k)
      from filter_subset ..))) (by positivity)).trans h
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(5*(k/2/350)) by positivity)
  have y : 2^k*(k:ℝ) ≤ (S.card:ℝ)*2^(5*(k/2/350)) := pilot_size v p a u
  linarith only [mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left y (show 0 ≤ B*6 by positivity)]

end CollatzConjecture.Ceiling.PrefixScoreComparison

namespace CollatzConjecture.Ceiling.PrefixScoreComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount UniformPassagePower ComponentContrast LandingDelayComparison SelectedScoreAtFour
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

/-- A floor index which pays all three restart prices and still fits
below k^100. -/
def pilotFloor (k : ℕ) := 350*((Nat.log 2 k)/5 + 1)

lemma pilot_floor (v : 65536 ≤ k) :
    2^pilotFloor k ≤ k^100 ∧ k ≤ 2^(5*(pilotFloor k/350)) := by
  let m := Nat.log 2 k
  have b : 16 ≤ m := Nat.le_log_of_pow_le (by decide) (by exact v)
  have e : 2^m ≤ k := Nat.pow_log_le_self _ (by omega)
  constructor
  · have g : pilotFloor k ≤ m*100 := by unfold pilotFloor;unfold m at *;omega
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) g).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left e _
  refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le.trans ?_
  exact Nat.pow_le_pow_right (by decide) (by unfold pilotFloor;omega)

lemma pilot_budget (v : 65536 ≤ k) (p : k^100+1 ≤ 2^U) :
    k ≤ 2^(5*(pilotFloor k/350)) ∧ pilotFloor k ≤ U ∧ 2^pilotFloor k ≤ k^100 := by
  obtain ⟨e,g⟩ := pilot_floor v
  have z : pilotFloor k ≤ U := by
    by_contra! h
    exact (lt_irrefl _ (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) h.le)
      (e.trans_lt (Nat.lt_of_succ_le p))))
  exact ⟨g,z,e⟩

end CollatzConjecture.Ceiling.PrefixScoreComparison

namespace CollatzConjecture.Ceiling.PrefixScoreComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount UniformPassagePower ComponentContrast LandingDelayComparison SelectedScoreAtFour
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

structure PilotLaw (k : ℕ) (S : Finset ℕ) (C : ℝ) : Prop where
  pos : 0 < C
  high : 65536 ≤ k
  sample : ∀ H, H ≤ 2^(k/2) → ∀ P ρ, facetStable H P → facetMean P ρ →
    (S.card:ℝ)*(2*(scale*ρ)-C/k) ≤ facetCount S 1 2 P ∧
    facetCount S 1 2 P ≤ S.card*(40*(scale*ρ)+C/k)

theorem pilot_law :
    ∃ (L D : ℕ) (B : ℝ), 350 ≤ L ∧ 0 < B ∧
    ∀ k s : ℕ, D ≤ k → L*(s+1) ≤ k →
    ∀ G, G ⊆ range (2^s) → PilotLaw k (facetRows (2^k) s G) B := by
  obtain ⟨L,D,B,_,t,b⟩ := skerry_prefix (by decide : 0 < 1)
  refine ⟨L+350,max D 65536,B,by omega,t,?_⟩
  intro k s d w G a
  refine ⟨t,(le_max_right ..).trans d,?_⟩
  intro H h Q ρ r m
  have v := b k s 1 2 H ((le_max_left ..).trans d) ((Nat.mul_le_mul_right _ (Nat.le_add_right L 350)).trans w)
    (by decide) h G a Q ρ r m
  dsimp only at v
  rw [pow_one,abs_le] at v
  constructor <;> linarith only [v.1,v.2]

lemma pilot_tide (a : PilotLaw k S C) (b : ∀ h N : ℕ,
    ((population (SlowRestart h) N).card:ℝ)*2^(5*(h/350)) ≤ B*N) (p : 0 < B)
    (q : k ≤ 2^(5*(j/350))) (t : U ≤ k/2) :
    ((tideBad S U j).card:ℝ)*k ≤ (40*scale*B+C)*S.card := by
  have g : 0 < k := lt_of_lt_of_le (by decide) a.high
  obtain ⟨d,v⟩ := facet_mean (tide_stable j U)
  have f : d ≤ B/k :=
    (le_of_tendsto v ((eventually_gt_atTop 0).mono
      (fun N hN => tide_sample B b j U hN))).trans
      (div_le_div_of_nonneg_left p.le (by positivity) (by exact_mod_cast q))
  have z := (a.sample _ (Nat.pow_le_pow_right (by decide) t) _ _ (tide_stable j U) v).2
  rw [← tide_count]
  apply le_trans (mul_le_mul_of_nonneg_right z (Nat.cast_nonneg _))
  have e := (le_div_iff₀ (by positivity : 0 < (k:ℝ))).mp f
  have u := scale_pos
  have w := mul_le_mul_of_nonneg_left e (show 0 ≤ (S.card:ℝ)*40*scale by positivity)
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [w]

end CollatzConjecture.Ceiling.PrefixScoreComparison

namespace CollatzConjecture.Ceiling.PrefixScoreComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount UniformPassagePower ComponentContrast LandingDelayComparison SelectedScoreAtFour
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

open MovingLanding (entry entry_at)

lemma pilot_launch (a : ¬ PilotSlow (k/2) (k+3) x)
    (b : ¬ tideDelay U (k/2) x) :
    launch k U x < 2^U := by
  unfold PilotSlow at a
  push Not at a
  obtain ⟨i,u,v⟩ := a
  have g : ∃ t ≤ i, ∃ y, DropsBelow (2^(k/2)) t x y := by
    rcases lt_or_ge x (2^(k/2)) with h|h
    · exact ⟨0,Nat.zero_le _,x,rfl,h,fun _ e => by omega⟩
    obtain ⟨t,c,y,e,_⟩ := drops_first h (D:=i) ⟨i,le_rfl,v⟩
    exact ⟨t,c,y,e⟩
  obtain ⟨t,c,y,e⟩ := g
  obtain ⟨j,l,w⟩ := tide_not e b
  rw [← e.1,← Function.iterate_add_apply] at w
  exact lt_of_not_ge (fun z => w.not_ge (lag_none
    (show 2^U ≤ endAt (2^U) (150*(k+3)) x from z) _ (by omega)))

noncomputable def pilotBad (k U : ℕ) (S : Finset ℕ) :=
  pilotMiss k S ∪ tideBad S (k/2) U ∪ tideBad S U (pilotFloor k)

lemma pilot_good (v : 65536 ≤ k) (p : k^100+1 ≤ 2^U) (u : 300*U ≤ M)
    (a : x ∈ S) (b : x ∉ pilotBad k U S) :
    let y := launch k U (3*x+2)
    y < 2^U ∧ restartAt k M y ≤ k^100 ∧ entry (k^100) (3*x+2) = restartAt k M y := by
  have h : ¬ PilotSlow (k/2) (k+3) (3*x+2) :=
    fun r => b (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨a,r⟩)))
  have g : ¬ tideDelay U (k/2) (3*x+2) :=
    fun r => b (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨a,r⟩)))
  have f : ¬ tideDelay (pilotFloor k) U (3*x+2) :=
    fun r => b (mem_union_right _ (mem_filter.mpr ⟨a,r⟩))
  let y := launch k U (3*x+2)
  have e : y < 2^U := pilot_launch h g
  have q : DropsBelow (2^U) (lag (2^U) (150*(k+3)) (3*x+2)) (3*x+2) y := lag_drops e
  obtain ⟨i,l,w⟩ := tide_not q f
  have t := (wait_enough (M:=M) (pilot_floor v).1 (by omega) w).2
  have z : DropsBelow (k^100+1) (waitTime k M y) y (restartAt k M y) :=
    lag_drops (Nat.lt_succ_of_le t)
  have d := SingleProgression.DropsBelow.chain q z p
  exact ⟨e,t,(entry_at (d.1.trans_le (Nat.le_of_lt_succ d.2.1))
        (fun i a => d.2.2 i a)).trans d.1⟩

end CollatzConjecture.Ceiling.PrefixScoreComparison

namespace CollatzConjecture.Ceiling.PrefixScoreComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount UniformPassagePower ComponentContrast LandingDelayComparison SelectedScoreAtFour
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

/-- The bad set includes failures of either clock. Every row still
has its original multiplicity. -/
theorem pilot_rows :
    ∃ (L D : ℕ) (B C : ℝ), 350 ≤ L ∧ 0 < C ∧ 0 < B ∧
    ∀ k s U : ℕ, D ≤ k → L*(s+1) ≤ k → U ≤ k/2 → k^100+1 ≤ 2^U →
    ∀ G, G ⊆ range (2^s) → let S := facetRows (2^k) s G
    PilotLaw k S C ∧ ((pilotBad k U S).card:ℝ)*k ≤ B*S.card := by
  obtain ⟨L,D,C,l,c,q⟩ := pilot_law
  obtain ⟨A,t,g⟩ := pilot_prefix
  obtain ⟨B,hB,b⟩ := simultaneous_restart
  have hp := scale_pos
  refine ⟨L,D,A+2*(40*scale*B+C),C,l,c,by positivity,?_⟩
  intro k s U d w u p G a S
  have h : PilotLaw k S C := q k s d w G a
  refine ⟨h,?_⟩
  have v := h.high
  have m : 350*s ≤ k := (Nat.mul_le_mul l (Nat.le_succ s)).trans w
  have r : ((pilotMiss k S).card:ℝ)*k ≤ A*S.card := g k s (by omega) m G a
  obtain ⟨e,z,_⟩ := pilot_budget v p
  have x := pilot_tide h b hB e u
  have y := pilot_tide h b hB
    (e.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 5*(pilotFloor k/350) ≤ 5*(U/350)))) (le_refl (k/2))
  have a₀ : (pilotBad k U S).card ≤ (pilotMiss k S).card + (tideBad S (k/2) U).card +
      (tideBad S U (pilotFloor k)).card :=
    (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  have f := Nat.cast_le (α:=ℝ) |>.mpr a₀
  push_cast at f
  linarith only [mul_le_mul_of_nonneg_right f (Nat.cast_nonneg (α:=ℝ) k),r,x,y]

end CollatzConjecture.Ceiling.PrefixScoreComparison

namespace CollatzConjecture.Ceiling.PrefixScoreComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount UniformPassagePower ComponentContrast LandingDelayComparison SelectedScoreAtFour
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

open MovingLanding (entry entry_at)

lemma pilot_bottom (v : 0 < x) (q : x < 16) : Settled 32 x := by
  have e : ∀ x ≤ 15, 0 < x → endAt 2 32 x = 1 := by decide +kernel
  have p : Settled (lag 2 32 x) x := Or.inl (e x (by omega) v)
  exact estuary_future p (lag_bounds ..).1

lemma pilot_late (a : 0 < y)
    (w : entry (k^100) x = restartAt k M y)
    (d : EstuaryLate (k^100) n x) (l : n < M) :
    n < 2*(64*blockLength k M y)+126 := by
  let v := restartAt k M y
  let j := lag 16 (M-waitTime k M y) v
  have b : waitTime k M y ≤ M/2 := (lag_bounds ..).1
  have g : j ≤ 64*blockLength k M y + 63 := by
    unfold blockLength
    change j ≤ 64*(j/64)+63
    omega
  by_cases u : j < M-waitTime k M y
  · have h : T^[j] v < 16 := (lag_bounds ..).2.2 u
    have e : Settled 32 (T^[j] v) := pilot_bottom (shortcutIterate_pos (armed k M a) _) h
    have z : Settled (32+j) v := by
      simpa only [Settled,Function.iterate_add_apply] using e
    have r : n < 32+j := by
      by_contra! p
      rw [EstuaryLate,w] at d
      exact d (estuary_future z p)
    omega
  omega

lemma pilot_row (v : 65536 ≤ k) (p : k^100+1 ≤ 2^U) (u : 300*U ≤ M)
    (a : x ∈ S) :
    ∑ n ∈ range M, MovingLanding.flag (EstuaryLate (k^100) n (3*x+2)) ≤
      2*(64*(blockNumber k U M (3*x+2):ℝ))+126+M*MovingLanding.flag (x ∈ pilotBad k U S) := by
  let f := fun n => MovingLanding.flag (EstuaryLate (k^100) n (3*x+2))
  have b (j : ℕ) : ∑ n ∈ range j, f n ≤ (j:ℝ) := by
    refine (sum_le_sum (g:=fun _ => (1:ℝ)) (fun _ _ => (MovingLanding.flag_bounds _).2)).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul,mul_one]
  by_cases z : x ∈ pilotBad k U S
  · rw [MovingLanding.flag_yes z,mul_one]
    exact (b M).trans (le_add_of_nonneg_left (by positivity))
  rw [MovingLanding.flag_no z,mul_zero,add_zero]
  obtain ⟨e,g,w⟩ := pilot_good v p u a z
  let y := launch k U (3*x+2)
  let t := 2*(64*blockLength k M y)+126
  have c : ∑ n ∈ range M, f n ≤ ∑ n ∈ range t, f n := by
    rcases le_total M t with r|r
    · exact sum_le_sum_of_subset_of_nonneg (range_mono r) (fun _ _ _ => (MovingLanding.flag_bounds _).1)
    refine le_of_eq (sum_subset (range_mono r) (fun n m h => MovingLanding.flag_no ?_)).symm
    exact fun d => h (mem_range.mpr (pilot_late
      (launched k U (by omega : 0 < 3*x+2)) w d (mem_range.mp m)))
  refine (c.trans (b t)).trans_eq ?_
  unfold t y
  dsimp only [blockNumber]
  rw [ite_eq_left (And.intro e g)]
  push_cast
  rfl

end CollatzConjecture.Ceiling.PrefixScoreComparison

namespace CollatzConjecture.Ceiling.PrefixScoreComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount UniformPassagePower ComponentContrast LandingDelayComparison SelectedScoreAtFour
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

noncomputable def pilotArea (k M : ℕ) (S : Finset ℕ) :=
  ∑ n ∈ range M, facetCount S 1 2 (EstuaryLate (k^100) n)

lemma pilot_turn (p : k^100+1 ≤ 2^U) (M : ℕ) (S : Finset ℕ) :
    tideUsed k U M S ≤ pilotArea k M S := by
  simpa only [Nat.cast_zero,mul_zero,zero_add,Nat.add_zero,pilotArea] using
    (channel_time p M 0 S)

lemma pilot_subset (k U : ℕ) (S : Finset ℕ) : pilotBad k U S ⊆ S := by
  intro x r
  rcases mem_union.mp r with e|e
  · rcases mem_union.mp e with m|m <;> exact (mem_filter.mp m).1
  exact (mem_filter.mp e).1

lemma pilot_area (v : 65536 ≤ k) (p : k^100+1 ≤ 2^U) (u : 300*U ≤ M) :
    pilotArea k M S ≤ 2*tideUsed k U M S + S.card*126 + M*(pilotBad k U S).card := by
  have g := sum_le_sum (s:=S) (fun _ a => pilot_row v p u a)
  have f : ∑ x ∈ S, MovingLanding.flag (x ∈ pilotBad k U S) = ((pilotBad k U S).card:ℝ) := by
    rw [← sum_subset (pilot_subset k U S) (fun x _ h => MovingLanding.flag_no h)]
    refine (sum_congr rfl (g:=fun _ => (1:ℝ)) (fun _ m => MovingLanding.flag_yes m)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
  rw [sum_comm,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    ← mul_sum (s:=S) (a:=(M:ℝ)),f] at g
  simpa only [pilotArea,facetCount,ferryArm,pow_one,tideUsed] using g

end CollatzConjecture.Ceiling.PrefixScoreComparison

namespace CollatzConjecture.Ceiling.PrefixScoreComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount UniformPassagePower ComponentContrast LandingDelayComparison SelectedScoreAtFour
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

theorem pilot_gap :
    ∃ B : ℝ, 0 < B ∧ ∀ k M : ℕ, 65536 ≤ k → M ≤ k →
    ∀ f : ℕ → ℝ, (∀ n, facetMean (EstuaryLate (k^100) n) (f n)) →
    |channelGap M - ∑ n ∈ range M, scale*f n| ≤ B*kk k := by
  obtain ⟨C,B,hC,hB,b⟩ := strait_gap
  have t := scale_pos
  refine ⟨C+30000*scale+B,by positivity,?_⟩
  intro k M d p f h
  obtain ⟨v,e⟩ := pilot_floor d
  have u : 2 ≤ k^100 := (show 2 ≤ k by omega).trans
    (Nat.le_self_pow (by decide : 100 ≠ 0) k)
  have f₁ : (M:ℝ)*(B/2^(5*(pilotFloor k/350))) ≤ B := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast p.trans e) hB.le
  have g : (kk (k^100):ℝ) ≤ 100*kk k := by exact_mod_cast channel_digits k
  have z := delta_digit k
  rw [channelGap,← sum_sub_distrib]
  refine ((abs_sum_le_sum_abs ..).trans (b _ _ _ u (v.trans (Nat.le_succ _)) f h)).trans ?_
  linarith only [f₁,mul_le_mul_of_nonneg_right g t.le,
    mul_le_mul_of_nonneg_left z hC,mul_le_mul_of_nonneg_left z hB.le]

lemma pilot_raw (a : PilotLaw k S C) (h : k^100+1 ≤ 2^(k/2))
    (p : M ≤ k) (v : ∀ n, facetMean (EstuaryLate (k^100) n) (f n)) :
    let l := ∑ n ∈ range M, scale*f n
    S.card*(2*l-C) ≤ pilotArea k M S ∧ pilotArea k M S ≤ S.card*(40*l+C) := by
  have b (n : ℕ) := a.sample _ h _ (f n) (fun _ q => estuary_above q n) (v n)
  have e := sum_le_sum (s:=range M) (fun i _ => (b i).1)
  have g := sum_le_sum (s:=range M) (fun i _ => (b i).2)
  rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at e
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at g
  have d : 0 < k := lt_of_lt_of_le (by decide) a.high
  have r : (M:ℝ)*(C/k) ≤ C := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast p) a.pos.le
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left r _) (Nat.cast_nonneg _)) e,
    g.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl r) (Nat.cast_nonneg _))⟩

end CollatzConjecture.Ceiling.PrefixScoreComparison

namespace CollatzConjecture.Ceiling.PrefixScoreComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount UniformPassagePower ComponentContrast LandingDelayComparison SelectedScoreAtFour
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

lemma pilot_middle (a : PilotLaw k S C) (h : k^100+1 ≤ 2^U)
    (u : U ≤ k/2) (p : M ≤ k) (v : 300*U ≤ M)
    (r : ((pilotBad k U S).card:ℝ)*k ≤ B*S.card)
    (q : 0 < B) (t : 0 < X)
    (w : ∀ f : ℕ → ℝ, (∀ n, facetMean (EstuaryLate (k^100) n) (f n)) →
    |channelGap M - ∑ n ∈ range M, scale*f n| ≤ X*kk k) :
    let E := 40*X+C+B+126
    S.card*(channelGap M - E*kk k) ≤ tideUsed k U M S ∧
    tideUsed k U M S ≤ S.card*(40*channelGap M + E*kk k) := by
  obtain ⟨f,m⟩ := strait_exists (k^100)
  obtain ⟨l,g⟩ := pilot_raw a (h.trans (Nat.pow_le_pow_right (by decide) u)) p m
  have b := (abs_le.mp (w f m))
  have d₁ := mul_le_mul_of_nonneg_left b.1 (Nat.cast_nonneg (α:=ℝ) S.card)
  have d₂ := mul_le_mul_of_nonneg_left b.2 (Nat.cast_nonneg (α:=ℝ) S.card)
  have y := pilot_area (S:=S) a.high h v
  have z := pilot_turn h M S
  have i : (M:ℝ)*(pilotBad k U S).card ≤ B*S.card := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr p) (Nat.cast_nonneg _)).trans r
  have c := a.pos
  have j := delta_digit k
  have j₁ := mul_le_mul_of_nonneg_left j (show 0 ≤ (S.card:ℝ)*(C+B+126) by positivity)
  have j₂ := mul_le_mul_of_nonneg_left j (show 0 ≤ (S.card:ℝ)*C by positivity)
  have j₃ := mul_le_mul_of_nonneg_left j (show 0 ≤ (S.card:ℝ)*B by positivity)
  constructor
  · linarith only [l,y,i,d₂,j₁,show (0:ℝ) ≤ S.card*(X*kk k) by positivity,
      show (0:ℝ) ≤ S.card*(C+B+126) by positivity]
  linarith only [g,z,d₁,j₂,j₃,show (0:ℝ) ≤ S.card*B by positivity,
    show (0:ℝ) ≤ S.card*(kk k:ℝ) by positivity]

end CollatzConjecture.Ceiling.PrefixScoreComparison

namespace CollatzConjecture.Ceiling.PrefixScoreComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount UniformPassagePower ComponentContrast LandingDelayComparison SelectedScoreAtFour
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

/-- The actual signed score, including both deadlines. On a union of
complete words the lower and upper estimates use the same gap and
the number of ORIGINAL rows. In particular a single word is allowed. -/
theorem pilot_score :
    ∃ (L D : ℕ) (B : ℝ), 350 ≤ L ∧ 0 < B ∧
    ∀ k s U M : ℕ, D ≤ k → L*(s+1) ≤ k → k^100+1 ≤ 2^U → U ≤ k/2 →
    300*U ≤ M → M ≤ k → ∀ G, G ⊆ range (2^s) →
    let S := facetRows (2^k) s G
    S.card*(7/16*channelGap M - B*kk k) ≤ tideScore k U M S ∧
      tideScore k U M S ≤ S.card*(2480*channelGap M+B*kk k) := by
  obtain ⟨L,D,B,C,l,c,q,b⟩ := pilot_rows
  obtain ⟨X,t,w⟩ := pilot_gap
  let E := 40*X+C+B+126
  have e : 0 < E := by unfold E;positivity
  refine ⟨L,D,62*E+4800,l,by positivity,?_⟩
  intro k s U M d m h u v p G g S
  obtain ⟨a,r⟩ := b k _ U d m u h G g
  obtain ⟨f,z⟩ := pilot_middle a h u p v r q t (w k M a.high p)
  change S.card*(channelGap M-E*kk k) ≤ tideUsed k U M S at f
  change tideUsed k U M S ≤ S.card*(40*channelGap M+E*kk k) at z
  obtain ⟨l₁,l₂⟩ := channel_sandwich k U M S
  have j : (kk (k^100):ℝ) ≤ 100*kk k := by exact_mod_cast channel_digits k
  constructor
  · linarith only [f,l₁,mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℝ) S.card),
      show (0:ℝ) ≤ S.card*(E*kk k) by positivity]
  linarith only [z,l₂,show (0:ℝ) ≤ S.card*(kk k:ℝ) by positivity]

end CollatzConjecture.Ceiling.PrefixScoreComparison

namespace CollatzConjecture.Ceiling.PrefixScoreComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw ParitySurvivors FirstExitPredecessors PassageCount UniformPassagePower ComponentContrast LandingDelayComparison SelectedScoreAtFour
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

lemma pilot_price (t : 0 < X) (_v : 0 ≤ Y) (a : X*(7/16*Z-C*Y) ≤ B)
    (b : 0 < C) (d : W ≤ 1) (u : 1 ≤ Y) :
    X*(Y+max Z 0+W) ≤ (3*C+3)*(X*Y+max B 0) := by
  have g : X*max Z 0 ≤ 16/7*(max B 0+C*(X*Y)) := by
    rcases le_total 0 Z with h|h
    · rw [max_eq_left h]
      linarith only [a,le_max_left B 0]
    rw [max_eq_right h,mul_zero]
    positivity
  linarith only [g,mul_le_mul_of_nonneg_left (d.trans u) t.le,
    show 0 ≤ C*(X*Y) by positivity,show 0 ≤ C*max B 0 by positivity,
    show 0 ≤ X*Y by positivity,le_max_right B 0]

/-- At each k one may choose a single complete prefix class independently
of every selected row, and compare the selected score to its score. -/
theorem pilot_transfer :
    ∃ (L D : ℕ) (B : ℝ), 350 ≤ L ∧ 0 < B ∧
    ∀ k s U M : ℕ, D ≤ k → L*(s+1) ≤ k → k^100+1 ≤ 2^U → U ≤ k/2 →
    300*U ≤ M → M ≤ k → ∀ G, G ⊆ range (2^s) → G.Nonempty →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart (2^U) x) →
    let J := facetRows (2^k) s G
    J.card*(Real.sqrt k * tideScore k U M S) ≤
      B*2^k*(J.card*kk k + max (tideScore k U M J) 0) := by
  obtain ⟨L,D,B,l,b,q⟩ := pilot_score
  obtain ⟨d,C,c,w⟩ := channel_score
  refine ⟨L,D+d+7000,C*(3*B+3),l,by positivity,?_⟩
  intro k s U M e m h u v p G g o S a f J
  have i : 350*s ≤ k := (Nat.mul_le_mul l (Nat.le_succ s)).trans m
  have j := pilot_size (by omega : 7000 ≤ k) i g o
  have t : 0 < k := by omega
  have z : 0 < (J.card:ℝ) :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) j) (by positivity)
  have y := pilot_price z (Nat.cast_nonneg (α:=ℝ) (kk k))
    (q k s U M (by omega) m h u v p G g).1 b
    (div_le_one (by positivity : 0 < (k:ℝ)) |>.mpr (Nat.cast_le (α:=ℝ) |>.mpr p))
    (delta_digit k)
  refine (mul_le_mul_of_nonneg_left (w k U M (by omega) h u S a f) z.le).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left y (show 0 ≤ C*2^k by positivity)).trans_eq (by ring)

end CollatzConjecture.Ceiling.PrefixScoreComparison
