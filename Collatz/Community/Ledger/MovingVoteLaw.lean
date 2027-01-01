import Collatz.Community.Ledger.CompactProgressionLaw
import Collatz.Community.Ledger.CompactComponentLaw
import Collatz.Community.Ledger.MergerHeightThreshold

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
# A uniform one-vote test at the actual moving ceiling

At N=2^k L use Sven Ullrich's compact kernel on [N,3N] and
retain any nonempty collection S of residues modulo q=3*2^k
passing the strict slope test through k. For every start x
read the answer at the *ordinary* ceiling 2x. The predicate
may be any mark on the ordinary components increasing in the
ceiling. Examples are staying in the box and staying there
while reaching 1 (duvet_stays and duvet_home).

Let C(H) be the probability of this mark at ceiling H for a
single fixed sample from PositiveStopLaw. For each integer a>0
take D large enough and t>=D*(k+1), L>=2^(603000*t).
* duvet_law. The normalized weighted fraction lies between
  C(2N) and C(6N), up to a uniform additive error bounded by
  O_a(t^(-a) + (q / card S) * (39/40)^k).
* duvet_rare. If q / card S <= X*(101/100)^k for fixed X,
  the error is O_{a,X}(k^(-a)), for k>=1.
* duvet_compare. The two errors bound the drop of the score
  between any two selections on disjoint ordered intervals.

This uses the individual progression theorem, the first-entry
and replay estimates at a fixed positive stop and the original
project comparison between the ordinary and shortcut clocks.
The bounds still permit a limiting home fraction below one.
-/

namespace CollatzConjecture.Ceiling.MovingVoteLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors DiagonalVisibility UpperTargetMaximal ComponentContrast PrefixLandingLaw SelectedLandingRates PositiveStopLaw PositiveStopTail MergerLandingCover RareOctaveFlux CompactFluxSampler CompactProgressionLaw CompactComponentLaw OctaveAgreementVariation MergerHeightThreshold
open Frontier hiding flag path_limit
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

structure DuvetClass (k : ℕ) (S : Finset ℕ) : Prop where
  range : S ⊆ Finset.range (2^k*3)
  mem : S.Nonempty
  pass : ∀ r ∈ S, VetchGood k r

structure DuvetMark (Q : ℕ → ℕ → Prop) : Prop where
  fixed : ∀ H ≥ 4, GrosgrainMark H (Q H)
  grow : ∀ H R, 4 ≤ H → H ≤ R → ∀ x, Q H x → Q R x

noncomputable def duvetLoad (k : ℕ) (S : Finset ℕ) := ((2^k*3:ℕ):ℝ) / S.card

noncomputable def duvetSum (k N : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ x ∈ Ico N (3*N), if x%(2^k*3) ∈ S then hessianWeight N x * f x else 0

lemma duvet_grid (s : S ⊆ range (2^k*3)) (L : ℕ) (f : ℕ → ℝ) :
    failleMix k L S f = duvetLoad k S * duvetSum k (2^k*L) S f := by
  let N := 2^k*L
  let q := 2^k*3
  let F (x : ℕ) := if x%q ∈ S then hessianWeight N x*f x else 0
  have v : duvetSum k N S f = ∑ n ∈ range (q*L), F n := by
    rw [show q*L=3*N by unfold q N;ring]
    refine sum_subset (fun x m => mem_range.mpr (mem_Ico.mp m).2) fun x _ w => ?_
    simp [hessian_off w]
  have z : duvetSum k N S f = ∑ r ∈ S, failleSum f N q r L := by
    rw [v,← sum_grid]
    have a : (range q).filter (· ∈ S) = S := filter_mem_eq_inter.trans (inter_eq_right.mpr s)
    rw [← show ∑ r ∈ (range q).filter (· ∈ S), failleSum f N q r L =
      ∑ r ∈ S, failleSum f N q r L by rw [a],sum_filter]
    refine sum_congr rfl fun r h => ?_
    by_cases b : r ∈ S
    · simp [F,Nat.mod_eq_of_lt (mem_range.mp h),b,failleSum]
    simp [F,Nat.mod_eq_of_lt (mem_range.mp h),b]
  rw [z,duvetLoad,failleMix,div_mul_eq_mul_div]

end CollatzConjecture.Ceiling.MovingVoteLaw

namespace CollatzConjecture.Ceiling.MovingVoteLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors DiagonalVisibility UpperTargetMaximal ComponentContrast PrefixLandingLaw SelectedLandingRates PositiveStopLaw PositiveStopTail MergerLandingCover RareOctaveFlux CompactFluxSampler CompactProgressionLaw CompactComponentLaw OctaveAgreementVariation MergerHeightThreshold
open Frontier hiding flag path_limit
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

variable {P₀ P₁ : ℕ → Prop} {Q : ℕ → ℕ → Prop}

lemma duvet_sub (_s : DuvetClass k S) (n : 0 < N)
    (w : ∀ x ∈ Ico N (3*N), x%(2^k*3) ∈ S → x ∉ A → P₀ x → P₁ x) :
    duvetSum k N S (fun x => flag (P₀ x)) - duvetSum k N S (fun x => flag (P₁ x)) ≤
      (A.card:ℝ)/N := by
  let G (x : ℕ) := if x ∈ A then 1/(N:ℝ) else 0
  rw [duvetSum,duvetSum,← sum_sub_distrib]
  refine (sum_le_sum (g:=G) fun x m => ?_).trans ?_
  · have a := hessian_nn N x
    have e : 0 ≤ G x := by unfold G;split <;> positivity
    by_cases b : x%(2^k*3) ∈ S
    case neg => simp only [ite_eq_right b,sub_self];exact e
    simp only [ite_eq_left b]
    by_cases u : x ∈ A
    · unfold G
      rw [ite_eq_left u]
      exact (sub_le_self _ (mul_nonneg a (flag_bounds _).1)).trans
        ((mul_le_of_le_one_right a (flag_bounds _).2).trans (hessian_top ..))
    refine le_trans (sub_nonpos.mpr (mul_le_mul_of_nonneg_left ?_ a)) e
    by_cases d : P₀ x
    · rw [flag_yes d,flag_yes (w x m b u d)]
    rw [flag_no d]
    exact (flag_bounds _).1
  unfold G
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card
    (fun x m => (mem_filter.mp m).2))) (Nat.cast_nonneg _)

lemma duvet_bad (s : DuvetClass k S) (n : 0 < 2^k * L)
    (w : ∀ x ∈ Ico (2^k*L) (3*(2^k*L)), x%(2^k*3) ∈ S → x ∉ A → P₀ x → P₁ x) :
    failleMix k L S (fun x => flag (P₀ x)) - failleMix k L S (fun x => flag (P₁ x)) ≤
      duvetLoad k S * ((A.card:ℝ)/(↑(2^k*L:ℕ):ℝ)) := by
  rw [duvet_grid s.range,duvet_grid s.range,← mul_sub]
  exact mul_le_mul_of_nonneg_left (duvet_sub s n w) (by unfold duvetLoad;positivity)

end CollatzConjecture.Ceiling.MovingVoteLaw

namespace CollatzConjecture.Ceiling.MovingVoteLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors DiagonalVisibility UpperTargetMaximal ComponentContrast PrefixLandingLaw SelectedLandingRates PositiveStopLaw PositiveStopTail MergerLandingCover RareOctaveFlux CompactFluxSampler CompactProgressionLaw CompactComponentLaw OctaveAgreementVariation MergerHeightThreshold
open Frontier hiding flag path_limit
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

variable {P₀ P₁ : ℕ → Prop} {Q : ℕ → ℕ → Prop}

lemma duvet_crest (s : DuvetClass k S) (m : x%(2^k*3) ∈ S) (l : 2*(2^k)^2 ≤ x) :
    UnderCrest k (2*x) x := by
  have v := s.pass _ m
  rw [← vetch_period k _ (3*(x/(2^k*3))),← mul_assoc,Nat.mod_add_div] at v
  apply crest_below
  unfold VetchGood at v
  have a := Nat.mul_le_mul_right (x+2^k) (show crestMax k x+1 ≤ 2*2^k from v)
  nlinarith only [a,l,Nat.zero_le (2^k)]

lemma duvet_path (s : DuvetClass k S) (w : DuvetMark Q)
    (n : 4 ≤ N) (l : 2*(2^k)^2 ≤ N) (b : 2^(1+300*(t+1)+t) ≤ N)
    (m : x ∈ Ico N (3*N)) (v : x%(2^k*3) ∈ S) (g : TimedFall t U k x) :
    (BluffReplay (2^t) (Q (2*N)) x → Q (2*x) x) ∧
    (Q (2*x) x → BluffReplay (2^t) (Q (6*N)) x) := by
  obtain ⟨a,c⟩ := mem_Ico.mp m
  have z := (duvet_crest s v (l.trans a)).low g
  have e := grosgrain_same (show 2^(1+300*(t+1)+t) ≤ 2*x by omega)
    (w.fixed (2*x) (by omega)) z
  exact ⟨fun y => e.mpr (w.grow _ _ (by omega : 4 ≤ 2*N)
    (by omega : 2*N ≤ 2*x) _ y),
    fun y => w.grow _ _ (by omega : 4 ≤ 2*x) (by omega : 2*x ≤ 6*N) _ (e.mp y)⟩

noncomputable def duvetOut (N t U k : ℕ) :=
  population (fun x => ¬TimedFall t U k x) (3*N)

lemma duvet_in (n : 4 ≤ N) (m : x ∈ Ico N (3*N))
    (v : x ∉ duvetOut N t U k) : TimedFall t U k x := by
  obtain ⟨a,c⟩ := mem_Ico.mp m
  exact Classical.byContradiction fun h => v (crest_pop.mpr ⟨mem_Icc.mpr ⟨(show 1 ≤ 4 by decide).trans (n.trans a),c.le⟩,h⟩)

end CollatzConjecture.Ceiling.MovingVoteLaw

namespace CollatzConjecture.Ceiling.MovingVoteLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors DiagonalVisibility UpperTargetMaximal ComponentContrast PrefixLandingLaw SelectedLandingRates PositiveStopLaw PositiveStopTail MergerLandingCover RareOctaveFlux CompactFluxSampler CompactProgressionLaw CompactComponentLaw OctaveAgreementVariation MergerHeightThreshold
open Frontier hiding flag path_limit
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

lemma duvet_loss :
    ∃ B : ℝ, 0 < B ∧ ∀ t k N U : ℕ, 1 ≤ t → k ≤ t → 0 < N → 3*N < 2^U →
    ((duvetOut N (2000*t) U k).card:ℝ)/N ≤ B*crestRatio^k := by
  obtain ⟨B,h,w⟩ := timed_fall_power
  refine ⟨1440+3*B,by positivity,?_⟩
  intro t k N U p l n g
  have v := w (2000*t) U k (3*N) (by omega) g
  have z : 1/(2:ℝ)^(5*(2000*t/350)) ≤ crestRatio^k := by
    refine le_trans (b:=1/(2:ℝ)^k) ?_ ?_
    · exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [← one_pow (M:=ℝ) k,← div_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [crestRatio]) k
  have a := mul_le_mul_of_nonneg_left z h.le
  rw [← mul_div_assoc,mul_one] at a
  push_cast at v
  rw [div_le_iff₀ (by positivity : 0 < (N:ℝ))]
  refine v.trans ?_
  linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) N)]

lemma duvet_room (p : 1 ≤ t) (u : k ≤ t) (l : 2^(603000*t) ≤ L) :
    16^t ≤ L ∧ 2^t*(2^(2000*t)+1) ≤ L ∧ 4 ≤ 2^k*L ∧ 2*(2^k)^2 ≤ 2^k*L ∧
    2^(1+300*(2000*t+1)+2000*t) ≤ 2^k*L := by
  obtain ⟨a,b,_⟩ := grosgrain_room p l le_rfl
  have w : ∀ i ≤ 603000*t, 2^i ≤ 2^k*L := fun i m =>
    ((Nat.pow_le_pow_right (by decide : (0:ℕ)<2) m).trans l).trans
      (Nat.le_mul_of_pos_left L (by positivity))
  refine ⟨a,b,w 2 (by omega),?_,w _ (by omega)⟩
  rw [← pow_mul,← pow_succ']
  exact w _ (by omega)

end CollatzConjecture.Ceiling.MovingVoteLaw

namespace CollatzConjecture.Ceiling.MovingVoteLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors DiagonalVisibility UpperTargetMaximal ComponentContrast PrefixLandingLaw SelectedLandingRates PositiveStopLaw PositiveStopTail MergerLandingCover RareOctaveFlux CompactFluxSampler CompactProgressionLaw CompactComponentLaw OctaveAgreementVariation MergerHeightThreshold
open Frontier hiding flag path_limit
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

lemma duvet_unit (w : facetMean P ρ) : |ρ| ≤ 1 := by
  refine le_of_tendsto' (skerry_mean w).abs fun n => ?_
  rw [Av,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs ..).trans ?_
  exact (sum_le_sum (g:=fun _ => (1:ℝ)) fun x _ => delta_flag P x).trans_eq (by simp)

noncomputable def duvetReplay (k L : ℕ) (S : Finset ℕ) (t : ℕ) (P : ℕ → Prop) :=
  failleProb k L S (fun x => flag (BluffReplay (2^(2000*t)) P x))

lemma duvet_replay (v : 0 < a) :
    ∃ (D : ℕ) (B : ℝ), 2 ≤ D ∧ 0 < B ∧
    ∀ t L k : ℕ, D*(k+1) ≤ t → 2^(603000*t) ≤ L →
    ∀ S : Finset ℕ, DuvetClass k S → ∀ P : ℕ → Prop,
    scale ≤ failleMix k L S (fun _ => 1) ∧
    |duvetReplay k L S t P - grosgrainStop P| ≤ B/(t:ℝ)^a := by
  obtain ⟨D,B,d,b,s⟩ := faille_law v
  obtain ⟨E,e,u⟩ := grosgrain_stop a
  have y := scale_pos
  refine ⟨D,B+E/scale,d,by positivity,?_⟩
  intro t L k h l S m P
  have j := (Nat.mul_le_mul_right _ d).trans h
  have g : 1 ≤ t := by omega
  obtain ⟨r,q,_⟩ := duvet_room g (by omega : k ≤ t) l
  let Q := BluffReplay (2^(2000*t)) P
  obtain ⟨ρ,i,o⟩ := u t g P
  obtain ⟨n,z⟩ := s t L _ k h r q S m.range m.mem (fun x => flag (Q x)) (delta_flag Q)
    (skerry_stable (bluff_replay _ P)) ρ (duvet_unit i) (skerry_mean i)
  refine ⟨n,?_⟩
  rw [add_div,div_right_comm E scale]
  refine (abs_sub_le _ ρ _).trans (add_le_add z ?_)
  rw [abs_sub_comm,grosgrainStop,div_sub' y.ne',abs_div,abs_of_pos y]
  exact div_le_div_of_nonneg_right o y.le

end CollatzConjecture.Ceiling.MovingVoteLaw

namespace CollatzConjecture.Ceiling.MovingVoteLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors DiagonalVisibility UpperTargetMaximal ComponentContrast PrefixLandingLaw SelectedLandingRates PositiveStopLaw PositiveStopTail MergerLandingCover RareOctaveFlux CompactFluxSampler CompactProgressionLaw CompactComponentLaw OctaveAgreementVariation MergerHeightThreshold
open Frontier hiding flag path_limit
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

variable {P₀ P₁ : ℕ → Prop} {Q : ℕ → ℕ → Prop}

noncomputable def duvetVote (k L : ℕ) (S : Finset ℕ) (Q : ℕ → ℕ → Prop) :=
  failleProb k L S (fun x => flag (Q (2*x) x))

lemma duvet_prob (s : DuvetClass k S) (n : 4 ≤ 2^k * L)
    (w : ∀ x ∈ Ico (2^k*L) (3*(2^k*L)), x%(2^k*3) ∈ S →
      TimedFall (2000*t) U k x → P₀ x → P₁ x)
    (m : scale ≤ failleMix k L S (fun _ => 1))
    (h : ((duvetOut (2^k*L) (2000*t) U k).card:ℝ)/(↑(2^k*L:ℕ):ℝ) ≤ C) (c : 0 ≤ C) :
    failleProb k L S (fun x => flag (P₀ x)) - failleProb k L S (fun x => flag (P₁ x)) ≤
      duvetLoad k S*C/scale := by
  have v := duvet_bad s (show 0<2^k*L by omega)
    (fun x u l b => w x u l (duvet_in n u b))
  rw [failleProb,failleProb,← sub_div]
  exact div_le_div₀ (by unfold duvetLoad;positivity)
    (v.trans (mul_le_mul_of_nonneg_left h (by unfold duvetLoad;positivity))) scale_pos m

lemma duvet_box (s : DuvetClass k S) (w : DuvetMark Q)
    (p : 1 ≤ t) (u : k ≤ t) (l : 2^(603000*t) ≤ L)
    (m : scale ≤ failleMix k L S (fun _ => 1))
    (h : ((duvetOut (2^k*L) (2000*t) U k).card:ℝ)/(↑(2^k*L:ℕ):ℝ) ≤ C) (c : 0 ≤ C) :
    duvetReplay k L S t (Q (2*(2^k*L))) - duvetVote k L S Q ≤ duvetLoad k S*C/scale ∧
    duvetVote k L S Q - duvetReplay k L S t (Q (6*(2^k*L))) ≤ duvetLoad k S*C/scale := by
  obtain ⟨_,_,n,a,b⟩ := duvet_room p u l
  exact ⟨duvet_prob s n (fun _ x v g => (duvet_path s w n a b x v g).1) m h c,
    duvet_prob s n (fun _ x v g => (duvet_path s w n a b x v g).2) m h c⟩

end CollatzConjecture.Ceiling.MovingVoteLaw

namespace CollatzConjecture.Ceiling.MovingVoteLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors DiagonalVisibility UpperTargetMaximal ComponentContrast PrefixLandingLaw SelectedLandingRates PositiveStopLaw PositiveStopTail MergerLandingCover RareOctaveFlux CompactFluxSampler CompactProgressionLaw CompactComponentLaw OctaveAgreementVariation MergerHeightThreshold
open Frontier hiding flag path_limit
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

noncomputable def duvetError (a t k : ℕ) (S : Finset ℕ) (B C : ℝ) :=
  B/(t:ℝ)^a + duvetLoad k S * (C*crestRatio^k)/scale

/-- Uniform in the selection and in the increasing ordinary
component mark. The ceiling of an input is twice that input. -/
theorem duvet_law (v : 0 < a) :
    ∃ (D : ℕ) (B C : ℝ), 2 ≤ D ∧ 0 < B ∧ 0 < C ∧
    ∀ t L k : ℕ, D*(k+1) ≤ t → 2^(603000*t) ≤ L →
    ∀ S : Finset ℕ, DuvetClass k S → ∀ Q : ℕ → ℕ → Prop, DuvetMark Q →
    scale ≤ failleMix k L S (fun _ => 1) ∧
    grosgrainStop (Q (2*(2^k*L))) - duvetVote k L S Q ≤ duvetError a t k S B C ∧
    duvetVote k L S Q - grosgrainStop (Q (6*(2^k*L))) ≤ duvetError a t k S B C := by
  obtain ⟨D,B,d,b,s⟩ := duvet_replay v
  obtain ⟨C,c,w⟩ := duvet_loss
  refine ⟨D,B,C,d,b,c,?_⟩
  intro t L k h l S m Q q
  have j := (Nat.mul_le_mul_right _ d).trans h
  have g : 1 ≤ t := by omega
  have p : k ≤ t := by omega
  obtain ⟨n,y⟩ := s t L k h l S m (Q (2*(2^k*L)))
  have z := (s t L k h l S m (Q (6*(2^k*L)))).2
  obtain ⟨U,u⟩ := pow_unbounded_of_one_lt (3*(2^k*L)) (by decide : (1:ℕ)<2)
  have f : 0 < L := lt_of_lt_of_le (by positivity) l
  obtain ⟨r,o⟩ := duvet_box m q g p l n (w t k (2^k*L) U g p (by positivity) u)
    (mul_nonneg c.le (pow_nonneg crestRatio_pos.le _))
  refine ⟨n,?_,?_⟩
  · unfold duvetError
    linarith only [r,(abs_le.mp y).1]
  unfold duvetError
  linarith only [o,(abs_le.mp z).2]

end CollatzConjecture.Ceiling.MovingVoteLaw

namespace CollatzConjecture.Ceiling.MovingVoteLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors DiagonalVisibility UpperTargetMaximal ComponentContrast PrefixLandingLaw SelectedLandingRates PositiveStopLaw PositiveStopTail MergerLandingCover RareOctaveFlux CompactFluxSampler CompactProgressionLaw CompactComponentLaw OctaveAgreementVariation MergerHeightThreshold
open Frontier hiding flag path_limit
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

variable {Q : ℕ → ℕ → Prop}

theorem duvet_stays : DuvetMark Stays :=
  ⟨fun _ _ _ _ h => ⟨fun g => transfer_stays g (joins h),
    fun g => transfer_stays g (joins h).symm⟩,
   fun _ _ _ e _ g i => (g i).trans e⟩

theorem duvet_home : DuvetMark (fun H x => Inside H x 1) :=
  ⟨fun _ h _ _ g => larch_home h (joins g),fun _ _ _ e _ g => g.mono e⟩

lemma duvet_mono (w : DuvetMark Q) (g : 4 ≤ H) (l : H ≤ R) :
    grosgrainStop (Q H) ≤ grosgrainStop (Q R) := by
  apply div_le_div_of_nonneg_right _ scale_pos.le
  apply delta_mono delta_gate (fun _ => (flag_bounds _).1) _ (fun _ => (flag_bounds _).2)
  intro x
  by_cases b : Q H x
  · rw [flag_yes b,flag_yes (w.grow _ _ g l _ b)]
  rw [flag_no b]
  exact (flag_bounds _).1

lemma duvet_compare (w : DuvetMark Q) (g : 4 ≤ 6*(2^k*L)) (l : 3*(2^k*L) ≤ 2^p*M)
    (u : duvetVote k L S Q - grosgrainStop (Q (6*(2^k*L))) ≤ X)
    (v : grosgrainStop (Q (2*(2^p*M))) - duvetVote p M A Q ≤ Y) :
    duvetVote k L S Q - duvetVote p M A Q ≤ X+Y := by
  have a : 6*(2^k*L) ≤ 2*(2^p*M) := by omega
  linarith only [duvet_mono w g a,u,v]

end CollatzConjecture.Ceiling.MovingVoteLaw

namespace CollatzConjecture.Ceiling.MovingVoteLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors DiagonalVisibility UpperTargetMaximal ComponentContrast PrefixLandingLaw SelectedLandingRates PositiveStopLaw PositiveStopTail MergerLandingCover RareOctaveFlux CompactFluxSampler CompactProgressionLaw CompactComponentLaw OctaveAgreementVariation MergerHeightThreshold
open Frontier hiding flag path_limit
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

lemma duvet_rate (a : ℕ) (b : 0 < B) (c : 0 < C) (h : 0 < X) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ t k : ℕ, 1 ≤ k → k ≤ t →
    ∀ S : Finset ℕ, duvetLoad k S ≤ X * (101/100:ℝ)^k →
      duvetError a t k S B C ≤ Y/(k:ℝ)^a := by
  obtain ⟨E,e,u⟩ := headland_exp a (by norm_num [crestRatio] :
    0 ≤ (101/100:ℝ)*crestRatio) (by norm_num [crestRatio])
  have y := scale_pos
  refine ⟨B+X*C*E/scale,by positivity,?_⟩
  intro t k p l S g
  have v := u k p
  have m : (k:ℝ) ≤ t := by exact_mod_cast l
  rw [duvetError,add_div]
  refine add_le_add (div_le_div_of_nonneg_left b.le (by positivity)
    (pow_le_pow_left₀ (by positivity) m a)) ?_
  rw [div_right_comm _ scale]
  refine div_le_div_of_nonneg_right ?_ y.le
  have z := mul_le_mul_of_nonneg_right g (mul_nonneg c.le (pow_nonneg crestRatio_pos.le k))
  refine z.trans ?_
  rw [show X * (101/100:ℝ)^k*(C*crestRatio^k) = X*C*((101/100)*crestRatio)^k
    by rw [mul_pow];ring,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left v (by positivity)

/-- The chosen family may shrink by an exponential factor in the
opening length. This precision is uniform over the individual families. -/
theorem duvet_rare (v : 0 < a) (x : 0 < X) :
    ∃ (D : ℕ) (B : ℝ), 2 ≤ D ∧ 0 < B ∧
    ∀ t L k : ℕ, 1 ≤ k → D*(k+1) ≤ t → 2^(603000*t) ≤ L →
    ∀ S : Finset ℕ, DuvetClass k S → duvetLoad k S ≤ X*(101/100:ℝ)^k →
    ∀ Q : ℕ → ℕ → Prop, DuvetMark Q →
    scale ≤ failleMix k L S (fun _ => 1) ∧
    grosgrainStop (Q (2*(2^k*L))) - duvetVote k L S Q ≤ B/(k:ℝ)^a ∧
    duvetVote k L S Q - grosgrainStop (Q (6*(2^k*L))) ≤ B/(k:ℝ)^a := by
  obtain ⟨D,B,C,d,b,c,w⟩ := duvet_law v
  obtain ⟨Y,y,s⟩ := duvet_rate a b c x
  refine ⟨D,Y,d,y,?_⟩
  intro t L k p h l S m g Q q
  have j := (Nat.mul_le_mul_right _ d).trans h
  have u := s t k p (by omega) S g
  obtain ⟨n,o,r⟩ := w t L k h l S m Q q
  exact ⟨n,o.trans u,r.trans u⟩

end CollatzConjecture.Ceiling.MovingVoteLaw
