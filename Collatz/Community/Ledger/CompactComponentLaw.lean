import Collatz.Community.Ledger.CompactFluxSampler
import Collatz.Community.Ledger.UpperTargetMaximal
import Collatz.Community.Ledger.PositiveStopTail
import Collatz.Community.Ledger.MergerLandingCover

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
# Uniform transfer to every marked union of ordinary components

At scale N sample x in [N,3N] with weights min(x-N,3N-x)/x^2
normalized to sum one. At any higher ceiling H mark any union of
components of the ordinary graph. Unplaced vertices are isolated.
grosgrain_tv compares the marked share with the probability of the
same mark under the single positive stop law of PositiveStopLaw.

The error is O_a(t^(-a)) for every a>0, provided t is sufficiently
large, 2^(603000*t) <= N and 2^t N <= H. The constants are uniform
in the assignment of marks and in all of t,N,H. One may change
the assignment completely on enlarging H. The large linear factor
is only to keep the deterministic path after a first entry inside H.

Use first passage to [0,2^(2000*t)] followed by the positive stop.
UpperTargetMaximal controls paths failing that passage in the box.
CompactFluxSampler reads the resulting stable predicate before the
stop. PositiveStopTail compares it with the fixed measure.

The resulting probability can be positive. No vanishing estimate
for the union away from 1 is claimed.
-/

namespace CollatzConjecture.Ceiling.CompactComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors DiagonalVisibility UpperTargetMaximal ComponentContrast PrefixLandingLaw SelectedLandingRates PositiveStopLaw PositiveStopTail MergerLandingCover RareOctaveFlux CompactFluxSampler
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

open MovingLanding (entry entry_le)

/-- A test of the ordinary components at H. No constraint outside
the graph and no compatibility between different heights. -/
def GrosgrainMark (H : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ x y, Inside H x y → (P x ↔ P y)

lemma grosgrain_clock (a : x ≤ 2^k) : deltaDate delta_gate x ≤ 300*(k+1) := by
  apply (delta_short delta_gate x).trans
  apply Nat.mul_le_mul_left
  unfold kk
  have b : x < 3^(k+1) := a.trans_lt ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) k).trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 3) (Nat.lt_succ_self _)))
  rcases Nat.eq_zero_or_pos x with rfl|u
  · simp
  have t := Nat.log_lt_of_lt_pow u.ne' b
  omega

lemma grosgrain_way (a : x ≤ 2^k) (b : 2^(1+300*(k+1)+k) ≤ H) :
    Inside H x (deltaSite delta_gate x) := by
  have p := grosgrain_clock a
  suffices ∀ i ≤ deltaDate delta_gate x, Inside H x (T^[i] x) from this _ le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    exact Inside.refl (a.trans ((Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
      (by omega : k ≤ 1+300*(k+1)+k)).trans b))
  | succ i ih =>
    intro u
    have e := ih (by omega)
    have t : 2*T^[i+1] x ≤ H := by
      refine (Nat.mul_le_mul_left 2 ((bluff_growth ..).trans (Nat.mul_le_mul_left _ a))).trans ?_
      rw [← pow_add,← pow_succ']
      exact (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by omega)).trans b
    rw [Function.iterate_succ_apply'] at t ⊢
    exact e.trans (inside_step_of_peak (inside_end e) t)

lemma grosgrain_same (b : 2^(1+300*(k+1)+k) ≤ H)
    (e : GrosgrainMark H P) (u : Low H (2^k) x) :
    P x ↔ BluffReplay (2^k) P x := by
  exact e _ _ ((jacquard_entry u).trans (grosgrain_way (entry_le ..) b))

end CollatzConjecture.Ceiling.CompactComponentLaw

namespace CollatzConjecture.Ceiling.CompactComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors DiagonalVisibility UpperTargetMaximal ComponentContrast PrefixLandingLaw SelectedLandingRates PositiveStopLaw PositiveStopTail MergerLandingCover RareOctaveFlux CompactFluxSampler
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

noncomputable def grosgrainBad (N H k : ℕ) :=
  (Ico N (3*N)).filter fun x => ¬Low H (2^k) x

lemma grosgrain_error (b : 2^(1+300*(k+1)+k) ≤ H) (e : GrosgrainMark H P) (N : ℕ) :
    |hessianMean (fun x => flag (P x)) N -
     hessianMean (fun x => flag (BluffReplay (2^k) P x)) N| ≤
      ((grosgrainBad N H k).card:ℝ)/N := by
  let g := fun x => hessianWeight N x*flag (P x) -
    hessianWeight N x*flag (BluffReplay (2^k) P x)
  have v : ∑ x ∈ grosgrainBad N H k, g x = ∑ x ∈ Ico N (3*N), g x := by
    refine sum_subset (filter_subset ..) ?_
    intro x h l
    have q : Low H (2^k) x := by
      by_contra u
      exact l (mem_filter.mpr ⟨h,u⟩)
    unfold g
    rw [grosgrain_same b e q,sub_self]
  rw [hessianMean,hessianMean,← sum_sub_distrib,← v]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun _ => 1/(N:ℝ)) fun x _ => ?_).trans_eq ?_
  · unfold g
    rw [← mul_sub,abs_mul,abs_of_nonneg (hessian_nn ..)]
    refine (mul_le_of_le_one_right (hessian_nn ..) ?_).trans (hessian_top ..)
    have h := flag_bounds (P x)
    have l := flag_bounds (BluffReplay (2^k) P x)
    rw [abs_le]
    constructor <;> linarith
  rw [sum_const,nsmul_eq_mul,mul_one_div]

end CollatzConjecture.Ceiling.CompactComponentLaw

namespace CollatzConjecture.Ceiling.CompactComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors DiagonalVisibility UpperTargetMaximal ComponentContrast PrefixLandingLaw SelectedLandingRates PositiveStopLaw PositiveStopTail MergerLandingCover RareOctaveFlux CompactFluxSampler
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

lemma grosgrain_room (p : 1 ≤ t) (l : 2^(603000*t) ≤ N) (v : 2^t*N ≤ H) :
    16^t ≤ N ∧ 2^t*(2^(2000*t)+1) ≤ N ∧ 64 ≤ H ∧ 3^t ≤ H ∧
    2^(1+300*(2000*t+1)+2000*t) ≤ H := by
  have a : N ≤ H := (Nat.le_mul_of_pos_left N (by positivity : 0 < (2:ℕ)^t)).trans v
  have b : ∀ i ≤ 603000*t, 2^i ≤ N :=
    fun i m => (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) m).trans l
  have g : 16^t ≤ N := by
    rw [show (16:ℕ) = 2^4 by decide,← pow_mul]
    exact b _ (by omega)
  refine ⟨g,?_,(b 6 (by omega)).trans a,((Nat.pow_le_pow_left (by decide : 3≤16)
    t).trans g).trans a,(b _ (by omega)).trans a⟩
  have r : 2^(2000*t)+1 ≤ (2:ℕ)^(2000*t+1) := by
    have := Nat.two_pow_pos (2000*t)
    rw [pow_succ]
    omega
  refine (Nat.mul_le_mul_left _ r).trans ?_
  rw [← pow_add]
  exact b _ (by omega)

lemma grosgrain_high (l : 2^(603000*t) ≤ N) (v : 2^t*N ≤ H) :
    16*(↑(3*N:ℕ):ℝ)^2/H/(N:ℝ) ≤ 144/(2:ℝ)^t := by
  have a : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity) l)
  have z : (2:ℝ)^t*N ≤ H := by exact_mod_cast v
  have i : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) z
  push_cast
  field_simp
  nlinarith

end CollatzConjecture.Ceiling.CompactComponentLaw

namespace CollatzConjecture.Ceiling.CompactComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors DiagonalVisibility UpperTargetMaximal ComponentContrast PrefixLandingLaw SelectedLandingRates PositiveStopLaw PositiveStopTail MergerLandingCover RareOctaveFlux CompactFluxSampler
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

theorem grosgrain_bad :
    ∃ B : ℝ, 0 < B ∧ ∀ t N H : ℕ, 1 ≤ t → 2^(603000*t) ≤ N → 2^t*N ≤ H →
      ((grosgrainBad N H (2000*t)).card:ℝ)/N ≤ (144+3*B)/(2:ℝ)^t+1440*crestRatio^t := by
  obtain ⟨B,h,u⟩ := fustian_loss
  refine ⟨B,h,?_⟩
  intro t N H p l v
  obtain ⟨_,_,a,b,_⟩ := grosgrain_room p l v
  have n : 0 < N := lt_of_lt_of_le (by positivity) l
  let S := grosgrainBad N H (2000*t)
  have f : S ⊆ Icc 1 (3*N) := by
    intro x e
    obtain ⟨j,r⟩ := mem_Ico.mp (mem_filter.mp e).1
    exact mem_Icc.mpr ⟨n.trans_le j,r.le⟩
  have r := u (2000*t) t (3*N) H (by omega) a b S f (fun x e => (mem_filter.mp e).2)
  have g : B/(2:ℝ)^(5*(2000*t/350)) ≤ B/2^t :=
    div_le_div_of_nonneg_left h.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  refine (div_le_div_of_nonneg_right r (Nat.cast_nonneg N)).trans ?_
  rw [add_div,add_div (144:ℝ) (3*B),add_assoc]
  refine add_le_add (grosgrain_high l v) ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_left_comm, mul_div_assoc, mul_div_cancel_right₀ _ (by positivity)]
  rw [mul_div_assoc (3:ℝ) B]
  linarith only [g]

end CollatzConjecture.Ceiling.CompactComponentLaw

namespace CollatzConjecture.Ceiling.CompactComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors DiagonalVisibility UpperTargetMaximal ComponentContrast PrefixLandingLaw SelectedLandingRates PositiveStopLaw PositiveStopTail MergerLandingCover RareOctaveFlux CompactFluxSampler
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

theorem grosgrain_rate (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t N H : ℕ, 1 ≤ t → 2^(603000*t) ≤ N → 2^t*N ≤ H →
      ((grosgrainBad N H (2000*t)).card:ℝ)/N ≤ B/(t:ℝ)^a := by
  obtain ⟨B,h,u⟩ := grosgrain_bad
  obtain ⟨C,c,r⟩ := headland_exp a (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨E,e,z⟩ := headland_exp a crestRatio_pos.le (by norm_num [crestRatio])
  refine ⟨(144+3*B)*C+1440*E,by positivity,?_⟩
  intro t N H p l v
  refine (u t N H p l v).trans ?_
  have s := r t p
  rw [div_pow,one_pow] at s
  rw [add_div _ (1440*E),mul_div_assoc _ C,mul_div_assoc _ E]
  have k := mul_le_mul_of_nonneg_left s (show 0 ≤ 144+3*B by positivity)
  rw [← mul_div_assoc,mul_one] at k
  exact add_le_add k (mul_le_mul_of_nonneg_left (z t p) (by norm_num))

lemma grosgrain_stop (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ, 1 ≤ t → ∀ P : ℕ → Prop, ∃ ρ : ℝ,
      facetMean (BluffReplay (2^(2000*t)) P) ρ ∧
      |deltaMass delta_gate (fun y => flag (P y)) - scale*ρ| ≤ B/(t:ℝ)^a := by
  obtain ⟨B,b,r⟩ := bluff_recovery
  obtain ⟨C,c,w⟩ := headland_exp a (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine ⟨B*C,by positivity,?_⟩
  intro t h P
  obtain ⟨ρ,u,g⟩ := r t (2^(2000*t)) h (Nat.le_succ _) P
  refine ⟨ρ,u,g.trans ?_⟩
  have v := w t h
  rw [div_pow,one_pow] at v
  have z : 1/(2:ℝ)^(23*t) ≤ 1/2^t :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left (z.trans v) b.le

end CollatzConjecture.Ceiling.CompactComponentLaw

namespace CollatzConjecture.Ceiling.CompactComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors DiagonalVisibility UpperTargetMaximal ComponentContrast PrefixLandingLaw SelectedLandingRates PositiveStopLaw PositiveStopTail MergerLandingCover RareOctaveFlux CompactFluxSampler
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

noncomputable def grosgrainSample (N : ℕ) (P : ℕ → Prop) :=
  hessianMean (fun x => flag (P x)) N

noncomputable def grosgrainLaw (P : ℕ → Prop) :=
  deltaMass delta_gate (fun y => flag (P y))

/-- Uniform in the ordinary ceiling, the starting interval and the
union of components. The same stop distribution works throughout. -/
theorem grosgrain_transfer (a : ℕ) (v : 0 < a) :
    ∃ (D : ℕ) (B : ℝ), 2 ≤ D ∧ 0 < B ∧
      ∀ t N H : ℕ, D ≤ t → 2^(603000*t) ≤ N → 2^t*N ≤ H →
      ∀ P : ℕ → Prop, GrosgrainMark H P →
        |grosgrainSample N P - 2*grosgrainLaw P| ≤ B/(t:ℝ)^a := by
  obtain ⟨D,B,d,b,s⟩ := hessian_sample v
  obtain ⟨C,c,w⟩ := grosgrain_rate a
  obtain ⟨E,e,u⟩ := grosgrain_stop a
  refine ⟨D,C+B+2*E,d,by positivity,?_⟩
  intro t N H h l p P m
  have g : 1 ≤ t := by omega
  obtain ⟨r,q,_,_,y⟩ := grosgrain_room g l p
  let Q := BluffReplay (2^(2000*t)) P
  obtain ⟨ρ,i,j⟩ := u t g P
  have k := s t N _ h r q (fun x => flag (Q x)) (delta_flag Q)
    (skerry_stable (bluff_replay _ P)) ρ (skerry_mean i)
  have f : |grosgrainSample N P - grosgrainSample N Q| ≤ C/(t:ℝ)^a :=
    (grosgrain_error y m N).trans (w t N H g l p)
  change |grosgrainSample N Q-2*scale*ρ| ≤ _ at k
  change |grosgrainLaw P-scale*ρ| ≤ _ at j
  rw [add_div,add_div,mul_div_assoc (2:ℝ) E,abs_le]
  constructor <;> linarith only [(abs_le.mp j).1,(abs_le.mp j).2,(abs_le.mp f).1,
    (abs_le.mp f).2,(abs_le.mp k).1,(abs_le.mp k).2]

end CollatzConjecture.Ceiling.CompactComponentLaw

namespace CollatzConjecture.Ceiling.CompactComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors DiagonalVisibility UpperTargetMaximal ComponentContrast PrefixLandingLaw SelectedLandingRates PositiveStopLaw PositiveStopTail MergerLandingCover RareOctaveFlux CompactFluxSampler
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

lemma grosgrain_nn (P : ℕ → Prop) : 0 ≤ grosgrainLaw P :=
  delta_nonnegative delta_gate (fun _ => (flag_bounds _).1) (fun _ => (flag_bounds _).2)

lemma grosgrain_top (P : ℕ → Prop) : grosgrainLaw P ≤ scale := by
  rw [← delta_total delta_gate]
  exact delta_mono delta_gate (fun _ => (flag_bounds _).1) (fun _ => (flag_bounds _).2)
    (fun _ => le_rfl)

lemma grosgrain_true (N : ℕ) :
    grosgrainSample N (fun _ => True) = hessianMass N ∧
    grosgrainLaw (fun _ => True) = scale := by
  simp only [grosgrainSample,hessianMean,hessianMass,grosgrainLaw,flag_yes True.intro,
    mul_one,delta_total,and_self]

noncomputable def grosgrainProb (N : ℕ) (P : ℕ → Prop) :=
  hessianProb N (fun x => flag (P x))

noncomputable def grosgrainStop (P : ℕ → Prop) := grosgrainLaw P/scale

theorem grosgrain_tv (a : ℕ) (v : 0 < a) :
    ∃ (D : ℕ) (B : ℝ), 2 ≤ D ∧ 0 < B ∧
      ∀ t N H : ℕ, D ≤ t → 2^(603000*t) ≤ N → 2^t*N ≤ H →
      ∀ P : ℕ → Prop, GrosgrainMark H P →
        |grosgrainProb N P - grosgrainStop P| ≤ B/(t:ℝ)^a := by
  obtain ⟨D,B,d,b,s⟩ := grosgrain_transfer a v
  refine ⟨D,18*B,d,by positivity,?_⟩
  intro t N H h l p P m
  have n : 0 < N := lt_of_lt_of_le (by positivity) l
  have z : |grosgrainStop P| ≤ 1 := by
    rw [grosgrainStop,abs_of_nonneg (div_nonneg (grosgrain_nn _) scale_pos.le),
      div_le_iff₀ scale_pos,one_mul]
    exact grosgrain_top P
  have i := s t N H h l p (fun _ => True) (fun _ _ _ => Iff.rfl)
  rw [(grosgrain_true N).1,(grosgrain_true N).2] at i
  rw [mul_div_assoc]
  refine hessian_normalize n z (by positivity) ?_ i
  rw [grosgrainStop,mul_assoc,mul_div_cancel₀ _ scale_pos.ne']
  exact s t N H h l p P m

end CollatzConjecture.Ceiling.CompactComponentLaw
