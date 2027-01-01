import Collatz.Community.Ledger.TiltedBranchBalance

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
# An explicit geometric tail for tilted survivors

A finite set S of positive sites above 2^k is given the weight
targetFee S, the sum of its reciprocals. Put j(x)=floor(log_2 x).
Suppose each site x still has T^[j(x)] x >= C^j(x) x.

For a positive exponent a satisfying 1+3^a < 2 (2C)^a let
  R = (1+3^a)/(2 (2C)^a).
Then targetFee S <= 2^a R^k / (1-R). This applies to every
subset, including all sites retained by the plain logarithmic rule.
There is no asymptotic onset in the bound. Existence of a for
sqrt(3)/2 < C < 1 is TiltSlope.moment in TiltedBranchBalance.

The only count used is the dyadic parity moment, subtracted on
two nested initial intervals. A drop onto an excluded site needs
a separate argument in the nonperiodic rule.
-/

namespace CollatzConjecture.Ceiling.GeometricSurvivalTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedBranchBalance
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {W₀ : ℕ → ℕ → Prop}

/-- The fair parity moment divided by the required growth. -/
noncomputable def meltonRatio (C α : ℝ) :=
  (1+(3:ℝ)^α)/(2*(2*C)^α)

lemma melton_gap (g : TiltMoment C α) : 0 < meltonRatio C α ∧ meltonRatio C α < 1 := by
  have p := g.pos
  exact ⟨by unfold meltonRatio;positivity,(div_lt_one (by positivity)).mpr g.good⟩

def MeltonHigh (C : ℝ) (j x : ℕ) :=
  C^j*(x:ℝ) ≤ (T^[j] x:ℝ)

lemma melton_high (g : TiltMoment C α) (h : 2^j ≤ x) (v : MeltonHigh C j x) :
    ((2*C)^α)^j ≤ (2:ℝ)^α*((3:ℝ)^α)^shortcutOddCount j x := by
  have p := g.pos
  rw [Real.rpow_pow_comm (by positivity),Real.rpow_pow_comm (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ g.power.le
  have a := (shortcut_affine_bounds x j).2
  rw [odds_count] at a
  have b : (2:ℝ)^j*T^[j] x ≤ 3^shortcutOddCount j x*((x:ℝ)+2^j) := by exact_mod_cast a
  have t : (2:ℝ)^j ≤ x := by exact_mod_cast h
  have o : 0 < (x:ℝ) := lt_of_lt_of_le (by positivity) t
  apply le_of_mul_le_mul_right _ o
  rw [mul_pow,mul_assoc]
  refine ((mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ 2^j by positivity)).trans b).trans ?_
  linarith only [mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ 3^shortcutOddCount j x by positivity)]

lemma melton_fair (j : ℕ) (u : ℝ) :
    (∑ x ∈ Ico (2^j) (2*2^j), u^shortcutOddCount j x) = (1+u)^j := by
  have a := sum_shortcutOddCount_pow_dyadic u j 1
  have b := sum_shortcutOddCount_pow_dyadic u j 2
  rw [mul_one,one_smul] at a
  rw [mul_comm (2^j),two_smul,← sum_range_add_sum_Ico _ (by omega : 2^j ≤ 2*2^j),a] at b
  exact add_left_cancel b

end CollatzConjecture.Ceiling.GeometricSurvivalTail

namespace CollatzConjecture.Ceiling.GeometricSurvivalTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedBranchBalance
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {W₀ : ℕ → ℕ → Prop}

lemma melton_recip (w : S ⊆ Ico (2^j) (2*2^j)) :
    targetFee S ≤ S.card/(2:ℝ)^j := by
  refine (sum_le_sum (s:=S) (g:=fun _ => (1:ℝ)/2^j) ?_).trans_eq ?_
  · intro x l
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by exact_mod_cast (mem_Ico.mp (w l)).1)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]

theorem melton_shell (g : TiltMoment C α) (w : S ⊆ Ico (2^j) (2*2^j))
    (p : ∀ x ∈ S, MeltonHigh C j x) :
    targetFee S ≤ (2:ℝ)^α*meltonRatio C α^j := by
  let V := (3:ℝ)^α
  let W := (2*C)^α
  have b := g.pos
  have k : 0 < W := by unfold W; positivity
  have v : 0 < V := by unfold V; positivity
  have a : ((S.card:ℝ))*W^j ≤ 2^α*(1+V)^j := by
    calc
      _ = ∑ _x ∈ S, W^j := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, 2^α*V^shortcutOddCount j x :=
        sum_le_sum fun x h => melton_high g (mem_Ico.mp (w h)).1 (p x h)
      _ ≤ ∑ x ∈ Ico (2^j) (2*2^j), 2^α*V^shortcutOddCount j x :=
        sum_le_sum_of_subset_of_nonneg w fun _ _ _ => by positivity
      _ = _ := by rw [← mul_sum,melton_fair]
  refine (melton_recip w).trans ?_
  change (S.card:ℝ)/2^j ≤ 2^α*((1+V)/(2*W))^j
  rw [div_pow,mul_pow,mul_comm ((2:ℝ)^j),← mul_div_assoc,← div_div,div_le_div_iff_of_pos_right (by positivity)]
  exact (le_div_iff₀ (by positivity)).mpr a

end CollatzConjecture.Ceiling.GeometricSurvivalTail

namespace CollatzConjecture.Ceiling.GeometricSurvivalTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedBranchBalance
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {W₀ : ℕ → ℕ → Prop}

lemma melton_bin (b : 0 < x) :
    x ∈ Ico (2^Nat.log 2 x) (2*2^Nat.log 2 x) := by
  rw [mem_Ico,← pow_succ']
  exact ⟨Nat.pow_log_le_self _ b.ne',Nat.lt_pow_succ_log_self (by decide : 1 < 2) x⟩

lemma melton_geometric {a : ℕ → ℝ} (p : ∀ x ∈ S, 2^k ≤ x)
    (b : ∀ j ≥ k, targetFee (S.filter fun x => Nat.log 2 x = j) ≤ a j - a (j+1))
    (v : ∀ j, 0 ≤ a j) : targetFee S ≤ a k := by
  let t := k+S.sup id+1
  have g : ∀ x ∈ S, Nat.log 2 x ∈ Ico k t := by
    intro x h
    have d := p x h
    have l := (Nat.log_le_self 2 x).trans (show x ≤ S.sup id from le_sup (f:=id) h)
    have e : 0 < x := lt_of_lt_of_le (by positivity) d
    exact mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by decide) d,by unfold t;omega⟩
  have q : k ≤ t := by unfold t;omega
  rw [targetFee,← sum_fiberwise_of_maps_to g]
  refine (sum_le_sum (g:=fun j => a j-a (j+1)) (fun j l =>
    b j (mem_Ico.mp l).1)).trans ?_
  rw [sum_sub_distrib,← neg_sub,← sum_sub_distrib,sum_Ico_sub _ q,neg_sub]
  exact sub_le_self _ (v _)

noncomputable def meltonTail (C α : ℝ) (k : ℕ) :=
  (2:ℝ)^α/(1-meltonRatio C α)*meltonRatio C α^k

theorem melton_sum (g : TiltMoment C α) (p : ∀ x ∈ S, 2^k ≤ x)
    (h : ∀ x ∈ S, MeltonHigh C (Nat.log 2 x) x) :
    targetFee S ≤ meltonTail C α k := by
  obtain ⟨a,b⟩ := melton_gap g
  have l := sub_pos.mpr b
  refine melton_geometric (a:=meltonTail C α) p ?_ (fun _ => by unfold meltonTail;positivity)
  intro j _
  have s : S.filter (fun x => Nat.log 2 x = j) ⊆ Ico (2^j) (2*2^j) := by
    intro x m
    obtain ⟨t,rfl⟩ := mem_filter.mp m
    exact melton_bin (lt_of_lt_of_le (by positivity) (p x t))
  refine (melton_shell g s ?_).trans_eq ?_
  · intro x m
    obtain ⟨t,rfl⟩ := mem_filter.mp m
    exact h _ t
  unfold meltonTail
  rw [pow_succ]
  field_simp

end CollatzConjecture.Ceiling.GeometricSurvivalTail

namespace CollatzConjecture.Ceiling.GeometricSurvivalTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedBranchBalance
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {W₀ : ℕ → ℕ → Prop}

lemma melton_plain (h : CamletStay C (fun _ => True) camletLog x) :
    MeltonHigh C (Nat.log 2 x) x := by
  rcases (Nat.log 2 x).eq_zero_or_pos with e|e
  · rw [e]
    simp [MeltonHigh]
  exact le_of_not_gt fun b => h ⟨_,e,le_rfl,b,trivial⟩

theorem melton_plain_tail (g : TiltMoment C α) (p : ∀ x ∈ S, 2^k ≤ x)
    (h : ∀ x ∈ S, CamletStay C (fun _ => True) camletLog x) :
    targetFee S ≤ meltonTail C α k :=
  melton_sum g p (fun x u => melton_plain (h x u))

lemma melton_nn (g : TiltMoment C α) (k : ℕ) : 0 ≤ meltonTail C α k := by
  obtain ⟨p,h⟩ := melton_gap g
  have l := sub_pos.mpr h
  unfold meltonTail
  positivity

theorem melton_zero (g : TiltMoment C α) :
    Tendsto (meltonTail C α) atTop (𝓝 0) := by
  obtain ⟨p,h⟩ := melton_gap g
  unfold meltonTail
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one p.le h).const_mul ((2:ℝ)^α/(1-meltonRatio C α))

theorem melton_mono (g : TiltMoment C α) (p : i ≤ j) :
    meltonTail C α j ≤ meltonTail C α i := by
  obtain ⟨u,v⟩ := melton_gap g
  have h := sub_pos.mpr v
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one u.le v.le p)
    (div_nonneg (by positivity) h.le)

end CollatzConjecture.Ceiling.GeometricSurvivalTail
