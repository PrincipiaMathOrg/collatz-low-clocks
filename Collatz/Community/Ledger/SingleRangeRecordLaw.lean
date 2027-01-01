import Collatz.Community.Ledger.ExcessRecordTransfer
import Collatz.Community.Ledger.GeometricSurvivalTail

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
# One polynomial range controls uncapped excess multiplicity

Finite version of n-e37358f3fd. Take K >= 1, H = 2^K, and any family
of odd m in [H,2H) that survive K steps without a strict drop below m.
R(x) counts the selected strict records, including time zero.
E(N) is the mean of (R-1)_+ through N, i.e. sum minus union.

* fresco_law: one B works for all the choices above, all
  M >= 2^ceil(21K/2) and all N >= H^4, giving
    E(N) <= B (E(M) + (9658/10000)^K).
* fresco_every: for (R-2)_+ in the observed sample the same form
  holds at every N, still with the ordinary excess at M.
* fresco_transfer and fresco_uniform allow other slopes and exponents.

This uses only the one-block moment at power 1/2 for the arithmetic
tail, with no deeper continuation input. The range restricts the
starts only. No duration bound and no smallness of E(M) are claimed.
-/

namespace CollatzConjecture.Ceiling.SingleRangeRecordLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail MarkedRecordRestarts ExcessRecordTransfer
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

lemma fresco_test (g : TiltSlope C) (a : S ⊆ Icc 1 H) (h : (H:ℝ) < (2*C)^k)
    (b : 2^k ≤ y) (l : LenoStay C S y) :
    MeltonHigh C (Nat.log 2 y) y := by
  let j := Nat.log 2 y
  have v : j ≥ k := Nat.le_log_of_pow_le (by decide : 1 < 2) b
  have p := g.pos
  have u : 0 < y := lt_of_lt_of_le (by positivity) b
  have t : (2:ℝ)^j ≤ y := by exact_mod_cast Nat.pow_log_le_self 2 u.ne'
  have e : (H:ℝ) < C^j*y := by
    refine (h.trans_le (pow_le_pow_right₀ (by linarith only [g.half] : (1:ℝ) ≤ 2*C) v)).trans_le ?_
    rw [mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_left t (by positivity)
  have no : ∀ i ≤ j, (H:ℝ) < T^[i] y := by
    intro i d
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have m := e.trans_le (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one p.le g.short.le d) (Nat.cast_nonneg _))
      rcases i.eq_zero_or_pos with rfl|o
      · simpa using m
      refine m.trans_le (le_of_not_gt fun f => l ⟨i,o,?_,f,trivial⟩)
      intro s q r
      exact (ih s q (q.le.trans d)).not_ge (by exact_mod_cast (mem_Icc.mp (a r)).2)
  rcases j.eq_zero_or_pos with m|m
  · change C^j*y ≤ (T^[j] y:ℝ)
    simp [m]
  refine le_of_not_gt fun f => l ⟨j,m,?_,f,trivial⟩
  intro i d w
  exact (no i d.le).not_ge (by exact_mod_cast (mem_Icc.mp (a w)).2)

end CollatzConjecture.Ceiling.SingleRangeRecordLaw

namespace CollatzConjecture.Ceiling.SingleRangeRecordLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail MarkedRecordRestarts ExcessRecordTransfer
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

theorem fresco_tail (g : TiltMoment C α) (a : S ⊆ Icc 1 H) (h : (H:ℝ) < (2*C)^k)
    (b : 2^k ≤ M) (N : ℕ) :
    slubTail C S M N ≤ meltonTail C α k := by
  have p : ∀ x ∈ slubFar C S M N, 2^k ≤ x := by
    intro x e
    obtain ⟨l,u⟩ := mem_sdiff.mp e
    obtain ⟨f,_,q⟩ := leno_list.mp l
    exact le_of_not_gt fun t => u (leno_list.mpr ⟨f,t.le.trans b,q⟩)
  apply melton_sum g p
  intro x e
  exact fresco_test g.toTiltSlope a h (p x e)
    (leno_list.mp (mem_sdiff.mp e).1).2.2.2

noncomputable def frescoError (C α : ℝ) (H k : ℕ) :=
  meltonTail C α k + H*(meltonTail C α k)^2/2

theorem fresco_transfer (g : TiltMoment C α) (v : LenoPrices C X Y) (h : LenoSafe C S)
    (p : S ⊆ Icc 1 H) (b : ∀ y ∈ S, Odd y) (a : (H:ℝ) < (2*C)^k)
    (m : 2^k ≤ M) (n : 0 < N) (t : N < 2^L) :
    slubMean S N ≤
      4*Y*(2*(slubMean S M / X) + frescoError C α H k) + L*(S.card:ℝ)/N := by
  have e : H ≤ M := by
    have j := a.trans_le (pow_le_pow_left₀ (mul_nonneg (by norm_num) g.pos.le)
      (by linarith only [g.short] : 2*C ≤ 2) k)
    exact le_trans (by exact_mod_cast j.le : H ≤ 2^k) m
  rw [frescoError,← add_assoc]
  exact slub_transfer g.pos g.short v h p b e (lt_of_lt_of_le (by positivity) m)
    n t (fresco_tail g p a m _)

theorem fresco_uniform (g : TiltMoment C α) (v : LenoPrices C X Y) (h : LenoSafe C S)
    (p : S ⊆ Icc 1 H) (b : ∀ y ∈ S, Odd y) (a : (H:ℝ) < (2*C)^k)
    (m : 2^k ≤ M) (N : ℕ) :
    (∑ x ∈ Icc 1 N, ((lenoExcess S x-1:ℕ):ℝ)) ≤
      4*N*(Y*(2*(slubMean S M/X) + frescoError C α H k)) := by
  have e : H ≤ M := by
    have j := a.trans_le (pow_le_pow_left₀ (mul_nonneg (by norm_num) g.pos.le)
      (by linarith only [g.short] : 2*C ≤ 2) k)
    exact le_trans (by exact_mod_cast j.le : H ≤ 2^k) m
  rw [frescoError,← add_assoc]
  exact slub_uniform g.pos g.short v h p b e (lt_of_lt_of_le (by positivity) m)
    (fresco_tail g p a m _)

end CollatzConjecture.Ceiling.SingleRangeRecordLaw

namespace CollatzConjecture.Ceiling.SingleRangeRecordLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail MarkedRecordRestarts ExcessRecordTransfer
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

noncomputable def frescoC : ℝ := 999999/1000000
noncomputable def frescoR : ℝ := 965927/1000000
noncomputable def frescoQ : ℝ := 9658/10000

lemma fresco_slope : Real.sqrt 3/2 < frescoC :=
  (div_lt_iff₀ (by norm_num)).mpr ((Real.sqrt_lt' (by norm_num [frescoC])).mpr
    (by norm_num [frescoC]))

lemma fresco_r : 0 < frescoR ∧ frescoR < 1 := by norm_num [frescoR]
lemma fresco_q : 0 < frescoQ ∧ frescoQ < 1 := by norm_num [frescoQ]

lemma fresco_gap :
    1+(3:ℝ)^((1:ℝ)/2) < frescoR*(2*(2*frescoC)^((1:ℝ)/2)) := by
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  have u : Real.sqrt 3 ≤ 1732051/1000000 := Real.sqrt_le_iff.mpr (by norm_num)
  have v : (1414212:ℝ)/1000000 ≤ Real.sqrt (2*frescoC) :=
    (Real.le_sqrt' (by norm_num)).mpr (by norm_num [frescoC])
  unfold frescoR
  linarith only [u,v]

theorem fresco_moment : TiltMoment frescoC (1/2) := by
  have p := tilt_slope fresco_slope (by norm_num [frescoC])
  have k := p.pos
  exact ⟨p,by norm_num,fresco_gap.trans_le
    (mul_le_of_le_one_left (by positivity) fresco_r.2.le)⟩

lemma fresco_ratio : meltonRatio frescoC (1/2) ≤ frescoR := by
  have c := fresco_moment.pos
  exact (div_le_iff₀ (by positivity)).mpr fresco_gap.le

lemma fresco_tail_rate (k : ℕ) :
    meltonTail frescoC (1/2) k ≤ 42*frescoR^k := by
  obtain ⟨p,h⟩ := melton_gap fresco_moment
  have g : (2:ℝ)^((1:ℝ)/2)/(1-meltonRatio frescoC (1/2)) ≤ 42 := by
    rw [div_le_iff₀ (sub_pos.mpr h),← Real.sqrt_eq_rpow]
    have w : Real.sqrt 2 ≤ 142/100 := Real.sqrt_le_iff.mpr (by norm_num)
    have l := fresco_ratio
    unfold frescoR at l
    linarith only [w,l]
  exact mul_le_mul g (pow_le_pow_left₀ p.le fresco_ratio k) (by positivity) (by norm_num)

end CollatzConjecture.Ceiling.SingleRangeRecordLaw

namespace CollatzConjecture.Ceiling.SingleRangeRecordLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail MarkedRecordRestarts ExcessRecordTransfer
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

lemma fresco_small (w : 21*K ≤ 2*k) : frescoR^k ≤ frescoQ^K := by
  refine (pow_le_pow_of_le_one fresco_r.1.le fresco_r.2.le
    (by omega : 2*K ≤ k)).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (by norm_num [frescoR,frescoQ]) _

lemma fresco_save (w : 21*K ≤ 2*k) :
    (2:ℝ)^K*(frescoR^k)^2 ≤ frescoQ^K := by
  rw [← pow_mul,mul_comm k 2]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one fresco_r.1.le fresco_r.2.le w) (by positivity)).trans ?_
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by norm_num [frescoR]) (by norm_num [frescoR,frescoQ]) _

theorem fresco_rate (w : 21*K ≤ 2*k) (h : H ≤ 2*2^K) :
    frescoError frescoC (1/2) H k ≤ 1806*frescoQ^K := by
  have t := fresco_tail_rate k
  have l := t.trans (mul_le_mul_of_nonneg_left (fresco_small w) (by norm_num))
  have p := mul_le_mul (show (H:ℝ) ≤ 2*2^K by exact_mod_cast h)
    (pow_le_pow_left₀ (melton_nn fresco_moment k) t 2) (sq_nonneg _) (by positivity)
  unfold frescoError
  linarith only [l,p,fresco_save w]

lemma fresco_height (w : 21*K ≤ 2*k) (p : 0 < K) (h : H ≤ 2*2^K) :
    (H:ℝ) < (2*frescoC)^k := by
  have t : 2 ≤ (2:ℝ)^K := le_self_pow₀ (by norm_num) p.ne'
  calc
    _ ≤ 2*2^K := by exact_mod_cast h
    _ ≤ 2^K*2^K := mul_le_mul_of_nonneg_right t (by positivity)
    _ = 4^K := by rw [← mul_pow];norm_num
    _ < ((2*frescoC)^4)^K :=
      pow_lt_pow_left₀ (by norm_num [frescoC]) (by norm_num) p.ne'
    _ ≤ (2*frescoC)^k := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num [frescoC]) (by omega)

end CollatzConjecture.Ceiling.SingleRangeRecordLaw

namespace CollatzConjecture.Ceiling.SingleRangeRecordLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail MarkedRecordRestarts ExcessRecordTransfer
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

lemma fresco_safe (w : S ⊆ Ico (2^K) (2*2^K))
    (p : ∀ x ∈ S, ∀ i ≤ K, x ≤ T^[i] x) : LenoSafe frescoC S := by
  intro x l
  obtain ⟨u,v⟩ := mem_Ico.mp (w l)
  have f : 0 < x := lt_of_lt_of_le (by positivity) u
  rw [← pow_succ'] at v
  have g := Nat.log_lt_of_lt_pow f.ne' v
  rintro ⟨i,_,e,a,_⟩
  have d := fresco_moment.pos
  have m := a.trans_le (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (pow_le_one₀ d.le fresco_moment.short.le))
  exact m.not_ge (by exact_mod_cast p x l i (e.trans (Nat.le_of_lt_succ g)))

lemma fresco_marks (w : S ⊆ Ico (2^K) (2*2^K)) : S ⊆ Icc 1 (2*2^K) := by
  intro x l
  obtain ⟨u,v⟩ := mem_Ico.mp (w l)
  exact mem_Icc.mpr ⟨(by positivity : 0 < (2:ℕ)^K).trans_le u,v.le⟩

lemma fresco_size (w : S ⊆ Ico (2^K) (2*2^K)) : S.card ≤ 2^K :=
  (card_le_card w).trans_eq (by rw [Nat.card_Ico,two_mul,Nat.add_sub_cancel])

lemma fresco_log (l : 4*K ≤ L) :
    (L+1)*2^K*2^K ≤ 2*2^L := by
  let a := L/2
  have v := Nat.lt_two_pow_self (n:=a)
  have b : L+1 ≤ 2*2^a := by unfold a at *;omega
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b)).trans ?_
  rw [mul_assoc,mul_assoc,← pow_add,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by unfold a;omega))

lemma fresco_remainder (w : S ⊆ Ico (2^K) (2*2^K)) (u : 2^(4*K) ≤ N) :
    ((Nat.log 2 N+1:ℕ):ℝ)*S.card/N ≤ 2*frescoQ^K := by
  let L := Nat.log 2 N
  have n : 0 < N := lt_of_lt_of_le (by positivity) u
  have m : (L+1)*S.card*2^K ≤ 2*N :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (fresco_size w))).trans
      ((fresco_log (Nat.le_log_of_pow_le (by decide : 1 < 2) u)).trans
        (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ n.ne')))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
    (by norm_num [frescoQ] : (1:ℝ)/2 ≤ frescoQ) K) (by norm_num : (0:ℝ) ≤ 2))
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast m

end CollatzConjecture.Ceiling.SingleRangeRecordLaw

namespace CollatzConjecture.Ceiling.SingleRangeRecordLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail MarkedRecordRestarts ExcessRecordTransfer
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

/-- The two sample sizes need not be ordered. The larger lower bound
is imposed only at M, which can be fixed while N varies. -/
theorem fresco_one (v : LenoPrices frescoC X Y)
    (w : S ⊆ Ico (2^K) (2*2^K)) (p : ∀ x ∈ S, ∀ i ≤ K, x ≤ T^[i] x)
    (b : ∀ y ∈ S, Odd y) (a : 0 < K) (m : 2^((21*K+1)/2) ≤ M)
    (n : 2^(4*K) ≤ N) :
    slubMean S N ≤ 4*Y*(2*(slubMean S M / X) + 1806*frescoQ^K) + 2*frescoQ^K := by
  have t : 21*K ≤ 2*((21*K+1)/2) := by omega
  have f := fresco_transfer fresco_moment v (fresco_safe w p) (fresco_marks w) b
    (fresco_height t a le_rfl) m (lt_of_lt_of_le (by positivity) n)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  exact f.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add_right (fresco_rate t le_rfl) _) (mul_nonneg (by norm_num) v.upper.le))
    (fresco_remainder w n))

lemma fresco_mean_nn (S : Finset ℕ) (N : ℕ) : 0 ≤ slubMean S N :=
  div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma fresco_coef (v : LenoPrices frescoC X Y) (q : 0 ≤ W) (p : 0 ≤ Z) :
    4*Y*(2*(W/X)+1806*Z)+2*Z ≤ (8*Y/X+7224*Y+2)*(W+Z) := by
  have y := v.upper
  have x := v.lower
  have d : 0 ≤ 8*Y/X := by positivity
  simp only [div_eq_mul_inv] at d ⊢
  linarith only [mul_nonneg d p,mul_nonneg y.le q,q]

theorem fresco_law :
    ∃ B : ℝ, 0 < B ∧ ∀ (K M N : ℕ) (S : Finset ℕ),
      S ⊆ Ico (2^K) (2*2^K) → (∀ x ∈ S, ∀ i ≤ K, x ≤ T^[i] x) →
      (∀ y ∈ S, Odd y) → 0 < K → 2^((21*K+1)/2) ≤ M → 2^(4*K) ≤ N →
      slubMean S N ≤ B*(slubMean S M + (9658/10000:ℝ)^K) := by
  obtain ⟨X,Y,v⟩ := leno_prices fresco_slope fresco_moment.short
  have x := v.lower
  have y := v.upper
  refine ⟨8*Y/X+7224*Y+2,by positivity,?_⟩
  intro K M N S w p b a m n
  exact (fresco_one v w p b a m n).trans
    (fresco_coef v (fresco_mean_nn ..) (pow_nonneg fresco_q.1.le _))

end CollatzConjecture.Ceiling.SingleRangeRecordLaw

namespace CollatzConjecture.Ceiling.SingleRangeRecordLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail MarkedRecordRestarts ExcessRecordTransfer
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

theorem fresco_every :
    ∃ B : ℝ, 0 < B ∧ ∀ (K M N : ℕ) (S : Finset ℕ),
      S ⊆ Ico (2^K) (2*2^K) → (∀ x ∈ S, ∀ i ≤ K, x ≤ T^[i] x) →
      (∀ y ∈ S, Odd y) → 0 < K → 2^((21*K+1)/2) ≤ M →
      (∑ x ∈ Icc 1 N, ((lenoExcess S x-1:ℕ):ℝ)) ≤
        N*(B*(slubMean S M + (9658/10000:ℝ)^K)) := by
  obtain ⟨X,Y,v⟩ := leno_prices fresco_slope fresco_moment.short
  have x := v.lower
  have y := v.upper
  refine ⟨8*Y/X+7224*Y+2,by positivity,?_⟩
  intro K M N S w p b a m
  have t : 21*K ≤ 2*((21*K+1)/2) := by omega
  have g := fresco_uniform fresco_moment v (fresco_safe w p) (fresco_marks w) b
    (fresco_height t a le_rfl) m N
  refine g.trans ?_
  rw [mul_comm (4:ℝ),mul_assoc,← mul_assoc (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  have f := fresco_coef v (fresco_mean_nn S M) (pow_nonneg fresco_q.1.le K)
  refine le_trans ?_ f
  refine (mul_le_mul_of_nonneg_left (add_le_add_right (fresco_rate t le_rfl) _)
    (mul_nonneg (by norm_num) v.upper.le)).trans ?_
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (pow_nonneg fresco_q.1.le _))

end CollatzConjecture.Ceiling.SingleRangeRecordLaw
