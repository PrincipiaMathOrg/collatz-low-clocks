import Collatz.Community.Ledger.SuccessorUnitCount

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
# Excursion threshold for possible merger heights

Count m in N+1,...,2N such that m=4 mod 6 and the trajectory of m
reaches 1 while staying at or below m. Multiply by 6/N. This uses
neither component sizes nor tests of actual mergers.

* vetch_word. The finite threshold at depth k is the fraction of
  shortcut words with every positive prefix slope strictly below 1.
* vetch_interval, vetch_positive. These fractions decrease to a
  positive number with error at most 240*(39/40)^k.
* vetch_density. The threshold is also the limiting share (in units
  of N/6) retained by the size rule of SuccessorUnitCount.
* vetch_read. The rescaled count tends to the threshold times b_1.
* vetch_criterion. Cofinal lower bounds at each of the finite lower
  endpoints suffice for the full conjecture. These bounds are open.

This combines the community simultaneous-height theorem, the parity
columns and moment bound of DiagonalVisibility, and the one-vote law.
No basin density is assumed to have its maximal value.
-/

namespace CollatzConjecture.Ceiling.MergerHeightThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {Q₀ : ℕ → ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

open NeighbourSlopeWalk StationaryShell

lemma vetch_point (x i : ℕ) :
    ∃ j ≤ i, collatzStep^[i] x = T^[j] x ∨
      (0 < j ∧ collatzStep^[i] x = 2*T^[j] x) := by
  induction i with
  | zero => exact ⟨0,le_rfl,Or.inl rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨j,l,g|⟨_,g⟩⟩ := ih
    · refine ⟨j+1,by omega,?_⟩
      rw [g,Function.iterate_succ_apply']
      rcases Nat.even_or_odd (T^[j] x) with a|a
      · exact Or.inl (by rw [collatzStep,T,ite_eq_left a,ite_eq_left a])
      exact Or.inr ⟨by omega,by rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr a),
        T_odd a]⟩
    exact ⟨j,by omega,Or.inl (by rw [g];simp [collatzStep])⟩

lemma vetch_visible (g : UnderCrest k H x) : Visible k H x := by
  intro i l
  obtain ⟨j,b,t⟩ := vetch_point x i
  have v := g j (b.trans l)
  rw [crestFactor] at v
  rcases t with p|⟨p,q⟩
  · rw [p]
    split at v <;> omega
  rw [q]
  rwa [ite_eq_right p.ne'] at v

/-- All positive-length shortcut slopes are strictly below 1. -/
def VetchGood (k x : ℕ) := crestMax k x < 2*2^k

lemma vetch_period (k x u : ℕ) : VetchGood k (x+2^k*u) ↔ VetchGood k x := by
  rw [VetchGood,crestMax_period,VetchGood]

lemma vetch_upper (a : 0 < x) (v : Visible (2*k) (2*x-1) x) :
    VetchGood k x := by
  have t := (crest_of_visible v).upper
  have l := t.trans_lt (Nat.mul_lt_mul_of_pos_left
    (by omega : 2*x-1 < 2*x) (Nat.two_pow_pos k))
  rw [← mul_assoc,mul_comm (2^k) 2] at l
  exact Nat.lt_of_mul_lt_mul_right l

lemma vetch_lower (b : 2*(2^k)^2 ≤ x) (v : VetchGood k x) :
    Visible k (2*x-1) x := by
  refine vetch_visible (crest_below ?_)
  have p := Nat.two_pow_pos k
  have t : 0 < x := lt_of_lt_of_le (by positivity) b
  unfold VetchGood at v
  have a := Nat.mul_le_mul_right (x+2^k) (show crestMax k x + 1 ≤ 2*2^k from v)
  have f : 2^k*(2*x-1)+2^k = 2^k*(2*x) := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ 2*x)]
  nlinarith only [a,b,f]

end CollatzConjecture.Ceiling.MergerHeightThreshold

namespace CollatzConjecture.Ceiling.MergerHeightThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {Q₀ : ℕ → ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

noncomputable def vetchCount (P : ℕ → Prop) (N : ℕ) :=
  (((Icc 1 N).filter P).card:ℝ)

lemma vetch_count (P : ℕ → Prop) (N : ℕ) :
    vetchCount P N = ∑ n ∈ range N, flag (P (n+1)) := by
  have t : Icc 1 N = Ico 1 (N+1) := by
    ext x
    simp only [mem_Icc,mem_Ico]
    omega
  rw [vetchCount,← sum_boole,t,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  exact sum_congr rfl fun x _ => by simp [flag,add_comm]

lemma vetch_mono (P : ℕ → Prop) (u : N ≤ M) :
    vetchCount P N ≤ vetchCount P M :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (Icc_subset_Icc_right u)))

lemma vetch_bounds (P : ℕ → Prop) (N : ℕ) : 0 ≤ vetchCount P N ∧ vetchCount P N ≤ N := by
  rw [vetchCount]
  exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr ((card_le_card (filter_subset ..)).trans
    (by simp))⟩

lemma vetch_blocks (g : ∀ x u, P (x+m*u) ↔ P x) (t : ℕ) :
    vetchCount P (m*t) = t*vetchCount P m := by
  rw [vetch_count,vetch_count,← sum_grid (fun n => flag (P (n+1))) m t,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [show ∀ i, m*i+r+1 = r+1+m*i by intro i;omega,g,sum_const,
    card_range,nsmul_eq_mul]

lemma vetch_error (g : ∀ x u, P (x+m*u) ↔ P x) (h : 0 < m) (N : ℕ) :
    |vetchCount P N - N*(vetchCount P m/m)| ≤ (m:ℝ) := by
  let t := N/m
  have p : m*t ≤ N := Nat.mul_div_le N m
  have q : N ≤ m*(t+1) := by
    have := Nat.mod_lt N h
    have := Nat.mod_add_div N m
    rw [mul_add,mul_one]
    unfold t
    omega
  have b := vetch_mono P p
  have c := vetch_mono P q
  rw [vetch_blocks g] at b
  rw [vetch_blocks g,Nat.cast_add,Nat.cast_one] at c
  have u := (Nat.cast_le (α:=ℝ)).mpr p
  have v := (Nat.cast_le (α:=ℝ)).mpr q
  push_cast at u v
  obtain ⟨l,r⟩ := vetch_bounds P m
  have a : 0 < (m:ℝ) := by exact_mod_cast h
  have f : (m:ℝ) * (vetchCount P m/m) = vetchCount P m := mul_div_cancel₀ _ a.ne'
  have s := mul_le_mul_of_nonneg_right u (div_nonneg l a.le)
  have w := mul_le_mul_of_nonneg_right v (div_nonneg l a.le)
  rw [mul_right_comm,f] at s
  rw [mul_right_comm (m:ℝ),f] at w
  rw [abs_le]
  constructor <;> linarith only [s,w,b,c,r]

end CollatzConjecture.Ceiling.MergerHeightThreshold

namespace CollatzConjecture.Ceiling.MergerHeightThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {Q₀ : ℕ → ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

def VetchMarked (k x : ℕ) := x%3=2 ∧ VetchGood k x

noncomputable def vetchShare (k : ℕ) :=
  vetchCount (VetchGood k) (2^k) / ((2:ℝ)^k)

lemma vetch_marked (k x u : ℕ) :
    VetchMarked k (x+(2^k*3)*u) ↔ VetchMarked k x := by
  rw [VetchMarked,VetchMarked,mul_assoc (2^k) 3 u,vetch_period]
  rw [← mul_assoc,mul_comm (2^k) 3,mul_assoc]
  simp

lemma vetch_three (x m : ℕ) (g : m%3 ≠ 0) :
    flag (x%3=2)+flag ((x+m)%3=2)+flag ((x+2*m)%3=2) = 1 := by
  have a : m%3=1 ∨ m%3=2 := by omega
  have b : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rw [Nat.add_mod x m 3,Nat.add_mod x (2*m) 3,Nat.mul_mod 2 m 3]
  rcases a with a|a <;> rcases b with b|b|b <;> norm_num [flag,a,b]

lemma vetch_round (k x : ℕ) :
    (∑ i ∈ range 3, flag (VetchMarked k (2^k*i+x+1))) = flag (VetchGood k (x+1)) := by
  have t : 2^k%3 ≠ 0 := fun q => (by decide : ¬ (3:ℕ) ∣ 2)
    (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero q : 3 ∣ 2^k))
  simp only [show ∀ i, 2^k*i+x+1=x+1+2^k*i by intro i;omega,VetchMarked,vetch_period]
  by_cases q : VetchGood k (x+1)
  · simpa only [sum_range_succ,sum_range_zero,zero_add,mul_zero,add_zero,mul_one,
      mul_comm (2^k) 2,q,and_true,CommonOrbitPower.flag_yes True.intro] using vetch_three (x+1) (2^k) t
  simp [q,flag]

lemma vetch_trit (k : ℕ) :
    vetchCount (VetchMarked k) (2^k*3) / ((2^k*3:ℕ):ℝ) = vetchShare k/3 := by
  rw [vetchShare,vetch_count,vetch_count,
    ← sum_grid (fun n => flag (VetchMarked k (n+1))) (2^k) 3]
  simp only [vetch_round,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

end CollatzConjecture.Ceiling.MergerHeightThreshold

namespace CollatzConjecture.Ceiling.MergerHeightThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {Q₀ : ℕ → ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

noncomputable def vetchBand (N k : ℕ) :=
  (Icc 1 N).filter fun x => SorrelBand N x ∧ VetchGood k x

lemma vetch_band (N k : ℕ) :
    ((vetchBand N k).card:ℝ) =
      vetchCount (VetchMarked k) N - vetchCount (VetchMarked k) (N/2) := by
  let L := (Icc 1 (N/2)).filter (VetchMarked k)
  let A := (Icc 1 N).filter (VetchMarked k)
  have f : L ⊆ A := filter_subset_filter _ (Icc_subset_Icc_right (by omega))
  have g : vetchBand N k = A \ L := by
    refine Finset.ext fun x => ?_
    constructor
    · intro h
      obtain ⟨p,⟨t,a⟩,q⟩ := mem_filter.mp h
      refine Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨p,a,q⟩,fun w => ?_⟩
      have := (mem_Icc.mp (mem_filter.mp w).1).2
      omega
    intro h
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
    obtain ⟨p,u,v⟩ := mem_filter.mp a
    have d : ¬ x ≤ N/2 := fun l => b (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨(mem_Icc.mp p).1,l⟩,u,v⟩)
    exact mem_filter.mpr ⟨p,⟨by omega,u⟩,v⟩
  rw [g,card_sdiff_of_subset f,Nat.cast_sub (card_le_card f)]
  rfl

lemma vetch_unit (k : ℕ) : 0 ≤ vetchShare k ∧ vetchShare k ≤ 1 := by
  obtain ⟨a,b⟩ := vetch_bounds (VetchGood k) (2^k)
  push_cast at b
  rw [vetchShare]
  exact ⟨by positivity,div_le_one_of_le₀ b (by positivity)⟩

lemma vetch_band_error (N k : ℕ) :
    |((vetchBand N k).card:ℝ)-N*(vetchShare k/6)| ≤ 6*(2:ℝ)^k+1 := by
  have t := vetch_error (vetch_marked k) (by positivity) N
  have q := vetch_error (vetch_marked k) (by positivity) (N/2)
  rw [vetch_trit] at t q
  push_cast at t q
  have a : 2*((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
  have b : (N:ℝ) ≤ 2*((N/2:ℕ):ℝ)+1 := by
    exact_mod_cast (show N ≤ 2*(N/2)+1 by omega)
  obtain ⟨l,r⟩ := vetch_unit k
  rw [vetch_band,abs_le]
  constructor <;> linarith only [(abs_le.mp t).1,(abs_le.mp t).2,(abs_le.mp q).1,
    (abs_le.mp q).2,mul_le_mul_of_nonneg_right a l,mul_le_mul_of_nonneg_right b l,r]

end CollatzConjecture.Ceiling.MergerHeightThreshold

namespace CollatzConjecture.Ceiling.MergerHeightThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {Q₀ : ℕ → ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

open NeighbourSlopeWalk StationaryShell

lemma vetch_word : VetchGood k x ↔
    ∀ i : ℕ, 0 < i → i ≤ k → 3^shortcutOddCount i x < 2^i := by
  have t (i : ℕ) (u : 0 < i) (v : i ≤ k) :
      crestScale k i x < 2*2^k ↔ 3^shortcutOddCount i x < 2^i := by
    have d : 2*2^k = (2*2^(k-i))*(2^i:ℕ) := by
      rw [mul_assoc,← pow_add,Nat.sub_add_cancel v]
    rw [d,crestScale,crestFactor,ite_eq_right u.ne',mul_right_comm,
      Nat.mul_lt_mul_left (by positivity : 0 < 2*2^(k-i))]
  constructor
  · intro p i u v
    exact (t i u v).mp ((le_sup (f:=fun i => crestScale k i x)
      (mem_range.mpr (by omega : i < k+1))).trans_lt p)
  intro g
  obtain ⟨i,u,e⟩ := exists_mem_eq_sup (range (k+1))
    (nonempty_range_iff.mpr (by omega)) (fun i => crestScale k i x)
  rw [VetchGood,crestMax,e]
  rcases Nat.eq_zero_or_pos i with rfl|a
  · simp only [crestScale,crestFactor,ite_true,shortcutOddCount,pow_zero,one_mul,
      Nat.sub_zero]
    have := Nat.two_pow_pos k
    omega
  have b := Nat.le_of_lt_succ (mem_range.mp u)
  exact (t i a b).mpr (g i a b)

lemma vetch_fixed (k : ℕ) :
    Tendsto (fun N => ((vetchBand N k).card:ℝ)/N) atTop (𝓝 (vetchShare k/6)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun N : ℕ => (6*(2:ℝ)^k+1)/N) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop 0] with N u
  have g : 0 < (N:ℝ) := by exact_mod_cast u
  rw [Real.norm_eq_abs,div_sub' g.ne',abs_div,abs_of_pos g]
  exact div_le_div_of_nonneg_right (vetch_band_error N k) g.le

lemma vetch_anti : Antitone vetchShare := by
  intro i j h
  have q : vetchShare j/6 ≤ vetchShare i/6 := by
    refine le_of_tendsto_of_tendsto' (vetch_fixed j) (vetch_fixed i) fun n => ?_
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
    intro x g
    obtain ⟨m,l,r⟩ := mem_filter.mp g
    exact mem_filter.mpr ⟨m,l,vetch_word.mpr fun t a b => vetch_word.mp r t a (b.trans h)⟩
  linarith only [q]

noncomputable def vetchConstant := ⨅ k, vetchShare k

theorem vetch_tends : Tendsto vetchShare atTop (𝓝 vetchConstant) :=
  tendsto_atTop_ciInf vetch_anti ⟨0,fun _ ⟨k,e⟩ => e ▸ (vetch_unit k).1⟩

end CollatzConjecture.Ceiling.MergerHeightThreshold

namespace CollatzConjecture.Ceiling.MergerHeightThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {Q₀ : ℕ → ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

open NeighbourSlopeWalk StationaryShell

lemma vetch_drop (k : ℕ) :
    vetchShare k - vetchShare (k+1) ≤ 6*crestRatio^(k+1) := by
  let m := 2^(k+1)
  let A := (Icc 1 m).filter (VetchGood k)
  let B := (Icc 1 m).filter (VetchGood (k+1))
  have sub : B ⊆ A := by
    intro x g
    obtain ⟨p,h⟩ := mem_filter.mp g
    exact mem_filter.mpr ⟨p,vetch_word.mpr fun i l z =>
      vetch_word.mp h i l (by omega)⟩
  have b : A \ B ⊆ range (2^(k+1)*2) := by
    intro x g
    have := (mem_Icc.mp (mem_filter.mp (Finset.mem_sdiff.mp g).1).1).2
    exact mem_range.mpr (by unfold m at this;have := Nat.two_pow_pos k;omega)
  have f : ∀ x ∈ A \ B, 2^(k+1) ≤ 8*3^shortcutOddCount (k+1) x := by
    intro x g
    obtain ⟨a,c⟩ := Finset.mem_sdiff.mp g
    obtain ⟨p,t⟩ := mem_filter.mp a
    by_contra v
    refine c (mem_filter.mpr ⟨p,vetch_word.mpr fun i l z => ?_⟩)
    rcases le_or_gt i k with r|r
    · exact vetch_word.mp t i l r
    rw [show i=k+1 by omega]
    omega
  have e := crest_moment b f
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)] at e
  have l : (A.card:ℝ) = 2*vetchCount (VetchGood k) (2^k) := by
    change vetchCount _ (2^(k+1)) = _
    rw [pow_succ,vetch_blocks (vetch_period k),Nat.cast_ofNat]
  have z : (B.card:ℝ) = vetchCount (VetchGood (k+1)) (2^(k+1)) := rfl
  rw [l,z,Nat.cast_ofNat] at e
  rw [vetchShare,vetchShare]
  rw [pow_succ (2:ℝ)] at e ⊢
  have u : 0 < (2:ℝ)^k := by positivity
  field_simp
  linarith only [e]

end CollatzConjecture.Ceiling.MergerHeightThreshold

namespace CollatzConjecture.Ceiling.MergerHeightThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {Q₀ : ℕ → ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

lemma vetch_budget (k : ℕ) :
    vetchShare k - 240*crestRatio^k ≤ vetchShare (k+1)-240*crestRatio^(k+1) := by
  have t := vetch_drop k
  rw [pow_succ] at t ⊢
  have b := pow_pos crestRatio_pos k
  unfold crestRatio at *
  linarith only [t,b]

theorem vetch_interval (k : ℕ) :
    vetchShare k - 240*crestRatio^k ≤ vetchConstant ∧ vetchConstant ≤ vetchShare k := by
  have h : Monotone (fun k : ℕ => vetchShare k - 240*crestRatio^k) :=
    monotone_nat_of_le_succ vetch_budget
  have g : Tendsto (fun k => vetchShare k - 240*crestRatio^k) atTop (𝓝 vetchConstant) := by
    simpa only [mul_zero,sub_zero] using vetch_tends.sub (crest_ratio_zero.const_mul (240:ℝ))
  exact ⟨ge_of_tendsto g ((eventually_ge_atTop k).mono (fun _ m => h m)),
    le_of_tendsto vetch_tends ((eventually_ge_atTop k).mono fun _ m => vetch_anti m)⟩

lemma vetch_contains (N k : ℕ) : sorrelBand N (2*k) ⊆ vetchBand N k := by
  intro x g
  obtain ⟨p,d⟩ := mem_filter.mp g
  obtain ⟨q,h⟩ := mem_filter.mp p
  obtain ⟨u,v⟩ := mem_filter.mp q
  exact mem_filter.mpr ⟨u,⟨h,d⟩,vetch_upper (mem_Icc.mp u).1 (fun i l =>
    (v i l).trans (show N ≤ 2*x-1 by omega))⟩

theorem vetch_positive : 0 < vetchConstant := by
  obtain ⟨d,h,q⟩ := sorrel_density
  have b (k : ℕ) : d ≤ vetchShare k/6 := by
    refine ge_of_tendsto (vetch_fixed k) ?_
    filter_upwards [q (2*k),eventually_gt_atTop 0] with N g u
    rw [le_div_iff₀ (by positivity : 0 < (N:ℝ))]
    exact g.trans (Nat.cast_le.mpr (card_le_card (vetch_contains N k)))
  have l := ge_of_tendsto' (vetch_tends.div_const 6) b
  linarith only [l,h]

end CollatzConjecture.Ceiling.MergerHeightThreshold

namespace CollatzConjecture.Ceiling.MergerHeightThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {Q₀ : ℕ → ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

lemma vetch_up {Y₀ : ℕ} (p : ExactRows N (2*k) L Y₀ S) (l : L ≤ t) (u : t*L ≤ N) :
    (cloverSet N t).card ≤ (vetchBand N k).card + S.card := by
  refine le_trans (card_le_card ?_) (card_union_le ..)
  intro x h
  by_cases b : x ∈ S
  · exact mem_union_right _ b
  have a := (mem_filter.mp h).1
  obtain ⟨q,v⟩ := (clover_rises p l u a b).mp h
  exact mem_union_left _ (mem_filter.mpr ⟨a,q,vetch_upper (mem_Icc.mp a).1 v⟩)

lemma vetch_down {Y₀ : ℕ} (p : ExactRows N (2*k) L Y₀ S) (l : L ≤ t) (u : t*L ≤ N)
    (b : 4*(2^(2*k))^2 ≤ N) :
    (vetchBand N (2*k)).card ≤ (cloverSet N t).card + S.card := by
  refine le_trans (card_le_card ?_) (card_union_le ..)
  intro x h
  by_cases d : x ∈ S
  · exact mem_union_right _ d
  obtain ⟨a,q,v⟩ := mem_filter.mp h
  have g : N < 2*x := q.1
  exact mem_union_left _ ((clover_rises p l u a d).mpr
    ⟨q,vetch_lower (by omega) v⟩)

noncomputable def vetchDensity (N t : ℕ) :=
  ((cloverSet N t).card:ℝ)/(N:ℝ)

lemma vetch_around {Y₀ : ℕ} (p : ExactRows N (2*k) L Y₀ S)
    (l : L ≤ t) (u : t*L ≤ N) (b : 4*(2^(2*k))^2 ≤ N) (g : 0 < N)
    (v : (S.card:ℝ) ≤ ε*N) :
    ((vetchBand N (2*k)).card:ℝ)/N - ε ≤ vetchDensity N t ∧
    vetchDensity N t ≤ ((vetchBand N k).card:ℝ)/N + ε := by
  have r : 0 < (N:ℝ) := by positivity
  have c := (Nat.cast_le (α:=ℝ)).mpr (vetch_up p l u)
  have f := (Nat.cast_le (α:=ℝ)).mpr (vetch_down p l u b)
  rw [Nat.cast_add] at c f
  rw [vetchDensity,sub_le_iff_le_add,div_le_iff₀ r,div_le_iff₀ r,
    add_mul,add_mul,div_mul_cancel₀ _ r.ne',div_mul_cancel₀ _ r.ne']
  constructor <;> linarith only [c,f,v]

end CollatzConjecture.Ceiling.MergerHeightThreshold

namespace CollatzConjecture.Ceiling.MergerHeightThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {Q₀ : ℕ → ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

/-- The arithmetic constant fixes the number of votes, independently
of both the threshold clock and the basin density. -/
theorem vetch_density (w : RidgePlan id T₁) :
    Tendsto (fun N => vetchDensity N (T₁ N)) atTop (𝓝 (vetchConstant/6)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  let δ := ε/4
  have d : 0 < δ := by unfold δ;positivity
  obtain ⟨J,Y,g⟩ := simultaneous_heights δ d
  obtain ⟨k,h,z⟩ := ((eventually_ge_atTop J).and
    (Metric.tendsto_nhds.mp (vetch_tends.div_const 6) δ d)).exists
  obtain ⟨L,B,_,t⟩ := g (2*k) (by omega)
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop (4*(2^(2*k))^2),
    eventually_gt_atTop 0,w.grows.eventually (eventually_ge_atTop L),w.thin L,
    Metric.tendsto_nhds.mp (vetch_fixed k) δ d,
    Metric.tendsto_nhds.mp (vetch_fixed (2*k)) δ d] with N u b a m n p q
  obtain ⟨S,_,r,s⟩ := t N u
  have l := vetch_around s m n b a r
  rw [Real.dist_eq] at z p q ⊢
  have v := (vetch_interval (2*k)).2
  rw [abs_lt]
  unfold δ at *
  constructor <;> linarith only [e,v,l.1,l.2,(abs_lt.mp z).2,(abs_lt.mp p).2,
    (abs_lt.mp q).1]

lemma vetch_anchor (w : RidgePlan id T₁) :
    ∀ᶠ N in atTop, ∀ x ∈ Icc 1 N, SorrelBand N x → Inside (2*x) (2*x) 1 →
      x ∈ cloverSet N (T₁ N) := by
  obtain ⟨f,p⟩ := density_list
  have e := half_pos (mul_pos fell_pos (one_pos p))
  obtain ⟨L,u,v⟩ := scale_up 1 e
  filter_upwards [w.thin L,eventually_gt_atTop 0,(larch_visible p).eventually
    (lt_mem_nhds (half_lt_self (mul_pos fell_pos (one_pos p))))] with N k g j x a q h
  rw [larch_mass,lt_div_iff₀ (by positivity : 0 < (N:ℝ))] at j
  have c := v L le_rfl
  change (↑(1:ℕ):ℝ) ≤ _ at c
  rw [Nat.cast_one] at c
  have b : (T₁ N:ℝ) ≤ ((larchSet N N).card:ℝ) := by
    refine le_trans ?_ j.le
    have d := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (T₁ N))
    rw [mul_one,mul_left_comm,← Nat.cast_mul] at d
    exact d.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr k) e.le)
  refine mem_filter.mpr ⟨a,q,Nat.cast_le.mp (b.trans (Nat.cast_le.mpr (card_le_card ?_)))⟩
  intro y m
  obtain ⟨s,t⟩ := larch_mem.mp m
  exact mem_piece.mpr ⟨s,1,(sorrel_home q).mp h,t.mono (sorrel_ok N x x q)⟩

end CollatzConjecture.Ceiling.MergerHeightThreshold

namespace CollatzConjecture.Ceiling.MergerHeightThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {Q₀ : ℕ → ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

/-- No component test. Count single heights m=4 mod 6 in (N,2N]
whose trajectory reaches 1 without first exceeding m. -/
noncomputable def vetchHome (N : ℕ) :=
  (Icc 1 N).filter fun x => SorrelBand N x ∧ Inside (2*x) (2*x) 1

noncomputable def vetchRead (N : ℕ) := 6*((vetchHome N).card:ℝ)/(N:ℝ)

lemma vetch_product (w : RidgePlan id T₁) :
    ∀ᶠ N in atTop, vetchRead N =
      6 * (vetchDensity N (T₁ N) * cloverHome N (T₁ N)) := by
  obtain ⟨c,h,L,_,p⟩ := clover_positive
  filter_upwards [vetch_anchor w,w.grows.eventually (eventually_ge_atTop L),w.thin L,p,
    eventually_gt_atTop 0] with N g u v a b
  have t : 0 < ((cloverSet N (T₁ N)).card:ℝ) :=
    lt_of_lt_of_le (by positivity) (a _ u v)
  have f : vetchHome N = (cloverSet N (T₁ N)).filter fun x => Inside (2*x) (2*x) 1 := by
    refine Finset.ext fun x => ?_
    constructor
    · intro m
      obtain ⟨q,r,s⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨g x q r s,s⟩
    intro m
    obtain ⟨d,k⟩ := mem_filter.mp m
    obtain ⟨q,r,_⟩ := mem_filter.mp d
    exact mem_filter.mpr ⟨q,r,k⟩
  rw [vetchRead,f,vetchDensity,cloverHome]
  field_simp

theorem vetch_read (p : DensityList f) :
    Tendsto vetchRead atTop (𝓝 (vetchConstant * f 1)) := by
  have g := ((vetch_density ridge_sqrt).mul (clover_one ridge_sqrt p)).const_mul (6:ℝ)
  rw [show 6*(vetchConstant/6*f 1) = vetchConstant*f 1 by ring] at g
  exact g.congr' ((vetch_product ridge_sqrt).mono fun _ h => h.symm)

theorem vetch_test : Tendsto vetchRead atTop (𝓝 vetchConstant) ↔
    ∀ n : ℕ, n > 0 → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨f,p⟩ := density_list
  rw [← clover_full p]
  constructor
  · intro h
    exact mul_left_cancel₀ vetch_positive.ne'
      ((tendsto_nhds_unique (vetch_read p) h).trans (mul_one _).symm)
  intro h
  simpa only [h,mul_one] using vetch_read p

/-- It suffices to attain each finite lower endpoint with arbitrarily
small slack on arbitrarily large samples. No uniformity in k is assumed. -/
theorem vetch_criterion :
    (∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∃ N ≥ L,
      vetchShare k - 240*crestRatio^k - ε ≤ vetchRead N) ↔
    ∀ n : ℕ, n > 0 → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨f,p⟩ := density_list
  constructor
  · intro h
    have q (k : ℕ) : vetchShare k - 240*crestRatio^k ≤ vetchConstant * f 1 := by
      by_contra! d
      have e := half_pos (sub_pos.mpr d)
      obtain ⟨B,u⟩ := eventually_atTop.mp
        ((vetch_read p).eventually (gt_mem_nhds (lt_add_of_pos_right _ e)))
      obtain ⟨N,l,v⟩ := h k _ e B
      linarith only [v,u N l]
    have r := le_of_tendsto' (vetch_tends.sub (crest_ratio_zero.const_mul (240:ℝ))) q
    rw [mul_zero,sub_zero] at r
    have a := le_of_tendsto' (p 1) (fun N => prob_le N _)
    apply (clover_full p).mp
    exact le_antisymm a (le_of_mul_le_mul_left (by rwa [mul_one]) vetch_positive)
  intro h k ε e L
  have q := (vetch_test.mpr h).eventually
    (lt_mem_nhds (sub_lt_self vetchConstant e))
  obtain ⟨N,l,v⟩ := ((eventually_ge_atTop L).and q).exists
  exact ⟨N,l,le_trans (by linarith only [(vetch_interval k).1] : vetchShare k - 240*crestRatio^k - ε ≤ vetchConstant-ε) v.le⟩

end CollatzConjecture.Ceiling.MergerHeightThreshold
