import Collatz.Community.Ledger.InverseRecordEquidistribution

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
# Adaptive origin classes after reading both odd count and endpoint

This is the moving-maximum step of n-8dce2e2c66 with exponent 2.
shantung_law gives fixed H,L,Z. For a positive integer k let f(x)
be any integer label read from the odd count and the integer result
at L*k shortcut steps. For each label z choose separately a depth
p(z) with H*(p(z)+1) <= k and a residue s(z) mod 3^p(z). For the
starts with this label between U inclusive and V exclusive, take
the discrepancy of 3^p(z) times the selected count from the full
count. ShantungLaw.adaptive bounds the sum of absolute discrepancies
over an arbitrary finite set of labels by

  2 Z (V + 2^((3L+4)*k)) / k^2.

The selection may depend on the counts themselves. The proof uses
the last maximum of C^i*2^i/3^(odd count) to partition starts into
whole inverse rows, with a separate charge for the right endpoint.
An early maximum already forces a large odd count in the full word.
The digit bound comes from ProgressionErasure through
InverseRecordEquidistribution. The ordinary ceiling and its early
exits are separate from this endpoint statement.
-/

namespace CollatzConjecture.Ceiling.AdaptiveProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LongRecordResidues InverseRecordEquidistribution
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

noncomputable def shantungScale (C : ℝ) (x i : ℕ) :=
  C^i*coutilR i (shortcutOddCount i x)

lemma shantung_pos (c : 0 < C) (x i : ℕ) : 0 < shantungScale C x i :=
  mul_pos (pow_pos c _) (coutil_pos ..)

lemma shantung_add (C : ℝ) (x i j : ℕ) :
    shantungScale C x (i+j) =
    shantungScale C x i * shantungScale C (T^[i] x) j := by
  unfold shantungScale
  rw [shortcutOddCount_add,coutil_add,pow_add,mul_mul_mul_comm]
  rfl

lemma shantung_path (c : 0 < C) :
    CoutilPath C s x ↔ ∀ i ≤ s, shantungScale C x i ≤ shantungScale C x s := by
  unfold CoutilPath shantungScale
  have v : ∀ i ≤ s, C^i*C^(s-i)=C^s := fun i h => by rw [← pow_add,Nat.add_sub_of_le h]
  constructor
  · intro l i h
    have d := mul_le_mul_of_nonneg_left (l i h) (pow_nonneg c.le i)
    rwa [← mul_assoc,v i h] at d
  intro l i h
  apply le_of_mul_le_mul_left _ (pow_pos c i)
  rw [← mul_assoc,v i h]
  exact l i h

/-- Only the endpoint at the record date is needed for the test
of whether that date is the last maximizing date. -/
def ShantungAfter (C : ℝ) (t s y : ℕ) :=
  ∀ j : ℕ, 0 < j → j ≤ t-s → shantungScale C y j < 1

lemma shantung_after (c : 0 < C) :
    ShantungAfter C t s (T^[s] x) ↔
      ∀ i : ℕ, s < i → i ≤ t → shantungScale C x i < shantungScale C x s := by
  constructor
  · intro l i h a
    have d := mul_lt_mul_of_pos_left (l (i-s) (by omega) (by omega)) (shantung_pos c x s)
    rwa [← shantung_add,Nat.add_sub_of_le h.le,mul_one] at d
  intro l j a b
  have d := l (s+j) (by omega) (by omega)
  rw [shantung_add] at d
  exact lt_of_mul_lt_mul_left (by rw [mul_one];exact d) (shantung_pos c x s).le

end CollatzConjecture.Ceiling.AdaptiveProgressionErasure

namespace CollatzConjecture.Ceiling.AdaptiveProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LongRecordResidues InverseRecordEquidistribution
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

structure ShantungLast (C : ℝ) (t x s : ℕ) : Prop where
  date : s ≤ t
  peak : ∀ i ≤ t, shantungScale C x i ≤ shantungScale C x s
  last : ∀ i, s < i → i ≤ t → shantungScale C x i < shantungScale C x s

lemma shantung_exists (C : ℝ) (t x : ℕ) : ∃ s, ShantungLast C t x s := by
  let f := shantungScale C x
  obtain ⟨i,u,v⟩ := exists_max_image (range (t+1)) f ⟨t,mem_range.mpr (by omega)⟩
  let S := (range (t+1)).filter fun s => f i = f s
  obtain ⟨s,a,b⟩ := exists_max_image S id ⟨i,mem_filter.mpr ⟨u,rfl⟩⟩
  obtain ⟨l,d⟩ := mem_filter.mp a
  have g : ∀ j ≤ t, f j ≤ f s :=
    fun j h => (v j (mem_range.mpr (by omega))).trans_eq d
  refine ⟨s,Nat.le_of_lt_succ (mem_range.mp l),g,?_⟩
  intro j e h
  refine lt_of_le_of_ne (g j h) ?_
  intro q
  exact e.not_ge (b j (mem_filter.mpr ⟨mem_range.mpr (by omega),d.trans q.symm⟩))

noncomputable def shantungDate (C : ℝ) (t x : ℕ) :=
  Classical.choose (shantung_exists C t x)

lemma shantung_date (C : ℝ) (t x : ℕ) : ShantungLast C t x (shantungDate C t x) :=
  Classical.choose_spec (shantung_exists C t x)

lemma ShantungLast.unique (h : ShantungLast C t x s) (g : ShantungLast C t x i) : s=i := by
  rcases lt_trichotomy s i with l|l|l
  · exact False.elim ((h.last i l g.date).not_ge (g.peak s h.date))
  · exact l
  exact False.elim ((g.last s l h.date).not_ge (h.peak i g.date))

theorem shantung_iff (c : 0 < C) :
    shantungDate C t x = s ↔ s ≤ t ∧ CoutilPath C s x ∧ ShantungAfter C t s (T^[s] x) := by
  rw [shantung_path c,shantung_after c]
  constructor
  · rintro rfl
    have d := shantung_date C t x
    exact ⟨d.date,fun i h => d.peak i (h.trans d.date),d.last⟩
  rintro ⟨l,h,u⟩
  refine (shantung_date C t x).unique ⟨l,?_,u⟩
  intro i e
  rcases le_or_gt i s with b|b
  · exact h i b
  exact (u i b e).le

end CollatzConjecture.Ceiling.AdaptiveProgressionErasure

namespace CollatzConjecture.Ceiling.AdaptiveProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LongRecordResidues InverseRecordEquidistribution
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

def ShantungRead {α : Type} (t : ℕ) (f : ℕ → α) :=
  ∀ x y, shortcutOddCount t x = shortcutOddCount t y → T^[t] x=T^[t] y → f x=f y

lemma ShantungRead.cell {α : Type} {f : ℕ → α} (g : ShantungRead t f) (l : s ≤ t)
    (a : CoutilAt C s q y x) (b : CoutilAt C s q y z) : f x=f z := by
  apply g
  · have u := a.1.trans b.1.symm
    change shortcutStep^[s] x=shortcutStep^[s] z at u
    rw [← Nat.add_sub_of_le l,shortcutOddCount_add,shortcutOddCount_add,u,a.2.1,b.2.1]
  rw [← Nat.sub_add_cancel l,Function.iterate_add_apply,Function.iterate_add_apply,a.1,b.1]

structure ShantungTest (H k t : ℕ) (P₁ P₂ : ℕ → ℕ) (w : ℕ → ℝ) : Prop where
  length : ∀ x, H*(P₁ x+1) ≤ k
  residue : ∀ x, P₂ x < 3^(P₁ x)
  bounded : ∀ x, |w x| ≤ 1
  digits : ShantungRead t P₁
  choice : ShantungRead t P₂
  weight : ShantungRead t w

noncomputable def shantungBias (P₁ P₂ : ℕ → ℕ) (w : ℕ → ℝ) (x : ℕ) : ℝ :=
  w x * (3^(P₁ x)*flag (x%3^(P₁ x)=P₂ x) - 1)

lemma shantung_trivial (p s x : ℕ) :
    |(3:ℝ)^p*flag (x%3^p=s)-1| ≤ 3^p := by
  have b := one_le_pow₀ (n:=p) (by norm_num : (1:ℝ) ≤ 3)
  unfold flag
  split <;> rw [abs_le] <;> constructor <;> linarith

lemma ShantungTest.point (g : ShantungTest H k t P₁ P₂ w) (a : 0 < H) (x : ℕ) :
    |shantungBias P₁ P₂ w x| ≤ 2^(2*k) := by
  have j := (Nat.le_mul_of_pos_left _ a).trans (g.length x)
  rw [shantungBias,abs_mul]
  exact ((mul_le_of_le_one_left (abs_nonneg _) (g.bounded x)).trans
    (shantung_trivial ..)).trans (ninon_three (by omega))

end CollatzConjecture.Ceiling.AdaptiveProgressionErasure

namespace CollatzConjecture.Ceiling.AdaptiveProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LongRecordResidues InverseRecordEquidistribution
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

lemma shantung_flags (p s : ℕ) (S : Finset ℕ) :
    (∑ x ∈ S, ((3:ℝ)^p*flag (x%3^p=s)-1)) =
    3^p*(ninonSlice p s S).card-(S.card:ℝ) := by
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  have a : (∑ x ∈ S, flag (x%3^p=s)) = ((ninonSlice p s S).card:ℝ) := by
    calc
      _ = ∑ x ∈ S, if x%3^p=s then (1:ℝ) else 0 := by
        refine sum_congr rfl fun x _ => ?_
        unfold flag
        split <;> simp_all
      _ = _ := by simp only [sum_boole,ninonSlice]
  rw [a]

/-- Every readout through t is constant on an inverse row at an
earlier date. Taking the largest allowed discrepancy at each row
therefore incurs no factor for the number of possible readouts. -/
theorem shantung_row (v : TencelVariation C B H)
    (g : ShantungTest H k t P₁ P₂ w) (i : k ≤ s) (l : s ≤ t) (q y : ℕ) :
    |∑ x ∈ coutilCell C s q y, shantungBias P₁ P₂ w x| ≤
      B/((s:ℝ)+1)^4*coutilR s q := by
  have b := v.cost
  have e := coutil_pos s q
  let S := coutilCell C s q y
  rcases S.eq_empty_or_nonempty with j|⟨z,u⟩
  · change |∑ x ∈ S, _| ≤ _
    rw [j,sum_empty,abs_zero];positivity
  have a := coutil_cell.mp u
  have h : (∑ x ∈ S, shantungBias P₁ P₂ w x) =
      w z * (3^(P₁ z)*(ninonSlice (P₁ z) (P₂ z) S).card-(S.card:ℝ)) := by
    rw [← shantung_flags,mul_sum]
    refine sum_congr rfl fun x m => ?_
    have f := coutil_cell.mp m
    rw [shantungBias,g.digits.cell l f a,g.choice.cell l f a,g.weight.cell l f a]
  change |∑ x ∈ S, shantungBias P₁ P₂ w x| ≤ _
  rw [h,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (g.bounded z)).trans
    (v.cell s _ _ q y ((g.length z).trans i) (g.residue z))

lemma ShantungTest.total (g : ShantungTest H k t P₁ P₂ w) (a : 0 < H) (S : Finset ℕ) :
    |∑ x ∈ S, shantungBias P₁ P₂ w x| ≤ S.card*2^(2*k) := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (fun x _ => g.point a x) (s:=S)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

end CollatzConjecture.Ceiling.AdaptiveProgressionErasure

namespace CollatzConjecture.Ceiling.AdaptiveProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LongRecordResidues InverseRecordEquidistribution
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

lemma shantung_rare (v : TiltBlock C α L) (u : shantungDate C (L*k) x < k) :
    TiltRare C L k x := by
  let t := L*k
  let s := shantungDate C t x
  have a : shantungScale C x t ≤ shantungScale C x s := (shantung_date ..).peak t le_rfl
  have b : shantungScale C x s ≤ (2:ℝ)^k :=
    ((mul_le_of_le_one_left (coutil_pos ..).le (pow_le_one₀ v.pos.le v.short.le)).trans
      (coutil_upper s (shortcutOddCount s x))).trans (pow_le_pow_right₀ (by norm_num) u.le)
  have f := a.trans b
  rw [shantungScale,coutilR,← mul_div_assoc,div_le_iff₀ (by positivity),
    mul_comm (C^t),← mul_pow] at f
  exact f

lemma shantung_count (v : TiltBlock C α L) (u : S ⊆ range V)
    (h : ∀ x ∈ S, shantungDate C (L*k) x < k) :
    (S.card:ℝ)*2^(6*k) ≤ V+(2:ℝ)^(L*k) := by
  let d := 2^(L*k)
  have a : 0 < d := by unfold d;positivity
  have e : S ⊆ range (2^(L*k)*(V/d+1)) :=
    u.trans (range_mono (Nat.lt_mul_div_succ V a).le)
  refine (TiltBlock.rare v e (fun x l => shantung_rare v (h x l))).trans ?_
  exact_mod_cast (show d*(V/d+1) ≤ V+d by
    rw [mul_add,mul_one];exact Nat.add_le_add_right (Nat.mul_div_le ..) d)

/-- An early last maximum already forces a large odd count in the
whole word. This avoids a union bound over possible maximizing dates. -/
theorem shantung_early (v : TiltBlock C α L) (b : 0 < k) (a : 0 < H)
    (g : ShantungTest H k (L*k) P₁ P₂ w) (u : S ⊆ range V)
    (h : ∀ x ∈ S, shantungDate C (L*k) x < k) :
    |∑ x ∈ S, shantungBias P₁ P₂ w x| ≤ (V+(2:ℝ)^(L*k))/(k:ℝ)^2 := by
  refine (g.total a S).trans ?_
  rw [le_div_iff₀ (by positivity)]
  have l : (k:ℝ)^2 ≤ 2^(4*k) := by
    have d : (1:ℝ) ≤ k := by exact_mod_cast b
    exact (pow_le_pow_right₀ d (by decide : 2 ≤ 4)).trans (ninon_four k)
  refine (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (S.card:ℝ)*2^(2*k))).trans ?_
  rw [mul_assoc,← pow_add,show 2*k+4*k=6*k by omega]
  exact shantung_count v u h

end CollatzConjecture.Ceiling.AdaptiveProgressionErasure

namespace CollatzConjecture.Ceiling.AdaptiveProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LongRecordResidues InverseRecordEquidistribution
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

noncomputable def shantungRow (C : ℝ) (t V s q : ℕ) :=
  ((range V).filter fun x => shantungDate C t x=s).filter fun x => shortcutOddCount s x=q

noncomputable def shantungFull (C : ℝ) (t V s q : ℕ) :=
  (shantungRow C t V s q).filter fun x => coutilR s q*(T^[s] x:ℝ)<V

lemma shantung_member (v : TiltSlope C) (l : s ≤ t) :
    x ∈ shantungFull C t V s q ↔ CoutilAt C s q (T^[s] x) x ∧
      ShantungAfter C t s (T^[s] x) ∧ coutilR s q*(T^[s] x:ℝ)<V := by
  constructor
  · intro j
    obtain ⟨k,b⟩ := mem_filter.mp j
    obtain ⟨u,e⟩ := mem_filter.mp k
    obtain ⟨_,r,h⟩ := (shantung_iff v.pos).mp (mem_filter.mp u).2
    exact ⟨⟨rfl,e,r⟩,h,b⟩
  rintro ⟨a,h,b⟩
  have d : x < V := by exact_mod_cast (orlon_span a v).1.trans_lt b
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr d,
    (shantung_iff v.pos).mpr ⟨l,a.2.2,h⟩⟩,a.2.1⟩,b⟩

lemma shantung_fiber (v : TiltSlope C) (l : s ≤ t) (V q y : ℕ) :
    (shantungFull C t V s q).filter (fun x => T^[s] x=y) =
      if ShantungAfter C t s y ∧ coutilR s q*(y:ℝ)<V then coutilCell C s q y else ∅ := by
  ext x
  rw [mem_filter,shantung_member v l]
  split
  · rename_i h
    rw [coutil_cell]
    constructor
    · rintro ⟨⟨a,_⟩,rfl⟩
      exact a
    intro a
    rw [a.1]
    exact ⟨⟨a,h⟩,rfl⟩
  rename_i h
  simp only [notMem_empty,iff_false]
  rintro ⟨⟨_,a⟩,rfl⟩
  exact h a

end CollatzConjecture.Ceiling.AdaptiveProgressionErasure

namespace CollatzConjecture.Ceiling.AdaptiveProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LongRecordResidues InverseRecordEquidistribution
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

lemma shantung_full_cost (c : TiltSlope C) (v : TencelVariation C B H)
    (g : ShantungTest H k t P₁ P₂ w) (i : k ≤ s) (l : s ≤ t) (V q : ℕ) :
    |∑ x ∈ shantungFull C t V s q, shantungBias P₁ P₂ w x| ≤
      B/((s:ℝ)+1)^4*((V:ℝ)+2^t) := by
  let R := coutilR s q
  let W := range ⌈V/R⌉₊
  have b := v.cost
  have r : 0 < R := coutil_pos ..
  have u : ∀ x ∈ shantungFull C t V s q, T^[s] x ∈ W := by
    intro x h
    have d := ((shantung_member c l).mp h).2.2
    exact mem_range.mpr (Nat.lt_ceil.mpr ((lt_div_iff₀ r).mpr (by rw [mul_comm];exact d)))
  have o : ∀ y ∈ W, |∑ x ∈ (shantungFull C t V s q).filter (fun x => T^[s] x=y),
      shantungBias P₁ P₂ w x| ≤ B/((s:ℝ)+1)^4*R := by
    intro y _
    rw [shantung_fiber c l]
    split
    · exact shantung_row v g i l q y
    rw [sum_empty,abs_zero]
    positivity
  rw [← sum_fiberwise_of_maps_to (g:=T^[s]) u]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum o).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have f : (W.card:ℝ) ≤ V/R+1 := by
    rw [show W=range ⌈V/R⌉₊ from rfl,card_range]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have e : R ≤ (2:ℝ)^t :=
    (coutil_upper s q).trans (pow_le_pow_right₀ (by norm_num) l)
  refine (mul_le_mul_of_nonneg_right f r.le).trans ?_
  rw [add_mul,div_mul_cancel₀ _ r.ne',one_mul]
  exact add_le_add_right e _

end CollatzConjecture.Ceiling.AdaptiveProgressionErasure

namespace CollatzConjecture.Ceiling.AdaptiveProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LongRecordResidues InverseRecordEquidistribution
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

noncomputable def shantungEdge (C : ℝ) (t V s q : ℕ) :=
  (shantungRow C t V s q).filter fun x => ¬ coutilR s q*(T^[s] x:ℝ)<V

lemma shantung_edge (c : TiltSlope C) (l : s ≤ t) (V q : ℕ) :
    ((shantungEdge C t V s q).card:ℝ) ≤ 1/(1-C)*2^t := by
  let S := shantungEdge C t V s q
  let Z := 1/(1-C)*2^t
  have p := sub_pos.mpr c.short
  have a : ∀ x ∈ S, x < V ∧ (V:ℝ) ≤ x+Z := by
    intro x h
    obtain ⟨v,u⟩ := mem_filter.mp h
    obtain ⟨d,f⟩ := mem_filter.mp v
    obtain ⟨i,j⟩ := mem_filter.mp d
    have e : CoutilAt C s q (T^[s] x) x := ⟨rfl,f,((shantung_iff c.pos).mp j).2.1⟩
    have m : coutilR s q ≤ (2:ℝ)^t :=
      (coutil_upper s q).trans (pow_le_pow_right₀ (by norm_num) l)
    exact ⟨mem_range.mp i,((le_of_not_gt u).trans (orlon_span e c).2).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left m (by positivity)) _)⟩
  have v : S.card ≤ (Icc 1 ⌊Z⌋₊).card := by
    refine card_le_card_of_injOn (fun x => V-x) ?_ ?_
    · intro x h
      obtain ⟨b,e⟩ := a x h
      refine mem_Icc.mpr ⟨show 1 ≤ V-x by omega,Nat.le_floor ?_⟩
      rw [Nat.cast_sub b.le]
      linarith
    intro x b y d h
    have e := (a _ b).1
    have f := (a _ d).1
    change V-x=V-y at h
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at v
  exact (Nat.cast_le.mpr v).trans (Nat.floor_le (by unfold Z;positivity))

theorem shantung_band (c : TiltSlope C) (v : TencelVariation C B H)
    (g : ShantungTest H k t P₁ P₂ w) (i : k ≤ s) (l : s ≤ t) (V q : ℕ) :
    |∑ x ∈ shantungRow C t V s q, shantungBias P₁ P₂ w x| ≤
      B/((s:ℝ)+1)^4*((V:ℝ)+2^t) + 1/(1-C)*2^t*2^(2*k) := by
  let P := fun x => coutilR s q*(T^[s] x:ℝ)<V
  rw [← sum_filter_add_sum_filter_not _ P]
  exact (abs_add_le ..).trans (add_le_add (shantung_full_cost c v g i l V q)
    ((g.total v.scale _).trans (mul_le_mul_of_nonneg_right (shantung_edge c l V q)
      (by positivity))))

end CollatzConjecture.Ceiling.AdaptiveProgressionErasure

namespace CollatzConjecture.Ceiling.AdaptiveProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LongRecordResidues InverseRecordEquidistribution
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

lemma shantung_layer (c : TiltSlope C) (v : TencelVariation C B H)
    (g : ShantungTest H k t P₁ P₂ w) (i : k ≤ s) (l : s ≤ t) (V : ℕ) :
    |∑ x ∈ (range V).filter (fun x => shantungDate C t x=s), shantungBias P₁ P₂ w x| ≤
      B*((V:ℝ)+2^t)*(1/((s:ℝ)+1)^3) + ((t:ℝ)+1)*(1/(1-C)*2^t*2^(2*k)) := by
  let S := (range V).filter fun x => shantungDate C t x=s
  have a : ∀ x ∈ S, shortcutOddCount s x ∈ range (s+1) :=
    fun x _ => mem_range.mpr (Nat.lt_succ_of_le (shortcutOddCount_le ..))
  rw [← sum_fiberwise_of_maps_to (g:=shortcutOddCount s) a]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (s:=range (s+1)) (fun q _ => shantung_band c v g i l V q)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,mul_add]
  have z := sub_pos.mpr c.short
  exact add_le_add (by apply le_of_eq;field_simp)
    (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))

lemma shantung_sum (d : 0 < k) (t : ℕ) :
    (∑ s ∈ Ico k (t+1), 1/((s:ℝ)+1)^3) ≤ 1/(k:ℝ)^2 := by
  rw [sum_Ico_eq_sum_range]
  exact tilt_tail d _

end CollatzConjecture.Ceiling.AdaptiveProgressionErasure

namespace CollatzConjecture.Ceiling.AdaptiveProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LongRecordResidues InverseRecordEquidistribution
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

lemma shantung_late (c : TiltSlope C) (v : TencelVariation C B H)
    (g : ShantungTest H k t P₁ P₂ w) (d : 0 < k) (V : ℕ) :
    |∑ x ∈ (range V).filter (fun x => ¬shantungDate C t x<k), shantungBias P₁ P₂ w x| ≤
      B*((V:ℝ)+2^t)*(1/(k:ℝ)^2) + ((t:ℝ)+1)^2*(1/(1-C)*2^t*2^(2*k)) := by
  let S := (range V).filter fun x => ¬shantungDate C t x<k
  have b := v.cost
  have z := sub_pos.mpr c.short
  have a : ∀ x ∈ S, shantungDate C t x ∈ Ico k (t+1) :=
    fun x m => mem_Ico.mpr ⟨le_of_not_gt (mem_filter.mp m).2,
      Nat.lt_succ_of_le (shantung_date ..).date⟩
  have e : ∀ s ∈ Ico k (t+1), |∑ x ∈ S.filter (fun x => shantungDate C t x=s),
          shantungBias P₁ P₂ w x| ≤
      B*((V:ℝ)+2^t)*(1/((s:ℝ)+1)^3) + ((t:ℝ)+1)*(1/(1-C)*2^t*2^(2*k)) := by
    intro s m
    obtain ⟨i,l⟩ := mem_Ico.mp m
    have r : S.filter (fun x => shantungDate C t x=s) =
        (range V).filter (fun x => shantungDate C t x=s) := by
      ext x
      simp only [S,mem_filter,mem_range]
      omega
    rw [r]
    exact shantung_layer c v g i (by omega) V
  rw [← sum_fiberwise_of_maps_to (g:=shantungDate C t) a]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum e).trans ?_)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Ico,sq ((t:ℝ)+1),
    mul_assoc ((t:ℝ)+1) ((t:ℝ)+1)]
  have r : ((t+1-k:ℕ):ℝ) ≤ t+1 := by exact_mod_cast (Nat.sub_le (t+1) k)
  exact add_le_add (mul_le_mul_of_nonneg_left (shantung_sum d t) (by positivity))
    (mul_le_mul_of_nonneg_right r (by positivity))

end CollatzConjecture.Ceiling.AdaptiveProgressionErasure

namespace CollatzConjecture.Ceiling.AdaptiveProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LongRecordResidues InverseRecordEquidistribution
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

lemma shantung_absorb (c : C < 1) (b : 0 < k) (t : ℕ) :
    ((t:ℝ)+1)^2*(1/(1-C)*2^t*2^(2*k)) ≤
      (1/(1-C)) * 2^(3*t+4*k)/(k:ℝ)^2 := by
  have p := sub_pos.mpr c
  have a : (t:ℝ)+1 ≤ 2^t := by exact_mod_cast (show t+1 ≤ 2^t from Nat.lt_two_pow_self)
  have f : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((2:ℝ)^t)^2*(1/(1-C)*2^t*2^(2*k))*(2^k)^2 := by gcongr
    _ = _ := by
      rw [show 3*t+4*k=t*2+t+2*k+k*2 by omega,pow_add _ _ (k*2),pow_add _ _ (2*k),
        pow_add _ _ t,pow_mul _ t 2,pow_mul _ k 2]
      ring

lemma shantung_price (b : 0 < k) (c : C < 1) (z : 0 < B) (t V : ℕ) :
    (V+(2:ℝ)^t)/(k:ℝ)^2 +
      (B*((V:ℝ)+2^t)*(1/(k:ℝ)^2) + ((t:ℝ)+1)^2*(1/(1-C)*2^t*2^(2*k))) ≤
        (1+B+1/(1-C))*(V+2^(3*t+4*k))/(k:ℝ)^2 := by
  have r := sub_pos.mpr c
  have v := shantung_absorb c b t
  refine (add_le_add_right (add_le_add_right v _) _).trans ?_
  have u : (2:ℝ)^t ≤ 2^(3*t+4*k) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ = ((1+B)*(V+2^t)+1/(1-C)*2^(3*t+4*k))/(k:ℝ)^2 := by ring
    _ ≤ ((1+B)*(V+2^(3*t+4*k))+1/(1-C)*(V+2^(3*t+4*k)))/(k:ℝ)^2 := by
      gcongr
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    _ = _ := by ring

end CollatzConjecture.Ceiling.AdaptiveProgressionErasure

namespace CollatzConjecture.Ceiling.AdaptiveProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LongRecordResidues InverseRecordEquidistribution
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

structure ShantungLaw (H L : ℕ) (Z : ℝ) : Prop where
  scale : 0 < H
  block : 0 < L
  cost : 0 < Z
  erase : ∀ (k V : ℕ) (P₁ P₂ : ℕ → ℕ) (w : ℕ → ℝ),
    0 < k → ShantungTest H k (L*k) P₁ P₂ w →
    |∑ x ∈ range V, shantungBias P₁ P₂ w x| ≤ Z*(V+2^((3*L+4)*k))/(k:ℝ)^2

/-- The selected trit class, its depth and a bounded signed test may
all depend on the complete terminal pair of odd count and value. -/
theorem shantung_law : ∃ H L Z, ShantungLaw H L Z := by
  let C := (9:ℝ)/10
  have c : TiltSlope C := by
    refine tilt_slope ?_ (by unfold C;norm_num)
    unfold C
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  obtain ⟨B,H,v⟩ := tencel_equity c
  obtain ⟨α,p⟩ := TiltSlope.moment c
  obtain ⟨L,u⟩ := TiltMoment.block p
  have b := v.cost
  have a := sub_pos.mpr c.short
  refine ⟨H,L,1+B+1/(1-C),v.scale,u.length,by positivity,?_⟩
  intro k V P₁ P₂ w l g
  let P := fun x => shantungDate C (L*k) x<k
  rw [← sum_filter_add_sum_filter_not _ P,add_mul (3*L) 4,mul_assoc 3 L]
  exact (abs_add_le ..).trans ((add_le_add
    (shantung_early u l v.scale g (filter_subset ..) (fun _ x => (mem_filter.mp x).2))
    (shantung_late c v g l V)).trans (shantung_price l c.short b _ _))

theorem ShantungLaw.interval (a : ShantungLaw H L Z) (l : 0 < k)
    (v : U ≤ V) (g : ShantungTest H k (L*k) P₁ P₂ w) :
    |∑ x ∈ Ico U V, shantungBias P₁ P₂ w x| ≤
      2*Z*(V+2^((3*L+4)*k))/(k:ℝ)^2 := by
  have b := a.cost
  have e := sum_range_add_sum_Ico (shantungBias P₁ P₂ w) v
  rw [eq_sub_of_add_eq' e]
  have z := (a.erase k U _ _ _ l g).trans (show _ ≤ Z*(V+2^((3*L+4)*k))/(k:ℝ)^2 by gcongr)
  exact (abs_sub ..).trans ((add_le_add (a.erase _ _ _ _ _ l g) z).trans_eq (by ring))

end CollatzConjecture.Ceiling.AdaptiveProgressionErasure

namespace CollatzConjecture.Ceiling.AdaptiveProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LongRecordResidues InverseRecordEquidistribution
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

lemma ShantungRead.comp {α β : Type} {h : ℕ → α} (d : ShantungRead t h) (g : α → β) :
    ShantungRead t (fun x => g (h x)) := by
  intro x y a b
  exact congrArg g (d x y a b)

noncomputable def shantungDifference (S : Finset ℕ) (p s : ℕ) : ℝ :=
  3^p*(ninonSlice p s S).card-(S.card:ℝ)

lemma shantung_groups (S G : Finset ℕ) (P₁ P₂ f : ℕ → ℕ) :
    ∃ w : ℕ → ℝ, (∀ z, |w z| ≤ 1) ∧
      (∑ z ∈ G, |shantungDifference (S.filter fun x => f x=z) (P₁ z) (P₂ z)|) =
      ∑ x ∈ S, shantungBias (fun j => P₁ (f j)) (fun j => P₂ (f j)) (fun j => w (f j)) x := by
  let d := fun z => shantungDifference (S.filter fun x => f x=z) (P₁ z) (P₂ z)
  let w := fun z => if z ∈ G then if 0 ≤ d z then (1:ℝ) else -1 else 0
  refine ⟨w,fun z => by unfold w;split_ifs <;> norm_num,?_⟩
  let A := G ∪ S.image f
  have b : ∀ x ∈ S, f x ∈ A := fun x e => mem_union_right _ (mem_image_of_mem f e)
  have e : (∑ z ∈ G, |d z|) = ∑ z ∈ A, w z*d z := by
    refine (sum_congr rfl (g:=fun z => w z*d z) ?_).trans
      (sum_subset (subset_union_left (s₂:=S.image f)) ?_)
    · intro z m
      rw [show w z = _ from ite_eq_left m]
      split
      · next h => rw [abs_of_nonneg h,one_mul]
      next h => rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
    intro z _ h
    simp [w,h]
  rw [← sum_fiberwise_of_maps_to (g:=f) b]
  refine e.trans (sum_congr rfl ?_)
  intro z _
  unfold d shantungDifference
  rw [← shantung_flags,mul_sum]
  refine sum_congr rfl fun x h => ?_
  rw [shantungBias,(mem_filter.mp h).2]

end CollatzConjecture.Ceiling.AdaptiveProgressionErasure

namespace CollatzConjecture.Ceiling.AdaptiveProgressionErasure
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance InverseTiltPotential LongRecordResidues InverseRecordEquidistribution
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

/-- The factor 3^p rescales each selected class. Each label can choose
its own class and its own depth, even after seeing the counts. -/
theorem ShantungLaw.adaptive {f : ℕ → ℕ} (a : ShantungLaw H L Z)
    (l : 0 < k) (v : U ≤ V) (b : ShantungRead (L*k) f)
    (e : ∀ z, H*(P₁ z+1) ≤ k) (d : ∀ z, P₂ z < 3^(P₁ z)) (G : Finset ℕ) :
    (∑ z ∈ G, |shantungDifference ((Ico U V).filter fun x => f x=z) (P₁ z) (P₂ z)|) ≤
      2*Z*(V+2^((3*L+4)*k))/(k:ℝ)^2 := by
  obtain ⟨w,h,r⟩ := shantung_groups (Ico U V) G P₁ P₂ f
  rw [r]
  exact (le_abs_self _).trans (a.interval l v
    ⟨fun x => e (f x),fun x => d (f x),fun x => h (f x),b.comp P₁,b.comp P₂,b.comp w⟩)

end CollatzConjecture.Ceiling.AdaptiveProgressionErasure
