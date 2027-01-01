import Collatz.Community.Ledger.TiltedBranchBalance
import Collatz.Community.Ledger.ProgressionErasure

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
# Origin classes for records of logarithmic or longer duration

Uses the project's shortcut track erasure together with the inverse
row method in TiltedRecordUpper and TiltedBranchBalance. Fix C with
sqrt(3)/2 < C < 1. In a row at date t, odd count q and endpoint y
use R = 2^t/3^q and F = coutilCell C t q y.

* ninon_rows. For each p with H*(p+1) <= t and s < 3^p,
  3^p * #{x in F : x = s mod 3^p} <= #F + B R/(t+1)^4.
  The constants are independent of p and s. In particular the
  factor 3^p also divides the additive error in the count.
* ninon_charge. Sum the priced rows up to a common scale with
  the inverse potential. No restriction on the terminal date.
* ninon_bound. If also 1/2 <= C^150, and y >= 2/(1-C), the number
  of origins x <= N in one prescribed class supporting any such
  path to y of length at least H*(p+1) is O(N/(3^p y)).

These counts allow arbitrary intermediate heights. The fixed-ceiling
problem needs a further estimate on excursions.
-/

namespace CollatzConjecture.Ceiling.LongRecordResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure TiltedRecordUpper TiltedBranchBalance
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

def ninonSlice (p s : ℕ) (S : Finset ℕ) := S.filter fun x => x % (3^p) = s

def ninonBlock (p L r a U : ℕ) :=
  Ico (3^p*2^(L*r)*a) (3^p*2^(L*r)*(a+U))

lemma ninon_lift (p s : ℕ) (r a U : ℕ) (g : ℕ → ℕ → Prop) :
    ((ninonSlice p s ((ninonBlock p 1 r a U).filter fun x =>
      g (shortcutOddCount r x) (shortcutStep^[r] x))).card:ℝ) ≤
      trackSum r p s a U (fun j z => flag (g j z)) := by
  simp only [trackSum,flag,sum_boole]
  apply Nat.cast_le.mpr
  have b : 0 < (3:ℕ)^p := by positivity
  refine card_le_card_of_injOn (fun x => x/3^p) ?_ ?_
  · intro x l
    obtain ⟨m,e⟩ := mem_filter.mp l
    obtain ⟨w,h⟩ := mem_filter.mp m
    obtain ⟨i,j⟩ := mem_Ico.mp w
    rw [one_mul,mul_assoc,mul_comm (3^p)] at i j
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le b).mpr i,
      (Nat.div_lt_iff_lt_mul b).mpr j⟩,?_⟩
    have d : 3^p*(x/3^p)+s=x := by rw [← e,Nat.div_add_mod]
    simp only [d,h]
  intro x l y k e
  have a₁ := (mem_filter.mp l).2
  have a₂ := (mem_filter.mp k).2
  change x/3^p=y/3^p at e
  exact calc
    x = 3^p*(x/3^p)+s := by rw [← a₁,Nat.div_add_mod]
    _ = y := by rw [e,← a₂,Nat.div_add_mod]

def NinonErase (D : ℕ) (B : ℝ) :=
  ∀ r p s a U : ℕ, 0 < r → D*p ≤ r → s < 3^p → 0 < U →
  ∀ g : ℕ → ℕ → Prop,
  let S := (ninonBlock p 1 r a U).filter fun x =>
    g (shortcutOddCount r x) (shortcutStep^[r] x)
  3^p*((ninonSlice p s S).card:ℝ) ≤ S.card +
    B/(r:ℝ)^4*(3^p*2^r*U) + 12*3^p*2^r

lemma ninon_erase : ∃ (D : ℕ) (B : ℝ), 0 < D ∧ 0 < B ∧ NinonErase D B := by
  obtain ⟨D,B,d,b,v⟩ := track_erase 4
  refine ⟨D,B,d,b,?_⟩
  intro r p s a U n h u l g S
  let F := fun j y => flag (g j y)
  have f := v r p s a U 1 n h l le_rfl (by simpa only [one_mul] using u.le) F
    (by intro j y;unfold F flag;split <;> norm_num)
  have z : trackFull r p a U F = S.card := by
    simp only [trackFull,F,flag,sum_boole,S,ninonBlock,one_mul,mul_assoc]
  rw [z] at f
  have a₁ : ((ninonSlice p s S).card:ℝ) ≤ trackSum r p s a U F := ninon_lift p s r a U g
  have e := (abs_le.mp f).2
  norm_num only [Nat.cast_one] at e
  have w := a₁.trans (sub_le_iff_le_add.mp e)
  refine (mul_le_mul_of_nonneg_left w (show (0:ℝ) ≤ 3^p by positivity)).trans_eq ?_
  rw [mul_add,mul_div_cancel₀ _ (by positivity)]
  ring

end CollatzConjecture.Ceiling.LongRecordResidues

namespace CollatzConjecture.Ceiling.LongRecordResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure TiltedRecordUpper TiltedBranchBalance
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

lemma ninon_shift (p L r a x : ℕ) :
    shortcutOddCount (L*r) (x+3^p*2^(L*r)*a) = shortcutOddCount (L*r) x := by
  rw [← shortcutOddCount_mod_pow (L*r) (x+_),mul_comm (3^p), mul_assoc,
    Nat.add_mul_mod_self_left,shortcutOddCount_mod_pow]

lemma TiltBlock.ninon (g : TiltBlock C α L) (p r a U : ℕ) :
    (((ninonBlock p L r a U).filter (TiltRare C L r)).card:ℝ) * 2^(6*r) ≤
    3^p*2^(L*r)*(U:ℝ) := by
  let H₁ := 3^p*2^(L*r)*a
  let G := ((range (2^(L*r)*(3^p*U))).filter (TiltRare C L r))
  have b : ((ninonBlock p L r a U).filter (TiltRare C L r)).card ≤ G.card := by
    refine card_le_card_of_injOn (fun x => x-H₁) ?_ ?_
    · intro x h₃
      obtain ⟨l,h⟩ := mem_filter.mp h₃
      obtain ⟨u,v⟩ := mem_Ico.mp l
      rw [mul_add] at v
      refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
      · rw [show 2^(L*r)*(3^p*U)=3^p*2^(L*r)*U by ring]
        change x - 3^p*2^(L*r)*a < 3^p*2^(L*r)*U
        omega
      change TiltRare C L r (x-H₁)
      unfold TiltRare
      rw [← ninon_shift p L r a, Nat.sub_add_cancel u]
      exact h
    intro x p y q e
    have h := (mem_Ico.mp (mem_filter.mp p).1).1
    have l := (mem_Ico.mp (mem_filter.mp q).1).1
    change x-H₁ = y-H₁ at e
    unfold H₁ at e
    omega
  have c := g.rare (r:=r) (show G ⊆ range (2^(L*r)*(3^p*U)) from filter_subset ..)
    (fun _ m => (mem_filter.mp m).2)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr b) (by positivity)).trans (c.trans_eq ?_)
  push_cast
  ring

end CollatzConjecture.Ceiling.LongRecordResidues

namespace CollatzConjecture.Ceiling.LongRecordResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure TiltedRecordUpper TiltedBranchBalance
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

lemma ninon_align (h : 0 < L) (p r a U : ℕ) :
    ninonBlock p L r a U = ninonBlock p 1 r (2^(L*r-r)*a) (2^(L*r-r)*U) := by
  unfold ninonBlock
  have f : (2:ℕ)^(L*r)=2^r*2^(L*r-r) := by
    rw [← pow_add,Nat.add_sub_of_le (orlon_length h r)]
  rw [← mul_add,one_mul,f]
  simp only [mul_assoc]

lemma NinonErase.block (v : NinonErase D B) (k : 0 < r)
    (e : D*p ≤ r) (u : s < 3^p) (l : 0 < U)
    (h : 0 < L) (a t q y : ℕ) (C : ℝ) :
    let S := (ninonBlock p L r a U).filter (CoutilLite C t q r y)
    3^p*((ninonSlice p s S).card:ℝ) ≤ S.card +
      B/(r:ℝ)^4*(3^p*2^(L*r)*U) + 12*3^p*2^r := by
  intro S
  have b := v r p s (2^(L*r-r)*a) (2^(L*r-r)*U) k e u (by positivity) (CoutilRead C t q r y)
  dsimp only at b
  rw [← ninon_align h] at b
  refine b.trans_eq ?_
  push_cast
  change ((S.card:ℝ)+_+_)=_
  have f : (2:ℝ)^(L*r) = 2^(L*r-r)*2^r := by
    rw [← pow_add,Nat.sub_add_cancel (orlon_length h r)]
  rw [f]
  ring

lemma ninon_mask (g : TiltBlock C α L) (h : L*r ≤ t) (v : NinonErase D B)
    (k : 0 < r) (j : D*p ≤ r) (u : s < 3^p) (l : 0 < U)
    (z : coutilCell C t q y ⊆ ninonBlock p L r a U) :
    let F := coutilCell C t q y
    3^p*((ninonSlice p s F).card:ℝ) ≤ F.card +
      (1/2^(6*r)+ B/(r:ℝ)^4)*(3^p*2^(L*r)*U) + 12*3^p*2^r := by
  intro F
  let S := (ninonBlock p L r a U).filter (CoutilLite C t q r y)
  let A := (ninonBlock p L r a U).filter (TiltRare C L r)
  have f : F ⊆ S := by
    intro x m
    exact mem_filter.mpr ⟨z m,(coutil_cell.mp m).lite ((orlon_length g.length r).trans h)⟩
  have d : S ⊆ F ∪ A := by
    intro x m
    obtain ⟨i,b⟩ := mem_filter.mp m
    by_cases w : TiltRare C L r x
    · exact mem_union_right _ (mem_filter.mpr ⟨i,w⟩)
    exact mem_union_left _ (coutil_cell.mpr (orlon_full b g.toTiltMoment.toTiltSlope g.length h w))
  have m : (S.card:ℝ) ≤ F.card+(A.card:ℝ) :=
    by exact_mod_cast (card_le_card d).trans (card_union_le ..)
  have b : (A.card:ℝ) ≤ 1/2^(6*r)*(3^p*2^(L*r)*U:ℝ) := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact TiltBlock.ninon g p r a U
  have o : ((ninonSlice p s F).card:ℝ) ≤ (ninonSlice p s S).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ f))
  have i₁ := v.block k j u l g.length a t q y C
  have i₂ := (mul_le_mul_of_nonneg_left o (show (0:ℝ) ≤ 3^p by positivity)).trans i₁
  linarith only [i₂,m,b]

end CollatzConjecture.Ceiling.LongRecordResidues

namespace CollatzConjecture.Ceiling.LongRecordResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure TiltedRecordUpper TiltedBranchBalance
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

lemma ninon_three (h : p ≤ r) : (3:ℝ)^p ≤ 2^(2*r) := by
  rw [pow_mul]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) h).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

lemma ninon_four (r : ℕ) : (r:ℝ)^4 ≤ 2^(4*r) := by
  rw [Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le) _

lemma ninon_rate (g : TiltBlock C α L) (h : L*r ≤ t) (v : NinonErase D B)
    (d : 0 < D) (b : 0 < B) (k : 0 < r) (j : D*p ≤ r) (f : s < 3^p)
    (y : ℕ) (u : (2:ℝ)^((L+7)*r) ≤ coutilR t q) :
    let F := coutilCell C t q y
    3^p*((ninonSlice p s F).card:ℝ) ≤ F.card +
      ((1+B)*(1/(1-C)+2)+12)/(r:ℝ)^4*coutilR t q := by
  intro F
  have e := sub_pos.mpr g.short
  have w := coutil_pos t q
  have a₁ := ninon_three ((Nat.le_mul_of_pos_left p d).trans j)
  obtain ⟨a,U,l,z,m⟩ := coutil_box F (coutilR t q*y) (1/(1-C)*coutilR t q)
    (show 0<3^p*2^(L*r) by positivity) (by positivity)
      (fun _ x => orlon_span (coutil_cell.mp x) g.toTiltMoment.toTiltSlope)
  push_cast at m
  have t₀ : (3:ℝ)^p*2^(L*r) ≤ coutilR t q := by
    refine (mul_le_mul_of_nonneg_right a₁ (by positivity : (0:ℝ) ≤ 2^(L*r))).trans ?_
    rw [← pow_add]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by rw [add_mul];omega : 2*r+L*r ≤ (L+7)*r)).trans u
  have a₀ : (3:ℝ)^p*2^(L*r)*U ≤ (1/(1-C)+2)*coutilR t q := by
    linarith only [m,t₀]
  have z₁ := ninon_four r
  have f₁ : (r:ℝ)^4 ≤ 2^(6*r) :=
    z₁.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have a₂ : 12*(3:ℝ)^p*2^r ≤ 12/(r:ℝ)^4*coutilR t q := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    calc
      _ ≤ 12*2^(2*r)*2^r*(2:ℝ)^(4*r) := by gcongr
      _ = 12*(2:ℝ)^(7*r) := by rw [mul_assoc,mul_assoc,← pow_add,← pow_add];
                                congr 2;omega
      _ ≤ _ := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ (by norm_num)
        (by rw [add_mul];omega : 7*r ≤ (L+7)*r)).trans u) (by norm_num)
  have f₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by positivity) f₁
  have a₃ := mul_le_mul (add_le_add_left f₂ (B/(r:ℝ)^4)) a₀ (by positivity) (by positivity)
  have v₁ := ninon_mask g h v k j f l z
  exact v₁.trans ((add_le_add (add_le_add_right a₃ _) a₂).trans_eq (by ring))

end CollatzConjecture.Ceiling.LongRecordResidues

namespace CollatzConjecture.Ceiling.LongRecordResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure TiltedRecordUpper TiltedBranchBalance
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

structure NinonRows (C B : ℝ) (H : ℕ) : Prop where
  scale : 0 < H
  cost : 0 < B
  erase : ∀ t p s q y : ℕ, H*(p+1) ≤ t → s < 3^p →
    let F := coutilCell C t q y
    3^p*((ninonSlice p s F).card:ℝ) ≤ F.card + B/((t:ℝ)+1)^4*coutilR t q

/-- Uniform in the target, odd count, and up to a linear number of
prescribed trits at the origin. The error is inside the trit factor. -/
theorem ninon_rows (g : TiltSlope C) :
    ∃ B H, NinonRows C B H := by
  obtain ⟨α,v⟩ := g.moment
  obtain ⟨L,u⟩ := v.block
  obtain ⟨D,B,d,b,a⟩ := ninon_erase
  obtain ⟨K,h,w⟩ := g.scale (L+7)
  let G := (1+B)*(1/(1-C)+2)+12
  have f := sub_pos.mpr g.short
  have i : 0 < K := by omega
  have z : 0 < G := by unfold G; positivity
  refine ⟨G*(2*K)^4,D*K,by positivity,by positivity,?_⟩
  intro t p s q y l e S
  have m := coutil_pos t q
  rcases S.eq_empty_or_nonempty with j|j
  · rw [j]
    simp only [ninonSlice,filter_empty,card_empty,Nat.cast_zero,mul_zero,zero_add]
    positivity
  obtain ⟨x,o⟩ := j
  have r : D*(p+1) ≤ t/K := by
    rw [Nat.le_div_iff_mul_le i]
    exact (le_of_eq (by ring)).trans l
  have k : D*p ≤ t/K := le_trans (Nat.mul_le_mul_left D (Nat.le_succ p)) r
  have j₁ := (Nat.mul_le_mul_right (t/K) (by omega : L ≤ K)).trans (Nat.mul_div_le t K)
  have j₂ := w t q y x (coutil_cell.mp o)
  have k₁ : 0 < t/K := lt_of_lt_of_le (by positivity) r
  exact (ninon_rate u j₁ a d b k₁ k e y j₂).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (coutil_shrink i k₁ z) m.le) _)

end CollatzConjecture.Ceiling.LongRecordResidues

namespace CollatzConjecture.Ceiling.LongRecordResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure TiltedRecordUpper TiltedBranchBalance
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

noncomputable def ninonCell (C U₀ : ℝ) (H p s y t q : ℕ) :=
  if H*(p+1) ≤ t ∧ coutilR t q ≤ U₀ then ninonSlice p s (coutilCell C t q y)
  else ∅

lemma ninon_cell :
    x ∈ ninonCell C U₀ H p s y t q ↔
      H*(p+1) ≤ t ∧ coutilR t q ≤ U₀ ∧ CoutilAt C t q y x ∧ x%3^p=s := by
  unfold ninonCell
  rw [← and_assoc]
  split
  · rename_i h
    rw [and_iff_right h,ninonSlice,mem_filter,coutil_cell]
  rename_i h
  simp [h]

lemma NinonRows.pay (g : NinonRows C B H) (u : 0 < U₀) (e : s < 3^p)
    (y t : ℕ) :
    3^p*((((range (t+1)).biUnion fun q => ninonCell C U₀ H p s y t q).card):ℝ) ≤
      30*U₀*coutilPay C U₀ y t + B*U₀*(1/((t:ℝ)+1)^3) := by
  have n := Nat.cast_le (α:=ℝ) |>.mpr
    (card_biUnion_le (s:=range (t+1)) (t:=fun q => ninonCell C U₀ H p s y t q))
  refine (mul_le_mul_of_nonneg_left n (by positivity : (0:ℝ) ≤ 3^p)).trans ?_
  rw [Nat.cast_sum,mul_sum,coutilPay,mul_sum]
  have z : B*U₀*(1/((t:ℝ)+1)^3) =
      ∑ _q ∈ range (t+1), B/((t:ℝ)+1)^4*U₀ := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one]
    field_simp
  rw [z,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  have b := g.cost
  unfold ninonCell
  by_cases a : H*(p+1) ≤ t ∧ coutilR t q ≤ U₀
  · rw [ite_eq_left a,ite_eq_left a.2,← mul_assoc, mul_one_div,div_self (by positivity),
      one_mul]
    exact (g.erase _ _ _ _ _ a.1 e).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left a.2 (by positivity)) _)
  rw [ite_eq_right a,card_empty,Nat.cast_zero,mul_zero]
  split <;> positivity

def NinonCharge (C B : ℝ) (H : ℕ) :=
  ∀ (U₀ : ℝ), 0 < U₀ → ∀ p s y n : ℕ, s < 3^p →
    3^p*((((range n).biUnion fun t =>
      (range (t+1)).biUnion fun q => ninonCell C U₀ H p s y t q).card):ℝ) ≤ B*U₀

theorem ninon_charge (g : TiltSlope C) (a : CoutilSlope C) :
    ∃ B H, 0 < B ∧ 0 < H ∧ NinonCharge C B H := by
  obtain ⟨B,H,v⟩ := ninon_rows g
  obtain ⟨Z,h,w⟩ := coutil_pay a
  obtain ⟨M,m,c⟩ := coutil_sum_error
  have b := v.cost
  refine ⟨30*Z+B*M,H,by positivity,v.scale,?_⟩
  intro U₀ u p s y n e
  have f := Nat.cast_le (α:=ℝ) |>.mpr (card_biUnion_le (s:=range n)
    (t:=fun t => (range (t+1)).biUnion fun q => ninonCell C U₀ H p s y t q))
  refine (mul_le_mul_of_nonneg_left f (by positivity : (0:ℝ) ≤ 3^p)).trans ?_
  rw [Nat.cast_sum,mul_sum]
  refine (sum_le_sum fun t _ => v.pay u e y t).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left (w U₀ u y n) (by positivity : (0:ℝ) ≤ 30*U₀))
    (mul_le_mul_of_nonneg_left (c n) (by positivity : (0:ℝ) ≤ B*U₀))).trans_eq (by ring)

end CollatzConjecture.Ceiling.LongRecordResidues

namespace CollatzConjecture.Ceiling.LongRecordResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure TiltedRecordUpper TiltedBranchBalance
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

def NinonLong (C : ℝ) (H p s y x : ℕ) :=
  x%3^p=s ∧ ∃ t q, H*(p+1) ≤ t ∧ CoutilAt C t q y x

lemma ninon_horizon (g : ∀ x ∈ S, NinonLong C H p s y x) :
    ∃ n : ℕ, ∀ x ∈ S, ∃ t < n, ∃ q, H*(p+1) ≤ t ∧ CoutilAt C t q y x := by
  refine Eventually.exists ((eventually_all_finset S).mpr ?_ : ∀ᶠ n in atTop,
    ∀ x ∈ S, ∃ t < n, ∃ q, H*(p+1) ≤ t ∧ CoutilAt C t q y x)
  intro x m
  obtain ⟨t,q,h,l⟩ := (g x m).2
  filter_upwards [eventually_gt_atTop t] with n a
  exact ⟨t,a,q,h,l⟩

def NinonBound (C B : ℝ) (H : ℕ) :=
  ∀ N y p s : ℕ, 0 < N → 0 < y → 2*(1/(1-C)) ≤ (y:ℝ) → s < 3^p →
  ∀ S : Finset ℕ, (∀ x ∈ S, x ≤ N) → (∀ x ∈ S, NinonLong C H p s y x) →
    3^p*(S.card:ℝ)*y ≤ B*N

theorem ninon_bound (g : TiltSlope C) (a : CoutilSlope C) :
    ∃ B H, 0 < B ∧ 0 < H ∧ NinonBound C B H := by
  obtain ⟨B,H,b,h,v⟩ := ninon_charge g a
  refine ⟨2*B,H,by positivity,h,?_⟩
  intro N y p s n z w e S l u
  obtain ⟨m,r⟩ := ninon_horizon u
  let V := 2*(N:ℝ)/(y:ℝ)
  have f : S ⊆ (range m).biUnion fun t =>
      (range (t+1)).biUnion fun q => ninonCell C V H p s y t q := by
    intro x j
    obtain ⟨t,d,q,k,i⟩ := r x j
    have q₀ : q < t+1 := by rw [← i.2.1];exact Nat.lt_succ_of_le (shortcutOddCount_le ..)
    exact mem_biUnion.mpr ⟨t,mem_range.mpr d,mem_biUnion.mpr ⟨q,mem_range.mpr q₀,
      ninon_cell.mpr ⟨k,i.upper a (l x j) z w,i,(u x j).1⟩⟩⟩
  have t := (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card f)) (show (0:ℝ) ≤ 3^p by positivity)).trans
      (v V (by unfold V;positivity) p s y m e)
  rw [← le_div_iff₀ (by positivity : 0 < (y:ℝ))]
  exact t.trans_eq (by unfold V; ring)

end CollatzConjecture.Ceiling.LongRecordResidues
