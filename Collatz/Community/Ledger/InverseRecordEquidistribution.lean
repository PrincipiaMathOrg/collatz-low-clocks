import Collatz.Community.Ledger.LongRecordResidues
import Collatz.Community.Ledger.InverseTiltPotential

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
# Two-sided origin residue estimates in the inverse crossing strip

For the rows F of LongRecordResidues, let R = 2^t/3^q. Fix a
slope C with sqrt(3)/2 < C < 1. Constants depend only on C.

* tencel_equity. For t >= H*(p+1), the count of origins in each
  class modulo 3^p multiplied by 3^p differs from #F by
  O(R/(t+1)^4), including classes of multiples of three.
* TencelVariation.total. Over every finite collection of consecutive
  dates starting at k >= H*(p+1), sum the absolute errors for all
  rows with R <= U. The result is O(U/k^2).
* TencelVariation.crossing. In the first crossing inequality of
  InverseTiltPotential one may count only a prescribed origin class
  multiplied by 3^p provided U >= 2^(H*(p+1)). This condition is
  on the scale, so the seed date can remain fixed for all p.

This is the residue comparison used in the ordinary ceiling argument
of n-d917485ba7. Control of intermediate excursions is separate.
-/

namespace CollatzConjecture.Ceiling.InverseRecordEquidistribution
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure TiltedRecordUpper TiltedBranchBalance LongRecordResidues InverseTiltPotential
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

lemma tencel_lift (v : s < 3^p) (r a U : ℕ) (g : ℕ → ℕ → Prop) :
    trackSum r p s a U (fun j z => flag (g j z)) ≤
      ((ninonSlice p s ((ninonBlock p 1 r a U).filter fun x =>
        g (shortcutOddCount r x) (shortcutStep^[r] x))).card:ℝ) := by
  simp only [trackSum,flag,sum_boole]
  apply Nat.cast_le.mpr
  have b : 0 < (3:ℕ)^p := by positivity
  refine card_le_card_of_injOn (fun x => 3^p*x+s) ?_ ?_
  · intro x l
    obtain ⟨m,e⟩ := mem_filter.mp l
    obtain ⟨i,j⟩ := mem_Ico.mp m
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ?_,e⟩,?_⟩
    · change 3^p*2^(1*r)*a ≤ 3^p*x+s ∧ 3^p*x+s < 3^p*2^(1*r)*(a+U)
      rw [one_mul,mul_assoc,mul_assoc]
      have h := Nat.mul_le_mul_left (3^p) i
      have u := Nat.mul_le_mul_left (3^p) j
      rw [Nat.mul_succ] at u
      omega
    change (3^p*x+s)%3^p=s
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt v]
  intro x _ y _ e
  exact Nat.eq_of_mul_eq_mul_left b (Nat.add_right_cancel e)

def TencelErase (D : ℕ) (B : ℝ) :=
  ∀ r p s a U : ℕ, 0 < r → D*p ≤ r → s < 3^p → 0 < U →
  ∀ g : ℕ → ℕ → Prop,
  let S := (ninonBlock p 1 r a U).filter fun x =>
    g (shortcutOddCount r x) (shortcutStep^[r] x)
  (S.card:ℝ) ≤ 3^p*((ninonSlice p s S).card:ℝ) +
    B/(r:ℝ)^4*(3^p*2^r*U) + 12*3^p*2^r

lemma tencel_erase : ∃ (D : ℕ) (B : ℝ), 0 < D ∧ 0 < B ∧ TencelErase D B := by
  obtain ⟨D,B,d,b,v⟩ := track_erase 4
  refine ⟨D,B,d,b,?_⟩
  intro r p s a U n h u l g S
  let F := fun j y => flag (g j y)
  have f := v r p s a U 1 n h l le_rfl (by simpa only [one_mul] using u.le) F
    (by intro j y;unfold F flag;split <;> norm_num)
  have z : trackFull r p a U F = S.card := by
    simp only [trackFull,F,flag,sum_boole,S,ninonBlock,one_mul,mul_assoc]
  rw [z] at f
  have a₁ : trackSum r p s a U F ≤ ((ninonSlice p s S).card:ℝ) := tencel_lift u r a U g
  have e := (abs_le.mp f).1
  norm_num only [Nat.cast_one] at e
  have w : (S.card:ℝ)/3^p ≤ (ninonSlice p s S).card+(B/r^4*U+12)*2^r := by
    linarith only [e,a₁]
  exact ((div_le_iff₀ (by positivity)).mp w).trans_eq (by ring)

end CollatzConjecture.Ceiling.InverseRecordEquidistribution

namespace CollatzConjecture.Ceiling.InverseRecordEquidistribution
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure TiltedRecordUpper TiltedBranchBalance LongRecordResidues InverseTiltPotential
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

lemma TencelErase.block (v : TencelErase D B) (k : 0 < r)
    (e : D*p ≤ r) (u : s < 3^p) (l : 0 < U)
    (h : 0 < L) (a t q y : ℕ) (C : ℝ) :
    let S := (ninonBlock p L r a U).filter (CoutilLite C t q r y)
    (S.card:ℝ) ≤ 3^p*((ninonSlice p s S).card:ℝ) +
      B/(r:ℝ)^4*(3^p*2^(L*r)*U) + 12*3^p*2^r := by
  intro S
  have b := v r p s (2^(L*r-r)*a) (2^(L*r-r)*U) k e u (by positivity) (CoutilRead C t q r y)
  dsimp only at b
  rw [← ninon_align h] at b
  refine b.trans_eq ?_
  push_cast
  change (3^p*((ninonSlice p s S).card:ℝ)+_+_)=_
  have f : (2:ℝ)^(L*r) = 2^(L*r-r)*2^r := by
    rw [← pow_add,Nat.sub_add_cancel (orlon_length h r)]
  rw [f]
  ring

lemma tencel_mask (g : TiltBlock C α L) (h : L*r ≤ t) (v : TencelErase D B)
    (k : 0 < r) (d : p ≤ r) (j : D*p ≤ r) (u : s < 3^p) (l : 0 < U)
    (z : coutilCell C t q y ⊆ ninonBlock p L r a U) :
    let F := coutilCell C t q y
    (F.card:ℝ) ≤ 3^p*((ninonSlice p s F).card:ℝ) +
      (1/2^(4*r)+ B/(r:ℝ)^4)*(3^p*2^(L*r)*U) + 12*3^p*2^r := by
  intro F
  let S := (ninonBlock p L r a U).filter (CoutilLite C t q r y)
  let A := (ninonBlock p L r a U).filter (TiltRare C L r)
  have f : F ⊆ S := by
    intro x m
    exact mem_filter.mpr ⟨z m,(coutil_cell.mp m).lite ((orlon_length g.length r).trans h)⟩
  have o : ninonSlice p s S ⊆ ninonSlice p s F ∪ A := by
    intro x m
    obtain ⟨b,e⟩ := mem_filter.mp m
    obtain ⟨i,z₁⟩ := mem_filter.mp b
    by_cases w : TiltRare C L r x
    · exact mem_union_right _ (mem_filter.mpr ⟨i,w⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨coutil_cell.mpr
      (orlon_full z₁ g.toTiltMoment.toTiltSlope g.length h w),e⟩)
  have m : ((ninonSlice p s S).card:ℝ) ≤ (ninonSlice p s F).card+(A.card:ℝ) :=
    by exact_mod_cast (card_le_card o).trans (card_union_le ..)
  have b : 3^p*(A.card:ℝ) ≤ 1/2^(4*r)*(3^p*2^(L*r)*U:ℝ) := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    calc
      _ ≤ 2^(2*r)*(A.card:ℝ)*2^(4*r) := by gcongr; exact ninon_three d
      _ = (A.card:ℝ)*2^(6*r) := by
        rw [mul_comm ((2:ℝ)^(2*r)),mul_assoc,← pow_add]; congr 2;omega
      _ ≤ _ := TiltBlock.ninon g p r a U
  have i₁ : (S.card:ℝ) ≤ 3^p*((ninonSlice p s S).card:ℝ) +
      B/(r:ℝ)^4*(3^p*2^(L*r)*U) + 12*3^p*2^r := v.block k j u l g.length a t q y C
  have i₂ := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card f)).trans i₁
  linarith only [i₂,mul_le_mul_of_nonneg_left m (by positivity : (0:ℝ) ≤ 3^p),b]

end CollatzConjecture.Ceiling.InverseRecordEquidistribution

namespace CollatzConjecture.Ceiling.InverseRecordEquidistribution
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure TiltedRecordUpper TiltedBranchBalance LongRecordResidues InverseTiltPotential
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

lemma tencel_rate (g : TiltBlock C α L) (h : L*r ≤ t) (v : TencelErase D B)
    (d : 0 < D) (b : 0 < B) (k : 0 < r) (j : D*p ≤ r) (f : s < 3^p)
    (y : ℕ) (u : (2:ℝ)^((L+7)*r) ≤ coutilR t q) :
    let F := coutilCell C t q y
    (F.card:ℝ) ≤ 3^p*((ninonSlice p s F).card:ℝ) +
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
  have a₂ : 12*(3:ℝ)^p*2^r ≤ 12/(r:ℝ)^4*coutilR t q := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    calc
      _ ≤ 12*2^(2*r)*2^r*(2:ℝ)^(4*r) := by gcongr
      _ = 12*(2:ℝ)^(7*r) := by rw [mul_assoc,mul_assoc,← pow_add,← pow_add];
                                congr 2;omega
      _ ≤ _ := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ (by norm_num)
        (by rw [add_mul];omega : 7*r ≤ (L+7)*r)).trans u) (by norm_num)
  have f₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by positivity) z₁
  have a₃ := mul_le_mul (add_le_add_left f₂ (B/(r:ℝ)^4)) a₀ (by positivity) (by positivity)
  have v₁ := tencel_mask g h v k ((Nat.le_mul_of_pos_left p d).trans j) j f l z
  exact v₁.trans ((add_le_add (add_le_add_right a₃ _) a₂).trans_eq (by ring))

end CollatzConjecture.Ceiling.InverseRecordEquidistribution

namespace CollatzConjecture.Ceiling.InverseRecordEquidistribution
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure TiltedRecordUpper TiltedBranchBalance LongRecordResidues InverseTiltPotential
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

structure TencelRows (C B : ℝ) (H : ℕ) : Prop where
  scale : 0 < H
  cost : 0 < B
  erase : ∀ t p s q y : ℕ, H*(p+1) ≤ t → s < 3^p →
    let F := coutilCell C t q y
    (F.card:ℝ) ≤ 3^p*((ninonSlice p s F).card:ℝ) + B/((t:ℝ)+1)^4*coutilR t q

/-- Uniform in the target, odd count, and up to a linear number of
prescribed trits at the origin. The error is inside the trit factor. -/
theorem tencel_rows (g : TiltSlope C) :
    ∃ B H, TencelRows C B H := by
  obtain ⟨α,v⟩ := g.moment
  obtain ⟨L,u⟩ := v.block
  obtain ⟨D,B,d,b,a⟩ := tencel_erase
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
  exact (tencel_rate u j₁ a d b k₁ k e y j₂).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (coutil_shrink i k₁ z) m.le) _)

end CollatzConjecture.Ceiling.InverseRecordEquidistribution

namespace CollatzConjecture.Ceiling.InverseRecordEquidistribution
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure TiltedRecordUpper TiltedBranchBalance LongRecordResidues InverseTiltPotential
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

structure TencelVariation (C B : ℝ) (H : ℕ) : Prop where
  scale : 0 < H
  cost : 0 < B
  cell : ∀ t p s q y : ℕ, H*(p+1) ≤ t → s < 3^p →
    let F := coutilCell C t q y
    |3^p*((ninonSlice p s F).card:ℝ) - F.card| ≤ B/((t:ℝ)+1)^4*coutilR t q

theorem tencel_equity (g : TiltSlope C) :
    ∃ B H, TencelVariation C B H := by
  obtain ⟨B,H,v⟩ := ninon_rows g
  obtain ⟨Z,L,w⟩ := tencel_rows g
  have b := v.cost
  have u := w.cost
  have a := w.scale
  refine ⟨B+Z,H+L,by omega,by positivity,?_⟩
  intro t p s q y h e F
  rw [add_mul] at h
  have l := v.erase t p s q y (by omega) e
  have r := w.erase t p s q y (by omega) e
  have i : 0 ≤ B/((t:ℝ)+1)^4*coutilR t q :=
    mul_nonneg (by positivity) (coutil_pos ..).le
  have j : 0 ≤ Z/((t:ℝ)+1)^4*coutilR t q :=
    mul_nonneg (by positivity) (coutil_pos ..).le
  rw [add_div,add_mul,abs_le]
  unfold F
  constructor <;> linarith only [l,r,i,j]

noncomputable def tencelError (C : ℝ) (p s t q y : ℕ) :=
  let F := coutilCell C t q y
  |3^p*((ninonSlice p s F).card:ℝ) - F.card|

lemma TencelVariation.row (g : TencelVariation C B H)
    (u : 0 < U₀) (e : s < 3^p) (w : H*(p+1) ≤ t) (y : ℕ) :
    (∑ q ∈ range (t+1),
      if coutilR t q ≤ U₀ then tencelError C p s t q y else 0) ≤
      B*U₀*(1/((t:ℝ)+1)^3) := by
  have b := g.cost
  have z : B*U₀*(1/((t:ℝ)+1)^3) =
      ∑ _q ∈ range (t+1), B/((t:ℝ)+1)^4*U₀ := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one]
    field_simp
  rw [z]
  refine sum_le_sum fun q _ => ?_
  split
  · rename_i h
    exact (g.cell _ _ _ _ _ w e).trans (mul_le_mul_of_nonneg_left h (by positivity))
  positivity

end CollatzConjecture.Ceiling.InverseRecordEquidistribution

namespace CollatzConjecture.Ceiling.InverseRecordEquidistribution
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure TiltedRecordUpper TiltedBranchBalance LongRecordResidues InverseTiltPotential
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

/-- The sum of the absolute errors, before any choice of rows to
retain. The date cutoff and the scale cutoff can vary independently. -/
theorem TencelVariation.total (g : TencelVariation C B H)
    (u : 0 < U₀) (e : s < 3^p) (w : H*(p+1) ≤ k) (y n : ℕ) :
    (∑ i ∈ range n, ∑ q ∈ range (k+i+1),
      if coutilR (k+i) q ≤ U₀ then tencelError C p s (k+i) q y else 0) ≤
      B*U₀/(k:ℝ)^2 := by
  have b := g.cost
  have a := g.scale
  have d : 0 < k := lt_of_lt_of_le (by positivity) w
  refine (sum_le_sum fun i _ => g.row u e (by omega : H*(p+1) ≤ k+i) y).trans ?_
  rw [← mul_sum,← mul_one_div (B*U₀)]
  exact mul_le_mul_of_nonneg_left (tilt_tail d n) (by positivity)

lemma tencel_band (C U₀ : ℝ) (p s t q y : ℕ) :
    let F := tiltBand C U₀ y t q
    (F.card:ℝ) ≤ 3^p*(ninonSlice p s F).card +
      if coutilR t q ≤ 2*U₀ then tencelError C p s t q y else 0 := by
  intro F
  have z : 0 ≤ tencelError C p s t q y := abs_nonneg _
  by_cases a : U₀ ≤ coutilR t q ∧ coutilR t q < 2*U₀
  · rw [ite_eq_left a.2.le]
    have b : F = coutilCell C t q y := ite_eq_left a
    rw [b]
    unfold tencelError
    linarith only [neg_le_abs (3^p*((ninonSlice p s (coutilCell C t q y)).card:ℝ)-
      (coutilCell C t q y).card)]
  have b : F = ∅ := ite_eq_right a
  rw [b,card_empty,Nat.cast_zero]
  split <;> positivity

end CollatzConjecture.Ceiling.InverseRecordEquidistribution

namespace CollatzConjecture.Ceiling.InverseRecordEquidistribution
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure TiltedRecordUpper TiltedBranchBalance LongRecordResidues InverseTiltPotential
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

lemma tencel_deck_card (C U₀ : ℝ) (p s y t : ℕ) :
    (ninonSlice p s (tiltDeck C U₀ y t)).card =
    ∑ q ∈ range (t+1), (ninonSlice p s (tiltBand C U₀ y t q)).card := by
  unfold ninonSlice tiltDeck
  rw [filter_biUnion]
  refine card_biUnion ?_
  intro q _ j _ e
  apply Finset.disjoint_left.mpr
  intro x a b
  exact e ((tilt_band.mp (mem_filter.mp a).1).2.2.2.1.symm.trans
    (tilt_band.mp (mem_filter.mp b).1).2.2.2.1)

theorem TencelVariation.deck (g : TencelVariation C B H)
    (h : (2:ℝ)^(H*(p+1)) ≤ U₀) (e : s < 3^p) (y t : ℕ) :
    let F := tiltDeck C U₀ y t
    (F.card:ℝ) ≤ 3^p*(ninonSlice p s F).card + B*(2*U₀)*(1/((t:ℝ)+1)^3) := by
  intro F
  have b := g.cost
  have u : 0 < U₀ := lt_of_lt_of_le (by positivity) h
  rcases F.eq_empty_or_nonempty with z|⟨x,m⟩
  · rw [z,card_empty,Nat.cast_zero];positivity
  obtain ⟨q,a,_⟩ := tilt_deck.mp m
  have r := (h.trans a).trans (coutil_upper t q)
  have f : H*(p+1) ≤ t := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp r
  have v := sum_le_sum (s:=range (t+1)) fun q _ => tencel_band C U₀ p s t q y
  rw [sum_add_distrib,← mul_sum] at v
  unfold F
  rw [tilt_deck_card,tencel_deck_card,Nat.cast_sum,Nat.cast_sum]
  exact v.trans (add_le_add_right (g.row (by positivity : 0 < 2*U₀) e f y) _)

end CollatzConjecture.Ceiling.InverseRecordEquidistribution

namespace CollatzConjecture.Ceiling.InverseRecordEquidistribution
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure TiltedRecordUpper TiltedBranchBalance LongRecordResidues InverseTiltPotential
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

theorem TencelVariation.cover (g : TencelVariation C B H)
    (h : (2:ℝ)^(H*(p+1)) ≤ U₀) (e : s < 3^p) (d : 0 < k) (y n : ℕ) :
    (∑ i ∈ range n, ((tiltDeck C U₀ y (k+i+1)).card:ℝ)) ≤
      3^p*(∑ i ∈ range n, ((ninonSlice p s (tiltDeck C U₀ y (k+i+1))).card:ℝ))
        + B*(2*U₀)*(1/(k:ℝ)^2) := by
  have b := g.cost
  have u : 0 < U₀ := lt_of_lt_of_le (by positivity) h
  have v := sum_le_sum (s:=range n) fun i _ => g.deck h e y (k+i+1)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at v
  refine v.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  refine le_trans ?_ (tilt_tail d n)
  unfold tiltTail
  refine sum_le_sum fun i _ => ?_
  refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _)
  exact add_le_add_left (Nat.cast_le.mpr (Nat.le_succ (k+i))) _

/-- At each sufficiently high scale the price of prescribing the
origin digits is paid in the error term as well as in the main term. -/
theorem TencelVariation.crossing (g : TencelVariation C Z L) (v : TiltBalance C B H)
    (j : TiltMoment C α) (w : H ≤ k) (d : 0 < k) (u : (2:ℝ)^k < U₀)
    (h : (2:ℝ)^(L*(p+1)) ≤ U₀) (e : s < 3^p) (y : ℕ) :
    ∃ n : ℕ, tiltSeed C α y k ≤
      3^p*(∑ i ∈ range n, ((ninonSlice p s (tiltDeck C U₀ y (k+i+1))).card:ℝ))/U₀
        + (B+2*Z)/(k:ℝ)^2 := by
  have a : 0 < U₀ := lt_trans (by positivity) u
  obtain ⟨n,f⟩ := TiltBalance.crossing v j w d u y
  refine ⟨n,f.trans ?_⟩
  have r := div_le_div_of_nonneg_right (g.cover h e d y n) a.le
  exact (add_le_add_left r (B/(k:ℝ)^2)).trans_eq (by field_simp;ring)

end CollatzConjecture.Ceiling.InverseRecordEquidistribution
