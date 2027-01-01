import Collatz.Community.Ledger.GeometricRecordClock
import Collatz.Community.Ledger.ProgressionErasure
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
# A uniform reciprocal upper for every tilted record

Thanks to Matthew Hart for pointing out the application to n-08b085553c
in #general bc0a147d9e1643c9b8f0bff670b8b3f1. Formalizes the normalized
record argument of Plasma AI, L15073, "Maximal visit sums in every
interval", using ProgressionErasure in place of its trit estimate.
The rational potential below handles all time levels at once.
https://github.com/plasma-ai/collatz/blob/e501190a82635e166e47e06e713026508bd8f32d/wiki/theory/models_computation/tao_power_rate/L15073_maximal_visit_sums_in_every_interval/_proof.md

Fix C < 1. Sample x among 1 through N. At any earlier site u allow
strict drops below rho^i u using any 0 < rho <= C, any destination
predicate and any lookahead satisfying CamletRule. Choose the first
site with no such drop. Both logarithmic and unrestricted lookahead
are included. Even taking the union over all these choices,

* coutil_target bounds the fraction choosing y by O_C(1/y).
* coutil_cost bounds the fraction choosing some member of a finite
  target set by O_C(sum 1/y). There is no cutoff-dependent error.

With q odd moves in t, put R=2^t/3^q. A record requires every earlier
scale R_i <= C^(t-i) R. A slight increase in C is harmless. By
coutil_equity the count in class 2 mod 3 is at most one third of the
count plus O_C(R/(t+1)^4), uniformly in y. For large t erase the first
r comparisons, r a small fixed fraction of t. The cost is covered
by PassageCount.rare_150. Apply track_erase on a translated interval
of length O_C(R). Prepending an even or an odd step sends the scale
to 2R or 2R/3. With f(u)=1/(1+u), coutil_identity gives

  f(u) - (f(2u) + f(2u/3))/2 = u / ((1+u)(1+2u)(3+2u)).

This pays at least u/30 for u <= 1. Apply to the cell counts divided
by R, with u=R/U. The errors sum over q and t. This gives O_C(U)
origins on all rows with R <= U. Take U=2N/y for large y.

The constant is not estimated numerically. The weight of the actual
sites missing 1 is unknown. Neither open Collatz step is assumed.
-/

namespace CollatzConjecture.Ceiling.TiltedRecordUpper
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure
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

/-- A bounded function whose mean drop pays for each visit at or below
the chosen scale. The two steps multiply the inverse scale by 2 and 2/3. -/
noncomputable def coutilF (x : ℝ) := 1/(1+x)

lemma coutil_range (h : 0 ≤ X) : 0 ≤ coutilF X ∧ coutilF X ≤ 1 :=
  ⟨by unfold coutilF;positivity,by unfold coutilF;rw [div_le_iff₀ (by positivity)];linarith⟩

theorem coutil_identity (h : 0 ≤ X) :
    coutilF X - (coutilF (2*X) + coutilF (2*X/3))/2 =
    X/((1+X)*(1+2*X)*(3+2*X)) := by
  unfold coutilF
  field_simp
  ring

lemma coutil_credit (h : 0 ≤ X) :
    (if X ≤ 1 then X/30 else 0) ≤
    coutilF X - (coutilF (2*X) + coutilF (2*X/3))/2 := by
  rw [coutil_identity h]
  split_ifs with b
  · have a : (1+X)*(1+2*X)*(3+2*X) ≤ 30 := by
      calc
        _ ≤ (1+(1:ℝ))*(1+2*1)*(3+2*1) := by gcongr
        _ = _ := by norm_num
    exact div_le_div_of_nonneg_left h (by positivity) a
  positivity

noncomputable def coutilW (U X : ℝ) := coutilF (X/U)/X

lemma coutil_price_range (u : 0 < U₀) (x : 0 < X) :
    0 ≤ coutilW U₀ X ∧ coutilW U₀ X * X ≤ 1 := by
  have v := coutil_range (show 0 ≤ X/U₀ by positivity)
  rw [coutilW,div_mul_cancel₀ _ x.ne']
  exact ⟨div_nonneg v.1 x.le,v.2⟩

theorem coutil_step (u : 0 < U₀) (x : 0 < X) :
    coutilW U₀ (2*X) + coutilW U₀ (2*X/3)/3 +
      (if X ≤ U₀ then 1/(30*U₀) else 0) ≤ coutilW U₀ X := by
  have h := coutil_credit (show 0 ≤ X/U₀ by positivity)
  simp only [div_le_iff₀ u,one_mul] at h
  unfold coutilW
  rw [show 2*X/U₀=2*(X/U₀) by ring, show 2*X/3/U₀=2*(X/U₀)/3 by ring]
  apply le_of_mul_le_mul_right _ x
  rw [add_mul,add_mul,div_mul_cancel₀ _ x.ne',
    show coutilF (2*(X/U₀))/(2*X)*X = coutilF (2*(X/U₀))/2 by field_simp,
    show coutilF (2*(X/U₀)/3)/(2*X/3)/3*X = coutilF (2*(X/U₀)/3)/2 by field_simp]
  split_ifs at h ⊢
  · rw [show 1/(30*U₀)*X=X/U₀/30 by ring]
    linarith only [h]
  linarith only [h]

end CollatzConjecture.Ceiling.TiltedRecordUpper

namespace CollatzConjecture.Ceiling.TiltedRecordUpper
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure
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

noncomputable def coutilR (t q : ℕ) := (2:ℝ)^t / 3^q

lemma coutil_pos (t q : ℕ) : 0 < coutilR t q := by unfold coutilR; positivity

lemma coutil_upper (t q : ℕ) : coutilR t q ≤ 2^t :=
  div_le_self (by positivity) (one_le_pow₀ (by norm_num))

lemma coutil_add (i j k l : ℕ) :
    coutilR (i+j) (k+l) = coutilR i k * coutilR j l := by
  unfold coutilR
  rw [pow_add,pow_add,div_mul_div_comm]

lemma coutil_even (t q : ℕ) : coutilR (t+1) q = 2*coutilR t q := by
  unfold coutilR
  rw [pow_succ',mul_div_assoc]

lemma coutil_odd (t q : ℕ) : coutilR (t+1) (q+1) = 2*coutilR t q/3 := by
  rw [coutil_add]
  norm_num [coutilR]
  ring

def CoutilPath (C : ℝ) (t x : ℕ) :=
  ∀ i ≤ t, coutilR i (shortcutOddCount i x) ≤
    C^(t-i)*coutilR t (shortcutOddCount t x)

lemma CoutilPath.large (p : CoutilPath C t x) :
    1 ≤ C^t*coutilR t (shortcutOddCount t x) := by
  simpa only [Nat.sub_zero,show shortcutOddCount 0 x=0 from rfl,show coutilR 0 0=1 by
    norm_num [coutilR]] using p 0 (Nat.zero_le _)

lemma CoutilPath.skip (p : CoutilPath C (i+t) x) :
    CoutilPath C t (T^[i] x) := by
  intro j u
  have v := p (i+j) (by omega)
  rw [shortcutOddCount_add,shortcutOddCount_add,coutil_add,coutil_add,
     Nat.add_sub_add_left,mul_left_comm (C^(t-j))] at v
  exact le_of_mul_le_mul_left v (coutil_pos ..)

lemma coutil_first (w : CamletRule W₀) (c : 0 < C) (d : C < 1)
    (v : CamletFirst C P W₀ t x y) (l : 0 < y) : CoutilPath C t x := by
  intro i h
  rcases h.eq_or_lt with rfl|b
  · rw [Nat.sub_self,pow_zero,one_mul]
  let j := t-i
  have e : T^[j] (T^[i] x) = y := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel h,v.endpt]
  have f := (shortcut_affine_bounds (T^[i] x) j).1
  rw [e,odds_count] at f
  have g : (T^[i] x:ℝ) ≤ coutilR j (shortcutOddCount j (T^[i] x))*y := by
    rw [coutilR,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast f
  have u := (v.line w c d b).trans_le (mul_le_mul_of_nonneg_left g (pow_nonneg c.le _))
  rw [← mul_assoc] at u
  have a : 1 ≤ C^j*coutilR j (shortcutOddCount j (T^[i] x)) :=
    le_of_mul_le_mul_right (by rw [one_mul]; exact u.le) (by positivity : 0 < (y:ℝ))
  have z : i+j=t := Nat.add_sub_of_le h
  have r : coutilR t (shortcutOddCount t x) =
      coutilR i (shortcutOddCount i x)*coutilR j (shortcutOddCount j (T^[i] x)) := by
    rw [← z,shortcutOddCount_add,coutil_add]
    rfl
  rw [r,mul_left_comm]
  exact le_mul_of_one_le_right (coutil_pos ..).le a

end CollatzConjecture.Ceiling.TiltedRecordUpper

namespace CollatzConjecture.Ceiling.TiltedRecordUpper
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure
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

lemma coutil_push (x t : ℕ) :
    coutilR (t+1) (shortcutOddCount (t+1) x)*(T^[t+1] x:ℝ) ≤
    coutilR t (shortcutOddCount t x)*(T^[t] x:ℝ) + coutilR t (shortcutOddCount t x) := by
  rw [Function.iterate_succ_apply',shortcutOddCount_succ_last]
  let z := T^[t] x
  change coutilR (t+1) (shortcutOddCount t x + z%2)*(T z:ℝ) ≤
    coutilR t (shortcutOddCount t x)*(z:ℝ)+coutilR t (shortcutOddCount t x)
  have f := coutil_pos t (shortcutOddCount t x)
  rcases Nat.even_or_odd z with h|h
  · rw [Nat.even_iff.mp h,coutil_even]
    change 2*coutilR t (shortcutOddCount t x)*(T z:ℝ) ≤
      coutilR t (shortcutOddCount t x)*(z:ℝ)+coutilR t (shortcutOddCount t x)
    have g : 2*(T z:ℝ)=z := by
      obtain ⟨q,e⟩ := h
      rw [e,← two_mul,T_even]
      push_cast
      rfl
    linarith only [f,congrArg (fun w : ℝ => w*coutilR t (shortcutOddCount t x)) g]
  rw [Nat.odd_iff.mp h,coutil_odd]
  have g : 2*(T z:ℝ) = 3*z+1 := by exact_mod_cast T_odd h
  linarith only [f,congrArg (fun w : ℝ => w*coutilR t (shortcutOddCount t x)) g]

lemma coutil_total (x t : ℕ) :
    coutilR t (shortcutOddCount t x)*(T^[t] x:ℝ) ≤
    x + ∑ i ∈ range t, coutilR i (shortcutOddCount i x) := by
  induction t with
  | zero => norm_num [coutilR,show shortcutOddCount 0 x=0 from rfl]
  | succ t ih =>
    rw [sum_range_succ,← add_assoc]
    exact (coutil_push x t).trans (add_le_add_left ih _)

lemma coutil_sum (c : 0 < C) (d : C < 1) (t : ℕ) :
    (∑ i ∈ range t, C^(t-i)) ≤ 1/(1-C) := by
  have p := sub_pos.mpr d
  rw [le_div_iff₀ p]
  have a : ∑ i ∈ range t, C^(t-i) ≤ ∑ i ∈ range t, C^i := by
    conv_rhs => rw [← sum_range_reflect]
    exact sum_le_sum fun i _ => pow_le_pow_of_le_one c.le d.le (by omega)
  refine (mul_le_mul_of_nonneg_right a p.le).trans ?_
  rw [show 1-C= -(C-1) by ring,mul_neg,geom_sum_mul]
  linarith only [pow_pos c t]

lemma CoutilPath.span (p : CoutilPath C t x) (c : 0 < C) (d : C < 1) :
    x ≤ coutilR t (shortcutOddCount t x)*(T^[t] x:ℝ) ∧
    coutilR t (shortcutOddCount t x)*(T^[t] x:ℝ) ≤
      x + 1/(1-C)*coutilR t (shortcutOddCount t x) := by
  constructor
  · have f := (shortcut_affine_bounds x t).1
    rw [odds_count] at f
    rw [coutilR,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast f
  refine (coutil_total x t).trans (add_le_add_right ?_ _)
  refine (sum_le_sum (fun i h => p i (mem_range.mp h).le)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (coutil_sum c d t) (coutil_pos ..).le

end CollatzConjecture.Ceiling.TiltedRecordUpper

namespace CollatzConjecture.Ceiling.TiltedRecordUpper
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure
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

structure CoutilSlope (C : ℝ) : Prop where
  pos : 0 < C
  short : C < 1
  slow : 1/2 ≤ C^150

def CoutilAt (C : ℝ) (t q y x : ℕ) :=
  T^[t] x = y ∧ shortcutOddCount t x = q ∧ CoutilPath C t x

noncomputable def coutilCell (C : ℝ) (t q y : ℕ) :=
  (range (2^t*y+1)).filter (CoutilAt C t q y)

lemma coutil_cell : x ∈ coutilCell C t q y ↔ CoutilAt C t q y x := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  have f := lower_clock x t
  rw [h.1] at f
  exact mem_range.mpr (by omega)

lemma CoutilAt.span (p : CoutilAt C t q y x) (g : CoutilSlope C) :
    x ≤ coutilR t q*(y:ℝ) ∧ coutilR t q*(y:ℝ) ≤
      x + 1/(1-C)*coutilR t q := by
  have v := p.2.2.span g.pos g.short
  rwa [p.1,p.2.1] at v

lemma CoutilAt.large (p : CoutilAt C t q y x) : 1 ≤ C^t*coutilR t q := by
  have v := p.2.2.large
  rwa [p.2.1] at v

lemma CoutilAt.one (p : CoutilAt C t q y x) (g : CoutilSlope C) : 1 ≤ coutilR t q :=
  p.large.trans (mul_le_of_le_one_left (coutil_pos ..).le (pow_le_one₀ g.pos.le g.short.le))

lemma coutil_box (S : Finset ℕ) (X B : ℝ) (p : 0 < d) (v : 0 ≤ B)
    (w : ∀ x ∈ S, (x:ℝ) ≤ X ∧ X ≤ x+B) :
    ∃ a U : ℕ, 0 < U ∧ S ⊆ Ico (d*a) (d*(a+U)) ∧ (d:ℝ)*U ≤ B+2*d := by
  let a := ⌊(X-B)/d⌋₊
  let m := ⌊X/d⌋₊
  have h : a ≤ m := Nat.floor_mono (div_le_div_of_nonneg_right
    (sub_le_self X v) (Nat.cast_nonneg d))
  refine ⟨a,m+1-a,by omega,?_,?_⟩
  · intro x l
    obtain ⟨e,f⟩ := w _ l
    have r : a ≤ x/d := by
      apply (Nat.le_div_iff_mul_le p).mpr
      by_cases b : 0 ≤ X-B
      · have z : (a:ℝ)*d ≤ X-B := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
        exact_mod_cast z.trans (sub_le_iff_le_add.mpr f)
      have z : a=0 := Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (le_of_not_ge b) (Nat.cast_nonneg _))
      simp [z]
    have s : x/d ≤ m := by
      exact Nat.le_floor (by
        apply (le_div_iff₀ (show 0<(d:ℝ) by positivity)).mpr
        exact (show ((x/d:ℕ):ℝ)*d ≤ x by exact_mod_cast Nat.div_mul_le_self x d).trans e)
    rw [Nat.add_sub_of_le (show a ≤ m+1 by omega)]
    exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le p).mp r |>.trans' (Nat.mul_comm ..).le,
      (Nat.div_lt_iff_lt_mul p).mp (show x/d < m+1 by omega) |>.trans_eq (Nat.mul_comm ..)⟩
  have f : X-B < ((a:ℝ)+1)*d := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  by_cases b : 0 ≤ X
  · have j : (m:ℝ)*d ≤ X := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith only [f,j]
  have z : m=0 := Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (le_of_not_ge b) (Nat.cast_nonneg _))
  have u : a=0 := by omega
  rw [z,u]
  norm_num
  linarith

end CollatzConjecture.Ceiling.TiltedRecordUpper

namespace CollatzConjecture.Ceiling.TiltedRecordUpper
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure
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

/-- Once t ≥ 150r, the first r comparisons in the record test
can be omitted at a cost of one large-deviation event. -/
lemma coutil_prefix (g : CoutilSlope C) (u : i < r)
    (l : shortcutOddCount (150*r) x ≤ 93*r) :
    coutilR i (shortcutOddCount i x) ≤
      C^(150*r-i)*coutilR (150*r) (shortcutOddCount (150*r) x) := by
  have b : (2:ℝ)^(2*r) ≤ coutilR (150*r) (shortcutOddCount (150*r) x) := by
    rw [coutilR,le_div_iff₀ (by positivity)]
    calc
      _ ≤ (2:ℝ)^(2*r)*3^(93*r) := by gcongr; norm_num
      _ ≤ _ := by
        rw [pow_mul,pow_mul,pow_mul,← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have s : 1 ≤ C^(150*r-i)*2^r := by
    have e : (1:ℝ) ≤ C^150*2 := by linarith only [g.slow]
    have f := one_le_pow₀ (n:=r) e
    rw [mul_pow,← pow_mul] at f
    exact f.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one g.pos.le g.short.le (Nat.sub_le ..)) (by positivity))
  refine (coutil_upper ..).trans ?_
  refine le_trans (b:=(2:ℝ)^r) (by gcongr;norm_num) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (pow_nonneg g.pos.le _))
  rw [two_mul,pow_add,← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) s

def CoutilRead (C : ℝ) (t q r y j z : ℕ) :=
  T^[t-r] z = y ∧ j + shortcutOddCount (t-r) z = q ∧
  ∀ i ≤ t-r, coutilR (r+i) (j + shortcutOddCount i z) ≤ C^(t-(r+i))*coutilR t q

lemma coutil_read (u : r ≤ t) :
    CoutilRead C t q r y (shortcutOddCount r x) (T^[r] x) ↔
      T^[t] x = y ∧ shortcutOddCount t x = q ∧
      ∀ i, r ≤ i → i ≤ t → coutilR i (shortcutOddCount i x) ≤ C^(t-i)*coutilR t q := by
  unfold CoutilRead
  have f : shortcutOddCount r x + shortcutOddCount (t-r) (T^[r] x) = shortcutOddCount t x := by
    have l := (shortcutOddCount_add r (t-r) x).symm
    rw [Nat.add_sub_of_le u] at l
    exact l
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel u,f]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro g i a b
    have v := g (i-r) (by omega)
    change coutilR (r+(i-r)) (shortcutOddCount r x +
       shortcutOddCount (i-r) (shortcutStep^[r] x)) ≤ _ at v
    rwa [← shortcutOddCount_add,Nat.add_sub_of_le a] at v
  intro g i a
  have v := g (r+i) (by omega) (by omega)
  rw [shortcutOddCount_add] at v
  exact v

end CollatzConjecture.Ceiling.TiltedRecordUpper

namespace CollatzConjecture.Ceiling.TiltedRecordUpper
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure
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

def CoutilLite (C : ℝ) (t q r y x : ℕ) :=
  CoutilRead C t q r y (shortcutOddCount r x) (shortcutStep^[r] x)

lemma CoutilAt.lite (p : CoutilAt C t q y x) (u : r ≤ t) :
    CoutilLite C t q r y x := by
  apply (coutil_read u).mpr
  exact ⟨p.1,p.2.1,fun i _ h => by rw [← p.2.1];exact p.2.2 i h⟩

lemma CoutilLite.full (v : CoutilLite C t q r y x) (g : CoutilSlope C)
    (u : 150*r ≤ t) (l : shortcutOddCount (150*r) x ≤ 93*r) : CoutilAt C t q y x := by
  obtain ⟨a,b,c⟩ := (coutil_read (r:=r) (x:=x) (by omega : r ≤ t)).mp v
  refine ⟨a,b,?_⟩
  intro i h
  rw [b]
  rcases le_or_gt r i with p|p
  · exact c i p h
  refine (coutil_prefix g p l).trans ?_
  have e := mul_le_mul_of_nonneg_left (c (150*r) (by omega) u)
    (pow_nonneg g.pos.le (150*r-i))
  rw [← mul_assoc,← pow_add,show 150*r-i+(t-150*r)=t-i by omega] at e
  exact e

def CoutilRich (r x : ℕ) := 93*r < shortcutOddCount (150*r) x

lemma coutil_shift (r a x : ℕ) :
    shortcutOddCount (150*r) (x+3*2^(150*r)*a) = shortcutOddCount (150*r) x := by
  rw [← shortcutOddCount_mod_pow (150*r) (x+_),mul_comm 3, mul_assoc,
    Nat.add_mul_mod_self_left,shortcutOddCount_mod_pow]

def coutilBlock (r a U : ℕ) :=
  Ico (3*2^(150*r)*a) (3*2^(150*r)*(a+U))

lemma coutil_rich (r a U : ℕ) :
    (((coutilBlock r a U).filter (CoutilRich r)).card:ℝ) * 2^(6*r) ≤
    3*2^(150*r)*(U:ℝ) := by
  let L := 3*2^(150*r)*a
  let G := ((range (2^(150*r)*(3*U))).filter (CoutilRich r))
  have b : ((coutilBlock r a U).filter (CoutilRich r)).card ≤ G.card := by
    refine card_le_card_of_injOn (fun x => x-L) ?_ ?_
    · intro x p
      obtain ⟨l,h⟩ := mem_filter.mp p
      obtain ⟨u,v⟩ := mem_Ico.mp l
      rw [mul_add] at v
      refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
      · rw [show 2^(150*r)*(3*U)=3*2^(150*r)*U by ring]
        change x - 3*2^(150*r)*a < 3*2^(150*r)*U
        omega
      change 93*r < shortcutOddCount (150*r) (x-L)
      rw [← coutil_shift r a, Nat.sub_add_cancel u]
      exact h
    intro x p y q e
    have h := (mem_Ico.mp (mem_filter.mp p).1).1
    have l := (mem_Ico.mp (mem_filter.mp q).1).1
    change x-L = y-L at e
    unfold L at e
    omega
  have c := rare_150 (m:=r) (show G ⊆ range (2^(150*r)*(3*U)) from filter_subset ..)
    (fun _ m => (mem_filter.mp m).2)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr b) (by positivity)).trans (c.trans_eq ?_)
  push_cast
  ring

end CollatzConjecture.Ceiling.TiltedRecordUpper

namespace CollatzConjecture.Ceiling.TiltedRecordUpper
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure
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

noncomputable def coutilTwo (S : Finset ℕ) := S.filter fun x => x%3 = 2

def coutilPeriod (r a U : ℕ) := Ico (3*(2^r*a)) (3*(2^r*(a+U)))

lemma coutil_two (r a U : ℕ) (g : ℕ → ℕ → Prop) :
    ((coutilTwo ((coutilPeriod r a U).filter fun x =>
      g (shortcutOddCount r x) (shortcutStep^[r] x))).card:ℝ) ≤
    trackSum r 1 2 a U (fun j z => flag (g j z)) := by
  simp only [trackSum,pow_one,flag,sum_boole]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun x => x/3) ?_ ?_
  · intro x l
    obtain ⟨m,h⟩ := mem_filter.mp l
    obtain ⟨n,d⟩ := mem_filter.mp m
    have := mem_Ico.mp n
    refine mem_filter.mpr ⟨mem_Ico.mpr ?_,?_⟩
    · change 2^r*a ≤ x/3 ∧ x/3 < 2^r*(a+U)
      omega
    change g (shortcutOddCount r (3*(x/3)+2)) (shortcutStep^[r] (3*(x/3)+2))
    rwa [show 3*(x/3)+2=x by omega]
  intro x p y q e
  have f := (mem_filter.mp p).2
  have h := (mem_filter.mp q).2
  change x/3=y/3 at e
  omega

def CoutilErase (D : ℕ) (C : ℝ) :=
  ∀ r a U : ℕ, D ≤ r → 0 < U → ∀ g : ℕ → ℕ → Prop,
  let S := (coutilPeriod r a U).filter fun x => g (shortcutOddCount r x) (shortcutStep^[r] x)
  3*((coutilTwo S).card:ℝ) ≤ S.card + (C/(r:ℝ)^4*U+36)*2^r

lemma coutil_erase :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧ CoutilErase D C := by
  obtain ⟨D,C,d,h,v⟩ := track_erase 4
  refine ⟨D,3*C,d,by positivity,?_⟩
  intro r a U p l g S
  let F := fun j y => flag (g j y)
  have f := v r 1 2 a U 1 (d.trans_le p) (by omega) l le_rfl (by decide) F
    (by intro j y;unfold F flag;split <;> norm_num)
  have z : trackFull r 1 a U F = S.card := by
    simp only [trackFull,pow_one,F,flag,sum_boole,S,coutilPeriod]
  rw [z] at f
  have b : ((coutilTwo S).card:ℝ) ≤ trackSum r 1 2 a U F := coutil_two r a U g
  have e := (abs_le.mp f).2
  norm_num only [Nat.cast_one,pow_one] at e
  rw [mul_div_assoc 3 C]
  linarith only [b,e]

end CollatzConjecture.Ceiling.TiltedRecordUpper

namespace CollatzConjecture.Ceiling.TiltedRecordUpper
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure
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

lemma coutil_align (r a U : ℕ) :
    coutilBlock r a U = coutilPeriod r (2^(149*r)*a) (2^(149*r)*U) := by
  unfold coutilBlock coutilPeriod
  rw [← mul_add,← mul_assoc (2^r),← mul_assoc (2^r),← pow_add,
    show r+149*r=150*r by omega]
  simp only [mul_assoc]

lemma CoutilErase.block (v : CoutilErase D B) (p : D ≤ r) (l : 0 < U)
    (a t q y : ℕ) (C : ℝ) :
    let S := (coutilBlock r a U).filter (CoutilLite C t q r y)
    3*((coutilTwo S).card:ℝ) ≤ S.card + B/(r:ℝ)^4*2^(150*r)*U + 36*2^r := by
  intro S
  have b := v r (2^(149*r)*a) (2^(149*r)*U) p (by positivity) (CoutilRead C t q r y)
  dsimp only at b
  rw [← coutil_align] at b
  refine b.trans_eq ?_
  push_cast
  change ((S.card:ℝ)+_) = _
  rw [show 150*r=149*r+r by omega,pow_add]
  ring

lemma coutil_mask (g : CoutilSlope C) (h : 150*r ≤ t) (v : CoutilErase D B)
    (p : D ≤ r) (l : 0 < U) (s : coutilCell C t q y ⊆ coutilBlock r a U) :
    3*((coutilTwo (coutilCell C t q y)).card:ℝ) ≤ (coutilCell C t q y).card +
      (3/(2:ℝ)^(6*r)+ B/(r:ℝ)^4)*2^(150*r)*U + 36*2^r := by
  let S := (coutilBlock r a U).filter (CoutilLite C t q r y)
  let A := (coutilBlock r a U).filter (CoutilRich r)
  have f : coutilCell C t q y ⊆ S := by
    intro x z
    exact mem_filter.mpr ⟨s z,(coutil_cell.mp z).lite (by omega)⟩
  have d : S ⊆ coutilCell C t q y ∪ A := by
    intro x z
    obtain ⟨i,j⟩ := mem_filter.mp z
    rcases lt_or_ge (93*r) (shortcutOddCount (150*r) x) with b|b
    · exact mem_union_right _ (mem_filter.mpr ⟨i,b⟩)
    exact mem_union_left _ (coutil_cell.mpr (j.full g h b))
  have m : (S.card:ℝ) ≤ (coutilCell C t q y).card+(A.card:ℝ) :=
    by exact_mod_cast (card_le_card d).trans (card_union_le ..)
  have e : (A.card:ℝ) ≤ 3/(2:ℝ)^(6*r)*2^(150*r)*U := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact coutil_rich r a U
  have u := Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card (filter_subset_filter (fun x => x%3=2) f))
  have b : 3*((coutilTwo S).card:ℝ) ≤ S.card + B/(r:ℝ)^4*2^(150*r)*U + 36*2^r :=
    v.block p l a t q y C
  unfold coutilTwo at b ⊢
  linarith only [m,e,u,b]

end CollatzConjecture.Ceiling.TiltedRecordUpper

namespace CollatzConjecture.Ceiling.TiltedRecordUpper
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure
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

lemma coutil_crude (g : CoutilSlope C) (t q y : ℕ) :
    3*((coutilTwo (coutilCell C t q y)).card:ℝ) ≤
    3*(1/(1-C)+2)*coutilR t q := by
  let S := coutilCell C t q y
  have p := sub_pos.mpr g.short
  have f := coutil_pos t q
  rcases S.eq_empty_or_nonempty with h|h
  · rw [show coutilCell C t q y=∅ from h]
    simp only [coutilTwo,filter_empty,card_empty,Nat.cast_zero,mul_zero]
    positivity
  obtain ⟨x,u⟩ := h
  have r := (coutil_cell.mp u).one g
  obtain ⟨a,U,_,s,b⟩ := coutil_box S (coutilR t q*y) (1/(1-C)*coutilR t q)
    (show 0<(1:ℕ) by decide) (by positivity) (fun _ m => (coutil_cell.mp m).span g)
  have z := Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card (show coutilTwo S ⊆ _ from (filter_subset ..).trans s))
  rw [Nat.card_Ico,one_mul,one_mul,Nat.add_sub_cancel_left] at z
  norm_num only [Nat.cast_one,one_mul] at b
  change 3*((coutilTwo S).card:ℝ) ≤ _
  linarith only [r,z,b]

lemma coutil_mask_rate (g : CoutilSlope C) (h : 150*r ≤ t) (v : CoutilErase D B)
    (d : 0 < D) (b : 0 < B) (p : D ≤ r) (y : ℕ) (u : (2:ℝ)^(300*r) ≤ coutilR t q) :
    3*((coutilTwo (coutilCell C t q y)).card:ℝ) ≤ (coutilCell C t q y).card +
      ((3+B)*(1/(1-C)+6)+36)/(r:ℝ)^4*coutilR t q := by
  let S := coutilCell C t q y
  have j := sub_pos.mpr g.short
  have w := coutil_pos t q
  have e := d.trans_le p
  obtain ⟨a,U,l,s,m⟩ := coutil_box S (coutilR t q*y) (1/(1-C)*coutilR t q)
    (show 0<3*2^(150*r) by positivity) (by positivity) (fun _ a => (coutil_cell.mp a).span g)
  push_cast at m
  have z : (2:ℝ)^(150*r) ≤ coutilR t q :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 150*r ≤ 300*r)).trans u
  have a₀ : (2:ℝ)^(150*r)*U ≤ (1/(1-C)+6)*coutilR t q := by
    linarith only [m,z,show 0 ≤ (2:ℝ)^(150*r)*U by positivity]
  have z₁ : (r:ℝ)^4 ≤ 2^(4*r) := by
    rw [Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le) _
  have f : (r:ℝ)^4 ≤ 2^(6*r) :=
    z₁.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have a₁ : 36*(2:ℝ)^r ≤ 36/(r:ℝ)^4*coutilR t q := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (mul_le_mul_of_nonneg_left z₁ (by positivity : 0 ≤ (2:ℝ)^r)).trans ?_
    rw [← pow_add]
    exact (pow_le_pow_right₀ (by norm_num) (by omega : r+4*r ≤ 300*r)).trans u
  have a₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) (by positivity) f
  refine (coutil_mask g h v p l s).trans ?_
  have a₃ := mul_le_mul (add_le_add_left a₂ (B/(r:ℝ)^4)) a₀
    (by positivity) (by positivity)
  rw [add_assoc,mul_assoc (3/(2:ℝ)^(6*r)+ B/(r:ℝ)^4)]
  exact add_le_add_right ((add_le_add a₃ a₁).trans_eq (by ring)) _

end CollatzConjecture.Ceiling.TiltedRecordUpper

namespace CollatzConjecture.Ceiling.TiltedRecordUpper
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure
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

lemma CoutilSlope.scale (g : CoutilSlope C) (m : ℕ) :
    ∃ K : ℕ, 150 ≤ K ∧ ∀ t q y x, CoutilAt C t q y x →
    (2:ℝ)^(m*(t/K)) ≤ coutilR t q := by
  obtain ⟨i,u⟩ := exists_pow_lt_of_lt_one (show (0:ℝ)<1/2^m by positivity) g.short
  let K := i+150
  have b : C^K ≤ (1:ℝ)/2^m := (pow_le_pow_of_le_one g.pos.le g.short.le
    (by unfold K;omega : i ≤ K)).trans u.le
  refine ⟨K,by unfold K;omega,?_⟩
  intro t q y x f
  let r := t/K
  have e : C^t ≤ 1/(2:ℝ)^(m*r) := by
    refine (pow_le_pow_of_le_one g.pos.le g.short.le (Nat.mul_div_le t K)).trans ?_
    rw [pow_mul,pow_mul,← one_div_pow]
    exact pow_le_pow_left₀ (pow_nonneg g.pos.le _) b _
  have z := f.large.trans (mul_le_mul_of_nonneg_right e (coutil_pos ..).le)
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul] at z
  exact z

lemma coutil_shrink (h : 0 < K) (l : 0 < t/K) (v : 0 < B) :
    B/((t/K:ℕ):ℝ)^4 ≤ B*(2*K)^4/((t:ℝ)+1)^4 := by
  have a : t+1 ≤ 2*K*(t/K) := calc
    _ ≤ K*(t/K+1) := Nat.lt_mul_div_succ t h
    _ ≤ K*(t/K+t/K) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have b : (t:ℝ)+1 ≤ 2*K*((t/K:ℕ):ℝ) := by exact_mod_cast a
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc B,← mul_pow]
  gcongr

lemma coutil_small (g : CoutilSlope C) (h : 0 < K) (e : t/K < D) (q y : ℕ) :
    3*((coutilTwo (coutilCell C t q y)).card:ℝ) ≤
    3*(1/(1-C)+2)*((D:ℝ)*K)^4/((t:ℝ)+1)^4*coutilR t q := by
  have u : (t:ℝ)+1 ≤ (D:ℝ)*K := by
    exact_mod_cast (show t+1 ≤ D*K from (Nat.div_lt_iff_lt_mul h).mp e)
  have f := sub_pos.mpr g.short
  refine (coutil_crude g t q y).trans (mul_le_mul_of_nonneg_right ?_ (coutil_pos ..).le)
  rw [le_div_iff₀ (by positivity)]
  gcongr

end CollatzConjecture.Ceiling.TiltedRecordUpper

namespace CollatzConjecture.Ceiling.TiltedRecordUpper
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure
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

def CoutilEquity (C B : ℝ) :=
  ∀ t q y : ℕ, 3*((coutilTwo (coutilCell C t q y)).card:ℝ) ≤
    (coutilCell C t q y).card + B/((t:ℝ)+1)^4*coutilR t q

/-- On each history cell, one third for the odd predecessor, up to a
summable relative charge on the scale 2^t / 3^q. The bound is uniform
in the endpoint y, with no relation required between t and log y. -/
theorem coutil_equity (g : CoutilSlope C) :
    ∃ B, 0 < B ∧ CoutilEquity C B := by
  obtain ⟨D,B,d,b,a⟩ := coutil_erase
  obtain ⟨K,h,w⟩ := g.scale 300
  have v := sub_pos.mpr g.short
  let L := 3*(1/(1-C)+2)*((D:ℝ)*K)^4
  let G := (3+B)*(1/(1-C)+6)+36
  have p : 0 < K := by omega
  have l : 0 < L := by unfold L; positivity
  have z : 0 < G := by unfold G; positivity
  refine ⟨max L (G*(2*K)^4),by positivity,?_⟩
  intro t q y
  have u := coutil_pos t q
  rcases (coutilCell C t q y).eq_empty_or_nonempty with e|e
  · rw [e]
    simp only [coutilTwo,filter_empty,card_empty,Nat.cast_zero,mul_zero,zero_add]
    positivity
  rcases lt_or_ge (t/K) D with i|i
  · refine (coutil_small g p i q y).trans ?_
    apply le_add_of_nonneg_of_le (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left L _) (by positivity)) u.le
  obtain ⟨x,f⟩ := e
  have j := (Nat.mul_le_mul_right (t/K) h).trans (Nat.mul_div_le t K)
  refine (coutil_mask_rate g j a d b i y (w t q y x (coutil_cell.mp f))).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    ((coutil_shrink p (d.trans_le i) z).trans (div_le_div_of_nonneg_right
      (le_max_right L _) (by positivity))) u.le) _

end CollatzConjecture.Ceiling.TiltedRecordUpper

namespace CollatzConjecture.Ceiling.TiltedRecordUpper
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure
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

lemma CoutilAt.tail (a : CoutilAt C (t+1) q y x) :
    CoutilAt C t (shortcutOddCount t (T x)) y (T x) ∧ shortcutOddCount t (T x)+x%2 = q := by
  obtain ⟨e,b,h⟩ := a
  rw [Function.iterate_succ_apply] at e
  rw [shortcutOddCount_succ_mod] at b
  rw [Nat.add_comm] at h
  exact ⟨⟨e,rfl,h.skip (i:=1)⟩,b⟩

noncomputable def coutilEven (C : ℝ) (t q y : ℕ) :=
  (coutilCell C (t+1) q y).filter (fun x => x%2=0)

noncomputable def coutilOdd (C : ℝ) (t q y : ℕ) :=
  (coutilCell C (t+1) q y).filter (fun x => x%2≠0)

lemma coutil_even_card (C : ℝ) (t q y : ℕ) :
    (coutilEven C t q y).card ≤ (coutilCell C t q y).card := by
  refine card_le_card_of_injOn T ?_ ?_
  · intro x l
    obtain ⟨p,h⟩ := mem_filter.mp l
    obtain ⟨a,b⟩ := (coutil_cell.mp p).tail
    rw [h,add_zero] at b
    exact coutil_cell.mpr (b ▸ a)
  intro x p z w v
  have a := (mem_filter.mp p).2
  have b := (mem_filter.mp w).2
  rw [T,ite_eq_left (Nat.even_iff.mpr a),T,ite_eq_left (Nat.even_iff.mpr b)] at v
  omega

lemma coutil_odd_card (C : ℝ) (t q y : ℕ) :
    (coutilOdd C t (q+1) y).card ≤ (coutilTwo (coutilCell C t q y)).card := by
  refine card_le_card_of_injOn T ?_ ?_
  · intro x l
    obtain ⟨p,h⟩ := mem_filter.mp l
    obtain ⟨a,b⟩ := (coutil_cell.mp p).tail
    have e : shortcutOddCount t (T x)=q := by omega
    refine mem_filter.mpr ⟨coutil_cell.mpr (e ▸ a),?_⟩
    have d := T_odd (show Odd x from Nat.odd_iff.mpr (by omega))
    omega
  intro x p z w v
  have a := (mem_filter.mp p).2
  have b := (mem_filter.mp w).2
  have c := T_odd (show Odd x from Nat.odd_iff.mpr (by omega))
  have d := T_odd (show Odd z from Nat.odd_iff.mpr (by omega))
  omega

lemma coutil_odd_zero (C : ℝ) (t y : ℕ) : coutilOdd C t 0 y = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  intro x p
  obtain ⟨a,b⟩ := mem_filter.mp p
  have h := (coutil_cell.mp a).tail.2
  omega

lemma coutil_even_top (C : ℝ) (t y : ℕ) : coutilEven C t (t+1) y = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  intro x p
  obtain ⟨a,b⟩ := mem_filter.mp p
  have h := (coutil_cell.mp a).tail.2
  have u := shortcutOddCount_le t (T x)
  omega

end CollatzConjecture.Ceiling.TiltedRecordUpper

namespace CollatzConjecture.Ceiling.TiltedRecordUpper
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure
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

lemma coutil_shift_row (C : ℝ) (t y : ℕ) (f : ℕ → ℝ) (h : ∀ i, 0 ≤ f i) :
    (∑ q ∈ range (t+1+1), f q*(coutilCell C (t+1) q y).card) ≤
    ∑ q ∈ range (t+1),
      (f q*(coutilCell C t q y).card + f (q+1)*(coutilTwo (coutilCell C t q y)).card) := by
  have a (q : ℕ) : ((coutilCell C (t+1) q y).card:ℝ) =
      (coutilEven C t q y).card + ((coutilOdd C t q y).card:ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=coutilCell C (t+1) q y)
      (fun x => x%2=0)).symm
  simp only [a,mul_add,sum_add_distrib]
  rw [sum_range_succ (fun q => f q*(coutilEven C t q y).card),
      sum_range_succ' (fun q => f q*(coutilOdd C t q y).card),
      coutil_even_top,coutil_odd_zero,card_empty,Nat.cast_zero,mul_zero,mul_zero,add_zero,add_zero]
  exact add_le_add (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (coutil_even_card ..)) (h q))
    (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (coutil_odd_card ..)) (h _))

lemma coutil_spend {V₀ : ℝ} (u : 0 < U₀) (x : 0 < X) (v : 0 ≤ V₀) (b : 0 ≤ B)
    (h : 3*Z ≤ V₀ + B*X) :
    coutilW U₀ (2*X)*V₀ + coutilW U₀ (2*X/3)*Z +
      (if X ≤ U₀ then 1/(30*U₀) else 0)*V₀ ≤ coutilW U₀ X*V₀ + B := by
  have a := coutil_price_range u (show 0 < 2*X/3 by positivity)
  have f := mul_le_mul_of_nonneg_left h a.1
  have l := mul_le_mul_of_nonneg_right (coutil_step u x) v
  have e := mul_le_mul_of_nonneg_left a.2 b
  linarith only [f,l,e,b]

noncomputable def coutilEnergy (C U₀ : ℝ) (y t : ℕ) :=
  ∑ q ∈ range (t+1), coutilW U₀ (coutilR t q)*(coutilCell C t q y).card

noncomputable def coutilPay (C U₀ : ℝ) (y t : ℕ) :=
  ∑ q ∈ range (t+1),
    (if coutilR t q ≤ U₀ then 1/(30*U₀) else 0)*(coutilCell C t q y).card

end CollatzConjecture.Ceiling.TiltedRecordUpper

namespace CollatzConjecture.Ceiling.TiltedRecordUpper
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure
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

lemma coutil_energy_nonneg (u : 0 < U₀) (C : ℝ) (y t : ℕ) :
    0 ≤ coutilEnergy C U₀ y t :=
  sum_nonneg fun _ _ => mul_nonneg (coutil_price_range u (coutil_pos ..)).1 (Nat.cast_nonneg _)

lemma coutil_start (u : 0 < U₀) (C : ℝ) (y : ℕ) :
    coutilEnergy C U₀ y 0 ≤ 1 := by
  have v : coutilCell C 0 0 y ⊆ {y} := fun x h =>
    mem_singleton.mpr (coutil_cell.mp h).1
  have a : ((coutilCell C 0 0 y).card:ℝ) ≤ 1 := by
    exact_mod_cast (card_le_card v).trans_eq (card_singleton _)
  have f := coutil_price_range u (coutil_pos 0 0)
  rw [coutilEnergy,zero_add,sum_range_one]
  exact (mul_le_mul_of_nonneg_left (a.trans_eq (by norm_num [coutilR] : (1:ℝ) = coutilR 0 0))
    f.1).trans f.2

theorem CoutilEquity.row (v : CoutilEquity C B) (b : 0 < B) (u : 0 < U₀) (y t : ℕ) :
    coutilEnergy C U₀ y (t+1) + coutilPay C U₀ y t ≤
      coutilEnergy C U₀ y t + B*(1/((t:ℝ)+1)^3) := by
  have h := coutil_shift_row C t y (fun q => coutilW U₀ (coutilR (t+1) q))
    (fun q => (coutil_price_range u (coutil_pos ..)).1)
  have m : B*(1/((t:ℝ)+1)^3) = ∑ _q ∈ range (t+1), B/((t:ℝ)+1)^4 := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  refine (add_le_add_left h (coutilPay C U₀ y t)).trans ?_
  rw [coutilPay,coutilEnergy,m,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum ?_
  intro q _
  rw [coutil_odd,coutil_even]
  exact coutil_spend u (coutil_pos ..) (Nat.cast_nonneg _) (by positivity) (v t q y)

lemma coutil_sum_error :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ, (∑ i ∈ range t, 1/((i:ℝ)+1)^3) ≤ B := by
  let f := fun t : ℕ => 1/((t:ℝ)+1)^3
  have h : Summable f := by
    simpa only [f,Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))
  have p : 0 ≤ ∑' i, f i := tsum_nonneg fun _ => by unfold f;positivity
  exact ⟨(∑' i, f i)+1,by positivity,fun t =>
    (h.sum_le_tsum (range t) (fun _ _ => by unfold f;positivity)).trans (by linarith)⟩

end CollatzConjecture.Ceiling.TiltedRecordUpper

namespace CollatzConjecture.Ceiling.TiltedRecordUpper
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure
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

/-- The two transitions cost exactly one averaged row plus its
summable errors. No limit in the time cutoff is needed. -/
theorem coutil_pay (g : CoutilSlope C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (U₀ : ℝ), 0 < U₀ → ∀ y t : ℕ,
    (∑ i ∈ range t, coutilPay C U₀ y i) ≤ B := by
  obtain ⟨A,p,v⟩ := coutil_equity g
  obtain ⟨B,h,a⟩ := coutil_sum_error
  refine ⟨1+A*B,by positivity,?_⟩
  intro U₀ u y t
  have f : ∀ i : ℕ, coutilPay C U₀ y i ≤
      coutilEnergy C U₀ y i - coutilEnergy C U₀ y (i+1) + A*(1/((i:ℝ)+1)^3) := by
    intro i
    linarith only [v.row p u y i]
  refine (sum_le_sum (s:=range t) (fun i _ => f i)).trans ?_
  rw [sum_add_distrib,sum_range_sub',← mul_sum]
  exact add_le_add ((sub_le_self _ (coutil_energy_nonneg u C y t)).trans (coutil_start u C y))
    (mul_le_mul_of_nonneg_left (a t) p.le)

noncomputable def CoutilBelow (C U₀ : ℝ) (t q y : ℕ) :=
  if coutilR t q ≤ U₀ then coutilCell C t q y else ∅

lemma coutil_below (u : 0 < U₀) (C : ℝ) (t y : ℕ) :
    (((range (t+1)).biUnion fun q => CoutilBelow C U₀ t q y).card:ℝ) ≤
      30*U₀*coutilPay C U₀ y t := by
  have w := Nat.cast_le (α:=ℝ) |>.mpr
    (card_biUnion_le (s:=range (t+1)) (t:=fun q => CoutilBelow C U₀ t q y))
  rw [Nat.cast_sum] at w
  refine w.trans ?_
  rw [coutilPay,mul_sum]
  refine sum_le_sum ?_
  intro q _
  unfold CoutilBelow
  split_ifs
  · exact le_of_eq (by field_simp)
  simp

theorem coutil_ledger (g : CoutilSlope C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (U₀ : ℝ), 0 < U₀ → ∀ y D : ℕ,
    (((range D).biUnion fun t =>
       (range (t+1)).biUnion fun q => CoutilBelow C U₀ t q y).card:ℝ) ≤ B*U₀ := by
  obtain ⟨B,b,v⟩ := coutil_pay g
  refine ⟨30*B,by positivity,?_⟩
  intro U₀ u y D
  refine ((Nat.cast_le (α:=ℝ)).mpr (card_biUnion_le ..)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun t _ => coutil_below u C t y).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (v U₀ u y D) (by positivity : 0 ≤ 30*U₀)).trans_eq (by ring)

end CollatzConjecture.Ceiling.TiltedRecordUpper

namespace CollatzConjecture.Ceiling.TiltedRecordUpper
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure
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

def CoutilVisit (C : ℝ) (y x : ℕ) :=
  ∃ t : ℕ, T^[t] x = y ∧ CoutilPath C t x

lemma coutil_horizon (s : ∀ x ∈ S, CoutilVisit C y x) :
    ∃ D, ∀ x ∈ S, ∃ t < D, T^[t] x = y ∧ CoutilPath C t x := by
  refine Eventually.exists ((eventually_all_finset S).mpr ?_ : ∀ᶠ D in atTop,
    ∀ x ∈ S, ∃ t < D, T^[t] x = y ∧ CoutilPath C t x)
  intro x p
  obtain ⟨t,a⟩ := s x p
  filter_upwards [eventually_gt_atTop t] with D l
  exact ⟨t,l,a⟩

lemma CoutilAt.upper (g : CoutilSlope C) (h : CoutilAt C t q y x)
    (u : x ≤ N) (p : 0 < y) (l : 2*(1/(1-C)) ≤ (y:ℝ)) :
    coutilR t q ≤ 2*N/(y:ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  have w : (x:ℝ) ≤ N := by exact_mod_cast u
  linarith only [(h.span g).2,w,mul_le_mul_of_nonneg_right l (coutil_pos t q).le]

theorem coutil_visit (g : CoutilSlope C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N y : ℕ), 0 < y → ∀ S : Finset ℕ,
    S ⊆ Icc 1 N → (∀ x ∈ S, CoutilVisit C y x) → (S.card:ℝ)*y ≤ B*N := by
  obtain ⟨B,b,v⟩ := coutil_ledger g
  have p := sub_pos.mpr g.short
  let L := 2*(1/(1-C))
  have a : 0 < L := by unfold L; positivity
  refine ⟨max L (2*B),by positivity,?_⟩
  intro N y u S s w
  have j : (S.card:ℝ) ≤ N := by
    exact_mod_cast (card_le_card s).trans_eq (by rw [Nat.card_Icc,Nat.add_sub_cancel])
  rcases N.eq_zero_or_pos with rfl|e
  · rw [Nat.cast_zero] at j ⊢
    rw [le_antisymm j (Nat.cast_nonneg _),zero_mul,mul_zero]
  rcases le_total (y:ℝ) L with i|i
  · rw [mul_comm]
    exact mul_le_mul (i.trans (le_max_left ..)) j (by positivity) (by positivity)
  obtain ⟨D,r⟩ := coutil_horizon w
  have d := v (2*N/y) (by positivity) y D
  have f : S ⊆ (range D).biUnion fun t =>
       (range (t+1)).biUnion fun q => CoutilBelow C (2*N/y) t q y := by
    intro x h
    obtain ⟨t,o,z,k⟩ := r x h
    let q := shortcutOddCount t x
    have m : CoutilAt C t q y x := ⟨z,rfl,k⟩
    refine mem_biUnion.mpr ⟨t,mem_range.mpr o,mem_biUnion.mpr ⟨q,
      mem_range.mpr (Nat.lt_succ_of_le (shortcutOddCount_le ..)),?_⟩⟩
    rw [CoutilBelow,ite_eq_left (m.upper g (mem_Icc.mp (s h)).2 u i)]
    exact coutil_cell.mpr m
  have t := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card f)).trans d
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at t
  exact t.trans ((le_of_eq (by ring : B*(2*N) = 2*B*N)).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)))

end CollatzConjecture.Ceiling.TiltedRecordUpper

namespace CollatzConjecture.Ceiling.TiltedRecordUpper
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock ProgressionErasure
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

lemma CoutilPath.widen (v : CoutilPath C t x) (p : 0 < C) (h : C ≤ X) :
    CoutilPath X t x :=
  fun i a => (v i a).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ p.le h _) (coutil_pos ..).le)

def CoutilAny (C : ℝ) (y x : ℕ) :=
  ∃ (ρ : ℝ) (P : ℕ → Prop) (W₀ : ℕ → ℕ → Prop) (t : ℕ),
    0 < ρ ∧ ρ ≤ C ∧ CamletRule W₀ ∧ CamletFirst ρ P W₀ t x y

lemma coutil_choose (d : C < 1) :
    ∃ G, C ≤ G ∧ CoutilSlope G := by
  let G := max C (1023/1024)
  have f : (1023/1024:ℝ) ≤ G := le_max_right ..
  have r : 1/2 ≤ (1023/1024:ℝ)^150 := by
    have a := one_add_mul_le_pow (show (-2:ℝ) ≤ -1/1024 by norm_num) 150
    rw [show (1:ℝ)+ -1/1024=1023/1024 by norm_num] at a
    norm_num only [Nat.cast_ofNat] at a
    linarith only [a]
  exact ⟨G,le_max_left ..,by linarith only [f],max_lt d (by norm_num),
    r.trans (pow_le_pow_left₀ (by norm_num) f _)⟩

/-- All choices of destinations and coherent horizons, even all the
slopes below a fixed ceiling, share a single exceptional-free estimate. -/
theorem coutil_target (d : C < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N y : ℕ), 0 < y → ∀ S : Finset ℕ,
    S ⊆ Icc 1 N → (∀ x ∈ S, CoutilAny C y x) → (S.card:ℝ)*y ≤ B*N := by
  obtain ⟨G,a,g⟩ := coutil_choose d
  obtain ⟨B,h,v⟩ := coutil_visit g
  refine ⟨B,h,?_⟩
  intro N y u S s w
  refine v N y u S s ?_
  intro x r
  obtain ⟨ρ,P,W₀,t,p,z,j,e⟩ := w x r
  exact ⟨t,e.endpt,(coutil_first j p (z.trans_lt d) e u).widen p (z.trans a)⟩

theorem coutil_cost (d : C < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) (S A : Finset ℕ), S ⊆ Icc 1 N →
    (∀ x ∈ S, ∃ y ∈ A, 0 < y ∧ CoutilAny C y x) →
    (S.card:ℝ) ≤ B*N*targetFee A := by
  obtain ⟨B,b,v⟩ := coutil_target d
  refine ⟨B,b,?_⟩
  intro N S A s p
  let f := fun y => S.filter fun x => 0 < y ∧ CoutilAny C y x
  have t : S ⊆ A.biUnion f := by
    intro x h
    obtain ⟨y,e,g⟩ := p x h
    exact mem_biUnion.mpr ⟨y,e,mem_filter.mpr ⟨h,g⟩⟩
  refine ((Nat.cast_le (α:=ℝ)).mpr ((card_le_card t).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum,targetFee,mul_sum]
  refine sum_le_sum ?_
  intro y _
  rcases y.eq_zero_or_pos with rfl|u
  · simp [f]
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact v N y u (f y) ((filter_subset ..).trans s) (fun _ m => (mem_filter.mp m).2.2)

end CollatzConjecture.Ceiling.TiltedRecordUpper
