import Collatz.Community.Ledger.IntegerEntryTrace
import Collatz.Community.Ledger.JointGridLaw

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
# A finite first-entrance estimate from the initial bit length

Based on Section 3 of Eric Hou n-470c81cb72. His full paper
estimate (1) is stronger in both exponent and uniformity. This
file proves a finite version with constants using the project
shortcut and parity moments. No marked mixing assumption.

Let 150 <= h, 2^h <= N, 2*N <= 2^L. Pick x in [N,2*N).
The entrance is the first shortcut value STRICTLY below 2^h.
For ANY set B of possible endpoints, the fraction missing the
entrance by date 150*L or entering B by that date is at most

   6*(150*L+1)^2 * (2*|B|/2^h + 310/2^(6*floor(h/150))).

* RecordAt.odd_le and record_width: at fixed date t and new
  minimum y>3t, the odd count in the starting octave is unique.
  All cases give a single width bound including y<=3t.
* records_charge counts all these sources using the sum of
  reciprocals of the permitted new minima.
* short_or_slow finds a first entrance or a rare new minimum
  by date 150*L. slow_total charges all those rare sites together.
* first_entrance_count gives the bound. upper_marks_count
  applies to any predicate respecting steps above the threshold.

The estimate loses two powers of L. It does not by itself
control the natural density for a fixed h or either open step.
-/

namespace CollatzConjecture.Ceiling.PassageCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk JointGridLaw IntegerTritTrace IntegerEntryTrace
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma factor_fee (v : K < x) : 1-factor x ≤ 1/((K:ℝ)+1) := by
  by_cases a : Odd x
  · have e : 1-factor x = 1/(3*(x:ℝ)+1) := by
      rw [factor,ite_eq_left a]
      field_simp
      ring
    rw [e]
    exact one_div_le_one_div_of_le (by positivity)
      (by have := Nat.cast_lt (α:=ℝ) |>.mpr v;linarith)
  rw [factor,ite_eq_right a,sub_self]
  positivity

end CollatzConjecture.Ceiling.PassageCount

namespace CollatzConjecture.Ceiling.PassageCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk JointGridLaw IntegerTritTrace IntegerEntryTrace
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma step_floor (x : ℕ) : x ≤ 2*T x := by
  rcases Nat.even_or_odd x with e|o
  · rw [T,ite_eq_left e]
    have := Nat.even_iff.mp e
    omega
  rw [T_odd o]
  omega

end CollatzConjecture.Ceiling.PassageCount

namespace CollatzConjecture.Ceiling.PassageCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk JointGridLaw IntegerTritTrace IntegerEntryTrace
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma local_large_power (z : 100 < x) :
    (2 * T x)^5 ≤ 2^(8*(x%2)) * x^5 := by
  rcases Nat.even_or_odd x with e|o
  · have g : 2 * T x = x := by simp only [T,ite_eq_left e];rw [Nat.even_iff] at e;omega
    rw [g,Nat.even_iff.mp e]
    simp
  rw [T_odd o,Nat.odd_iff.mp o]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (100:ℕ)^5)
  calc
    _ = (100 * (3*x+1))^5 := by rw [mul_pow]
    _ ≤ (301*x)^5 := Nat.pow_le_pow_left (by omega) _
    _ = 301^5*x^5 := mul_pow ..
    _ ≤ (100^5 * 2^(8*1))*x^5 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := mul_assoc ..

lemma local_orbit_power (t : ℕ) (p : ∀ i < t, 100 < T^[i] x) :
    (2^t * T^[t] x)^5 ≤ 2^(8 * odds t x) * x^5 := by
  induction t generalizing x with
  | zero => simp [show odds 0 x = 0 from rfl]
  | succ t ih =>
    have q := ih (x:=T x) (fun i l => by rw [← Function.iterate_succ_apply];exact p _ (by omega))
    have r := local_large_power (x:=x) (p 0 (Nat.succ_pos t))
    rw [odds_succ',Function.iterate_succ_apply T]
    change _ ≤ 2^(8 * (x%2 + odds t (T x))) * x^5
    calc
      _ = 2^5 * (2^t * T^[t] (T x))^5 := by rw [pow_succ' (2:ℕ) t,mul_assoc,mul_pow]
      _ ≤ 2^5 * (2^(8*odds t (T x)) * (T x)^5) := Nat.mul_le_mul_left _ q
      _ = 2^(8 * odds t (T x)) * (2 * T x)^5 := by rw [mul_pow]; ring
      _ ≤ 2^(8 * odds t (T x)) * (2^(8*(x%2)) * x^5) := Nat.mul_le_mul_left _ r
      _ = _ := by rw [Nat.mul_add,pow_add];ring

end CollatzConjecture.Ceiling.PassageCount

namespace CollatzConjecture.Ceiling.PassageCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk JointGridLaw IntegerTritTrace IntegerEntryTrace
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma fee_affine (x : ℕ) :
    factor x * (2*(T x:ℝ)) = 3^(x%2)*(x:ℝ) := by
  rcases Nat.even_or_odd x with e|o
  · have g : 2 * T x = x := by simp only [T,ite_eq_left e];rw [Nat.even_iff] at e;omega
    rw [factor,ite_eq_right (Nat.not_odd_iff_even.mpr e),Nat.even_iff.mp e,pow_zero,one_mul,
      one_mul]
    exact_mod_cast g
  have v : 2*(T x:ℝ) = 3*x+1 := by exact_mod_cast T_odd o
  rw [factor,ite_eq_left o,Nat.odd_iff.mp o,pow_one,v]
  field_simp

lemma fee_numerator (x t : ℕ) :
    pathWeight x t * (2^t * (T^[t] x:ℝ)) = 3^(odds t x)*(x:ℝ) := by
  induction t generalizing x with
  | zero => simp [pathWeight,odds]
  | succ t ih =>
    rw [pathWeight,Function.iterate_succ_apply,odds_succ',pow_succ' (2:ℝ) t,pow_add]
    change factor x * pathWeight (T x) t * (2 * 2^t * (T^[t] (T x):ℝ)) =
      3^(x%2)*3^(odds t (T x))*(x:ℝ)
    calc
      _ = factor x * 2 * (pathWeight (T x) t * (2^t * (T^[t] (T x):ℝ))) := by ring
      _ = 3^(odds t (T x))*(factor x * (2*(T x:ℝ))) := by rw [ih];ring
      _ = _ := by rw [fee_affine];ring

end CollatzConjecture.Ceiling.PassageCount

namespace CollatzConjecture.Ceiling.PassageCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk JointGridLaw IntegerTritTrace IntegerEntryTrace
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S B : Finset ℕ} {P : ℕ → Prop} {k d b D h : ℕ}

/-!
## A quantitative reverse estimate for a strict prefix minimum

The previous values may be far above the starting octave or
have returned to it many times. Only their lower bound matters.
Based on Section 3 of Eric Hou n-470c81cb72.
-/

def RecordAt (t x y : ℕ) := T^[t] x = y ∧ ∀ i < t, y < T^[i] x

lemma RecordAt.start (v : RecordAt t x y) : y ≤ x := by
  cases t with
  | zero => exact v.1.ge
  | succ t => exact (v.2 0 (Nat.succ_pos t)).le

lemma path_loss (v : ∀ i < t, y < T^[i] x) :
    (1-pathWeight x t) * (y:ℝ) ≤ t := by
  induction t generalizing x with
  | zero => simp [pathWeight]
  | succ t ih =>
    have u := ih (x:=T x) (fun i l => by rw [← Function.iterate_succ_apply];exact v _ (by omega))
    have l : y < x := v 0 (by omega)
    have a : (1-factor x)*(y:ℝ) ≤ 1 := by
      have g := (le_div_iff₀ (by positivity)).mp (factor_fee l)
      linarith only [g,factor_le x]
    have b := mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr (factor_le x))
      (Nat.cast_nonneg (α:=ℝ) y)) (path_range (T x) t).2
    rw [pathWeight,Nat.cast_succ]
    linarith only [a,b,u]

lemma RecordAt.scale (v : RecordAt t x y) :
    3^(odds t x)*(x:ℝ) = pathWeight x t * (2^t * (y:ℝ)) := by
  rw [← fee_numerator,v.1]

lemma RecordAt.large (v : RecordAt t x y) (l : 3*t < y) : 2 < 3*pathWeight x t := by
  have g : 3*(t:ℝ) < y := by exact_mod_cast l
  have a : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  apply lt_of_mul_lt_mul_right _ a.le
  linarith only [path_loss v.2,g]

end CollatzConjecture.Ceiling.PassageCount

namespace CollatzConjecture.Ceiling.PassageCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk JointGridLaw IntegerTritTrace IntegerEntryTrace
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S B : Finset ℕ} {P : ℕ → Prop} {k d b D h : ℕ}

lemma RecordAt.odd_le (f : RecordAt t x y) (g : RecordAt t z y)
    (u : x ≤ 2*z) (q : 3*t < y) : odds t z ≤ odds t x := by
  by_contra! h
  have v : (3:ℝ)^(odds t x+1) ≤ 3^odds t z := pow_le_pow_right₀ (by norm_num) h
  have e : (x:ℝ) ≤ 2*z := by exact_mod_cast u
  have s : 3 * (3^(odds t x)*(x:ℝ)) ≤ 2 * (3^(odds t z)*(z:ℝ)) := by
    rw [pow_succ] at v
    linarith only [mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 3^(odds t x) by positivity),
      mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α:=ℝ) z)]
  rw [f.scale,g.scale,← mul_assoc,← mul_assoc (2:ℝ)] at s
  have p := le_of_mul_le_mul_right s (show (0:ℝ) < 2^t*y from
    mul_pos (by positivity) (by exact_mod_cast (show 0<y by omega)))
  linarith only [p,f.large q,(path_range z t).2]

theorem record_width (f : RecordAt t x y) (g : RecordAt t z y)
    (a : z ≤ 2*x) (b : x ≤ 2*z) :
    (y:ℝ)*z ≤ y*(x:ℝ) + 3*t*z := by
  rcases le_or_gt y (3*t) with u|u
  · have l : (y:ℝ) ≤ 3*t := by exact_mod_cast u
    exact (mul_le_mul_of_nonneg_right l (by positivity)).trans (le_add_of_nonneg_left (by positivity))
  have p := le_antisymm (f.odd_le g b u) (g.odd_le f a u)
  have e : pathWeight x t*(z:ℝ) = pathWeight z t*(x:ℝ) := by
    apply mul_right_cancel₀ (show (2:ℝ)^t*y ≠ 0 from
      (mul_pos (by positivity) (by exact_mod_cast (show 0<y by omega))).ne')
    rw [mul_right_comm,← f.scale,mul_right_comm (pathWeight z t),← g.scale,p]
    ring
  have l := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) x) (path_range z t).2
  rw [← e] at l
  linarith only [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) y),
    mul_le_mul_of_nonneg_right (path_loss f.2) (Nat.cast_nonneg (α:=ℝ) z),
    (by positivity : 0 ≤ (t:ℝ)*z)]

end CollatzConjecture.Ceiling.PassageCount

namespace CollatzConjecture.Ceiling.PassageCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk JointGridLaw IntegerTritTrace IntegerEntryTrace
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S B : Finset ℕ} {P : ℕ → Prop} {k d b D h : ℕ}

lemma record_count (v : S ⊆ Ico N (2*N)) (l : 0 < y)
    (e : ∀ x ∈ S, RecordAt t x y) :
    (S.card:ℝ) ≤ 6*(t+1)*N*(1/(y:ℝ)) := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero];positivity
  let a := S.min' h
  let b := S.max' h
  have m : a ∈ S := min'_mem S h
  have n : b ∈ S := max'_mem S h
  have u := mem_Ico.mp (v m)
  have f := mem_Ico.mp (v n)
  have p : a ≤ b := min'_le S b n
  have w := record_width (e a m) (e b n) (by omega) (by omega)
  have d : S ⊆ Icc a b :=
    fun x r => mem_Icc.mpr ⟨min'_le S x r,le_max' S x r⟩
  have c := card_le_card d
  rw [Nat.card_Icc] at c
  have j : (S.card:ℝ)+a ≤ b+1 := by exact_mod_cast (show S.card+a ≤ b+1 by omega)
  have r : (b:ℝ) ≤ 2*N := by exact_mod_cast f.2.le
  have q : (y:ℝ) ≤ 2*N := (Nat.cast_le.mpr (e b n).start).trans r
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right j (Nat.cast_nonneg (α:=ℝ) y),q,w,
    mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) t),Nat.cast_nonneg (α:=ℝ) N]

noncomputable def recordSources (N t y : ℕ) :=
  (Ico N (2*N)).filter fun x => RecordAt t x y

lemma records_one (N t : ℕ) (l : 0 < y) :
    ((recordSources N t y).card:ℝ) ≤ 6*(t+1)*N*(1/(y:ℝ)) :=
  record_count (filter_subset ..) l (fun _ r => (mem_filter.mp r).2)

end CollatzConjecture.Ceiling.PassageCount

namespace CollatzConjecture.Ceiling.PassageCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk JointGridLaw IntegerTritTrace IntegerEntryTrace
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S B : Finset ℕ} {P : ℕ → Prop} {k d b D h : ℕ}

noncomputable def targetFee (B : Finset ℕ) := ∑ y ∈ B, (1:ℝ)/y

lemma targetFee_nn (B : Finset ℕ) : 0 ≤ targetFee B :=
  sum_nonneg fun _ _ => by positivity

lemma record_set (N D : ℕ) (u : ∀ y ∈ B, 0 < y)
    (t : ℕ) (q : t ∈ range (D+1)) :
    ((B.biUnion (recordSources N t)).card:ℝ) ≤
      6*(D+1)*N*targetFee B := by
  refine (Nat.cast_le (α:=ℝ) |>.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum,targetFee,mul_sum]
  refine sum_le_sum fun y p => (records_one N t (u y p)).trans ?_
  have h : (t:ℝ) ≤ D := Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp q))
  gcongr

theorem records_charge (s : S ⊆ Ico N (2*N)) (u : ∀ y ∈ B, 0 < y)
    (w : ∀ x ∈ S, ∃ t ≤ D, ∃ y ∈ B, RecordAt t x y) :
    (S.card:ℝ) ≤ 6*(D+1)^2*N*targetFee B := by
  have g : S ⊆ (range (D+1)).biUnion fun t => B.biUnion (recordSources N t) := by
    intro x h
    obtain ⟨t,q,y,r,e⟩ := w _ h
    exact mem_biUnion.mpr ⟨t,mem_range.mpr (Nat.lt_succ_of_le q),
      mem_biUnion.mpr ⟨y,r,mem_filter.mpr ⟨s h,e⟩⟩⟩
  have v := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card g).trans card_biUnion_le)
  rw [Nat.cast_sum] at v
  refine (v.trans (sum_le_sum (record_set N D u))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  ring

end CollatzConjecture.Ceiling.PassageCount

namespace CollatzConjecture.Ceiling.PassageCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk JointGridLaw IntegerTritTrace IntegerEntryTrace
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S B : Finset ℕ} {P : ℕ → Prop} {k d b D h : ℕ}

/-!
## A slow-site test costing one twenty-fifth of a binary digit per step

In a full block of 150m steps require at most 93m odd inputs.
The dyadic moment at 5/3 makes the complementary fraction at
most one in 2^(6m). A good block taken high above zero
reduces the logarithmic height by at least m.
-/

theorem rare_150 (a : S ⊆ range (2^(150*m)*n))
    (p : ∀ x ∈ S, 93*m < shortcutOddCount (150*m) x) :
    (S.card:ℝ) * 2^(6*m) ≤ (2:ℝ)^(150*m)*n := by
  let r : ℝ := 5/3
  have g : 1 ≤ r := by norm_num [r]
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le g) (93*m))
  have z : ((S.card:ℝ))*r^(93*m) ≤ n*(1+r)^(150*m) := by
    calc
      _ = ∑ _x ∈ S, r^(93*m) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, r^shortcutOddCount (150*m) x := sum_le_sum fun x h =>
        pow_le_pow_right₀ g (p x h).le
      _ ≤ ∑ x ∈ range (2^(150*m)*n), r^shortcutOddCount (150*m) x :=
        sum_le_sum_of_subset_of_nonneg a fun _ _ _ => by unfold r; positivity
      _ = _ := by rw [sum_shortcutOddCount_pow_dyadic,nsmul_eq_mul]
  have h : (1+r)^(150*m)*2^(6*m) ≤ 2^(150*m)*r^(93*m) := by
    simp only [pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (by unfold r;positivity) (by norm_num [r]) _
  linarith only [mul_le_mul_of_nonneg_right z (show (0:ℝ) ≤ 2^(6*m) by positivity),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)]

end CollatzConjecture.Ceiling.PassageCount

namespace CollatzConjecture.Ceiling.PassageCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk JointGridLaw IntegerTritTrace IntegerEntryTrace
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S B : Finset ℕ} {P : ℕ → Prop} {k d b D h : ℕ}

lemma good_150 (p : ∀ i < 150*m, 100 < T^[i] x)
    (v : shortcutOddCount (150*m) x ≤ 93*m) :
    2^m * T^[150*m] x ≤ x := by
  have g : odds (150*m) x ≤ 93*m := by rwa [odds_count]
  have z := local_orbit_power _ p
  apply le_of_not_gt
  intro u
  have e := Nat.pow_lt_pow_left u (by decide : 5 ≠ 0)
  rw [mul_pow,← pow_mul] at e z
  have r : 2^(8 * odds (150*m) x)*x^5 <
      2^(8 * odds (150*m) x)*(2^(m*5)*(T^[150*m] x)^5) :=
    Nat.mul_lt_mul_of_pos_left e (by positivity)
  have f := z.trans_lt r
  rw [← mul_assoc,← pow_add] at f
  exact f.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

lemma good_crossing (u : x < 2^L) (a : L ≤ R+m) (l : 7 ≤ R)
    (v : shortcutOddCount (150*m) x ≤ 93*m) :
    ∃ t ≤ 150*m, T^[t] x < 2^R := by
  by_contra! h
  have f : ∀ i < 150*m, 100 < T^[i] x := fun i r =>
    lt_of_lt_of_le (by decide : 100 < (2:ℕ)^7) ((Nat.pow_le_pow_right (by decide) l).trans (h i r.le))
  have g := good_150 f v
  apply u.not_ge
  refine (Nat.pow_le_pow_right (by decide) a).trans ?_
  rw [add_comm,pow_add]
  exact (Nat.mul_le_mul_left _ (h _ le_rfl)).trans g

def slowSites (j : ℕ) :=
  (Ico (2^j) (2^(j+1))).filter fun x =>
    93*(j/150) < shortcutOddCount (150*(j/150)) x

lemma slow_card (j : ℕ) :
    ((slowSites j).card:ℝ) * 2^(6*(j/150)) ≤ 2^(j+1) := by
  let m := j/150
  let n := 2^(j+1-150*m)
  have e : (2:ℕ)^(150*m)*n = 2^(j+1) := by
    unfold n
    rw [← pow_add,show 150*m+(j+1-150*m)=j+1 by unfold m;omega]
  have a : slowSites j ⊆ range (2^(150*m)*n) := by
    rw [e]
    exact fun _ h => mem_range.mpr (mem_Ico.mp (mem_filter.mp h).1).2
  exact (rare_150 a (fun _ h => (mem_filter.mp h).2)).trans_eq (by exact_mod_cast e)

end CollatzConjecture.Ceiling.PassageCount

namespace CollatzConjecture.Ceiling.PassageCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk JointGridLaw IntegerTritTrace IntegerEntryTrace
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S B : Finset ℕ} {P : ℕ → Prop} {k d b D h : ℕ}

/-- First crossing below a threshold, including the starting position. -/
def DropsBelow (H t x y : ℕ) :=
  T^[t] x = y ∧ y < H ∧ ∀ i < t, H ≤ T^[i] x

lemma DropsBelow.record (e : DropsBelow H t x y) : RecordAt t x y :=
  ⟨e.1,fun i r => e.2.1.trans_le (e.2.2 i r)⟩

lemma DropsBelow.before (e : DropsBelow H t x y) (r : RecordAt i y z) :
    RecordAt (i+t) x z := by
  refine ⟨by rw [Function.iterate_add_apply,e.1,r.1],fun j v => ?_⟩
  rcases lt_or_ge j t with l|l
  · exact r.start.trans_lt (e.record.2 _ l)
  have f := r.2 (j-t) (by omega)
  rwa [← e.1,← Function.iterate_add_apply,Nat.sub_add_cancel l] at f

lemma drops_first (v : H ≤ x) (w : ∃ t ≤ D, T^[t] x < H) :
    ∃ t ≤ D, ∃ y, DropsBelow H t x y ∧ H ≤ 2*y := by
  obtain ⟨i,p,q⟩ := w
  have b : ∃ t, T^[t] x < H := ⟨_,q⟩
  refine ⟨Nat.find b,(Nat.find_min' b q).trans p,_,⟨rfl,Nat.find_spec b,
    fun j a => not_lt.mp (Nat.find_min b a)⟩,?_⟩
  cases h : Nat.find b with
  | zero =>
    have e := Nat.find_spec b
    rw [h] at e
    exact (e.not_ge v).elim
  | succ t =>
    have e := not_lt.mp (Nat.find_min b (by omega : t < Nat.find b))
    rw [Function.iterate_succ_apply']
    exact e.trans (step_floor _)

def slowBand (h L : ℕ) := (Ico h L).biUnion slowSites

lemma band_increase (v : L ≤ M) : slowBand h L ⊆ slowBand h M := by
  intro x r
  obtain ⟨i,u,q⟩ := mem_biUnion.mp r
  obtain ⟨s,t⟩ := mem_Ico.mp u
  exact mem_biUnion.mpr ⟨i,mem_Ico.mpr ⟨s,t.trans_le v⟩,q⟩

end CollatzConjecture.Ceiling.PassageCount

namespace CollatzConjecture.Ceiling.PassageCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk JointGridLaw IntegerTritTrace IntegerEntryTrace
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S B : Finset ℕ} {P : ℕ → Prop} {k d b D h : ℕ}

/-!
## A first entrance or a slow record, in a linear number of steps
-/

theorem short_or_slow (u : 150 ≤ h) (e : 2^h ≤ x) (q : x < 2^L) :
    ∃ t ≤ 150*L, ∃ y,
      DropsBelow (2^h) t x y ∨ RecordAt t x y ∧ y ∈ slowBand h L := by
  induction L using Nat.strong_induction_on generalizing x with
  | ind L ih =>
    have v := Nat.lt_of_not_ge (fun a : L ≤ h => q.not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < 2) a).trans e))
    let j := L-1
    have d : j+1=L := by unfold j;omega
    by_cases c : x < 2^j
    · obtain ⟨t,l,y,a|⟨a,b⟩⟩ := ih j (by omega) e c
      · exact ⟨t,by omega,y,Or.inl a⟩
      exact ⟨t,by omega,y,Or.inr ⟨a,band_increase (by omega) b⟩⟩
    let m := j/150
    have a : 1 ≤ m := by unfold m;omega
    have b : m ≤ j := by unfold m;omega
    rcases lt_or_ge (93*m) (shortcutOddCount (150*m) x) with f|f
    · refine ⟨0,Nat.zero_le _,x,Or.inr ⟨⟨rfl,fun _ l => by omega⟩,?_⟩⟩
      exact mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨by omega,by omega⟩,
        mem_filter.mpr ⟨mem_Ico.mpr ⟨not_lt.mp c,by rwa [d]⟩,f⟩⟩
    let R := max h (L-m)
    have r : R ≤ j := by unfold R;omega
    have s : h ≤ R := le_max_left ..
    obtain ⟨i,g,z,w,_⟩ := drops_first ((Nat.pow_le_pow_right (by decide) r).trans (not_lt.mp c))
      (good_crossing q (by unfold R;omega : L ≤ R+m) (by omega) f)
    rcases lt_or_ge z (2^h) with k|k
    · exact ⟨i,by omega,z,Or.inl
        ⟨w.1,k,fun n p => (Nat.pow_le_pow_right (by decide) s).trans (w.2.2 n p)⟩⟩
    have l : R = L-m := by
      have : h < R := Nat.lt_of_not_ge (fun a : R ≤ h =>
        w.2.1.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) a).trans k))
      unfold R at *;omega
    obtain ⟨t,p,y,A|⟨A,B⟩⟩ := ih R (by omega) k w.2.1
    · refine ⟨t+i,by omega,y,Or.inl ⟨(w.before A.record).1,A.2.1,fun n o => ?_⟩⟩
      rcases lt_or_ge n i with z|z
      · exact (Nat.pow_le_pow_right (by decide) s).trans (w.2.2 _ z)
      have t := A.2.2 (n-i) (by omega)
      rwa [← w.1,← Function.iterate_add_apply,Nat.sub_add_cancel z] at t
    exact ⟨t+i,by omega,y,Or.inr ⟨w.before A,band_increase (by omega) B⟩⟩

end CollatzConjecture.Ceiling.PassageCount

namespace CollatzConjecture.Ceiling.PassageCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk JointGridLaw IntegerTritTrace IntegerEntryTrace
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S B : Finset ℕ} {P : ℕ → Prop} {k d b D h : ℕ}

lemma target_union (A B : Finset ℕ) :
    targetFee (A ∪ B) ≤ targetFee A + targetFee B := by
  exact (le_add_of_nonneg_right (a:=targetFee (A ∪ B))
    (targetFee_nn (A ∩ B))).trans_eq sum_union_inter

lemma target_smaller (u : S ⊆ B) : targetFee S ≤ targetFee B :=
  sum_le_sum_of_subset_of_nonneg u (fun _ _ _ => by positivity)

lemma slow_price (j : ℕ) : targetFee (slowSites j) ≤ 2/(2:ℝ)^(6*(j/150)) := by
  refine le_trans (b:=∑ _y ∈ slowSites j, 1/(2:ℝ)^j) (sum_le_sum fun y p => ?_) ?_
  · exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (mem_Ico.mp (mem_filter.mp p).1).1)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_div_iff₀
    (by positivity) (by positivity),← pow_succ']
  exact slow_card j

noncomputable def slowBudget (j : ℕ) :=
  (310-2*(↑(j%150):ℝ))/(2:ℝ)^(6*(j/150))

lemma budget_nn (j : ℕ) : 0 ≤ slowBudget j := by
  have e : (↑(j%150):ℝ) ≤ 149 := by exact_mod_cast (show j%150 ≤ 149 by omega)
  exact div_nonneg (by linarith) (by positivity)

lemma budget_step (j : ℕ) :
    targetFee (slowSites j) + slowBudget (j+1) ≤ slowBudget j := by
  refine (add_le_add (slow_price j) le_rfl).trans ?_
  unfold slowBudget
  by_cases a : j%150 = 149
  · rw [show (j+1)%150=0 by omega,show (j+1)/150=j/150+1 by omega,
      show 6*(j/150+1)=6*(j/150)+6 by omega,pow_add,a]
    push_cast
    field_simp
    norm_num
  rw [show (j+1)%150=j%150+1 by omega,show (j+1)/150=j/150 by omega,
    ← add_div,Nat.cast_succ]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end CollatzConjecture.Ceiling.PassageCount

namespace CollatzConjecture.Ceiling.PassageCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk JointGridLaw IntegerTritTrace IntegerEntryTrace
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S B : Finset ℕ} {P : ℕ → Prop} {k d b D h : ℕ}

lemma budget_sum (v : h ≤ L) :
    targetFee (slowBand h L) + slowBudget L ≤ slowBudget h := by
  induction L, v using Nat.le_induction with
  | base => simp [slowBand,targetFee]
  | succ L _ ih =>
    have e : slowBand h (L+1) ⊆ slowBand h L ∪ slowSites L := by
      intro y a
      obtain ⟨i,u,q⟩ := mem_biUnion.mp a
      obtain ⟨l,r⟩ := mem_Ico.mp u
      rcases lt_or_ge i L with s|s
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_Ico.mpr ⟨l,s⟩,q⟩)
      rw [show i=L by omega] at q
      exact mem_union_right _ q
    linarith only [ih,(target_smaller e).trans (target_union _ _),budget_step L]

theorem slow_total (h L : ℕ) :
    targetFee (slowBand h L) ≤ 310/(2:ℝ)^(6*(h/150)) := by
  rcases le_total h L with v|v
  · have f := (le_add_of_nonneg_right (a:=targetFee (slowBand h L)) (budget_nn L)).trans
      (budget_sum v)
    exact f.trans (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity))
  have a : slowBand h L ⊆ slowBand h h := band_increase v
  refine (target_smaller a).trans ?_
  rw [show targetFee (slowBand h h) = 0 by simp [slowBand,targetFee]]
  positivity

lemma slow_positive (a : y ∈ slowBand h L) : 0 < y := by
  obtain ⟨i,_,v⟩ := mem_biUnion.mp a
  exact lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^i) (mem_Ico.mp (mem_filter.mp v).1).1

end CollatzConjecture.Ceiling.PassageCount

namespace CollatzConjecture.Ceiling.PassageCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk JointGridLaw IntegerTritTrace IntegerEntryTrace
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S B : Finset ℕ} {P : ℕ → Prop} {k d b D h : ℕ}

lemma DropsBelow.half (p : DropsBelow H t x y) (a : H ≤ x) : H ≤ 2*y := by
  cases t with
  | zero =>
    have : x = y := p.1
    omega
  | succ t =>
    rw [← p.1,Function.iterate_succ_apply']
    exact (p.2.2 t (by omega)).trans (step_floor _)

noncomputable def lowerTargets (H : ℕ) (B : Finset ℕ) :=
  B.filter fun y => H ≤ 2*y

lemma lower_price (H : ℕ) (v : 0 < H) (B : Finset ℕ) :
    targetFee (lowerTargets H B) ≤ 2*(B.card:ℝ)/H := by
  have g : targetFee (lowerTargets H B) ≤ ∑ _y ∈ lowerTargets H B, (2:ℝ)/H := by
    refine sum_le_sum fun y p => ?_
    have l : H ≤ 2*y := (mem_filter.mp p).2
    have q : 0 < y := by omega
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast l
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_comm _ (2:ℝ)] at g
  exact g.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset ..))) (by norm_num))
    (by positivity))

/-- The selected starts either have no first entrance by the deadline
or else land in B. There is no condition on later returns. -/
theorem first_entrance_count (u : 150 ≤ h) (g : 2^h ≤ N) (v : 2*N ≤ 2^L)
    (s : S ⊆ Ico N (2*N))
    (w : ∀ x ∈ S, ∀ t ≤ 150*L, ∀ y, DropsBelow (2^h) t x y → y ∈ B) :
    (S.card:ℝ) ≤ 6*(150*L+1)^2*N*
      (2*(B.card:ℝ)/2^h + 310/2^(6*(h/150))) := by
  let A := lowerTargets (2^h) B ∪ slowBand h L
  have b : ∀ y ∈ A, 0 < y := by
    intro y r
    rcases mem_union.mp r with e|e
    · have l : 2^h ≤ 2*y := (mem_filter.mp e).2
      have : 0 < (2:ℕ)^h := by positivity
      omega
    exact slow_positive e
  have p : ∀ x ∈ S, ∃ t ≤ 150*L, ∃ y ∈ A, RecordAt t x y := by
    intro x e
    obtain ⟨i,j⟩ := mem_Ico.mp (s e)
    obtain ⟨t,a,y,d|⟨d,z⟩⟩ := short_or_slow u (g.trans i) (j.trans_le v)
    · exact ⟨t,a,y,mem_union_left _
        (mem_filter.mpr ⟨w x e _ a y d,d.half (g.trans i)⟩),d.record⟩
    exact ⟨t,a,y,mem_union_right _ z,d⟩
  have f := records_charge s b p
  have l := lower_price _ (by positivity : 0 < (2:ℕ)^h) B
  push_cast at f l
  exact f.trans (mul_le_mul_of_nonneg_left
    ((target_union _ _).trans (add_le_add l (slow_total _ _))) (by positivity))

end CollatzConjecture.Ceiling.PassageCount

namespace CollatzConjecture.Ceiling.PassageCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk JointGridLaw IntegerTritTrace IntegerEntryTrace
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S B : Finset ℕ} {P : ℕ → Prop} {k b h : ℕ}

variable {C v d : ℝ}

/-- Only sources at or above the threshold must respect the label.
In particular, first-entrance events are allowed. -/
def AboveRule (H : ℕ) (P : ℕ → Prop) := ∀ x ≥ H, P (T x) ↔ P x

lemma DropsBelow.label (a : AboveRule H P) (v : DropsBelow H t x y) :
    P y ↔ P x := by
  induction t generalizing x with
  | zero => rw [show x=y from v.1]
  | succ t ih =>
    rw [← a x (v.2.2 0 (by omega))]
    apply ih
    refine ⟨by rw [← Function.iterate_succ_apply];exact v.1,v.2.1,fun i l => ?_⟩
    rw [← Function.iterate_succ_apply]
    exact v.2.2 _ (by omega)

noncomputable def lowerMarks (H : ℕ) (P : ℕ → Prop) :=
  (range H).filter fun y => H ≤ 2*y ∧ P y

noncomputable def upperMarks (N : ℕ) (P : ℕ → Prop) :=
  (Ico N (2*N)).filter P

theorem upper_marks_count (u : 150 ≤ h) (g : 2^h ≤ N) (v : 2*N ≤ 2^L)
    (a : AboveRule (2^h) P) :
    ((upperMarks N P).card:ℝ) ≤ 6*(150*L+1)^2*N*
      (2*((lowerMarks (2^h) P).card:ℝ)/2^h + 310/2^(6*(h/150))) := by
  apply first_entrance_count u g v (filter_subset ..)
  intro x r t _ y q
  exact mem_filter.mpr ⟨mem_range.mpr q.2.1,
    q.half (g.trans (mem_Ico.mp (mem_filter.mp r).1).1),(q.label a).mpr (mem_filter.mp r).2⟩

end CollatzConjecture.Ceiling.PassageCount
