import Collatz.Community.Ledger.PairMergeRate
import Collatz.Community.Ledger.NeighbourSlopeWalk
import Collatz.Ledger.ShortcutOddCountMoment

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
# A sharp cover for the joint real and trit grid of Collatz affine words

A finite quantitative continuation of mali's n-bb947b9173 and
n-3727410b08. See also jtsonis's NeighbourSlopeWalk, his affine pair
chain and the estimates in PairMergeRate. Repeating the elementary
variance argument here keeps the import list short.

* At depth t, write J for the odd count and B for the intercept
  numerator in the affine map z -> (3^J z+B)/2^t. An output cell in
  the product of the real line with the trit ring is indexed by the
  floor m of the real position times 2^t, and the residue of the
  trit position times 2^t modulo 3^t. Take d to be their difference
  mod 3^t. For a real tail in [0,1), m = B + (d mod 3^J).
* support_lower, support_upper: on EVERY such slice d, the image of
  a full binary block has size of order 2^t/sqrt(t+1).
* joint_energy_lower, joint_energy_upper: the sum of squared fiber
  sizes is of order 2^t sqrt(t+1), uniformly in d.
* joint_covered: one list of exceptional words covers every slice.
  joint_grid_bound and grid_cauchy give volume and second moment
  estimates in the full product grid. in_grid, base_mass,
  translated_mass and translated_rate cover arbitrary real tails on
  translated unit intervals with any coupled trit tail.
* integer_diagonal and always_outside: for every fixed positive
  integer e, its actual trajectory is exactly the word outside
  the base cover at grid position (2^t T^t(e), 0) in (m,d).
  This is why a vanishing exception fraction cannot be dropped.

All theorems here are finite. The limit law and real density questions
are separate, as is the sign at the exceptional integer positions.
-/

namespace CollatzConjecture.Ceiling.JointGridLaw
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

lemma odds_count (k x : ℕ) : odds k x = shortcutOddCount k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [odds_succ',shortcutOddCount,ih]
    simp only [Nat.even_iff]
    split <;> omega

noncomputable def parityDrift (t x : ℕ) := 2*(odds t x:ℝ)-t

lemma drift_square (t x : ℕ) :
    parityDrift (t+1) x ^2 + parityDrift (t+1) (x+2^t)^2 =
      2 * (parityDrift t x ^ 2 + 1) := by
  have b := odds_child t x
  have c : odds (t+1) x = odds t x + shortcutStep^[t] x % 2 := rfl
  rcases (show shortcutStep^[t] x%2=0 ∨ shortcutStep^[t] x%2=1 by omega) with v|v
  · have e : odds (t+1) (x+2^t) = odds t x + 1 := by omega
    simp only [parityDrift,e,c,v,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
    ring
  have e : odds (t+1) (x+2^t) = odds t x := by omega
  simp only [parityDrift,e,c,v,Nat.cast_add,Nat.cast_one]
  ring

lemma depth_second (m : ℕ) :
    ∑ x ∈ range (2^m), parityDrift m x ^ 2 = (2:ℝ)^m*m := by
  induction m with
  | zero => simp [parityDrift,odds]
  | succ m ih =>
    rw [pow_succ 2, mul_two, sum_range_add,← sum_add_distrib]
    simp_rw [show ∀ x, 2^m+x=x+2^m from fun x => add_comm _ _,drift_square]
    rw [← mul_sum,sum_add_distrib,ih,sum_const,card_range,nsmul_eq_mul,pow_succ]
    push_cast
    ring

end CollatzConjecture.Ceiling.JointGridLaw

namespace CollatzConjecture.Ceiling.JointGridLaw
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

/-!
## Cells for the joint real and trit coordinates

At time t the affine map with binary word indexed by x has
numerator 3^J z + B. On the unit real interval its real cell m
runs from B to B + 3^J - 1. Its trit coordinate multiplied by
2^t agrees with B modulo 3^J. Thus, given the difference d of
these two coordinates modulo 3^t, the only possible m is
B + d mod 3^J, with reduction applied to d alone.

This is the finite joint law behind mali's n-bb947b9173 and
n-3727410b08. All counts below use exact finite words.
-/

def interceptAt (t x : ℕ) :=
  2^t*shortcutStep^[t] x - 3^shortcutOddCount t x * x

def jointCode (t d x : ℕ) :=
  interceptAt t x + d % (3^shortcutOddCount t x)

def jointImage (t d : ℕ) := (range (2^t)).image (jointCode t d)

lemma intercept_sum (t x : ℕ) :
    interceptAt t x + 3^shortcutOddCount t x*x = 2^t*shortcutStep^[t] x := by
  rw [interceptAt,Nat.sub_add_cancel]
  rw [← shortcutSlope_eq_three_pow]
  exact shortcutSlope_mul_le_shortcutIterate _ _

lemma intercept_shift (t x i : ℕ) : interceptAt t (x+2^t*i) = interceptAt t x := by
  have h := intercept_sum t (x+2^t*i)
  rw [shortcutOddCount_add_pow,shortcutIterate_add_two_pow_mul,mul_add,mul_add,
    mul_left_comm (3^shortcutOddCount t x) (2^t)] at h
  have := intercept_sum t x
  omega

lemma joint_shift (t x d i : ℕ) : jointCode t d (x+2^t*i) = jointCode t d x := by
  rw [jointCode,intercept_shift,shortcutOddCount_add_pow]
  rfl

lemma joint_residue (t x d : ℕ) : jointCode t d (x%2^t) = jointCode t d x := by
  have e := joint_shift t (x%2^t) d (x/2^t)
  rw [Nat.mod_add_div] at e
  exact e.symm

lemma joint_member (t x d : ℕ) : jointCode t d x ∈ jointImage t d :=
  mem_image.mpr ⟨x%2^t,mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),joint_residue ..⟩

theorem joint_injective (hx : x < 2^t) (hy : y < 2^t)
    (e : jointCode t d x = jointCode t d y)
    (h : shortcutOddCount t x = shortcutOddCount t y) : x = y := by
  rw [jointCode,jointCode,h] at e
  have f := intercept_sum t x
  rw [h,Nat.add_right_cancel e] at f
  have v : Nat.ModEq (2^t) (interceptAt t y + 3^shortcutOddCount t y * x)
      (interceptAt t y + 3^shortcutOddCount t y * y) := by
    rw [f,intercept_sum,Nat.ModEq,Nat.mul_mod_right,Nat.mul_mod_right]
  have c := ((show Nat.Coprime 2 3 by decide).pow_left t).pow_right (shortcutOddCount t y)
  have z := (Nat.ModEq.add_left_cancel' _ v).cancel_left_of_coprime c
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using z

end CollatzConjecture.Ceiling.JointGridLaw

namespace CollatzConjecture.Ceiling.JointGridLaw
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

/-!
## An exact lifting argument on every slice of the grid

Match a binary input x to 3x-a, with a chosen by the last
trit of the longer offset. If the two affine maps align, the
other input has the same output code with one fewer odd step.
-/

lemma intercept_drop (h : Aligned 1 t x y) (a' : y+a = 3*x) :
    interceptAt t x + 3^shortcutOddCount t y*a = interceptAt t y := by
  obtain ⟨e,b⟩ := h
  have f := intercept_sum t x
  rw [b,pow_succ,mul_assoc,← a',mul_add,← e] at f
  have := intercept_sum t y
  omega

lemma digit_decomposition (d k : ℕ) :
    ∃ a < 3, d % (3^(k+1)) = d % (3^k) + 3^k*a := by
  let z := d % 3^(k+1)
  have f : z < 3^k*3 := by rw [← pow_succ];exact Nat.mod_lt _ (by positivity)
  have r : z % 3^k = d % 3^k :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ _))
  refine ⟨z/3^k,(Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by rwa [mul_comm]),?_⟩
  rw [← r,Nat.mod_add_div]

def OneDrop (t x : ℕ) := ∀ a < 3, Aligned 1 t x (3*x-a)

lemma joint_drop (l : 0 < x) (h : OneDrop t x) (d : ℕ) :
    ∃ y < 2^t, jointCode t d y = jointCode t d x ∧
      shortcutOddCount t y < shortcutOddCount t x := by
  have f := (h 0 (by decide)).2
  obtain ⟨a,p,q⟩ := digit_decomposition d (shortcutOddCount t (3*x-0))
  let y := 3*x-a
  have g : Aligned 1 t x y := h a p
  have e : shortcutOddCount t (3*x-0) = shortcutOddCount t y := by have := g.2;omega
  rw [e] at q
  refine ⟨y%2^t,Nat.mod_lt _ (Nat.two_pow_pos _),?_,by
    rw [shortcutOddCount_mod_pow,g.2];omega⟩
  rw [joint_residue,jointCode,jointCode,g.2,q,← intercept_drop g (a:=a) (by unfold y;omega)]
  omega

noncomputable def exceptionalWords (t : ℕ) :=
  (range (2^t)).filter (fun x => ¬OneDrop t (2^t+x))

theorem minimal_word (w : m ∈ jointImage t d) :
    ∃ x ∈ exceptionalWords t, jointCode t d x = m := by
  obtain ⟨z,v,h⟩ := mem_image.mp w
  let s := (range (2^t)).filter (fun x => jointCode t d x = m)
  obtain ⟨x,g,u⟩ := exists_min_image s (shortcutOddCount t) ⟨z,mem_filter.mpr ⟨v,h⟩⟩
  obtain ⟨i,e⟩ := mem_filter.mp g
  refine ⟨x,mem_filter.mpr ⟨i,?_⟩,e⟩
  intro f
  obtain ⟨y,b,q,r⟩ := joint_drop (by positivity) f d
  have a : 2^t+x = x+2^t*1 := by omega
  rw [a,joint_shift,e] at q
  rw [a,shortcutOddCount_add_pow] at r
  exact r.not_ge (u y (mem_filter.mpr ⟨mem_range.mpr b,q⟩))

theorem joint_covered (t d : ℕ) :
    jointImage t d = (exceptionalWords t).image (jointCode t d) := by
  apply Subset.antisymm
  · exact fun _ h => mem_image.mpr (minimal_word h)
  exact image_mono _ (filter_subset ..)

end CollatzConjecture.Ceiling.JointGridLaw

namespace CollatzConjecture.Ceiling.JointGridLaw
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

/-!
## A quantitative cover by the same exceptional words for all d

Only the three offsets 0,1,2 at gap one enter. The upper
estimate is the affine block rate for the true folded chain.
-/

lemma one_drop_sum (t : ℕ) :
    ((exceptionalWords t).card:ℝ) ≤
      ∑ a ∈ range 3, unpaired 1 t (2^t) (3*2^t-a) := by
  have f : ((exceptionalWords t).card:ℝ) =
      ∑ x ∈ range (2^t), bitMark (¬ OneDrop t (2^t + x)) := by
    rw [exceptionalWords,← mul_one (((range (2^t)).filter (fun x => ¬OneDrop t (2^t+x))).card:ℝ),
      ← nsmul_eq_mul,← sum_const,sum_filter]
    exact sum_congr rfl fun x _ => by by_cases h : OneDrop t (2^t+x) <;> simp [h,bitMark]
  rw [f]
  unfold unpaired
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  by_cases v : OneDrop t (2^t+x)
  · rw [bitMark,ite_eq_right (not_not.mpr v)]
    exact sum_nonneg fun _ _ => (bit_bounds _).1
  obtain ⟨a,p,h⟩ : ∃ a < 3, ¬ Aligned 1 t (2^t+x) (3*(2^t+x)-a) := by
    unfold OneDrop at v
    push Not at v
    exact v
  have z : 3*(2^t+x)-a = 3*2^t-a+3^1*x := by
    have := Nat.two_pow_pos t
    rw [pow_one]
    omega
  rw [z] at h
  refine le_trans ?_ (single_le_sum (fun _ _ => (bit_bounds _).1) (mem_range.mpr p))
  rw [bitMark,bitMark,ite_eq_left h]
  split <;> norm_num

theorem small_cover :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℕ,
    Real.sqrt ((t:ℝ)+1) * (exceptionalWords t).card ≤ C * 2^t := by
  obtain ⟨C,c,h⟩ := affine_block_rate
  refine ⟨9*C,by linarith,fun t => ?_⟩
  refine (mul_le_mul_of_nonneg_left (one_drop_sum t) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_sum]
  have g : ∀ a ∈ range 3, Real.sqrt ((t:ℝ)+1) * unpaired 1 t (2^t) (3*2^t-a) ≤
      C * 3 * 2^t := by
    intro a v
    have p := mem_range.mp v
    have l := Nat.two_pow_pos t
    have q := h 1 t (2^t) (3*2^t-a) 1 (-(a:ℤ)-2) (by rw [relation,pow_one];omega)
      (by norm_num;omega)
    norm_num at q
    linarith only [q]
  refine (sum_le_sum g).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  ring

theorem support_upper :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t d : ℕ,
    Real.sqrt ((t:ℝ)+1) * (jointImage t d).card ≤ C * 2^t := by
  obtain ⟨C,c,h⟩ := small_cover
  refine ⟨C,c,fun t d => ?_⟩
  rw [joint_covered]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le)
    (Real.sqrt_nonneg _)).trans (h t)

end CollatzConjecture.Ceiling.JointGridLaw

namespace CollatzConjecture.Ceiling.JointGridLaw
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

/-!
## Each collision has different odd counts

Assign an ordered collision to the end whose count is farther
from the center. For any one word there are at most 1 plus its
absolute discrepancy choices of the other count.
-/

def jointFiber (t d m : ℕ) :=
  (range (2^t)).filter fun x => jointCode t d x = m

def wordSpread (t x : ℕ) :=
  (2*shortcutOddCount t x-t)+(t-2*shortcutOddCount t x)

lemma code_rank (t d m x : ℕ) :
    ((jointFiber t d m).filter (fun y => wordSpread t y ≤ wordSpread t x)).card ≤
    wordSpread t x + 1 := by
  let k := shortcutOddCount t x
  have v := shortcutOddCount_le t x
  have h : (Icc (min k (t-k)) (max k (t-k))).card ≤ wordSpread t x+1 := by
    rw [Nat.card_Icc]
    unfold wordSpread k
    omega
  apply le_trans _ h
  refine card_le_card_of_injOn (shortcutOddCount t) ?_ ?_
  · intro y p
    have r := (mem_filter.mp p).2
    rw [wordSpread,wordSpread] at r
    simp only [SetLike.mem_coe,mem_Icc]
    unfold k
    omega
  intro i p j q e
  obtain ⟨r,h⟩ := mem_filter.mp (mem_filter.mp p).1
  obtain ⟨s,u⟩ := mem_filter.mp (mem_filter.mp q).1
  exact joint_injective (mem_range.mp r) (mem_range.mp s) (h.trans u.symm) e

lemma ordered_sum (S : Finset ℕ) (f : ℕ → ℕ) :
    (S.card:ℝ)^2 ≤ 2 * ∑ x ∈ S, (((S.filter (fun y => f y ≤ f x)).card):ℝ) := by
  let v (x y : ℕ) : ℝ := if f y ≤ f x then 1 else 0
  have h (x : ℕ) : ((S.filter (fun y => f y ≤ f x)).card:ℝ) = ∑ y ∈ S, v x y := by
    rw [← mul_one (((S.filter (fun y => f y ≤ f x)).card):ℝ),
      ← nsmul_eq_mul,← sum_const,sum_filter]
  simp_rw [h]
  rw [two_mul]
  conv_rhs => rhs;rw [sum_comm]
  rw [← sum_add_distrib, sq,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib,← mul_one (S.card:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y _ => ?_
  unfold v
  split_ifs <;> norm_num
  omega

theorem fiber_square (t d m : ℕ) :
    ((jointFiber t d m).card:ℝ)^2 ≤ 2 *
      ∑ x ∈ jointFiber t d m, ((wordSpread t x:ℝ)+1) := by
  exact (ordered_sum _ (wordSpread t)).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun x _ => by exact_mod_cast code_rank t d m x) (by norm_num))

end CollatzConjecture.Ceiling.JointGridLaw

namespace CollatzConjecture.Ceiling.JointGridLaw
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

/-!
## A sharp collision law, uniform in every difference coordinate

The odd-count rank estimate pairs with the second moment in
the opposite direction to the affine merger theorem.
-/

noncomputable def jointEnergy (t d : ℕ) :=
  ∑ m ∈ jointImage t d, ((jointFiber t d m).card:ℝ)^2

lemma spread_eq (t x : ℕ) :
    (wordSpread t x:ℝ) = |parityDrift t x| := by
  rw [parityDrift,odds_count,wordSpread]
  rcases le_total (2*shortcutOddCount t x) t with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
    push_cast
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
  push_cast
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

lemma spread_sum (t : ℕ) :
    ∑ x ∈ range (2^t), (wordSpread t x:ℝ) ≤ 2^t*Real.sqrt ((t:ℝ)+1) := by
  have q := sum_mul_sq_le_sq_mul_sq (range (2^t)) (fun _ => (1:ℝ))
    (fun x => |parityDrift t x|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,card_range,mul_one,
    Nat.cast_pow,Nat.cast_ofNat,sq_abs,depth_second] at q
  simp_rw [spread_eq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [q,sq_nonneg ((2:ℝ)^t)]

theorem joint_energy_upper (t d : ℕ) :
    jointEnergy t d ≤ 4 * (2:ℝ)^t * Real.sqrt ((t:ℝ)+1) := by
  have q := sum_le_sum (s:=jointImage t d) (fun m _ => fiber_square t d m)
  have f : ∀ i ∈ range (2^t), jointCode t d i ∈ jointImage t d := fun i _ => joint_member ..
  unfold jointFiber at q
  rw [← mul_sum,sum_fiberwise_of_maps_to f,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at q
  push_cast at q
  have h : 1 ≤ Real.sqrt ((t:ℝ)+1) := by
    simp
  unfold jointEnergy jointFiber
  linarith only [q,spread_sum t,mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2^t by positivity)]

theorem joint_cauchy (t d : ℕ) :
    ((2:ℝ)^t)^2 ≤ (jointImage t d).card * jointEnergy t d := by
  have f : ∀ i ∈ range (2^t), jointCode t d i ∈ jointImage t d := fun i _ => joint_member ..
  have r : ∑ m ∈ jointImage t d, ((jointFiber t d m).card:ℝ) = 2^t := by
    unfold jointFiber
    have q := sum_card_fiberwise_eq_card_filter (range (2^t)) (jointImage t d) (jointCode t d)
    rw [filter_true_of_mem f,card_range] at q
    exact_mod_cast q
  have q := sum_mul_sq_le_sq_mul_sq (jointImage t d) (fun _ => (1:ℝ))
    (fun m => ((jointFiber t d m).card:ℝ))
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,r,jointEnergy] using q

theorem support_lower (t d : ℕ) :
    (2:ℝ)^t ≤ 4 * Real.sqrt ((t:ℝ)+1) * (jointImage t d).card := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^t by positivity)
  linarith only [joint_cauchy t d,mul_le_mul_of_nonneg_left (joint_energy_upper t d)
    (Nat.cast_nonneg (α:=ℝ) (jointImage t d).card)]

theorem joint_energy_lower : ∃ C : ℝ, 1 ≤ C ∧ ∀ t d : ℕ,
    2^t * Real.sqrt ((t:ℝ)+1) ≤ C * jointEnergy t d := by
  obtain ⟨C,c,h⟩ := support_upper
  refine ⟨C,c,fun t d => ?_⟩
  have p : 0 ≤ jointEnergy t d := sum_nonneg (fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^t by positivity)
  linarith only [mul_le_mul_of_nonneg_left (joint_cauchy t d) (Real.sqrt_nonneg ((t:ℝ)+1)),
    mul_le_mul_of_nonneg_right (h t d) p]

end CollatzConjecture.Ceiling.JointGridLaw

namespace CollatzConjecture.Ceiling.JointGridLaw
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

/-!
## A high-mass cover for every translated unit real interval

The same finite cover works when the unknown real tail lies in
[e,e+1). Only an equal-slope meeting has to be added. The trit
tail is arbitrary and can be coupled to the real one.
-/

def translatedCode (t d e x : ℕ) :=
  jointCode t d x + 3^shortcutOddCount t x * e

noncomputable def uncoveredWords (t e : ℕ) :=
  (range (2^t)).filter fun x => ∃ d, translatedCode t d e x ∉ jointImage t d

variable {e : ℕ}

lemma translated_intercept (h : Aligned 0 t y (y+e)) :
    interceptAt t (y+e) + 3^shortcutOddCount t (y+e) * e = interceptAt t y := by
  obtain ⟨g,b⟩ := h
  have a := intercept_sum t y
  rw [b,add_zero] at a
  have f := intercept_sum t (y+e)
  rw [g,mul_add] at f
  omega

lemma translate_cover (h : Aligned 0 t ((2^t-1)*e+x) (2^t*e+x)) (d : ℕ) :
    translatedCode t d e x ∈ jointImage t d := by
  let y := (2^t-1)*e+x
  have p : 2^t * e+x = y+e := by
    have v : e ≤ 2^t * e := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos t)
    unfold y
    rw [Nat.sub_mul,one_mul]
    omega
  rw [p] at h
  have v := translated_intercept h
  rw [← p,mul_comm (2^t) e] at v
  have a : e*2^t+x = x+2^t*e := by ring
  rw [a,intercept_shift,shortcutOddCount_add_pow] at v
  have q := h.2
  rw [← p,add_comm (2^t*e),shortcutOddCount_add_pow,add_zero] at q
  have g : translatedCode t d e x = jointCode t d y := by
    rw [translatedCode,jointCode,jointCode,q,add_right_comm,v]
  rw [g]
  exact joint_member ..

lemma uncovered_count (t e : ℕ) : ((uncoveredWords t e).card:ℝ) ≤
    unpaired 0 t ((2^t-1)*e) (2^t*e) := by
  let P (x : ℕ) := ∃ d, translatedCode t d e x ∉ jointImage t d
  rw [uncoveredWords,← mul_one (((range (2^t)).filter P).card:ℝ),← nsmul_eq_mul,← sum_const,
    sum_filter,unpaired]
  refine sum_le_sum fun x _ => ?_
  split
  next b =>
    obtain ⟨d,a⟩ := b
    rw [pow_zero,one_mul,bitMark,ite_eq_left (show ¬Aligned 0 t ((2^t-1)*e+x)
      (2^t*e+x) from fun h => a (translate_cover h d))]
  exact (bit_bounds _).1

theorem translated_rate : ∃ C : ℝ, 1 ≤ C ∧ ∀ t e n : ℕ, e ≤ 2^n →
    Real.sqrt ((t:ℝ)+1) * (uncoveredWords t e).card ≤
      C * (1+Real.sqrt n) * 2^t := by
  obtain ⟨C,c,h⟩ := affine_block_rate
  refine ⟨C,c,fun t e n p => ?_⟩
  have f : relation 0 e ((2^t-1)*e) (2^t*e) := by
    have a : (2^t-1)*e + e = 2^t*e := by
      have v : e ≤ 2^t * e := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos t)
      rw [Nat.sub_mul,one_mul]
      omega
    rw [relation,pow_zero,one_mul]
    omega
  have q := h 0 t _ _ n _ f (by simpa using p)
  rw [Nat.cast_zero,add_zero] at q
  exact (mul_le_mul_of_nonneg_left (uncovered_count ..) (Real.sqrt_nonneg _)).trans q

end CollatzConjecture.Ceiling.JointGridLaw

namespace CollatzConjecture.Ceiling.JointGridLaw
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

/-!
## A quantitative cover in the product grid itself

Measure real position in units 1/2^t, and multiply the trit
coordinate by 2^t, which is invertible modulo 3^t. The grid
below is finite, with unbounded ambient real axis.
-/

def cellDiff (t m z : ℕ) := (m+3^t-z)%3^t

def wordCell (t e x m z : ℕ) :=
  z < 3^t ∧ Nat.ModEq (3^shortcutOddCount t x) z (interceptAt t x) ∧
  ∃ i < 3^shortcutOddCount t x,
    m = interceptAt t x + 3^shortcutOddCount t x * e + i

variable {e : ℕ}

lemma cell_code (p : wordCell t e x m z) :
    m = translatedCode t (cellDiff t m z) e x := by
  obtain ⟨l,h,i,u,q⟩ := p
  let k := 3^shortcutOddCount t x
  have v : k ∣ 3^t := pow_dvd_pow _ (shortcutOddCount_le t x)
  have f : Nat.ModEq k (m+3^t-z) i := by
    apply Nat.ModEq.add_right_cancel' z
    rw [Nat.sub_add_cancel (by omega)]
    have a : Nat.ModEq k (m+3^t) m := by
      rw [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd v,add_zero,Nat.mod_mod]
    apply a.trans
    have d : Nat.ModEq k m (i+interceptAt t x) := by
      change m = interceptAt t x+k*e+i at q
      rw [q,add_right_comm,add_comm (interceptAt t x),Nat.ModEq,Nat.add_mul_mod_self_left]
    exact d.trans (h.symm.add_left i)
  have r : cellDiff t m z % k = i := by
    rw [cellDiff,Nat.mod_mod_of_dvd _ v]
    exact Eq.trans f (Nat.mod_eq_of_lt u)
  rw [translatedCode,jointCode,← show k = 3^shortcutOddCount t x by rfl,r,q]
  unfold k
  ring

def jointGrid (t : ℕ) :=
  (range (3^t)).biUnion fun d =>
    (jointImage t d).image (fun m => (m,(m+3^t-d)%3^t))

lemma inverse_diff (l : z < 3^t) (m : ℕ) :
    (m+3^t-cellDiff t m z)%3^t = z := by
  let a := m+3^t
  have h : Nat.ModEq (3^t) (cellDiff t m z) (a-z) := Nat.mod_mod _ _
  have f : Nat.ModEq (3^t) (a-cellDiff t m z) z := by
    apply Nat.ModEq.add_right_cancel' (cellDiff t m z)
    rw [Nat.sub_add_cancel (by
      have u : cellDiff t m z < 3^t := Nat.mod_lt _ (by positivity)
      unfold a;omega)]
    have w := h.symm.add_left z
    rw [Nat.add_sub_of_le (by unfold a;omega : z ≤ a)] at w
    exact w
  exact Eq.trans f (Nat.mod_eq_of_lt l)

lemma in_grid (p : wordCell t e x m z) (q : x < 2^t) (v : x ∉ uncoveredWords t e) :
    (m,z) ∈ jointGrid t := by
  have w : m ∈ jointImage t (cellDiff t m z) := by
    by_contra g
    apply v
    refine mem_filter.mpr ⟨mem_range.mpr q,cellDiff t m z,?_⟩
    rwa [← cell_code p]
  exact mem_biUnion.mpr ⟨cellDiff t m z,mem_range.mpr (Nat.mod_lt _ (by positivity)),
    mem_image.mpr ⟨m,w,Prod.ext rfl (inverse_diff p.1 _)⟩⟩

theorem joint_grid_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℕ,
    Real.sqrt ((t:ℝ)+1) * (jointGrid t).card ≤ C * 6^t := by
  obtain ⟨C,c,h⟩ := support_upper
  refine ⟨C,c,fun t => ?_⟩
  have a : (jointGrid t).card ≤ ∑ d ∈ range (3^t), (jointImage t d).card :=
    card_biUnion_le.trans (sum_le_sum fun d _ => card_image_le)
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) (Real.sqrt_nonneg _)).trans ?_
  rw [Nat.cast_sum,mul_sum]
  refine (sum_le_sum (fun d _ => h t d)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,show (6:ℝ)=3*2 by norm_num,mul_pow]
  push_cast
  ring

end CollatzConjecture.Ceiling.JointGridLaw

namespace CollatzConjecture.Ceiling.JointGridLaw
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

/-!
## The integer diagonal and the limitation of the cover

Each translated unit interval has exactly one word on this
diagonal, with its endpoint the actual orbit value. For every
positive shift this particular word is excluded from the
untranslated cover. Shifting by any fixed e still loses only
a vanishing fraction of the full binary word space.
-/

variable {e : ℕ}

lemma translated_residue (t d e x : ℕ) :
    translatedCode t d e (x % 2^t) = translatedCode t d e x := by
  rw [translatedCode,translatedCode,joint_residue,shortcutOddCount_mod_pow]

lemma true_code (t e : ℕ) :
    translatedCode t 0 e (e % 2^t) = 2^t*shortcutStep^[t] e := by
  rw [translated_residue,translatedCode,jointCode,Nat.zero_mod,add_zero,intercept_sum]

lemma diagonal_only (u : x < 2^t) (h : translatedCode t 0 e x = 2^t*y) :
    x = e%2^t := by
  rw [translatedCode,jointCode,Nat.zero_mod,add_zero] at h
  have v : Nat.ModEq (2^t) (interceptAt t x + 3^shortcutOddCount t x * x)
      (interceptAt t x + 3^shortcutOddCount t x * e) := by
    rw [intercept_sum,h,Nat.ModEq,Nat.mul_mod_right,Nat.mul_mod_right]
  have c := ((show Nat.Coprime 2 3 by decide).pow_left t).pow_right (shortcutOddCount t x)
  have z := (Nat.ModEq.add_left_cancel' _ v).cancel_left_of_coprime c
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt u] using z

theorem integer_diagonal (t e y : ℕ) :
    ((range (2^t)).filter fun x => translatedCode t 0 e x = 2^t*y) =
      if shortcutStep^[t] e = y then {e%2^t} else ∅ := by
  ext x
  rw [mem_filter]
  split
  next v =>
    rw [mem_singleton]
    refine ⟨fun h => diagonal_only (mem_range.mp h.1) h.2,?_⟩
    rintro rfl
    exact ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),by rw [true_code,v]⟩
  next v =>
    simp only [notMem_empty,iff_false]
    rintro ⟨m,h⟩
    rw [diagonal_only (mem_range.mp m) h,true_code] at h
    exact v (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos t) h)

lemma zero_word (t : ℕ) : shortcutStep^[t] 0 = 0 :=
  Function.iterate_fixed (show shortcutStep 0 = 0 from rfl) t

theorem always_outside (t : ℕ) (u : 0 < e) : e%2^t ∈ uncoveredWords t e := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),0,?_⟩
  rw [true_code]
  intro a
  obtain ⟨x,h,g⟩ := mem_image.mp a
  have k : translatedCode t 0 0 x = 2^t*shortcutStep^[t] e := by
    simpa [translatedCode] using g
  have p := diagonal_only (mem_range.mp h) k
  rw [p,true_code,zero_word] at k
  have v := shortcutIterate_pos u t


  exact v.ne (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos t) k)

end CollatzConjecture.Ceiling.JointGridLaw

namespace CollatzConjecture.Ceiling.JointGridLaw
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

/-!
## A lower bound for the grid second moment from any real tail law

The tails here need not be independent of each other. In the
untwisted unit interval no probabilistic input is needed beyond
the mass assigned to each binary prefix. A version for any
fixed interval uses the equal-slope estimate.
-/

theorem in_base_grid (p : wordCell t 0 x m z) : (m,z) ∈ jointGrid t := by
  have f : m ∈ jointImage t (cellDiff t m z) := by
    simpa only [← cell_code p] using
      (show translatedCode t (cellDiff t m z) 0 x ∈ jointImage t (cellDiff t m z) by
        rw [translatedCode,mul_zero,add_zero];exact joint_member ..)
  exact mem_biUnion.mpr ⟨cellDiff t m z,mem_range.mpr (Nat.mod_lt _ (by positivity)),
    mem_image.mpr ⟨m,f,Prod.ext rfl (inverse_diff p.1 _)⟩⟩

noncomputable def gridMass (t : ℕ) (μ : ℕ × ℕ → ℝ) :=
  ∑ z ∈ jointGrid t, μ z

noncomputable def gridMoment (t : ℕ) (μ : ℕ × ℕ → ℝ) :=
  6^t * ∑ z ∈ jointGrid t, μ z^2

theorem grid_cauchy : ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℕ, ∀ μ : ℕ × ℕ → ℝ,
    Real.sqrt ((t:ℝ)+1) * (gridMass t μ)^2 ≤ C * gridMoment t μ := by
  obtain ⟨C,c,h⟩ := joint_grid_bound
  refine ⟨C,c,fun t μ => ?_⟩
  have q := sum_mul_sq_le_sq_mul_sq (jointGrid t) (fun _ => (1:ℝ)) μ
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at q
  rw [gridMass,gridMoment,← mul_assoc C]
  exact (mul_le_mul_of_nonneg_left q (Real.sqrt_nonneg _)).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h t) (sum_nonneg fun _ _ => sq_nonneg _))

/-- The nonnegative matrix A is the joint probability of a binary
prefix and a product cell on some part of a translated strip. -/
def StripLaw (t e : ℕ) (a : ℝ) (A : ℕ → ℕ × ℕ → ℝ) (μ : ℕ × ℕ → ℝ) :=
  (∀ x w, 0 ≤ A x w) ∧
  (∀ x ∈ range (2^t), ∀ w, 0 < A x w → wordCell t e x w.1 w.2) ∧
  (∀ x ∈ range (2^t), ∃ S : Finset (ℕ × ℕ), a ≤ ∑ w ∈ S, A x w) ∧
  (∀ w, (∑ x ∈ range (2^t), A x w) ≤ μ w)

variable {e : ℕ} {α : ℝ} {μ : ℕ × ℕ → ℝ} {A : ℕ → ℕ × ℕ → ℝ}

lemma strip_inner (h : StripLaw t e α A μ) (r : x ∈ range (2^t))
    (g : e = 0 ∨ x ∉ uncoveredWords t e) : α ≤ ∑ w ∈ jointGrid t, A x w := by
  obtain ⟨S,u⟩ := h.2.2.1 x r
  have v : ∑ w ∈ S, A x w = ∑ w ∈ S ∩ jointGrid t, A x w := by
    refine (sum_subset inter_subset_left (fun w i j => ?_)).symm
    by_contra z
    have d := h.2.1 x r w (lt_of_le_of_ne (h.1 x w) (Ne.symm z))
    apply j
    refine mem_inter.mpr ⟨i,?_⟩
    rcases g with rfl|b
    · exact in_base_grid d
    exact in_grid d (mem_range.mp r) b
  rw [v] at u
  exact u.trans (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => h.1 _ _))

theorem base_mass (h : StripLaw t 0 α A μ) :
    (2:ℝ)^t * α ≤ gridMass t μ := by
  have q := sum_le_sum (s:=range (2^t)) fun x r => strip_inner h r (Or.inl rfl)
  rw [sum_comm,sum_const,nsmul_eq_mul,card_range] at q
  push_cast at q
  exact q.trans (sum_le_sum (fun w _ => h.2.2.2 w))

theorem translated_mass (h : StripLaw t e α A μ) :
    ((2:ℝ)^t - (uncoveredWords t e).card) * α ≤ gridMass t μ := by
  let S := range (2^t) \ uncoveredWords t e
  have v : uncoveredWords t e ⊆ range (2^t) := filter_subset ..
  have z : (S.card:ℝ) = (2:ℝ)^t - (uncoveredWords t e).card := by
    unfold S
    rw [card_sdiff_of_subset v,Nat.cast_sub (card_le_card v),card_range]
    push_cast
    rfl
  have q := sum_le_sum (s:=S) fun x r =>
    strip_inner h (mem_sdiff.mp r).1 (Or.inr (mem_sdiff.mp r).2)
  rw [sum_comm,sum_const,nsmul_eq_mul,z] at q
  refine q.trans (sum_le_sum fun w _ => le_trans ?_ (h.2.2.2 w))
  exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => h.1 _ _)

end CollatzConjecture.Ceiling.JointGridLaw
