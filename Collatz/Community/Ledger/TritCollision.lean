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
# Explicit collision bound and uniform small-set estimate for h

Compare Naoufal El Jaouhari, doi:10.5281/zenodo.23377671, Prop. 5.5
(unit normalization, n-b82a8c8df0) and the stronger, non-explicit
linear order reported for Weaver in n-ce82556899. No reliance on
either paper. These are bounds for the ternary marginal alone.
Uses jtsonis's InvariantDensity and TaoNaturalDensity together
with JointGridLaw. See also mali n-3727410b08.

* word_law expresses the residue law at any depth using the
  affine intercepts of the actual shortcut words of any length.
* rank_bound and intercept_moment pay for collisions at fixed odd
  count and output residue from the exact first moment of B/2^t.
* energy_by_length: 3^(-k) sum h(k,r)^2 is bounded by
  (t+1)(t/2+2*3^k/2^t) for all k and t. At t=2k this is at most
  (2k+1)(k+2). Only finite recurrences are used to this point.
* trit_small_sets: over any fraction d of the ternary cells, at
  any depth, the probability mass v satisfies v^7 <= 8^7 max(1,C) d^3
  for any sixth-power mixing coefficient C. trit_uniform_power
  obtains one such constant using the project's port of Tao mixing.

Neither the mass at a fixed integer nor an upper bound on the
sign of a stationary component follows from this alone.
-/

namespace CollatzConjecture.Ceiling.TritCollision
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {k e q : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}

/-!
## A finite trit table as an expectation

At each exposed bit of the affine word, only one of the
two branches needs a trit. Tests are periodic at the
remaining trit depth.
-/

def PerTrit (k : ℕ) (F : ℕ → ℝ) : Prop :=
  ∀ x y, Nat.ModEq (3^k) x y → F x = F y

lemma PerTrit.even (h : PerTrit k F) (t : ℕ) : PerTrit k (fun x => F (2^t*x)) :=
  fun _ _ e => h _ _ (e.mul_left _)

lemma trit_pred_div (k : ℕ) : 3^k ∣ 3*(3^(k-1)) := by
  cases k with
  | zero => simp
  | succ k => simp only [Nat.succ_sub_one,pow_succ',dvd_refl]

lemma PerTrit.odd (h : PerTrit k F) (a : ℕ) :
    PerTrit (k-1) (fun x => F (3*x+a)) := by
  intro x y g
  apply h
  exact ((g.mul_left' 3).of_dvd (trit_pred_div k)).add_right _

lemma per_weight (k : ℕ) : PerTrit k (TaoDensity.h k) := by
  intro x y e
  exact h_congr (ZMod.natCast_eq_natCast_iff x y (3^k) |>.mpr e)

lemma PerTrit.product (u : PerTrit k F) : PerTrit k (fun x => h k x*F x) := by
  intro x y e
  dsimp only
  rw [per_weight k x y e,u x y e]

lemma PerTrit.sum_binary (p : PerTrit k F) (t a : ℕ) :
    ∑ x ∈ range (3^k), F (2^t*x+a) = ∑ x ∈ range (3^k), F x := by
  have v (x : ℕ) : F ((2^t*x+a) % 3^k) = F (2^t*x+a) :=
    p _ _ (Nat.mod_modEq _ _)
  simp_rw [← v]
  let g (x : ℕ) := (2^t*x+a) % 3^k
  have s : Set.MapsTo g ↑(range (3^k)) ↑(range (3^k)) :=
    fun x _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  have b : Set.InjOn g ↑(range (3^k)) := by
    intro x h y f e
    have d : Nat.ModEq (3^k) (2^t*x+a) (2^t*y+a) := e
    have w := (Nat.ModEq.add_right_cancel' a d).cancel_left_of_coprime
      (((show Nat.Coprime 3 2 by decide).pow_left k).pow_right t)
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp h),
      Nat.mod_eq_of_lt (mem_range.mp f)] using w
  have r : (range (3^k)).image g = range (3^k) :=
    eq_of_subset_of_card_le (image_subset_iff.mpr s) (card_image_of_injOn b).ge
  exact (sum_image (f:=F) b).symm.trans (congrArg (fun S : Finset ℕ => ∑ x ∈ S, F x) r)

noncomputable def tritMean (k : ℕ) (F : ℕ → ℝ) :=
  (∑ x ∈ range (3^k), h k x * F x)/(3:ℝ)^k

end CollatzConjecture.Ceiling.TritCollision

namespace CollatzConjecture.Ceiling.TritCollision
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {k e q : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}

lemma trit_odd_strip (p : PerTrit (k+1) F) :
    (∑ z ∈ range (3^(k+1)), (if z%3=2 then (3:ℝ)*h k ((2*z-1)/3) else 0)*F (2*z)) =
      3 * ∑ x ∈ range (3^k), h k x * F (3*x+1) := by
  have g : PerTrit k (fun x => F (3*x+1)) := p.odd 1
  rw [pow_succ',sum_three_mul,← g.product.sum_binary 1 1,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [ite_eq_right (by omega : ¬3*x%3=2),ite_eq_right (by omega : ¬(3*x+1)%3=2),
    ite_eq_left (by omega : (3*x+2)%3=2),zero_mul,zero_mul,zero_add,zero_add,pow_one,
    show (2*(3*x+2)-1)/3=2*x+1 by omega,show 2*(3*x+2)=3*(2*x+1)+1 by omega,mul_assoc]

lemma trit_fair_succ (p : PerTrit (k+1) F) :
    2 * tritMean (k+1) (fun x => F (2*x)) =
      tritMean (k+1) F + tritMean k (fun x => F (3*x+1)) := by
  have v := p.product.sum_binary 1 0
  simp only [pow_one,add_zero] at v
  have w : 2 * (∑ x ∈ range (3^(k+1)), h (k+1) x * F (2*x)) =
     (∑ x ∈ range (3^(k+1)), h (k+1) (2*x)*F (2*x)) +
     (∑ z ∈ range (3^(k+1)), (if z%3=2 then (3:ℝ)*h k ((2*z-1)/3) else 0)*F (2*z)) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x r => ?_
    rw [h_exact k x (mem_range.mp r)]
    split <;> ring
  rw [v,trit_odd_strip p] at w
  rw [tritMean,tritMean,tritMean,← mul_div_assoc,w,pow_succ (3:ℝ)]
  field_simp

lemma trit_fair (p : PerTrit k F) :
    2 * tritMean k (fun x => F (2*x)) =
      tritMean k F + tritMean (k-1) (fun x => F (3*x+1)) := by
  cases k with
  | zero =>
    have e : F 1 = F 0 := p _ _ (by simp [Nat.ModEq])
    simp [tritMean,e,two_mul]
  | succ k => exact trit_fair_succ p

end CollatzConjecture.Ceiling.TritCollision

namespace CollatzConjecture.Ceiling.TritCollision
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {k e q : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}

/-!
## The two continuations of a fair binary word
-/

lemma child_even (u : shortcutStep^[t] x % 2 = 0) :
    interceptAt (t+1) x = interceptAt t x ∧
    shortcutOddCount (t+1) x = shortcutOddCount t x := by
  have v : shortcutOddCount (t+1) x = shortcutOddCount t x := by
    rw [shortcutOddCount_succ_last,u,add_zero]
  have z : 2*shortcutStep (shortcutStep^[t] x) = shortcutStep^[t] x := by
    rw [shortcutStep,ite_eq_left (Nat.even_iff.mpr u)]
    omega
  have a := intercept_sum (t+1) x
  rw [Function.iterate_succ_apply',v,pow_succ (2:ℕ),mul_assoc,z,← intercept_sum] at a
  exact ⟨Nat.add_right_cancel a,v⟩

lemma child_odd (u : shortcutStep^[t] x % 2 = 1) :
    interceptAt (t+1) x = 3*interceptAt t x + 2^t ∧
    shortcutOddCount (t+1) x = shortcutOddCount t x + 1 := by
  have v : shortcutOddCount (t+1) x = shortcutOddCount t x+1 := by
    rw [shortcutOddCount_succ_last,u]
  have z : 2*shortcutStep (shortcutStep^[t] x) = 3*shortcutStep^[t] x+1 := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]
    omega
  have a := intercept_sum (t+1) x
  rw [Function.iterate_succ_apply',v,pow_succ (2:ℕ),mul_assoc (2^t),z,
    mul_add,mul_one,mul_left_comm (2^t) 3,← intercept_sum,pow_succ' (3:ℕ),mul_assoc 3] at a
  exact ⟨by omega,v⟩

lemma binary_sum (f : ℕ → ℝ) (t : ℕ) :
    ∑ x ∈ range (2^(t+1)), f x =
      ∑ x ∈ range (2^t), (f x + f (x+2^t)) := by
  rw [pow_succ,mul_two,sum_range_add,sum_add_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => congrArg f (Nat.add_comm ..))

lemma child_parity (t x : ℕ) :
    shortcutStep^[t] x % 2 + shortcutStep^[t] (x+2^t) % 2 = 1 := by
  have p := shortcutIterate_add_two_pow_mul t x 1
  rw [mul_one,mul_one] at p
  have v : 3^shortcutOddCount t x % 2 = 1 := Nat.odd_iff.mp
    (show Odd (3:ℕ) by decide).pow
  omega

lemma word_expand (G : ℕ → ℕ → ℝ) (t : ℕ) :
    ∑ x ∈ range (2^(t+1)), G (interceptAt (t+1) x) (shortcutOddCount (t+1) x) =
    ∑ x ∈ range (2^t),
     (G (interceptAt t x) (shortcutOddCount t x) +
      G (3*interceptAt t x+2^t) (shortcutOddCount t x+1)) := by
  rw [binary_sum]
  refine sum_congr rfl fun x _ => ?_
  have h := child_parity t x
  have f := intercept_shift t x 1
  have g := shortcutOddCount_add_pow t x 1
  rw [mul_one] at f g
  rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[t] x) with e|e
  · obtain ⟨a,b⟩ := child_even e
    obtain ⟨r,s⟩ := child_odd (show shortcutStep^[t] (x+2^t) % 2 = 1 by omega)
    rw [a,b,r,s,f,g]
  obtain ⟨a,b⟩ := child_odd e
  obtain ⟨r,s⟩ := child_even (show shortcutStep^[t] (x+2^t) % 2 = 0 by omega)
  rw [a,b,r,s,f,g,add_comm]

end CollatzConjecture.Ceiling.TritCollision

namespace CollatzConjecture.Ceiling.TritCollision
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {k e q : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}

noncomputable def wordTrit (k : ℕ) (F : ℕ → ℝ) (b j : ℕ) :=
  tritMean (k-j) (fun u => F (b+3^j*u))

lemma after_odd (k t b j : ℕ) (F : ℕ → ℝ) :
    wordTrit k F (3*b+2^t) (j+1) =
      wordTrit (k-1) (fun u => F (3*u+2^t)) b j := by
  rw [wordTrit,wordTrit,← Nat.sub_sub,Nat.sub_right_comm]
  exact congrArg (tritMean _) (funext fun u => congrArg F (by ring))

theorem word_law (p : PerTrit k F) (t : ℕ) :
    ∑ x ∈ range (2^t), wordTrit k F (interceptAt t x) (shortcutOddCount t x) =
    (2:ℝ)^t*tritMean k (fun u => F (2^t*u)) := by
  induction t generalizing F k with
  | zero =>
    simp [wordTrit,interceptAt,shortcutOddCount]
  | succ t ih =>
    rw [word_expand,sum_add_distrib]
    simp_rw [after_odd]
    rw [ih p,ih (p.odd (2^t)),← mul_add,pow_succ (2:ℝ),mul_assoc]
    have v := trit_fair (p.even t)
    have l : (fun x => F (2^t*(2*x))) = fun x => F (2^(t+1)*x) :=
      funext fun _ => congrArg F (by ring)
    have r : (fun x => F (2^t*(3*x+1))) = (fun x => F (3*(2^t*x)+2^t)) :=
      funext fun _ => congrArg F (by ring)
    rw [l,r] at v
    exact congrArg ((2:ℝ)^t * ·) v.symm

theorem intercept_moment (t : ℕ) :
    4 * (∑ x ∈ range (2^t), (interceptAt t x:ℝ)) = t*(2:ℝ)^t*2^t := by
  induction t with
  | zero => simp [interceptAt]
  | succ t ih =>
    have w := word_expand (fun b _ => (b:ℝ)) t
    rw [w]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,
      sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,pow_succ]
    linarith only [ih]

end CollatzConjecture.Ceiling.TritCollision

namespace CollatzConjecture.Ceiling.TritCollision
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {k e q : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}

/-!
## Each collision after a given odd count costs an entire period

With a fixed odd count, different binary words have different
intercepts. When they contribute to one residue, these intercepts
are in the same congruence class. Their quotients are distinct.
-/

def byCount (t j : ℕ) :=
  (range (2^t)).filter fun x => shortcutOddCount t x = j

def byOutput (k t j b : ℕ) :=
  (byCount t j).filter fun x => interceptAt t x % 3^k = b

lemma word_rank (k t j b x : ℕ) :
    ((byOutput k t j b).filter
      (fun y => interceptAt t y / 3^k ≤ interceptAt t x / 3^k)).card ≤
        interceptAt t x / 3^k + 1 := by
  refine le_trans ?_ (card_range (interceptAt t x / 3^k + 1)).le
  refine card_le_card_of_injOn (fun a => interceptAt t a / 3^k) ?_ ?_
  · intro y h
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  intro u q v z e
  obtain ⟨h,f⟩ := mem_filter.mp (mem_filter.mp q).1
  obtain ⟨l,g⟩ := mem_filter.mp (mem_filter.mp z).1
  have p := Nat.mod_add_div (interceptAt t u) (3^k)
  have w := Nat.mod_add_div (interceptAt t v) (3^k)
  dsimp only at e
  rw [e,f,← g,w] at p
  refine joint_injective (d:=0) (mem_range.mp (mem_filter.mp h).1)
    (mem_range.mp (mem_filter.mp l).1) ?_
    ((mem_filter.mp h).2.trans (mem_filter.mp l).2.symm)
  simp only [jointCode,Nat.zero_mod,add_zero,p]

noncomputable def rankCost (k t x : ℕ) :=
  (interceptAt t x:ℝ) / 3^k + 1

lemma rank_bound (k t j b : ℕ) :
    ((byOutput k t j b).card:ℝ)^2 ≤
      2 * ∑ x ∈ byOutput k t j b, rankCost k t x := by
  refine (ordered_sum _ (fun x => interceptAt t x / 3^k)).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by norm_num))
  have g := Nat.cast_le (α:=ℝ) |>.mpr (word_rank k t j b x)
  rw [Nat.cast_add,Nat.cast_one] at g
  refine g.trans (add_le_add_left ?_ _)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (interceptAt t x) (3^k)

lemma rank_total (k t : ℕ) :
    ∑ x ∈ range (2^t), rankCost k t x =
      (2:ℝ)^t * ((t:ℝ)*2^t/(4*3^k)+1) := by
  simp only [rankCost,sum_add_distrib,← sum_div,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,mul_one]
  field_simp
  linarith only [intercept_moment t]

end CollatzConjecture.Ceiling.TritCollision

namespace CollatzConjecture.Ceiling.TritCollision
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {k e q : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}

lemma PerTrit.sq (p : PerTrit k F) : PerTrit k (fun x => F x ^ 2) :=
  fun x y q => congrArg (· ^ 2) (p x y q)

lemma word_single (p : PerTrit k F) (t j u b : ℕ) (a : ℝ) :
    2*a*(∑ x ∈ byOutput k t j b, F (interceptAt t x + u)) ≤
      a^2 * F (b+u)^2 + 2 * ∑ x ∈ byOutput k t j b, rankCost k t x := by
  have v : ∑ x ∈ byOutput k t j b, F (interceptAt t x + u) =
      (byOutput k t j b).card * F (b+u) := by
    have eq (x) (h : x ∈ byOutput k t j b) : F (interceptAt t x + u) = F (b+u) := by
      have r : interceptAt t x % 3^k = b := (mem_filter.mp h).2
      rw [← r]
      exact p _ _ ((Nat.mod_modEq _ _).symm.add_right u)
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  rw [v]
  linarith only [rank_bound k t j b,sq_nonneg (a*F (b+u)-(byOutput k t j b).card)]

lemma word_row (p : PerTrit k F) (t j u : ℕ) (a : ℝ) :
    2*a*(∑ x ∈ byCount t j, F (interceptAt t x + u)) ≤
      a^2 * (∑ z ∈ range (3^k), F z ^ 2) + 2 * ∑ x ∈ byCount t j, rankCost k t x := by
  have m : ∀ i ∈ byCount t j, interceptAt t i % 3^k ∈ range (3^k) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  have v := sum_le_sum (s:=range (3^k)) fun b _ => word_single p t j u b a
  unfold byOutput at v
  have w := p.sq.sum_binary 0 u
  simp only [pow_zero,one_mul] at w
  rw [← mul_sum,sum_fiberwise_of_maps_to m,sum_add_distrib,← mul_sum,w,← mul_sum,
    sum_fiberwise_of_maps_to m] at v
  exact v

end CollatzConjecture.Ceiling.TritCollision

namespace CollatzConjecture.Ceiling.TritCollision
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {k e q : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}

lemma trit_ceiling (k : ℕ) {G : ℕ → ℝ} {a B : ℝ} (l : ∀ u, a * G u ≤ B) :
    a * tritMean k G ≤ B := by
  rw [tritMean,← mul_div_assoc,div_le_iff₀ (by positivity),mul_sum,mul_comm B,← h_sum k,sum_mul]
  refine sum_le_sum fun u _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (l u) (h_nonneg k u)

lemma word_weight (k j : ℕ) (S : Finset ℕ) (b : ℕ → ℕ) (F : ℕ → ℝ) :
    ∑ x ∈ S, wordTrit k F (b x) j =
      tritMean (k-j) (fun u => ∑ x ∈ S, F (b x+3^j*u)) := by
  simp only [wordTrit,tritMean,← sum_div,mul_sum]
  rw [sum_comm]

lemma word_slice (p : PerTrit k F) (t j : ℕ) (a : ℝ) :
    2*a*(∑ x ∈ byCount t j, wordTrit k F (interceptAt t x) (shortcutOddCount t x)) ≤
      a^2 * (∑ z ∈ range (3^k), F z ^ 2) + 2 * ∑ x ∈ byCount t j, rankCost k t x := by
  have v (x) (h : x ∈ byCount t j) :
      wordTrit k F (interceptAt t x) (shortcutOddCount t x) = wordTrit k F (interceptAt t x) j :=
    congrArg (wordTrit k F (interceptAt t x)) (mem_filter.mp h).2
  rw [sum_congr rfl v,word_weight]
  exact trit_ceiling _ (fun u => word_row p t j (3^j*u) a)

theorem word_dual (p : PerTrit k F) (t : ℕ) (a : ℝ) :
    2*a*((2:ℝ)^t*tritMean k (fun u => F (2^t*u))) ≤
      ((t:ℝ)+1)*(a^2 * ∑ z ∈ range (3^k), F z ^ 2) +
      2 * ((2:ℝ)^t * ((t:ℝ)*2^t/(4*3^k)+1)) := by
  have m : ∀ i ∈ range (2^t), shortcutOddCount t i ∈ range (t+1) :=
    fun i _ => mem_range.mpr (Nat.lt_succ_of_le (shortcutOddCount_le t i))
  have v := sum_le_sum (s:=range (t+1)) fun j _ => word_slice p t j a
  unfold byCount at v
  rw [← mul_sum,sum_fiberwise_of_maps_to m,word_law p t,sum_add_distrib,sum_const,card_range,
    nsmul_eq_mul,Nat.cast_succ,← mul_sum,sum_fiberwise_of_maps_to m,rank_total] at v
  exact v

end CollatzConjecture.Ceiling.TritCollision

namespace CollatzConjecture.Ceiling.TritCollision
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {k e q : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}

lemma trit_undo (k t : ℕ) : ∃ v, Nat.ModEq (3^k) (v * 2^t) 1 := by
  have g : 3^k % 2 = 1 := by
    simpa [Nat.ModEq] using Nat.ModEq.pow k (show Nat.ModEq 2 3 1 by decide)
  have f : Nat.ModEq (3^k) ((3^k / 2 + 1) * 2) 1 := by
    have d := Nat.mod_add_div (3^k) 2
    rw [g] at d
    rw [show (3^k / 2 + 1)*2 = 3^k*1+1 by omega]
    exact Nat.ModEq.modulus_mul_add
  exact ⟨(3^k / 2 + 1)^t,by simpa only [mul_pow,one_pow] using f.pow t⟩

noncomputable def tritEnergy (k : ℕ) :=
  (∑ z ∈ range (3^k), (h k z) ^ 2)/(3:ℝ)^k

theorem word_energy (k t : ℕ) (a : ℝ) :
    2*a*((2:ℝ)^t*tritEnergy k) ≤
      ((t:ℝ)+1)*(a^2 * (tritEnergy k * 3^k)) +
      2 * ((2:ℝ)^t * ((t:ℝ)*2^t/(4*3^k)+1)) := by
  obtain ⟨v,hv⟩ := trit_undo k t
  let F (u : ℕ) := h k (v*u)
  have p : PerTrit k F := fun _ _ g => per_weight k _ _ (g.mul_left v)
  have e (u : ℕ) : F (2^t*u) = h k u := by
    unfold F
    rw [← mul_assoc]
    exact per_weight _ _ _ (by simpa only [one_mul] using hv.mul_right u)
  have c := p.sq.sum_binary t 0
  simp only [add_zero,e] at c
  have l := word_dual p t a
  simp only [e,tritMean,← c,← sq] at l
  unfold tritEnergy
  rw [div_mul_cancel₀ _ (by positivity)]
  exact l

end CollatzConjecture.Ceiling.TritCollision

namespace CollatzConjecture.Ceiling.TritCollision
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {k e q : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}

theorem energy_by_length (k t : ℕ) :
    tritEnergy k ≤ ((t:ℝ)+1)*(t/2+2*3^k/2^t) := by
  have v := word_energy k t (2^t / (((t:ℝ)+1)*3^k))
  field_simp at v ⊢
  linarith only [v]

theorem trit_energy_bound (k : ℕ) :
    tritEnergy k ≤ (2*(k:ℝ)+1)*(k+2) := by
  refine (energy_by_length k (2*k)).trans ?_
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have f : (3:ℝ)^k ≤ 2^(2*k) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have g : (2:ℝ)*3^k/2^(2*k) ≤ 2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [f])
  linarith only [g]

theorem trit_energy_scaled (k : ℕ) :
    (∑ z ∈ range (3^k), (h k z) ^ 2) ≤ (2*(k:ℝ)+1)*(k+2) * 3^k :=
  (div_le_iff₀ (by positivity)).mp (trit_energy_bound k)

end CollatzConjecture.Ceiling.TritCollision

namespace CollatzConjecture.Ceiling.TritCollision
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {k e q : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}

lemma PerTrit.blocks (p : PerTrit k F) (s : ℕ) :
    ∑ y ∈ range (3^k * s), F y = (s:ℝ) * ∑ y ∈ range (3^k), F y := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    exact congrArg (_+·) (sum_congr rfl fun y _ => p _ _ Nat.ModEq.modulus_mul_add)

theorem energy_lift (v : k ≤ m) :
    (∑ z ∈ range (3^m), (h k z) ^ 2) ≤ (2*(k:ℝ)+1)*(k+2) * 3^m := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le v
  rw [pow_add,pow_add,(per_weight k).sq.blocks,Nat.cast_pow,Nat.cast_ofNat,
    mul_comm (3^s:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (trit_energy_scaled _) (by positivity)

lemma trit_card_square (v : k ≤ m) (g : S ⊆ range (3^m)) :
    (∑ z ∈ S, h k z)^2 ≤ S.card * ((2*(k:ℝ)+1)*(k+2) * 3^m) := by
  have v₁ := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (h k)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at v₁
  exact v₁.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg g (fun _ _ _ => sq_nonneg _)).trans (energy_lift v))
    (by positivity))

lemma trit_card_scaled (v : k ≤ m) (g : S ⊆ range (3^m)) :
    (∑ z ∈ S, h k z)/(3:ℝ)^m ≤ ((3/2:ℝ)*(k+1))*Real.sqrt (S.card/(3:ℝ)^m) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have l : (2*(k:ℝ)+1)*(k+2) ≤ ((3/2:ℝ)*(k+1))^2 := by
    linarith only [sq_nonneg ((k:ℝ)-1)]
  have z := (trit_card_square v g).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l (by positivity)) (by positivity))
  field_simp
  linarith only [z]

end CollatzConjecture.Ceiling.TritCollision

namespace CollatzConjecture.Ceiling.TritCollision
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {k e q : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}

/-- The two-depth estimate used by TaoDensity.h_osc. -/
def TritMix (C : ℝ) :=
  0 < C ∧ ∀ k m : ℕ, 1 ≤ k → k ≤ m →
    ∑ y ∈ range (3^m), |h m y - h k y| ≤ (3:ℝ)^m * (C / (k:ℝ)^6)

variable {C : ℝ}

theorem trit_cut (p : TritMix C) (q : 1 ≤ j) (g : S ⊆ range (3^k)) :
    (∑ z ∈ S, h k z)/(3:ℝ)^k ≤
      (3*(j:ℝ))*Real.sqrt (S.card/(3:ℝ)^k) + C/(j:ℝ)^6 := by
  have t := p.1
  rcases le_total k j with v|v
  · refine (trit_card_scaled le_rfl g).trans ((mul_le_mul_of_nonneg_right ?_
      (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))
    have e : (k:ℝ) ≤ j := by exact_mod_cast v
    have d : 1 ≤ (j:ℝ) := by exact_mod_cast q
    linarith
  have l : ∑ z ∈ S, h k z ≤ (∑ z ∈ S, h j z) + (3:ℝ)^k * (C/(j:ℝ)^6) := by
    refine le_trans (b:=∑ z ∈ S, (h j z + |h k z - h j z|)) ?_ ?_
    · exact sum_le_sum fun z _ => by linarith only [le_abs_self (h k z - h j z)]
    rw [sum_add_distrib]
    exact add_le_add le_rfl ((sum_le_sum_of_subset_of_nonneg g
      (fun _ _ _ => abs_nonneg _)).trans (p.2 _ _ q v))
  refine (div_le_div_of_nonneg_right l (by positivity)).trans ?_
  rw [add_div,mul_comm ((3:ℝ)^k),mul_div_cancel_right₀ _ (by positivity)]
  refine add_le_add ((trit_card_scaled v g).trans (mul_le_mul_of_nonneg_right ?_
    (Real.sqrt_nonneg _))) le_rfl
  have d : 1 ≤ (j:ℝ) := by exact_mod_cast q
  linarith

end CollatzConjecture.Ceiling.TritCollision

namespace CollatzConjecture.Ceiling.TritCollision
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {k e q : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}

lemma trit_select {C u : ℝ} (p : 0 < u) (b : u ≤ C) :
    ∃ j : ℕ, 1 ≤ j ∧ C ≤ (j:ℝ)^7*u ∧ (j:ℝ)^7*u ≤ 2^7*C := by
  have v : ∃ t : ℕ, C ≤ (t:ℝ)^7*u := by
    obtain ⟨t,d⟩ := exists_nat_gt (C/u)
    have h : 0 < (t:ℝ) := lt_trans (div_pos (p.trans_le b) p) d
    have r : 1 ≤ (t:ℝ) := by
      exact_mod_cast (show 1 ≤ t from Nat.succ_le_of_lt (by exact_mod_cast h))
    exact ⟨t,(div_le_iff₀ p).mp (d.le.trans (le_self_pow₀ r (by decide)))⟩
  let j := Nat.find v
  have l : C ≤ (j:ℝ)^7*u := Nat.find_spec v
  have q : 1 ≤ j := by
    by_contra! h
    rw [show j=0 by omega] at l
    norm_num at l
    linarith
  refine ⟨j,q,l,?_⟩
  by_cases a : j=1
  · rw [a,Nat.cast_one,one_pow,one_mul]
    linarith
  have g : (↑(j-1:ℕ):ℝ)^7*u < C := lt_of_not_ge (Nat.find_min v (show j-1 < j by omega))
  have w : (j:ℝ) ≤ 2*(↑(j-1:ℕ):ℝ) := by exact_mod_cast (show j ≤ 2*(j-1) by omega)
  calc
    _ ≤ (2*(↑(j-1:ℕ):ℝ))^7*u := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) w _) p.le
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left g.le (by norm_num)

end CollatzConjecture.Ceiling.TritCollision

namespace CollatzConjecture.Ceiling.TritCollision
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {k e q : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}

lemma trit_optimize {C v δ : ℝ} (p : 0 < δ) (b : δ ≤ 1) (w : 0 ≤ v)
    (f : ∀ j : ℕ, 1 ≤ j → v ≤ 3*(j:ℝ)*Real.sqrt δ + C/(j:ℝ)^6) :
    v^7 ≤ 8^7 * max 1 C * δ^3 := by
  let u := Real.sqrt δ
  obtain ⟨j,q,l,r⟩ := trit_select (Real.sqrt_pos.mpr p)
    ((Real.sqrt_le_one.mpr b).trans (le_max_left 1 C))
  have g : C/(j:ℝ)^6 ≤ j*u := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    exact ((le_max_right _ C).trans l).trans_eq (by unfold u; ring)
  have e : v ≤ 4*j*u := by
    have d := f j q
    change v ≤ 3*(j:ℝ)*u + C/(j:ℝ)^6 at d
    linarith only [g,d]
  have z : u^2 = δ := Real.sq_sqrt p.le
  calc
    _ ≤ (4*(j:ℝ)*u)^7 := pow_le_pow_left₀ w e _
    _ = 4^7 * ((j:ℝ)^7*u) * δ^3 := by rw [← z]; ring
    _ ≤ 4^7 * (2^7 * max 1 C) * δ^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r (by norm_num)) (by positivity)
    _ = _ := by ring

/-- All fractions of ternary cells, at all depths, with one constant. -/
theorem trit_small_sets {C : ℝ} (p : TritMix C) (g : S ⊆ range (3^k)) :
    ((∑ z ∈ S, h k z)/(3:ℝ)^k)^7 ≤
      8^7 * max 1 C * ((S.card:ℝ)/3^k)^3 := by
  rcases S.eq_empty_or_nonempty with s|s
  · simp [s]
  have v := card_pos.mpr s
  have b := card_le_card g
  rw [card_range] at b
  exact trit_optimize (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact_mod_cast b))
    (div_nonneg (sum_nonneg (fun _ _ => h_nonneg ..)) (by positivity))
    (fun j q => trit_cut p q g)

theorem trit_uniform_power : ∃ A : ℝ, 0 < A ∧ ∀ (k : ℕ) (S : Finset ℕ), S ⊆ range (3^k) →
    ((∑ z ∈ S, h k z)/(3:ℝ)^k)^7 ≤ A * ((S.card:ℝ)/3^k)^3 := by
  obtain ⟨C,c⟩ := (show ∃ C : ℝ, TritMix C from h_osc)
  exact ⟨8^7*max 1 C,by positivity,fun _ _ g => trit_small_sets c g⟩

end CollatzConjecture.Ceiling.TritCollision
