import Collatz.Community.Ledger.PairMergeRate
import Collatz.Community.Ledger.MovingLandingLaw

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff.
-/

/-!
# First entry after conditioning on arbitrary residue classes

This extends (B) of Anton Shakov's n-aaa1584b19 to a family of
conditional samples. The samples may be very thin. The proof uses
the folded-chain rate from PairMergeRate and the interval theorem
in MovingLandingLaw. No selected-candidate result (A) is assumed
or claimed.

* coupling: for any label invariant above R and stride u <= 2^d,
  a uniform coupling to each column of an odd-stride sample, with
  charge independent of the number of columns.
* uniform_selection, uniform_residues: select any nonempty subset
  of residues. Both conventions 1..u and 0..u-1 are supported,
  with positive starts. Take N consecutive quotient values starting
  at s <= B*N. For each desired accuracy and fixed B, one L works
  simultaneously for all choices satisfying
  N >= L * 2^(L*(d+1)) * (R+1).
* octave: on [2^(m+d), 2^(m+d+1)) keep any nonempty subset of
  d-bit residues. The resulting empirical first-entry law tends
  to the full limiting law in l1 whenever d=o(m) and log(R+1)=o(m).
  The conclusion includes the missing coordinate.

This compares distributions of labels. It does not assert an
upper bound on the mass of any individual basin.
-/

namespace CollatzConjecture.Ceiling.ResidueLanding
open Finset Filter Topology PairChainDescent PairChainMerge InvariantDensity TaoDensity PairMergeRate MovingLanding
open scoped Classical

variable {a b c d i j k l m n p q r u v w x y N R : ℕ} {α : Type*}

/-!
## Equal odd strides

The unread coordinates have the same odd slope.  On every full
binary block this gives precisely the folded chain with initial
gap zero, even when the arithmetic progression has small density.
-/

lemma odd_block (h : Odd q) (a b k : ℕ) :
    (∑ i ∈ range (2^k), bitMark (¬ Aligned 0 k (a+q*i) (b+q*i))) =
      2^k*afterBits k pairLive (0,(b:ℤ)-a) := by
  let z : ℤ := (b:ℤ)-a
  have t := affine_average k (affStart 0 z a b)
    (h.natCast (R:=ℤ)) (h.natCast (R:=ℤ)) pairLive
  refine Eq.trans ?_ t
  refine sum_congr rfl fun i _ => ?_
  have e : affState (affStart 0 z a b) q q i =
      affStart 0 z (a+q*i) (b+q*i) := by
    simp [affState,affStart,add_right_comm]
  have r : relation 0 z (a+q*i) (b+q*i) := by
    simp [relation,z]
    ring
  rw [e,pairLive,Ne,aff_iff r]

theorem odd_rate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q a b d k N : ℕ, Odd q → a ≤ b+q → b ≤ a+q → q ≤ 2^d →
      (∑ i ∈ range N, bitMark (¬ Aligned 0 k (a+q*i) (b+q*i))) ≤
        C * (1+Real.sqrt d) * (N+2^k)/Real.sqrt ((k:ℝ)+1) := by
  obtain ⟨C,c,h⟩ := uniform_pair_rate
  refine ⟨C,c,fun q a b d k N u f g l => ?_⟩
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine finite_chunks (by positivity) (by positivity) (fun _ => (bit_bounds _).1)
    (fun x => ?_) N
  simp only [Nat.mul_add,← Nat.add_assoc]
  rw [odd_block u,mul_left_comm]
  have t : ((↑(b+q*x):ℤ)-↑(a+q*x)).natAbs ≤ 2^d := by omega
  have e := h (0,(↑(b+q*x):ℤ)-↑(a+q*x)) d k (by simpa using t)
  rw [mul_comm (C * _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [bitSize,gapSize] using e

end CollatzConjecture.Ceiling.ResidueLanding

namespace CollatzConjecture.Ceiling.ResidueLanding
open Finset Filter Topology PairChainDescent PairChainMerge InvariantDensity TaoDensity PairMergeRate MovingLanding
open scoped Classical

variable {a b c d i j k l m n p q r u v w x y N R : ℕ} {α : Type*}

/-!
## Remove powers of two from the stride by following the actual orbit

For every step the new representative is positive and at most
the new stride.  The same induction works for arbitrary labels
invariant only above a specified cutoff.
-/

lemma even_row (h : 0 < a) (l : a ≤ 2*q) :
    ∃ b v : ℕ, 0 < b ∧ b ≤ v*q ∧ Odd v ∧ v ≤ 3 ∧
      ∀ i : ℕ, T (a+(2*q)*i) = b+(v*q)*i := by
  rcases Nat.even_or_odd a with ⟨x,e⟩|o
  · refine ⟨x,1,by omega,by omega,⟨0,rfl⟩,by decide,fun i => ?_⟩
    rw [one_mul,e,← two_mul,mul_assoc,← mul_add,T_even]
  refine ⟨T a,3,?_,?_,⟨1,rfl⟩,le_rfl,fun i => ?_⟩
  · have := T_odd o
    omega
  · have := T_odd o
    obtain ⟨j,hj⟩ := o
    omega
  have g : Odd (a+(2*q)*i) := by
    rw [mul_assoc]
    exact o.add_even (even_two_mul _)
  rw [mul_assoc 3,mul_assoc 2]
  rw [mul_assoc 2] at g
  have := T_odd g
  have := T_odd o
  omega

variable {F : ℕ → α}

lemma strip (g : ∀ x > R, F (T x) = F x) (t : Odd q)
    (h : 0 < a) (l : a ≤ 2^r*q) :
    ∃ b v : ℕ, 0 < b ∧ b ≤ v ∧ Odd v ∧ v ≤ 3^r*q ∧
      ∀ i > R, F (a+(2^r*q)*i) = F (b+v*i) := by
  induction r generalizing q a with
  | zero => exact ⟨a,q,h,by simpa using l,t,by simp,fun _ _ => by simp⟩
  | succ r ih =>
    rw [pow_succ' 2,mul_assoc 2] at l ⊢
    obtain ⟨c,w,u,s,f,e,p⟩ := even_row h l
    rw [mul_left_comm] at s
    obtain ⟨b,v,j,z,o,B,P⟩ := ih (f.mul t) u s
    refine ⟨b,v,j,z,o,?_,fun i hi => ?_⟩
    · rw [pow_succ,mul_assoc]
      exact B.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ e))
    have y : i ≤ 2*(2^r*q)*i :=
      Nat.le_mul_of_pos_left _ (by have := t.pos;positivity)
    rw [← g _ (show R < a+2*(2^r*q)*i by omega),p,mul_left_comm w,P i hi]

theorem odd_image (g : ∀ x > R, F (T x) = F x) (h : 0 < a) (l : a ≤ u) (z : u ≤ 2^d) :
    ∃ b q : ℕ, 0 < b ∧ b ≤ q ∧ Odd q ∧ q ≤ 2^(2*d) ∧
      ∀ i > R, F (a+u*i) = F (b+q*i) := by
  obtain ⟨r,q,t,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : u ≠ 0)
  obtain ⟨b,v,j,s,o,B,P⟩ := strip g t h l
  refine ⟨b,v,j,s,o,B.trans ?_,P⟩
  rw [mul_comm 2 d,pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left z 2)
  rw [mul_pow,← pow_mul, mul_comm r 2,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) r)
    (Nat.le_self_pow (by decide) q)

end CollatzConjecture.Ceiling.ResidueLanding

namespace CollatzConjecture.Ceiling.ResidueLanding
open Finset Filter Topology PairChainDescent PairChainMerge InvariantDensity TaoDensity PairMergeRate MovingLanding
open scoped Classical

variable {a b c d i j k l m n p q r u v w x y N R : ℕ} {α : Type*}

/-!
## A finite comparison valid without a loss by the number of columns

Push one column through its known low bits.  Couple the resulting
odd progression to each column of the same stride by the quotient
index.  The price is uniform in the chosen representative.
-/

noncomputable def charge (C : ℝ) (R d k N : ℕ) :=
  (2:ℝ)^k * (R+1) + C * (1+Real.sqrt (2*d)) * (N+2^k)/Real.sqrt ((k:ℝ)+1)

theorem coupling :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : ℕ → α) (R d k u a : ℕ),
      (∀ x > R, F (T x) = F x) → 0 < a → a ≤ u → u ≤ 2^d →
      ∃ q : ℕ, 0 < q ∧ ∀ (c s N : ℕ), c ≤ q →
        (∑ i ∈ range N,
          bitMark (F (a+u*(s+i)) ≠ F (c+q*(s+i)))) ≤ charge C R d k N := by
  obtain ⟨C,c0,H⟩ := odd_rate
  refine ⟨C,c0,fun F R d k u a g h l z => ?_⟩
  obtain ⟨b,q,_,f,o,e,p⟩ := odd_image g h l z
  refine ⟨q,o.pos,fun c s N v => ?_⟩
  have E := H q (b+q*s) (c+q*s) (2*d) k N o (by omega) (by omega) e
  rw [Nat.cast_mul,Nat.cast_ofNat] at E
  let A (i : ℕ) := Aligned 0 k (b+q*s+q*i) (c+q*s+q*i)
  have B (i : ℕ) :
      bitMark (F (a+u*(s+i)) ≠ F (c+q*(s+i))) ≤
        bitMark (i ≤ 2^k*R) + bitMark (¬ A i) := by
    by_cases w : i ≤ 2^k*R
    · rw [show bitMark (i ≤ 2^k*R) = 1 by simp [bitMark,w]]
      exact (bit_bounds _).2.trans (le_add_of_nonneg_right (bit_bounds _).1)
    rw [show bitMark (i ≤ 2^k*R) = 0 by simp [bitMark,w],zero_add]
    by_cases y : A i
    · have r : R ≤ 2^k*R := Nat.le_mul_of_pos_left _ (by positivity)
      have t : i ≤ q*i := Nat.le_mul_of_pos_left _ o.pos
      rw [p _ (by omega),Nat.mul_add,← Nat.add_assoc,← Nat.add_assoc,
        ← keep_label (k:=k) (x:=b+q*s+q*i) g (by omega),
        ← keep_label (k:=k) (x:=c+q*s+q*i) g (by omega),y.1]
      simpa [bitMark] using (bit_bounds (¬ A i)).1
    simpa [bitMark,y] using (bit_bounds (F (a+u*(s+i)) ≠ F (c+q*(s+i)))).2
  refine le_trans (sum_le_sum (s:=range N) fun i _ => B i) ?_
  rw [sum_add_distrib,charge]
  refine add_le_add ((finite_prefix N (2^k*R)).trans ?_) E
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_add,mul_one]
  exact add_le_add le_rfl (one_le_pow₀ (by norm_num))

end CollatzConjecture.Ceiling.ResidueLanding

namespace CollatzConjecture.Ceiling.ResidueLanding
open Finset Filter Topology PairChainDescent PairChainMerge InvariantDensity TaoDensity PairMergeRate MovingLanding
open scoped Classical

variable {a b c d i j k l m n p q r u v w x y N R : ℕ} {α : Type*}

/-!
## From a coupling to a comparison of distributions

All the coordinates, even the missing one, share one allowance.
-/

noncomputable def freq (F : ℕ → α) (u a s N : ℕ) (y : α) :=
  (∑ i ∈ range N, bitMark (F (a+u*(s+i)) = y)) / N

lemma one_mark (x : α) (A : Finset α) :
    (∑ y ∈ A, bitMark (x = y)) ≤ 1 := by
  simp [bitMark,eq_comm (a:=x)]
  split <;> norm_num

lemma diff_mark (x y : α) (A : Finset α) :
    (∑ z ∈ A, |bitMark (x = z) - bitMark (y = z)|) ≤ 2*bitMark (x ≠ y) := by
  by_cases e : x = y
  · simp [bitMark,e]
  rw [show bitMark (x ≠ y) = 1 by simp [bitMark,e],mul_one]
  refine le_trans (sum_le_sum (s:=A) fun z _ =>
    (abs_sub ..).trans_eq (congrArg₂ (· + ·)
      (abs_of_nonneg (bit_bounds (x = z)).1)
      (abs_of_nonneg (bit_bounds (y = z)).1))) ?_
  rw [sum_add_distrib]
  linarith [one_mark x A,one_mark y A]

theorem freq_comparison (F : ℕ → α) (u a q c s N : ℕ) (A : Finset α) :
    (∑ z ∈ A, |freq F u a s N z - freq F q c s N z|) ≤
      (2*(∑ i ∈ range N, bitMark (F (a+u*(s+i)) ≠ F (c+q*(s+i))))) / N := by
  simp only [freq,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),
    ← sum_div,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..) ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun _ _ => diff_mark ..

lemma one_slice (f : ℕ → ℝ) (p q : ℕ) :
    (∑ c ∈ range q, f (c+1+p)) = ∑ x ∈ Ioc p (p+q), f x := by
  refine sum_bij (fun i _ => i+1+p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i h
    rw [mem_Ioc]
    rw [mem_range] at h
    omega
  · intro i _ j _ e
    omega
  · intro x h
    rw [mem_Ioc] at h
    exact ⟨x-p-1,mem_range.mpr (by omega),by omega⟩

lemma all_slices (f : ℕ → ℝ) (q s n : ℕ) :
    (∑ i ∈ range n, ∑ c ∈ range q, f (c+1+q*(s+i))) =
      ∑ x ∈ Ioc (q*s) (q*s+q*n), f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,one_slice,Nat.mul_add,sum_Ioc_consecutive f
      (Nat.le_add_right ..) (Nat.le_add_right ..),Nat.mul_succ,Nat.add_assoc]

lemma mixture (r s N y : ℕ) (h : 0 < q) :
    (∑ c ∈ range q, freq (entry r) q (c+1) s N y) =
      q * blockCell r (q*s) (q*N) y := by
  simp only [freq,← sum_div]
  rw [sum_comm,all_slices (fun x => bitMark (entry r x = y)),blockCell,Nat.cast_mul]
  change _ = (q:ℝ) * ((∑ x ∈ Ioc (q*s) (q*s+q*N), bitMark (entry r x = y)) / (q*N : ℝ))
  rw [← mul_div_assoc,mul_div_mul_left _ _ (by positivity : (q:ℝ) ≠ 0)]

end CollatzConjecture.Ceiling.ResidueLanding

namespace CollatzConjecture.Ceiling.ResidueLanding
open Finset Filter Topology PairChainDescent PairChainMerge InvariantDensity TaoDensity PairMergeRate MovingLanding
open scoped Classical

variable {a b c d i j k l m n p q r u v w x y N R : ℕ} {α : Type*}

/-!
## A common error budget for any column

Average the conditional comparisons over the reference columns.
The changing odd modulus of the reference sample is harmless.
-/

lemma convex {A : Finset α} {B : Finset ℕ} (p : α → ℝ) (P : ℕ → α → ℝ)
    (Q : α → ℝ) (e : ∀ z, ∑ i ∈ B, P i z = (B.card:ℝ)*Q z)
    (b : B.Nonempty) {E : ℝ} (g : ∀ i ∈ B, (∑ z ∈ A, |p z-P i z|) ≤ E) :
    (∑ z ∈ A, |p z-Q z|) ≤ E := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr b))
  rw [mul_sum]
  have t (z : α) : (B.card:ℝ)*|p z-Q z| ≤ ∑ i ∈ B, |p z-P i z| := by
    refine le_trans ?_ (abs_sum_le_sum_abs ..)
    rw [sum_sub_distrib,e,sum_const,nsmul_eq_mul,← mul_sub,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) B.card)]
  refine le_trans (sum_le_sum fun z _ => t z) ?_
  rw [sum_comm]
  exact (sum_le_sum g).trans_eq (by rw [sum_const,nsmul_eq_mul])

noncomputable def error (π : ℕ → ℕ → ℝ) (r u a s N : ℕ) :=
  ∑ y ∈ range (r+1), |freq (entry r) u a s N y-π r y|

theorem compare :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r d k u a : ℕ), 0 < a → a ≤ u → u ≤ 2^d →
      ∃ q : ℕ, 0 < q ∧ ∀ (s N : ℕ) (π : ℕ → ℕ → ℝ), error π r u a s N ≤
        2*charge C r d k N/N + blockDistance π r (q*s) (q*N) := by
  obtain ⟨C,c,h⟩ := coupling (α:=ℕ)
  refine ⟨C,c,fun r d k u a l f t => ?_⟩
  obtain ⟨q,o,g⟩ := h (entry r) r d k u a (fun _ z => entry_above z) l f t
  refine ⟨q,o,fun s N π => ?_⟩
  unfold error blockDistance
  refine (le_trans (sum_le_sum (s:=range (r+1)) fun y _ =>
    abs_sub_le (freq (entry r) u a s N y) (blockCell r (q*s) (q*N) y) (π r y)) ?_)
  rw [sum_add_distrib]
  refine add_le_add (convex (B:=range q) _ (fun i => freq (entry r) q (i+1) s N) _
    (fun z => by rw [card_range];exact mixture r s N z o)
    ⟨0,mem_range.mpr o⟩ ?_) le_rfl
  intro i hi
  refine (freq_comparison ..).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_left (g _ s N (mem_range.mp hi)) (by norm_num)

end CollatzConjecture.Ceiling.ResidueLanding

namespace CollatzConjecture.Ceiling.ResidueLanding
open Finset Filter Topology PairChainDescent PairChainMerge InvariantDensity TaoDensity PairMergeRate MovingLanding
open scoped Classical

variable {a b c d i j k l m n p q r u v w x y N R : ℕ} {α : Type*}

/-!
## Select a common number of steps for a given bit budget

Take k = L*(d+1). The constant L may depend on the desired
accuracy. The sample size hypothesis will absorb 2^k.
-/

variable {C ε : ℝ} {L : ℕ}

lemma choose_bits (c : 1 ≤ C) (h : 0 < ε) : ∃ L : ℕ, 0 < L ∧ 8 ≤ L*ε ∧
    ∀ d : ℕ, 16*C*(1+Real.sqrt (2*d)) ≤ ε*Real.sqrt ((L:ℝ)*(d+1)+1) := by
  obtain ⟨L,w⟩ := exists_nat_gt (max (8/ε) ((48*C/ε)^2))
  obtain ⟨x,y⟩ := max_lt_iff.mp w
  rw [div_lt_iff₀ h] at x
  have z : 0 < L := Nat.cast_pos (α:=ℝ) |>.mp
    (pos_of_mul_pos_left (by linarith only [x]) h.le)
  have f : 48*C/ε ≤ Real.sqrt L := by
    exact (Real.le_sqrt (by have : 0 < C := lt_of_lt_of_le zero_lt_one c;positivity)
      (Nat.cast_nonneg _)).mpr y.le
  rw [div_le_iff₀ h] at f
  refine ⟨L,z,x.le,fun d => ?_⟩
  have S : 1+Real.sqrt (2*d) ≤ 3*Real.sqrt ((d:ℝ)+1) := by
    have a : 1 ≤ Real.sqrt ((d:ℝ)+1) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) d])
    have b : Real.sqrt (2*d) ≤ 2*Real.sqrt ((d:ℝ)+1) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      linarith [Nat.cast_nonneg (α:=ℝ) d]
    linarith
  calc
    _ ≤ 16*C*(3*Real.sqrt ((d:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left S (by linarith)
    _ = (48*C) * Real.sqrt ((d:ℝ)+1) := by ring
    _ ≤ (Real.sqrt L * ε) * Real.sqrt ((d:ℝ)+1) :=
      mul_le_mul_of_nonneg_right f (by positivity)
    _ = ε * Real.sqrt ((L:ℝ)*(d+1)) := by
      rw [Real.sqrt_mul (by positivity)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right
      (by norm_num))) h.le

lemma small_price (c : 1 ≤ C) (e : 0 < ε) (l : 0 < L) (b : 8 ≤ L*ε)
    (h : 16*C*(1+Real.sqrt (2*d)) ≤ ε*Real.sqrt ((k:ℝ)+1))
    (p : L*(2^k*(R+1)) ≤ N) : 2*charge C R d k N/N ≤ ε/2 := by
  have w : 0 < N := lt_of_lt_of_le (by positivity) p
  have v : (L:ℝ)*(2^k*(R+1)) ≤ N := by exact_mod_cast p
  have t : (2:ℝ)^k ≤ N := by
    exact_mod_cast (show 2^k ≤ N from
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos R)).trans
        ((Nat.le_mul_of_pos_left _ l).trans p))
  have a : (8:ℝ)*(2^k*(R+1)) ≤ ε*N := by
    linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ (2:ℝ)^k*(R+1) by positivity),
      mul_le_mul_of_nonneg_left v e.le]
  have z : C*(1+Real.sqrt (2*d))*(N+2^k)/Real.sqrt ((k:ℝ)+1) ≤ ε*N/8 := by
    rw [div_le_iff₀ (by positivity)]
    have q : 0 < C := by linarith
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) N),
      mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ C*(1+Real.sqrt (2*d)))]
  rw [charge,div_le_iff₀ (by positivity)]
  linarith only [a,z]

end CollatzConjecture.Ceiling.ResidueLanding

namespace CollatzConjecture.Ceiling.ResidueLanding
open Finset Filter Topology PairChainDescent PairChainMerge InvariantDensity TaoDensity PairMergeRate MovingLanding
open scoped Classical

variable {a b c d i j k l m n p q r u v w x y N R : ℕ} {α : Type*}

/-!
## Arbitrary nonempty choices of columns

The representative a ranges over 1 through u, so a=u denotes
residue zero. The quotient ranges over s through s+N-1. Thus
each chosen column has exactly N members, with no truncation.
-/

variable {π : ℕ → ℕ → ℝ} {ε : ℝ} {B L : ℕ}

def Enough (L d R N : ℕ) := L * (2^(L*(d+1))*(R+1)) ≤ N

theorem uniform_column (p : EntryLaw π) (B : ℕ) (e : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ R d u a s N : ℕ, 0 < a → a ≤ u → u ≤ 2^d → s ≤ B*N →
      Enough L d R N → error π R u a s N < ε := by
  obtain ⟨C,c,h⟩ := compare
  obtain ⟨M,m,v,t⟩ := choose_bits c e
  obtain ⟨A,g⟩ := uniform_interval p B (half_pos e)
  let L := A+M
  have b : M ≤ L := by unfold L;omega
  have l : A ≤ L := by unfold L;omega
  refine ⟨L,m.trans_le b,fun R d u a s N w f z j y => ?_⟩
  let k := M*(d+1)
  have Z : M*(2^k*(R+1)) ≤ N :=
    (Nat.mul_le_mul b (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_right _ b)))).trans y
  have Y : A*(R+1) ≤ N :=
    (Nat.mul_le_mul l (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(L*(d+1))))).trans y
  have r : 2*charge C R d k N/N ≤ ε/2 :=
    small_price c e m v (by unfold k;push_cast;exact t d) Z
  obtain ⟨q,o,W⟩ := h R d k u a w f z
  have F : q*s ≤ B*(q*N) := by
    rw [mul_left_comm B]
    exact Nat.mul_le_mul_left q j
  have G := g R (q*s) (q*N) F (Y.trans (Nat.le_mul_of_pos_left _ o))
  exact (W s N π).trans_lt ((add_lt_add_of_le_of_lt r G).trans_eq (add_halves ε))

noncomputable def selected (R u s N : ℕ) (S : Finset ℕ) (y : ℕ) :=
  (∑ a ∈ S, freq (entry R) u a s N y) / S.card

noncomputable def selectionError (π : ℕ → ℕ → ℝ) (R u s N : ℕ) (S : Finset ℕ) :=
  ∑ y ∈ range (R+1), |selected R u s N S y - π R y|

theorem uniform_selection (p : EntryLaw π) (B : ℕ) (e : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ (R d u s N : ℕ) (S : Finset ℕ), S.Nonempty →
      S ⊆ Icc 1 u → u ≤ 2^d → s ≤ B*N → Enough L d R N →
      selectionError π R u s N S < ε := by
  obtain ⟨L,l,h⟩ := uniform_column p B (half_pos e)
  refine ⟨L,l,fun R d u s N S v g z j y => ?_⟩
  unfold selectionError
  simp only [abs_sub_comm (selected ..)]
  refine lt_of_le_of_lt ?_ (half_lt_self e)
  refine convex _ (fun a => freq (entry R) u a s N) _ (fun x => ?_) v ?_
  · rw [selected,mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr v).ne')]
  intro a t
  obtain ⟨a1,a2⟩ := mem_Icc.mp (g t)
  simp only [abs_sub_comm (π ..)]
  exact (h _ _ _ _ _ _ a1 a2 z j y).le

end CollatzConjecture.Ceiling.ResidueLanding

namespace CollatzConjecture.Ceiling.ResidueLanding
open Finset Filter Topology PairChainDescent PairChainMerge InvariantDensity TaoDensity PairMergeRate MovingLanding
open scoped Classical

variable {a b c d i j k l m n p q r u v w x y N R : ℕ} {α : Type*}

/-!
## The exact octave [2^k, 2^(k+1)) with any allowed low bits

Use representatives 0 through u-1.  Residue zero is the final
column of the immediately preceding quotient window.  For
u = 2^d, s = N = 2^(k-d) this samples precisely that octave.
-/

variable {π : ℕ → ℕ → ℝ} {ε : ℝ} {B L : ℕ}

lemma zero_column (π : ℕ → ℕ → ℝ) (R u s N : ℕ) :
    error π R u 0 (s+1) N = error π R u u s N := by
  have t (i : ℕ) : 0+u*(s+1+i) = u+u*(s+i) := by ring
  simp only [error,freq,t]

theorem uniform_residues (p : EntryLaw π) (B : ℕ) (e : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ (R d u s N : ℕ) (S : Finset ℕ), S.Nonempty →
      S ⊆ range u → u ≤ 2^d → 0 < s → s ≤ B*N → Enough L d R N →
      selectionError π R u s N S < ε := by
  obtain ⟨L,l,h⟩ := uniform_column p B (half_pos e)
  refine ⟨L,l,fun R d u s N S v g z x j y => ?_⟩
  unfold selectionError
  simp only [abs_sub_comm (selected ..)]
  refine lt_of_le_of_lt ?_ (half_lt_self e)
  refine convex _ (fun a => freq (entry R) u a s N) _ (fun w => ?_) v ?_
  · rw [selected,mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr v).ne')]
  intro a t
  have f := mem_range.mp (g t)
  simp only [abs_sub_comm (π ..)]
  rcases Nat.eq_zero_or_pos a with rfl|b
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero x.ne'
    change error π R u 0 (s+1) N ≤ _
    rw [zero_column]
    exact (h _ _ _ _ _ _ f le_rfl z (by omega) y).le
  exact (h _ _ _ _ _ _ b f.le z j y).le

theorem octave (p : EntryLaw π) (e : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ (R d m : ℕ) (S : Finset ℕ), S.Nonempty →
      S ⊆ range (2^d) → Enough L d R (2^m) →
      selectionError π R (2^d) (2^m) (2^m) S < ε := by
  obtain ⟨L,l,h⟩ := uniform_residues p 1 e
  exact ⟨L,l,fun R d m S v g y => h R d _ _ _ S v g le_rfl (by positivity) (by simp) y⟩

end CollatzConjecture.Ceiling.ResidueLanding
