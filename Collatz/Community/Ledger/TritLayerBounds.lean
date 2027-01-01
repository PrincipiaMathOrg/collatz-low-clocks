import Collatz.Community.Ledger.TritCollision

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
# Ternary collisions at a fixed odd count

Formalizes the finite positive-map argument in n-f9409e2f12.
Use the word expansion and rank estimate from TritCollision
and the affine parametrization from JointGridLaw.

* loden_identity and loden_row. At fixed length t, group integer
  intercepts B by odd count q. Their sum at q divided by 4^t is
  the difference between binomial tails for probabilities 3/4
  and 1/2. Hence the sum at each q is at most 4^t.
* loden_energy and loden_uniform. Apply the rank estimate for
  B modulo 3^q, undo multiplication by 2^t, then sum over all
  lengths satisfying 2^t <= 4*3^q. The sum of squares divided
  by 3^q is at most 480.
* loden_actual. Start at every x in [1,N] with N >= 64. For m
  between N/3 and N let the entry count starts reaching m after
  q odd departures in the shortcut dynamics. There is NO ceiling
  imposed on the intermediate path. If 3^q <= N the sum of the
  squares of these counts is at most 1000*N.
* loden_square and loden_selected. Allow up to Q odd departures,
  with 3^Q <= N. The square sum is then at most 1000*(Q+1)^2*N.
  The corresponding upper for a list follows by Cauchy.

Counts include the initial vertex. The multiplicity of root
residues beyond this depth is a separate issue.
-/

namespace CollatzConjecture.Ceiling.TritLayerBounds
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw TritCollision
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


/-- Tail of the binomial count, before dividing by (1+a)^t. -/
noncomputable def lodenTail (t q : ℕ) (a : ℝ) :=
  ∑ x ∈ range (2^t), if q ≤ shortcutOddCount t x then a ^ shortcutOddCount t x else 0

/-- Sum of integer intercepts at one odd count. -/
noncomputable def lodenRow (t q : ℕ) :=
  ∑ x ∈ range (2^t), if shortcutOddCount t x = q then (interceptAt t x:ℝ) else 0

lemma loden_by_count (t q : ℕ) :
    (∑ x ∈ byCount t q, (interceptAt t x:ℝ)) = lodenRow t q := by
  rw [byCount,sum_filter,lodenRow]

lemma loden_tail_next (t q : ℕ) (a : ℝ) :
    lodenTail (t+1) (q+1) a = lodenTail t (q+1) a + a*lodenTail t q a := by
  have v := word_expand (fun _ j => if q+1 ≤ j then a^j else 0) t
  unfold lodenTail
  rw [v,sum_add_distrib,mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [Nat.succ_le_succ_iff,pow_succ',mul_ite,mul_zero]

lemma loden_tail_total (t : ℕ) (a : ℝ) : lodenTail t 0 a = (1+a)^t := by
  induction t with
  | zero => simp [lodenTail,shortcutOddCount]
  | succ t ih =>
    have v := word_expand (fun _ j => a^j) t
    simp only [lodenTail,Nat.zero_le,ite_true] at ih ⊢
    rw [v]
    simp only [sum_add_distrib,pow_succ' a,← mul_sum,ih,pow_succ' (1+a),add_mul,one_mul]

lemma loden_tail_cut (t q : ℕ) :
    lodenTail t q 1 = lodenTail t (q+1) 1 + ((byCount t q).card:ℝ) := by
  have u : ((byCount t q).card:ℝ) =
      ∑ x ∈ range (2^t), if shortcutOddCount t x = q then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [byCount]
  rw [u,lodenTail,lodenTail,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : shortcutOddCount t x = q
  · simp [h]
  simp only [ite_eq_right h,add_zero,show q ≤ shortcutOddCount t x ↔ q+1 ≤ shortcutOddCount t x by omega]

end CollatzConjecture.Ceiling.TritLayerBounds

namespace CollatzConjecture.Ceiling.TritLayerBounds
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw TritCollision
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


lemma loden_zero (t : ℕ) : lodenRow t 0 = 0 := by
  induction t with
  | zero => simp [lodenRow,interceptAt]
  | succ t ih =>
    have w := word_expand (fun b j => if j = 0 then (b:ℝ) else 0) t
    rw [lodenRow,w]
    simpa only [Nat.succ_ne_zero,ite_false,add_zero,lodenRow] using ih

lemma loden_row_next (t q : ℕ) :
    lodenRow (t+1) (q+1) = lodenRow t (q+1) + 3*lodenRow t q +
      2^t*((byCount t q).card:ℝ) := by
  have w := word_expand (fun b j => if j = q+1 then (b:ℝ) else 0) t
  have u : 2^t*((byCount t q).card:ℝ) =
      ∑ x ∈ range (2^t), if shortcutOddCount t x = q then (2:ℝ)^t else 0 := by
    rw [← sum_filter]
    simp [byCount,mul_comm]
  unfold lodenRow
  rw [w,u,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : shortcutOddCount t x = q
  · simp [a]
  simp [a]

/-- Divide by 4^t to read the difference of the binomial tails
    with success probabilities 3/4 and 1/2. -/
theorem loden_identity (t q : ℕ) :
    lodenRow t q + 2^t * lodenTail t q 1 = lodenTail t q 3 := by
  induction t generalizing q with
  | zero => simp [lodenRow,lodenTail,interceptAt,shortcutOddCount]
  | succ t ih =>
    cases q with
    | zero =>
      rw [loden_zero,loden_tail_total,loden_tail_total,zero_add]
      norm_num
      rw [← mul_pow]
      norm_num
    | succ q =>
      rw [loden_row_next,loden_tail_next,loden_tail_next,pow_succ (2:ℝ)]
      linear_combination ih (q+1) + 3*ih q - 2^t*loden_tail_cut t q

theorem loden_row (t q : ℕ) :
    (∑ x ∈ byCount t q, (interceptAt t x:ℝ)) ≤ 4^t := by
  rw [loden_by_count]
  have h : 0 ≤ lodenTail t q 1 := sum_nonneg fun _ _ => by split <;> positivity
  calc
    _ ≤ lodenTail t q 3 := (le_add_of_nonneg_right
      (mul_nonneg (by positivity) h)).trans_eq (loden_identity t q)
    _ ≤ lodenTail t 0 3 := by
      unfold lodenTail
      refine sum_le_sum fun x _ => ?_
      simp only [Nat.zero_le,ite_true]
      split <;> first | exact le_rfl | positivity
    _ = _ := by rw [loden_tail_total];norm_num

end CollatzConjecture.Ceiling.TritLayerBounds

namespace CollatzConjecture.Ceiling.TritLayerBounds
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw TritCollision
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


lemma loden_budget (q t : ℕ) :
    (∑ x ∈ byCount t q, rankCost q t x) ≤ (4:ℝ)^t/3^q+2^t := by
  have v : ((byCount t q).card:ℝ) ≤ (2:ℝ)^t := by
    have d : (byCount t q).card ≤ 2^t := (card_le_card (filter_subset ..)).trans_eq (card_range _)
    exact_mod_cast d
  simp only [rankCost,sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul,mul_one]
  exact add_le_add (div_le_div_of_nonneg_right (loden_row t q) (by positivity)) v

theorem loden_energy (q t : ℕ) :
    ∑ a ∈ range (3^q), ((byOutput q t q a).card:ℝ)^2 ≤ 2*(4^t/3^q+2^t) := by
  refine (sum_le_sum (s:=range (3^q)) fun a _ => rank_bound q t q a).trans ?_
  have h : ∀ i ∈ byCount t q, interceptAt t i % 3^q ∈ range (3^q) :=
    fun i _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  unfold byOutput
  rw [← mul_sum,sum_fiberwise_of_maps_to h]
  exact mul_le_mul_of_nonneg_left (loden_budget q t) (by norm_num)

noncomputable def lodenBin (q t m : ℕ) : ℝ :=
  (byOutput q t q (2^t*m % 3^q)).card

lemma loden_undo (p : Nat.ModEq (3^q) (j*k) 1) (u : a ∈ range (3^q)) :
    j * (k*a % 3^q) % 3^q = a := by
  rw [Nat.mul_mod_mod,← mul_assoc,show (j*k)*a % 3^q = 1*a % 3^q from p.mul_right a,
    one_mul,Nat.mod_eq_of_lt (mem_range.mp u)]

theorem loden_permutation (q t : ℕ) :
    ∑ a ∈ range (3^q), lodenBin q t a ^ 2 ≤ 2*(4^t/3^q+2^t) := by
  refine le_trans (le_of_eq ?_) (loden_energy q t)
  obtain ⟨v,p⟩ := trit_undo q t
  exact sum_bij' (fun a _ => 2^t*a % 3^q) (fun a _ => v*a % 3^q)
    (fun a _ => mem_range.mpr (Nat.mod_lt _ (by positivity)))
    (fun a _ => mem_range.mpr (Nat.mod_lt _ (by positivity)))
    (fun _ h => loden_undo p h) (fun _ h => loden_undo (by rw [mul_comm];exact p) h)
    (fun _ _ => rfl)

theorem loden_slice (p : 2^t ≤ 4*3^q) :
    ∑ a ∈ range (3^q), lodenBin q t a ^ 2 ≤ 10*2^t := by
  have d : (2:ℝ)^t ≤ 4*3^q := by exact_mod_cast p
  have v : (4:ℝ)^t/3^q ≤ 4*2^t := by
    rw [show (4:ℝ) = 2*2 by norm_num,mul_pow,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left d (show (0:ℝ) ≤ 2^t by positivity)]
  exact (loden_permutation q t).trans (by linarith)

end CollatzConjecture.Ceiling.TritLayerBounds

namespace CollatzConjecture.Ceiling.TritLayerBounds
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw TritCollision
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


/-- The arithmetic envelope of all paths with q odd inverses. -/
noncomputable def lodenLayer (q t m : ℕ) :=
  ∑ s ∈ range (t+1), lodenBin q s m

theorem loden_lengths (p : 2^t ≤ 4*3^q) :
    ∑ a ∈ range (3^q), lodenLayer q t a ^ 2 ≤ 120*2^t := by
  induction t with
  | zero =>
    simpa [lodenLayer] using (loden_slice p).trans
      (show (10:ℝ)*2^0 ≤ 120*2^0 by norm_num)
  | succ t ih =>
    have u := ih ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ t)).trans p)
    have h (a : ℕ) : lodenLayer q (t+1) a ^ 2 ≤
        3/2 * lodenLayer q t a ^ 2 + 3*lodenBin q (t+1) a ^ 2 := by
      rw [show lodenLayer q (t+1) a = lodenLayer q t a + lodenBin q (t+1) a by
        rw [lodenLayer,sum_range_succ];rfl]
      linarith only [sq_nonneg (lodenLayer q t a-2*lodenBin q (t+1) a)]
    refine (sum_le_sum (s:=range (3^q)) fun a _ => h a).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum,pow_succ]
    have w := loden_slice p
    rw [pow_succ (2:ℝ)] at w
    linarith only [u,w]

theorem loden_uniform (p : 2^t ≤ 4*3^q) :
    ∑ a ∈ range (3^q), lodenLayer q t a ^ 2 ≤ 480*3^q := by
  have v : (2:ℝ)^t ≤ 4*3^q := by exact_mod_cast p
  exact (loden_lengths p).trans (by linarith only [v])

lemma loden_shift (i q t a : ℕ) :
    lodenLayer q t (3^q*i+a) = lodenLayer q t a := by
  refine sum_congr rfl fun s _ => ?_
  rw [lodenBin,lodenBin,mul_add,mul_left_comm (2^s) (3^q),Nat.mul_add_mod]

theorem loden_sample (p : 2^t ≤ 4*3^q) (u : 3^q ≤ N) :
    ∑ m ∈ range N, lodenLayer q t m ^ 2 ≤ 960*(N:ℝ) := by
  have h (k : ℕ) : ∑ m ∈ range (3^q*k), lodenLayer q t m ^ 2 ≤ 480*3^q*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,sum_range_add,Nat.cast_succ,mul_add,mul_one]
      simp_rw [loden_shift]
      exact add_le_add ih (loden_uniform p)
  let k := N/3^q
  have a : 3^q*k ≤ N := Nat.mul_div_le N _
  have b : N ≤ 3^q*(k+1) := by
    rw [Nat.mul_succ]
    have d := Nat.mod_add_div N (3^q)
    have l := Nat.mod_lt N (show 0 < 3^q by positivity)
    unfold k
    omega
  have d : (3:ℝ)^q*(k+1:ℝ) ≤ 2*N := by
    exact_mod_cast (show 3^q*(k+1) ≤ 2*N from by rw [Nat.mul_succ];omega)
  refine (sum_le_sum_of_subset_of_nonneg (range_mono b) fun _ _ _ => sq_nonneg _).trans ?_
  refine (h (k+1)).trans ?_
  rw [Nat.cast_succ]
  linarith only [d]

end CollatzConjecture.Ceiling.TritLayerBounds

namespace CollatzConjecture.Ceiling.TritLayerBounds
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw TritCollision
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


lemma loden_shift_bound (t x : ℕ) :
    2^shortcutOddCount t x * (interceptAt t x + 2^t) ≤ 2^t * 3^shortcutOddCount t x := by
  induction t with
  | zero => simp [interceptAt,shortcutOddCount]
  | succ t ih =>
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[t] x) with a|a
    · obtain ⟨b,h⟩ := child_even a
      rw [b,h,pow_succ]
      nlinarith only [ih,Nat.zero_le (2^shortcutOddCount t x * interceptAt t x)]
    obtain ⟨b,h⟩ := child_odd a
    rw [b,h,pow_succ,pow_succ,pow_succ]
    linarith only [ih]

lemma loden_low (h : 64 ≤ N) (u : 3^q ≤ N) : 12*3^q ≤ N*2^q := by
  by_cases a : 4 ≤ q
  · have g := Nat.pow_le_pow_right (by decide : 0 < 2) a
    exact (Nat.mul_le_mul (show 12 ≤ 2^q by omega) u).trans_eq (Nat.mul_comm ..)
  have f : q < 4 := by omega
  interval_cases q <;> norm_num <;> omega

lemma loden_affine (h : 64 ≤ N) (u : 3^shortcutOddCount t x ≤ N) :
    12*interceptAt t x ≤ 2^t*N := by
  have g : 2^shortcutOddCount t x * interceptAt t x ≤ 2^t * 3^shortcutOddCount t x :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (loden_shift_bound ..)
  have e := Nat.mul_le_mul_left 12 g
  have v := Nat.mul_le_mul_left (2^t) (loden_low h u)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^shortcutOddCount t x by positivity)
  linarith only [e,v]

theorem loden_length (h : 64 ≤ N) (a : x ≤ N) (p : N ≤ 3*m)
    (u : 3^q ≤ N) (v : shortcutStep^[t] x = m) (b : shortcutOddCount t x = q) :
    2^t ≤ 4*3^q := by
  have e := intercept_sum t x
  rw [b,v] at e
  have d := loden_affine (t:=t) (x:=x) h (by rwa [b])
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N by omega)
  linarith only [d,e,Nat.mul_le_mul_left (3^q) a,Nat.mul_le_mul_left (2^t) p]

end CollatzConjecture.Ceiling.TritLayerBounds

namespace CollatzConjecture.Ceiling.TritLayerBounds
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw TritCollision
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


def lodenAt (N q t m : ℕ) :=
  (Icc 1 N).filter (fun x => shortcutStep^[t] x = m ∧ shortcutOddCount t x = q)

lemma loden_residue (x t : ℕ) : interceptAt t (x%2^t) = interceptAt t x := by
  have a := intercept_shift t (x%2^t) (x/2^t)
  rw [Nat.mod_add_div] at a
  exact a.symm

lemma loden_code (a : x ∈ lodenAt N q t m) :
    x%2^t ∈ byOutput q t q (2^t*m%3^q) := by
  obtain ⟨_,v,u⟩ := mem_filter.mp a
  have e := intercept_sum t x
  rw [v,u] at e
  refine mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),by rwa [shortcutOddCount_mod_pow]⟩,?_⟩
  rw [loden_residue,← e,Nat.add_mul_mod_self_left]

lemma loden_unique (a : x ∈ lodenAt N q t m) (b : y ∈ lodenAt N q t m)
    (w : x%2^t = y%2^t) : x = y := by
  obtain ⟨_,p,u⟩ := mem_filter.mp a
  obtain ⟨_,r,v⟩ := mem_filter.mp b
  have i := intercept_sum t x
  have j := intercept_sum t y
  rw [p,u,← loden_residue,w,loden_residue] at i
  rw [r,v] at j
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^q)
    (Nat.add_left_cancel (i.trans j.symm))

lemma loden_date (N q t m : ℕ) : ((lodenAt N q t m).card:ℝ) ≤ lodenBin q t m := by
  exact Nat.cast_le.mpr <| card_le_card_of_injOn (fun x => x%2^t)
    (fun _ a => loden_code a) (fun _ a _ b w => loden_unique a b w)

def lodenTime (q : ℕ) := Nat.log 2 (4*3^q)

/-- Positive starts reaching a specified target at that odd count.
    There is no ceiling test on the intermediate path. -/
noncomputable def lodenSite (N q m : ℕ) :=
  (Icc 1 N).filter (fun x => ∃ t, shortcutStep^[t] x = m ∧ shortcutOddCount t x = q)

lemma loden_bound (h : 64 ≤ N) (u : 3^q ≤ N) (p : N ≤ 3*m) :
    ((lodenSite N q m).card:ℝ) ≤ lodenLayer q (lodenTime q) m := by
  have b : lodenSite N q m ⊆ (range (lodenTime q+1)).biUnion fun t => lodenAt N q t m := by
    intro x g
    obtain ⟨j,t,v,w⟩ := mem_filter.mp g
    have d := loden_length h (mem_Icc.mp j).2 p u v w
    have z := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by positivity : 4*3^q ≠ 0)).mpr d
    exact mem_biUnion.mpr ⟨t,mem_range.mpr (Nat.lt_succ_of_le z),mem_filter.mpr ⟨j,v,w⟩⟩
  have w := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card b).trans card_biUnion_le)
  rw [Nat.cast_sum] at w
  exact w.trans (sum_le_sum fun t _ => loden_date ..)

end CollatzConjecture.Ceiling.TritLayerBounds

namespace CollatzConjecture.Ceiling.TritLayerBounds
open Finset Filter Topology InvariantDensity TaoDensity JointGridLaw TritCollision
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


def lodenHigh (N : ℕ) := (range (N+1)).filter (fun m => N ≤ 3*m)

/-- All targets in the upper part of the box at one odd count. -/
theorem loden_actual (h : 64 ≤ N) (u : 3^q ≤ N) :
    ∑ m ∈ lodenHigh N, ((lodenSite N q m).card:ℝ)^2 ≤ 1000*N := by
  have g : 2^lodenTime q ≤ 4*3^q := Nat.pow_log_le_self _ (by positivity)
  have f := loden_sample g (u.trans (Nat.le_succ N))
  rw [Nat.cast_succ] at f
  calc
    _ ≤ ∑ m ∈ lodenHigh N, lodenLayer q (lodenTime q) m ^ 2 :=
      sum_le_sum fun m z => pow_le_pow_left₀ (by positivity)
        (loden_bound h u (mem_filter.mp z).2) 2
    _ ≤ ∑ m ∈ range (N+1), lodenLayer q (lodenTime q) m ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => sq_nonneg _
    _ ≤ _ := by linarith only [f,show (64:ℝ) ≤ N from by exact_mod_cast h]

noncomputable def lodenEarly (N Q m : ℕ) :=
  (range (Q+1)).biUnion fun q => lodenSite N q m

lemma loden_early_mem (x N Q m : ℕ) :
    x ∈ lodenEarly N Q m ↔ x ∈ Icc 1 N ∧
      ∃ t, shortcutStep^[t] x = m ∧ shortcutOddCount t x ≤ Q := by
  constructor
  · intro l
    obtain ⟨q,b,u⟩ := mem_biUnion.mp l
    obtain ⟨f,t,z,d⟩ := mem_filter.mp u
    exact ⟨f,t,z,d.le.trans (Nat.le_of_lt_succ (mem_range.mp b))⟩
  rintro ⟨f,t,z,d⟩
  exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le d),mem_filter.mpr ⟨f,t,z,rfl⟩⟩

lemma loden_early_le (N Q m : ℕ) :
    ((lodenEarly N Q m).card:ℝ)^2 ≤
      ((Q:ℝ)+1) * ∑ q ∈ range (Q+1), ((lodenSite N q m).card:ℝ)^2 := by
  have d : ((lodenEarly N Q m).card:ℝ) ≤
      ∑ q ∈ range (Q+1), ((lodenSite N q m).card:ℝ) := by
    exact_mod_cast (card_biUnion_le (s:=range (Q+1)) (t:=fun q => lodenSite N q m))
  refine (pow_le_pow_left₀ (by positivity) d 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq (range (Q+1)) (fun _ => (1:ℝ))
    (fun q => ((lodenSite N q m).card:ℝ))

theorem loden_square {Q : ℕ} (h : 64 ≤ N) (u : 3^Q ≤ N) :
    ∑ m ∈ lodenHigh N, ((lodenEarly N Q m).card:ℝ)^2 ≤ 1000*((Q:ℝ)+1)^2*N := by
  refine (sum_le_sum (s:=lodenHigh N) fun m _ => loden_early_le N Q m).trans ?_
  rw [← mul_sum,sum_comm]
  have v := sum_le_sum (s:=range (Q+1)) fun q t => loden_actual h
    ((Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_of_lt_succ (mem_range.mp t))).trans u)
  refine (mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ Q+1 by positivity)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  ring

theorem loden_selected {Q : ℕ} (h : 64 ≤ N) (u : 3^Q ≤ N) (s : S ⊆ lodenHigh N) :
    (∑ m ∈ S, ((lodenEarly N Q m).card:ℝ))^2 ≤
      S.card*(1000*((Q:ℝ)+1)^2*N) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg s fun _ _ _ => sq_nonneg _).trans
      (loden_square h u)) (by positivity))
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ))
    (fun m => ((lodenEarly N Q m).card:ℝ))

end CollatzConjecture.Ceiling.TritLayerBounds
