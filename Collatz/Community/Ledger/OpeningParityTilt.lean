import Collatz.Community.Ledger.ArithmeticOpening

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
# Tilted parity on a fixed short interval

Lean comparison and implications of n-d7a4125b41, for the
depth-zero arithmetic opening of Anton's message a0748df7.
At L >= 1 use H=2^L, k=50L. Tilt by (6/5)^(2r-k) on the
first k shortcut departures of every start 0 <= x < H. There
is no stopping rule in crepeZ.

* crepe_absolute, crepe_none. The actual opening is bounded
  by 5Z/6^L+600*rho^L. Even one old launch below H that is
  alive at k costs more than the proposed 5^L budget.
* crepe_ratio and crepe_early. For the weighted odd-minus-even
  bias d at each date, the sum changes by the factor
  61/60+(11/60)d. The first L biases vanish exactly.
* crepe_signed, crepe_signed_test. Mean signed bias at most
  1/110 up to k gives Z <= 5^L. Cofinal success implies both
  official steps. The signed hypothesis is open.
* crepe_atom and crepe_shift. The same location-independent
  estimate is false, already on the opposite end of the table.

The cycle edits and the Fourier argument are separate controls
in the note.
-/

namespace CollatzConjecture.Ceiling.OpeningParityTilt
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening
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

/-- Only use the one-step upper for inputs above 6. -/
lemma crepe_step (h : 6 ≤ x) :
    2*(T x:ℝ) ≤ (x:ℝ)*(19/6)^(x%2) := by
  rcases Nat.mod_two_eq_zero_or_one x with e | e
  · have t : 2*T x = x := two_mul_shortcutStep_of_mod_two_eq_zero e
    rw [e,pow_zero,mul_one]
    exact_mod_cast t.le
  · have t : 2*T x = 3*x+1 := two_mul_shortcutStep_of_mod_two_eq_one e
    rw [e,pow_one]
    have w : 2*(T x:ℝ) = 3*(x:ℝ)+1 := by exact_mod_cast t
    have q : (6:ℝ) ≤ x := by exact_mod_cast h
    linarith

lemma crepe_path (h : 6 ≤ x) (v : DimityAlive j x) (g : k ≤ j) :
    (2:ℝ)^k*(T^[k] x:ℝ) ≤ (x:ℝ)*(19/6)^shortcutOddCount k x := by
  induction k with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    have w := crepe_step (h.trans (v.1 k (by omega)))
    have z := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (2:ℝ)^k)
    have t := mul_le_mul_of_nonneg_right (ih (by omega))
      (by positivity : 0 ≤ (19/6:ℝ)^(T^[k] x%2))
    have r : shortcutOddCount (k+1) x = shortcutOddCount k x + T^[k] x%2 :=
      shortcutOddCount_succ_last _ _
    rw [Function.iterate_succ_apply',pow_succ,r,pow_add]
    rw [mul_assoc ((2:ℝ)^k),← mul_assoc (x:ℝ)]
    rw [← mul_assoc ((2:ℝ)^k) (T^[k] x:ℝ)] at z
    exact z.trans t

lemma crepe_rise (h : 6 ≤ x) (v : DimityAlive j x) :
    3*j ≤ 5*shortcutOddCount j x := by
  have b := crepe_path h v le_rfl
  have f : (2:ℝ)^j ≤ (19/6:ℝ)^shortcutOddCount j x := by
    have e : (x:ℝ) ≤ T^[j] x := by exact_mod_cast v.1 j le_rfl
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < x by exact_mod_cast (show 0 < x by omega))
    rw [mul_comm ((19/6:ℝ)^_) (x:ℝ)]
    exact (mul_le_mul_of_nonneg_left e (by positivity)).trans b
  have r : ((2:ℝ)^j)^3 ≤ ((2:ℝ)^5)^shortcutOddCount j x := (pow_le_pow_left₀ (by positivity) f 3).trans
    (by rw [pow_right_comm (19/6:ℝ)]
        exact pow_le_pow_left₀ (by positivity)
          (by norm_num : (19/6:ℝ)^3 ≤ 2^5) (shortcutOddCount j x))
  rw [← pow_mul,← pow_mul,mul_comm j] at r
  exact le_of_not_gt fun t => (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) t).not_ge r

end CollatzConjecture.Ceiling.OpeningParityTilt

namespace CollatzConjecture.Ceiling.OpeningParityTilt
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening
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

noncomputable def crepeWeight (k x : ℕ) :=
  (6/5:ℝ)^(2*shortcutOddCount k x)/(6/5:ℝ)^k

noncomputable def crepeZ (L : ℕ) := ∑ x ∈ range (2^L), crepeWeight (50*L) x

lemma crepe_positive (k x : ℕ) : 0 ≤ crepeWeight k x := by unfold crepeWeight;positivity

lemma crepe_live (p : 0 < L) (v : x ∈ dimitySet L (50*L)) :
    6^L ≤ crepeWeight (50*L) x := by
  obtain ⟨_,f,g⟩ := dimity_mem.mp v
  have b : 6 ≤ x := by
    by_contra q
    have e : x = 3 := by omega
    subst x
    have t : T^[4] 3 = 2 := by decide
    have h := g.1 4 (by omega)
    rw [t] at h
    omega
  have r := crepe_rise b g
  rw [crepeWeight,le_div_iff₀ (by positivity)]
  have l := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6)
    (by norm_num : (6:ℝ) ≤ (6/5:ℝ)^10) L
  apply le_trans (mul_le_mul_of_nonneg_right l (by positivity))
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma crepe_price (p : 0 < L) (v : x ∈ dimitySet L (50*L)) :
    dimityFee x * 6^L ≤ 5*crepeWeight (50*L) x := by
  have h := (dimity_mem.mp v).2.1
  have w : 0 < (x+4)/5 := by omega
  have g : dimityFee x ≤ 5 := by
    rw [dimityFee,div_le_iff₀ (by positivity)]
    exact_mod_cast (show 1 ≤ 5*((x+4)/5) by omega)
  exact mul_le_mul g (crepe_live p v) (by positivity) (by norm_num)

lemma crepe_prefix (p : 0 < L) : dimityA L (50*L) ≤ 5*crepeZ L/6^L := by
  rw [le_div_iff₀ (by positivity),dimityA,crepeZ,sum_mul,mul_sum]
  exact (sum_le_sum fun _ m => crepe_price p m).trans
    (sum_le_sum_of_subset_of_nonneg (fun _ m => mem_range.mpr (dimity_mem.mp m).1)
      (fun _ _ _ => mul_nonneg (by norm_num) (crepe_positive _ _)))

theorem crepe_absolute (p : 0 < L) :
    dimityA (50*L) (50*L) ≤ 5*crepeZ L/6^L + 600*cassiaRatio^L := by
  have t := dimity_tail (k:=50*L) (L:=L) (by omega) le_rfl
  linarith only [t,crepe_prefix p,pow_nonneg cassia_pos.le (50*L)]

end CollatzConjecture.Ceiling.OpeningParityTilt

namespace CollatzConjecture.Ceiling.OpeningParityTilt
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening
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

theorem crepe_none (p : 0 < L) (g : crepeZ L ≤ 5^L) :
    dimitySet L (50*L) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x v
  have t : crepeWeight (50*L) x ≤ crepeZ L :=
    single_le_sum (f:=crepeWeight (50*L)) (fun _ _ => crepe_positive _ _)
      (mem_range.mpr (dimity_mem.mp v).1)
  exact (pow_lt_pow_left₀ (by norm_num : (5:ℝ) < 6) (by norm_num) p.ne').not_ge
    ((crepe_live p v).trans (t.trans g))

theorem crepe_test (h : ∀ K : ℕ, ∃ L ≥ K, crepeZ L ≤ 5^L) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply dimity_absolute
  intro ε e K
  have v := tendsto_pow_atTop_nhds_zero_of_lt_one cassia_pos.le
    (cassia_le.trans_lt (by norm_num : (96593:ℝ)/100000 < 1))
  have g : Tendsto (fun n : ℕ => 600*cassiaRatio^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using v.const_mul 600
  obtain ⟨M,p⟩ := eventually_atTop.1 (g.eventually (gt_mem_nhds e))
  obtain ⟨L,q,r⟩ := h (K+M+1)
  have f : dimityA L (50*L) = 0 := by rw [dimityA,crepe_none (by omega) r,sum_empty]
  have z : 600*cassiaRatio^L < ε := p L (by omega)
  refine ⟨50*L,by omega,?_⟩
  have t := dimity_tail (k:=50*L) (L:=L) (by omega) le_rfl
  linarith only [t,f,z,pow_nonneg cassia_pos.le (50*L)]

end CollatzConjecture.Ceiling.OpeningParityTilt

namespace CollatzConjecture.Ceiling.OpeningParityTilt
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening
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

noncomputable def crepeRow (L k : ℕ) := ∑ x ∈ range (2^L), crepeWeight k x
noncomputable def crepeSign (k x : ℕ) : ℝ := if T^[k] x % 2 = 1 then 1 else -1
noncomputable def crepeBias (L k : ℕ) :=
  (∑ x ∈ range (2^L), crepeWeight k x * crepeSign k x) / crepeRow L k

lemma crepe_row_pos (L k : ℕ) : 0 < crepeRow L k := by
  apply sum_pos (fun _ _ => ?_) (nonempty_range_iff.mpr (by positivity))
  unfold crepeWeight
  positivity

lemma crepe_zero (L : ℕ) : crepeRow L 0 = 2^L := by
  simp [crepeRow,crepeWeight,shortcutOddCount]

lemma crepe_tick (k x : ℕ) :
    crepeWeight (k+1) x = 61/60*crepeWeight k x + 11/60*(crepeWeight k x * crepeSign k x) := by
  have r : shortcutOddCount (k+1) x = shortcutOddCount k x + T^[k] x%2 :=
    shortcutOddCount_succ_last _ _
  rw [crepeWeight,r,mul_add,pow_add,pow_succ (6/5:ℝ) k,crepeWeight,crepeSign]
  rcases Nat.mod_two_eq_zero_or_one (T^[k] x) with e|e
  · rw [e]
    norm_num
    ring
  · rw [e]
    norm_num
    ring

theorem crepe_ratio (L k : ℕ) :
    crepeRow L (k+1)/crepeRow L k = 61/60 + 11/60*crepeBias L k := by
  have b : crepeRow L (k+1) = 61/60*crepeRow L k +
      11/60*(∑ x ∈ range (2^L), crepeWeight k x * crepeSign k x) := by
    unfold crepeRow
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => crepe_tick _ _
  rw [b,crepeBias,add_div,mul_div_cancel_right₀ _ (crepe_row_pos L k).ne',mul_div_assoc]

end CollatzConjecture.Ceiling.OpeningParityTilt

namespace CollatzConjecture.Ceiling.OpeningParityTilt
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening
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

lemma crepe_full (s : k ≤ L) :
    crepeRow L k = 2^L*(61/60:ℝ)^k := by
  have f := sum_shortcutOddCount_pow_dyadic ((6/5:ℝ)^2) k (2^(L-k))
  rw [← pow_add,Nat.add_sub_of_le s,nsmul_eq_mul] at f
  push_cast at f
  unfold crepeRow crepeWeight
  simp_rw [pow_mul]
  rw [← sum_div,f,mul_div_assoc,← div_pow]
  have w : (1 + (6/5:ℝ)^2)/(6/5) = 2*(61/60) := by norm_num
  rw [w,mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel s]

theorem crepe_early (s : k < L) : crepeBias L k = 0 := by
  have b := crepe_ratio L k
  rw [crepe_full s,crepe_full s.le,pow_succ (61/60:ℝ),← mul_assoc,
    mul_div_cancel_left₀ _ (by positivity)] at b
  linarith only [b]

theorem crepe_mean (L : ℕ) :
    2^L*(61/60:ℝ)^(50*L) ≤ 5^L := by
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

end CollatzConjecture.Ceiling.OpeningParityTilt

namespace CollatzConjecture.Ceiling.OpeningParityTilt
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening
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

/-- Tangent to log at the ratio corresponding to signed bias 1/110. -/
lemma crepe_log (L k : ℕ) :
    Real.log (crepeRow L (k+1)) - Real.log (crepeRow L k) ≤
      Real.log (611/600) + 110/611*(crepeBias L k - 1/110) := by
  have r := crepe_row_pos L k
  have p := crepe_row_pos L (k+1)
  have f := Real.log_le_sub_one_of_pos
    (div_pos (div_pos p r) (by norm_num : (0:ℝ) < 611/600))
  rw [Real.log_div (div_pos p r).ne' (by norm_num),Real.log_div p.ne' r.ne',
    crepe_ratio] at f
  linarith only [f]

lemma crepe_bias_bound (h : ∑ k ∈ range n, crepeBias L k ≤ (n:ℝ)/110) :
    crepeRow L n ≤ 2^L*(611/600:ℝ)^n := by
  have z := sum_le_sum (s:=range n) (fun i _ => crepe_log L i)
  rw [sum_range_sub (fun k => Real.log (crepeRow L k)),crepe_zero,sum_add_distrib,
    ← mul_sum,sum_sub_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at z
  apply (Real.log_le_log_iff (crepe_row_pos L n) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow (611/600:ℝ) n]
  linarith only [z,h]

theorem crepe_signed
    (h : ∑ k ∈ range (50*L), crepeBias L k ≤ ((50*L:ℕ):ℝ)/110) :
    crepeZ L ≤ 5^L := by
  apply (crepe_bias_bound h).trans
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem crepe_signed_test (h : ∀ K : ℕ, ∃ L ≥ K,
    ∑ k ∈ range (50*L), crepeBias L k ≤ ((50*L:ℕ):ℝ)/110) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply crepe_test
  intro K
  obtain ⟨L,q,r⟩ := h K
  exact ⟨L,q,crepe_signed r⟩

end CollatzConjecture.Ceiling.OpeningParityTilt

namespace CollatzConjecture.Ceiling.OpeningParityTilt
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening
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

/-- Any estimate independent of location hits the all-odd word.
More generally any single retained high-score word, at any
position, already breaks the budget. -/
theorem crepe_atom (p : 0 < L) (v : x ∈ S)
    (h : 30*L ≤ shortcutOddCount (50*L) x) :
    (5:ℝ)^L < ∑ y ∈ S, crepeWeight (50*L) y := by
  refine lt_of_lt_of_le ?_ (single_le_sum (f:=crepeWeight (50*L))
    (fun _ _ => crepe_positive _ _) v)
  rw [crepeWeight,lt_div_iff₀ (by positivity)]
  have l := pow_lt_pow_left₀ (by norm_num : (5:ℝ) < (6/5:ℝ)^10)
    (by norm_num) p.ne'
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right l (by positivity))
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem crepe_shift (p : 0 < L) :
    (5:ℝ)^L < ∑ y ∈ Ico (2^(50*L)-2^L) (2^(50*L)), crepeWeight (50*L) y := by
  apply crepe_atom (x:=2^(50*L)-1) p
  · have g : 0 < (2:ℕ)^(50*L) := by positivity
    have f : 0 < (2:ℕ)^L := by positivity
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · have z := shortcutOddCount_two_pow_mul_sub_one (50*L) (by decide : 0 < 1)
    rw [mul_one] at z
    omega

end CollatzConjecture.Ceiling.OpeningParityTilt
