import Collatz.Community.Ledger.TranslatedOddCounts
import Collatz.Community.Ledger.HartSqrtSavingRoute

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
# Two errors on a single prefix

Continue the translated-interval approach of Anton Shakov n-221245c85d
and the community AdjSqrtDilation routine. Use TranslatedOddCounts and
FairLowBits. The floor fibres can occur at arbitrary translated sites.
The proof of olive_span adapts card_fibre_le in AdjSqrtDilation.

Let J_i be the odd count among the first i shortcut steps. Take
h=l+m^13, m^20/8 <= l <= 4*m^20, h <= 4*m^20, m sufficiently large.
There is one exceptional set of original rows. Its size below Z is at
most 40 Z / m for Z >= 4^h (olive_bad). These are failures of the prefix
or suffix count estimates, without the remainder cutoff. Each remaining
row can be tested at any level ell within m^11 of h.

In each fibre floor(3^ell x / 4^h) = v, put W=floor(4^h/3^ell)+2
and r=|ell-h|. The good rows satisfy both estimates:

* olive_turn. At most 132 W m^20/(m^10+r)^2 have |J_{2h}-h| >= r.
* olive_end. At most 10 W / m^3 have J_{2h}=ell.

In both estimates use the same odd count at time 2*l. Its width
remains at least 2^(m^2) at every prefix (ginkgo_width).
The suffix error is at most m^7. For rotations use the tail estimate.
For terminal shifts, at most 2*m^7+1 counts are possible, each with
probability O(m^-10) in a complete word. Even m+1 terminal shifts
fit the rotation budget (ginkgo_terminal_cost).

This provides upper bounds inside fibres, without any assertion of
independence from a change of label. No sign or endpoint claim.
-/

namespace CollatzConjecture.Ceiling.OddCountFibres
open Finset Filter Topology TranslatedOddCounts ProgressionErasure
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


lemma ginkgo_equal (n x : ℕ) :
    FairLowBits.oddCount n x = shortcutOddCount n x := by
  induction n generalizing x with
  | zero => simp [FairLowBits.oddCount,shortcutOddCount]
  | succ n ih =>
    simp only [FairLowBits.oddCount_succ,shortcutOddCount,ih,Nat.even_iff]
    split_ifs <;> omega

lemma ginkgo_coeff (n j : ℕ) :
    (∑ x ∈ range (2^n), if shortcutOddCount n x = j then (1:ℝ) else 0) = n.choose j := by
  have h := sum_shortcutOddCount_pow_dyadic (Polynomial.X : Polynomial ℝ) n 1
  rw [mul_one,one_smul] at h
  have w := congrArg (fun p : Polynomial ℝ => p.coeff j) h
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow,
    Polynomial.coeff_one_add_X_pow] at w
  simpa only [eq_comm] using w

lemma ginkgo_central (n : ℕ) : (n+1)*n.centralBinom^2 ≤ 16^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (n+1)^2)
    calc
      _ = (n+1+1)*((n+1)*(n+1).centralBinom)^2 := by ring
      _ = ((n+2)*4*(2*n+1)^2)*n.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ (16*(n+1)^3)*n.centralBinom^2 := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ = (n+1)^2*((n+1)*n.centralBinom^2)*16 := by ring
      _ ≤ (n+1)^2*16^n*16 := by gcongr
      _ = _ := by ring

end CollatzConjecture.Ceiling.OddCountFibres

namespace CollatzConjecture.Ceiling.OddCountFibres
open Finset Filter Topology TranslatedOddCounts ProgressionErasure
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


lemma ginkgo_atom (v : m^20 ≤ 8*l) (j : ℕ) :
    (m:ℝ)^10 * ↑((2*l).choose j) ≤ 3 * (2:ℝ)^(2*l) := by
  have a : (m^10*(2*l).choose j)^2 ≤ (3*(2:ℕ)^(2*l))^2 := by
    calc
      _ = m^20*((2*l).choose j)^2 := by ring
      _ ≤ (8*(l+1))*l.centralBinom^2 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.choose_le_centralBinom ..) _)
      _ ≤ 8*16^l := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (ginkgo_central l)
      _ ≤ 9*16^l := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by
        rw [mul_pow,← pow_mul,show 2*l*2 = 4*l by ring,pow_mul]
        norm_num
  have b : m^10*(2*l).choose j ≤ 3*(2:ℕ)^(2*l) := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) a
  exact_mod_cast b

lemma ginkgo_list (v : m^20 ≤ 8*l) (s : Finset ℕ) :
    (m:ℝ)^10 * cedarMean (2*l) (fun j => if j ∈ s then 1 else 0) ≤ s.card*3 := by
  have a (x : ℕ) : (if shortcutOddCount (2*l) x ∈ s then (1:ℝ) else 0) =
      ∑ j ∈ s, if shortcutOddCount (2*l) x = j then (1:ℝ) else 0 := by
    rw [sum_ite_eq]
  rw [cedarMean,← mul_div_assoc,div_le_iff₀ (by positivity)]
  simp_rw [a]
  rw [sum_comm,mul_sum]
  simp_rw [ginkgo_coeff]
  refine (sum_le_sum (fun j _ => ginkgo_atom v j)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,mul_assoc]

end CollatzConjecture.Ceiling.OddCountFibres

namespace CollatzConjecture.Ceiling.OddCountFibres
open Finset Filter Topology TranslatedOddCounts ProgressionErasure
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


lemma ginkgo_window (u : 0 < m) (v : m^20 ≤ 8*l) (a : ℕ) :
    cedarMean (2*l) (fun j => if j ∈ Icc (a-m^7) (a+m^7) then 1 else 0) ≤
      9/(m:ℝ)^3 := by
  let s := Icc (a-m^7) (a+m^7)
  have w : (s.card:ℝ) ≤ 3*(m:ℝ)^7 := by
    have d : 0 < m^7 := by positivity
    have e : s.card ≤ 3*m^7 := by unfold s; rw [Nat.card_Icc]; omega
    exact_mod_cast e
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)^10)
  refine (ginkgo_list v s).trans ?_
  rw [show (m:ℝ)^10 * (9/m^3) = 3*m^7*3 by field_simp; norm_num]
  exact mul_le_mul_of_nonneg_right w (by norm_num)

lemma ginkgo_card (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (((range (2^n)).filter (fun x => P (shortcutOddCount n x))).card : ℝ) =
    2^n*cedarMean n (fun j => if P j then 1 else 0) := by
  rw [← cedar_total,card_filter,Nat.cast_sum]
  simp

lemma ginkgo_tail (n : ℕ) {y : ℝ} (u : 0 < y) :
    cedarMean n (fun j => if y ≤ |(j:ℝ)-n/2| then 1 else 0) ≤
    2*Real.exp (-2*y^2/(n:ℝ)) := by
  have b := concentration n y u
  simp only [ginkgo_equal] at b
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n)
  rw [← ginkgo_card]
  exact b.trans_eq (by ring)

end CollatzConjecture.Ceiling.OddCountFibres

namespace CollatzConjecture.Ceiling.OddCountFibres
open Finset Filter Topology TranslatedOddCounts ProgressionErasure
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- The probability budget per rotation at distance r. -/
noncomputable def ginkgoWt (m r : ℕ) : ℝ :=
  (m:ℝ)^20 / ((m:ℝ)^10 + r)^2

lemma ginkgo_pos (m r : ℕ) : 0 ≤ ginkgoWt m r := by
  unfold ginkgoWt
  positivity

lemma ginkgo_floor (u : 0 < m) (v : r ≤ m^11) :
    1/(m:ℝ)^2 ≤ 4*ginkgoWt m r := by
  have a : (m:ℝ)^10+(r:ℝ) ≤ 2*(m:ℝ)^11 := by
    have d : m^10 ≤ m^11 := Nat.pow_le_pow_right u (by decide)
    exact_mod_cast (show m^10 + r ≤ 2*m^11 by omega)
  rw [ginkgoWt,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (pow_le_pow_left₀ (by positivity) a 2).trans_eq (by ring)

lemma ginkgo_small (u : 0 < m) (v : r ≤ 2*m^10) :
    1 ≤ 9*ginkgoWt m r := by
  have a : (m:ℝ)^10+(r:ℝ) ≤ 3*(m:ℝ)^10 := by
    exact_mod_cast (show m^10 + r ≤ 3*m^10 by omega)
  rw [ginkgoWt,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact (pow_le_pow_left₀ (by positivity) a 2).trans_eq (by ring)

lemma ginkgo_exp {x y : ℝ} (p : 0 < x) (q : 0 < y) :
    2*Real.exp (-2*x^2/y) ≤ y/x^2 := by
  rw [neg_mul,neg_div,Real.exp_neg,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have w : 2*x^2/y ≤ Real.exp (2*x^2/y) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [div_le_iff₀ q,mul_comm _ y] at w
  exact w

end CollatzConjecture.Ceiling.OddCountFibres

namespace CollatzConjecture.Ceiling.OddCountFibres
open Finset Filter Topology TranslatedOddCounts ProgressionErasure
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


lemma ginkgo_move (u : 0 < m) (q : 0 < l) (v : l ≤ 4*m^20) (r : ℕ) :
    cedarMean (2*l) (fun j => if (r:ℝ) ≤ |(j:ℝ)-l| + m^7 then 1 else 0) ≤
    128*ginkgoWt m r := by
  let f (j : ℕ) : ℝ := if (r:ℝ) ≤ |(j:ℝ)-l| + m^7 then 1 else 0
  rcases le_or_gt r (2*m^10) with b|b
  · have c : ∀ j, 0 ≤ f j ∧ f j ≤ 1 := by intro j; unfold f; split <;> norm_num
    exact (cedar_bounds c (2*l)).2.trans ((ginkgo_small u b).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (ginkgo_pos ..)))
  have a : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have w : (2:ℝ)*m^7 ≤ r := by
    have d : m^7 ≤ m^10 := Nat.pow_le_pow_right u (by decide)
    exact_mod_cast (show 2*m^7 ≤ r by omega)
  have e : (m:ℝ)^10 + r ≤ 2*r := by
    exact_mod_cast (show m^10+r ≤ 2*r by omega)
  have s := ginkgo_tail (2*l) (show (0:ℝ) < r/2 by positivity)
  have d : (↑(2*l) : ℝ) / 2 = l := by push_cast; ring
  rw [d] at s
  refine le_trans ?_ (s.trans ((ginkgo_exp (by positivity) (by positivity)).trans ?_))
  · unfold cedarMean
    refine div_le_div_of_nonneg_right (sum_le_sum (fun x _ => ?_)) (by positivity)
    dsimp only
    split_ifs <;> linarith
  · rw [ginkgoWt,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have t : (↑(2*l) : ℝ) ≤ 8*m^20 := by
      exact_mod_cast (show 2*l ≤ 8*m^20 by omega)
    exact (mul_le_mul t (pow_le_pow_left₀ (by positivity) e 2) (by positivity)
      (by positivity)).trans_eq (by ring)

end CollatzConjecture.Ceiling.OddCountFibres

namespace CollatzConjecture.Ceiling.OddCountFibres
open Finset Filter Topology TranslatedOddCounts ProgressionErasure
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- Only one effective width threshold for all later uses. -/
def GinkgoLaw (m : ℕ) : Prop :=
  ∀ l : ℕ, l ≤ 4*m^20 → ∀ z M : ℕ, ∀ S : Finset ℕ, S ⊆ Ico z (z+M) →
  (∀ x ∈ S, ∀ i ≤ 2*l, 2^(m^2+i) ≤ M*3^shortcutOddCount i x) →
  ∀ f : ℕ → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) → (∀ x ∈ S, f (shortcutOddCount (2*l) x)=1) →
  (S.card:ℝ) ≤ (M:ℝ)*(cedarMean (2*l) f+1/(m:ℝ)^3)

lemma ginkgo_price (p : 0 < m) (q : 0 < C) (a : 9*C ≤ m) (u : l ≤ 4*m^20) :
    ((↑(2*l) : ℝ)+1)*(C/(m:ℝ)^24) ≤ 1/(m:ℝ)^3 := by
  have b : (↑(2*l) : ℝ)+1 ≤ 9*(m:ℝ)^20 := by
    have := (show 0 < m^20 by positivity)
    exact_mod_cast (show 2*l+1 ≤ 9*m^20 by omega)
  calc
    _ ≤ 9*(m:ℝ)^20*(C/(m:ℝ)^24) :=
      mul_le_mul_of_nonneg_right b (by positivity)
    _ = 9*C/(m:ℝ)^4 := by field_simp
    _ ≤ m/(m:ℝ)^4 := div_le_div_of_nonneg_right a (by positivity)
    _ = _ := by field_simp

theorem ginkgo_law : ∀ᶠ m : ℕ in atTop, GinkgoLaw m := by
  obtain ⟨B,C,_,hC,g⟩ := cedar_interval 24
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop B,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (9*C))] with m p b c
  intro l u z M S s w f a v
  have h := g m p (2*l) z M S s (fun x hx i hi =>
    le_trans (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right ((Nat.mul_le_mul_right m b).trans_eq (sq m).symm) i)) (w x hx i hi)) f a
  rw [sum_congr rfl v,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (ginkgo_price p hC c u) _)
    (Nat.cast_nonneg _))

end CollatzConjecture.Ceiling.OddCountFibres

namespace CollatzConjecture.Ceiling.OddCountFibres
open Finset Filter Topology TranslatedOddCounts ProgressionErasure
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


lemma ginkgo_late (u : 0 < m) (q : 0 < l) (v : l ≤ 4*m^20) (b : r ≤ m^11)
    (g : GinkgoLaw m) (s : S ⊆ Ico z (z+M))
    (w : ∀ x ∈ S, ∀ i ≤ 2*l, 2^(m^2+i) ≤ M*3^shortcutOddCount i x)
    (c : ∀ x ∈ S, (r:ℝ) ≤ |(shortcutOddCount (2*l) x:ℝ)-l| + m^7) :
    (S.card:ℝ) ≤ (M:ℝ)*(132*ginkgoWt m r) := by
  let f (j : ℕ) : ℝ := if (r:ℝ) ≤ |(j:ℝ)-l| + m^7 then 1 else 0
  have a : ∀ j, 0 ≤ f j ∧ f j ≤ 1 := by intro j; unfold f; split <;> norm_num
  have h := g l v z M S s w f a (fun x hx => ite_eq_left (c x hx))
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have p := div_le_div_of_nonneg_left (zero_le_one : (0:ℝ) ≤ 1)
    (by positivity : 0 < (m:ℝ)^2) (pow_le_pow_right₀ (by exact_mod_cast u) (by decide : 2 ≤ 3))
  unfold f
  linarith only [ginkgo_move u q v r,ginkgo_floor u b,p]

lemma ginkgo_end (u : 0 < m) (d : m^20 ≤ 8*l) (v : l ≤ 4*m^20)
    (g : GinkgoLaw m) (s : S ⊆ Ico z (z+M))
    (w : ∀ x ∈ S, ∀ i ≤ 2*l, 2^(m^2+i) ≤ M*3^shortcutOddCount i x)
    (c : ∀ x ∈ S, shortcutOddCount (2*l) x ∈ Icc (a-m^7) (a+m^7)) :
    (S.card:ℝ) ≤ (M:ℝ)*(10/(m:ℝ)^3) := by
  let f (j : ℕ) : ℝ := if j ∈ Icc (a-m^7) (a+m^7) then 1 else 0
  have b : ∀ j, 0 ≤ f j ∧ f j ≤ 1 := by intro j; unfold f; split <;> norm_num
  have h := g l v z M S s w f b (fun x hx => ite_eq_left (c x hx))
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (add_le_add_left (ginkgo_window u d a) _).trans_eq ?_
  ring

end CollatzConjecture.Ceiling.OddCountFibres

namespace CollatzConjecture.Ceiling.OddCountFibres
open Finset Filter Topology TranslatedOddCounts ProgressionErasure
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


lemma ginkgo_spare (v : 3*s ≤ t) : (2:ℕ)^s*3^t ≤ 4^t := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le v
  rw [pow_add,pow_add,← mul_assoc,pow_mul,pow_mul,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

lemma ginkgo_buffer (u : 5 ≤ m) (t : m^13 ≤ s) :
    (2:ℕ)^(m^2+1)*3^(2*m^11+s) ≤ 4^s := by
  have a : 3*(m^2+1+2*(2*m^11)) ≤ s := by
    have d : m^2 ≤ m^11 := Nat.pow_le_pow_right (by omega) (by decide)
    have b : 0 < m^11 := pow_pos (by omega) _
    have c : 25*m^11 ≤ m^13 := by
      rw [show 13=2+11 by decide,pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left u 2)
    omega
  rw [pow_add (3:ℕ),← mul_assoc]
  refine le_trans ?_ (ginkgo_spare a)
  rw [pow_add (2:ℕ) (m^2+1),pow_mul (2:ℕ) 2 (2*m^11)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : (3:ℕ) ≤ 2^2) _))

lemma ginkgo_width (u : 5 ≤ m) (t : h = l + m^13) (a : ℓ ≤ h+m^11)
    (w : 4^h ≤ M*3^ℓ) (i : ℕ) (b : i ≤ 2*l) (d : i/2 ≤ J+m^11) :
    2^(m^2+i) ≤ M*3^J := by
  let s := h-i/2
  have q : m^13 ≤ s := by unfold s; omega
  have c : ℓ ≤ 2*m^11+s+J := by unfold s; omega
  have e : m^2+i ≤ 2*(i/2)+(m^2+1) := by omega
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℕ)^ℓ)
  calc
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) e)
        (Nat.pow_le_pow_right (by decide) c)
    _ = 4^(i/2) * (2^(m^2+1)*3^(2*m^11+s))*3^J := by
        rw [pow_add (2:ℕ) (2*(i/2)),pow_mul,pow_add (3:ℕ) _ J]
        norm_num
        ring
    _ ≤ 4^(i/2)*4^s*3^J := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ginkgo_buffer u q))
    _ = 4^h*3^J := by rw [← pow_add,show i/2+s=h by unfold s; omega]
    _ ≤ _ := Nat.mul_le_mul_right _ w
    _ = _ := by ring

end CollatzConjecture.Ceiling.OddCountFibres

namespace CollatzConjecture.Ceiling.OddCountFibres
open Finset Filter Topology TranslatedOddCounts ProgressionErasure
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- The suffix after 2*l must have small deviation. This test and the
lower bound on every prefix are checked once on the original rows. -/
def GinkgoGood (m h l x : ℕ) : Prop :=
  (∀ i ≤ 2*h, i/2 ≤ shortcutOddCount i x + m^11) ∧
  shortcutOddCount (2*h) x + l ≤ shortcutOddCount (2*l) x + h + m^7 ∧
  shortcutOddCount (2*l) x + h ≤ shortcutOddCount (2*h) x + l + m^7

def ginkgoRad (ℓ h : ℕ) := (ℓ-h)+(h-ℓ)

def GinkgoSetup (m h l : ℕ) : Prop :=
  5 ≤ m ∧ h = l+m^13 ∧ m^20 ≤ 8*l ∧ l ≤ 4*m^20 ∧ GinkgoLaw m

lemma ginkgo_sites (u : GinkgoSetup m h l) (d : ginkgoRad ℓ h ≤ m^11)
    (w : 4^h ≤ M*3^ℓ) (f : GinkgoGood m h l x) :
    ∀ i ≤ 2*l, 2^(m^2+i) ≤ M*3^shortcutOddCount i x := by
  obtain ⟨p,q,-⟩ := u
  unfold ginkgoRad at d
  exact fun i b => ginkgo_width p q (by omega) w i b (f.1 i (by omega))

lemma ginkgo_dist (f : GinkgoGood m h l x) (q : r ≤ ginkgoRad (shortcutOddCount (2*h) x) h) :
    (r:ℝ) ≤ |(shortcutOddCount (2*l) x:ℝ)-l| + m^7 := by
  obtain ⟨_,a,b⟩ := f
  unfold ginkgoRad at q
  rcases le_total h (shortcutOddCount (2*h) x) with u|u
  · have c : (r:ℝ)+l ≤ (shortcutOddCount (2*l) x:ℝ)+m^7 :=
      by exact_mod_cast (show r+l ≤ shortcutOddCount (2*l) x + m^7 by omega)
    linarith only [c,le_abs_self ((shortcutOddCount (2*l) x:ℝ)-l)]
  · have c : (r:ℝ)+shortcutOddCount (2*l) x ≤ (l:ℝ)+m^7 :=
      by exact_mod_cast (show r+shortcutOddCount (2*l) x ≤ l+m^7 by omega)
    linarith only [c,neg_le_abs ((shortcutOddCount (2*l) x:ℝ)-l)]

end CollatzConjecture.Ceiling.OddCountFibres

namespace CollatzConjecture.Ceiling.OddCountFibres
open Finset Filter Topology TranslatedOddCounts ProgressionErasure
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- Retaining one common prefix, the rotations can be charged at a
summable-in-distance weight of total order m^10. -/
theorem ginkgo_arc (u : GinkgoSetup m h l) (d : ginkgoRad ℓ h ≤ m^11)
    (w : 4^h ≤ M*3^ℓ) (s : S ⊆ Ico z (z+M))
    (f : ∀ x ∈ S, GinkgoGood m h l x)
    (b : ∀ x ∈ S, ginkgoRad ℓ h ≤ ginkgoRad (shortcutOddCount (2*h) x) h) :
    (S.card:ℝ) ≤ (M:ℝ)*(132*ginkgoWt m (ginkgoRad ℓ h)) := by
  obtain ⟨p,_,a,v,g⟩ := id u
  have t : 0 < m^20 := pow_pos (by omega) _
  exact ginkgo_late (by omega) (by omega) v d g s
    (fun x hx => ginkgo_sites u d w (f x hx)) (fun x hx => ginkgo_dist (f x hx) (b x hx))

/-- The same prefix suffices for the terminal charge at exact count. -/
theorem ginkgo_terminal (u : GinkgoSetup m h l) (d : ginkgoRad ℓ h ≤ m^11)
    (w : 4^h ≤ M*3^ℓ) (s : S ⊆ Ico z (z+M))
    (f : ∀ x ∈ S, GinkgoGood m h l x)
    (b : ∀ x ∈ S, shortcutOddCount (2*h) x = ℓ) :
    (S.card:ℝ) ≤ (M:ℝ)*(10/(m:ℝ)^3) := by
  obtain ⟨p,t,a,v,g⟩ := id u
  refine ginkgo_end (a:=ℓ-m^13) (by omega) a v g s (fun x hx => ginkgo_sites u d w (f x hx)) ?_
  intro x hx
  obtain ⟨_,i,j⟩ := f x hx
  rw [b x hx] at i j
  rw [mem_Icc]
  omega

lemma ginkgo_terminal_cost (p : 0 < m) (d : r ≤ m^11) :
    ((m:ℝ)+1)*(10/(m:ℝ)^3) ≤ 80*ginkgoWt m r := by
  have a : (1:ℝ) ≤ m := by exact_mod_cast p
  calc
    _ ≤ 2*m*(10/(m:ℝ)^3) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 20*(1/(m:ℝ)^2) := by field_simp; norm_num
    _ ≤ _ := by linarith only [ginkgo_floor p d]

end CollatzConjecture.Ceiling.OddCountFibres

namespace CollatzConjecture.Ceiling.OddCountFibres
open Finset Filter Topology TranslatedOddCounts ProgressionErasure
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


lemma olive_display (i n : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ range (2^(i+n)), f (shortcutOddCount n (shortcutStep^[i] x))) =
       2^(i+n)*cedarMean n f := by
  have z := track_range 0 (2^n) (2^i) (fun x => f (shortcutOddCount n (shortcutStep^[i] x)))
  simp only [mul_zero,zero_add,Nat.Ico_zero_eq_range,← pow_add] at z
  rw [z]
  calc
    _ = ∑ _x ∈ range (2^i), (2:ℝ)^n*cedarMean n f := by
      refine sum_congr rfl fun x _ => ?_
      rw [← cedar_period n (shortcutOddCount i x) (shortcutStep^[i] x)]
      refine sum_congr rfl fun b _ => ?_
      rw [shortcutIterate_add_two_pow_mul,Nat.add_comm (shortcutStep^[i] x)]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_assoc]

lemma olive_mod (i n x : ℕ) :
    shortcutOddCount n (shortcutStep^[i] (x % 2^(i+n))) =
    shortcutOddCount n (shortcutStep^[i] x) := by
  have a := shortcutOddCount_mod_pow (i+n) x
  have c := shortcutOddCount_add_pow i (x % 2^(i+n)) (2^n*(x/2^(i+n)))
  rw [← mul_assoc,← pow_add,Nat.mod_add_div] at c
  rw [shortcutOddCount_add,shortcutOddCount_add,c] at a
  exact Nat.add_left_cancel a

end CollatzConjecture.Ceiling.OddCountFibres

namespace CollatzConjecture.Ceiling.OddCountFibres
open Finset Filter Topology TranslatedOddCounts ProgressionErasure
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


lemma olive_count {Z : ℕ} (a : 2^(i+n) ≤ Z) (P : ℕ → Prop) [DecidablePred P] :
    (((range Z).filter (fun x => P (shortcutOddCount n (shortcutStep^[i] x)))).card : ℝ)
      ≤ 2*Z * cedarMean n (fun j => if P j then 1 else 0) := by
  let f (j : ℕ) : ℝ := if P j then 1 else 0
  have g : ∀ i, 0 ≤ f i ∧ f i ≤ 1 := by intro j; unfold f; split <;> norm_num
  have t := (cedar_bounds g n).1
  have b := card_filter_mod_le (2^(i+n)) Z (by positivity)
    (fun x => P (shortcutOddCount n (shortcutStep^[i] x)))
  simp only [olive_mod i n] at b
  have c := Nat.cast_le (α:=ℝ) |>.mpr b
  have d : ((↑(Z / 2^(i+n)+1) : ℝ) * (2:ℝ)^(i+n)) ≤ 2*Z := by
    have e : (Z / 2^(i+n)+1)*2^(i+n) ≤ 2*Z := by
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self Z (2^(i+n))
      omega
    exact_mod_cast e
  refine c.trans ?_
  have s : (((range (2^(i+n))).filter (fun x => P (shortcutOddCount n (shortcutStep^[i] x)))).card : ℝ)
      = 2^(i+n)*cedarMean n f := by
    rw [← olive_display,card_filter,Nat.cast_sum]
    simp [f]
  rw [Nat.cast_mul,s,← mul_assoc]
  exact mul_le_mul_of_nonneg_right d t

lemma olive_tail {Z : ℕ} (a : 2^(i+n) ≤ Z) {y : ℝ} (p : 0 < y) :
    (((range Z).filter (fun x => y ≤ |(shortcutOddCount n (shortcutStep^[i] x):ℝ)-n/2|)).card : ℝ)
      ≤ 2*Z * (2*Real.exp (-2*y^2/(n:ℝ))) :=
  (olive_count a (fun j => y ≤ |(j:ℝ)-n/2|)).trans
    (mul_le_mul_of_nonneg_left (ginkgo_tail n p) (by positivity))

end CollatzConjecture.Ceiling.OddCountFibres

namespace CollatzConjecture.Ceiling.OddCountFibres
open Finset Filter Topology TranslatedOddCounts ProgressionErasure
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


lemma olive_power {m n : ℕ} (a : 0 < m) (b : 0 < n) (u : n ≤ 8*m^20)
    (l : 4^11*Nat.factorial 11 ≤ m) :
    Real.exp (-2*((m:ℝ)^11)^2/n) ≤ 1/(m:ℝ)^21 := by
  have g : (m:ℝ)^2/4 ≤ 2*((m:ℝ)^11)^2/n := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ 8*m^20 by exact_mod_cast u)
      (by positivity : 0 ≤ (m:ℝ)^2/4)).trans_eq ?_
    ring
  have v : (m:ℝ)^21 ≤ ((m:ℝ)^2/4)^11/↑(Nat.factorial 11) := by
    rw [div_pow,← pow_mul,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    have d : (4:ℝ)^11 * ↑(Nat.factorial 11) ≤ m := by exact_mod_cast l
    exact le_trans (le_of_eq (by ring : (m:ℝ)^21*↑(Nat.factorial 11)*4^11 =
        m^21*(4^11*↑(Nat.factorial 11))))
      ((mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (m:ℝ)^21)).trans_eq (by ring))
  rw [neg_mul,neg_div,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (v.trans ((Real.pow_div_factorial_le_exp _ (by positivity) 11).trans (Real.exp_le_exp.mpr g)))

def OlivePrefix (m i x : ℕ) :=
  (m:ℝ)^11 ≤ |(shortcutOddCount i x:ℝ)-i/2|

lemma olive_prefix {Z : ℕ} (p : 0 < m) (a : 2^i ≤ Z) (u : i ≤ 8*m^20)
    (l : 4^11*Nat.factorial 11 ≤ m) :
    (((range Z).filter (OlivePrefix m i)).card:ℝ) ≤ 4*Z/(m:ℝ)^21 := by
  rcases Nat.eq_zero_or_pos i with rfl|b
  · have c : ∀ x, ¬ OlivePrefix m 0 x := by
      intro x
      simp only [OlivePrefix,shortcutOddCount,Nat.cast_zero,zero_div,sub_self,abs_zero,not_le]
      positivity
    simp only [filter_false_of_mem (fun x _ => c x),card_empty,Nat.cast_zero]
    positivity
  have d := olive_tail (i:=0) (n:=i) (by rwa [zero_add] : 2^(0+i) ≤ Z)
    (show (0:ℝ) < (m:ℝ)^11 by positivity)
  simp only [iterate_zero,id] at d
  refine d.trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (olive_power p b u l) (by norm_num : (0:ℝ) ≤ 2)) (by positivity : (0:ℝ) ≤ 2*Z)).trans_eq ?_
  ring

end CollatzConjecture.Ceiling.OddCountFibres

namespace CollatzConjecture.Ceiling.OddCountFibres
open Finset Filter Topology TranslatedOddCounts ProgressionErasure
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


def OliveDrop (m h x : ℕ) := ∃ i ≤ 2*h, OlivePrefix m i x
def OliveSlip (m l x : ℕ) :=
  (m:ℝ)^7 ≤ |(shortcutOddCount (2*m^13) (shortcutStep^[2*l] x):ℝ)-m^13|

lemma olive_drop {Z : ℕ} (p : 0 < m) (a : 4^h ≤ Z) (u : h ≤ 4*m^20)
    (b : 4^11*Nat.factorial 11 ≤ m) :
    (((range Z).filter (OliveDrop m h)).card:ℝ) ≤ 36*Z/(m:ℝ) := by
  let f (i : ℕ) := (range Z).filter (OlivePrefix m i)
  have w : (range Z).filter (OliveDrop m h) ⊆ (range (2*h+1)).biUnion f := by
    intro x hx
    obtain ⟨d,i,t,g⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨d,g⟩⟩
  have v := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card w).trans card_biUnion_le)
  rw [Nat.cast_sum] at v
  refine v.trans ?_
  have e (i : ℕ) (g : i ∈ range (2*h+1)) :
      ((f i).card:ℝ) ≤ 4*Z/(m:ℝ)^21 := by
    have d := mem_range.mp g
    apply olive_prefix p _ (by omega) b
    rw [← two_pow_two_mul] at a
    exact (Nat.pow_le_pow_right (by decide) (by omega : i ≤ 2*h)).trans a
  refine (sum_le_sum e).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  have z : ((↑(2*h+1)):ℝ) ≤ 9*(m:ℝ)^20 := by
    have q : 0 < m^20 := by positivity
    exact_mod_cast (show 2*h+1 ≤ 9*m^20 by omega)
  refine (mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ 4*Z/(m:ℝ)^21)).trans_eq ?_
  field_simp
  ring

lemma olive_slip {Z : ℕ} (p : 0 < m) (a : 4^h ≤ Z) (q : h = l+m^13) :
    (((range Z).filter (OliveSlip m l)).card:ℝ) ≤ 4*Z/(m:ℝ) := by
  have w : 2^(2*l+2*m^13) ≤ Z := by rw [← mul_add,← q,two_pow_two_mul]; exact a
  have d := olive_tail w (show (0:ℝ) < (m:ℝ)^7 by positivity)
  have c := ginkgo_exp (show (0:ℝ) < (m:ℝ)^7 by positivity)
      (by positivity : 0 < ((2*m^13:ℕ):ℝ))
  rw [show ((2*m^13:ℕ):ℝ)/2 = (m:ℝ)^13 by push_cast; ring] at d
  refine d.trans ((mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ) ≤ 2*Z)).trans_eq ?_)
  push_cast
  field_simp
  ring

end CollatzConjecture.Ceiling.OddCountFibres

namespace CollatzConjecture.Ceiling.OddCountFibres
open Finset Filter Topology TranslatedOddCounts ProgressionErasure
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


def OliveGood (m h l x : ℕ) :=
  GinkgoGood m h l x ∧ ginkgoRad (shortcutOddCount (2*h) x) h ≤ m^11

lemma olive_good (q : h = l+m^13) (v : ¬OliveDrop m h x) (t : ¬OliveSlip m l x) :
    OliveGood m h l x := by
  have r (i : ℕ) (u : i ≤ 2*h) :
      |(shortcutOddCount i x:ℝ)-i/2| < (m:ℝ)^11 :=
    lt_of_not_ge (fun e => v ⟨i,u,e⟩)
  have f : ∀ i ≤ 2*h, i/2 ≤ shortcutOddCount i x + m^11 := by
    intro i u
    have d := (abs_lt.mp (r i u)).1
    have c : i ≤ 2*(shortcutOddCount i x + m^11) := by
      exact_mod_cast (show (i:ℝ) ≤ 2*((shortcutOddCount i x:ℝ)+m^11) by linarith)
    omega
  have w := abs_lt.mp (r (2*h) le_rfl)
  rw [show (↑(2*h):ℝ)/2=(h:ℝ) by push_cast; ring] at w
  have d : h ≤ shortcutOddCount (2*h) x + m^11 ∧ shortcutOddCount (2*h) x ≤ h+m^11 := by
    exact_mod_cast (show (h:ℝ) ≤ (shortcutOddCount (2*h) x:ℝ)+m^11 ∧
      (shortcutOddCount (2*h) x:ℝ) ≤ (h:ℝ)+m^11 by constructor <;> linarith)
  refine ⟨⟨f,?_⟩,by unfold ginkgoRad; omega⟩
  let c := shortcutOddCount (2*m^13) (shortcutStep^[2*l] x)
  have e := abs_lt.mp (show |(c:ℝ)-(m:ℝ)^13| < (m:ℝ)^7 from lt_of_not_ge t)
  have b : m^13 ≤ c+m^7 ∧ c ≤ m^13+m^7 := by
    exact_mod_cast (show (m:ℝ)^13 ≤ (c:ℝ)+m^7 ∧ (c:ℝ) ≤ (m:ℝ)^13+m^7
      by constructor <;> linarith)
  have a : shortcutOddCount (2*h) x = shortcutOddCount (2*l) x + c := by
    rw [q,mul_add,shortcutOddCount_add]
  omega

theorem olive_bad {Z : ℕ} (p : 0 < m) (a : 4^h ≤ Z) (u : h ≤ 4*m^20)
    (b : 4^11*Nat.factorial 11 ≤ m) (q : h = l+m^13) :
    (((range Z).filter (fun x => ¬OliveGood m h l x)).card:ℝ) ≤ 40*Z/(m:ℝ) := by
  have s : (range Z).filter (fun x => ¬OliveGood m h l x) ⊆
      (range Z).filter (OliveDrop m h) ∪ (range Z).filter (OliveSlip m l) := by
    intro x hx
    obtain ⟨z,t⟩ := mem_filter.mp hx
    simp only [mem_union,mem_filter,z,true_and]
    by_contra! hcon
    exact t (olive_good q hcon.1 hcon.2)
  have e := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card s).trans (card_union_le ..))
  rw [Nat.cast_add] at e
  refine (e.trans (add_le_add (olive_drop p a u b) (olive_slip p a q))).trans_eq ?_
  ring

end CollatzConjecture.Ceiling.OddCountFibres

namespace CollatzConjecture.Ceiling.OddCountFibres
open Finset Filter Topology TranslatedOddCounts ProgressionErasure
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- Local interval version of the community card_fibre_le. -/
lemma olive_span {A : ℕ} (a : 0 < A) (b : 0 < M) (d : A*x/M=q) :
    x ∈ Ico (M*q/A) (M*q/A+(M/A+2)) := by
  have v : M*q ≤ A*x := by rw [← d]; exact Nat.mul_div_le ..
  have w : A*x < M*(q+1) := by rw [← d]; exact Nat.lt_mul_div_succ _ b
  rw [mem_Ico]
  refine ⟨Nat.div_le_of_le_mul v,?_⟩
  by_contra! h
  have e₁ := Nat.div_add_mod (M*q) A
  have e₂ := Nat.div_add_mod M A
  have m₁ := Nat.mod_lt (M*q) a
  have m₂ := Nat.mod_lt M a
  have u := Nat.mul_le_mul_left A h
  nlinarith

lemma olive_fibre (h ℓ : ℕ) :
    4^h ≤ (4^h/3^ℓ+2)*3^ℓ := by
  rw [mul_comm _ (3^ℓ),mul_add]
  have e := Nat.div_add_mod (4^h) (3^ℓ)
  have f := Nat.mod_lt (4^h) (show 0 < 3^ℓ by positivity)
  omega

/-- Uniform real budget on each fibre of the indicated floor map. -/
def OliveBound (h ℓ : ℕ) (P : ℕ → Prop) (Y : ℝ) : Prop :=
  ∀ v : ℕ, ∀ S : Finset ℕ,
    (∀ x ∈ S, P x) → (∀ x ∈ S, 3^ℓ*x/4^h=v) →
    (S.card:ℝ) ≤ ((↑(4^h/3^ℓ+2 : ℕ)):ℝ)*Y

def OliveTurn (m h l ℓ x : ℕ) :=
  OliveGood m h l x ∧ ginkgoRad ℓ h ≤ ginkgoRad (shortcutOddCount (2*h) x) h

def OliveEnd (m h l ℓ x : ℕ) :=
  OliveGood m h l x ∧ shortcutOddCount (2*h) x = ℓ

theorem olive_turn (u : GinkgoSetup m h l) (d : ginkgoRad ℓ h ≤ m^11) :
    OliveBound h ℓ (OliveTurn m h l ℓ) (132*ginkgoWt m (ginkgoRad ℓ h)) := by
  intro v S f b
  exact ginkgo_arc u d (olive_fibre h ℓ)
    (fun x hx => olive_span (by positivity) (by positivity) (b x hx))
    (fun x hx => (f x hx).1.1) (fun x hx => (f x hx).2)

theorem olive_end (u : GinkgoSetup m h l) (d : ginkgoRad ℓ h ≤ m^11) :
    OliveBound h ℓ (OliveEnd m h l ℓ) (10/(m:ℝ)^3) := by
  intro v S f b
  exact ginkgo_terminal u d (olive_fibre h ℓ)
    (fun x hx => olive_span (by positivity) (by positivity) (b x hx))
    (fun x hx => (f x hx).1.1) (fun x hx => (f x hx).2)

end CollatzConjecture.Ceiling.OddCountFibres
