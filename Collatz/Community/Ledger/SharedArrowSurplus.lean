import Collatz.Community.Ledger.PeakContrast
import Collatz.Community.Ledger.SharedArrowShell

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
# A one-sided residue bound for ordinary counts

Take 0 <= f <= 1, f(1) = 0 and f(x) <= f(T x) for 1 <= x < K.
Let D be the ordinary prefix sum and D2 its part at 2 mod 3.
For each i, take the largest positive part s_i of
(3 D2(v)-D(v))/x over 2 <= x < K in [2^i,2^(i+1)), v=(3*x+1)/2
rounded down. An empty band costs zero.

* mica_mass. D(y)/y <= 2*y/K + 4 sum_i s_i min(y/2^i,2).
  Uses count_push of PeakContrast. The piecewise tangent bound
  prices all scales via one comparison principle.
* mica_shell. Apply this to unmarked sites of one recorded ordinary
  table after removing 1,2,4. Need 2*N <= 3*2^n to retain the source 3.
* mica_bound. Combine with SharedArrowShell to bound the unmarked
  original fraction in terms of just the positive trit excesses.

This gives an inequality, without proving that the weighted sum
vanishes. Uses the trit approach of Kudeba and the ordinary table and
first-exit results of the project.
-/

namespace CollatzConjecture.Ceiling.SharedArrowSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

/-- Quadratic up to L, then its tangent. Subtracting one absorbs
the exact parity error in the counting recurrence. -/
noncomputable def micaRaw (L x : ℝ) : ℝ := x^2-1-max (x-L) 0 ^ 2

lemma mica_local (d : 0 ≤ L₀) (e : 0 ≤ X-2*U₁) (a : X-2*U₁ ≤ 1)
    (b : V₁ = 2*X-U₁) (l : L₀ ≤ X) (h : X ≤ 2*L₀) :
    X^2/4 ≤ 3*micaRaw L₀ X-3*micaRaw L₀ U₁-micaRaw L₀ V₁ := by
  have g : L₀ ≤ V₁ := by linarith only [e,b,l,d]
  have z : (X-2*U₁)^2 ≤ 1 := (pow_le_pow_left₀ e a 2).trans_eq (one_pow _)
  have w : (3*X/2-L₀)^2 ≤ (V₁-L₀)^2 :=
    pow_le_pow_left₀ (by linarith only [l,d]) (by linarith only [b,e]) 2
  have y := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)
  unfold micaRaw
  rw [max_eq_left (sub_nonneg.mpr l),max_eq_left (sub_nonneg.mpr g)]
  subst V₁
  linarith only [z,w,y,sq_nonneg (max (U₁-L₀) 0)]

lemma mica_above (d : 0 ≤ L₀) (e : 0 ≤ X-2*U₁) (b : V₁ = 2*X-U₁)
    (l : L₀ ≤ U₁) :
    L₀^2 ≤ 3*micaRaw L₀ X-3*micaRaw L₀ U₁-micaRaw L₀ V₁ := by
  have g : L₀ ≤ V₁ := by linarith only [e,b,l,d]
  have f : L₀ ≤ X := by linarith only [e,l,d]
  unfold micaRaw
  rw [max_eq_left (sub_nonneg.mpr f),max_eq_left (sub_nonneg.mpr l),
    max_eq_left (sub_nonneg.mpr g)]
  subst V₁
  linarith only [mul_nonneg d e]

end CollatzConjecture.Ceiling.SharedArrowSurplus

namespace CollatzConjecture.Ceiling.SharedArrowSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

lemma mica_below (e : 0 ≤ X-2*U₁) (a : X-2*U₁ ≤ 1) (b : V₁ = 2*X-U₁)
    (l : X ≤ L₀) :
    0 ≤ 3*micaRaw L₀ X-3*micaRaw L₀ U₁-micaRaw L₀ V₁ := by
  have z : (X-2*U₁)^2 ≤ 1 := (pow_le_pow_left₀ e a 2).trans_eq (one_pow _)
  unfold micaRaw
  rw [max_eq_right (sub_nonpos.mpr l)]
  subst V₁
  linarith only [z,sq_nonneg (max (U₁-L₀) 0),sq_nonneg (max (2*X-U₁-L₀) 0)]

noncomputable def micaFund (L x : ℕ) : ℝ := micaRaw L x / L

noncomputable def micaDiff (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  3*f x-3*f (x/2)-f ((3*x+1)/2)

lemma mica_nat (x : ℕ) :
    0 ≤ (x:ℝ)-2*(x/2:ℕ) ∧ (x:ℝ)-2*(x/2:ℕ) ≤ 1 ∧
    (↑((3*x+1)/2:ℕ):ℝ) = 2*x-↑(x/2:ℕ) := by
  refine ⟨sub_nonneg.mpr ?_,sub_le_iff_le_add.mpr ?_,eq_sub_iff_add_eq.mpr ?_⟩
  · exact_mod_cast (show 2*(x/2) ≤ x by omega)
  · exact_mod_cast (show x ≤ 1+2*(x/2) by omega)
  exact_mod_cast (show (3*x+1)/2+x/2=2*x by omega)

lemma mica_expand (L x : ℕ) :
    micaDiff (micaFund L) x =
      (3*micaRaw L x-3*micaRaw L (x/2:ℕ)-micaRaw L ((3*x+1)/2:ℕ))/L := by
  unfold micaDiff micaFund
  rw [sub_div,sub_div,mul_div_assoc,mul_div_assoc]

lemma mica_price (l : 0 < L) (g : L ≤ x) (h : x ≤ 2*L) :
    (x:ℝ)/4 ≤ micaDiff (micaFund L) x := by
  obtain ⟨e,a,b⟩ := mica_nat x
  have d : 0 < (L:ℝ) := by positivity
  have w : (L:ℝ) ≤ x := by exact_mod_cast g
  have q : (x:ℝ) ≤ 2*L := by exact_mod_cast h
  rw [mica_expand,le_div_iff₀ d]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α:=ℝ) x)])
    (mica_local d.le e a b w q)

end CollatzConjecture.Ceiling.SharedArrowSurplus

namespace CollatzConjecture.Ceiling.SharedArrowSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

lemma mica_rise (l : 0 < L) (x : ℕ) :
    0 ≤ micaDiff (micaFund L) x := by
  obtain ⟨e,a,b⟩ := mica_nat x
  rcases le_or_gt x L with r|r
  · rw [mica_expand]
    exact div_nonneg (mica_below e a b (by exact_mod_cast r)) (by positivity)
  rcases le_or_gt x (2*L) with h|h
  · exact le_trans (by positivity) (mica_price l r.le h)
  have w : (L:ℝ) ≤ (x/2:ℕ) := by exact_mod_cast (show L ≤ x/2 by omega)
  rw [mica_expand]
  exact div_nonneg (le_trans (sq_nonneg _) (mica_above (by positivity) e b w)) (by positivity)

lemma mica_positive (l : 0 < L) (h : 0 < x) : 0 ≤ micaFund L x := by
  have t : (1:ℝ) ≤ L := by exact_mod_cast l
  have a : (1:ℝ) ≤ x := by exact_mod_cast h
  have q : max ((x:ℝ)-L) 0 ≤ (x:ℝ)-1 :=
    max_le (sub_le_sub_left t _) (sub_nonneg.mpr a)
  have w := pow_le_pow_left₀ (le_max_right ..) q 2
  unfold micaFund micaRaw
  exact div_nonneg (by linarith only [a,w]) (by positivity)

lemma mica_wall (l : 2 ≤ L) (h : L ≤ x) : (x:ℝ) ≤ 2*micaFund L x := by
  have t : (2:ℝ) ≤ L := by exact_mod_cast l
  have g : (L:ℝ) ≤ x := by exact_mod_cast h
  unfold micaFund micaRaw
  rw [max_eq_left (sub_nonneg.mpr g),← mul_div_assoc,le_div_iff₀ (by linarith only [t])]
  nlinarith only [t,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) L)]

lemma mica_cap (l : 0 < L) (x : ℕ) :
    micaFund L x ≤ (x:ℝ)*min ((x:ℝ)/L) 2 := by
  have h : 0 < (L:ℝ) := by positivity
  unfold micaFund micaRaw
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ (x:ℝ))]
  refine le_min ?_ ?_
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by linarith only [sq_nonneg (max ((x:ℝ)-L) 0)]) h.le
  rw [div_le_iff₀ h]
  rcases le_total (x:ℝ) L with a|a
  · rw [max_eq_right (sub_nonpos.mpr a)]
    linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) x),
      sq_nonneg (x:ℝ)]
  rw [max_eq_left (sub_nonneg.mpr a)]
  linarith only [sq_nonneg (L:ℝ)]

end CollatzConjecture.Ceiling.SharedArrowSurplus

namespace CollatzConjecture.Ceiling.SharedArrowSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

/-- The factor x-1 avoids a tie even when x is even. The two
boundaries are the seed and the upper tail, not a second recurrence. -/
theorem mica_compare (base : f 1 ≤ D₃ 1) (wall : ∀ x ≥ K, f x ≤ D₃ x)
    (step : ∀ x ∈ Ico 2 K, micaDiff f x ≤ micaDiff D₃ x)
    (j : 0 < y) : f y ≤ D₃ y := by
  by_contra! h
  have a : y ∈ Ico 2 K := by
    have q : y < K := lt_of_not_ge (fun g => h.not_ge (wall y g))
    have z : y ≠ 1 := fun e => h.not_ge (e.symm ▸ base)
    exact mem_Ico.mpr ⟨by omega,q⟩
  let G := fun x => (f x-D₃ x)/((x:ℝ)-1)
  obtain ⟨x,b,t⟩ := exists_max_image (Ico 2 K) G ⟨y,a⟩
  have px : (1:ℝ) < x := by exact_mod_cast (mem_Ico.mp b).1
  have py : (1:ℝ) < y := by exact_mod_cast (mem_Ico.mp a).1
  have v : 0 < G x := lt_of_lt_of_le (div_pos (sub_pos.mpr h) (sub_pos.mpr py)) (t y a)
  have r : G x*((x:ℝ)-1) = f x-D₃ x := div_mul_cancel₀ _ (sub_pos.mpr px).ne'
  have w (z : ℕ) (u : 0 < z) : f z-D₃ z ≤ G x*((z:ℝ)-1) := by
    rcases eq_or_lt_of_le (show 1 ≤ z from u) with e|e
    · subst z
      simp only [Nat.cast_one,sub_self,mul_zero,sub_nonpos]
      exact base
    have l : (1:ℝ) < z := by exact_mod_cast e
    rcases lt_or_ge z K with p|p
    · exact (div_le_iff₀ (sub_pos.mpr l)).mp (t z (mem_Ico.mpr ⟨e,p⟩))
    exact (sub_nonpos.mpr (wall z p)).trans (mul_nonneg v.le (sub_nonneg.mpr l.le))
  have ge := (mem_Ico.mp b).1
  obtain ⟨q,_,d⟩ := mica_nat x
  have c := step x b
  unfold micaDiff at c
  have s := w ((3*x+1)/2) (by omega)
  rw [d] at s
  linarith only [v,c,s,r,w (x/2) (by omega),mul_nonneg v.le q]

end CollatzConjecture.Ceiling.SharedArrowSurplus

namespace CollatzConjecture.Ceiling.SharedArrowSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

def micaLevels (K : ℕ) := range (K.log2+1)

noncomputable def micaBarrier (K : ℕ) (w : ℕ → ℝ) (x : ℕ) :=
  2*micaFund K x+∑ i ∈ micaLevels K, 4*w i*micaFund (2^i) x

lemma mica_total (K : ℕ) (w : ℕ → ℝ) (x : ℕ) :
    micaDiff (micaBarrier K w) x =
      2*micaDiff (micaFund K) x+
        ∑ i ∈ micaLevels K, 4*w i*micaDiff (micaFund (2^i)) x := by
  unfold micaDiff micaBarrier
  rw [mul_add,mul_add,mul_sum,mul_sum]
  have z : (∑ i ∈ micaLevels K, 4*w i*(3*micaFund (2^i) x-3*micaFund (2^i) (x/2)-
        micaFund (2^i) ((3*x+1)/2))) =
      (∑ i ∈ micaLevels K, 3*(4*w i*micaFund (2^i) x)) -
      (∑ i ∈ micaLevels K, 3*(4*w i*micaFund (2^i) (x/2))) -
      (∑ i ∈ micaLevels K, 4*w i*micaFund (2^i) ((3*x+1)/2)) := by
    rw [← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [z]
  ring

lemma mica_level (h : x ∈ Ico 2 K) : x.log2 ∈ micaLevels K := by
  obtain ⟨_,u⟩ := mem_Ico.mp h
  have v := Nat.log2_self_le (show x ≠ 0 by omega)
  have w : x.log2 < K.log2+1 := by
    by_contra! p
    have := Nat.pow_le_pow_right (by decide : 0 < 2) p
    have := Nat.lt_log2_self (n:=K)
    omega
  exact mem_range.mpr w

lemma mica_pay (k : 2 ≤ K) (z : ∀ i, 0 ≤ w i) (h : x ∈ Ico 2 K) :
    w x.log2*x ≤ micaDiff (micaBarrier K w) x := by
  have g : 0 < x := by have := (mem_Ico.mp h).1;omega
  have b : x ≤ 2*2^x.log2 := by
    rw [← pow_succ']
    exact Nat.lt_log2_self.le
  have a := mica_price (by positivity) (Nat.log2_self_le g.ne') b
  rw [mica_total]
  refine le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (mica_rise (by omega) _)) ?_
  refine le_trans ?_ (single_le_sum (f:=fun i => 4*w i*micaDiff (micaFund (2^i)) x)
    (fun i _ => mul_nonneg (mul_nonneg (by norm_num) (z i)) (mica_rise (by positivity) _))
    (mica_level h))
  linarith only [mul_le_mul_of_nonneg_left a (z x.log2)]

end CollatzConjecture.Ceiling.SharedArrowSurplus

namespace CollatzConjecture.Ceiling.SharedArrowSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

noncomputable def micaCost (K : ℕ) (w : ℕ → ℝ) (x : ℕ) :=
  2*((x:ℝ)/K) + ∑ i ∈ micaLevels K, 4*w i*min ((x:ℝ)/(2:ℝ)^i) 2

lemma mica_cost (k : 2 ≤ K) (z : ∀ i, 0 ≤ w i) (x : ℕ) :
    micaBarrier K w x ≤ (x:ℝ)*micaCost K w x := by
  unfold micaBarrier micaCost
  rw [mul_add,mul_sum]
  apply add_le_add
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mica_cap (by omega : 0 < K) x).trans
      (mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity))) (by norm_num)
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (x:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (z i))
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using mica_cap (by positivity : 0 < 2^i) x

theorem mica_estimate (k : 2 ≤ K) (a : f 1 = 0) (t : ∀ x ≥ K, f x ≤ x)
    (z : ∀ i, 0 ≤ w i) (h : ∀ x ∈ Ico 2 K, micaDiff f x ≤ w x.log2*x)
    (g : 0 < y) : f y ≤ (y:ℝ)*micaCost K w y := by
  refine le_trans ?_ (mica_cost k z _)
  have p (x : ℕ) (s : 0 < x) : 2*micaFund K x ≤ micaBarrier K w x :=
    le_add_of_nonneg_right <| sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (by norm_num) (z i)) (mica_positive (by positivity) s)
  refine mica_compare (K:=K) ?_ ?_ ?_ g
  · rw [a]
    exact (mul_nonneg (by norm_num) (mica_positive (by omega) (by decide : 0 < 1))).trans
      (p 1 (by decide))
  · exact fun x u => (t x u).trans ((mica_wall k u).trans (p x (by omega)))
  exact fun x u => (h x u).trans (mica_pay k z u)

end CollatzConjecture.Ceiling.SharedArrowSurplus

namespace CollatzConjecture.Ceiling.SharedArrowSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

/-- Only the positive part of the largest ordinary trit excess in
each octave is charged. The measurement point is the odd image cutoff. -/
def micaBand (K i : ℕ) := (Ico 2 K).filter fun x => x.log2 = i

noncomputable def micaRow (K : ℕ) (f : ℕ → ℝ) (i : ℕ) : Finset ℝ :=
  insert 0 ((micaBand K i).image fun x => countContrast f ((3*x+1)/2)/x)

noncomputable def micaWeight (K : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  (micaRow K f i).max' ⟨0,mem_insert_self ..⟩

lemma mica_zero (K : ℕ) (f : ℕ → ℝ) (i : ℕ) : 0 ≤ micaWeight K f i :=
  le_max' _ _ (mem_insert_self ..)

lemma mica_one (f : ℕ → ℝ) (h : x ∈ Ico 2 K) :
    countContrast f ((3*x+1)/2) ≤ micaWeight K f x.log2*x := by
  have a : 0 < (x:ℝ) := by
    exact_mod_cast (show 0 < x by have := (mem_Ico.mp h).1;omega)
  apply (div_le_iff₀ a).mp
  apply le_max'
  exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨h,rfl⟩))

lemma mica_weight_le (f : ℕ → ℝ) (p : 0 ≤ C)
    (h : ∀ x ∈ micaBand K i, countContrast f ((3*x+1)/2) ≤ C*x) :
    micaWeight K f i ≤ C := by
  have u : micaWeight K f i ∈ micaRow K f i := max'_mem ..
  rcases mem_insert.mp u with b|b
  · exact b.le.trans p
  obtain ⟨y,l,e⟩ := mem_image.mp b
  rw [← e]
  have z := (mem_Ico.mp (mem_filter.mp l).1).1
  exact (div_le_iff₀ (by exact_mod_cast (show 0 < y by omega))).mpr (h y l)

end CollatzConjecture.Ceiling.SharedArrowSurplus

namespace CollatzConjecture.Ceiling.SharedArrowSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

lemma mica_push (g : ∀ x, 0 ≤ f x) (t : ∀ x ∈ Ico 1 K, f x ≤ f (T x))
    (h : x ∈ Ico 2 K) :
    micaDiff (rawMass f) x ≤ countContrast f ((3*x+1)/2) := by
  have v := count_push (x:=x) g (fun y r =>
    t y (mem_Ico.mpr ⟨(mem_Icc.mp r).1,(mem_Icc.mp r).2.trans_lt (mem_Ico.mp h).2⟩))
  unfold micaDiff countContrast
  linarith only [v]

lemma mica_unit (a : ∀ x, f x ≤ 1) (x : ℕ) : rawMass f x ≤ x := by
  calc
    _ ≤ ∑ _y ∈ Icc 1 x, (1:ℝ) := sum_le_sum fun y _ => a y
    _ = _ := by simp [Nat.card_Icc]

/-- A finite quantitative upper bound using one positive trit excess
per octave, with a linear discount on scales higher than the sample. -/
theorem mica_mass (k : 2 ≤ K) (a : f 1 = 0) (g : ∀ x, 0 ≤ f x)
    (b : ∀ x, f x ≤ 1) (t : ∀ x ∈ Ico 1 K, f x ≤ f (T x))
    (h : 0 < y) : rawMass f y ≤ (y:ℝ)*micaCost K (micaWeight K f) y :=
  mica_estimate k (by simp [rawMass,a]) (fun x _ => mica_unit b x)
    (mica_zero K f) (fun _ u => (mica_push g t u).trans (mica_one f u)) h

lemma mica_majorant (k : 2 ≤ K) (a : f 1 = 0) (g : ∀ x, 0 ≤ f x)
    (b : ∀ x, f x ≤ 1) (t : ∀ x ∈ Ico 1 K, f x ≤ f (T x))
    (h : 0 < y) (z : ∀ i, 0 ≤ w i)
    (r : ∀ x ∈ Ico 2 K, countContrast f ((3*x+1)/2) ≤ w x.log2*x) :
    rawMass f y ≤ (y:ℝ)*micaCost K w y :=
  mica_estimate k (by simp [rawMass,a]) (fun x _ => mica_unit b x)
    z (fun x u => (mica_push g t u).trans (r x u)) h

end CollatzConjecture.Ceiling.SharedArrowSurplus

namespace CollatzConjecture.Ceiling.SharedArrowSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

lemma mica_three (l : 16 < N) (p : 2*N ≤ 3*2^n) : OnyxArrow N n 3 := by
  rcases n with _|n
  · rw [pow_zero,mul_one] at p
    omega
  rw [pow_succ] at p
  have v := onyx_halves (N:=N) (n:=n) (z:=6) (by decide) (by decide) (by omega) (by omega)
  obtain ⟨x,g,i,h,e,r⟩ := v
  have a : collatzStep^[i+1] x = 3 := by
    rw [Function.iterate_succ_apply',e]
    decide
  refine ⟨x,g,i+1,by omega,a,?_⟩
  intro j u
  rcases eq_or_lt_of_le u with q|q
  · rw [q,a]
    decide
  exact r j (by omega)

lemma mica_mark (a : OnyxArrow N n x) (h : OnyxMark N n (collatzStep x)) :
    OnyxMark N n x := by
  rw [OnyxMark,topaz_accept] at *
  obtain ⟨i,e,p⟩ := h
  refine ⟨i+1,e,?_⟩
  rintro (_|k) v
  · exact a
  exact p k (Nat.succ_lt_succ_iff.mp v)

lemma mica_eight (N n : ℕ) : OnyxMark N n 8 := by
  rw [OnyxMark,topaz_accept]
  exact ⟨0,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

def MicaBad (N n x : ℕ) :=
  x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4 ∧ ¬OnyxMark N n x

lemma mica_move (l : 16 < N) (p : 2*N ≤ 3*2^n) (a : 0 < x)
    (b : x < 2*N) (e : MicaBad N n x) : MicaBad N n (collatzStep x) := by
  obtain ⟨g,h,w,u⟩ := e
  have m : x ≠ 8 := by rintro rfl;exact u (mica_eight ..)
  have f : OnyxArrow N n x := by
    by_cases q : x=3
    · exact q.symm ▸ mica_three l p
    have d : 3 ≤ x := by omega
    exact onyx_halves (by omega) m b (p.trans (Nat.mul_le_mul_right _ d))
  refine ⟨?_,?_,?_,fun d => u (mica_mark f d)⟩ <;>
    rw [collatzStep] <;> split <;> simp only [Nat.even_iff] at * <;> omega

end CollatzConjecture.Ceiling.SharedArrowSurplus

namespace CollatzConjecture.Ceiling.SharedArrowSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

lemma mica_shortcut (l : 16 < N) (p : 2*N ≤ 3*2^n) (a : 0 < x)
    (b : 3*x+1 < 2*N) (e : MicaBad N n x) : MicaBad N n (T x) := by
  have v := mica_move l p a (by omega) e
  rw [T]
  rw [collatzStep] at v
  split
  · rename_i h
    rwa [ite_eq_left h] at v
  rename_i h
  rw [ite_eq_right h] at v
  have u := mica_move l p (by omega) b v
  rwa [collatzStep,ite_eq_left (show Even (3*x+1) by
    simp only [Nat.even_iff] at h ⊢
    omega)] at u

noncomputable def micaMiss (N n x : ℕ) := flag (MicaBad N n x)

noncomputable def micaScan (N n K x : ℕ) :=
  micaCost K (micaWeight K (micaMiss N n)) x

lemma mica_read (l : 16 < N) (p : 2*N ≤ 3*2^n)
    (b : 3*K ≤ 2*N) (u : x ∈ Ico 1 K) :
    micaMiss N n x ≤ micaMiss N n (T x) := by
  obtain ⟨s,t⟩ := mem_Ico.mp u
  unfold micaMiss
  by_cases e : MicaBad N n x
  · rw [flag_yes e,flag_yes (mica_shortcut l p s (by omega) e)]
  rw [flag_no e]
  exact (flag_bounds _).1

lemma mica_table (l : 16 < N) (p : 2*N ≤ 3*2^n)
    (k : 2 ≤ K) (b : 3*K ≤ 2*N) (a : 0 < x) :
    rawMass (micaMiss N n) x ≤ (x:ℝ)*micaScan N n K x := by
  have u : micaMiss N n 1 = 0 := flag_no (by simp [MicaBad])
  exact mica_mass k u (fun _ => (flag_bounds _).1) (fun _ => (flag_bounds _).2)
    (fun _ t => mica_read l p b t) a

end CollatzConjecture.Ceiling.SharedArrowSurplus

namespace CollatzConjecture.Ceiling.SharedArrowSurplus
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell PeakContrast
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

lemma mica_lower (g : 1 ≤ j) (N n : ℕ) :
    (lapisScan N n j:ℝ) ≤ rawMass (micaMiss N n) (cragH j) := by
  have x : 16 < cragH j :=
    lt_of_lt_of_le (by decide : 16 < 2^5)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ 20*j))
  rw [lapis_scan,lapisCount,rawMass]
  simp only [micaMiss,flag,sum_boole]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y h
  simp only [mem_filter,mem_Ico] at h
  obtain ⟨⟨b,t⟩,a⟩ := h
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,by omega,by omega,a⟩

theorem mica_shell (g : 1 ≤ j) (l : 16 < N) (p : 2*N ≤ 3*2^n)
    (k : 2 ≤ K) (b : 3*K ≤ 2*N) :
    (lapisScan N n j:ℝ)/cragH j ≤ micaScan N n K (cragH j) := by
  rw [div_le_iff₀ (by exact_mod_cast crag_pos j),mul_comm]
  exact (mica_lower g N n).trans (mica_table l p k b (crag_pos j))

/-- The upper bound for the unmarked ordinary fraction with all
lower-shell counts replaced by one-sided trit excesses. -/
theorem mica_bound (p : ℕ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ N n K : ℕ,
    cragH j ≤ N → 2*N ≤ 3*2^n → 33*j ≤ n → 2 ≤ K → 3*K ≤ 2*N →
      (max (1-(onyxScan N n:ℝ)/N-B/2^j) 0)^(p+1) ≤ C*(micaScan N n K (cragH j))^p := by
  obtain ⟨B,C,h,c,w⟩ := lapis_bound p
  refine ⟨B,C,h,c,?_⟩
  filter_upwards [w,eventually_ge_atTop 1] with j f g N n K l v q a b
  have x : 16 < cragH j :=
    lt_of_lt_of_le (by decide : 16 < 2^5)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ 20*j))
  have u := f N n l (v.trans (Nat.mul_le_mul_right _ (by omega))) q
  exact u.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mica_shell g (x.trans_le l) v a b) p) c.le)

end CollatzConjecture.Ceiling.SharedArrowSurplus
