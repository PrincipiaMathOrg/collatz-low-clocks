import Collatz.Community.Ledger.ConditionalTritWindow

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
# Uniform trits above a cutoff at one exact geometric cost

* bunting_slice factors out the unused gap mass.
* bunting_upper and bunting_lower prove the local probability bounds
  from the recurrence and variance, with explicit constants.
* bunting_scaled keeps the probability of the chosen total.
* bunting_fixed specializes to a central positive composition.

All trit indices are zero-based. The distances use the full sum
of absolute differences. No estimate on the true orbit is assumed.
-/

namespace CollatzConjecture.Ceiling.FixedCostTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay ConditionalTritWindow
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

open Erdos1135.Tao
open scoped ComplexConjugate

variable {p : ℝ} {ζ : ℂ}

/-- One fixed cost, zero-based trit index. Only the unused part of the list
needs an anti-concentration bound. -/
theorem bunting_slice (c : ζ^3=1) (h : 0 < p) (e : p < 1)
    {A : ℝ} (u : 0 ≤ A) (v : ∀ s, moquetteMass p (n-k) s ≤ A)
    (w : k ≤ n) (t : ℕ) :
    moquetteSlice ζ p n k t ≤ moquetteF ζ p k k * A := by
  let b := n-k
  have y := moquette_product (moquette_conj c) (moquette_norm c) k b 0 t
  rw [Nat.add_zero,show k+b=n from Nat.add_sub_of_le w] at y
  refine le_trans (mul_le_mul_of_nonneg_left y (moquette_atom_pos h e n t).le) ?_
  rw [mul_sum]
  have z : ∑ i ∈ range (t+1), moquetteSlice ζ p k k i ≤ moquetteF ζ p k k :=
    (moquette_summable c h e k k).sum_le_tsum _ (fun i _ => moquette_slice_nonneg h e ζ k k i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right z u)
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((moquette_slice_upper c h e b 0 (t-i)).trans (v _))
    (moquette_slice_nonneg h e ζ k k i))
  have g := moquette_atom_add p k b i t (by simpa using hi)
  rw [show k+b=n from Nat.add_sub_of_le w] at g
  rw [moquetteSlice,moquetteSlice,g]
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.FixedCostTritWindow

namespace CollatzConjecture.Ceiling.FixedCostTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay ConditionalTritWindow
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

open Erdos1135.Tao
open scoped ComplexConjugate

variable {p : ℝ}

lemma bunting_nn (h : 0 < p) (e : p < 1) (n s : ℕ) :
    0 ≤ moquetteMass p n s :=
  mul_nonneg (moquette_atom_pos h e _ _).le (by positivity)

lemma bunting_words (n t : ℕ) :
    ((oatWords (n+1) t).card:ℝ) = ∑ i ∈ range t, ((oatWords n i).card:ℝ) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using oat_append n t (fun _ => 1)

lemma bunting_card (n t : ℕ) :
    ((oatWords (n+1) (t+1)).card:ℝ) = t.choose n := by
  induction n generalizing t with
  | zero =>
    rw [bunting_words]
    simp [oat_word_zero,Nat.choose_zero_right,apply_ite Finset.card]
  | succ n ih =>
    induction t with
    | zero =>
      rw [bunting_words, sum_range_one, bunting_words]
      simp
    | succ t ht =>
      rw [bunting_words, sum_range_succ,← bunting_words,ih,ht,Nat.choose_succ_succ]
      simp [add_comm]

lemma bunting_zero (h : 0 < n) (w : t < n) : moquetteMass p n t = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    cases t with
    | zero => simp [moquetteMass,bunting_words]
    | succ t => simp [moquetteMass,bunting_card,Nat.choose_eq_zero_of_lt (by omega : t<n)]

lemma bunting_ratio (h : 0 < n) (w : n ≤ t) (p : ℝ) :
    ((t:ℝ)+1-n)*moquetteMass p n (t+1) =
      (1-p)*t*moquetteMass p n t := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  have f : (j.choose i:ℝ)*(j+1) = ((j+1).choose i:ℝ)*(j+1-i:ℝ) := by
    have d := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_mul_succ_eq j i)
    push_cast [Nat.cast_sub (show i ≤ j+1 by omega)] at d
    exact d
  rw [moquetteMass,moquetteMass,bunting_card,bunting_card,moquetteAtom,moquetteAtom,
    pow_succ (1-p) (j.succ)]
  push_cast
  linear_combination - (p/(1-p))^(i.succ)*(1-p)^(j.succ)*(1-p)*f

end CollatzConjecture.Ceiling.FixedCostTritWindow

namespace CollatzConjecture.Ceiling.FixedCostTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay ConditionalTritWindow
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

open Erdos1135.Tao
open scoped ComplexConjugate

variable {p : ℝ}

lemma bunting_point (h : 0 < p) (e : p ≤ 2/3) (a : 0 < n) (w : n ≤ t) :
    (n:ℝ)*Real.sqrt n*(moquetteMass p n t - moquetteMass p n (t+1)) ≤
      6 * (moquetteMass p n (t+1) * (batikCentre p n (t+1))^2 +
           moquetteMass p n (t+1)*n) := by
  let d := batikCentre p n (t+1)
  have f : 1 ≤ (n:ℝ) := by exact_mod_cast a
  have g : (n:ℝ) ≤ t := by exact_mod_cast w
  have y : Real.sqrt n ≤ n := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
  have z : Real.sqrt n*(d+(1-p)) ≤ 2*(d^2+n) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),sq_nonneg (Real.sqrt n-d),
       mul_nonneg (Real.sqrt_nonneg (n:ℝ)) h.le, sq_nonneg d]
  have u := bunting_nn h (by linarith) n (t+1)
  have v : (1-p)*t*(moquetteMass p n t-moquetteMass p n (t+1)) =
      (d+(1-p))*moquetteMass p n (t+1) := by
    dsimp [d,batikCentre]
    push_cast
    linear_combination -(bunting_ratio a w p)
  by_cases r : moquetteMass p n t ≤ moquetteMass p n (t+1)
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr r)).trans
      (by positivity)
  have l : (n:ℝ) ≤ 3*((1-p)*t) := by nlinarith
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right l (Real.sqrt_nonneg _)) (sub_nonneg.mpr (le_of_not_ge r))) ?_
  change _ ≤ 6*(moquetteMass p n (t+1) * d^2 + _)
  linear_combination 3*Real.sqrt n*v + 3*moquetteMass p n (t+1)*z

end CollatzConjecture.Ceiling.FixedCostTritWindow

namespace CollatzConjecture.Ceiling.FixedCostTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay ConditionalTritWindow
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

open Erdos1135.Tao
open scoped ComplexConjugate

variable {p : ℝ}

theorem bunting_upper (h : 0 < p) (e : p ≤ 2/3) (a : 0 < n) (t : ℕ) :
    Real.sqrt n * moquetteMass p n t ≤ 12 := by
  have b : p < 1 := by linarith
  by_cases w : t < n
  · rw [bunting_zero a w,mul_zero]
    norm_num
  have v := le_of_not_gt w
  have g := ((batik_variance h b n).2.add
    ((moquette_mass_total h b n).mul_right (n:ℝ))).mul_left 6
  have z (r : ℕ) : (n:ℝ) * Real.sqrt n *
      (moquetteMass p n t - moquetteMass p n (t+r)) ≤ n*12 := by
    have tel : moquetteMass p n t - moquetteMass p n (t+r) =
        ∑ i ∈ Ico t (t+r), (moquetteMass p n i - moquetteMass p n (i+1)) := by
      rw [sum_sub_distrib]
      have f := sum_Ico_sub (moquetteMass p n) (show t ≤ t+r by omega)
      rw [sum_sub_distrib] at f
      linarith only [f]
    rw [tel,mul_sum]
    refine le_trans (sum_le_sum fun i hi => bunting_point h e a
      (v.trans (mem_Ico.mp hi).1)) ?_
    have y := g.summable.sum_le_tsum (Ico (t+1) (t+r+1))
      (fun i _ => by have := bunting_nn h b n i; positivity)
    rw [g.tsum_eq,← sum_Ico_add' _ t (t+r) 1] at y
    refine y.trans ?_
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) h.le]
  have r : Tendsto (fun r : ℕ => moquetteMass p n (t+r)) atTop (𝓝 0) := by
    simpa only [add_comm t] using (tendsto_add_atTop_iff_nat (f:=moquetteMass p n) t).mpr
      (moquette_mass_total h b n).summable.tendsto_atTop_zero
  have f : (n:ℝ)*Real.sqrt n*(moquetteMass p n t - 0) ≤ n*12 := le_of_tendsto
    ((tendsto_const_nhds (x:=(n:ℝ)*Real.sqrt n)).mul
      ((tendsto_const_nhds (x:=moquetteMass p n t)).sub r)) (Eventually.of_forall z)
  rw [sub_zero,mul_assoc] at f
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ))).mp f

end CollatzConjecture.Ceiling.FixedCostTritWindow

namespace CollatzConjecture.Ceiling.FixedCostTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay ConditionalTritWindow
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

open Erdos1135.Tao
open scoped ComplexConjugate

lemma bunting_weight (w : k < n) :
    Real.sqrt n / Real.sqrt (n-k:ℕ) ≤
      2 * Real.sqrt n * (Real.sqrt (n-k:ℕ) - Real.sqrt (n-(k+1):ℕ)) := by
  let a := Real.sqrt (n-k:ℕ)
  let b := Real.sqrt (n-(k+1):ℕ)
  have f : a^2 = b^2 + 1 := by
    dsimp [a,b]
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    exact_mod_cast (show n-k = n-(k+1)+1 by omega)
  have y : 0 < (n-k:ℕ) := by omega
  rw [div_le_iff₀ (by positivity)]
  have g : (1:ℝ) ≤ 2*(a-b)*a := by nlinarith [sq_nonneg (a-b)]
  refine le_trans (le_of_eq (mul_one (Real.sqrt n)).symm)
    ((mul_le_mul_of_nonneg_left g (Real.sqrt_nonneg _)).trans (le_of_eq ?_))
  dsimp [a,b]
  ring

lemma bunting_weights (v : r ≤ n) :
    ∑ i ∈ range r, Real.sqrt n / Real.sqrt (n-i:ℕ) ≤ 2 * r := by
  have t := sum_le_sum (s:=range r) fun i hi =>
    bunting_weight (lt_of_lt_of_le (mem_range.mp hi) v)
  rw [← mul_sum,sum_range_sub' (fun i => Real.sqrt (n-i:ℕ)),Nat.sub_zero] at t
  refine t.trans ?_
  have h : Real.sqrt (n-r:ℕ) ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n r)
  have g := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (n-r:ℕ))
  rw [← sq,Real.sq_sqrt (by positivity),Nat.cast_sub v] at g
  rw [Nat.cast_sub v]
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]

end CollatzConjecture.Ceiling.FixedCostTritWindow

namespace CollatzConjecture.Ceiling.FixedCostTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay ConditionalTritWindow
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

open Erdos1135.Tao
open scoped ComplexConjugate

variable {p : ℝ} {ζ : ℂ}

lemma bunting_early (c : ζ^3=1) (a : ζ ≠ 1) (h : 1/2 ≤ p) (e : p ≤ 21/40)
    (b : 0 < m) (l : m^6 ≤ k) (v : k < n) (t : ℕ) :
    Real.sqrt n * moquetteSlice ζ p n k t ≤
      120000000000000/(m:ℝ)^7 * (Real.sqrt n / Real.sqrt (n-k:ℕ)) := by
  have g : 0 < n-k := by omega
  have u : ∀ s, moquetteMass p (n-k) s ≤ 12 / Real.sqrt (n-k:ℕ) := by
    intro s
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact bunting_upper (by linarith) (by linarith) g s
  refine (mul_le_mul_of_nonneg_left (bunting_slice c (by linarith) (by linarith)
    (by positivity) u v.le t) (Real.sqrt_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (cady_decay c a h e b l le_rfl) (by positivity : 0 ≤ 12 / Real.sqrt (n-k:ℕ)))
    (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  ring

lemma bunting_shell (c : ζ^3=1) (a : ζ ≠ 1) (h : 1/2 ≤ p) (e : p ≤ 21/40)
    (b : 0 < m) (l : r ≤ (2*m)^6) (v : r ≤ n) (t : ℕ) :
    ∑ i ∈ Ico (m^6) r, Real.sqrt n * moquetteSlice ζ p n i t ≤
      15360000000000000/m := by
  have g := sum_le_sum (s:=Ico (m^6) r) (fun i z =>
    bunting_early c a h e b (mem_Ico.mp z).1 (lt_of_lt_of_le (mem_Ico.mp z).2 v) t)
  rw [← mul_sum (a:=120000000000000/(m:ℝ)^7)] at g
  refine g.trans ?_
  have f : ∑ i ∈ Ico (m^6) r, Real.sqrt n / Real.sqrt (n-i:ℕ) ≤ 2*r :=
    (sum_le_sum_of_subset_of_nonneg
      (fun i z => mem_range.mpr (mem_Ico.mp z).2) (fun _ _ _ => by positivity)).trans
        (bunting_weights v)
  have w : (r:ℝ) ≤ (2*m:ℝ)^6 := by exact_mod_cast l
  exact (mul_le_mul_of_nonneg_left (f.trans (mul_le_mul_of_nonneg_left w (by norm_num)))
    (by positivity : 0 ≤ 120000000000000/(m:ℝ)^7)).trans
      (le_of_eq (by field_simp; ring))

end CollatzConjecture.Ceiling.FixedCostTritWindow

namespace CollatzConjecture.Ceiling.FixedCostTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay ConditionalTritWindow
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

open Erdos1135.Tao
open scoped ComplexConjugate
variable {p : ℝ} {ζ : ℂ}

lemma bunting_low (c : ζ^3=1) (a : ζ ≠ 1) (h : 1/2 ≤ p) (e : p ≤ 21/40)
    (b : 0 < m) (n t : ℕ) :
    ∑ i ∈ Ico (m^6) n, Real.sqrt n * moquetteSlice ζ p n i t ≤ 30720000000000000/m := by
  suffices ∀ (l m : ℕ), 0 < m → n-m^6=l →
      ∑ i ∈ Ico (m^6) n, Real.sqrt n * moquetteSlice ζ p n i t ≤ 30720000000000000/m from
    this _ _ b rfl
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro M w f
    rcases le_total n ((2*M)^6) with v|v
    · exact (bunting_shell c a h e w v le_rfl t).trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    have y : M^6 < (2*M)^6 :=
      Nat.pow_lt_pow_left (by omega) (by decide)
    have g := ih (n-(2*M)^6) (by omega) (2*M) (by omega) rfl
    rw [← sum_Ico_consecutive _ y.le v]
    refine (add_le_add (bunting_shell c a h e w le_rfl v t) g).trans ?_
    push_cast
    exact le_of_eq (by field_simp; ring)


/-- Local L¹ error multiplied by the mass of its exact total, on the
central-limit scale. No condition on the position of the total. -/
theorem bunting_scaled (c : ζ^3=1) (a : ζ ≠ 1) (h : 1/2 ≤ p) (e : p ≤ 21/40)
    (b : 0 < m) (n t : ℕ) :
    Real.sqrt n * moquetteMass p n t *
      (cadyL1 (oatWords n t) (m^6) (n-m^6) / (oatWords n t).card)^2 ≤
        245760000000000000/m := by
  by_cases u : (oatWords n t).card = 0
  · rw [u,Nat.cast_zero,div_zero]
    simpa using (by positivity : 0 ≤ (245760000000000000:ℝ)/m)
  have f : 0 < ((oatWords n t).card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero u
  have g := cady_finite c a n (m^6) t (n-m^6)
  have w := bunting_low c a h e b n t
  rw [sum_Ico_eq_sum_range] at w
  simp only [moquetteSlice,← mul_sum] at w
  have z := moquette_atom_pos (by linarith : 0 < p) (by linarith) n t
  rw [div_pow,moquetteMass]
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right g (by positivity : 0 ≤ ((oatWords n t).card:ℝ)^2))
      (by positivity : 0 ≤ Real.sqrt n * (moquetteAtom p n t * (oatWords n t).card))).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 8)).trans
    (le_of_eq (by ring)))
  field_simp

end CollatzConjecture.Ceiling.FixedCostTritWindow

namespace CollatzConjecture.Ceiling.FixedCostTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay ConditionalTritWindow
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

open Erdos1135.Tao
open scoped ComplexConjugate

variable {p : ℝ}

lemma bunting_mode (h : 1/2 ≤ p) (e : p ≤ 2/3) (a : 0 < n)
    (v : p*t=n) (s : ℕ) :
    moquetteMass p n s ≤ 3*moquetteMass p n t := by
  have g : 0 < p := by linarith
  have f : p < 1 := by linarith
  have u := bunting_nn g f n
  have z : n ≤ t := by
    exact_mod_cast (show (n:ℝ) ≤ t by nlinarith [Nat.cast_nonneg (α:=ℝ) t])
  have b : moquetteMass p n t ≤ 3*moquetteMass p n t := by linarith [u t]
  rcases le_total t s with w|w
  · induction s, w using Nat.le_induction with
    | base => exact b
    | succ i w ih =>
      have l := z.trans w
      have q : (n:ℝ) ≤ i := by exact_mod_cast l
      have y : (n:ℝ) ≤ p*i := v ▸ (mul_le_mul_of_nonneg_left
        (by exact_mod_cast w : (t:ℝ) ≤ i) g.le)
      refine le_trans ?_ ih
      apply (mul_le_mul_iff_right₀ (by linarith : 0 < (i:ℝ)+1-n)).mp
      rw [bunting_ratio a l]
      exact mul_le_mul_of_nonneg_right (by linarith) (u i)
  · induction w using Nat.decreasingInduction with
    | self => exact b
    | of_succ i w ih =>
      by_cases l : i < n
      · rw [bunting_zero a l]
        exact (u t).trans b
      have r : n ≤ i := le_of_not_gt l
      have q : (n:ℝ) ≤ i := by exact_mod_cast r
      have d : 0 < (1-p)*i := by have : 0 < i := by omega
                                 have : 0 < 1-p := by linarith
                                 positivity
      by_cases j : i+1=t
      · rw [←j]
        apply (mul_le_mul_iff_right₀ d).mp
        rw [← bunting_ratio a r]
        have k : (i:ℝ)+1-n ≤ 3*((1-p)*i) := by
          have y : 1 ≤ (n:ℝ) := by exact_mod_cast a
          nlinarith
        nlinarith only [mul_le_mul_of_nonneg_right k (u (i+1))]
      have y : p*i+1 ≤ n := by
        have m : (i:ℝ)+2 ≤ t := by exact_mod_cast (show i+2 ≤ t by omega)
        nlinarith
      refine le_trans ?_ ih
      apply (mul_le_mul_iff_right₀ d).mp
      rw [← bunting_ratio a r]
      exact mul_le_mul_of_nonneg_right (by linarith) (u _)

end CollatzConjecture.Ceiling.FixedCostTritWindow

namespace CollatzConjecture.Ceiling.FixedCostTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay ConditionalTritWindow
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

open Erdos1135.Tao
open scoped ComplexConjugate

variable {p : ℝ}

lemma bunting_off (h : 1/2 ≤ p) (v : p*t=n) (w : 4*Real.sqrt n ≤ M)
    (u : s ∉ Icc (t-M) (t+M)) : 4*(n:ℝ) ≤ batikCentre p n s ^ 2 := by
  have g : 4*(n:ℝ) = (2*Real.sqrt n)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  rw [g,batikCentre]
  simp only [mem_Icc,not_and_or,not_le] at u
  rcases u with u|u
  · have f : (s:ℝ)+M ≤ t := by exact_mod_cast (show s+M ≤ t by omega)
    have y : 2*Real.sqrt n ≤ (n:ℝ)-p*s := by
      nlinarith [Real.sqrt_nonneg (n:ℝ)]
    rw [← neg_sub,neg_sq]
    exact pow_le_pow_left₀ (by positivity) y _
  · have f : (t:ℝ)+M ≤ s := by exact_mod_cast u.le
    have y : 2*Real.sqrt n ≤ p*s-n := by nlinarith [Real.sqrt_nonneg (n:ℝ)]
    exact pow_le_pow_left₀ (by positivity) y _

theorem bunting_lower (h : 1/2 ≤ p) (e : p ≤ 2/3) (a : 0 < n)
    (v : p*t=n) :
    1 ≤ 44*Real.sqrt n*moquetteMass p n t := by
  have g : 0 < p := by linarith
  have f : p < 1 := by linarith
  have y := bunting_nn g f n
  let M := ⌈4*Real.sqrt n⌉₊
  let A := Icc (t-M) (t+M)
  let F (i : ℕ) := if i ∈ A then 12*(n:ℝ)*moquetteMass p n t else 0
  have d : HasSum F (∑ i ∈ A, F i) :=
    hasSum_sum_of_ne_finset_zero (fun i hi => ite_eq_right hi)
  have z := (batik_variance g f n).2.add d
  have b := (moquette_mass_total g f n).mul_left (4*(n:ℝ))
  have o : 4*(n:ℝ)*1 ≤ n*(1-p)+∑ i ∈ A, F i := by
    rw [← b.tsum_eq,← z.tsum_eq]
    refine b.summable.tsum_le_tsum ?_ z.summable
    intro i
    change 4*(n:ℝ)*moquetteMass p n i ≤ moquetteMass p n i*(batikCentre p n i)^2 + F i
    dsimp only [F]
    split
    · have l := mul_le_mul_of_nonneg_left (bunting_mode h e a v i)
        (by positivity : 0 ≤ 4*(n:ℝ))
      linarith [mul_nonneg (y i) (sq_nonneg (batikCentre p n i))]
    · rename_i r
      rw [add_zero,mul_comm (moquetteMass _ _ _)]
      exact mul_le_mul_of_nonneg_right (bunting_off h v (Nat.le_ceil _) r) (y i)
  have r : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast a)
  have l : (A.card:ℝ) ≤ 11*Real.sqrt n := by
    have q : A.card ≤ 2*M+1 := by dsimp [A]; rw [Nat.card_Icc]; omega
    refine le_trans (Nat.cast_le.mpr q) ?_
    push_cast
    have u : (M:ℝ) < 4*Real.sqrt n+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have x := mul_le_mul_of_nonneg_right l (show 0 ≤ 12*(n:ℝ)*moquetteMass p n t from
    mul_nonneg (by positivity) (y t))
  have k : ∑ i ∈ A, F i = A.card*(12*(n:ℝ)*moquetteMass p n t) := by
    dsimp only [F]
    rw [sum_ite_of_true (fun i hi => hi),sum_const,nsmul_eq_mul]
  rw [k] at o
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ))).mp
  linarith only [o,x,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) g.le]

end CollatzConjecture.Ceiling.FixedCostTritWindow

namespace CollatzConjecture.Ceiling.FixedCostTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay ConditionalTritWindow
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

open Erdos1135.Tao
open scoped ComplexConjugate

variable {p : ℝ} {ζ : ℂ}

/-- Uniform compositions of t into n positive parts. The conclusion
depends only on those two integers and the lower digit cutoff. -/
theorem bunting_fixed (c : ζ^3=1) (a : ζ ≠ 1) (h : 1/2 ≤ p) (e : p ≤ 21/40)
    (b : 0 < m) (q : 0 < n) (v : p*t=n) :
    (m:ℝ)*(cadyL1 (oatWords n t) (m^6) (n-m^6)/(oatWords n t).card)^2 ≤
      10813440000000000000 := by
  let d := cadyL1 (oatWords n t) (m^6) (n-m^6)/(oatWords n t).card
  have g : Real.sqrt n * moquetteMass p n t * d^2 ≤
      245760000000000000/m := bunting_scaled c a h e b n t
  have u := mul_le_mul_of_nonneg_right
    (bunting_lower h (by linarith) q v) (sq_nonneg d)
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  change d^2 ≤ _
  refine le_trans (le_of_eq (one_mul (d^2)).symm) (u.trans ?_)
  rw [mul_assoc (44:ℝ),mul_assoc (44:ℝ)]
  exact (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 44)).trans (le_of_eq (by ring))

end CollatzConjecture.Ceiling.FixedCostTritWindow
