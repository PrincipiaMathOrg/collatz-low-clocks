import Collatz.Community.Ledger.ConditionalTritProduct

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
# A uniform entropy budget for the conditional one-trit product

This is the counting and moment estimate for the iteration in
n-8009d3af61. The full binary cost is retained. The nontrivial
complex cube root can be chosen either way.

* batik_finite bounds the accumulated bias on one cost slice by
  telescoping over the finite partition by lower trits. Group sizes
  at the final level are bounded using distinct integer quotients.
* batik_half_moment bounds the expected square root of the real
  offset by 20 even when its mean need not be bounded.
* batik_variance, batik_debt and batik_clock_entropy control the
  cost of recording the exact total and a small bit shortage.
* batik_budget and batik_biased apply to the first L digits when
  5L <= 6n and 1/2 <= p <= 21/40. The coefficient batikD is the bit
  entropy deficit divided by p in natural logarithms. It is zero at
  fairness and at most 1/400 throughout. This gives the budget for
  a digit selection. Iteration is a separate step.
-/

namespace CollatzConjecture.Ceiling.ConditionalTritBudget
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct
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

/-- A lower bound for relative entropy, with natural logs.
Both the reference and the observed mass are allowed to be unnormalized. -/
lemma batik_scalar {x m : ℝ} (p : 0 ≤ x) (q : x ≤ m) (h : 0 < m) :
    3*(x-m/3)^2 ≤ 4*m*(x*Real.log (3*x/m)-x+m/3) := by
  rcases p.eq_or_lt with z|u
  · rw [← z]
    nlinarith
  by_cases v : m ≤ 3*x
  · have a := Real.le_log_one_add_of_nonneg
      (show 0 ≤ 3*x/m - 1 by rw [sub_nonneg,le_div_iff₀ h]; linarith)
    rw [add_sub_cancel] at a
    have e : 2*(3*x/m-1)/(3*x/m-1+2) = 2*(3*x-m)/(3*x+m) := by
      have g : 0 < 3*x/m - 1 + 2 := by
        have : 0 < 3*x/m := by positivity
        linarith
      field_simp
      ring
    rw [e] at a
    have b := mul_le_mul_of_nonneg_left a p
    have g : 0 < 3*x+m := by positivity
    have r : 3*(x-m/3)^2 ≤ 4*m*(x*(2*(3*x-m)/(3*x+m))-x+m/3) := by
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr q) (sq_nonneg (3*x-m))]
    exact r.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  let y := (x+m/3)/2
  have yh : 0 < y := by unfold y; positivity
  have a := Real.one_sub_inv_le_log_of_pos (show 0 < x/y by positivity)
  have b := Real.one_sub_inv_le_log_of_pos (show 0 < 3*y/m by positivity)
  have g : 1 - (x/y)⁻¹ + (1 - (3*y/m)⁻¹) ≤ Real.log (3*x/m) := by
    refine le_trans (add_le_add a b) (le_of_eq ?_)
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have d : 3*(x-m/3)^2 ≤ 4*m*(x*(1-(x/y)⁻¹+(1-(3*y/m)⁻¹))-x+m/3) := by
    rw [inv_div,inv_div]
    unfold y
    have s : 0 < 3*x+m := by positivity
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ m-3*x by linarith) (sq_nonneg (3*x-m))]
  exact d.trans (mul_le_mul_of_nonneg_left
    (by linarith [mul_le_mul_of_nonneg_left g p]) (by positivity))

end CollatzConjecture.Ceiling.ConditionalTritBudget

namespace CollatzConjecture.Ceiling.ConditionalTritBudget
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct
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

variable {ζ : ℂ}

/-- For a nontrivial character, the squared modulus is the quadratic
discrepancy of the three counts in the row. -/
lemma batik_norm (c : ζ^3=1) (e : ζ ≠ 1) (x y z : ℝ) :
    2 * Complex.normSq ((x:ℂ)+y*ζ+z*ζ^2) =
      3 * ((x-(x+y+z)/3)^2 + (y-(x+y+z)/3)^2 + (z-(x+y+z)/3)^2) := by
  have t : 1+ζ+ζ^2 = 0 := by
    apply (mul_eq_zero.mp (show (ζ-1)*(1+ζ+ζ^2)=0 by
      rw [show (ζ-1)*(1+ζ+ζ^2)=ζ^3-1 by ring,c,sub_self])).resolve_left
    exact sub_ne_zero.mpr e
  have w := congrArg Complex.re t
  rw [moquette_conj c,Complex.add_re,Complex.add_re,Complex.conj_re,
    Complex.one_re,Complex.zero_re] at w
  have b : ζ.re= -1/2 := by linarith
  have v : ζ^2= -(1+ζ) := eq_neg_of_add_eq_zero_left
    (by rw [add_comm]; exact t)
  have f : (x:ℂ)+y*ζ+z*ζ^2 = ((x-z:ℝ):ℂ) + ((y-z:ℝ):ℂ)*ζ := by
    rw [v,Complex.ofReal_sub,Complex.ofReal_sub]
    ring
  rw [f,Complex.normSq_add,Complex.normSq_mul,moquette_norm c,
      Complex.normSq_ofReal,Complex.normSq_ofReal]
  simp only [Complex.mul_re,Complex.conj_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,b]
  ring

lemma batik_log (c : ζ^3=1) (e : ζ ≠ 1)
    {x y z m : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (r : 0 ≤ z)
    (s : x+y+z=m) :
    Complex.normSq ((x:ℂ)+y*ζ+z*ζ^2)/m ≤
      2*(x*Real.log (3*x/m)+y*Real.log (3*y/m)+z*Real.log (3*z/m)) := by
  have u : 0 ≤ m := by linarith
  rcases u.eq_or_lt with g|g
  · have a : x=0 := by linarith
    have b : y=0 := by linarith
    have d : z=0 := by linarith
    simp [a,b,d]
  have h := batik_norm c e x y z
  rw [s] at h
  rw [div_le_iff₀ g]
  have a := batik_scalar p (by linarith) g
  have b := batik_scalar q (by linarith) g
  have d := batik_scalar r (by linarith) g
  nlinarith only [h,a,b,d,congrArg (fun t => m*t) s]

end CollatzConjecture.Ceiling.ConditionalTritBudget

namespace CollatzConjecture.Ceiling.ConditionalTritBudget
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct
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

variable {ι : Type} {ζ : ℂ}

def batikPart (s : Finset ι) (f : ι → ℕ) (d : ℕ) := s.filter (fun x => f x%3=d)

lemma batik_part_sum {M : Type} [AddCommMonoid M] (s : Finset ι) (f : ι → ℕ)
    (w : ι → M) :
    ∑ i ∈ s, w i = (∑ i ∈ batikPart s f 0, w i) +
      (∑ i ∈ batikPart s f 1, w i) + ∑ i ∈ batikPart s f 2, w i := by
  have b : ∀ i ∈ s, f i%3 ∈ range 3 :=
    fun i _ => mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [← sum_fiberwise_of_maps_to b]
  simp only [sum_range_succ,sum_range_zero,zero_add,batikPart]

lemma batik_part_card (s : Finset ι) (f : ι → ℕ) :
    ((batikPart s f 0).card:ℝ) + (batikPart s f 1).card + (batikPart s f 2).card =
      s.card := by
  have h := batik_part_sum s f (fun _ => (1:ℝ))
  simpa only [sum_const,nsmul_eq_mul,mul_one] using h.symm

lemma batik_power (c : ζ^3=1) (s : Finset ι) (f : ι → ℕ) (d : ℕ) :
    ∑ i ∈ batikPart s f d, ζ^f i = (batikPart s f d).card * ζ^d := by
  have h (i : ι) (hi : i ∈ batikPart s f d) : ζ^f i=ζ^d := by
    have e : f i%3=d := (mem_filter.mp hi).2
    have w := Nat.mod_add_div (f i) 3
    rw [e] at w
    conv_lhs => rhs; rw [← w]
    rw [pow_add,pow_mul,c,one_pow,mul_one]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul]

lemma batik_row_log (s : Finset ι) (f : ι → ℕ) (d : ℕ) :
    ∑ i ∈ batikPart s f d, Real.log (3*((batikPart s f (f i%3)).card:ℝ)/s.card) =
      (batikPart s f d).card * Real.log (3*((batikPart s f d).card:ℝ)/s.card) := by
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem batik_row (c : ζ^3=1) (e : ζ ≠ 1) (s : Finset ι) (f : ι → ℕ) :
    moquetteRow s (fun i => ζ^f i) ≤
      2 * ∑ i ∈ s, Real.log (3*((batikPart s f (f i%3)).card:ℝ)/s.card) := by
  rw [moquetteRow,batik_part_sum s f (fun i => ζ^f i),batik_power c,
    batik_power c,batik_power c,pow_zero,pow_one,mul_one,
    batik_part_sum s f,batik_row_log,batik_row_log,batik_row_log]
  exact batik_log c e (by positivity) (by positivity) (by positivity) (batik_part_card s f)

end CollatzConjecture.Ceiling.ConditionalTritBudget

namespace CollatzConjecture.Ceiling.ConditionalTritBudget
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct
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

variable {ζ : ℂ}

def batikCell (s : Finset (List ℕ+)) (k : ℕ) (u : List ℕ+) :=
  s.filter (fun v => moquetteNum v%3^k = moquetteNum u%3^k)

lemma batik_inner {s : Finset (List ℕ+)} {w : List ℕ+} (hw : w ∈ s) (k : ℕ) :
    0 < (batikCell s k w).card :=
  card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩

lemma batik_split_iff (a b k : ℕ) :
    a%3^(k+1) = b%3^(k+1) ↔ a%3^k=b%3^k ∧ a/3^k%3=b/3^k%3 := by
  rw [pow_succ]
  constructor
  · intro h
    exact ⟨by rw [← Nat.mod_mul_right_mod a (3^k) 3,h,Nat.mod_mul_right_mod],
      by rw [← Nat.mod_mul_right_div_self a (3^k) 3,h,Nat.mod_mul_right_div_self]⟩
  · rintro ⟨u,v⟩
    rw [Nat.mod_mul,u,v,← Nat.mod_mul]

lemma batik_next (s : Finset (List ℕ+)) (k : ℕ) (w : List ℕ+) :
    batikPart (batikCell s k w) (fun u => moquetteNum u/3^k)
      (moquetteNum w/3^k%3) = batikCell s (k+1) w := by
  ext u
  simp only [batikPart,batikCell,mem_filter,batik_split_iff,and_assoc]

noncomputable def batikInc (s : Finset (List ℕ+)) (k : ℕ) (w : List ℕ+) : ℝ :=
  Real.log (3*((batikCell s (k+1) w).card:ℝ)/(batikCell s k w).card)

lemma batik_inc (c : ζ^3=1) (e : ζ ≠ 1) (n k t : ℕ) :
    moquetteEnergy ζ n k t ≤ 2 * ∑ w ∈ oatWords n t, batikInc (oatWords n t) k w := by
  have b : ∀ w ∈ oatWords n t, moquetteNum w % 3^k ∈ range (3^k) :=
    fun w _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  rw [← sum_fiberwise_of_maps_to b,moquetteEnergy,mul_sum]
  refine sum_le_sum fun r _ =>
    le_trans (batik_row c e _ (fun w => moquetteNum w/3^k)) (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun w hw => ?_
  have h := (mem_filter.mp hw).2
  have u : batikCell (oatWords n t) k w =
      (oatWords n t).filter fun v => moquetteNum v % 3^k = r := by
    unfold batikCell
    rw [h]
  rw [batikInc,← u,batik_next]

theorem batik_telescoping (c : ζ^3=1) (e : ζ ≠ 1) (n t L : ℕ) :
    ∑ k ∈ range L, moquetteEnergy ζ n k t ≤ 2 *
      ∑ w ∈ oatWords n t, (L*Real.log 3 +
        Real.log ((batikCell (oatWords n t) L w).card) - Real.log ((oatWords n t).card)) := by
  let s := oatWords n t
  refine le_trans (sum_le_sum (fun k _ => batik_inc c e n k t)) (le_of_eq ?_)
  rw [← mul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun w hw => ?_
  have hp (k : ℕ) : 0 < ((batikCell s k w).card:ℝ) := by
    exact_mod_cast batik_inner (s:=s) hw k
  let V := fun i : ℕ => (i:ℝ)*Real.log 3+Real.log ((batikCell s i w).card)
  have st : batikCell s 0 w=s := by simp [batikCell,Nat.mod_one]
  have h (i : ℕ) : batikInc s i w = V (i+1)-V i := by
    dsimp only [V,batikInc]
    rw [Real.log_div (mul_pos (by norm_num) (hp _)).ne' (hp _).ne',
        Real.log_mul (by norm_num) (hp _).ne',Nat.cast_add,Nat.cast_one]
    ring
  change (∑ i ∈ range L, batikInc s i w) = _
  simp_rw [h]
  rw [sum_range_sub]
  dsimp only [V]
  rw [st,Nat.cast_zero,zero_mul,zero_add]

end CollatzConjecture.Ceiling.ConditionalTritBudget

namespace CollatzConjecture.Ceiling.ConditionalTritBudget
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct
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

/-- The extra integer part after fixing the low L trits separates
the words of a fixed total in this fiber. -/
lemma batik_inj {s : Finset (List ℕ+)} (b : s ⊆ oatWords n t)
    (q : ∀ w ∈ s, moquetteNum w % 3^L = i) :
    Set.InjOn (fun w => moquetteNum w / 3^L) ↑s := by
  intro u hu v hv g
  obtain ⟨ul,ut⟩ := oat_mem.mp (b hu)
  obtain ⟨vl,vt⟩ := oat_mem.mp (b hv)
  apply List.reverse_injective
  apply taoOffsetNum_injective_of_length_weight
  · rw [List.length_reverse,List.length_reverse,ul,vl]
  · rw [taoTupleWeight_reverse,taoTupleWeight_reverse,ut,vt]
  change moquetteNum u = moquetteNum v
  have a := Nat.mod_add_div (moquetteNum u) (3^L)
  have d := Nat.mod_add_div (moquetteNum v) (3^L)
  rw [q u hu,show moquetteNum u / 3^L=moquetteNum v / 3^L from g] at a
  rw [q v hv] at d
  exact a.symm.trans d

theorem batik_half {s : Finset (List ℕ+)} (b : s ⊆ oatWords n t)
    (q : ∀ w ∈ s, moquetteNum w % 3^L = i) :
    s.card ≤ 2*(s.filter (fun w => s.card ≤ 2*(1+moquetteNum w/3^L))).card := by
  let P := fun w => s.card ≤ 2*(1+moquetteNum w/3^L)
  have h : (s.filter fun w => ¬ P w).card ≤ (range (s.card/2)).card := by
    refine card_le_card_of_injOn (fun w => moquetteNum w / 3^L) ?_
      ((batik_inj b q).mono (by exact_mod_cast filter_subset _ _))
    intro w hw
    have d := (mem_filter.mp hw).2
    exact mem_range.mpr (by unfold P at d; dsimp only; omega)
  rw [card_range] at h
  have f := card_filter_add_card_filter_not (s:=s) P
  change s.card ≤ 2*(s.filter P).card
  omega

noncomputable def batikY (w : List ℕ+) : ℝ :=
  (moquetteNum w:ℝ) / 2^taoTupleWeight w

lemma batik_pos (w : List ℕ+) : 0 ≤ batikY w := by
  unfold batikY
  positivity

lemma batik_good {w : List ℕ+} (e : taoTupleWeight w=t)
    (u : m ≤ 2*(1+moquetteNum w/3^L)) :
    (m:ℝ) ≤ 2*max 1 ((2:ℝ)^t/3^L)*(1+batikY w) := by
  have b : (m:ℝ) ≤ 2*(1+↑(moquetteNum w/3^L)) := by exact_mod_cast u
  have d : (moquetteNum w:ℝ)/3^L = (2^t/3^L)*batikY w := by
    rw [batikY,e]
    field_simp
  have g : (↑(moquetteNum w/3^L):ℝ) ≤ (moquetteNum w:ℝ)/3^L := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      (Nat.cast_div_le (α:=ℝ) (m:=moquetteNum w) (n:=3^L))
  rw [d] at g
  have h := le_max_right (1:ℝ) (2^t/3^L)
  linarith only [b,g,le_max_left (1:ℝ) (2^t/3^L),mul_le_mul_of_nonneg_right h (batik_pos w)]

end CollatzConjecture.Ceiling.ConditionalTritBudget

namespace CollatzConjecture.Ceiling.ConditionalTritBudget
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct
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

/-- Positive part of the bit shortage at precision L. -/
noncomputable def batikDebt (t L : ℕ) :=
  max 0 ((L:ℝ)*Real.log 3-t*Real.log 2)

noncomputable def batikCost (t L : ℕ) :=
  Real.log 2 + t*Real.log 2 - L*Real.log 3 + batikDebt t L

lemma batik_scale (t L : ℕ) :
    Real.log (2*max 1 ((2:ℝ)^t/3^L)) = batikCost t L := by
  let z := (2:ℝ)^t/3^L
  have p : 0 < z := by unfold z; positivity
  have e : Real.log z = t*Real.log 2-L*Real.log 3 := by
    unfold z
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  rw [batikCost,batikDebt,Real.log_mul (by norm_num)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne']
  rcases le_total z 1 with q|q
  · have u := Real.log_le_log p q
    rw [max_eq_left q,Real.log_one,max_eq_right (by rw [Real.log_one] at u; linarith)]
    linarith
  · have u := Real.log_nonneg q
    rw [max_eq_right q,max_eq_left (by linarith)]
    linarith

lemma batik_sqrt_log {z : ℝ} (p : 0 ≤ z) :
    Real.log (1+z) ≤ 2*Real.sqrt z := by
  have b := Real.sqrt_nonneg z
  have c := Real.sq_sqrt p
  have a : 1+z ≤ (1+Real.sqrt z)^2 := by nlinarith
  have d := Real.log_le_log (by positivity) a
  rw [Real.log_pow] at d
  have h := Real.log_le_sub_one_of_pos (show 0 < 1+Real.sqrt z by positivity)
  norm_num at d
  linarith

lemma batik_good_log {w : List ℕ+} (e : taoTupleWeight w=t)
    (u : m ≤ 2*(1+moquetteNum w/3^L)) (v : 0 < m) :
    Real.log m - batikCost t L ≤ 2*Real.sqrt (batikY w) := by
  have p := batik_pos w
  have h := Real.log_le_log (by exact_mod_cast v) (batik_good e u)
  rw [Real.log_mul (by positivity) (by positivity),batik_scale] at h
  linarith only [h,batik_sqrt_log p]

/-- At least half the starts have quotient high enough to pay for
the excess of the logarithm of the full row count. -/
lemma batik_strip {s : Finset (List ℕ+)} (b : s ⊆ oatWords n t)
    (q : ∀ w ∈ s, moquetteNum w % 3^L = i) :
    s.card * (Real.log s.card - batikCost t L) ≤
      4 * ∑ w ∈ s, Real.sqrt (batikY w) := by
  let g := s.filter (fun w => s.card ≤ 2*(1+moquetteNum w/3^L))
  have h : (s.card:ℝ) ≤ 2*g.card := by exact_mod_cast batik_half b q
  rcases le_total (Real.log s.card-batikCost t L) 0 with u|u
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) u).trans (by positivity)
  have f : ∑ _w ∈ g, (Real.log s.card-batikCost t L) ≤
      ∑ w ∈ g, 2 * Real.sqrt (batikY w) := by
    refine sum_le_sum fun w hw => ?_
    have a := (mem_filter.mp hw).1
    exact batik_good_log (oat_mem.mp (b a)).2 (mem_filter.mp hw).2 (card_pos.mpr ⟨w,a⟩)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at f
  have d : ∑ w ∈ g, Real.sqrt (batikY w) ≤ ∑ w ∈ s, Real.sqrt (batikY w) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Real.sqrt_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right h u,d,f]

end CollatzConjecture.Ceiling.ConditionalTritBudget

namespace CollatzConjecture.Ceiling.ConditionalTritBudget
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct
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

noncomputable def batikSum (n t : ℕ) :=
  ∑ w ∈ oatWords n t, Real.sqrt (batikY w)

lemma batik_total (n t L : ℕ) :
    (∑ w ∈ oatWords n t, Real.log (batikCell (oatWords n t) L w).card)
      - (oatWords n t).card * batikCost t L ≤ 4 * batikSum n t := by
  let s := oatWords n t
  have b : ∀ w ∈ s, moquetteNum w % 3^L ∈ range (3^L) :=
    fun w _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  rw [batikSum,← nsmul_eq_mul,← sum_const,← sum_sub_distrib,
      ← sum_fiberwise_of_maps_to b,← sum_fiberwise_of_maps_to b
        (fun w => Real.sqrt (batikY w)),mul_sum]
  refine sum_le_sum fun r _ => ?_
  let V := s.filter (fun w => moquetteNum w%3^L=r)
  have f : ∀ w ∈ V, moquetteNum w%3^L=r := fun _ h => (mem_filter.mp h).2
  have e : ∑ w ∈ V, (Real.log (batikCell s L w).card - batikCost t L) =
      ∑ _w ∈ V, (Real.log V.card - batikCost t L) := by
    refine sum_congr rfl fun w hw => ?_
    have l : batikCell s L w=V := by unfold batikCell; rw [f w hw]
    rw [l]
  rw [e,sum_const,nsmul_eq_mul]
  exact batik_strip (n:=n) (filter_subset _ _) f

/-- Finite entropy budget on the actual words, with arbitrary L.
There is no sum over binary totals in this statement. -/
theorem batik_finite {ζ : ℂ} (c : ζ^3=1) (e : ζ ≠ 1) (n t L : ℕ) :
    ∑ k ∈ range L, moquetteEnergy ζ n k t ≤
      2 * ((oatWords n t).card * (Real.log 2 + t*Real.log 2 + batikDebt t L -
            Real.log (oatWords n t).card) + 4*batikSum n t) := by
  refine le_trans (batik_telescoping c e n t L) ?_
  have h := batik_total n t L
  rw [batikCost] at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  linarith only [h]

end CollatzConjecture.Ceiling.ConditionalTritBudget

namespace CollatzConjecture.Ceiling.ConditionalTritBudget
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct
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

lemma batik_sqrt_pow (t : ℕ) :
    Real.sqrt (2^t) = (Real.sqrt 2)^t := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ,pow_succ,Real.sqrt_mul (by positivity),ih]

lemma batik_cons (a : ℕ+) (w : List ℕ+) :
    batikY (a::w) = (1+3*batikY w)/2^(a:ℕ) := by
  rw [batikY,moquetteNum,taoOffsetNum_reverse_cons,taoTupleWeight_cons,
    batikY,moquetteNum,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_ofNat,pow_add]
  field_simp

lemma batik_cons_bound (a : ℕ+) (w : List ℕ+) :
    Real.sqrt (batikY (a::w)) ≤
      (1+Real.sqrt 3*Real.sqrt (batikY w))/(Real.sqrt 2)^(a:ℕ) := by
  have p := batik_pos w
  rw [batik_cons,Real.sqrt_div (by positivity),batik_sqrt_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Real.sqrt_le_left (by positivity)]
  have c := Real.sq_sqrt p
  have g : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [add_sq,mul_pow,g,c]
  linarith [mul_nonneg (Real.sqrt_nonneg 3) (Real.sqrt_nonneg (batikY w))]

lemma batik_one_zero (p : ℝ) : moquetteMass p 1 0 = 0 := by
  have b : oatWords 1 0 = ∅ := by
    ext w
    simp only [oat_mem,List.length_eq_one_iff,notMem_empty,iff_false]
    rintro ⟨⟨a,rfl⟩,hp⟩
    simp only [taoTupleWeight_cons,taoTupleWeight_nil,add_zero] at hp
    exact a.pos.ne' hp
  simp [moquetteMass,b]

lemma batik_one_word (t : ℕ) (g : List ℕ+ → ℝ) :
    ∑ w ∈ oatWords 1 (t+1), g w = g [oatGap (t+1) 0] := by
  refine sum_eq_single_of_mem [oatGap (t+1) 0] ?_ ?_
  · rw [oat_mem,taoTupleWeight_cons,taoTupleWeight_nil,oat_gap (by omega)]
    exact ⟨rfl,by omega⟩
  · intro w hw h
    obtain ⟨l,u⟩ := oat_mem.mp hw
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp l
    rw [taoTupleWeight_cons,taoTupleWeight_nil,add_zero] at u
    have d : a=oatGap (t+1) 0 := by
      apply Subtype.ext
      change (a:ℕ)=(oatGap (t+1) 0:ℕ)
      rw [oat_gap (by omega),u,Nat.sub_zero]
    exact (h (by rw [d])).elim

lemma batik_mass_one (t : ℕ) (p : ℝ) :
    moquetteMass p 1 (t+1) = moquetteAtom p 1 (t+1) := by
  have a := batik_one_word t (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at a
  rw [moquetteMass,a,mul_one]

lemma batik_geom (h : 0 < p) (e : p < 1) (t : ℕ) :
    moquetteMass p 1 (t+1) = p*(1-p)^t := by
  rw [batik_mass_one,moquetteAtom,pow_one,pow_succ]
  have z : 0 < 1-p := by linarith
  field_simp

end CollatzConjecture.Ceiling.ConditionalTritBudget

namespace CollatzConjecture.Ceiling.ConditionalTritBudget
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct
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

noncomputable def batikKernel (p : ℝ) (i : ℕ) :=
  moquetteMass p 1 i/(Real.sqrt 2)^i

noncomputable def batikMoment (p : ℝ) (n i : ℕ) :=
  moquetteAtom p n i * batikSum n i

lemma batik_moment_nonneg (h : 0 < p) (e : p < 1) (n i : ℕ) :
    0 ≤ batikMoment p n i :=
  mul_nonneg (moquette_atom_pos h e n i).le (sum_nonneg fun _ _ => Real.sqrt_nonneg _)

lemma batik_kernel (h : 0 < p) (e : p < 1) :
    HasSum (batikKernel p) (p/(Real.sqrt 2-1+p)) := by
  have b : 0 < 1-p := by linarith
  have d : 1 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have l : 0 < Real.sqrt 2 := by positivity
  have c : (1-p)/Real.sqrt 2 < 1 := (div_lt_iff₀ l).mpr (by linarith)
  have f := (hasSum_geometric_of_lt_one (by positivity) c).mul_left (p/Real.sqrt 2)
  have g : 0 < Real.sqrt 2 - 1 + p := by linarith
  have z : 0 < 1 - (1-p)/Real.sqrt 2 := by linarith
  rw [← hasSum_nat_add_iff' 1,sum_range_one,show batikKernel p 0=0 by
    rw [batikKernel,batik_one_zero,zero_div],sub_zero]
  rw [show p/(Real.sqrt 2-1+p) =
    p/Real.sqrt 2 * (1-(1-p)/Real.sqrt 2)⁻¹ by
      rw [← div_eq_mul_inv,div_eq_div_iff g.ne' z.ne']
      field_simp
      ring]
  refine f.congr_fun fun t => ?_
  rw [batikKernel,batik_geom h e,div_pow,pow_succ]
  ring

lemma batik_branch (h : 0 < p) (e : p < 1) (n t i : ℕ) (u : i ≤ t) :
    moquetteAtom p (1+n) t *
      (∑ w ∈ oatWords 1 i, ∑ v ∈ oatWords n (t-i), Real.sqrt (batikY (w++v))) ≤
      batikKernel p i * (moquetteMass p n (t-i) + Real.sqrt 3 * batikMoment p n (t-i)) := by
  cases i with
  | zero =>
    have d := batik_one_zero p
    have w : oatWords 1 0=∅ := by
      rw [moquetteMass] at d
      have q := (mul_eq_zero.mp d).resolve_left (moquette_atom_pos h e 1 0).ne'
      simpa using q
    simp [w,batikKernel,d]
  | succ i =>
    have v := moquette_atom_pos h e (1+n) t
    rw [batik_one_word]
    let r := oatGap (i+1) 0
    have a (v : List ℕ+) (_ : v ∈ oatWords n (t-(i+1))) :
        Real.sqrt (batikY ([r]++v)) ≤
          (1+Real.sqrt 3*Real.sqrt (batikY v))/(Real.sqrt 2)^(i+1) := by
      have d := batik_cons_bound r v
      rw [show (r:ℕ)=i+1 by unfold r; rw [oat_gap (by omega),Nat.sub_zero]] at d
      exact d
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum a) v.le) (le_of_eq ?_)
    rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,
      batikKernel,batik_mass_one,moquetteMass,batikMoment,batikSum,
      moquette_atom_add p 1 n _ t u]
    ring

lemma batik_step (h : 0 < p) (e : p < 1) (n t : ℕ) :
    batikMoment p (n+1) t ≤
      ∑ i ∈ range (t+1), batikKernel p i *
         (moquetteMass p n (t-i) + Real.sqrt 3 * batikMoment p n (t-i)) := by
  rw [add_comm n 1,batikMoment,batikSum,moquette_split,mul_sum]
  exact sum_le_sum fun i hi => batik_branch h e n t i (by simpa using hi)

end CollatzConjecture.Ceiling.ConditionalTritBudget

namespace CollatzConjecture.Ceiling.ConditionalTritBudget
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct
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

lemma batik_contract (h : 0 < p) (e : p ≤ 21/40) {x : ℝ} (a : x ≤ 20) :
    p/(Real.sqrt 2-1+p) * (1+Real.sqrt 3*x) ≤ 20 := by
  have b : 1414/1000 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have c : Real.sqrt 3 < 1733/1000 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < Real.sqrt 2-1+p)]
  have r : 1+Real.sqrt 3*x ≤ 1+1733/1000*20 := by
    linarith only [mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg 3),c]
  linarith only [mul_le_mul_of_nonneg_left r h.le,e,b]

/-- A uniform half-moment of the real offset for the same law, including
the biased case where the mean need not be bounded. -/
theorem batik_half_moment (h : 0 < p) (e : p ≤ 21/40) (n : ℕ) :
    Summable (batikMoment p n) ∧ ∑' i, batikMoment p n i ≤ 20 := by
  have f : p < 1 := by linarith
  induction n with
  | zero =>
    have u : batikMoment p 0 = fun _ => 0 := by
      funext i
      rw [batikMoment,batikSum,oat_word_zero]
      split
      · simp [batikY,moquetteNum,taoOffsetNum]
      · simp
    rw [u]
    simp
  | succ n ih =>
    have a := moquette_cauchy (batik_kernel h f)
      ((moquette_mass_total h f n).add (ih.1.hasSum.mul_left (Real.sqrt 3)))
    have t := Summable.of_nonneg_of_le (batik_moment_nonneg h f (n+1))
      (batik_step h f n) a.summable
    exact ⟨t, (t.tsum_le_tsum (batik_step h f n) a.summable).trans
      (a.tsum_eq.le.trans (batik_contract h e ih.2))⟩

end CollatzConjecture.Ceiling.ConditionalTritBudget

namespace CollatzConjecture.Ceiling.ConditionalTritBudget
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct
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

noncomputable def batikCentre (p : ℝ) (n t : ℕ) := p*t - n

lemma batik_geom_sum (h : 0 < p) (e : p < 1) (k : ℕ) :
    HasSum (fun i => (↑((i+k).choose k) : ℝ) * (1-p)^i) (1/p^(k+1)) := by
  have a := hasSum_choose_mul_geometric_of_norm_lt_one k
    (show ‖1-p‖ < 1 by rw [Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1-p)]; linarith)
  rwa [sub_sub_cancel] at a

lemma batik_first (h : 0 < p) (e : p < 1) :
    HasSum (fun t => moquetteMass p 1 t * (p*t)) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one,batik_one_zero,zero_mul,sub_zero]
  have u := (batik_geom_sum h e 1).mul_left (p^2)
  rw [show p^2*(1/p^(1+1))=1 by field_simp] at u
  refine u.congr_fun fun i => ?_
  rw [batik_geom h e,Nat.choose_one_right]
  ring

lemma batik_binom_two (i : ℕ) :
    (↑((i+2).choose 2) : ℝ)*2 = ((i:ℝ)+2)*(i+1) := by
  have e := (Nat.add_one_mul_choose_eq (i+1) 1).symm
  rw [Nat.choose_one_right] at e
  have d := congrArg (fun x : ℕ => (x:ℝ)) e
  push_cast at d
  rw [show (i:ℝ)+2 = i+1+1 by ring]
  exact d

lemma batik_second (h : 0 < p) (e : p < 1) :
    HasSum (fun t => moquetteMass p 1 t * (p*t)^2) (2-p) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one,batik_one_zero,zero_mul,sub_zero]
  have u := ((batik_geom_sum h e 2).mul_left (2*p^3)).sub
    ((batik_geom_sum h e 1).mul_left (p^3))
  rw [show 2*p^3*(1/p^(2+1)) - p^3*(1/p^(1+1)) = 2-p by field_simp; ring] at u
  refine u.congr_fun fun i => ?_
  rw [batik_geom h e,Nat.choose_one_right]
  push_cast
  linear_combination -(p^3*(1-p)^i) * batik_binom_two i

lemma batik_one_centre (h : 0 < p) (e : p < 1) :
    HasSum (fun t => moquetteMass p 1 t * batikCentre p 1 t) 0 ∧
    HasSum (fun t => moquetteMass p 1 t * (batikCentre p 1 t)^2) (1-p) := by
  have r := batik_first h e
  have b := moquette_mass_one h e
  have u := r.sub b
  have v := ((batik_second h e).sub (r.mul_left 2)).add b
  rw [sub_self] at u
  rw [show (2-p)-2*1+1 = 1-p by ring] at v
  constructor
  · refine u.congr_fun fun i => ?_
    simp only [batikCentre,Nat.cast_one]
    ring
  · refine v.congr_fun fun i => ?_
    simp only [batikCentre,Nat.cast_one]
    ring

end CollatzConjecture.Ceiling.ConditionalTritBudget

namespace CollatzConjecture.Ceiling.ConditionalTritBudget
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct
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

lemma batik_centre_add (p : ℝ) (n i t : ℕ) (u : i ≤ t) :
    batikCentre p (n+1) t = batikCentre p n i + batikCentre p 1 (t-i) := by
  simp only [batikCentre,Nat.cast_add,Nat.cast_one,Nat.cast_sub u]
  ring

theorem batik_variance (h : 0 < p) (e : p < 1) (n : ℕ) :
    HasSum (fun t => moquetteMass p n t * batikCentre p n t) 0 ∧
    HasSum (fun t => moquetteMass p n t * (batikCentre p n t)^2) (n*(1-p)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    constructor
    · refine (hasSum_zero : HasSum (fun _ : ℕ => (0:ℝ)) 0).congr_fun fun t => ?_
      rw [moquetteMass,oat_word_zero]
      split
      · subst t
        simp [batikCentre]
      · simp
    · refine (hasSum_zero : HasSum (fun _ : ℕ => (0:ℝ)) 0).congr_fun fun t => ?_
      rw [moquetteMass,oat_word_zero]
      split
      · subst t
        simp [batikCentre]
      · simp
  | succ n ih =>
    obtain ⟨a,b⟩ := batik_one_centre h e
    have d := moquette_mass_total h e n
    have f := moquette_mass_one h e
    constructor
    · have r := (moquette_cauchy ih.1 f).add (moquette_cauchy d a)
      rw [zero_mul,one_mul,add_zero] at r
      refine r.congr_fun fun t => ?_
      rw [moquette_mass_mul,sum_mul,← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [batik_centre_add p n i t (by simpa using hi)]
      ring
    · have r := ((moquette_cauchy ih.2 f).add
        ((moquette_cauchy ih.1 a).mul_left 2)).add (moquette_cauchy d b)
      rw [Nat.cast_succ,add_mul,one_mul]
      rw [mul_one,zero_mul,mul_zero,add_zero,one_mul] at r
      refine r.congr_fun fun t => ?_
      rw [moquette_mass_mul,sum_mul,mul_sum,← sum_add_distrib,← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [batik_centre_add p n i t (by simpa using hi)]
      ring

lemma batik_mean (h : 0 < p) (e : p < 1) (n : ℕ) :
    HasSum (fun t => moquetteMass p n t * t) (n/p) := by
  have a := (((batik_variance h e n).1.add
    ((moquette_mass_total h e n).mul_right (n:ℝ))).mul_right p⁻¹)
  rw [zero_add,one_mul,← div_eq_mul_inv] at a
  refine a.congr_fun fun t => ?_
  unfold batikCentre
  field_simp
  ring

end CollatzConjecture.Ceiling.ConditionalTritBudget

namespace CollatzConjecture.Ceiling.ConditionalTritBudget
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct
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

/-- The expected positive bit shortage is bounded by the variance,
even when the strict margin to the mean slope is small. -/
lemma batik_debt (e : p ≤ 21/40) (h : 0 < n) (b : 5*L ≤ 6*n) (t : ℕ) :
    batikDebt t L ≤ (batikCentre p n t)^2 * (2000/n) := by
  have g : 0 < (n:ℝ) := by exact_mod_cast h
  have a : 5*(L:ℝ) ≤ 6*n := by exact_mod_cast b
  have f : 0 ≤ (t:ℝ) := by positivity
  have j := mul_le_mul_of_nonneg_right e f
  have l := mul_le_mul_of_nonneg_left Real.log_three_lt_d9.le
    (show (0:ℝ) ≤ L by positivity)
  have k := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le f
  have z : 0 ≤ (batikCentre p n t)^2 * (2000/n) := by positivity
  rw [batikDebt,max_le_iff]
  refine ⟨z,?_⟩
  rcases le_total ((L:ℝ)*Real.log 3 - t*Real.log 2) 0 with d|d
  · exact d.trans z
  have r : (t:ℝ) ≤ 1.902*n := by linarith only [a,g,l,k,d]
  have u : (n:ℝ) ≤ 1000*(n-p*t) := by linarith only [j,r,g]
  have v : (L:ℝ)*Real.log 3 - t*Real.log 2 ≤ 2*(n-p*t) := by
    linarith only [a,g,l,k,j,r]
  refine v.trans ?_
  rw [← mul_div_assoc,le_div_iff₀ g,batikCentre]
  have w : 0 ≤ (n:ℝ)-p*t := by linarith only [u,g]
  linarith only [mul_le_mul_of_nonneg_left u w]

end CollatzConjecture.Ceiling.ConditionalTritBudget

namespace CollatzConjecture.Ceiling.ConditionalTritBudget
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct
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

noncomputable def batikQ (n t : ℕ) :=
  (((n:ℝ)+1)⁻¹)*((n:ℝ)/(n+1))^t

lemma batik_clock (n : ℕ) : HasSum (batikQ n) 1 := by
  have g : 0 < (n:ℝ)+1 := by positivity
  have u : (n:ℝ)/(n+1) < 1 := (div_lt_one g).2 (by linarith)
  have f := (hasSum_geometric_of_lt_one (by positivity) u).mul_left ((n:ℝ)+1)⁻¹
  rw [show 1-(n:ℝ)/(n+1) = ((n:ℝ)+1)⁻¹ by field_simp; ring,
    mul_inv_cancel₀ (by positivity)] at f
  exact f

lemma batik_clock_cost (h : 0 < n) (t : ℕ) :
    - Real.log (batikQ n t) ≤ Real.log (n+1) + t*(1/(n:ℝ)) := by
  have a : 0 < (n:ℝ) := by exact_mod_cast h
  have b : 0 < (n:ℝ)+1 := by positivity
  have v := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [Real.log_div b.ne' a.ne', show ((n:ℝ)+1)/n-1 = 1/n by field_simp; ring] at v
  rw [batikQ,Real.log_mul (by positivity) (by positivity),Real.log_inv,
    Real.log_pow,Real.log_div a.ne' b.ne']
  linarith only [mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ t by positivity)]

/-- Pointwise comparison against a geometric probability distribution.
No summability of an entropy series is needed. -/
lemma batik_clock_entropy (h : 0 < n) (t : ℕ) {x : ℝ} (u : 0 ≤ x) :
    -x*Real.log x ≤ x*(Real.log (n+1) + t*(1/(n:ℝ))) + batikQ n t := by
  have v : 0 < batikQ n t := by unfold batikQ; positivity
  rcases u.eq_or_lt with e|e
  · rw [← e]
    simpa using v.le
  have a := Real.log_le_sub_one_of_pos (div_pos v e)
  rw [Real.log_div v.ne' e.ne'] at a
  have b := mul_le_mul_of_nonneg_right a u
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ e.ne'] at b
  linarith only [b,u,mul_le_mul_of_nonneg_left (batik_clock_cost h t) u]

end CollatzConjecture.Ceiling.ConditionalTritBudget

namespace CollatzConjecture.Ceiling.ConditionalTritBudget
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct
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

lemma batik_mass_nonneg (h : 0 < p) (e : p < 1) (n t : ℕ) :
    0 ≤ moquetteMass p n t :=
  mul_nonneg (moquette_atom_pos h e _ _).le (by positivity)

lemma batik_mass_log (h : 0 < p) (e : p < 1) (n t : ℕ) :
    moquetteMass p n t * (t*Real.log 2 - Real.log (oatWords n t).card) =
      moquetteMass p n t * (n*Real.log (p/(1-p)) + t*Real.log (2*(1-p)) -
         Real.log (moquetteMass p n t)) := by
  by_cases a : (oatWords n t).card = 0
  · simp [moquetteMass,a]
  have u : 0 < 1-p := by linarith
  have b : Real.log (moquetteMass p n t) =
      n*Real.log (p/(1-p)) + t*Real.log (1-p) + Real.log (oatWords n t).card := by
    rw [moquetteMass,Real.log_mul (moquette_atom_pos h e n t).ne'
      (by exact_mod_cast a),moquetteAtom,Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow]
  rw [b,Real.log_mul (by norm_num) u.ne']
  ring

noncomputable def batikMajor (p : ℝ) (n t : ℕ) :=
  moquetteMass p n t * (Real.log 2 + n*Real.log (p/(1-p)) + Real.log (n+1)) +
  moquetteMass p n t * t * (Real.log (2*(1-p)) + 1/n) +
  moquetteMass p n t * (batikCentre p n t)^2 * (2000/n) + batikQ n t +
  4 * batikMoment p n t

lemma batik_pay (c : ζ^3=1) (a : ζ ≠ 1) (h : 0 < p) (e : p ≤ 21/40)
    (b : 0 < n) (r : 5*L ≤ 6*n) (t : ℕ) :
    ∑ k ∈ range L, moquetteSlice ζ p n k t ≤ 2 * batikMajor p n t := by
  have f : p < 1 := by linarith
  have u := batik_mass_nonneg h f n t
  simp only [moquetteSlice,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (batik_finite c a n t L)
    (moquette_atom_pos h f n t).le).trans ?_
  have l := batik_mass_log h f n t
  have w := batik_clock_entropy b t u
  have j := mul_le_mul_of_nonneg_left (batik_debt e b r t) u
  unfold batikMajor batikMoment moquetteMass
  unfold moquetteMass at l w j
  linarith only [l,w,j]

end CollatzConjecture.Ceiling.ConditionalTritBudget

namespace CollatzConjecture.Ceiling.ConditionalTritBudget
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct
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

/-- Entropy deficit of a Bernoulli bit divided by p, in nats. -/
noncomputable def batikD (p : ℝ) :=
  Real.log (p/(1-p)) + Real.log (2*(1-p))/p

theorem batik_budget (c : ζ^3=1) (a : ζ ≠ 1) (h : 1/2 ≤ p) (e : p ≤ 21/40)
    (b : 0 < n) (r : 5*L ≤ 6*n) :
    ∑ k ∈ range L, moquetteF ζ p n k ≤
      2 * (n * batikD p + Real.log (n+1) + 2100) := by
  have g : 0 < p := by linarith
  have f : p < 1 := by linarith
  have j : 0 < (n:ℝ) := by exact_mod_cast b
  have u := batik_half_moment g e n
  have A := (moquette_mass_total g f n).mul_right
    (Real.log 2 + n*Real.log (p/(1-p)) + Real.log (n+1))
  have B := (batik_mean g f n).mul_right (Real.log (2*(1-p)) + 1/n)
  have C := (batik_variance g f n).2.mul_right ((2000:ℝ)/n)
  have V := ((((A.add B).add C).add (batik_clock n)).add (u.1.hasSum.mul_left 4)).mul_left 2
  have T : HasSum (fun t => ∑ k ∈ range L, moquetteSlice ζ p n k t)
      (∑ k ∈ range L, moquetteF ζ p n k) :=
    hasSum_sum (f:=fun k => moquetteSlice ζ p n k)
      (fun k _ => (moquette_summable c g f n k).hasSum)
  rw [← T.tsum_eq]
  refine (T.summable.tsum_le_tsum (batik_pay c a g e b r) V.summable).trans
    (V.tsum_eq.le.trans ?_)
  rw [one_mul,show (n:ℝ)/p*(Real.log (2*(1-p))+1/n) =
       n*(Real.log (2*(1-p))/p)+1/p by field_simp,
    show (n:ℝ)*(1-p)*(2000/n) = 2000*(1-p) by field_simp,batikD]
  have z : 1/p ≤ 2 := (div_le_iff₀ g).2 (by linarith)
  linarith only [Real.log_two_lt_d9,h,u.2,z]

lemma batik_fair : batikD (1/2) = 0 := by
  norm_num [batikD]

end CollatzConjecture.Ceiling.ConditionalTritBudget

namespace CollatzConjecture.Ceiling.ConditionalTritBudget
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct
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

/-- Tame entropy loss near the fair law. -/
lemma batik_quad (h : 1/2 ≤ p) (e : p < 1) :
    batikD p ≤ (2*p-1)^2 := by
  have g : 0 < p := by linarith
  have a : 0 < 1-p := by linarith
  have b : 0 < 2*(1-p) := by positivity
  have k : 0 < 2*p := by positivity
  have u := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos k)
    (show 0 ≤ 2*p-1 by linarith)
  have v := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (mul_pos k b)) a.le
  rw [Real.log_mul k.ne' b.ne'] at v
  apply (mul_le_mul_iff_right₀ g).mp
  rw [batikD,mul_add,mul_div_cancel₀ _ g.ne',Real.log_div g.ne' a.ne']
  rw [Real.log_mul (by norm_num) g.ne'] at u v
  rw [Real.log_mul (by norm_num) a.ne'] at v ⊢
  linarith only [u,v]

theorem batik_biased {ζ : ℂ} (c : ζ^3=1) (a : ζ ≠ 1)
    (h : 1/2 ≤ p) (e : p ≤ 21/40) (b : 0 < n) (r : 5*L ≤ 6*n) :
    ∑ k ∈ range L, moquetteF ζ p n k ≤
      2 * (n/400 + Real.log (n+1) + 2100) := by
  have u : batikD p ≤ 1/400 := (batik_quad h (by linarith)).trans (by
    nlinarith [mul_nonneg (show 0 ≤ 2*p-1 by linarith) (show 0 ≤ 21/40-p by linarith)])
  refine (batik_budget c a h e b r).trans ?_
  linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ (n:ℝ) by positivity)]

end CollatzConjecture.Ceiling.ConditionalTritBudget
