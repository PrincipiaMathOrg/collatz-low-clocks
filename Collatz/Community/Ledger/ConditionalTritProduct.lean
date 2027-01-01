import Collatz.Community.Ledger.JointCostOscillation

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
# A product inequality for one trit with the total binary cost retained

This is the finite algebra and geometric averaging in n-8009d3af61.
Use the ledger's oatWords with an exact number n of gaps and total t.
The integer numerator is taoOffsetNum on the reversed list. Its
denominator is constant on a cost slice and prime to three.

For a nontrivial cube root zeta, moquetteEnergy is the unnormalized
squared Fourier bias in digit k+1 given the first k digits. Each row
pays the squared modulus of its sum divided by its count. The digit
index k in Lean is the number of lower trits.

* moquette_product keeps t fixed and convolves over the two totals.
* moquette_geometric averages over geometric gaps at every bias in
  the open unit interval. moquette_mono is monotonicity on diagonals.

The proof refines a row by the two totals and the two lower strings
before evaluating the carry. The additional estimate giving small
energy at a useful digit is a separate step.
-/

namespace CollatzConjecture.Ceiling.ConditionalTritProduct
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation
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

/-- A real quadratic score for a proposed value z of a complex mean. -/
noncomputable def moquettePay (z w : ℂ) : ℝ :=
  2 * (w * conj z).re - Complex.normSq z

variable {ι : Type}

/-- Unnormalized mass times the squared modulus of a row average. -/
noncomputable def moquetteRow (s : Finset ι) (w : ι → ℂ) : ℝ :=
  Complex.normSq (∑ i ∈ s, w i) / s.card

lemma moquette_pay_sum (s : Finset ι) (w : ι → ℂ) (z : ℂ) :
    ∑ i ∈ s, moquettePay z (w i) =
      2 * ((∑ i ∈ s, w i) * conj z).re - s.card * Complex.normSq z := by
  simp only [moquettePay,sum_sub_distrib,← mul_sum,← Complex.re_sum,← sum_mul,
    sum_const,nsmul_eq_mul]

lemma moquette_square (c : ℕ) (h : 0 < c) (W z : ℂ) :
    Complex.normSq W / c - (2*(W * conj z).re - c*Complex.normSq z) =
      Complex.normSq (W - c*z) / c := by
  rw [Complex.normSq_sub,Complex.normSq_mul,Complex.normSq_natCast,map_mul,
      map_natCast,show W * ((c:ℂ)*conj z)=(c:ℂ)*(W*conj z) by ring]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  have hc : (0:ℝ) < c := by exact_mod_cast h
  field_simp
  ring

lemma moquette_row_bound (s : Finset ι) (w : ι → ℂ) (z : ℂ) :
    ∑ i ∈ s, moquettePay z (w i) ≤ moquetteRow s w := by
  by_cases a : s = ∅
  · simp [a,moquetteRow]
  rw [moquette_pay_sum,moquetteRow,← sub_nonneg,
    moquette_square _ (card_pos.mpr (nonempty_iff_ne_empty.mpr a))]
  exact div_nonneg (Complex.normSq_nonneg _) (by positivity)

lemma moquette_row_at_mean (s : Finset ι) (w : ι → ℂ) :
    ∑ i ∈ s, moquettePay ((∑ j ∈ s, w j) / s.card) (w i) = moquetteRow s w := by
  by_cases a : s=∅
  · simp [a,moquetteRow]
  have h := card_pos.mpr (nonempty_iff_ne_empty.mpr a)
  have hc : (s.card:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [moquette_pay_sum,moquetteRow,eq_comm,← sub_eq_zero,moquette_square _ h,
      mul_div_cancel₀ _ hc,sub_self,map_zero,zero_div]

end CollatzConjecture.Ceiling.ConditionalTritProduct

namespace CollatzConjecture.Ceiling.ConditionalTritProduct
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation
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

/-- A gap word coded at its exact total. This is the numerator of Y,
before its power-of-two denominator is restored. -/
def moquetteNum (w : List ℕ+) := taoOffsetNum w.reverse

lemma moquette_append (u v : List ℕ+) :
    moquetteNum (u++v) =
      2^taoTupleWeight v * moquetteNum u + 3^u.length * moquetteNum v := by
  simp only [moquetteNum,List.reverse_append,taoOffsetNum_append,List.length_reverse,
    taoTupleWeight_reverse,add_comm]

lemma moquette_carry (a k d x y : ℕ) :
    d*x + 3^a*y =
      (d*(x%3^(a+k)) + 3^a*(y%3^k)) + 3^(a+k)*(d*(x/3^(a+k)) + y/3^k) := by
  have b := congrArg (fun z : ℕ => d*z) (Nat.mod_add_div x (3^(a+k)))
  have c := congrArg (fun z : ℕ => 3^a*z) (Nat.mod_add_div y (3^k))
  change d * _ = d*x at b
  change 3^a * _ = 3^a*y at c
  calc
    _ = _ := congrArg₂ (·+·) b.symm c.symm
    _ = _ := by rw [pow_add]; ring

/-- At fixed binary total a power of two only exchanges the two
nontrivial characters of the trit. -/
lemma moquette_unit (c : ζ^2=conj ζ) (s : Finset ι) (f : ι → ℕ) (t : ℕ) :
    Complex.normSq (∑ i ∈ s, ζ^(2^t * f i)) =
      Complex.normSq (∑ i ∈ s, ζ^f i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have step : ∀ i, ζ^(2^(t+1) * f i) = conj (ζ^(2^t * f i)) := by
      intro i
      rw [pow_succ',mul_assoc,pow_mul,c,map_pow]
    simp_rw [step]
    rw [← map_sum,Complex.normSq_conj,ih]

/-- Energy of one trit, conditional on all lower trits at fixed cost.
We index by the number k of lower digits. -/
noncomputable def moquetteEnergy (ζ : ℂ) (n k t : ℕ) : ℝ :=
  ∑ r ∈ range (3^k), moquetteRow
    ((oatWords n t).filter fun w => moquetteNum w % 3^k = r)
    (fun w => ζ^(moquetteNum w / 3^k))

noncomputable def moquetteTest (ζ : ℂ) (n k t r : ℕ) : ℂ :=
  let s := (oatWords n t).filter fun w => moquetteNum w % 3^k = r
  (∑ w ∈ s, ζ^(moquetteNum w / 3^k)) / s.card

lemma moquette_read (ζ : ℂ) (n k t : ℕ) :
    moquetteEnergy ζ n k t =
      ∑ w ∈ oatWords n t, moquettePay (moquetteTest ζ n k t (moquetteNum w % 3^k))
        (ζ^(moquetteNum w / 3^k)) := by
  have b : ∀ w ∈ oatWords n t, moquetteNum w % 3^k ∈ range (3^k) :=
    fun w _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  rw [← sum_fiberwise_of_maps_to b,moquetteEnergy]
  refine sum_congr rfl fun r _ => ?_
  rw [← moquette_row_at_mean]
  refine sum_congr rfl fun w hw => ?_
  rw [(mem_filter.mp hw).2]
  rfl

end CollatzConjecture.Ceiling.ConditionalTritProduct

namespace CollatzConjecture.Ceiling.ConditionalTritProduct
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation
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

variable {ι κ : Type} {ζ : ℂ}

/-- For a fixed carry and two separate low strings, the squared
modulus averaged in that row factors exactly. -/
lemma moquette_factor (c : ζ^2=conj ζ) (e : Complex.normSq ζ=1)
    (s : Finset ι) (v : Finset κ) (f : ι → ℕ) (g : κ → ℕ) (t d : ℕ) :
    moquetteRow (s ×ˢ v) (fun p => ζ^(d+(2^t*f p.1 + g p.2))) =
      moquetteRow s (fun i => ζ^f i) * moquetteRow v (fun j => ζ^g j) := by
  have eq : (∑ p ∈ s ×ˢ v, ζ^(d+(2^t*f p.1 + g p.2))) =
      ζ^d*((∑ i ∈ s, ζ^(2^t*f i)) * ∑ j ∈ v, ζ^g j) := by
    rw [sum_product,sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add,pow_add]
  rw [moquetteRow,eq,map_mul,map_mul,map_pow,e,one_pow,one_mul,moquette_unit c s f t,
      card_product,Nat.cast_mul,div_mul_eq_div_div_swap]
  unfold moquetteRow
  ring

lemma moquette_read_append {u v : List ℕ+} (lu : u.length=a) (tv : taoTupleWeight v=t)
    (z : ℕ → ℂ) (k : ℕ) (h : moquetteNum u % 3^(a+k) = x)
    (j : moquetteNum v % 3^k = y) (ζ : ℂ) :
    moquettePay (z (moquetteNum (u++v) % 3^(a+k))) (ζ^(moquetteNum (u++v)/3^(a+k))) =
    moquettePay (z ((2^t*x+3^a*y) % 3^(a+k))) (ζ^((2^t*x+3^a*y)/3^(a+k) +
      (2^t*(moquetteNum u/3^(a+k)) + moquetteNum v/3^k))) := by
  rw [moquette_append,lu,tv,moquette_carry a k,h,j,
      Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by positivity)]

lemma moquette_cell (c : ζ^2=conj ζ) (e : Complex.normSq ζ=1)
    (a t k x y : ℕ) (z : ℕ → ℂ) {u v : Finset (List ℕ+)}
    (hu : ∀ w ∈ u, w.length=a ∧ moquetteNum w % 3^(a+k)=x)
    (hv : ∀ w ∈ v, taoTupleWeight w=t ∧ moquetteNum w % 3^k=y) :
    (∑ w ∈ u, ∑ r ∈ v,
      moquettePay (z (moquetteNum (w++r) % 3^(a+k))) (ζ^(moquetteNum (w++r)/3^(a+k)))) ≤
      moquetteRow u (fun w => ζ^(moquetteNum w / 3^(a+k))) *
      moquetteRow v (fun r => ζ^(moquetteNum r / 3^k)) := by
  rw [← moquette_factor c e u v (fun w => moquetteNum w/3^(a+k))
    (fun r => moquetteNum r/3^k) t ((2^t*x+3^a*y)/3^(a+k))]
  refine le_trans (le_of_eq ?_) (moquette_row_bound _ _ (z ((2^t*x+3^a*y) % 3^(a+k))))
  rw [sum_product]
  refine sum_congr rfl fun w hw => sum_congr rfl fun r hr => ?_
  exact moquette_read_append (hu w hw).1 (hv r hr).1 z k (hu w hw).2 (hv r hr).2 ζ

end CollatzConjecture.Ceiling.ConditionalTritProduct

namespace CollatzConjecture.Ceiling.ConditionalTritProduct
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation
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

/-- Cut a word keeping the exact total and summing over the head total. -/
lemma moquette_split (a b t : ℕ) (g : List ℕ+ → ℝ) :
    ∑ w ∈ oatWords (a+b) t, g w =
      ∑ i ∈ range (t+1), ∑ u ∈ oatWords a i, ∑ v ∈ oatWords b (t-i), g (u++v) := by
  symm
  simp_rw [← sum_product' (f:=fun u v : List ℕ+ => g (u++v))]
  rw [sum_sigma']
  refine sum_bij (fun z _ => z.2.1 ++ z.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,u,v⟩ hw
    obtain ⟨hi,hp⟩ := mem_sigma.mp hw
    have hu := oat_mem.mp (mem_product.mp hp).1
    have hv := oat_mem.mp (mem_product.mp hp).2
    have h := mem_range.mp hi
    rw [oat_mem,List.length_append,taoTupleWeight_append,hu.1,hu.2,hv.1,hv.2]
    exact ⟨rfl,by omega⟩
  · rintro ⟨i,u,v⟩ hw ⟨j,r,s⟩ hr eq
    have hu := oat_mem.mp (mem_product.mp (mem_sigma.mp hw).2).1
    have ht := oat_mem.mp (mem_product.mp (mem_sigma.mp hr).2).1
    have h : u.length=r.length := hu.1.trans ht.1.symm
    have g₁ : v=s := List.append_inj_right eq h
    have g₂ : u=r := List.append_inj_left eq h
    have g₃ : i=j := hu.2.symm.trans ((congrArg taoTupleWeight g₂).trans ht.2)
    exact congrArg₂ Sigma.mk g₃ (congrArg₂ Prod.mk g₂ g₁)
  · intro w hw
    obtain ⟨hl,ht⟩ := oat_mem.mp hw
    have d := taoTupleWeight_append (w.take a) (w.drop a)
    rw [List.take_append_drop,ht] at d
    refine ⟨⟨taoTupleWeight (w.take a),w.take a,w.drop a⟩,mem_sigma.mpr
      ⟨mem_range.mpr (by dsimp only; omega),mem_product.mpr ⟨oat_mem.mpr ⟨?_,rfl⟩,oat_mem.mpr ⟨?_,?_⟩⟩⟩,
      List.take_append_drop ..⟩
    · rw [List.length_take,hl,Nat.min_eq_left (by omega)]
    · rw [List.length_drop,hl]
      omega
    · dsimp only
      omega

lemma moquette_pair (a b k i t : ℕ) (z : ℕ → ℂ) {ζ : ℂ}
    (c : ζ^2=conj ζ) (e : Complex.normSq ζ=1) :
    (∑ u ∈ oatWords a i, ∑ v ∈ oatWords b t,
      moquettePay (z (moquetteNum (u++v) % 3^(a+k))) (ζ^(moquetteNum (u++v)/3^(a+k)))) ≤
      moquetteEnergy ζ a (a+k) i * moquetteEnergy ζ b k t := by
  have ha : ∀ u ∈ oatWords a i, moquetteNum u % 3^(a+k) ∈ range (3^(a+k)) :=
    fun u _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  have hb : ∀ v ∈ oatWords b t, moquetteNum v % 3^k ∈ range (3^k) :=
    fun v _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  rw [← sum_fiberwise_of_maps_to ha,moquetteEnergy,moquetteEnergy,sum_mul]
  refine sum_le_sum fun x _ => ?_
  simp_rw [← sum_fiberwise_of_maps_to hb]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y _ => moquette_cell c e a t k x y z ?_ ?_
  · intro w hw
    exact ⟨(oat_mem.mp (mem_filter.mp hw).1).1,(mem_filter.mp hw).2⟩
  · intro w hw
    exact ⟨(oat_mem.mp (mem_filter.mp hw).1).2,(mem_filter.mp hw).2⟩

/-- The conditional one-trit product before normalization. At the left
the digit is computed from all words of total t. On the right each
factor has its own total, so there is no conditional independence claim
about a shared time budget. -/
theorem moquette_product {ζ : ℂ} (c : ζ^2=conj ζ) (e : Complex.normSq ζ=1)
    (a b k t : ℕ) :
    moquetteEnergy ζ (a+b) (a+k) t ≤
      ∑ i ∈ range (t+1), moquetteEnergy ζ a (a+k) i * moquetteEnergy ζ b k (t-i) := by
  rw [moquette_read,moquette_split]
  exact sum_le_sum fun i _ => moquette_pair a b k i (t-i) _ c e

end CollatzConjecture.Ceiling.ConditionalTritProduct

namespace CollatzConjecture.Ceiling.ConditionalTritProduct
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation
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

lemma moquette_norm (c : ζ^3=1) : Complex.normSq ζ=1 := by
  have b := congrArg Complex.normSq c
  rw [map_pow,map_one] at b
  have a := Complex.normSq_nonneg ζ
  by_contra v
  have f : Complex.normSq ζ^2+Complex.normSq ζ+1=0 := by
    apply (mul_eq_zero.mp (show (Complex.normSq ζ-1)*(Complex.normSq ζ^2+Complex.normSq ζ+1)=0
      by linarith)).resolve_left (sub_ne_zero.mpr v)
  nlinarith [sq_nonneg (Complex.normSq ζ)]

lemma moquette_conj (c : ζ^3=1) : ζ^2=conj ζ := by
  have hz : ζ ≠ 0 := by rintro rfl; norm_num at c
  apply mul_left_cancel₀ hz
  rw [Complex.mul_conj,moquette_norm c,← pow_succ',c]
  norm_num

lemma moquette_row_card (c : ζ^3=1) (s : Finset ι) (f : ι → ℕ) :
    moquetteRow s (fun i => ζ^f i) ≤ s.card := by
  by_cases a : s=∅
  · simp [a,moquetteRow]
  have h := card_pos.mpr (nonempty_iff_ne_empty.mpr a)
  have hc : (0:ℝ) < s.card := by exact_mod_cast h
  have e : ‖ζ‖=1 := by
    have := moquette_norm c
    rw [Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg ζ]
  have u := norm_sum_le s (fun i => ζ^f i)
  simp only [norm_pow,e,one_pow,sum_const,nsmul_eq_mul,mul_one] at u
  rw [moquetteRow,div_le_iff₀ hc,Complex.normSq_eq_norm_sq,← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) u _

lemma moquette_energy_nonneg (ζ : ℂ) (n k t : ℕ) :
    0 ≤ moquetteEnergy ζ n k t :=
  sum_nonneg fun _ _ => div_nonneg (Complex.normSq_nonneg _) (by positivity)

lemma moquette_energy_card (c : ζ^3=1) (n k t : ℕ) :
    moquetteEnergy ζ n k t ≤ (oatWords n t).card := by
  have b : ∀ w ∈ oatWords n t, moquetteNum w % 3^k ∈ range (3^k) :=
    fun w _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  have p := sum_fiberwise_of_maps_to b (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at p
  rw [← p,moquetteEnergy]
  exact sum_le_sum fun r _ =>
    moquette_row_card c _ (fun w => moquetteNum w/3^k)

end CollatzConjecture.Ceiling.ConditionalTritProduct

namespace CollatzConjecture.Ceiling.ConditionalTritProduct
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation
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

/-- Probability of each particular n-gap list with total t. -/
noncomputable def moquetteAtom (p : ℝ) (n t : ℕ) :=
  (p/(1-p))^n * (1-p)^t

noncomputable def moquetteMass (p : ℝ) (n t : ℕ) :=
  moquetteAtom p n t * (oatWords n t).card

lemma moquette_atom_pos {p : ℝ} (h : 0 < p) (e : p < 1) (n t : ℕ) :
    0 < moquetteAtom p n t := by
  unfold moquetteAtom
  have b : 0 < 1-p := by linarith
  positivity

lemma moquette_atom_add (p : ℝ) (a b k t : ℕ) (u : k ≤ t) :
    moquetteAtom p (a+b) t = moquetteAtom p a k * moquetteAtom p b (t-k) := by
  unfold moquetteAtom
  rw [pow_add]
  conv_lhs =>
    rhs
    rw [← Nat.add_sub_of_le u,pow_add]
  ring

lemma moquette_mass_mul (p : ℝ) (a b t : ℕ) :
    moquetteMass p (a+b) t =
      ∑ i ∈ range (t+1), moquetteMass p a i * moquetteMass p b (t-i) := by
  have h := moquette_split a b t (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [moquetteMass,h,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [moquetteMass,moquetteMass,moquette_atom_add p a b i t (by simpa using hi)]
  ring

lemma moquette_mass_one {p : ℝ} (h : 0 < p) (e : p < 1) :
    HasSum (moquetteMass p 1) 1 := by
  have d : 0 < 1-p := by linarith
  have u := (hasSum_geometric_of_lt_one d.le (by linarith)).mul_left p
  have b : oatWords 1 0 = ∅ := by
    ext w
    simp only [oat_mem,List.length_eq_one_iff,notMem_empty,iff_false]
    rintro ⟨⟨a,rfl⟩,hp⟩
    simp only [taoTupleWeight_cons,taoTupleWeight_nil,add_zero] at hp
    exact a.pos.ne' hp
  rw [← hasSum_nat_add_iff' 1]
  have z : moquetteMass p 1 0 = 0 := by simp [moquetteMass,b]
  simp only [sum_range_one,z,sub_zero]
  rw [show (1:ℝ)=p*(1-(1-p))⁻¹ by rw [sub_sub_cancel,mul_inv_cancel₀ h.ne']]
  refine u.congr_fun fun t => ?_
  let A : ℕ+ := ⟨t+1,by omega⟩
  have eq : oatWords 1 (t+1) = {[A]} := by
    ext w
    rw [oat_mem,List.length_eq_one_iff,mem_singleton]
    constructor
    · rintro ⟨⟨a,rfl⟩,hp⟩
      simp only [taoTupleWeight_cons,taoTupleWeight_nil,add_zero] at hp
      rw [show a=A from Subtype.ext hp]
    · rintro rfl
      exact ⟨⟨A,rfl⟩,rfl⟩
  rw [moquetteMass,eq,card_singleton,Nat.cast_one,mul_one,
    moquetteAtom,pow_one,pow_succ]
  field_simp

lemma moquette_cauchy {g f : ℕ → ℝ} {a b : ℝ}
    (u : HasSum f a) (v : HasSum g b) :
    HasSum (fun t => ∑ i ∈ range (t+1), f i * g (t-i)) (a*b) := by
  rw [← u.tsum_eq,← v.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm u.summable.norm v.summable.norm]
  exact (summable_sum_mul_range_of_summable_mul (summable_mul_of_summable_norm
    u.summable.norm v.summable.norm)).hasSum

lemma moquette_mass_total {p : ℝ} (h : 0 < p) (e : p < 1) (n : ℕ) :
    HasSum (moquetteMass p n) 1 := by
  induction n with
  | zero =>
    refine (hasSum_ite_eq 0 (1:ℝ)).congr_fun fun t => ?_
    rw [moquetteMass,oat_word_zero]
    split <;> simp_all [moquetteAtom]
  | succ n ih =>
    have u := moquette_cauchy ih (moquette_mass_one h e)
    rw [one_mul] at u
    exact u.congr_fun (moquette_mass_mul p n 1)

end CollatzConjecture.Ceiling.ConditionalTritProduct

namespace CollatzConjecture.Ceiling.ConditionalTritProduct
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation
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

noncomputable def moquetteSlice (ζ : ℂ) (p : ℝ) (n k t : ℕ) :=
  moquetteAtom p n t * moquetteEnergy ζ n k t

/-- Average squared conditional bias for digit k+1, retaining the exact
binary total. The power-of-two denominator is fixed on each slice. -/
noncomputable def moquetteF (ζ : ℂ) (p : ℝ) (n k : ℕ) :=
  ∑' t, moquetteSlice ζ p n k t

lemma moquette_slice_nonneg (h : 0 < p) (e : p < 1) (ζ : ℂ) (n k t : ℕ) :
    0 ≤ moquetteSlice ζ p n k t :=
  mul_nonneg (moquette_atom_pos h e n t).le (moquette_energy_nonneg ζ n k t)

lemma moquette_slice_upper (c : ζ^3=1) (h : 0 < p) (e : p < 1) (n k t : ℕ) :
    moquetteSlice ζ p n k t ≤ moquetteMass p n t :=
  mul_le_mul_of_nonneg_left (moquette_energy_card c n k t) (moquette_atom_pos h e n t).le

lemma moquette_summable (c : ζ^3=1) (h : 0 < p) (e : p < 1) (n k : ℕ) :
    Summable (moquetteSlice ζ p n k) :=
  Summable.of_nonneg_of_le (moquette_slice_nonneg h e ζ n k)
    (moquette_slice_upper c h e n k) (moquette_mass_total h e n).summable

lemma moquette_nonneg (h : 0 < p) (e : p < 1) (ζ : ℂ) (n k : ℕ) :
    0 ≤ moquetteF ζ p n k :=
  tsum_nonneg (moquette_slice_nonneg h e ζ n k)

lemma moquette_upper (c : ζ^3=1) (h : 0 < p) (e : p < 1) (n k : ℕ) :
    moquetteF ζ p n k ≤ 1 := by
  have t := moquette_mass_total h e n
  exact ((moquette_summable c h e n k).tsum_le_tsum
    (moquette_slice_upper c h e n k) t.summable).trans_eq t.tsum_eq

/-- Product of the two conditional one-trit energies. Valid for any
geometric bias, including those outside the full entropy regime. -/
theorem moquette_geometric (c : ζ^3=1) (h : 0 < p) (e : p < 1) (a b k : ℕ) :
    moquetteF ζ p (a+b) (a+k) ≤
      moquetteF ζ p a (a+k) * moquetteF ζ p b k := by
  have d := moquette_cauchy (moquette_summable c h e a (a+k)).hasSum
    (moquette_summable c h e b k).hasSum
  refine le_trans ((moquette_summable c h e (a+b) (a+k)).tsum_le_tsum ?_ d.summable)
    (le_of_eq d.tsum_eq)
  intro t
  refine le_trans (mul_le_mul_of_nonneg_left
    (moquette_product (moquette_conj c) (moquette_norm c) a b k t)
    (moquette_atom_pos h e (a+b) t).le) ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => le_of_eq ?_
  rw [moquetteSlice,moquetteSlice,moquette_atom_add p a b i t (by simpa using hi)]
  ring

theorem moquette_mono (c : ζ^3=1) (h : 0 < p) (e : p < 1) (k : ℕ) :
    Antitone (fun n => moquetteF ζ p n (n+k)) := by
  intro i j ij
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ij
  dsimp only
  rw [Nat.add_comm i a,add_assoc]
  exact (moquette_geometric c h e a i (i+k)).trans
    (mul_le_of_le_one_left (moquette_nonneg h e _ _ _) (moquette_upper c h e _ _))

end CollatzConjecture.Ceiling.ConditionalTritProduct
