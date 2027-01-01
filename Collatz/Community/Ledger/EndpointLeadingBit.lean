import Collatz.Community.Ledger.PairMergeRate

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
Endpoint information about the leading bit at two consecutive dates

For 2N positive starts compare the variation between endpoint histograms at
r and r+1 with the imbalance between the lower and upper halves at date r.
Any integer labeling of the endpoints is allowed, including an observation
of an arbitrarily long future window. PairMergeRate bounds the difference
by the parity imbalance, uniformly in the chosen label and list.

* pinstripe_parity and pinstripe_compare give finite square-root rates.
* pinstripe_iff identifies limits of these two normalized statistics.
* pinstripe_best gives the optimal decoding score.
* pinstripe_bit_limit applies to an endpoint plus one bit of age.
  Thanks to Alfred Rossi for the age observation in response to
  n-b351f065ea on Principia. The age bit and suffix window are refinements.
  pinstripe_suffix bounds when shortening the history affects that bit.

This proves the finite transfer and its limit only. The singularity argument
connecting the leading bit to escape or a foreign cycle is separate.
No sublinear imbalance estimate is assumed or asserted.
-/

namespace CollatzConjecture.Ceiling.EndpointLeadingBit
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


/-- The histogram of the first N labels, in real counts. -/
noncomputable def pinstripeCount (N : ℕ) (g : ℕ → ℕ) (y : ℕ) : ℝ :=
  ∑ i ∈ range N, bitMark (g i = y)

lemma pinstripe_card (N : ℕ) (g : ℕ → ℕ) (y : ℕ) :
    pinstripeCount N g y = (#((range N).filter (fun i => g i = y)):ℝ) :=
  marked_card .. 

lemma pinstripe_one (S : Finset ℕ) (x : ℕ) :
    ∑ y ∈ S, bitMark (x = y) ≤ 1 := by
  rw [marked_card]
  have h : S.filter (fun y => x = y) ⊆ {x} := by
    intro y p
    exact mem_singleton.mpr (mem_filter.mp p).2.symm
  simpa using Nat.cast_le (α:=ℝ) |>.mpr (card_le_card h)

lemma pinstripe_two (S : Finset ℕ) (x z : ℕ) :
    ∑ y ∈ S, |bitMark (x = y) - bitMark (z = y)| ≤ 2 * bitMark (x ≠ z) := by
  by_cases b : x = z
  · subst z
    simp only [sub_self,abs_zero,sum_const_zero]
    exact mul_nonneg (by norm_num) (bit_bounds _).1
  rw [show bitMark (x ≠ z)=1 by simp [bitMark,b],mul_one]
  have h : ∑ y ∈ S, |bitMark (x = y) - bitMark (z = y)| ≤
      ∑ y ∈ S, (bitMark (x = y) + bitMark (z = y)) := by
    refine sum_le_sum fun y p => ?_
    simpa [abs_of_nonneg (bit_bounds _).1] using abs_sub (bitMark (x=y)) (bitMark (z=y))
  rw [sum_add_distrib] at h
  linarith only [h,pinstripe_one S x,pinstripe_one S z]

lemma pinstripe_price (S : Finset ℕ) (N : ℕ) (g h : ℕ → ℕ) :
    ∑ y ∈ S, |pinstripeCount N g y - pinstripeCount N h y| ≤
      2 * ∑ i ∈ range N, bitMark (g i ≠ h i) := by
  unfold pinstripeCount
  simp only [← sum_sub_distrib]
  refine (sum_le_sum fun y _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun i _ => pinstripe_two S (g i) (h i)

end CollatzConjecture.Ceiling.EndpointLeadingBit

namespace CollatzConjecture.Ceiling.EndpointLeadingBit
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


/-- Counts of labels read at true shortcut endpoints on positive starts through N. -/
noncomputable def pinstripeAt (label : ℕ → ℕ) (N r : ℕ) :=
  pinstripeCount N (fun i => label (T^[r] (i+1)))

noncomputable def pinstripeEven (label : ℕ → ℕ) (N r : ℕ) :=
  pinstripeCount N (fun i => label (T^[r] (2*i+2)))

noncomputable def pinstripeOdd (label : ℕ → ℕ) (N r : ℕ) :=
  pinstripeCount N (fun i => label (T^[r] (2*i+1)))

lemma pinstripe_pairs (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (2*N), f i = (∑ i ∈ range N, f (2*i+1)) + ∑ i ∈ range N, f (2*i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,sum_range_succ]
    ring

lemma pinstripe_split (label : ℕ → ℕ) (N r y : ℕ) :
    pinstripeAt label (2*N) r y = pinstripeEven label N r y + pinstripeOdd label N r y := by
  unfold pinstripeAt pinstripeEven pinstripeOdd pinstripeCount
  rw [pinstripe_pairs]

lemma pinstripe_half (label : ℕ → ℕ) (N r : ℕ) : pinstripeEven label N (r+1) = pinstripeAt label N r := by
  apply congrArg (pinstripeCount N)
  funext i
  have e : T (2*i+2) = i+1 := by
    simp [T,Nat.even_iff]
  rw [Function.iterate_succ_apply,e]

/-- Difference of half-sample counts indexed by endpoints. -/
noncomputable def pinstripeLead (label : ℕ → ℕ) (N r y : ℕ) :=
  2*pinstripeAt label N r y - pinstripeAt label (2*N) r y

/-- Literal half split of the sample through 2N. -/
lemma pinstripe_lead (label : ℕ → ℕ) (N r y : ℕ) :
    pinstripeLead label N r y = pinstripeAt label N r y -
      pinstripeCount N (fun i => label (T^[r] (N+i+1))) y := by
  unfold pinstripeLead pinstripeAt pinstripeCount
  rw [two_mul N,sum_range_add]
  ring

lemma pinstripe_change (label : ℕ → ℕ) (N r y : ℕ) :
    pinstripeLead label N r y - (pinstripeAt label (2*N) (r+1) y - pinstripeAt label (2*N) r y) =
      pinstripeEven label N (r+1) y - pinstripeOdd label N (r+1) y := by
  rw [pinstripeLead,pinstripe_split label N (r+1),pinstripe_half]
  ring

end CollatzConjecture.Ceiling.EndpointLeadingBit

namespace CollatzConjecture.Ceiling.EndpointLeadingBit
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


lemma pinstripe_pay (label : ℕ → ℕ) (a : k ≤ r) (x y : ℕ) {j : ℕ} :
    bitMark (label (T^[r] y) ≠ label (T^[r] x)) ≤ bitMark (¬ Aligned j k x y) := by
  by_cases b : Aligned j k x y
  · have c : T^[r] y = T^[r] x := by
      conv_lhs => rw [← Nat.sub_add_cancel a,Function.iterate_add_apply]
      conv_rhs => rw [← Nat.sub_add_cancel a,Function.iterate_add_apply]
      exact congrArg (T^[r-k]) b.1
    simp [bitMark,c,b]
  rw [bitMark,bitMark,ite_eq_left b]
  split <;> norm_num

def PinstripeParity (C : ℝ) :=
  ∀ (label : ℕ → ℕ), ∀ k N r : ℕ, k ≤ r → ∀ S : Finset ℕ,
    Real.sqrt ((k:ℝ)+1) * (∑ y ∈ S, |pinstripeEven label N r y - pinstripeOdd label N r y|) ≤
      C*(N+2^k)

/-- Uniform parity erasure at the true endpoint. -/
theorem pinstripe_parity : ∃ C : ℝ, 0 < C ∧ PinstripeParity C := by
  obtain ⟨C,c,f⟩ := finite_shift_rate
  refine ⟨4*C,by linarith,?_⟩
  intro label k N r a S
  let g := fun x => bitMark (¬ Aligned 0 k x (x+1))
  have b : Real.sqrt ((k:ℝ)+1) * ∑ x ∈ range (2*N), g x ≤ C*(2*N+2^k) := by
    simpa [g] using f k (2*N) 1 0 (by norm_num)
  rw [pinstripe_pairs g N] at b
  have v := sum_nonneg (s:=range N) (f:=fun i => g (2*i)) (fun _ _ => (bit_bounds _).1)
  have p := pinstripe_price S N (fun i => label (T^[r] (2*i+2))) (fun i => label (T^[r] (2*i+1)))
  have h : ∑ i ∈ range N, bitMark (label (T^[r] (2*i+2)) ≠ label (T^[r] (2*i+1))) ≤
      ∑ i ∈ range N, g (2*i+1) :=
    sum_le_sum fun i _ => pinstripe_pay label (j:=0) a (2*i+1) (2*i+2)
  have z := p.trans (mul_le_mul_of_nonneg_left h (by norm_num))
  unfold pinstripeEven pinstripeOdd
  refine (mul_le_mul_of_nonneg_left z (Real.sqrt_nonneg _)).trans ?_
  have e := mul_nonneg (Real.sqrt_nonneg ((k:ℝ)+1)) v
  have l : 0 ≤ C*(2:ℝ)^k := by positivity
  linarith only [e,l,b]

end CollatzConjecture.Ceiling.EndpointLeadingBit

namespace CollatzConjecture.Ceiling.EndpointLeadingBit
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


/-- Unnormalized leading bit imbalance. At sample size 2^(m+1),
put N=2^m. -/
noncomputable def pinstripeGap (label : ℕ → ℕ) (N r : ℕ) (S : Finset ℕ) :=
  ∑ y ∈ S, |pinstripeLead label N r y|

/-- Unnormalized L1 distance between the endpoint histograms at
two consecutive dates on the same starts. -/
noncomputable def pinstripeStep (label : ℕ → ℕ) (N r : ℕ) (S : Finset ℕ) :=
  ∑ y ∈ S, |pinstripeAt label N (r+1) y - pinstripeAt label N r y|

lemma pinstripe_abs (label : ℕ → ℕ) (a : PinstripeParity C) (h : k ≤ r+1) (N : ℕ) (S : Finset ℕ) :
    Real.sqrt ((k:ℝ)+1) * |pinstripeGap label N r S - pinstripeStep label (2*N) r S| ≤
      C*(N+2^k) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) (a label k N (r+1) h S)
  unfold pinstripeGap pinstripeStep
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← pinstripe_change]
  exact abs_abs_sub_abs_le _ _

/-- All sample sizes and all choices of endpoint list. -/
theorem pinstripe_compare : ∃ C : ℝ, 0 < C ∧ ∀ (label : ℕ → ℕ), ∀ k N r : ℕ, k ≤ r+1 → ∀ S : Finset ℕ,
    Real.sqrt ((k:ℝ)+1) * |pinstripeGap label N r S - pinstripeStep label (2*N) r S| ≤
      C*(N+2^k) := by
  obtain ⟨C,c,f⟩ := pinstripe_parity
  exact ⟨C,c,fun label _ N _ h S => pinstripe_abs label f h N S⟩

lemma pinstripe_scale (label : ℕ → ℕ) (a : PinstripeParity C) (h : m ≤ r+1) (S : Finset ℕ) :
    |pinstripeGap label (2^m) r S / (2:ℝ)^(m+1) -
      pinstripeStep label (2^(m+1)) r S / (2:ℝ)^(m+1)| ≤ C / Real.sqrt ((m:ℝ)+1) := by
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(m+1)),
    div_le_div_iff₀ (by positivity) (by positivity),mul_comm]
  have v := pinstripe_abs label a h (2^m) S
  rw [pow_succ' (2:ℕ)]
  push_cast at v
  exact v.trans_eq (by rw [pow_succ',two_mul])

end CollatzConjecture.Ceiling.EndpointLeadingBit

namespace CollatzConjecture.Ceiling.EndpointLeadingBit
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


/-- Work on any list of endpoints. Taking the image union gives
all endpoints with nonzero counts. -/
def pinstripeList (label : ℕ → ℕ) (N r : ℕ) :=
  ((range N).image (fun i => label (T^[r] (i+1)))) ∪ ((range N).image (fun i => label (T^[r+1] (i+1))))

variable {R : ℕ → ℕ} {S : ℕ → Finset ℕ}

/-- The two normalized statistics differ by a quantity tending to
zero. Both may be tested on a varying finite list. -/
theorem pinstripe_limit (read : ℕ → ℕ → ℕ) (p : ∀ᶠ m in atTop, m ≤ R m+1) (S : ℕ → Finset ℕ) :
    Tendsto (fun m => pinstripeGap (read m) (2^m) (R m) (S m) / (2:ℝ)^(m+1) -
      pinstripeStep (read m) (2^(m+1)) (R m) (S m) / (2:ℝ)^(m+1)) atTop (𝓝 0) := by
  obtain ⟨C,c,f⟩ := pinstripe_parity
  have v : Tendsto (fun m : ℕ => C / Real.sqrt ((m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  refine squeeze_zero_norm' ?_ v
  filter_upwards [p] with m h
  rw [Real.norm_eq_abs]
  exact pinstripe_scale (read m) f h _

theorem pinstripe_iff (read : ℕ → ℕ → ℕ) (p : ∀ᶠ m in atTop, m ≤ R m+1) (S : ℕ → Finset ℕ) (X : ℝ) :
    Tendsto (fun m => pinstripeGap (read m) (2^m) (R m) (S m) / (2:ℝ)^(m+1)) atTop (𝓝 X) ↔
    Tendsto (fun m => pinstripeStep (read m) (2^(m+1)) (R m) (S m) / (2:ℝ)^(m+1)) atTop (𝓝 X) := by
  have u := pinstripe_limit read p S
  constructor
  · intro l
    have h := l.sub u
    rw [sub_zero] at h
    exact h.congr fun _ => sub_sub_cancel ..
  intro l
  have h := u.add l
  rw [zero_add] at h
  exact h.congr fun _ => sub_add_cancel ..

end CollatzConjecture.Ceiling.EndpointLeadingBit

namespace CollatzConjecture.Ceiling.EndpointLeadingBit
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


/-- The correctness score of a decoder answering "lower half"
on P, restricted to endpoint list S. -/
noncomputable def pinstripeCorrect (label : ℕ → ℕ) (N r : ℕ) (S : Finset ℕ) (P : ℕ → Prop) : ℝ :=
  ∑ y ∈ S, if P y then pinstripeAt label N r y else pinstripeAt label (2*N) r y - pinstripeAt label N r y

lemma pinstripe_decoder (label : ℕ → ℕ) (N r : ℕ) (S : Finset ℕ) (P : ℕ → Prop) :
    2*pinstripeCorrect label N r S P ≤ (∑ y ∈ S, pinstripeAt label (2*N) r y) + pinstripeGap label N r S := by
  rw [pinstripeCorrect,pinstripeGap,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y p => ?_
  rw [pinstripeLead]
  split
  · linarith only [le_abs_self (2*pinstripeAt label N r y - pinstripeAt label (2*N) r y)]
  linarith only [neg_le_abs (2*pinstripeAt label N r y - pinstripeAt label (2*N) r y)]

lemma pinstripe_majority (label : ℕ → ℕ) (N r : ℕ) (S : Finset ℕ) :
    2*pinstripeCorrect label N r S (fun y => 0 ≤ pinstripeLead label N r y) =
      (∑ y ∈ S, pinstripeAt label (2*N) r y) + pinstripeGap label N r S := by
  rw [pinstripeCorrect,pinstripeGap,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun y p => ?_
  by_cases a : 0 ≤ pinstripeLead label N r y
  · rw [ite_eq_left a,abs_of_nonneg a,pinstripeLead]
    ring
  rw [ite_eq_right a,abs_of_neg (not_le.mp a),pinstripeLead]
  ring

lemma pinstripe_total (label : ℕ → ℕ) (N r : ℕ) :
    ∑ y ∈ pinstripeList label N r, pinstripeAt label N r y = (N:ℝ) := by
  unfold pinstripeAt pinstripeCount
  rw [sum_comm]
  have v (x : ℕ) (p : x ∈ range N) :
      ∑ y ∈ pinstripeList label N r, bitMark (label (T^[r] (x+1)) = y) = 1 := by
    have e : label (T^[r] (x+1)) ∈ pinstripeList label N r :=
      mem_union_left _ (mem_image_of_mem _ p)
    rw [marked_card,show (pinstripeList label N r).filter (fun y => label (T^[r] (x+1)) = y)
        = {label (T^[r] (x+1))} from by
          ext y
          simp only [mem_filter,mem_singleton]
          exact ⟨fun h => h.2.symm,by rintro rfl;exact ⟨e,rfl⟩⟩]
    simp
  rw [sum_congr rfl v]
  simp

end CollatzConjecture.Ceiling.EndpointLeadingBit

namespace CollatzConjecture.Ceiling.EndpointLeadingBit
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


/-- The best possible lower/upper prediction on the full sample. -/
theorem pinstripe_best (label : ℕ → ℕ) (N r : ℕ) :
    IsGreatest (Set.range (pinstripeCorrect label N r (pinstripeList label (2*N) r)))
      (N + pinstripeGap label N r (pinstripeList label (2*N) r) / 2) := by
  constructor
  · refine ⟨fun y => 0 ≤ pinstripeLead label N r y,?_⟩
    have h := pinstripe_majority label N r (pinstripeList label (2*N) r)
    rw [pinstripe_total] at h
    push_cast at h
    linarith only [h]
  rintro _ ⟨P,rfl⟩
  have h := pinstripe_decoder label N r (pinstripeList label (2*N) r) P
  rw [pinstripe_total] at h
  push_cast at h
  linarith only [h]

/-- Comparison with an arbitrarily long observation window starting
after K m shortcut steps. -/
theorem pinstripe_window (read : ℕ → ℕ → ℕ) (K : ℕ → ℕ)
    (p : Tendsto K atTop atTop) (b : ∀ᶠ m in atTop, K m ≤ m) (S : ℕ → Finset ℕ) :
    Tendsto (fun m => pinstripeGap (read m) (2^m) (K m) (S m) / (2:ℝ)^(m+1) -
      pinstripeStep (read m) (2^(m+1)) (K m) (S m) / (2:ℝ)^(m+1)) atTop (𝓝 0) := by
  obtain ⟨C,c,f⟩ := pinstripe_parity
  have v : Tendsto (fun m : ℕ => C / Real.sqrt ((m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  refine squeeze_zero_norm' ?_ (v.comp p)
  filter_upwards [b] with m h
  rw [Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(m+1)),
    Function.comp_apply,div_le_div_iff₀ (by positivity) (by positivity),mul_comm]
  have z := pinstripe_abs (read m) f (Nat.le_succ (K m)) (2^m) (S m)
  rw [pow_succ' (2:ℕ)]
  push_cast at z
  refine z.trans (mul_le_mul_of_nonneg_left ?_ c.le)
  rw [pow_succ',two_mul]
  exact add_le_add le_rfl (pow_le_pow_right₀ (by norm_num) h)

end CollatzConjecture.Ceiling.EndpointLeadingBit

namespace CollatzConjecture.Ceiling.EndpointLeadingBit
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


/-- How long ago the present endpoint was first seen, in a
window of length t. The initial site has date zero. -/
def pinstripeAges (t x : ℕ) :=
  (range (t+1)).filter fun i => T^[t-i] x = T^[t] x

def pinstripeAge (t x : ℕ) := (pinstripeAges t x).sup id

/-- A fixed binary reading of age. No logarithms or fractional
parts need to be evaluated on the sample. -/
def PinstripeBit (a : ℕ) : Prop :=
  ∃ j ≤ a, 3^j ≤ 2^a ∧ 2^a < 2*3^j

noncomputable def pinstripeLabel (t x : ℕ) :=
  if T^[t] x ≤ 2 then 0 else
    2*T^[t] x + if PinstripeBit (pinstripeAge t x) then 1 else 0

lemma pinstripe_age_mem :
    i ∈ pinstripeAges t x ↔ i ≤ t ∧ T^[t-i] x = T^[t] x := by
  simp [pinstripeAges]

lemma pinstripe_inside (q : i ≤ t) :
    i ∈ pinstripeAges (k+t) x ↔ i ∈ pinstripeAges t (T^[k] x) := by
  rw [pinstripe_age_mem,pinstripe_age_mem,
    show k+t-i=t-i+k by omega,show k+t=t+k by omega,
    Function.iterate_add_apply,Function.iterate_add_apply]
  simp [q,show i ≤ t+k by omega]

lemma pinstripe_window_eq (h : ∀ i < k, T^[i] x ≠ T^[k+t] x) :
    pinstripeLabel (k+t) x = pinstripeLabel t (T^[k] x) := by
  have b : pinstripeAges (k+t) x = pinstripeAges t (T^[k] x) := by
    ext i
    by_cases q : i ≤ t
    · exact pinstripe_inside q
    rw [pinstripe_age_mem,pinstripe_age_mem]
    constructor
    · rintro ⟨p,v⟩
      exact False.elim (h (k+t-i) (by omega) v)
    exact fun p => False.elim (q p.1)
  have e : T^[k+t] x = T^[t] (T^[k] x) := by rw [Nat.add_comm,Function.iterate_add_apply]
  unfold pinstripeLabel pinstripeAge
  rw [b,e]

lemma pinstripe_floor (i x : ℕ) : x ≤ 2^i*T^[i] x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply,pow_succ',Nat.mul_assoc]
    have h : x ≤ 2*T x := by
      simp only [T,Nat.even_iff]
      split <;> omega
    exact h.trans (Nat.mul_le_mul_left 2 (ih _))

end CollatzConjecture.Ceiling.EndpointLeadingBit

namespace CollatzConjecture.Ceiling.EndpointLeadingBit
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


/-- The suffix and full-history labels agree except possibly for small
starts or returns to a large periodic endpoint. -/
theorem pinstripe_suffix (q : 2^k*L < x)
    (b : T^[k+t] x ≤ L ∨ ∀ j : ℕ, 0 < j → T^[j] (T^[k+t] x) ≠ T^[k+t] x) :
    pinstripeLabel (k+t) x = pinstripeLabel t (T^[k] x) := by
  refine pinstripe_window_eq fun i p h => ?_
  rcases b with b|b
  · have g : T^[i] x ≤ L := h.le.trans b
    exact (q.not_ge ((pinstripe_floor i x).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) p.le) g)))
  refine b (k+t-i) (by omega) ?_
  conv_lhs => rw [← h]
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]

/-- Use a suffix beginning at floor(m/2) for the sample of 2^(m+1)
starts. The endpoint and its one age bit are read after a total
of 8*(m+1) steps and compared with one step later. -/
noncomputable def pinstripeRead (m : ℕ) :=
  pinstripeLabel (8*(m+1) - m/2)

noncomputable def pinstripeFull (m : ℕ) :=
  pinstripeList (pinstripeRead m) (2^(m+1)) (m/2)

noncomputable def pinstripeValue (m : ℕ) :=
  pinstripeGap (pinstripeRead m) (2^m) (m/2) (pinstripeFull m) / (2:ℝ)^(m+1)

noncomputable def pinstripeMotion (m : ℕ) :=
  pinstripeStep (pinstripeRead m) (2^(m+1)) (m/2) (pinstripeFull m) / (2:ℝ)^(m+1)

theorem pinstripe_bit_limit :
    Tendsto (fun m => pinstripeValue m - pinstripeMotion m) atTop (𝓝 0) := by
  exact pinstripe_window pinstripeRead (fun m => m/2)
    (tendsto_atTop.2 fun n => eventually_atTop.2 ⟨2*n,fun m h => by omega⟩)
    (Eventually.of_forall fun _ => Nat.div_le_self _ _) pinstripeFull

end CollatzConjecture.Ceiling.EndpointLeadingBit
