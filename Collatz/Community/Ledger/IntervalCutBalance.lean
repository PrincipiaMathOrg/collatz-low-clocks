import Collatz.Community.Ledger.UniformForwardLabels
import Collatz.Community.Ledger.RelativeEndpointTripling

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
# Flow across a cut at the square-root scale

For x in [2^k,2^(k+1)), draw an arrow from the component minimum
of x to that of 3*x+2. Keep any interval inside this octave and
split the minima any way. The outgoing count minus the incoming
count is o(2^k / sqrt(k)), uniformly over intervals and splits.

* hickory_true uses the permanent labels.
* hickory_finite uses common free resolutions s_x >= 150*(k+3)
  and any cutoff H(k) tending to infinity on both labels.

Split into even and odd starts exactly, then use two consecutive
binomial averages on the same sequence. Center that sequence at
its limiting label mass using ridge_true_list. Finally transfer
to finite resolution by laburnum_uniform.

This controls the imbalance across a cut. It gives neither
symmetry on each pair nor an upper bound on the common size.
-/

namespace CollatzConjecture.Ceiling.IntervalCutBalance
open Finset Filter Topology InvariantDensity TaoDensity UniformForwardLabels RelativeEndpointTripling CentralParityBit FreeDeletionReserve CallerMinimumCharge BulkComponentLaw WholeOctaveBlocks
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


/-- Membership of the permanent minimum in a finite set. The set
may vary freely with the sample. -/
noncomputable def hickoryCut (A : Finset ℕ) (x : ℕ) : ℝ :=
  if ridgeRoot x ∈ A then 1 else 0

lemma hickory_unit (A : Finset ℕ) (x : ℕ) :
    0 ≤ hickoryCut A x ∧ hickoryCut A x ≤ 1 := by
  unfold hickoryCut
  split <;> simp

lemma hickory_read (A : Finset ℕ) (s b : ℕ) :
    weirRead (fun _ => hickoryCut A) s b = hickoryCut A := by
  funext x
  have t := endive_final (cardamom_eq (cardamom_segment
    (show x < 2^(x+s) from (Nat.le_add_right x s).trans_lt Nat.lt_two_pow_self)
    (Nat.le_add_left s x)))
  simp only [weirRead,hickoryCut,t]

lemma hickory_mean (A : Finset ℕ) (N : ℕ) :
    Av (hickoryCut A) N = ∑ a ∈ A, ridgeRaw N a := by
  unfold Av hickoryCut ridgeRaw
  rw [← sum_div,ridge_sum,sum_boole]

lemma hickory_uniform (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ A : Finset ℕ,
    |Av (hickoryCut A) N - ∑ a ∈ A, ridgeMass a| ≤ ε := by
  filter_upwards [ridge_true_list e] with N h A
  rw [hickory_mean,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (h A)

end CollatzConjecture.Ceiling.IntervalCutBalance

namespace CollatzConjecture.Ceiling.IntervalCutBalance
open Finset Filter Topology InvariantDensity TaoDensity UniformForwardLabels RelativeEndpointTripling CentralParityBit FreeDeletionReserve CallerMinimumCharge BulkComponentLaw WholeOctaveBlocks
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


noncomputable def hickoryLine (A : Finset ℕ) (N i : ℕ) :=
  Av (hickoryCut A) (3^i*N)

lemma hickory_walk :
    ∃ (D : ℕ) (C : ℝ), 2 ≤ D ∧ 0 < C ∧
    ∀ q k N : ℕ, D ≤ q → q ≤ k → 2^(5*k) ≤ N →
    ∀ A : Finset ℕ, |Av (hickoryCut A) N - shoreMean k (hickoryLine A (N/2^k))| ≤
      C/(q:ℝ)^2 := by
  obtain ⟨D,C,d,c,t⟩ := weir_approx 2
  refine ⟨D,C,d,c,fun q k N e a p A => ?_⟩
  have v := t q k (2*k) N 1 0 e a le_rfl p (by decide)
    (fun _ => hickoryCut A) (fun _ x => (hickory_unit A x).1) (fun _ x => (hickory_unit A x).2)
  have l (b c s : ℕ) : weirLine (fun _ => hickoryCut A) s c b = hickoryLine A c := by
    funext j
    rw [weirLine,hickory_read,hickoryLine]
  simpa only [one_mul,hickory_read,l] using v

lemma hickory_step (f : ℕ → ℝ) (ρ : ℝ) (e : 0 ≤ ε) (k : ℕ) (h : ∀ i, |f i - ρ| ≤ ε) :
    Real.sqrt k * |shoreMean (k+1) f - shoreMean k f| ≤ ε := by
  have t := shore_stein (k:=k) (f:=fun i => f i - ρ) (Real.sqrt_nonneg (k:ℝ))
    (by rw [Real.sq_sqrt (by positivity)]; linarith) e (fun i _ => h i)
  simp only [sub_sub_sub_cancel_right,shore_mean_sub] at t
  rw [shore_mean_step,show (shoreMean k f + shoreMean k (fun j => f (j+1)))/2 - shoreMean k f =
    (shoreMean k (fun j => f (j+1))-shoreMean k f)/2 by ring,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2),← mul_div_assoc]
  linarith only [t]

end CollatzConjecture.Ceiling.IntervalCutBalance

namespace CollatzConjecture.Ceiling.IntervalCutBalance
open Finset Filter Topology InvariantDensity TaoDensity UniformForwardLabels RelativeEndpointTripling CentralParityBit FreeDeletionReserve CallerMinimumCharge BulkComponentLaw WholeOctaveBlocks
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


lemma hickory_triangle {U V X Y C B W : ℝ} (p : 0 ≤ W)
    (a : |X-U| ≤ C) (b : |Y-V| ≤ C) (h : W*|V-U| ≤ B) :
    W*|Y-X| ≤ B+2*W*C := by
  have v : |Y-X| ≤ |V-U| + |Y-V| + |X-U| := by
    refine le_trans (abs_sub_le Y U X) ?_
    have d := abs_sub_le Y V U
    rw [abs_sub_comm U X]
    linarith only [d]
  have i : |Y-X| ≤ |V-U|+2*C := by linarith
  linarith only [h,mul_le_mul_of_nonneg_left i p]

lemma hickory_gradient :
    ∃ (D : ℕ) (C : ℝ), 2 ≤ D ∧ 0 < C ∧
    ∀ q N : ℕ, D ≤ q → 2^(5*(q+1)) ≤ N →
    ∀ A : Finset ℕ, ∀ δ : ℝ, 0 < δ →
      (∀ m ≥ N/2^q, |Av (hickoryCut A) m - ∑ a ∈ A, ridgeMass a| ≤ δ) →
      Real.sqrt q * |Av (hickoryCut A) (2*N) - Av (hickoryCut A) N| ≤
        δ + 2*Real.sqrt q*(C/(q:ℝ)^2) := by
  obtain ⟨D,C,d,c,t⟩ := hickory_walk
  refine ⟨D,C,d,c,fun q N e h A δ p g => ?_⟩
  have v := t q q N e le_rfl ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 5*q ≤ 5*(q+1) by omega)).trans h) A
  have w := t q (q+1) (2*N) e (Nat.le_succ _) (by omega) A
  rw [pow_succ' 2 q,Nat.mul_div_mul_left _ _ (by decide)] at w
  have l := hickory_step (hickoryLine A (N/2^q)) _ p.le q
    (fun j => g _ (Nat.le_mul_of_pos_left _ (by positivity)))
  exact hickory_triangle (Real.sqrt_nonneg _) v w l

end CollatzConjecture.Ceiling.IntervalCutBalance

namespace CollatzConjecture.Ceiling.IntervalCutBalance
open Finset Filter Topology InvariantDensity TaoDensity UniformForwardLabels RelativeEndpointTripling CentralParityBit FreeDeletionReserve CallerMinimumCharge BulkComponentLaw WholeOctaveBlocks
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


lemma hickory_error (c : 0 < C) (e : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, 2*Real.sqrt q*(C/(q:ℝ)^2) < ε := by
  obtain ⟨L,h⟩ := exists_nat_gt (2*C/ε)
  filter_upwards [eventually_ge_atTop (L+1)] with q a
  have v : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have w : 0 < (q:ℝ) := by linarith
  have f : 2*C/ε < (q:ℝ) := h.trans_le (Nat.cast_le.mpr (by omega))
  have g : 2*C < ε*q := by rw [mul_comm ε];exact (div_lt_iff₀ e).mp f
  have y : Real.sqrt (q:ℝ) ≤ q :=
    (Real.sqrt_le_iff).mpr ⟨w.le,by nlinarith⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left y (by norm_num : (0:ℝ) ≤ 2)) (by positivity)) ?_
  field_simp
  linarith only [g]

theorem hickory_flat (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ N ≥ 2^k, ∀ A : Finset ℕ,
    Real.sqrt k * |Av (hickoryCut A) (2*N) - Av (hickoryCut A) N| < ε := by
  obtain ⟨D,C,_,c,w⟩ := hickory_gradient
  have y : 0 < ε/8 := by positivity
  obtain ⟨L,t⟩ := eventually_atTop.mp (hickory_uniform y)
  obtain ⟨K,b⟩ := eventually_atTop.mp (hickory_error c y)
  filter_upwards [eventually_ge_atTop (10*(D+K+L+4))] with k a N z A
  let q := k/10
  have u : 5*(q+1) ≤ k := by unfold q;omega
  have v : 2^(5*(q+1)) ≤ N := (Nat.pow_le_pow_right (by decide) u).trans z
  have h : L ≤ N/2^q := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    calc
      _ ≤ 2^q * 2^q := Nat.mul_le_mul_right _ (le_trans
        (show L ≤ q by unfold q;omega) Nat.lt_two_pow_self.le)
      _ ≤ N := by rw [← pow_add];exact (Nat.pow_le_pow_right (by decide) (by omega)).trans v
  have r := w q N (by unfold q;omega) v A _ y (fun m f => t m (h.trans f) A)
  have l : Real.sqrt k ≤ 4 * Real.sqrt q := by
    refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact_mod_cast (show k ≤ 4^2*q by unfold q;omega)
  have d := b q (by unfold q;omega)
  have g := mul_le_mul_of_nonneg_right l (abs_nonneg
    (Av (hickoryCut A) (2*N) - Av (hickoryCut A) N))
  linarith only [g,r,d]

end CollatzConjecture.Ceiling.IntervalCutBalance

namespace CollatzConjecture.Ceiling.IntervalCutBalance
open Finset Filter Topology InvariantDensity TaoDensity UniformForwardLabels RelativeEndpointTripling CentralParityBit FreeDeletionReserve CallerMinimumCharge BulkComponentLaw WholeOctaveBlocks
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


noncomputable def hickoryCurrent (A : Finset ℕ) (x : ℕ) :=
  hickoryCut A x - hickoryCut A (3*x+2)

lemma hickory_split (A : Finset ℕ) (N : ℕ) :
    (∑ x ∈ range (2*N), hickoryCut A x) =
      (∑ x ∈ range N, hickoryCut A x) + (∑ x ∈ range N, hickoryCut A (3*x+2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have u := weir_even (fun _ => hickoryCut A) 0 0 N
    have v := weir_odd (fun _ => hickoryCut A) 0 0 N
    simp only [hickory_read] at u v
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,sum_range_succ,u,v]
    ring

lemma hickory_sum (A : Finset ℕ) (p : 0 < N) :
    ∑ x ∈ range N, hickoryCurrent A x =
      2*(N:ℝ)*(Av (hickoryCut A) N - Av (hickoryCut A) (2*N)) := by
  unfold hickoryCurrent Av
  rw [hickory_split,sum_sub_distrib,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

end CollatzConjecture.Ceiling.IntervalCutBalance

namespace CollatzConjecture.Ceiling.IntervalCutBalance
open Finset Filter Topology InvariantDensity TaoDensity UniformForwardLabels RelativeEndpointTripling CentralParityBit FreeDeletionReserve CallerMinimumCharge BulkComponentLaw WholeOctaveBlocks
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


lemma hickory_prefix (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ N ∈ Icc (2^k) (2^(k+1)), ∀ A : Finset ℕ,
      Real.sqrt k * |∑ x ∈ range N, hickoryCurrent A x| < ε*2^k := by
  filter_upwards [hickory_flat (by positivity : 0 < ε/4)] with k h N i A
  obtain ⟨a,b⟩ := mem_Icc.mp i
  have p := lt_of_lt_of_le (by positivity) a
  rw [hickory_sum A p,abs_mul,abs_of_pos (by positivity : 0 < 2*(N:ℝ)),
    mul_left_comm,abs_sub_comm]
  refine (mul_lt_mul_of_pos_left (h N a A) (by positivity : 0 < 2*(N:ℝ))).trans_le ?_
  have z : (N:ℝ) ≤ 2*2^k := by rw [pow_succ'] at b;exact_mod_cast b
  nlinarith only [mul_le_mul_of_nonneg_right z e.le]

/-- Every cut in any subinterval has an imbalance o(2^k/sqrt(k)).
The finite list and the endpoints may depend on the data. -/
theorem hickory_band (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L N, 2^k ≤ L → L ≤ N → N ≤ 2^(k+1) →
    ∀ A : Finset ℕ, Real.sqrt k * |∑ x ∈ Ico L N, hickoryCurrent A x| < ε*2^k := by
  filter_upwards [hickory_prefix (by positivity : 0 < ε/2)] with k h L N l u b A
  have r := h L (mem_Icc.mpr ⟨l,u.trans b⟩) A
  have t := h N (mem_Icc.mpr ⟨l.trans u,b⟩) A
  rw [sum_Ico_eq_sub _ u]
  refine (mul_le_mul_of_nonneg_left (abs_sub ..) (Real.sqrt_nonneg _)).trans_lt ?_
  linarith only [r,t]

end CollatzConjecture.Ceiling.IntervalCutBalance

namespace CollatzConjecture.Ceiling.IntervalCutBalance
open Finset Filter Topology InvariantDensity TaoDensity UniformForwardLabels RelativeEndpointTripling CentralParityBit FreeDeletionReserve CallerMinimumCharge BulkComponentLaw WholeOctaveBlocks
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


def HickoryOut (A : Finset ℕ) (L N x a b : ℕ) :=
  x ∈ Ico L N ∧ a ∈ A ∧ b ∉ A

def HickoryIn (A : Finset ℕ) (L N x a b : ℕ) :=
  x ∈ Ico L N ∧ b ∈ A ∧ a ∉ A

lemma hickory_difference (L N x : ℕ) (A : Finset ℕ) :
    (if ridgeRoot x ≠ ridgeRoot (3*x+2) ∧
        HickoryOut A L N x (ridgeRoot x) (ridgeRoot (3*x+2)) then (1:ℝ) else 0) -
    (if ridgeRoot x ≠ ridgeRoot (3*x+2) ∧
        HickoryIn A L N x (ridgeRoot x) (ridgeRoot (3*x+2)) then (1:ℝ) else 0) =
    if x ∈ Ico L N then hickoryCurrent A x else 0 := by
  by_cases b : ridgeRoot x = ridgeRoot (3*x+2)
  · simp [b,hickoryCurrent,hickoryCut]
  by_cases i : x ∈ Ico L N
  · by_cases w : ridgeRoot x ∈ A <;> by_cases y : ridgeRoot (3*x+2) ∈ A <;>
      simp [i,b,w,y,HickoryIn,HickoryOut,hickoryCurrent,hickoryCut]
  simp [i,HickoryIn,HickoryOut]

lemma hickory_identity (v : 2^k ≤ L) (w : N ≤ 2^(k+1)) (A : Finset ℕ) :
    ((laburnumTrue k (HickoryOut A L N)).card:ℝ) -
        (laburnumTrue k (HickoryIn A L N)).card =
      ∑ x ∈ Ico L N, hickoryCurrent A x := by
  have t : Ico L N ⊆ inputRow k :=
    fun x i => mem_Ico.mpr ⟨v.trans (mem_Ico.mp i).1,(mem_Ico.mp i).2.trans_le w⟩
  simp only [laburnumTrue,← sum_boole,← sum_sub_distrib,hickory_difference]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr t]

end CollatzConjecture.Ceiling.IntervalCutBalance

namespace CollatzConjecture.Ceiling.IntervalCutBalance
open Finset Filter Topology InvariantDensity TaoDensity UniformForwardLabels RelativeEndpointTripling CentralParityBit FreeDeletionReserve CallerMinimumCharge BulkComponentLaw WholeOctaveBlocks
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


theorem hickory_true (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L N, 2^k ≤ L → L ≤ N → N ≤ 2^(k+1) →
    ∀ A : Finset ℕ,
    |laburnumMass k (laburnumTrue k (HickoryOut A L N)) -
     laburnumMass k (laburnumTrue k (HickoryIn A L N))| < ε := by
  filter_upwards [hickory_band e] with k h L N l u b A
  unfold laburnumMass
  rw [← sub_div,← mul_sub,hickory_identity l b A,abs_div,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (by positivity : 0 < (2:ℝ)^k),
    div_lt_iff₀ (by positivity)]
  exact h L N l u b A

theorem hickory_finite (e : 0 < ε) :
    ∃ H : ℕ, ∀ᶠ k : ℕ in atTop, ∀ R ≥ H, ∀ L N, 2^k ≤ L → L ≤ N → N ≤ 2^(k+1) →
    ∀ u : ℕ → ℕ, (∀ x ∈ inputRow k, 150*(k+3) ≤ u x) →
    ∀ A : Finset ℕ,
    |laburnumMass k (laburnumRead k R u (HickoryOut A L N)) -
     laburnumMass k (laburnumRead k R u (HickoryIn A L N))| < ε := by
  have b : 0 < ε/3 := by positivity
  obtain ⟨H,d⟩ := laburnum_uniform b
  refine ⟨H,?_⟩
  filter_upwards [d,hickory_true b] with k y g R w L N l p q u j A
  have f := abs_lt.mp (g L N l p q A)
  have t := abs_lt.mp (y R w u j (HickoryOut A L N))
  have v := abs_lt.mp (y R w u j (HickoryIn A L N))
  rw [abs_lt]
  constructor <;> linarith only [f.1,f.2,t.1,t.2,v.1,v.2]

end CollatzConjecture.Ceiling.IntervalCutBalance
