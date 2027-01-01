import Collatz.Community.Ledger.CentralParityBit
import Collatz.Community.Ledger.ParitySurvivors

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
# Actual endpoints at two consecutive dates

Building on Anton Shakov n-1fbb83c62a, Bradley n-2d3d3e03f3,
the progression method of Eric Hou n-a8a4989b01, the trit and
density work of jtsonis based on work of Lech Mazur, and the
modules CentralParityBit and ParitySurvivors.

* shoal_variation. On [exp X,3 exp X) with weights 1/x, the change
  in the endpoint law from r to r+1 on EVERY test bounded by one
  is at most C/sqrt(k) whenever k is large, 7k <= X and 2k <= r.
  There is no restriction on the relation between X and r.
* shoal_cancel. The signed parity contribution from starts which
  have reached 1 by the reading date cancels to this order.
* shoal_uniform. For UNIFORM starts through N, the mass on any set
  visited at most once per orbit at date r is at most C'/sqrt(k)
  if k is large, 2k <= r and 2^(15k) <= N. The predicate may depend
  on the date and sample, including moving transient singletons.
* shoal_atoms. For N=2^m and any r >= m this costs O(1/sqrt(m)).

Thus even a shared infinite simple tail would not by itself force
a positive limiting probability of agreement at a single date.
The missing upper estimate for the rescaled square remains open.
-/

namespace CollatzConjecture.Ceiling.EndpointVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

/-- The reciprocal mass of an arbitrary starting observable. -/
noncomputable def shoalBand (f : ℕ → ℝ) (L N : ℕ) :=
  ∑ x ∈ Ico L N, f x/(x:ℝ)

noncomputable def shoalRead (f : ℕ → ℝ) (r x : ℕ) := f (T^[r] x)

lemma shoal_read (b : ∀ i, |f i| ≤ 1) (u : k ≤ r) : PondRead k (shoalRead f r) := by
  refine Or.inr ⟨fun _ => shoalRead f (r-k),fun _ _ => b _,?_⟩
  ext x
  change f (T^[r] x) = f (T^[r-k] (T^[k] x))
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel u]

lemma shoal_shift (f : ℕ → ℝ) (r : ℕ) :
    shoalRead f (r+1) = shoalRead f r ∘ T := by
  funext x
  exact congrArg f (Function.iterate_succ_apply ..)

lemma shoal_size (b : ∀ i, |f i| ≤ 1) (u : 0 < L) (_v : L ≤ N) :
    |shoalBand f L N| ≤ ↑(N-L)/(L:ℝ) := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun _ => 1/(L:ℝ)) fun x h => ?_).trans_eq ?_
  · rw [abs_div,abs_of_nonneg (Nat.cast_nonneg x : (0:ℝ) ≤ x)]
    exact div_le_div₀ zero_le_one (b _) (by positivity)
      (by exact_mod_cast (mem_Ico.mp h).1)
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one_div]

lemma shoal_cap (b : ∀ i, |f i| ≤ 1) (u : 0 < L) (v : L ≤ N) (z : N ≤ 3*L) :
    |shoalBand f L N| ≤ 2 :=
  (shoal_size b u v).trans ((div_le_iff₀ (by positivity)).mpr
    (by exact_mod_cast (show N-L ≤ 2*L by omega)))

lemma shoal_four (f : ℕ → ℝ) (a : L ≤ N) (b : M ≤ K) (c : L ≤ M) (d : N ≤ K) :
    shoalBand f M K - shoalBand f L N = shoalBand f N K - shoalBand f L M := by
  unfold shoalBand
  rw [sum_Ico_eq_sub _ b,sum_Ico_eq_sub _ a,sum_Ico_eq_sub _ d,sum_Ico_eq_sub _ c]
  ring

lemma shoal_round (b : ∀ i, |f i| ≤ 1) (u : 0 < L) (v : L ≤ N) :
    |shoalBand f L N - shoalBand f (2*brookHalf L) (2*brookHalf N)| ≤ 2/(L:ℝ) := by
  have e (i : ℕ) (p : L ≤ i) : |shoalBand f i (2*brookHalf i)| ≤ 1/(L:ℝ) := by
    unfold brookHalf
    exact (shoal_size b (u.trans_le p) (by omega : i ≤ 2*((i+1)/2))).trans
      (div_le_div₀ (by norm_num) (by exact_mod_cast
        (show 2*((i+1)/2)-i ≤ 1 by omega)) (by positivity) (by exact_mod_cast p))
  rw [abs_sub_comm,shoal_four f v (by unfold brookHalf;omega)
    (by unfold brookHalf;omega) (by unfold brookHalf;omega)]
  exact (abs_sub ..).trans ((add_le_add (e N v) (e L le_rfl)).trans_eq (by ring))

noncomputable def shoalHigh (f : ℕ → ℝ) (i : ℕ) := f (3*i+2)/((2*i+1:ℕ):ℝ)
noncomputable def shoalPaid (f : ℕ → ℝ) (i : ℕ) := (3/2:ℝ)*(f (3*i+2)/((3*i+2:ℕ):ℝ))

lemma shoal_split (f : ℕ → ℝ) (w : L ≤ N) :
    shoalBand (f ∘ T) (2*L) (2*N) =
      shoalBand f L N / 2 + ∑ i ∈ Ico L N, shoalHigh f i := by
  have a (k : ℕ) : ∑ x ∈ range (2*k), (f ∘ T) x/(x:ℝ) =
      (∑ i ∈ range k, f i/(i:ℝ))/2 + ∑ i ∈ range k, shoalHigh f i := by
    rw [sum_two_mul,sum_div,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h : T (2*i+1) = 3*i+2 := by have := T_odd (odd_two_mul_add_one i);omega
    rw [Function.comp_apply,Function.comp_apply,T_even,h,shoalHigh]
    push_cast
    ring
  rw [shoalBand,sum_Ico_eq_sub _ (Nat.mul_le_mul_left 2 w),a,a,shoalBand,
    sum_Ico_eq_sub _ w,sum_Ico_eq_sub _ w]
  ring

end CollatzConjecture.Ceiling.EndpointVariation

namespace CollatzConjecture.Ceiling.EndpointVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

lemma shoal_loss (b : ∀ i, |f i| ≤ 1) (u : 0 < L) (v : L ≤ i) :
    |shoalHigh f i-shoalPaid f i| ≤ 1/(L:ℝ)^2 := by
  let q := f (3*i+2)
  have v₀ : shoalHigh f i-shoalPaid f i =
      q/((2*(i:ℝ)+1)*(6*i+4)) := by
    unfold shoalHigh shoalPaid q
    push_cast
    field_simp
    ring
  rw [v₀,abs_div,abs_of_pos (by positivity : 0 < (2*(i:ℝ)+1)*(6*i+4))]
  rw [sq]
  have z : (L:ℝ) ≤ i := by exact_mod_cast v
  exact div_le_div₀ zero_le_one (b _) (by positivity)
    (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))

lemma shoal_fee (b : ∀ i, |f i| ≤ 1) (u : 0 < L) (_v : L ≤ N) (z : N ≤ 3*L) :
    |(∑ i ∈ Ico L N, shoalHigh f i) - ∑ i ∈ Ico L N, shoalPaid f i| ≤ 2/(L:ℝ) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun _ => 1/(L:ℝ)^2)
    fun i m => shoal_loss b u (mem_Ico.mp m).1).trans ?_
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one_div,sq,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
    (by exact_mod_cast (show N-L ≤ 2*L by omega))) (by positivity)

lemma shoal_paid (f : ℕ → ℝ) (v : L ≤ N) :
    (∑ i ∈ Ico L N, shoalPaid f i) - shoalBand f (3*L) (3*N)/2 =
    3/2 * ∑ x ∈ Ico (3*L) (3*N), elmMask (3^1) 2 x * f x/(x:ℝ) := by
  have a (k : ℕ) :
      ∑ i ∈ range k, shoalPaid f i =
        3/2 * ∑ x ∈ range (3*k), elmMask (3^1) 2 x * f x/(x:ℝ) +
        (∑ x ∈ range (3*k), f x/(x:ℝ))/2 := by
    rw [sum_three_mul,sum_three_mul,sum_div,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have e : (3*i+2)%3=2 := by omega
    have d : (3*i+1)%3≠2 := by omega
    have b : (3*i)%3≠2 := by omega
    simp only [elmMask,pow_one,e,ite_eq_right d,ite_eq_right b,shoalPaid]
    push_cast
    ring
  rw [sum_Ico_eq_sub _ v,shoalBand,sum_Ico_eq_sub _ (Nat.mul_le_mul_left 3 v),
    sum_Ico_eq_sub _ (Nat.mul_le_mul_left 3 v),a,a]
  ring

lemma shoal_abel (hc : 0 < C) (a : PondEstimate D C)
    (u : 0 < t) (v : D ≤ t) (w : 16^t ≤ L) (l : L ≤ N) (z : N ≤ 16*L) (hf : ∀ i, |f i| ≤ 1) (hg : PondRead t f) :
    |3/2 * ∑ x ∈ Ico L N, elmMask (3^1) 2 x * f x/(x:ℝ)| ≤ 9 * elmRate 6 C t := by
  have b (x : ℕ) (g : L ≤ x) :
      |pondMask 1 2 f x| ≤ elmRate 6 C t/3*x := by
    have d := a _ 1 2 x u (by simpa using v) (by decide) (w.trans g) _ hf hg
    rw [pow_one] at d
    linarith only [d]
  have k := elm_abel_bound (div_nonneg (elm_nn 6 hc.le t) (by norm_num : (0:ℝ) ≤ 3))
    (lt_of_lt_of_le (by positivity) w) l z b
  have q (x : ℕ) : pondMask 1 2 f (x+1)-pondMask 1 2 f x =
      elmMask (3^1) 2 x * f x := by rw [pondMask,pondMask,sum_range_succ,add_sub_cancel_left]
  simp_rw [q] at k
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2)]
  linarith only [k,elm_nn 6 hc.le t]

theorem shoal_even (hc : 0 < C) (a : PondEstimate D C)
    (u : 0 < t) (v : D ≤ t) (w : 16^t ≤ L) (l : L ≤ N) (z : N ≤ 3*L) (hf : ∀ i, |f i| ≤ 1) (g : PondRead t f) :
    |shoalBand (f ∘ T) (2*L) (2*N) - (shoalBand f L N + shoalBand f (3*L) (3*N))/2| ≤
      2/L + 9 * elmRate 6 C t := by
  have h := shoal_abel hc a u v (by omega : 16^t ≤ 3*L) (by omega : 3*L ≤ 3*N) (by omega) hf g
  rw [← shoal_paid f l] at h
  have b := shoal_fee hf (lt_of_lt_of_le (by positivity) w) l z
  rw [shoal_split f l,abs_le]
  rw [abs_le] at h b
  constructor <;> linarith only [h.1,h.2,b.1,b.2]

end CollatzConjecture.Ceiling.EndpointVariation

namespace CollatzConjecture.Ceiling.EndpointVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

/-- Reciprocal endpoint sum with a variable log width. -/
noncomputable def shoalWindow (f : ℕ → ℝ) (Y : ℝ) (r : ℕ) (X : ℝ) :=
  shoalBand (shoalRead f r) (strandCut X) (strandCut (X+Y))

noncomputable def shoalMass (f : ℕ → ℝ) := shoalWindow f shoreWidth

lemma shoal_le (h : X ≤ Y) : strandCut X ≤ strandCut Y :=
  Nat.ceil_mono (Real.exp_le_exp.mpr h)

lemma shoal_three (X : ℝ) (v : Y ≤ shoreWidth) :
    strandCut (X+Y) ≤ 3*strandCut X := by
  rw [strandCut,Nat.ceil_le,Nat.cast_mul,Nat.cast_ofNat]
  have z : Real.exp Y ≤ 3 := by
    exact (Real.exp_le_exp.mpr v).trans_eq (Real.exp_log (by norm_num))
  rw [Real.exp_add,mul_comm (Real.exp X)]
  exact mul_le_mul z (strand_ceil X).1 (Real.exp_pos _).le (by norm_num)

lemma shoal_span (X : ℝ) (u : 0 ≤ Y) (v : Y ≤ shoreWidth) :
    strandCut X ≤ strandCut (X+Y) ∧
    brookHalf (strandCut X) ≤ brookHalf (strandCut (X+Y)) ∧
    brookHalf (strandCut (X+Y)) ≤ 3*brookHalf (strandCut X) := by
  have a := shoal_le (show X ≤ X+Y by linarith)
  have w := shoal_three X v
  unfold brookHalf
  omega

lemma shoal_bound (b : ∀ i, |f i| ≤ 1) (u : 0 ≤ Y) (v : Y ≤ shoreWidth) (r : ℕ) (X : ℝ) :
    |shoalWindow f Y r X| ≤ 2 :=
  shoal_cap (f:=shoalRead f r) (fun _ => b _) (strand_cut_pos X)
    (shoal_span X u v).1 (shoal_three X v)

lemma shoal_high (a : 0 < k) (p : 5*k ≤ X) :
    16^k ≤ brookHalf (strandCut X) := by
  rw [← strand_left]
  have h : (1:ℝ) ≤ k := by exact_mod_cast a
  have w : Real.log 16 ≤ 4 := by
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9]
  have e : (16:ℝ)^k ≤ Real.exp (X-harborLeft) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_pow,Real.log_exp]
    linarith only [p,h,shore_const.2.1,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) k)]
  exact_mod_cast e.trans (strand_ceil (X-harborLeft)).1

lemma shoal_adjust (b : ∀ i, |f i| ≤ 1) (X : ℝ) (u : 0 ≤ Y) :
    |shoalBand f (3*brookHalf (strandCut X)) (3*brookHalf (strandCut (X+Y))) -
      shoalBand f (strandCut (X+harborRight)) (strandCut (X+harborRight+Y))| ≤
      4/(brookHalf (strandCut X):ℝ) := by
  have w : X ≤ X+Y := by linarith
  have a := shoal_le w
  have p := shoal_le (show X+harborRight ≤ X+Y+harborRight by linarith)
  have g : 0 < brookHalf (strandCut X) := by
    rw [← strand_left];exact strand_cut_pos _
  have s (Z : ℝ) (z : X ≤ Z) :
      |shoalBand f (strandCut (Z+harborRight)) (3*brookHalf (strandCut Z))| ≤
        2/(brookHalf (strandCut X):ℝ) := by
    obtain ⟨i,j⟩ := strand_right Z
    have e : brookHalf (strandCut X) ≤ strandCut (Z+harborRight) := by
      rw [← strand_left]
      exact shoal_le (by linarith only [z,harbor_slopes.1,harbor_slopes.2.1])
    exact (shoal_size b (strand_cut_pos _) i).trans (div_le_div₀ (by norm_num)
      (by exact_mod_cast (show 3*brookHalf (strandCut Z)-strandCut (Z+harborRight) ≤ 2 by omega))
      (by positivity) (by exact_mod_cast e))
  rw [show X+harborRight+Y=X+Y+harborRight by ring,shoal_four f p
    (by unfold brookHalf;omega) (strand_right _).1 (strand_right _).1]
  exact (abs_sub ..).trans ((add_le_add (s _ w) (s X le_rfl)).trans_eq (by ring))

end CollatzConjecture.Ceiling.EndpointVariation

namespace CollatzConjecture.Ceiling.EndpointVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

lemma shoal_rule (hc : 0 < C) (a : PondEstimate D C)
    (b : ∀ i, |f i| ≤ 1) (u : 0 ≤ Y) (v : Y ≤ shoreWidth)
    (t : 0 < k) (d : D ≤ k) (l : k ≤ r) (p : 5*k ≤ X) :
    |shoalWindow f Y (r+1) X -
      (shoalWindow f Y r (X-harborLeft)+shoalWindow f Y r (X+harborRight))/2| ≤
      6/(brookHalf (strandCut X):ℝ) + 9 * elmRate 6 C k := by
  obtain ⟨i,j,z⟩ := shoal_span X u v
  have w := shoal_high t p
  have h := abs_le.mp (shoal_even hc a t d w j z
    (f:=shoalRead f r) (fun _ => b _) (shoal_read b l))
  have g : brookHalf (strandCut X) ≤ strandCut X := by unfold brookHalf;omega
  have e := (shoal_round (f:=shoalRead f r ∘ T) (fun _ => b _) (strand_cut_pos X) i).trans
    (div_le_div_of_nonneg_left (by norm_num)
      (by exact_mod_cast (lt_of_lt_of_le (by positivity) w) : 0 < (brookHalf (strandCut X):ℝ))
      (by exact_mod_cast g))
  have y := shoal_adjust (f:=shoalRead f r) (fun _ => b _) X u
  rw [shoalWindow,shoalWindow,shoalWindow,shoal_shift,
    show X-harborLeft+Y=X+Y-harborLeft by ring,strand_left,strand_left]
  rw [abs_le] at e y ⊢
  simp only [div_eq_mul_inv] at h e y ⊢
  constructor <;> linarith only [h.1,h.2,e.1,e.2,y.1,y.2]

def ShoalRule (D : ℕ) (C : ℝ) :=
  ∀ k r : ℕ, D ≤ k → k ≤ r → ∀ X Y : ℝ, 5*k ≤ X → 0 ≤ Y → Y ≤ shoreWidth →
  ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) →
    |shoalWindow f Y (r+1) X -
      (shoalWindow f Y r (X-harborLeft)+shoalWindow f Y r (X+harborRight))/2| ≤
      C/(k:ℝ)^2

/-- Uniform in the bounded endpoint test, in the date and in the interval width. -/
theorem shoal_step : ∃ D C, 2 ≤ D ∧ 0 < C ∧ ShoalRule D C := by
  obtain ⟨D,C,d,hc,a⟩ := pond_estimate
  obtain ⟨B,hb,b⟩ := brook_cost hc.le
  refine ⟨D,6+9*B,d,by positivity,?_⟩
  intro k r t l X Y p u v f h
  have i : 0 < k := by omega
  have g := shoal_rule hc a h u v i t l p
  have z : (k:ℝ)^2 ≤ brookHalf (strandCut X) :=
    (brook_sq k).trans (by exact_mod_cast shoal_high i p)
  refine g.trans ?_
  rw [add_div (6:ℝ) (9*B)]
  exact add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity) z)
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [b k]))

lemma shoal_unroll (a : ShoalRule D C)
    (b : ∀ i, |f i| ≤ 1) (u : 0 ≤ Y) (v : Y ≤ shoreWidth)
    (d : D ≤ k) (l : k ≤ r) (s : ℕ) (p : 5*k+s ≤ X) :
    |shoalWindow f Y (r+s) X-shoreWalk s (shoalWindow f Y r) X| ≤
      s*(C/(k:ℝ)^2) := by
  induction s generalizing X with
  | zero => simp [shoreWalk]
  | succ s ih =>
    obtain ⟨_,i,j,_⟩ := shore_const
    rw [Nat.cast_succ] at p
    have e := abs_le.mp (a k (r+s) d (by omega) X Y
      (by linarith only [p,Nat.cast_nonneg (α:=ℝ) s]) u v f b)
    have y := abs_le.mp (ih (X:=X-harborLeft) (by linarith only [p,i]))
    have w := abs_le.mp (ih (X:=X+harborRight) (by linarith only [p,j]))
    rw [Nat.add_succ,shoreWalk,Nat.cast_succ,abs_le]
    constructor <;> linarith only [e.1,e.2,y.1,y.2,w.1,w.2]

end CollatzConjecture.Ceiling.EndpointVariation

namespace CollatzConjecture.Ceiling.EndpointVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

lemma shoal_stage (a : ShoalRule D C)
    (b : ∀ i, |f i| ≤ 1) (u : 0 ≤ Y) (v : Y ≤ shoreWidth)
    (d : D ≤ k) (l : k ≤ r) (p : 6*k ≤ X) (h : 0 < k) :
    |shoalWindow f Y (r+k) X-shoreWalk k (shoalWindow f Y r) X| ≤ C/(k:ℝ) := by
  refine (shoal_unroll a b u v d l k (by linarith only [p] : 5*k+k ≤ X)).trans_eq ?_
  field_simp

lemma shoal_smooth (a : ShoalRule D C) (c : 0 ≤ C)
    (b : ∀ i, |f i| ≤ 1) (u : 0 ≤ Y) (v : Y ≤ shoreWidth)
    (d : D ≤ k) (l : 2*k ≤ r) (p : 6*k ≤ X) (h : 0 < k) :
    √(k:ℝ)*|shoalWindow f Y r (X+shoreWidth)-shoalWindow f Y r X| ≤ 4+2*C := by
  have t := shoal_stage a b u v d (show k ≤ r-k by omega) p h
  have e := shoal_stage a b u v d (show k ≤ r-k by omega)
    (by linarith only [p,shore_const.2.2.2.2.1] : 6*k ≤ X+shoreWidth) h
  rw [Nat.sub_add_cancel (by omega)] at t e
  have m : (1:ℝ) ≤ k := by exact_mod_cast h
  have y : √(k:ℝ) ≤ k := (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [m]⟩)
  have z : √(k:ℝ)*(C/k) ≤ C := (mul_le_mul_of_nonneg_right y (by positivity :
    0 ≤ C/(k:ℝ))).trans_eq (mul_div_cancel₀ _ (by positivity))
  have g := shore_smooth (Real.sqrt_nonneg (k:ℝ))
    (by rw [Real.sq_sqrt (by positivity)];linarith : √(k:ℝ)^2 ≤ (k:ℝ)+1)
    (by norm_num : (0:ℝ) ≤ 2) (X:=X) (D₀:=shoalWindow f Y (r-k))
    (fun x _ _ => shoal_bound b u v _ x)
  rw [shoreDelta] at g
  have w (i j m n : ℝ) : |i-j| ≤ |i-m|+|m-n|+|j-n| := by
    have o := abs_sub_le i n j
    rw [abs_sub_comm n j] at o
    linarith only [o,abs_sub_le i m n]
  let F := shoreWalk k (shoalWindow f Y (r-k))
  have q := w (shoalWindow f Y r (X+shoreWidth)) (shoalWindow f Y r X) (F (X+shoreWidth)) (F X)
  unfold F at q
  exact (mul_le_mul_of_nonneg_left (q.trans (add_le_add (add_le_add e le_rfl) t))
    (Real.sqrt_nonneg _)).trans (by linarith only [g,z])

/-- Interchange the lengths of the two log intervals. -/
lemma shoal_exchange (f : ℕ → ℝ) (r : ℕ) (X : ℝ) (u : 0 ≤ Y) :
    shoalMass f r (X+Y)-shoalMass f r X =
    shoalWindow f Y r (X+shoreWidth)-shoalWindow f Y r X := by
  have e := shore_const.2.2.2.2.1
  unfold shoalMass shoalWindow
  rw [show X+Y+shoreWidth=X+shoreWidth+Y by ring]
  exact shoal_four _ (shoal_le (by linarith)) (shoal_le (by linarith))
    (shoal_le (by linarith)) (shoal_le (by linarith))

lemma shoal_spatial (a : ShoalRule D C) (c : 0 ≤ C)
    (b : ∀ i, |f i| ≤ 1) (u : 0 ≤ Y) (v : Y ≤ shoreWidth)
    (d : D ≤ k) (l : 2*k ≤ r) (p : 6*k ≤ X) (h : 0 < k) :
    √(k:ℝ)*|shoalMass f r (X+Y)-shoalMass f r X| ≤ 4+2*C := by
  rw [shoal_exchange _ _ _ u]
  exact shoal_smooth a c b u v d l p h

end CollatzConjecture.Ceiling.EndpointVariation

namespace CollatzConjecture.Ceiling.EndpointVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

def ShoalVariation (D : ℕ) (C : ℝ) :=
  ∀ k r : ℕ, D ≤ k → 2*k ≤ r → ∀ X : ℝ, 7*k ≤ X →
  ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) →
    √(k:ℝ)*|shoalMass f (r+1) X-shoalMass f r X| ≤ C

lemma shoal_join {x y z a t c d : ℝ} (p : 0 ≤ t)
    (u : t*|x-(y+z)/2| ≤ c) (v : t*|y-a| ≤ d) (w : t*|z-a| ≤ d) :
    t*|x-a| ≤ c+d := by
  rw [← abs_of_nonneg p,← abs_mul,abs_le] at u v w ⊢
  constructor <;> linarith only [u.1,u.2,v.1,v.2,w.1,w.2]

/-- At every large date and every high cutoff independently, the
reciprocal endpoint law on [exp X,3 exp X) changes little in one
additional step. Uniform in every bounded test of the actual endpoint. -/
theorem shoal_variation : ∃ D C, 2 ≤ D ∧ 0 < C ∧ ShoalVariation D C := by
  obtain ⟨D,C,d,c,a⟩ := shoal_step
  refine ⟨D,C+(4+2*C),d,by positivity,?_⟩
  intro k r v l X p f b
  have h : 0 < k := by omega
  have m : (1:ℝ) ≤ k := by exact_mod_cast h
  obtain ⟨i,j,y,z,u,_⟩ := shore_const
  have t := shoal_spatial a c.le b i.le (j.trans u) v l
    (by linarith only [m,p,j] : 6*k ≤ X-harborLeft) h
  rw [sub_add_cancel,abs_sub_comm] at t
  have e := shoal_spatial a c.le b y.le (z.trans u) v l
    (by linarith only [m,p] : 6*k ≤ X) h
  refine shoal_join (Real.sqrt_nonneg _) ?_ t e
  have g : √(k:ℝ) ≤ (k:ℝ)^2 :=
    (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [m]⟩ :
      √(k:ℝ) ≤ (k:ℝ)).trans (by nlinarith only [m])
  exact (mul_le_mul g (a k r v (by omega) _ _ (by linarith only [p,m])
    (by linarith only [u]) le_rfl f b) (abs_nonneg _) (sq_nonneg _)).trans_eq
      (mul_div_cancel₀ _ (by positivity))

lemma shoal_mass_step (f : ℕ → ℝ) (r : ℕ) (X : ℝ) :
    shoalMass f (r+1) X = shoalMass (f ∘ T) r X := by
  unfold shoalMass shoalWindow shoalBand
  refine sum_congr rfl fun x _ => ?_
  rw [shoalRead,shoalRead,Function.comp_apply,Function.iterate_succ_apply']

lemma shoal_difference (f : ℕ → ℝ) (r : ℕ) (X : ℝ) :
    shoalMass (fun x => f (T x)-f x) r X =
      shoalMass f (r+1) X-shoalMass f r X := by
  rw [shoal_mass_step]
  simp only [shoalMass,shoalWindow,shoalBand,shoalRead,Function.comp_apply,sub_div,
    sum_sub_distrib]

end CollatzConjecture.Ceiling.EndpointVariation

namespace CollatzConjecture.Ceiling.EndpointVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

noncomputable def shoalFlag (P : ℕ → Prop) (x : ℕ) : ℝ := if P x then 1 else 0

lemma shoal_flag (P : ℕ → Prop) (x : ℕ) :
    0 ≤ shoalFlag P x ∧ shoalFlag P x ≤ 1 := by
  unfold shoalFlag
  split <;> simp

lemma shoal_unit (P : ℕ → Prop) (x : ℕ) : |shoalFlag P x| ≤ 1 := by
  rw [abs_of_nonneg (shoal_flag P x).1]
  exact (shoal_flag P x).2

/-- No positive-length path from any member to another member or itself. -/
def ShoalOnce (P : ℕ → Prop) : Prop :=
  ∀ x, P x → ∀ n : ℕ, ¬ P (T^[n+1] x)

def ShoalFuture (P : ℕ → Prop) (y : ℕ) : Prop :=
  ∃ x, P x ∧ ∃ n : ℕ, T^[n+1] x = y

lemma shoal_future (h : ShoalFuture P y) : ShoalFuture P (T y) := by
  obtain ⟨x,p,n,rfl⟩ := h
  exact ⟨x,p,n+1,Function.iterate_succ_apply' ..⟩

lemma shoal_enter (h : ShoalOnce P) (y : ℕ) :
    shoalFlag P y ≤ shoalFlag (ShoalFuture P) (T y)-shoalFlag (ShoalFuture P) y := by
  by_cases a : ShoalFuture P y
  · have e := shoal_future a
    have d : ¬ P y := by
      obtain ⟨x,p,n,rfl⟩ := a
      exact h x p n
    simp [shoalFlag,d,a,e]
  by_cases b : P y
  · have e : ShoalFuture P (T y) := ⟨y,b,0,rfl⟩
    simp [shoalFlag,a,b,e]
  simpa [shoalFlag,a,b] using (shoal_flag (ShoalFuture P) (T y)).1

/-- One bound for all single-visit events at the reading date.
The event can depend on both the starting interval and the date. -/
theorem shoal_once (a : ShoalVariation D C) (v : D ≤ k) (t : 2*k ≤ r)
    (u : 7*k ≤ X) (h : ShoalOnce P) :
    √(k:ℝ)*shoalMass (shoalFlag P) r X ≤ C := by
  have b := a k r v t X u _ (shoal_unit (ShoalFuture P))
  rw [← shoal_difference] at b
  refine le_trans ?_ b
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply le_trans _ (le_abs_self _)
  unfold shoalMass shoalWindow shoalBand shoalRead
  exact sum_le_sum fun _ _ => div_le_div_of_nonneg_right (shoal_enter h _) (by positivity)

lemma shoal_single (h : ∀ n : ℕ, T^[n+1] y ≠ y) : ShoalOnce (· = y) := by
  intro x e
  subst x
  exact h

end CollatzConjecture.Ceiling.EndpointVariation

namespace CollatzConjecture.Ceiling.EndpointVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

/-- Count positive starts through N with the given endpoint predicate. -/
noncomputable def shoalCount (P : ℕ → Prop) (r N : ℕ) :=
  ∑ x ∈ range N, shoalFlag P (T^[r] (x+1))

lemma shoal_count (P : ℕ → Prop) (r N : ℕ) :
    0 ≤ shoalCount P r N ∧ shoalCount P r N ≤ N := by
  unfold shoalCount
  refine ⟨sum_nonneg fun _ _ => (shoal_flag _ _).1,?_⟩
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun _ _ => (shoal_flag ..).2).trans_eq ?_
  simp

lemma shoal_int (u : 0 < N) : strandCut (Real.log N) = N ∧
    strandCut (Real.log N+shoreWidth) = 3*N := by
  have v : (0:ℝ) < N := by positivity
  simp only [strandCut,shoreWidth,Real.exp_add,Real.exp_log v,
    Real.exp_log (by norm_num : (0:ℝ) < 3),Nat.ceil_natCast]
  rw [mul_comm,← Nat.cast_ofNat (n:=3),← Nat.cast_mul,Nat.ceil_natCast]
  exact ⟨trivial,rfl⟩

lemma shoal_shell (P : ℕ → Prop) (r : ℕ) (u : 0 < N) :
    shoalCount P r (2*N) - shoalCount P r N ≤
      2*(N:ℝ)*shoalMass (shoalFlag P) r (Real.log N) := by
  obtain ⟨p,q⟩ := shoal_int u
  have e : shoalCount P r (2*N) - shoalCount P r N =
      ∑ x ∈ Ico (N+1) (2*N+1), shoalFlag P (T^[r] x) := by
    rw [shoalCount,shoalCount,two_mul,sum_range_add,add_sub_cancel_left,
      sum_Ico_eq_sum_range,show N+N+1-(N+1)=N by omega]
    exact sum_congr rfl fun i _ => by rw [show N+i+1=N+1+i by omega]
  rw [e,shoalMass,shoalWindow,p,q,shoalBand,mul_sum]
  have z : Ico (N+1) (2*N+1) ⊆ Ico N (3*N) := by
    intro x h
    simp only [mem_Ico] at h ⊢
    omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg z ?_)
  · refine sum_le_sum fun x h => ?_
    obtain ⟨v,w⟩ := mem_Ico.mp h
    have d : 0 < x := by omega
    have b : (x:ℝ) ≤ 2*N := by exact_mod_cast (show x ≤ 2*N by omega)
    rw [shoalRead,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (2*(N:ℝ))]
    exact mul_le_mul_of_nonneg_left b (shoal_flag _ _).1
  intro i _ _
  exact mul_nonneg (by positivity) (div_nonneg (shoal_flag ..).1 (by positivity))

end CollatzConjecture.Ceiling.EndpointVariation

namespace CollatzConjecture.Ceiling.EndpointVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

lemma shoal_double (a : ShoalVariation D C) (v : D ≤ k) (t : 2*k ≤ r)
    (u : 14*k ≤ n) (h : ShoalOnce P) :
    √(k:ℝ)*(shoalCount P r (2^(n+1)) - shoalCount P r (2^n)) ≤ 2*2^n*C := by
  have e : 7*(k:ℝ) ≤ Real.log ↑(2^n:ℕ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have w : 14*(k:ℝ) ≤ n := by exact_mod_cast u
    linarith only [w,mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
      (Nat.cast_nonneg n)]
  have l := shoal_once a v t e h
  rw [pow_succ']
  rw [Nat.cast_pow,Nat.cast_ofNat] at l
  refine (mul_le_mul_of_nonneg_left (shoal_shell P r (by positivity : 0 < 2^n))
    (Real.sqrt_nonneg (k:ℝ))).trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_left_comm]
  exact mul_le_mul_of_nonneg_left l (by positivity)

lemma shoal_grow (a : ShoalVariation D C) (c : 0 ≤ C) (v : D ≤ k) (t : 2*k ≤ r)
    (h : ShoalOnce P) (n : ℕ) :
    √(k:ℝ)*shoalCount P r (2^n) ≤ 2*2^n*C+√(k:ℝ)*2^(14*k) := by
  induction n with
  | zero =>
    apply le_add_of_nonneg_of_le (by positivity)
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact (shoal_count ..).2.trans (by simp; exact one_le_pow₀ (by norm_num))
  | succ n ih =>
    by_cases b : 14*k ≤ n
    · have l := shoal_double a v t b h
      rw [pow_succ (2:ℝ)]
      linarith only [l,ih]
    apply le_add_of_nonneg_of_le (by positivity)
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact (shoal_count ..).2.trans (by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1 ≤ 14*k by omega)))

lemma shoal_small (v : 1 ≤ k) (u : 15*k ≤ m) : √(k:ℝ)*2^(14*k) ≤ (2:ℝ)^m := by
  have w : (1:ℝ) ≤ k := by exact_mod_cast v
  have z : √(k:ℝ) ≤ (2:ℝ)^k :=
    (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [w]⟩ :
      √(k:ℝ) ≤ (k:ℝ)).trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le)
  exact (mul_le_mul_of_nonneg_right z (by positivity : (0:ℝ) ≤ 2^(14*k))).trans
    (by rw [← pow_add];exact pow_le_pow_right₀ (by norm_num) (by omega))

end CollatzConjecture.Ceiling.EndpointVariation

namespace CollatzConjecture.Ceiling.EndpointVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

lemma shoal_large (a : ShoalVariation D C) (c : 0 ≤ C) (d : 1 ≤ D)
    (v : D ≤ k) (t : 2*k ≤ r) (u : 15*k ≤ m) (h : ShoalOnce P) :
    √(k:ℝ)*shoalCount P r (2^m) ≤ (2*C+1)*2^m := by
  refine (shoal_grow a c v t h m).trans ?_
  have e := shoal_small (d.trans v) u
  linarith only [e]

lemma shoal_mono (P : ℕ → Prop) (r : ℕ) (u : N ≤ M) :
    shoalCount P r N ≤ shoalCount P r M :=
  sum_le_sum_of_subset_of_nonneg (range_mono u) fun _ _ _ => (shoal_flag _ _).1

/-- Uniform starts on 1,...,N. Single-visit predicates include all
transient singletons, even if selected after computing the orbits. -/
theorem shoal_uniform :
    ∃ D C, 1 ≤ D ∧ 0 < C ∧ ∀ k r N : ℕ, D ≤ k → 2*k ≤ r → 2^(15*k) ≤ N →
      ∀ P : ℕ → Prop, ShoalOnce P → √(k:ℝ)*shoalCount P r N ≤ C*N := by
  obtain ⟨D,C,d,c,a⟩ := shoal_variation
  refine ⟨D,(2*C+1)*2,by omega,by positivity,?_⟩
  intro k r N v t u P h
  have b : 0 < N := lt_of_lt_of_le (by positivity) u
  let m := Nat.log 2 N
  have e : 2^m ≤ N := Nat.pow_log_le_self _ b.ne'
  have l : N ≤ 2^(m+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have g : 15*k ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) u
  refine (mul_le_mul_of_nonneg_left (shoal_mono P r l) (Real.sqrt_nonneg (k:ℝ))).trans ?_
  refine (shoal_large a c.le (by omega) v t (show 15*k ≤ m+1 by omega) h).trans ?_
  rw [pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by exact_mod_cast e)
    (by norm_num)) (by positivity)

/-- Dyadic form, with the factor sqrt(m) in the final bound. -/
theorem shoal_atoms : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ r ≥ m, ∀ P : ℕ → Prop, ShoalOnce P →
      √(m:ℝ)*shoalCount P r (2^m) ≤ C*2^m := by
  obtain ⟨D,C,d,c,a⟩ := shoal_uniform
  refine ⟨6*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (15*D)] with m w
  intro r t P h
  let k := m/15
  have e := a k r (2^m) (by unfold k;omega) (by unfold k;omega)
    (Nat.pow_le_pow_right (by decide) (by unfold k;omega)) P h
  rw [Nat.cast_pow,Nat.cast_ofNat] at e
  have z : (m:ℝ) ≤ 36*(k:ℝ) := by exact_mod_cast (show m ≤ 36*k by unfold k;omega)
  have f : √(m:ℝ) ≤ 6*√(k:ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num
    exact z
  exact (mul_le_mul_of_nonneg_right f (shoal_count P r (2^m)).1).trans
    (by rw [mul_assoc,mul_assoc];exact mul_le_mul_of_nonneg_left e (by norm_num))

end CollatzConjecture.Ceiling.EndpointVariation

namespace CollatzConjecture.Ceiling.EndpointVariation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

lemma shoal_paid_eq (r x : ℕ) :
    lakePaid r x = shoalFlag (· = 1) (T^[r+1] x) - shoalFlag (· = 1) (T^[r] x) := by
  rw [lakePaid,pondBit,Function.iterate_succ_apply']
  by_cases a : T^[r] x = 1
  · rw [flag_yes (show Settled r x from Or.inl a),a,show T 1 = 2 by decide]
    norm_num [pondSign,shoalFlag,Nat.odd_iff]
  by_cases b : T^[r] x = 2
  · rw [flag_yes (show Settled r x from Or.inr b),b,show T 2 = 1 by decide]
    norm_num [pondSign,shoalFlag,Nat.odd_iff]
  have e : T (T^[r] x) ≠ 1 := by rw [Ne,to_gate];omega
  rw [flag_no (show ¬ Settled r x from not_or.mpr ⟨a,b⟩)]
  simp [shoalFlag,e,a]

/-- The signed mass of starts which have already hit 1 by date r+1. -/
noncomputable def shoalHome (r : ℕ) (X : ℝ) :=
  ∑ x ∈ Ico (strandCut X) (strandCut (X+shoreWidth)),
    if ∃ j ≤ r+1, T^[j] x = 1 then pondBit (r+1) x/(x:ℝ) else 0

lemma shoal_home (r : ℕ) (X : ℝ) :
    shoalHome r X = shoalMass (shoalFlag (· = 1)) (r+1) X -
      shoalMass (shoalFlag (· = 1)) r X := by
  unfold shoalHome shoalMass shoalWindow shoalBand shoalRead
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sub_div,← shoal_paid_eq,lakePaid]
  by_cases h : Settled r x
  · rw [ite_eq_left ((lake_home_iff r x).mp h),flag_yes h,one_mul]
  rw [ite_eq_right (mt (lake_home_iff r x).mpr h),flag_no h,zero_mul,zero_div]

theorem shoal_cancel (a : ShoalVariation D C) (v : D ≤ k) (t : 2*k ≤ r)
    (u : 7*k ≤ X) : √(k:ℝ)*|shoalHome r X| ≤ C := by
  rw [shoal_home]
  exact a k r v t X u _ (shoal_unit _)

end CollatzConjecture.Ceiling.EndpointVariation
