import Collatz.Community.Ledger.FirstHitGaussian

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
# The central parity bit over a factor of three

For Anton Shakov n-1fbb83c62a, Jack Richardson n-a380d79ad8
and Bradley n-0d71a81b8c. Follows the central-time program with
a different proof via HarmonicParity, ParityDriftWindow,
ParityCommonDates and the two logarithmic shifts of FirstHitGaussian.
Uses trit and density theorems by jtsonis based on work of Lech Mazur,
and the progression method of Eric Hou n-a8a4989b01.

* centralBit n. Sum of chi(T^(2n) x)/x over the exact half-open
  interval [(4/3)^n, 3(4/3)^n). The endpoints use natural numbers.
  Sign +1 for odd, -1 for even.
* central_bit_band. Write rho for the density visiting 1. Limit
  points of centralBit/log 3 lie between 9(1-rho)/70 and (1-rho)/2.
* central_bit_test. An arbitrarily late upper bound by every positive
  tolerance would settle both open steps. This upper sign is open.
* strand_band. The same band at every shortcut date r with left
  endpoint exp(scale*r), where scale=(log(4/3))/2.
* shore_central. An abstract forced averaging equation in the
  logarithmic cutoff. Source bounds are on prefixes only. No
  limiting frequency or moving-window hypothesis.

Auxiliary walk and source response, then application to the actual
parity series. A translation by log 3 is a single lattice spacing.
The finite summation by parts uses an increasing minorant of the
reversed source weights.
-/

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

/-- The factor-three interval in logarithmic units. -/
noncomputable def shoreWidth := Real.log 3

lemma shore_const : 0 < harborLeft ∧ harborLeft ≤ 1 ∧ 0 < harborRight ∧
    harborRight ≤ 1 ∧ 1 ≤ shoreWidth ∧ shoreWidth ≤ 2 ∧
    harborLeft + harborRight = shoreWidth ∧ harborLeft - harborRight = 2*scale := by
  obtain ⟨i,j,k⟩ := harbor_slopes
  have t : harborLeft ≤ 1 := by unfold harborLeft;linarith only [Real.log_two_lt_d9]
  have z : 1 ≤ Real.log 3 := by
    have q := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2/3)
    rw [Real.log_div (by norm_num) (by norm_num)] at q
    linarith only [q,Real.log_two_gt_d9]
  have e : harborLeft + harborRight = shoreWidth := by
    unfold harborLeft harborRight shoreWidth
    ring
  exact ⟨i,t,j,by linarith only [k,t,scale_pos],z,by linarith only [k,t,scale_pos,e],e,k⟩

noncomputable def shoreWalk : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | k+1, f, x => (shoreWalk k f (x-harborLeft) + shoreWalk k f (x+harborRight))/2

noncomputable def shoreDelta (f : ℝ → ℝ) (x : ℝ) := f (x+shoreWidth)-f x

lemma shore_linear (k : ℕ) (f g : ℝ → ℝ) (a b x : ℝ) :
    shoreWalk k (fun y => a*f y + b*g y) x = a*shoreWalk k f x + b*shoreWalk k g x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [shoreWalk,ih,ih,shoreWalk,shoreWalk];ring

lemma shore_const_walk (k : ℕ) (a x : ℝ) : shoreWalk k (fun _ => a) x = a := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [shoreWalk,ih,ih];ring

lemma shore_translate (k : ℕ) (f : ℝ → ℝ) (x t : ℝ) :
    shoreWalk k f (x+t) = shoreWalk k (fun y => f (y+t)) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [shoreWalk,shoreWalk,show x+t-harborLeft=x-harborLeft+t by ring,
      show x+t+harborRight=x+harborRight+t by ring,ih,ih]

lemma shore_delta (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    shoreDelta (shoreWalk k f) x = shoreWalk k (shoreDelta f) x := by
  have v := shore_linear k (fun y => f (y+shoreWidth)) f 1 (-1) x
  simp only [one_mul,neg_one_mul,← sub_eq_add_neg] at v
  rw [shoreDelta,shore_translate]
  exact v.symm

lemma shore_order (k : ℕ) (x : ℝ)
    (h : ∀ y, x-k ≤ y → y ≤ x+k → D₀ y ≤ D₁ y) :
    shoreWalk k D₀ x ≤ shoreWalk k D₁ x := by
  induction k generalizing x with
  | zero => simpa [shoreWalk] using h x (by simp) (by simp)
  | succ k ih =>
    obtain ⟨a,b,c,d,_⟩ := shore_const
    push_cast at h
    rw [shoreWalk,shoreWalk]
    refine div_le_div_of_nonneg_right (add_le_add (ih _ ?_) (ih _ ?_)) (by norm_num) <;>
      intro y u v <;> apply h <;> linarith

lemma shore_bound (k : ℕ) (x : ℝ)
    (h : ∀ y, x-k ≤ y → y ≤ x+k → |D₀ y| ≤ B) :
    |shoreWalk k D₀ x| ≤ B := by
  refine abs_le.mpr ⟨?_,?_⟩
  · exact (shore_const_walk k (-B) x).symm.trans_le
      (shore_order k x (fun y u v => (abs_le.mp (h y u v)).1))
  exact (shore_order k x (D₁:=fun _ => B) (fun y u v =>
    (abs_le.mp (h y u v)).2)).trans_eq (shore_const_walk ..)

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

noncomputable def shoreProb (k j : ℕ) := (k.choose j:ℝ)/2^k

noncomputable def shoreSite (k j : ℕ) (x : ℝ) :=
  x - harborLeft*k + shoreWidth*j

lemma shore_nn (k j : ℕ) : 0 ≤ shoreProb k j := by unfold shoreProb;positivity

lemma shore_pascal (k j : ℕ) :
    shoreProb (k+1) (j+1) = (shoreProb k j + shoreProb k (j+1))/2 := by
  rw [shoreProb,shoreProb,shoreProb,Nat.choose_succ_succ',pow_succ,Nat.cast_add]
  ring

lemma shore_sum_step (k : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (k+1+1), shoreProb (k+1) j * f j) =
    ((∑ j ∈ range (k+1), shoreProb k j * f j) +
      (∑ j ∈ range (k+1), shoreProb k j * f (j+1)))/2 := by
  have e : shoreProb (k+1) 0 = shoreProb k 0/2 := by
    simp only [shoreProb,Nat.choose_zero_right,pow_succ]
    ring
  have b : (∑ j ∈ range (k+1), shoreProb k (j+1) * f (j+1)) + shoreProb k 0 * f 0 =
      ∑ j ∈ range (k+1), shoreProb k j * f j := by
    have g := sum_range_succ' (fun j => shoreProb k j*f j) (k+1)
    rw [sum_range_succ,show shoreProb k (k+1) = 0 by
      simp [shoreProb],zero_mul,add_zero] at g
    exact g.symm
  rw [sum_range_succ',e,← b]
  simp only [shore_pascal,div_mul_eq_mul_div,add_mul,← Finset.sum_div,sum_add_distrib]
  ring

lemma shore_row (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    shoreWalk k f x = ∑ j ∈ range (k+1), shoreProb k j*f (shoreSite k j x) := by
  induction k generalizing x with
  | zero => simp [shoreWalk,shoreSite,shoreProb]
  | succ k ih =>
    have a (j : ℕ) : shoreSite (k+1) j x = shoreSite k j (x-harborLeft) := by
      unfold shoreSite;push_cast;ring
    have b (j : ℕ) : shoreSite (k+1) (j+1) x = shoreSite k j (x+harborRight) := by
      obtain ⟨_,_,_,_,_,_,h,_⟩ := shore_const
      unfold shoreSite
      rw [← h]
      push_cast
      ring
    rw [shoreWalk,ih,ih,shore_sum_step k (fun j => f (shoreSite (k+1) j x))]
    simp only [b,a]

lemma shore_one (k : ℕ) : ∑ j ∈ range (k+1), shoreProb k j = 1 := by
  simpa only [shore_row,mul_one] using shore_const_walk k 1 0

lemma shore_sites (n : ℕ) (v : j ≤ n) (x : ℝ) :
    x-n ≤ shoreSite n j x ∧ shoreSite n j x ≤ x+n := by
  obtain ⟨_,a,_,b,d,_,g,_⟩ := shore_const
  have z : (j:ℝ) ≤ n := by exact_mod_cast v
  have e : 0 ≤ shoreWidth := by linarith only [d]
  unfold shoreSite
  constructor
  · linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) n),
      mul_nonneg e (Nat.cast_nonneg (α:=ℝ) j)]
  linarith only [mul_le_mul_of_nonneg_left z e,congrArg (fun y : ℝ => y*n) g,
    mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) n)]

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

noncomputable def shoreMean (k : ℕ) (f : ℕ → ℝ) :=
  ∑ j ∈ range (k+1), shoreProb k j * f j

noncomputable def shoreZ (k j : ℕ) := 2*(j:ℝ)-k

lemma shore_mean_step (k : ℕ) (f : ℕ → ℝ) :
    shoreMean (k+1) f = (shoreMean k f + shoreMean k (fun j => f (j+1)))/2 :=
  shore_sum_step k f

lemma shore_mean_add (k : ℕ) (f g : ℕ → ℝ) :
    shoreMean k (fun j => f j + g j) = shoreMean k f + shoreMean k g := by
  simp only [shoreMean,mul_add,sum_add_distrib]

lemma shore_mean_sub (k : ℕ) (f g : ℕ → ℝ) :
    shoreMean k (fun j => f j - g j) = shoreMean k f - shoreMean k g := by
  simp only [shoreMean,mul_sub,sum_sub_distrib]

lemma shore_mean_mul (k : ℕ) (f : ℕ → ℝ) (a : ℝ) :
    shoreMean k (fun j => a*f j) = a*shoreMean k f := by
  unfold shoreMean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

lemma shore_mean_const (k : ℕ) (a : ℝ) : shoreMean k (fun _ => a) = a := by
  rw [shoreMean,← sum_mul,shore_one,one_mul]

lemma shore_mean_le (k : ℕ) (p : ∀ j ≤ k, f j ≤ F j) :
    shoreMean k f ≤ shoreMean k F :=
  sum_le_sum fun _ h => mul_le_mul_of_nonneg_left (p _ (Nat.le_of_lt_succ (mem_range.mp h)))
    (shore_nn ..)

lemma shore_variance (k : ℕ) :
    shoreMean k (fun j => shoreZ k j ^ 2) = k := by
  induction k with
  | zero => simp [shoreMean,shoreZ]
  | succ k ih =>
    have e : (fun j => shoreZ (k+1) j ^ 2 + shoreZ (k+1) (j+1)^2) =
        fun j => 2 * shoreZ k j ^ 2 + 2 := by
      funext j
      unfold shoreZ
      push_cast
      ring
    rw [shore_mean_step,← shore_mean_add,e,shore_mean_add,shore_mean_mul,
      shore_mean_const,ih,Nat.cast_succ]
    ring

/-- Finite integration by parts on the binomial row. -/
lemma shore_diff (k : ℕ) (f : ℕ → ℝ) :
    shoreMean (k+1) (fun j => shoreZ (k+1) j*f j) =
    ((k:ℝ)+1)/2 * shoreMean k (fun j => f (j+1)-f j) := by
  induction k generalizing f with
  | zero => rw [shore_mean_step];simp [shoreMean,shoreZ,shoreProb];ring
  | succ k ih =>
    have a : (fun j => shoreZ (k+1+1) j * f j) =
        fun j => shoreZ (k+1) j * f j - f j := by
      funext j;unfold shoreZ;push_cast;ring
    have b : (fun j => shoreZ (k+1+1) (j+1) * f (j+1)) =
        fun j => shoreZ (k+1) j * f (j+1) + f (j+1) := by
      funext j;unfold shoreZ;push_cast;ring
    rw [shore_mean_step,a,b,shore_mean_sub,shore_mean_add,ih,ih (fun j => f (j+1))]
    have e := shore_mean_step k (fun j => f (j+1)-f j)
    rw [Nat.cast_succ]
    have w := shore_mean_sub (k+1) (fun j => f (j+1)) f
    linear_combination - ((k:ℝ)+1)/2 * e - w / 2

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

lemma shore_abs_mean (k : ℕ) (f : ℕ → ℝ) :
    |shoreMean k f| ≤ shoreMean k (fun j => |f j|) := by
  refine (abs_sum_le_sum_abs ..).trans_eq ?_
  exact sum_congr rfl fun j _ => by rw [abs_mul,abs_of_nonneg (shore_nn ..)]

lemma shore_stein (m : 0 ≤ W) (v : W^2 ≤ (k:ℝ)+1) (b : 0 ≤ B)
    (h : ∀ j ≤ k+1, |f j| ≤ B) :
    W * |shoreMean k (fun j => f (j+1)-f j)| ≤ 2*B := by
  have t : 2*W*|shoreMean (k+1) (fun j => shoreZ (k+1) j*f j)| ≤ B*((k:ℝ)+1+W^2) := by
    refine (mul_le_mul_of_nonneg_left (shore_abs_mean ..) (by positivity : 0 ≤ 2*W)).trans ?_
    have u : shoreMean (k+1) (fun j => B*(shoreZ (k+1) j^2+W^2)) = B*((k:ℝ)+1+W^2) := by
      rw [shore_mean_mul,shore_mean_add,shore_mean_const,shore_variance,Nat.cast_succ]
    rw [← u,← shore_mean_mul]
    refine shore_mean_le _ fun j e => ?_
    rw [abs_mul]
    have w := mul_le_mul_of_nonneg_left (h _ e)
      (by positivity : 0 ≤ 2*W*|shoreZ (k+1) j|)
    have a := mul_nonneg b (sq_nonneg (|shoreZ (k+1) j|-W))
    rw [sub_sq,sq_abs] at a
    linarith only [w,a]
  rw [shore_diff,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((k:ℝ)+1)/2)] at t
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+1)
  linarith only [t,mul_le_mul_of_nonneg_left v b]

lemma shore_site_shift (k j : ℕ) (x : ℝ) :
    shoreSite k j (x+shoreWidth) = shoreSite k (j+1) x := by
  unfold shoreSite;push_cast;ring

/-- Smoothing at the exact translation log 3, using only the second
moment of the auxiliary binomial row. -/
theorem shore_smooth (m : 0 ≤ W) (v : W^2 ≤ (k:ℝ)+1) (b : 0 ≤ B)
    (h : ∀ y, X-k ≤ y → y ≤ X+k+shoreWidth → |D₀ y| ≤ B) :
    W * |shoreDelta (shoreWalk k D₀) X| ≤ 2*B := by
  let f (j : ℕ) := D₀ (shoreSite k j X)
  have e : shoreDelta (shoreWalk k D₀) X = shoreMean k (fun j => f (j+1)-f j) := by
    rw [shoreDelta,shore_row,shore_row,shore_mean_sub]
    simp only [shore_site_shift,shoreMean,f]
  rw [e]
  apply shore_stein m v b
  intro j u
  rcases Nat.eq_zero_or_pos j with rfl|a
  · have z := shore_sites k (Nat.zero_le k) X
    exact h _ z.1 (by linarith only [z.2,shore_const.2.2.2.2.1])
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  unfold f
  rw [← shore_site_shift]
  have z := shore_sites k (show j ≤ k by omega) (X+shoreWidth)
  exact h _ (by linarith only [z.1,shore_const.2.2.2.2.1]) (by linarith only [z.2])

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

noncomputable def shoreH (X : ℝ) : ℝ := if 0 < X then 1 else 0
noncomputable def shoreRamp (X : ℝ) := max X 0

/-- Kernel of the forced recursion at consecutive log-spaced cutoffs. -/
noncomputable def shoreKernel (k : ℕ) (X : ℝ) := shoreWalk k (shoreDelta shoreH) X

noncomputable def shoreModel (f : ℕ → ℝ) (r : ℕ) (X : ℝ) :=
  ∑ k ∈ range r, f (r-1-k)*shoreWalk k shoreH X

noncomputable def shoreRead (f : ℕ → ℝ) (r : ℕ) (X : ℝ) :=
  ∑ k ∈ range r, f (r-1-k)*shoreKernel k X

lemma shore_model_zero (f : ℕ → ℝ) (X : ℝ) : shoreModel f 0 X = 0 := by
  simp [shoreModel]

lemma shore_model_step (f : ℕ → ℝ) (r : ℕ) (X : ℝ) :
    shoreModel f (r+1) X =
      (shoreModel f r (X-harborLeft)+shoreModel f r (X+harborRight))/2 + f r*shoreH X := by
  unfold shoreModel
  rw [sum_range_succ']
  simp only [Nat.succ_sub_one,Nat.sub_zero,shoreWalk,← sum_add_distrib]
  congr 1
  rw [Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [show r-(k+1)=r-1-k by omega]
  ring

lemma shore_read (f : ℕ → ℝ) (r : ℕ) (X : ℝ) :
    shoreDelta (shoreModel f r) X = shoreRead f r X := by
  unfold shoreDelta shoreModel shoreRead shoreKernel
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by rw [← mul_sub,← shore_delta];rfl

lemma shore_H (X : ℝ) : 0 ≤ shoreH X ∧ shoreH X ≤ 1 := by
  unfold shoreH;split <;> norm_num

lemma shore_atom (X : ℝ) :
    shoreDelta shoreH X = if X ≤ 0 ∧ 0 < X+shoreWidth then 1 else 0 := by
  have v := shore_const.2.2.2.2.1
  unfold shoreDelta shoreH
  split_ifs <;> first | norm_num;done | grind

lemma shore_kernel (k : ℕ) (X : ℝ) : 0 ≤ shoreKernel k X ∧ shoreKernel k X ≤ 1 := by
  unfold shoreKernel
  constructor
  · refine (shore_const_walk k 0 X).symm.trans_le (shore_order _ _ ?_)
    intros;rw [shore_atom];split <;> norm_num
  refine (shore_order _ _ (D₁:=fun _ => 1) ?_).trans_eq (shore_const_walk ..)
  intros;rw [shore_atom];split <;> norm_num

lemma shore_ramp (X : ℝ) :
    0 ≤ shoreDelta shoreRamp X ∧ shoreDelta shoreRamp X ≤ shoreWidth := by
  have v := shore_const.2.2.2.2.1
  unfold shoreDelta shoreRamp
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

lemma shore_exp (X : ℝ) :
    (Real.exp ((X-harborLeft)/2)+Real.exp ((X+harborRight)/2))/2 ≤
      97/100*Real.exp (X/2) := by
  have a : Real.exp (-harborLeft/2) ≤ 71/100 := by
    have e : Real.exp (-harborLeft/2)^2 = 1/2 := by
      rw [sq,← Real.exp_add,show -harborLeft/2 + -harborLeft/2 = -harborLeft by ring,
        Real.exp_neg,harborLeft,Real.exp_log (by norm_num)]
      norm_num
    nlinarith only [e]
  have b : Real.exp (harborRight/2) ≤ 123/100 := by
    have e : Real.exp (harborRight/2)^2 = 3/2 := by
      rw [sq,← Real.exp_add,add_halves,harborRight,Real.exp_sub,Real.exp_log (by norm_num),
        Real.exp_log (by norm_num)]
    nlinarith only [e]
  rw [show (X-harborLeft)/2=X/2+-harborLeft/2 by ring,add_div X harborRight 2,Real.exp_add,Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_left a (Real.exp_pos (X/2)).le,
    mul_le_mul_of_nonneg_left b (Real.exp_pos (X/2)).le]

lemma shore_h_exp (X : ℝ) : |shoreH X| ≤ Real.exp (X/2) := by
  rw [abs_of_nonneg (shore_H _).1,shoreH]
  split
  · exact Real.one_le_exp_iff.mpr (by linarith)
  exact (Real.exp_pos _).le

lemma shore_exp_ramp (r : ℕ) (X : ℝ) :
    |shoreWalk r shoreRamp X| ≤ 2*Real.exp (X/2) := by
  induction r generalizing X with
  | zero =>
    rw [shoreWalk,shoreRamp,abs_of_nonneg (le_max_right ..)]
    exact max_le (by linarith only [Real.add_one_le_exp (X/2)]) (by positivity)
  | succ r ih =>
    rw [shoreWalk,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [abs_add_le (shoreWalk r shoreRamp (X-harborLeft))
      (shoreWalk r shoreRamp (X+harborRight)),ih (X-harborLeft),ih (X+harborRight),
      shore_exp X,Real.exp_pos (X/2)]

lemma shore_exp_model (b : 0 ≤ B) (h : ∀ i, |f i| ≤ B) (r : ℕ) (X : ℝ) :
    |shoreModel f r X| ≤ 40*B*Real.exp (X/2) := by
  induction r generalizing X with
  | zero => rw [shore_model_zero,abs_zero];positivity
  | succ r ih =>
    rw [shore_model_step]
    refine (abs_add_le ..).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul]
    have p := mul_le_mul (h r) (shore_h_exp X) (abs_nonneg _) b
    linarith only [abs_add_le (shoreModel f r (X-harborLeft)) (shoreModel f r (X+harborRight)),
      ih (X-harborLeft),ih (X+harborRight),mul_le_mul_of_nonneg_left (shore_exp X) b,p,
      mul_nonneg b (Real.exp_pos (X/2)).le]

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

/-- Models and initial data removed, with no restriction at negative arguments. -/
structure ShoreResidual (F : ℕ → ℝ → ℝ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  start : ∀ X, F 0 X = 0
  base : ∀ r X, 0 ≤ X → X ≤ 1 → |F r X| ≤ C
  step : ∀ r X, 1 ≤ X →
    |F (r+1) X-(F r (X-harborLeft)+F r (X+harborRight))/2| ≤ C/X

lemma shore_tangent (a : 0 ≤ X) (b : 0 ≤ Y) :
    (1+X)*(Real.log (1+Y)-Real.log (1+X)) ≤ Y-X := by
  have p : 0 < 1+X := by positivity
  have q : 0 < 1+Y := by positivity
  have g := Real.log_le_sub_one_of_pos (div_pos q p)
  rw [Real.log_div q.ne' p.ne'] at g
  have f := mul_le_mul_of_nonneg_left g p.le
  rw [mul_sub _ _ 1,mul_div_cancel₀ _ p.ne'] at f
  linarith only [f]

lemma shore_gap (a : 1 ≤ X) :
    1/X + 16 * ((Real.log (1+(X-harborLeft))+Real.log (1+(X+harborRight)))/2) ≤
      16 * Real.log (1+X) := by
  obtain ⟨_,b,c,_,_,_,_,d⟩ := shore_const
  have p : 0 < X := by linarith only [a]
  have u : (1+X)*(1/X) ≤ 2 := by rw [← mul_div_assoc,div_le_iff₀ p];linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+X)
  linarith only [shore_tangent p.le (sub_nonneg.mpr (b.trans a)),
    shore_tangent p.le (add_nonneg p.le c.le),creek_scale,d,u]

lemma shore_grow (h : ShoreResidual F₀ C) (r : ℕ) (u : 0 ≤ X) :
    |F₀ r X| ≤ 16*C*(1+Real.log (1+X)) := by
  have p := h.nn
  have l := Real.log_nonneg (show 1 ≤ 1+X by linarith only [u])
  induction r generalizing X with
  | zero => rw [h.start,abs_zero];positivity
  | succ r ih =>
    rcases le_total X 1 with a|a
    · linarith only [h.base (r+1) X u a,mul_nonneg p l,p]
    obtain ⟨_,b,c,_⟩ := shore_const
    have r₁ := ih (X:=X-harborLeft) (sub_nonneg.mpr (b.trans a))
      (Real.log_nonneg (by linarith only [b,a]))
    have r₂ := ih (X:=X+harborRight) (by linarith only [u,c])
      (Real.log_nonneg (by linarith only [u,c]))
    let z := (F₀ r (X-harborLeft)+F₀ r (X+harborRight))/2
    have y : |z| ≤ (|F₀ r (X-harborLeft)|+|F₀ r (X+harborRight)|)/2 := by
      unfold z;rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_add_le ..) (by norm_num)
    have w := abs_sub_le (F₀ (r+1) X) z 0
    rw [sub_zero,sub_zero] at w
    have v := mul_le_mul_of_nonneg_left (shore_gap a) p
    rw [mul_add,← mul_div_assoc,mul_one] at v
    have s : |F₀ (r+1) X-z| ≤ C/X := h.step r X a
    linarith only [v,w,y,r₁,r₂,s]

lemma shore_unroll (h : ShoreResidual F₀ C) (p : 0 < Y) (r k : ℕ)
    (u : Y+k ≤ X) :
    |F₀ (r+k) X-shoreWalk k (F₀ r) X| ≤ k*(C/Y) := by
  induction k generalizing X with
  | zero => simp [shoreWalk]
  | succ k ih =>
    obtain ⟨_,b,c,_⟩ := shore_const
    rw [Nat.cast_succ] at u
    have n := Nat.cast_nonneg (α:=ℝ) k
    have e := (h.step (r+k) X (by linarith only [p,u,n])).trans
      (div_le_div_of_nonneg_left h.nn p (by linarith only [u,n] : Y ≤ X))
    have v := abs_le.mp (ih (X:=X-harborLeft) (by linarith only [u,b]))
    have w := abs_le.mp (ih (X:=X+harborRight) (by linarith only [u,c]))
    rw [Nat.add_succ,shoreWalk,Nat.cast_succ,abs_le]
    constructor <;> linarith only [v.1,v.2,w.1,w.2,(abs_le.mp e).1,(abs_le.mp e).2]

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

noncomputable def shoreRadius (X : ℝ) := √(√X)
noncomputable def shoreCost (C W : ℝ) := (4*C+32*C*(1+6*Real.log W))/W

lemma shore_radius : Tendsto shoreRadius atTop atTop :=
  Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop

lemma shore_four (a : 0 ≤ X) : shoreRadius X ^ 4 = X := by
  rw [shoreRadius,show 4=2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt a]

lemma shore_cost (C : ℝ) : Tendsto (shoreCost C) atTop (𝓝 0) := by
  have t : Tendsto (fun w : ℝ => Real.log w/w) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have u := ((tendsto_const_nhds (x:=36*C)).div_atTop
    (show Tendsto (fun w : ℝ => w) atTop atTop from tendsto_id)).add (t.const_mul (192*C))
  simp only [mul_zero,add_zero] at u
  refine u.congr fun w => ?_
  unfold shoreCost
  ring

lemma shore_radius_room (b : 2 ≤ W) (u : (k:ℝ) ≤ W^2) :
    W^4/2+k ≤ W^4 ∧ 1+(W^4+k+shoreWidth) ≤ W^6 := by
  have p : 4 ≤ W^2 := by nlinarith only [b]
  have q : 4*W^2 ≤ W^4 := by nlinarith only [mul_le_mul_of_nonneg_right p (sq_nonneg W)]
  have s : 4*W^4 ≤ W^6 := by
    linarith only [mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ W^4)]
  constructor <;> linarith only [p,q,s,u,shore_const.2.2.2.2.2.1]

lemma shore_radius_grow (h : ShoreResidual F₀ C) (b : 2 ≤ W)
    (u : (k:ℝ) ≤ W^2) (r : ℕ) (e : W^4-k ≤ X) (v : X ≤ W^4+k+shoreWidth) :
    |F₀ r X| ≤ 16*C*(1+6*Real.log W) := by
  obtain ⟨a,d⟩ := shore_radius_room b u
  have p : 0 ≤ X := by linarith only [e,a,show 0 ≤ W^4 by positivity]
  have l := Real.log_le_log (by positivity : 0 < 1+X) (le_trans
    (add_le_add_right v 1) d)
  rw [Real.log_pow] at l
  norm_num at l
  exact (shore_grow h r p).trans (mul_le_mul_of_nonneg_left (add_le_add_right l 1)
    (mul_nonneg (by norm_num) h.nn))

lemma shore_local_error (h : ShoreResidual F₀ C) (b : 2 ≤ W)
    (u : (k:ℝ) ≤ W^2) (r : ℕ) :
    W * |shoreDelta (F₀ (r+k)) (W^4)-shoreDelta (shoreWalk k (F₀ r)) (W^4)| ≤ 4*C := by
  have p : 0 < W := by linarith
  have a := (shore_radius_room b u).1
  have d : 0 < W^4/2 := by positivity
  have y := shore_unroll h d r k a
  have z := shore_unroll h d r k (show W^4/2+k ≤ W^4+shoreWidth by
    linarith only [a,shore_const.2.2.2.2.1])
  have t : W*(k*(C/(W^4/2))) ≤ 2*C := by
    rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ d]
    have w : W*k ≤ W^4 := by
      linarith only [mul_le_mul_of_nonneg_left u p.le,
        mul_le_mul_of_nonneg_right (by linarith only [b] : 1 ≤ W) (by positivity : 0 ≤ W^3)]
    linarith only [mul_le_mul_of_nonneg_right w h.nn]
  refine le_trans (b:=W*(k*(C/(W^4/2))+k*(C/(W^4/2)))) ?_
    (by rw [mul_add];linarith only [t])
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) p.le
  unfold shoreDelta
  constructor <;> linarith only [(abs_le.mp y).1,(abs_le.mp y).2,
    (abs_le.mp z).1,(abs_le.mp z).2]

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

lemma shore_residue (h : ShoreResidual F₀ C) (b : 2 ≤ W) (r : ℕ) :
    |shoreDelta (F₀ r) (W^4)| ≤ shoreCost C W := by
  let k := ⌊W^2⌋₊
  have p : 0 < W := by linarith
  have v := h.nn
  have l := Real.log_nonneg (show 1 ≤ W by linarith)
  have a : (k:ℝ) ≤ W^2 := Nat.floor_le (sq_nonneg _)
  rw [shoreCost,le_div_iff₀ p,mul_comm]
  rcases le_total r k with u|u
  · have a' : (r:ℝ) ≤ W^2 := le_trans (by exact_mod_cast u : (r:ℝ) ≤ k) a
    have e := shore_local_error h b a' 0
    rw [zero_add,show F₀ 0 = fun _ => 0 by funext X;exact h.start X,
      show shoreDelta (shoreWalk r (fun _ => 0)) (W^4) = 0 by
        rw [shoreDelta,shore_const_walk,shore_const_walk,sub_zero],sub_zero] at e
    exact e.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' u
  have z := shore_local_error h b a j
  have e := shore_smooth p.le (le_of_lt (Nat.lt_floor_add_one (W^2)))
    (by positivity : 0 ≤ 16*C*(1+6*Real.log W))
    (fun _ y g => shore_radius_grow h b a j y g)
  have y := mul_le_mul_of_nonneg_left (abs_sub_le (shoreDelta (F₀ (j+k)) (W^4))
    (shoreDelta (shoreWalk k (F₀ j)) (W^4)) 0) p.le
  rw [sub_zero,sub_zero] at y
  linarith only [z,e,y]

/-- Simultaneous in the reading date, including dates much larger
or much smaller than the height. -/
theorem shore_uniform (h : ShoreResidual F₀ C) (p : 0 < ε) :
    ∀ᶠ X in atTop, ∀ r, |shoreDelta (F₀ r) X| ≤ ε := by
  filter_upwards [eventually_ge_atTop 0,shore_radius.eventually (eventually_ge_atTop 2),
    ((shore_cost C).comp shore_radius).eventually (gt_mem_nhds p)] with X v b u r
  have y := shore_residue h b r
  rw [shore_four v] at y
  exact y.trans (le_of_lt u)

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

/-- The assumptions concern a single cutoff and one step. The forcing may
oscillate in sign, and need not have a limiting mean. -/
structure ShoreTrace (F : ℕ → ℝ → ℝ) (f : ℕ → ℝ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  input : ∀ i, |f i| ≤ C
  init : ∀ r X, |shoreWalk r (F 0) X| ≤ C*Real.exp (X/2)
  low : ∀ r X, 0 ≤ X → X ≤ 1 → |F r X| ≤ C
  step : ∀ r X, 1 ≤ X →
    |F (r+1) X-(F r (X-harborLeft)+F r (X+harborRight))/2-f r| ≤ C/X

noncomputable def shoreRest (F : ℕ → ℝ → ℝ) (f : ℕ → ℝ) (r : ℕ) (X : ℝ) :=
  F r X-shoreModel f r X-shoreWalk r (F 0) X

lemma shore_rest (h : ShoreTrace F₀ f C) : ShoreResidual (shoreRest F₀ f) (128*C) := by
  have p := h.nn
  refine ⟨by positivity,?_,?_,?_⟩
  · intro X
    rw [shoreRest,shore_model_zero,shoreWalk,sub_zero,sub_self]
  · intro r X u v
    have e : Real.exp (X/2) ≤ 3 := by
      exact (Real.exp_le_exp.mpr (by linarith only [v] : X/2 ≤ 1)).trans
        (by linarith only [Real.exp_one_lt_d9])
    unfold shoreRest
    refine (abs_sub ..).trans ((add_le_add (abs_sub ..) le_rfl).trans ?_)
    linarith only [shore_exp_model p h.input r X,h.low r X u v,h.init r X,
      mul_le_mul_of_nonneg_left e p,p]
  intro r X u
  have t : shoreH X = 1 := ite_eq_left (by linarith only [u])
  unfold shoreRest
  rw [shore_model_step,shoreWalk,t,mul_one]
  convert (h.step r X u).trans (div_le_div_of_nonneg_right
    (by linarith only [p] : C ≤ 128*C) (by linarith only [u])) using 2
  ring

lemma shore_chop (F : ℕ → ℝ → ℝ) (f : ℕ → ℝ) (r : ℕ) (X : ℝ) :
    shoreDelta (shoreRest F f r) X =
      shoreDelta (F r) X - shoreRead f r X - shoreWalk r (shoreDelta (F 0)) X := by
  rw [← shore_read,← shore_delta]
  unfold shoreDelta shoreRest
  ring

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

/-- The companion source of constant size λ. -/
lemma shore_ramp_trace :
    ShoreTrace (fun _ => shoreRamp) (fun _ => scale) 2 := by
  obtain ⟨_,b,c,_,_,_,_,w⟩ := shore_const
  refine ⟨by norm_num,fun _ => ?_,shore_exp_ramp,?_,?_⟩
  · rw [abs_of_pos scale_pos];linarith
  · intro _ X v z
    rw [shoreRamp,max_eq_left v,abs_of_nonneg v]
    linarith
  intro _ X v
  rw [shoreRamp,shoreRamp,shoreRamp,max_eq_left (by linarith only [v] : 0 ≤ X),
    max_eq_left (by linarith only [v,b] : 0 ≤ X-harborLeft),
    max_eq_left (by linarith only [v,c] : 0 ≤ X+harborRight),
    show X-(X-harborLeft+(X+harborRight))/2-scale=0 by linarith only [w],abs_zero]
  exact div_nonneg (by norm_num) (by linarith)

noncomputable def shoreTotal (X : ℝ) (r : ℕ) :=
  ∑ k ∈ range r, shoreKernel k X

/-- Auxiliary clipped displacement. -/
noncomputable def shoreSlope (r : ℕ) (X : ℝ) := shoreWalk r (shoreDelta shoreRamp) X

lemma shore_ramp_transfer (p : 0 < ε) :
    ∀ᶠ X in atTop, ∀ r,
      |shoreWidth - scale*shoreTotal X r - shoreSlope r X| ≤ ε := by
  filter_upwards [shore_uniform (shore_rest shore_ramp_trace) p,eventually_ge_atTop 0]
    with X h u r
  have v := h r
  rw [shore_chop,shoreRead,← Finset.mul_sum] at v
  have e : shoreDelta shoreRamp X = shoreWidth := by
    unfold shoreDelta shoreRamp
    rw [max_eq_left (by linarith only [u,shore_const.2.2.2.2.1] : 0 ≤ X+shoreWidth),
      max_eq_left u,add_sub_cancel_left]
  rw [e] at v
  exact v

lemma shore_mirror (X : ℝ) :
    shoreDelta shoreRamp X + shoreDelta shoreRamp (-X-shoreWidth) = shoreWidth := by
  have v := shore_const.2.2.2.2.1
  unfold shoreDelta shoreRamp
  simp only [max_def]
  split_ifs <;> linarith

lemma shore_symm (r : ℕ) (X : ℝ) :
    shoreSlope r (scale*r+X)+shoreSlope r (scale*r+(-X-shoreWidth)) = shoreWidth := by
  induction r generalizing X with
  | zero => simpa [shoreSlope,shoreWalk] using shore_mirror X
  | succ r ih =>
    obtain ⟨_,_,_,_,_,_,_,g⟩ := shore_const
    have e := ih (X+scale-harborLeft)
    have v := ih (X+scale+harborRight)
    unfold shoreSlope at *
    rw [shoreWalk,shoreWalk,Nat.cast_succ,
      show scale*((r:ℝ)+1)+X-harborLeft=scale*r+(X+scale-harborLeft) by ring,
      show scale*((r:ℝ)+1)+X+harborRight=scale*r+(X+scale+harborRight) by ring,
      show scale*((r:ℝ)+1)+(-X-shoreWidth)-harborLeft=
        scale*r+(-(X+scale+harborRight)-shoreWidth) by linarith only [g],
      show scale*((r:ℝ)+1)+(-X-shoreWidth)+harborRight=
        scale*r+(-(X+scale-harborLeft)-shoreWidth) by linarith only [g]]
    linarith only [e,v]

lemma shore_flat (b : 0 ≤ B) (h : ∀ X, |D₀ X| ≤ B) (p : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ X, |shoreDelta (shoreWalk r D₀) X| ≤ ε := by
  let W := (2*B+1)/ε
  have t : 0 < W := by unfold W;positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (W^2))]
    with r a X
  have e := shore_smooth t.le (by linarith only [a] : W^2 ≤ (r:ℝ)+1) b
    (X:=X) (D₀:=D₀) (fun y _ _ => h y)
  apply le_of_mul_le_mul_left _ t
  exact e.trans (by unfold W;rw [div_mul_cancel₀ _ p.ne'];linarith)

lemma shore_half : Tendsto (fun r : ℕ => shoreSlope r (scale*r)) atTop (𝓝 (shoreWidth/2)) := by
  have d : 0 ≤ shoreWidth := by linarith only [shore_const.2.2.2.2.1]
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  have h (X : ℝ) : |shoreDelta shoreRamp X| ≤ shoreWidth := by
    rw [abs_of_nonneg (shore_ramp X).1]
    exact (shore_ramp X).2
  filter_upwards [shore_flat d h p] with r u
  have e := u (scale*r-shoreWidth)
  rw [shoreDelta,sub_add_cancel,abs_le] at e
  have w := shore_symm r 0
  rw [add_zero,neg_zero,zero_sub,← sub_eq_add_neg] at w
  rw [Real.dist_eq,abs_lt]
  unfold shoreSlope at *
  constructor <;> linarith only [w,e.1,e.2,p]

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

lemma shore_date_top : Tendsto (fun r : ℕ => scale*r) atTop atTop := by
  refine tendsto_atTop.2 fun X => ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (X/scale))] with r h
  rw [mul_comm]
  exact (div_le_iff₀ scale_pos).mp h

lemma shore_early_atom (d : 0 < δ) (u : scale*k+δ ≤ scale*r) (j : ℕ) :
    δ^2*(shoreWidth - shoreDelta shoreRamp (shoreSite k j (scale*r))) ≤ 2*shoreZ k j^2 := by
  let X := shoreSite k j (scale*r)
  obtain ⟨_,_,_,_,p,q,v,w⟩ := shore_const
  have e : X = scale*r-scale*k+shoreWidth/2*shoreZ k j := by
    unfold X shoreSite shoreZ
    linear_combination - (k:ℝ)/2*v - (k:ℝ)/2*w
  rcases le_total 0 X with a|a
  · have f : shoreDelta shoreRamp X = shoreWidth := by
      unfold shoreDelta shoreRamp
      rw [max_eq_left (by linarith only [a,p] : 0 ≤ X+shoreWidth),
        max_eq_left a,add_sub_cancel_left]
    rw [f,sub_self,mul_zero]
    positivity
  have n : shoreZ k j ≤ 0 := by
    by_contra! h
    linarith only [e,a,u,d,mul_pos (by linarith only [p] : 0 < shoreWidth) h]
  have z : δ ≤ -shoreZ k j := by
    linarith only [e,a,u,mul_nonneg (sub_nonneg.mpr q) (neg_nonneg.mpr n)]
  have l := pow_le_pow_left₀ d.le z 2
  rw [neg_sq] at l
  have g : shoreWidth-shoreDelta shoreRamp X ≤ 2 := by
    linarith only [q,(shore_ramp X).1]
  linarith only [l,mul_le_mul_of_nonneg_left g (sq_nonneg δ)]

lemma shore_early_average (d : 0 < δ) (u : scale*k+δ ≤ scale*r) :
    δ^2*(shoreWidth - shoreSlope k (scale*r)) ≤ 2*(k:ℝ) := by
  let f := fun j => shoreDelta shoreRamp (shoreSite k j (scale*r))
  have a : shoreSlope k (scale*r) = shoreMean k f := shore_row ..
  have h := shore_mean_le k (f:=fun j => δ^2*(shoreWidth-f j))
    (F:=fun j => 2*shoreZ k j^2) (fun j _ => shore_early_atom d u j)
  rw [shore_mean_mul,shore_mean_sub,shore_mean_const,shore_mean_mul,shore_variance] at h
  rw [a]
  exact h

lemma shore_early (d : 0 < δ) (p : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ (1-δ)*r →
      shoreTotal (scale*r) k ≤ ε := by
  have u := scale_pos
  have v : 0 < ε*scale/2 := by positivity
  have e : 0 < (δ*scale)^2*(ε*scale/2) := by positivity
  filter_upwards [shore_date_top.eventually (shore_ramp_transfer v),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_gt_atTop (2/((δ*scale)^2*(ε*scale/2)))),
    eventually_gt_atTop 0] with r b l a k q
  have g : 0 < (r:ℝ) := by exact_mod_cast a
  have t := shore_early_average (by positivity : 0 < δ*scale*r)
    (show scale*k+δ*scale*r ≤ scale*r by linarith only [mul_le_mul_of_nonneg_left q u.le])
  have z : shoreWidth-shoreSlope k (scale*r) ≤ ε*scale/2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (δ*scale*r)^2)
    have h : (k:ℝ) ≤ r := by linarith only [q,mul_pos d g]
    linarith only [t,h,mul_lt_mul_of_pos_right ((div_lt_iff₀ e).mp l) g]
  apply le_of_mul_le_mul_left _ u
  linarith only [z,(abs_le.mp (b k)).1]

noncomputable def shoreWeight := shoreWidth/(2*scale)

lemma shore_weight : 0 < shoreWeight ∧ shoreWeight ≤ 8 := by
  have p := scale_pos
  have q : 0 < shoreWidth := by linarith only [shore_const.2.2.2.2.1]
  exact ⟨div_pos q (by positivity),(div_le_iff₀ (by positivity : 0 < 2*scale)).mpr
    (by linarith only [creek_scale,shore_const.2.2.2.2.2.1])⟩

lemma shore_identity : scale*shoreWeight = shoreWidth/2 := by
  unfold shoreWeight
  have p := scale_pos
  field_simp

theorem shore_total_limit :
    Tendsto (fun r : ℕ => shoreTotal (scale*r) r) atTop (𝓝 shoreWeight) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  have u := scale_pos
  have v : 0 < ε*scale/2 := by positivity
  filter_upwards [shore_date_top.eventually (shore_ramp_transfer v),
    Metric.tendsto_nhds.mp shore_half _ v] with r b l
  have h := abs_le.mp (b r)
  rw [Real.dist_eq,abs_lt] at l ⊢
  constructor <;> apply lt_of_mul_lt_mul_left _ u.le <;>
    linarith only [shore_identity,h.1,h.2,l.1,l.2]

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

/-- The unique column which can contribute at row k, when it exists. -/
def ShoreIndex (r k j : ℕ) :=
  shoreSite k j (scale*r) ≤ 0 ∧ 0 < shoreSite k j (scale*r)+shoreWidth

lemma shore_disjoint (u : ShoreIndex r k i) (v : ShoreIndex r k j) : i ≤ j := by
  by_contra! h
  have a : (j:ℝ)+1 ≤ i := by exact_mod_cast h
  have b : 0 ≤ shoreWidth := by linarith only [shore_const.2.2.2.2.1]
  unfold ShoreIndex shoreSite at u v
  linarith only [u.1,v.2,mul_le_mul_of_nonneg_left a b]

lemma shore_site_center (r k j : ℕ) :
    shoreSite k j (scale*r) = scale*((r:ℝ)-k)+shoreWidth/2*(2*j-k) := by
  obtain ⟨_,_,_,_,_,_,v,w⟩ := shore_const
  unfold shoreSite
  linear_combination - (k:ℝ)/2*v - (k:ℝ)/2*w

lemma shore_position (u : ShoreIndex r k j) (v : k ≤ r) :
    2*j ≤ k ∧ 2*((k:ℝ)+1-j) ≤ r+4 := by
  obtain ⟨_,_,a,_,b,_,g,h⟩ := shore_const
  have p := scale_pos
  have d : 0 < shoreWidth := by linarith only [b]
  have z : 0 ≤ (r:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast v)
  unfold ShoreIndex at u
  rw [shore_site_center] at u
  constructor
  · have w : 2*(j:ℝ) ≤ k := by
      apply le_of_mul_le_mul_left _ d
      linarith only [mul_nonneg p.le z,u.1]
    exact_mod_cast w
  apply le_of_mul_le_mul_left _ d
  linarith only [u.2,mul_le_mul_of_nonneg_right
    (by linarith only [a,g,h] : 2*scale ≤ shoreWidth) z]

lemma shore_index (h : shoreKernel k (scale*r) ≠ 0) : ∃ j, ShoreIndex r k j := by
  by_contra! p
  apply h
  rw [shoreKernel,shore_row]
  refine sum_eq_zero fun j _ => ?_
  unfold ShoreIndex at p
  rw [shore_atom,ite_eq_right (p j),mul_zero]

lemma shore_value (u : ShoreIndex r k j) (v : k ≤ r) :
    shoreKernel k (scale*r) = shoreProb k j := by
  rw [shoreKernel,shore_row,sum_eq_single j]
  · unfold ShoreIndex at u
    rw [shore_atom,ite_eq_left u,mul_one]
  · intro i _ h
    have e : ¬ ShoreIndex r k i :=
      fun w => h (le_antisymm (shore_disjoint w u) (shore_disjoint u w))
    unfold ShoreIndex at e
    rw [shore_atom,ite_eq_right e,mul_zero]
  · have a := (shore_position u v).1
    intro w
    rw [mem_range] at w
    omega

lemma shore_next (u : ShoreIndex r k j) :
    ∃ i, j ≤ i ∧ ShoreIndex r (k+1) i := by
  obtain ⟨b,_,c,_,_,_,p,_⟩ := shore_const
  have f : shoreSite (k+1) j (scale*r) = shoreSite k j (scale*r)-harborLeft := by
    unfold shoreSite;push_cast;ring
  have g : shoreSite (k+1) (j+1) (scale*r) = shoreSite k j (scale*r)+harborRight := by
    unfold shoreSite;rw [← p];push_cast;ring
  rcases lt_or_ge 0 (shoreSite (k+1) j (scale*r)+shoreWidth) with h|h
  · exact ⟨j,le_rfl,by rw [f];linarith only [u.1,b],h⟩
  refine ⟨j+1,by omega,?_,?_⟩
  · linarith only [f,g,h,p]
  linarith only [u.2,g,c]

lemma shore_next_two (u : ShoreIndex r k j) :
    ∃ i, j+1 ≤ i ∧ ShoreIndex r (k+2) i := by
  obtain ⟨l,a,b⟩ := shore_next u
  obtain ⟨i,c,d⟩ := shore_next b
  refine ⟨i,?_,d⟩
  by_contra! p
  have e : i = j := by omega
  subst i
  have f : shoreSite (k+2) j (scale*r) = shoreSite k j (scale*r)-2*harborLeft := by
    unfold shoreSite;push_cast;ring
  obtain ⟨_,_,_,_,_,_,g,h⟩ := shore_const
  linarith only [scale_pos,g,h,f,d.2,u.1]

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

lemma shore_mono (h : i ≤ j) (u : 2*j ≤ k) :
    shoreProb k i ≤ shoreProb k j := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have e : k.choose i ≤ k.choose j := by
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  exact_mod_cast e

lemma shore_ratio (u : j ≤ k) :
    ((k:ℝ)+1)*shoreProb k j = 2*((k:ℝ)+1-j)*shoreProb (k+1) j := by
  have v := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_mul_succ_eq k j)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : j ≤ k+1),Nat.cast_succ] at v
  unfold shoreProb
  rw [pow_succ]
  field_simp
  linarith only [v]

lemma shore_ratio_up (k j : ℕ) :
    ((k:ℝ)+1)*shoreProb k j = 2*((j:ℝ)+1)*shoreProb (k+1) (j+1) := by
  have v := congrArg (fun n : ℕ => (n:ℝ)) (Nat.add_one_mul_choose_eq k j)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_succ,Nat.cast_succ] at v
  unfold shoreProb
  rw [pow_succ]
  field_simp
  linarith only [v]

lemma shore_ratio_two (u : j ≤ k) :
    ((k:ℝ)+1)*shoreProb k j ≤ ((k:ℝ)+2)*shoreProb (k+2) (j+1) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+2)
  rw [shore_ratio u]
  have z := shore_ratio_up (k+1) j
  rw [Nat.cast_succ] at z
  have v : 4*((j:ℝ)+1)*((k:ℝ)+1-j) ≤ ((k:ℝ)+2)^2 :=
    by linarith only [sq_nonneg ((k:ℝ)-2*j)]
  linarith only [congrArg (fun x : ℝ => 2*((k:ℝ)+1-j)*x) z,
    mul_le_mul_of_nonneg_right v (shore_nn (k+2) (j+1))]

lemma shore_ratio_one (h : k+1 ≤ r) :
    ((k:ℝ)+1)*shoreKernel k (scale*r) ≤ ((r:ℝ)+4)*shoreKernel (k+1) (scale*r) := by
  by_cases e : shoreKernel k (scale*r) = 0
  · rw [e,mul_zero]
    exact mul_nonneg (by positivity) (shore_kernel ..).1
  obtain ⟨j,u⟩ := shore_index e
  obtain ⟨i,p,q⟩ := shore_next u
  obtain ⟨a,b⟩ := shore_position u (by omega)
  rw [shore_value u (by omega),shore_value q h,shore_ratio (by omega : j ≤ k)]
  exact (mul_le_mul_of_nonneg_right b (shore_nn ..)).trans
    (mul_le_mul_of_nonneg_left (shore_mono p (shore_position q h).1) (by positivity))

lemma shore_ratio_pair (h : k+2 ≤ r) :
    ((k:ℝ)+1)*shoreKernel k (scale*r) ≤ ((k:ℝ)+2)*shoreKernel (k+2) (scale*r) := by
  by_cases e : shoreKernel k (scale*r) = 0
  · rw [e,mul_zero]
    exact mul_nonneg (by positivity) (shore_kernel ..).1
  obtain ⟨j,u⟩ := shore_index e
  obtain ⟨i,p,q⟩ := shore_next_two u
  have a := (shore_position u (by omega)).1
  rw [shore_value u (by omega),shore_value q h]
  exact (shore_ratio_two (by omega : j ≤ k)).trans
    (mul_le_mul_of_nonneg_left (shore_mono p (shore_position q h).1) (by positivity))

/-- Uniform two-row comparison, allowing a last single row. -/
theorem shore_compare (p : k ≤ l) (q : l ≤ r) :
    ((k:ℝ)+1)*shoreKernel k (scale*r) ≤ ((r:ℝ)+4)*shoreKernel l (scale*r) := by
  suffices h : ∀ n k : ℕ, k+n = l →
      ((k:ℝ)+1)*shoreKernel k (scale*r) ≤ ((r:ℝ)+4)*shoreKernel l (scale*r) from
    h (l-k) k (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i e
    match n with
    | 0 =>
      rw [Nat.add_zero] at e
      subst i
      exact mul_le_mul_of_nonneg_right (by
        linarith only [show (l:ℝ) ≤ r by exact_mod_cast q]) (shore_kernel ..).1
    | 1 => rw [← e];exact shore_ratio_one (e.trans_le q)
    | m+2 =>
      refine (shore_ratio_pair (show i+2 ≤ r by omega)).trans
        (le_trans ?_ (ih m (by omega) (i+2) (by omega)))
      exact mul_le_mul_of_nonneg_right (by push_cast;linarith) (shore_kernel ..).1

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

noncomputable def shoreLift (r k : ℕ) :=
  ((k:ℝ)+1)*shoreKernel k (scale*r)/((r:ℝ)+4)

/-- The greatest of the rescaled earlier columns. -/
noncomputable def shoreUp (r : ℕ) : ℕ → ℝ
  | 0 => shoreLift r 0
  | k+1 => max (shoreUp r k) (shoreLift r (k+1))

lemma shore_up (r k : ℕ) :
    0 ≤ shoreUp r k ∧ shoreLift r k ≤ shoreUp r k := by
  have a : 0 ≤ shoreLift r k :=
    div_nonneg (mul_nonneg (by positivity) (shore_kernel ..).1) (by positivity)
  have e : shoreLift r k ≤ shoreUp r k := by
    cases k with
    | zero => rw [shoreUp]
    | succ k => rw [shoreUp];exact le_max_right .. 
  exact ⟨a.trans e,e⟩

lemma shore_rise (r : ℕ) : Monotone (shoreUp r) :=
  monotone_nat_of_le_succ fun k => by rw [shoreUp];exact le_max_left ..

lemma shore_meet (p : k ≤ l) (q : l ≤ r) :
    shoreUp r k ≤ shoreKernel l (scale*r) := by
  have e (i : ℕ) (u : i ≤ l) : shoreLift r i ≤ shoreKernel l (scale*r) := by
    rw [shoreLift,div_le_iff₀ (by positivity : 0 < (r:ℝ)+4),mul_comm (shoreKernel l _)]
    exact shore_compare u q
  induction k with
  | zero => rw [shoreUp];exact e _ p
  | succ k ih => rw [shoreUp];exact max_le (ih (by omega)) (e _ p)

noncomputable def shoreLoss (r : ℕ) :=
  ∑ k ∈ range r, (shoreKernel k (scale*r)-shoreUp r k)

lemma shore_loss_nn (r : ℕ) : 0 ≤ shoreLoss r :=
  sum_nonneg fun _ u => sub_nonneg.mpr (shore_meet le_rfl (mem_range.mp u).le)

lemma shore_near (p : 0 < δ) (a : 4 ≤ δ*r) (b : (1-δ)*r ≤ (k:ℝ)+1) :
    shoreKernel k (scale*r)-shoreUp r k ≤ 2*δ*shoreKernel k (scale*r) := by
  refine (sub_le_sub_left (shore_up r k).2 _).trans ?_
  have h : (1-2*δ)*((r:ℝ)+4) ≤ k+1 := by linarith only [a,b,p]
  have e : (1-2*δ)*shoreKernel k (scale*r) ≤ shoreLift r k := by
    rw [shoreLift,le_div_iff₀ (by positivity : 0 < (r:ℝ)+4)]
    linarith only [mul_le_mul_of_nonneg_right h (shore_kernel k (scale*r)).1]
  linarith only [e]

lemma shore_loss_bound (p : 0 < δ) (a : 4 ≤ δ*r) (b : (1-δ)*r ≤ (l:ℝ)+1)
    (u : l ≤ r) :
    shoreLoss r ≤ shoreTotal (scale*r) l+2*δ*shoreTotal (scale*r) r := by
  unfold shoreLoss shoreTotal
  rw [← sum_range_add_sum_Ico _ u]
  refine add_le_add (sum_le_sum fun k _ => sub_le_self _ (shore_up ..).1) ?_
  calc
    _ ≤ ∑ k ∈ Ico l r, 2*δ*shoreKernel k (scale*r) := by
      exact sum_le_sum fun k v => shore_near p a (b.trans
        (by linarith only [show (l:ℝ) ≤ k by exact_mod_cast (mem_Ico.mp v).1]))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (fun _ x => mem_range.mpr (mem_Ico.mp x).2) (fun _ _ _ => (shore_kernel ..).1))
        (by positivity)

/-- The increasing minorant has asymptotically full mass. -/
lemma shore_loss : Tendsto shoreLoss atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  let δ := min (1/2) (ε/40)
  have p : 0 < δ := by unfold δ;positivity
  have d : δ ≤ ε/40 := min_le_right ..
  have f : δ ≤ 1/2 := min_le_left ..
  filter_upwards [shore_total_limit.eventually (gt_mem_nhds
    (by linarith only [shore_weight.2] : shoreWeight < 9)),
    shore_early p (by positivity : 0 < ε/2),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (4/δ))]
    with r b c a
  let l := ⌊(1-δ)*r⌋₊
  have z : (l:ℝ) ≤ (1-δ)*r := Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have g : l ≤ r := by
    have w : (l:ℝ) ≤ r := by linarith only [z,mul_nonneg p.le (Nat.cast_nonneg (α:=ℝ) r)]
    exact_mod_cast w
  have v := shore_loss_bound p (by rw [mul_comm];exact (div_le_iff₀ p).mp a)
    (Nat.lt_floor_add_one _).le g
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (shore_loss_nn _)]
  linarith only [v,c l z,mul_lt_mul_of_pos_left b p,d,e]

lemma shore_up_limit : Tendsto (fun r => shoreUp r r) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have h (X : ℝ) : |shoreH X| ≤ 1 := by
    rw [abs_of_nonneg (shore_H _).1];exact (shore_H _).2
  filter_upwards [shore_flat zero_le_one h (half_pos e)] with r p
  have u := p (scale*r)
  rw [shore_delta] at u
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (shore_up r r).1]
  exact ((shore_meet le_rfl le_rfl).trans ((le_abs_self _).trans u)).trans_lt (by linarith)

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

/-- Prefix control is enough. Summation by parts in reverse date order. -/
lemma shore_abel (h : ∀ m, ∑ i ∈ range m, f i ≤ C) (r : ℕ) :
    (∑ k ∈ range r, f (r-1-k)*shoreUp r k) ≤ C*shoreUp r r := by
  let G := fun k => (C - ∑ i ∈ range (r-k), f i)*shoreUp r k
  have v (k : ℕ) (u : k ∈ range r) :
      f (r-1-k)*shoreUp r k ≤ G (k+1)-G k := by
    have e := mem_range.mp u
    have t := mul_le_mul_of_nonneg_left (shore_rise r (Nat.le_succ k))
      (sub_nonneg.mpr (h (r-(k+1))))
    unfold G
    rw [show r-k=r-(k+1)+1 by omega,sum_range_succ,show r-1-k=r-(k+1) by omega]
    linarith only [t]
  have z : 0 ≤ G 0 := mul_nonneg (sub_nonneg.mpr (h _)) (shore_up ..).1
  have p : G r = C * shoreUp r r := by simp [G]
  exact (sum_le_sum v).trans (by rw [sum_range_sub,p];exact sub_le_self _ z)

lemma shore_abel_cost (h : ∀ m, ∑ i ∈ range m, f i ≤ C) (b : ∀ i, f i ≤ B) (r : ℕ) :
    shoreRead f r (scale*r) ≤ C*shoreUp r r+B*shoreLoss r := by
  refine le_trans ?_ (add_le_add (shore_abel h r) (le_refl _))
  rw [shoreLoss,mul_sum,← sum_add_distrib,shoreRead]
  refine sum_le_sum fun k u => ?_
  have e := mul_le_mul_of_nonneg_right (b (r-1-k))
    (sub_nonneg.mpr (shore_meet le_rfl (mem_range.mp u).le))
  linarith only [e]

lemma shore_under (h : ∀ᶠ m : ℕ in atTop, ∑ i ∈ range m, f i ≤ C*m)
    (b : ∀ i, f i ≤ B) (p : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, shoreRead f r (scale*r) ≤ C*shoreWeight+ε := by
  let g := fun i => f i - C
  have y (m : ℕ) : ∑ i ∈ range m, g i = (∑ i ∈ range m, f i)-C*m := by
    simp [g,sum_sub_distrib,mul_comm]
  obtain ⟨N,a⟩ := eventually_atTop.mp h
  let U := (N:ℝ)*|B-C|
  have t (m : ℕ) : ∑ i ∈ range m, g i ≤ U := by
    rcases le_total N m with v|v
    · rw [y]
      exact (sub_nonpos.mpr (a m v)).trans (by unfold U;positivity)
    refine (sum_le_sum (g:=fun _ => |B-C|) (s:=range m)
      (fun i _ => (show f i - C ≤ B - C by linarith only [b i]).trans (le_abs_self _))).trans ?_
    simp only [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast v : (m:ℝ) ≤ N) (abs_nonneg _)
  have v : Tendsto (fun r : ℕ => U*shoreUp r r+(B-C)*shoreLoss r+
      C*shoreTotal (scale*r) r) atTop (𝓝 (C*shoreWeight)) := by
    simpa only [mul_zero,add_zero,zero_add] using
      ((shore_up_limit.const_mul U).add (shore_loss.const_mul (B-C))).add
        (shore_total_limit.const_mul C)
  filter_upwards [v.eventually (gt_mem_nhds (show C*shoreWeight < C*shoreWeight+ε by
    linarith))] with r u
  have e := shore_abel_cost t (B:=B-C) (fun i => show f i - C ≤ B - C by linarith only [b i]) r
  have z : shoreRead g r (scale*r) =
      shoreRead f r (scale*r)-C*shoreTotal (scale*r) r := by
    simp only [shoreRead,g,sub_mul,sum_sub_distrib,shoreTotal,mul_sum]
  rw [z] at e
  linarith only [e,u]

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

lemma shore_negative (f : ℕ → ℝ) (r : ℕ) (X : ℝ) :
    shoreRead (fun i => -f i) r X = -shoreRead f r X := by
  simp only [shoreRead,neg_mul,sum_neg_distrib]

lemma shore_read_bounds (b : ∀ i, |f i| ≤ B)
    (a : ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
      (b₁-δ)*m ≤ ∑ i ∈ range m, f i ∧ ∑ i ∈ range m, f i ≤ (b₂+δ)*m)
    (p : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      b₁*shoreWeight-ε ≤ shoreRead f r (scale*r) ∧
      shoreRead f r (scale*r) ≤ b₂*shoreWeight+ε := by
  have t := a (ε/16) (by positivity)
  have e := shore_under (t.mono (fun _ z => z.2)) (fun i => (abs_le.mp (b i)).2) (half_pos p)
  have g : ∀ᶠ m : ℕ in atTop,
      ∑ i ∈ range m, -f i ≤ -(b₁-ε/16)*m := by
    filter_upwards [t] with m u
    rw [sum_neg_distrib,neg_mul]
    exact neg_le_neg u.1
  have y := shore_under g (B:=B) (fun i => by linarith only [(abs_le.mp (b i)).1])
    (half_pos p)
  filter_upwards [e,y] with r z v
  rw [shore_negative] at v
  constructor <;> linarith only [z,v,mul_le_mul_of_nonneg_left shore_weight.2 p.le]

lemma shore_read_error (h : ShoreTrace F₀ f C) (b : ∀ X, |F₀ 0 X| ≤ C) (p : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, |shoreDelta (F₀ r) (scale*r)-shoreRead f r (scale*r)| ≤ ε := by
  filter_upwards [shore_date_top.eventually (shore_uniform (shore_rest h) (half_pos p)),
    shore_flat h.nn b (half_pos p)] with r u v
  have g := u r
  have e := v (scale*r)
  rw [shore_chop,abs_le] at g
  rw [shore_delta,abs_le] at e
  rw [abs_le]
  constructor <;> linarith only [g.1,g.2,e.1,e.2]

/-- At the central date, the increment across a factor of three reads
the prefix bounds of the source, with mass log(3)/(2*scale).
No assertion on moving intervals of source dates is required. -/
theorem shore_central (h : ShoreTrace F₀ f C) (b : ∀ X, |F₀ 0 X| ≤ C)
    (a : ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
      (b₁-δ)*m ≤ ∑ i ∈ range m, f i ∧ ∑ i ∈ range m, f i ≤ (b₂+δ)*m)
    (p : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      b₁*shoreWeight-ε ≤ shoreDelta (F₀ r) (scale*r) ∧
      shoreDelta (F₀ r) (scale*r) ≤ b₂*shoreWeight+ε := by
  filter_upwards [shore_read_bounds h.input a (half_pos p),
    shore_read_error h b (half_pos p)] with r v u
  rw [abs_le] at u
  constructor <;> linarith only [u.1,u.2,v.1,v.2]

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

/-- The full signed series at a fixed date, by antiperiodicity. -/
lemma strand_limit (r : ℕ) :
    ∃ p : ℝ, Tendsto (brookBand r 1) atTop (𝓝 p) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.mpr fun ε h => ?_
  have t : Tendsto (fun n : ℕ => 3*(2:ℝ)^r/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N,a,b⟩ := ((eventually_gt_atTop 0).and
    (t.eventually (gt_mem_nhds h))).exists
  refine ⟨N,fun n u => ?_⟩
  rw [Real.dist_eq,creek_join r a u,add_sub_cancel_left]
  exact (pond_short a u (pond_bit_bound r) (pond_flip r)).trans_lt b

noncomputable def strandP (r : ℕ) := (strand_limit r).choose
noncomputable def strandStep (r : ℕ) := strandP (r+1)-strandP r

lemma strand_series (r : ℕ) : Tendsto (brookBand r 1) atTop (𝓝 (strandP r)) :=
  (strand_limit r).choose_spec

lemma strand_tail (r : ℕ) (u : 0 < L) :
    Tendsto (brookBand r L) atTop (𝓝 (strandP r-brookBand r 1 L)) := by
  refine ((strand_series r).sub_const (brookBand r 1 L)).congr' ?_
  filter_upwards [eventually_ge_atTop L] with N v
  rw [creek_join r u v,add_sub_cancel_left]

lemma strand_near (r : ℕ) : |strandP r - pondP r| ≤ 3 := by
  refine le_of_tendsto ((strand_series r).sub_const (pondP r)).abs ?_
  filter_upwards [eventually_gt_atTop (2^r)] with N v
  have t := pond_long v
  rw [brook_range _ (le_refl 1 : 0 < (1:ℕ)) (show 1 ≤ N from lt_of_le_of_lt (Nat.zero_le _) v)] at t
  simpa [brookBand] using t

lemma strand_zero (N : ℕ) : |brookBand 0 1 N| ≤ 3 := by
  rcases Nat.eq_zero_or_pos N with rfl|u
  · simp [brookBand]
  simpa [brookBand] using pond_short (Nat.zero_lt_succ 0) u (pond_bit_bound 0) (pond_flip 0)

lemma strand_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |strandStep i| ≤ C := by
  obtain ⟨c,p,f⟩ := creek_slope
  refine ⟨6+2*c,by positivity,fun i => ?_⟩
  have e := f i 1
  rw [Nat.cast_one,abs_le] at e
  have q := abs_le.mp (strand_near i)
  have z := abs_le.mp (strand_near (i+1))
  rw [strandStep,abs_le]
  constructor <;> linarith only [e.1,e.2,q.1,q.2,z.1,z.2]

lemma strand_prefix (a : Tendsto basinOneFraction atTop (𝓝 ρ)) (h : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      (9/35*scale*(1-ρ)-ε)*m ≤ ∑ i ∈ range m, strandStep i ∧
      ∑ i ∈ range m, strandStep i ≤ (scale*(1-ρ)+ε)*m := by
  filter_upwards [pond_band a (half_pos h),(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((3+|strandP 0|)/(ε/2))),eventually_gt_atTop 0] with m u v w
  have l := (div_le_iff₀ (half_pos h)).mp v
  have p : 0 < (m:ℝ) := by exact_mod_cast w
  have t := (lt_div_iff₀ p).mp u.1
  have b := (div_lt_iff₀ p).mp u.2
  have j := abs_le.mp (strand_near m)
  unfold strandStep
  rw [sum_range_sub]
  constructor <;> linarith only [t,b,j.1,j.2,l,le_abs_self (strandP 0),neg_le_abs (strandP 0)]

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

/-- Half-open cutoff. Exact even at integer powers. -/
noncomputable def strandCut (X : ℝ) : ℕ := ⌈Real.exp X⌉₊
noncomputable def strandF (r : ℕ) (X : ℝ) := brookBand r 1 (strandCut X)

lemma strand_cut_pos (X : ℝ) : 0 < strandCut X := Nat.ceil_pos.mpr (Real.exp_pos _)

lemma strand_ceil (X : ℝ) : Real.exp X ≤ strandCut X ∧ (strandCut X:ℝ) < Real.exp X+1 :=
  ⟨Nat.le_ceil _,Nat.ceil_lt_add_one (Real.exp_pos _).le⟩

lemma strand_left (X : ℝ) :
    strandCut (X-harborLeft) = brookHalf (strandCut X) := by
  have h (n : ℕ) :
      strandCut (X-harborLeft) ≤ n ↔ brookHalf (strandCut X) ≤ n := by
    have e : brookHalf (strandCut X) ≤ n ↔ strandCut X ≤ 2*n := by unfold brookHalf;omega
    rw [e,strandCut,strandCut,Nat.ceil_le,Nat.ceil_le,(harbor_shift X).1,div_le_iff₀ (by norm_num)]
    push_cast
    rw [mul_comm]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

lemma strand_right (X : ℝ) :
    let A := strandCut (X+harborRight)
    let B := 3*brookHalf (strandCut X)
    A ≤ B ∧ B ≤ A+2 := by
  dsimp only
  rw [← strand_left]
  have z := (strand_ceil (X+harborRight)).1
  have y := strand_ceil (X-harborLeft)
  rw [(harbor_shift X).2] at z
  rw [(harbor_shift X).1] at y
  constructor
  · rw [strandCut,Nat.ceil_le,(harbor_shift X).2,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left y.1 (by norm_num)
  have f : (3:ℝ)*strandCut (X-harborLeft) < (strandCut (X+harborRight):ℝ)+3 := by
    linarith only [z,y.2]
  have a : 3*strandCut (X-harborLeft) < strandCut (X+harborRight)+3 := by exact_mod_cast f
  omega

lemma strand_low (r : ℕ) (_u : 0 ≤ X) (v : X ≤ 1) : |strandF r X| ≤ 3 := by
  have y : strandCut X ≤ 3 := by
    rw [strandCut,Nat.ceil_le]
    push_cast
    exact (Real.exp_le_exp.mpr v).trans (by linarith only [Real.exp_one_lt_d9])
  refine (brook_size r (show 0 < 1 by decide) (strand_cut_pos X)).trans ?_
  rw [Nat.cast_one,div_one]
  exact_mod_cast (show strandCut X - 1 ≤ 3 by omega)

lemma strand_right_error (r : ℕ) (u : 1 ≤ X) :
    |brookBand r 1 (3*brookHalf (strandCut X)) - strandF r (X+harborRight)| ≤ 2/X := by
  obtain ⟨z,t⟩ := strand_right X
  have v := strand_cut_pos (X+harborRight)
  rw [strandF,creek_join _ v z,add_sub_cancel_left]
  refine (brook_size r v z).trans ?_
  have h : X ≤ strandCut (X+harborRight) :=
    le_trans (by linarith only [Real.add_one_le_exp (X+harborRight),harbor_slopes.2.1])
      (strand_ceil _).1
  exact div_le_div₀ (by norm_num) (by exact_mod_cast
    (show 3*brookHalf (strandCut X)-strandCut (X+harborRight) ≤ 2 by omega))
    (by linarith) h

lemma strand_init (X : ℝ) : |strandF 0 X| ≤ 3*Real.exp (X/2) := by
  rcases le_total X 0 with e|e
  · have u : strandCut X ≤ 1 := by
      rw [strandCut,Nat.ceil_le,Nat.cast_one,Real.exp_le_one_iff]
      exact e
    have z := strand_cut_pos X
    rw [strandF,show strandCut X=1 by omega,brookBand,Ico_self,sum_empty,abs_zero]
    positivity
  exact (strand_zero _).trans (le_mul_of_one_le_right (by norm_num)
    (Real.one_le_exp_iff.mpr (by linarith only [e])))

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

lemma strand_tail_rule (b : CreekRule C) (r : ℕ) (u : 2 ≤ L) :
    |brookBand (r+1) 1 L -
      (brookBand r 1 (brookHalf L)+brookBand r 1 (3*brookHalf L))/2 - strandStep r| ≤
        C/Real.log L := by
  have t : Tendsto brookHalf atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop (2*a)] with x w
    unfold brookHalf
    omega
  have l : Tendsto (fun x => 3*brookHalf x) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [t.eventually (eventually_ge_atTop a)] with x w
    omega
  have h : 0 < brookHalf L := by unfold brookHalf;omega
  have g := ((strand_tail (r+1) (show 0 < L by omega)).sub
    ((((strand_tail r h).comp t).add
      ((strand_tail r (show 0 < 3*brookHalf L by omega)).comp l)).div_const 2)).abs
  have e := le_of_tendsto g ((eventually_ge_atTop L).mono (fun n v => b r L n u v))
  rw [← abs_neg]
  convert e using 2
  unfold strandStep
  ring

lemma strand_step (p : 0 ≤ C) (b : CreekRule C) (r : ℕ) (u : 1 ≤ X) :
    |strandF (r+1) X-(strandF r (X-harborLeft)+strandF r (X+harborRight))/2-strandStep r| ≤
      (C+1)/X := by
  have t : X ≤ Real.log (strandCut X) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (strand_ceil X).1
  have l : 2 ≤ strandCut X := by
    have e : (2:ℝ) ≤ strandCut X := by
      linarith only [u,Real.add_one_le_exp X,(strand_ceil X).1]
    exact_mod_cast e
  have z := (strand_tail_rule b r l).trans (div_le_div_of_nonneg_left p
    (by linarith only [u] : 0 < X) t)
  have f := abs_le.mp (strand_right_error r u)
  rw [abs_le,← strand_left] at z
  rw [← strand_left] at f
  rw [strandF,strandF,abs_le,add_div C 1 X]
  simp only [div_eq_mul_inv] at z f ⊢
  constructor <;> linarith only [z.1,z.2,f.1,f.2]

lemma strand_initial (r : ℕ) (X : ℝ) :
    |shoreWalk r (strandF 0) X| ≤ 3*Real.exp (X/2) := by
  induction r generalizing X with
  | zero => exact strand_init X
  | succ r ih =>
    rw [shoreWalk,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [abs_add_le (shoreWalk r (strandF 0) (X-harborLeft))
      (shoreWalk r (strandF 0) (X+harborRight)),ih (X-harborLeft),ih (X+harborRight),
      shore_exp X,Real.exp_pos (X/2)]

theorem strand_trace : ∃ C : ℝ, ShoreTrace strandF strandStep C ∧ ∀ X, |strandF 0 X| ≤ C := by
  obtain ⟨B,p,a⟩ := strand_bound
  obtain ⟨C,q,b⟩ := creek_rule
  let c := B+C+3
  have e : 3 ≤ c := by unfold c;linarith
  refine ⟨c,⟨by linarith,fun i => (a i).trans (by unfold c;linarith),?_,?_,?_⟩,
    fun X => (strand_zero _).trans e⟩
  · exact fun r X => (strand_initial r X).trans
      (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le)
  · exact fun r _ u v => (strand_low r u v).trans e
  exact fun r _ u => (strand_step q b r u).trans
    (div_le_div_of_nonneg_right (by unfold c;linarith) (by linarith))

end CollatzConjecture.Ceiling.CentralParityBit

namespace CollatzConjecture.Ceiling.CentralParityBit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian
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

/-- Numerator on the half-open interval of ratio three. Positive parity
means an odd endpoint. -/
noncomputable def strandSign (r : ℕ) :=
  brookBand r (strandCut (scale*r)) (strandCut (scale*r+shoreWidth))

lemma strand_sign (r : ℕ) : strandSign r = shoreDelta (strandF r) (scale*r) := by
  have t : strandCut (scale*r) ≤ strandCut (scale*r+shoreWidth) :=
    Nat.ceil_mono (Real.exp_le_exp.mpr (by linarith only [shore_const.2.2.2.2.1]))
  rw [shoreDelta,strandF,strandF,creek_join _ (strand_cut_pos _) t,add_sub_cancel_left,strandSign]

theorem strand_band (a : Tendsto basinOneFraction atTop (𝓝 ρ)) (h : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      9/70*(1-ρ)*shoreWidth-ε ≤ strandSign r ∧ strandSign r ≤ (1-ρ)*shoreWidth/2+ε := by
  obtain ⟨C,c,b⟩ := strand_trace
  filter_upwards [shore_central c b (b₁:=9/35*scale*(1-ρ)) (b₂:=scale*(1-ρ))
    (fun _ => strand_prefix a) h] with r u
  rw [strand_sign]
  have z := congrArg (fun x : ℝ => (1-ρ)*x) shore_identity
  constructor <;> linarith only [u.1,u.2,z]

def strandLower (n : ℕ) := (4^n+3^n-1)/3^n
def strandUpper (n : ℕ) := (3*4^n+3^n-1)/3^n

lemma strand_integer {A B : ℕ} (u : 0 < B) (m : ℕ) :
    (A+B-1)/B ≤ m ↔ A ≤ m*B := by
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul u,Nat.succ_mul]
  omega

lemma strand_ceil_eq {A B : ℕ} (u : 0 < B) :
    ⌈(A:ℝ)/B⌉₊ = (A+B-1)/B := by
  have e (m : ℕ) : ⌈(A:ℝ)/B⌉₊ ≤ m ↔ (A+B-1)/B ≤ m := by
    rw [strand_integer u,Nat.ceil_le,div_le_iff₀ (by positivity)]
    norm_cast
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

lemma strand_dates (n : ℕ) :
    strandCut (scale*↑(2*n)) = strandLower n ∧
    strandCut (scale*↑(2*n)+shoreWidth) = strandUpper n := by
  have e : Real.exp (scale*↑(2*n)) = (4:ℝ)^n/3^n := by
    rw [show scale*↑(2*n) = n*Real.log (4/3) by rw [scale];push_cast;ring,
      Real.exp_nat_mul,Real.exp_log (by norm_num),div_pow]
  unfold strandCut strandLower strandUpper
  rw [Real.exp_add,e,shoreWidth,Real.exp_log (by norm_num),← strand_ceil_eq (by positivity),
    ← strand_ceil_eq (by positivity)]
  push_cast
  exact ⟨rfl,by ring_nf⟩

lemma strand_interval (n x : ℕ) :
    x ∈ Ico (strandLower n) (strandUpper n) ↔
      4^n ≤ x*3^n ∧ x*3^n < 3*4^n := by
  rw [mem_Ico,strandLower,strandUpper,strand_integer (by positivity),← not_le,
    strand_integer (by positivity),not_le]

/-- Anton Shakov's observation date and exact endpoints. -/
noncomputable def centralBit (n : ℕ) := brookBand (2*n) (strandLower n) (strandUpper n)

theorem central_bit_band (a : Tendsto basinOneFraction atTop (𝓝 ρ)) (h : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      9/70*(1-ρ)*Real.log 3-ε ≤ centralBit n ∧
      centralBit n ≤ (1-ρ)*Real.log 3/2+ε := by
  obtain ⟨N,v⟩ := eventually_atTop.mp (strand_band a h)
  filter_upwards [eventually_ge_atTop N] with n u
  have t := v (2*n) (by omega)
  rw [strandSign,(strand_dates n).1,(strand_dates n).2] at t
  exact t

/-- It is enough to get the upper sign arbitrarily late. -/
theorem central_bit_test :
    ((∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ n ≥ A, centralBit n < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ∧
    (Tendsto centralBit atTop (𝓝 0) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) := by
  obtain ⟨ρ,p,_⟩ := harmonic_law ash_one
  rw [ash_home] at p
  obtain ⟨u,v⟩ := pond_laws p
  have g : Tendsto centralBit atTop (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ n ≥ A, centralBit n < ε :=
    fun h _ e A => ((eventually_ge_atTop A).and (h.eventually (gt_mem_nhds e))).exists
  rcases u.eq_or_lt with l|l
  · have t : Tendsto centralBit atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε e => ?_
      filter_upwards [central_bit_band p (half_pos e)] with r a
      rw [Real.dist_eq,sub_zero,abs_lt]
      rw [l] at a
      constructor <;> linarith only [a.1,a.2,e]
    exact ⟨iff_of_true (g t) (v.mp l),iff_of_true t (v.mp l)⟩
  let δ := 9/70*(1-ρ)*Real.log 3/2
  have d : 0 < δ := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 3)
    unfold δ
    positivity
  obtain ⟨A,z⟩ := eventually_atTop.mp (central_bit_band p d)
  have f : ¬(∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ n ≥ m, centralBit n < ε) := by
    intro w
    obtain ⟨r,i,b⟩ := w _ d A
    exact b.not_ge ((show δ = 9/70*(1-ρ)*Real.log 3-δ by unfold δ;ring).trans_le (z r i).1)
  exact ⟨iff_of_false f (mt v.mpr l.ne),iff_of_false (mt g f) (mt v.mpr l.ne)⟩

end CollatzConjecture.Ceiling.CentralParityBit
