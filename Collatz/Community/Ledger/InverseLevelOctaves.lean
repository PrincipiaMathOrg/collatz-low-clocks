import Collatz.Community.Ledger.InverseLevelKernel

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
# Summable difference between central windows and inverse levels at four

For Matthew Hart n-9443a4ec93. Based on InverseLevelKernel, the first-hit
laws, the bounded variation theorem n-9dbcb86095, and the community
density and trit results of jtsonis, Lech Mazur and Eric Hou.

H(n) is the reciprocal sum over T^n x = 4. For m positive take the
reciprocal sum over (4/3)^m <= x < 3*(4/3)^m and T^(2m-2)x=4,
then divide by binom(2m,m)/4^m. This defines isleScore m = Z(m).

* isle_series. For any dates m(j), n(j) in [4^j,4^(j+1)] and
  [2^j,2^(j+1)] respectively, sum_j |Z(m(j))-H(n(j))| is finite.
* isle_test. Summability of the positive part of log(4/3)/2 minus
  either score on these dates is equivalent to that of the other.
* isle_fixed and isle_fixed_test. One may simply take 4^j and 2^j.

No delay law or convergence rate of H is assumed. The proof does not
claim the positive deficit series converges.
-/

namespace CollatzConjecture.Ceiling.InverseLevelOctaves
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival InverseLevelKernel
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {W₀ R₁ : ℕ → ℕ} {Q : ℕ → ℕ → ℝ}
noncomputable def isleBase (m : ℕ) := shoreProb (2*m) m

lemma isle_base (m : ℕ) : isleBase m = (m.centralBinom:ℝ)/4^m := by
  rw [isleBase,shoreProb,pow_mul,Nat.centralBinom]
  norm_num

lemma isle_pos (m : ℕ) : 0 < isleBase m := by
  have := Nat.centralBinom_pos m
  rw [isle_base]
  positivity

lemma isle_lower (u : 0 < m) : 1 ≤ 2*√(m:ℝ)*isleBase m := by
  rw [isle_base,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  have z : (16:ℝ)^m ≤ 4*m*(m.centralBinom:ℝ)^2 := by exact_mod_cast fir_binom u
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),← pow_mul,mul_comm m 2,pow_mul]
  norm_num
  exact z

/-- Rational normalization for the dyadic test at 4. -/
noncomputable def isleScore (m : ℕ) := coastFour m / isleBase m

noncomputable def isleModel (m : ℕ) := capeModel m / isleBase m

lemma isle_close : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    √(m:ℝ)*|isleScore m-isleModel m| ≤ C := by
  obtain ⟨C,c,h⟩ := cape_rate
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with m e g
  rw [isleScore,isleModel,← sub_div,abs_div,abs_of_pos (isle_pos m),← mul_div_assoc,
    div_le_iff₀ (isle_pos m)]
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (by positivity : 0 < (m:ℝ)))
  rw [← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact e.trans (by linarith only [mul_le_mul_of_nonneg_left (isle_lower g) c.le])

end CollatzConjecture.Ceiling.InverseLevelOctaves

namespace CollatzConjecture.Ceiling.InverseLevelOctaves
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival InverseLevelKernel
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {W₀ R₁ : ℕ → ℕ} {Q : ℕ → ℕ → ℝ}

lemma isle_step (n m j : ℕ) :
    capeProb (n+1) m j = (capeProb n m j + capeProb n m (j+1))/2 := by
  have g : (fun i : ℕ => flag (i+1+j=m)) = fun i => flag (i+(j+1)=m) := by
    funext i
    rw [show i+1+j=i+(j+1) by omega]
  rw [← cape_atom,shore_mean_step,g,cape_atom,cape_atom]

lemma isle_lip (n m j : ℕ) :
    ((n:ℝ)+1)*|capeProb (n+1) m j - capeProb n m j| ≤ 1 := by
  rw [isle_step,show (capeProb n m j+capeProb n m (j+1))/2 - capeProb n m j =
    (capeProb n m (j+1)-capeProb n m j)/2 by ring,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [cape_adjacent n m j]

lemma isle_clock (a : m ≤ n) (b : n ≤ r) (j : ℕ) :
    (m:ℝ)*|capeProb r m j - capeProb n m j| ≤ (r:ℝ)-n := by
  induction r, b using Nat.le_induction with
  | base => simp
  | succ r e ih =>
    have u : (m:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast (show m ≤ r+1 by omega)
    have v := (mul_le_mul_of_nonneg_right u
      (abs_nonneg (capeProb (r+1) m j - capeProb r m j))).trans (isle_lip r m j)
    have z := mul_le_mul_of_nonneg_left (abs_sub_le (capeProb (r+1) m j)
      (capeProb r m j) (capeProb n m j)) (Nat.cast_nonneg (α:=ℝ) m)
    rw [Nat.cast_succ]
    linarith only [ih,v,z]

lemma isle_origin (m : ℕ) : capeProb (2*m) m 0 = isleBase m := by
  simp [isleBase,capeProb]

lemma isle_early (v : t+2 ≤ m) :
    (m:ℝ)*|capeKernel m t-isleBase m| ≤ 3*((t:ℝ)+2) := by
  let n := 2*m-2-t
  let j := capeIndex (t+2)
  have e : (j:ℝ) ≤ t+2 := by exact_mod_cast cape_index (t+2)
  have z : (n:ℝ)+t+2 = 2*m := by exact_mod_cast (show n+t+2 = 2*m by unfold n;omega)
  have a : m ≤ n := by unfold n;omega
  have h := isle_clock a (show n ≤ 2*m by unfold n;omega) 0
  rw [isle_origin,Nat.cast_mul,Nat.cast_ofNat,abs_sub_comm] at h
  have b := cape_le_slope n m (Nat.zero_le j)
  rw [Nat.cast_zero] at b
  have p := mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ (n:ℝ)+1 by
    exact_mod_cast (show m ≤ n+1 by omega)) (abs_nonneg (capeProb n m j - capeProb n m 0))
  have g := mul_le_mul_of_nonneg_left (abs_sub_le (capeProb n m j) (capeProb n m 0)
    (isleBase m)) (Nat.cast_nonneg (α:=ℝ) m)
  change (m:ℝ)*|capeProb n m j-isleBase m| ≤ _
  linarith only [p,b,e,g,z,h]

end CollatzConjecture.Ceiling.InverseLevelOctaves

namespace CollatzConjecture.Ceiling.InverseLevelOctaves
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival InverseLevelKernel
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {W₀ R₁ : ℕ → ℕ} {Q : ℕ → ℕ → ℝ}

noncomputable def isleWeight (m t : ℕ) :=
  if t+2 ≤ 2*m then capeKernel m t / isleBase m else 0

lemma isle_late (d : t+2 ≤ 2*m) :
    ((t:ℝ)+2)*capeKernel m t ≤ 24 := by
  let n := 2*m-2-t
  let j := capeIndex (t+2)
  have h : n+t+2 = 2*m := by unfold n;omega
  have a := cape_point_clock h 0 j
  have e := mul_le_mul_of_nonneg_right creek_scale (by positivity : 0 ≤ (t:ℝ)+2)
  have b : -(capeZ n m j * shoreWidth) ≤ 2*|capeZ n m j| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_of_nonneg (by linarith only [cape_width] : 0 ≤ shoreWidth),mul_comm]
    exact mul_le_mul_of_nonneg_right shore_const.2.2.2.2.2.1 (abs_nonneg _)
  have w : capePoint 0 t j ≤ 2 := (cape_point_phase t).le.trans
    ((cape_phase (t+2)).2.le.trans shore_const.2.2.2.2.2.1)
  have v : (t:ℝ)+2 ≤ 8*(2+|capeZ n m j|) := by linarith only [e,b,a,w]
  have g := mul_le_mul_of_nonneg_right v (cape_prob_nn n m j)
  change ((t:ℝ)+2)*capeProb n m j ≤ _
  linarith only [g,cape_line n m j,cape_prob_at_most n m j]

lemma isle_late_weight (u : 0 < m) (t : ℕ) :
    ((t:ℝ)+2)*|isleWeight m t| ≤ 48*√(m:ℝ) := by
  rw [isleWeight]
  split
  next b =>
    have e : 0 ≤ capeKernel m t := cape_prob_nn ..
    rw [abs_of_nonneg (div_nonneg e (isle_pos m).le),← mul_div_assoc,div_le_iff₀ (isle_pos m)]
    linarith only [isle_late b,isle_lower u]
  rw [abs_zero,mul_zero]
  positivity

lemma isle_early_weight (d : t+2 ≤ m) :
    √(m:ℝ)*|isleWeight m t-1| ≤ 6*((t:ℝ)+2) := by
  have u : 0 < m := by omega
  have p := isle_pos m
  rw [isleWeight,ite_eq_left (by omega : t+2 ≤ 2*m),div_sub_one p.ne',abs_div,
    abs_of_pos p,← mul_div_assoc,div_le_iff₀ p]
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (by positivity : 0 < (m:ℝ)))
  rw [← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have g := mul_le_mul_of_nonneg_right (isle_lower u) (by positivity : 0 ≤ (t:ℝ)+2)
  linarith only [isle_early d,g]

end CollatzConjecture.Ceiling.InverseLevelOctaves

namespace CollatzConjecture.Ceiling.InverseLevelOctaves
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival InverseLevelKernel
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {W₀ R₁ : ℕ → ℕ} {Q : ℕ → ℕ → ℝ}

noncomputable def isleError (m n t : ℕ) := |isleWeight m t-flag (t ≤ n)|

def IslePair (s m n : ℕ) : Prop :=
  0 < s ∧ s^2 ≤ m ∧ m ≤ (2*s)^2 ∧ s ≤ n ∧ n ≤ 2*s

lemma isle_root (a : IslePair s m n) : (s:ℝ) ≤ √(m:ℝ) ∧ √(m:ℝ) ≤ 2*s := by
  constructor
  · rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast a.2.1
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by exact_mod_cast a.2.2.1⟩

lemma isle_right (a : IslePair s m n) (t : ℕ) :
    ((t:ℝ)+2)*isleError m n t ≤ 100*s := by
  have w := (isle_root a).2
  obtain ⟨g,b,_,_,e⟩ := a
  have v : 0 < m := lt_of_lt_of_le (by positivity) b
  have h := isle_late_weight v t
  rw [isleError]
  by_cases z : t ≤ n
  · have x : (t:ℝ)+2 ≤ 4*s := by exact_mod_cast (show t+2 ≤ 4*s by omega)
    rw [flag_yes z]
    have p := mul_le_mul_of_nonneg_left (abs_sub (isleWeight m t) 1)
      (by positivity : 0 ≤ (t:ℝ)+2)
    rw [abs_one] at p
    linarith only [x,p,h,w]
  rw [flag_no z,sub_zero]
  linarith only [h,w,Nat.cast_nonneg (α:=ℝ) s]

lemma isle_left (a : IslePair s m n) (t : ℕ) :
    (s:ℝ)*isleError m n t ≤ 100*((t:ℝ)+2) := by
  have u := a.1
  have b := a.2.1
  have v := a.2.2.2.1
  rcases le_total (t+2) s with l|l
  · have j : s ≤ s^2 := by nlinarith
    have e := (mul_le_mul_of_nonneg_right (isle_root a).1
      (abs_nonneg (isleWeight m t-1))).trans (isle_early_weight (show t+2 ≤ m by omega))
    rw [isleError,flag_yes (by omega : t ≤ n)]
    linarith only [e,Nat.cast_nonneg (α:=ℝ) t]
  have z : (s:ℝ) ≤ t+2 := by exact_mod_cast l
  exact ((mul_le_mul_of_nonneg_right z (abs_nonneg _)).trans (isle_right a t)).trans
    (mul_le_mul_of_nonneg_left z (by norm_num))

end CollatzConjecture.Ceiling.InverseLevelOctaves

namespace CollatzConjecture.Ceiling.InverseLevelOctaves
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival InverseLevelKernel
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {W₀ R₁ : ℕ → ℕ} {Q : ℕ → ℕ → ℝ}

lemma isle_budget (u : 0 < X) (v : 0 < Y) (g : 0 ≤ Z)
    (a : X*Z ≤ 100*Y) (b : Y*Z ≤ 100*X) :
    Z ≤ 600*(2*X/(2*X+Y) - X/(X+Y)) := by
  have p : Z*(2*X+Y)*(X+Y) ≤ 600*X*Y := by
    rcases le_total X Y with l|l
    · have h := mul_le_mul (show 2*X+Y ≤ 3*Y by linarith only [l])
        (show X+Y ≤ 2*Y by linarith only [l]) (by positivity) (by positivity)
      linarith only [mul_le_mul_of_nonneg_left h g,mul_le_mul_of_nonneg_right b v.le]
    have h := mul_le_mul (show 2*X+Y ≤ 3*X by linarith only [l])
      (show X+Y ≤ 2*X by linarith only [l]) (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h g,mul_le_mul_of_nonneg_right a u.le]
  field_simp
  linarith only [p]

noncomputable def islePort (t j : ℕ) :=
  (2:ℝ)^j/(2^j+((t:ℝ)+2))

lemma isle_port (a : IslePair (2^j) m n) (t : ℕ) :
    isleError m n t ≤ 600*(islePort t (j+1) - islePort t j) := by
  have b := isle_left a t
  have c := isle_right a t
  push_cast at b c
  rw [islePort,islePort,pow_succ']
  exact isle_budget (by positivity) (by positivity) (abs_nonneg _) b c

/-- Each increment of the inverse level is charged a bounded
amount across all selected scales, independent of both dates. -/
lemma isle_column (a : ∀ j, IslePair (2^j) (W₀ j) (R₁ j)) (t N : ℕ) :
    ∑ j ∈ range N, isleError (W₀ j) (R₁ j) t ≤ 600 := by
  refine (sum_le_sum (s:=range N) fun j _ => isle_port (a j) t).trans ?_
  rw [← mul_sum,sum_range_sub]
  have p : 0 ≤ islePort t 0 := by unfold islePort;positivity
  have q : islePort t N ≤ 1 := by
    unfold islePort
    exact (div_le_iff₀ (by positivity)).mpr (by rw [one_mul];exact le_add_of_nonneg_right (by positivity))
  linarith only [p,q]

end CollatzConjecture.Ceiling.InverseLevelOctaves

namespace CollatzConjecture.Ceiling.InverseLevelOctaves
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival InverseLevelKernel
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {W₀ R₁ : ℕ → ℕ} {Q : ℕ → ℕ → ℝ}

lemma isle_model_eq (v : 0 < m) (h : 2*m ≤ N) :
    isleModel m = ∑ t ∈ range N, isleWeight m t*capeJump t := by
  let f (t : ℕ) := isleWeight m t*capeJump t
  have b : ∀ t ≥ 2*m-2+1, f t = 0 := by
    intro t a
    unfold f
    rw [isleWeight,ite_eq_right (by omega : ¬ t+2 ≤ 2*m),zero_mul]
  unfold isleModel capeModel capeReadout
  rw [sum_div]
  refine Eq.trans ?_ (finite_defect b (show 2*m-2+1 ≤ N by omega)).symm
  refine sum_congr rfl fun t g => ?_
  have e := mem_range.mp g
  unfold f
  rw [isleWeight,ite_eq_left (by omega : t+2 ≤ 2*m)]
  ring

lemma isle_level_eq (h : n+1 ≤ N) :
    lakeLevel n = ∑ t ∈ range N, flag (t ≤ n)*capeJump t := by
  have b : ∀ t ≥ n+1, flag (t ≤ n)*capeJump t = 0 := by
    intro t a
    rw [flag_no (by omega : ¬ t ≤ n),zero_mul]
  rw [← cape_jump_sum n,finite_defect b h]
  refine sum_congr rfl fun t g => ?_
  rw [flag_yes (Nat.le_of_lt_succ (mem_range.mp g)),one_mul]

lemma isle_price (v : 0 < m) (h : 2*m ≤ N) (g : n+1 ≤ N) :
    |isleModel m - lakeLevel n| ≤ ∑ t ∈ range N, isleError m n t * |capeJump t| := by
  rw [isle_model_eq v h,isle_level_eq g,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans_eq ?_
  exact sum_congr rfl fun t _ => by rw [← sub_mul,abs_mul,isleError]

lemma isle_common (a : ∀ j, IslePair (2^j) (W₀ j) (R₁ j)) (N : ℕ) :
    ∃ M, ∀ j ∈ range N, |isleModel (W₀ j)-lakeLevel (R₁ j)| ≤
      ∑ t ∈ range M, isleError (W₀ j) (R₁ j) t * |capeJump t| := by
  let f (i : ℕ) := 2*W₀ i + R₁ i + 1
  refine ⟨∑ i ∈ range N, f i,fun j g => ?_⟩
  have h := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) g
  have b : 0 < W₀ j := lt_of_lt_of_le (by positivity) (a j).2.1
  unfold f at h ⊢
  exact isle_price b (by omega) (by omega)

end CollatzConjecture.Ceiling.InverseLevelOctaves

namespace CollatzConjecture.Ceiling.InverseLevelOctaves
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival InverseLevelKernel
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {W₀ R₁ : ℕ → ℕ} {Q : ℕ → ℕ → ℝ}

lemma isle_model_sum (a : ∀ j, IslePair (2^j) (W₀ j) (R₁ j)) :
    Summable (fun j => isleModel (W₀ j)-lakeLevel (R₁ j)) := by
  apply Summable.of_norm
  refine summable_of_sum_range_le (c:=600*∑' t, |capeJump t|) (fun _ => norm_nonneg _) fun N => ?_
  obtain ⟨M,h⟩ := isle_common a N
  simp only [Real.norm_eq_abs]
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  have z : Summable (fun t => |capeJump t|) := cape_jump_abs.abs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (z.sum_le_tsum (range M) fun _ _ => abs_nonneg _) (by norm_num : (0:ℝ) ≤ 600))
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (isle_column a t N) (abs_nonneg _)

lemma isle_top (a : ∀ j, IslePair (2^j) (W₀ j) (R₁ j)) : Tendsto W₀ atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [eventually_ge_atTop N] with j h
  have b := (Nat.lt_two_pow_self (n:=j)).le
  have t := (a j).2.1
  exact (h.trans b).trans ((show (2:ℕ)^j ≤ (2^j)^2 by
    exact Nat.le_self_pow (by decide) _).trans t)

lemma isle_raw_sum (a : ∀ j, IslePair (2^j) (W₀ j) (R₁ j)) :
    Summable (fun j => isleScore (W₀ j) - isleModel (W₀ j)) := by
  obtain ⟨C,c,h⟩ := isle_close
  have g : Summable (fun j : ℕ => C*(1/2:ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat g ?_
  filter_upwards [(isle_top a).eventually h] with j b
  rw [Real.norm_eq_abs,one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  have e := (isle_root (a j)).1
  push_cast at e
  exact (mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans b

/-- One complete inverse level per dyadic interval can be replaced
by one central arrival interval per factor-four interval. -/
theorem isle_series (a : ∀ j, IslePair (2^j) (W₀ j) (R₁ j)) :
    Summable (fun j => |isleScore (W₀ j)-lakeLevel (R₁ j)|) := by
  apply Summable.abs
  refine ((isle_raw_sum a).add (isle_model_sum a)).congr fun j => ?_
  simp only [sub_add_sub_cancel]

end CollatzConjecture.Ceiling.InverseLevelOctaves

namespace CollatzConjecture.Ceiling.InverseLevelOctaves
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival InverseLevelKernel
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {W₀ R₁ : ℕ → ℕ} {Q : ℕ → ℕ → ℝ}

noncomputable def isleLoss (x : ℝ) := max (scale-x) 0

lemma isle_loss (x y : ℝ) : |isleLoss x - isleLoss y| ≤ |x-y| := by
  unfold isleLoss
  have t := le_abs_self (x-y)
  have e := neg_le_abs (x-y)
  rw [abs_le]
  rcases le_total x scale with a|a <;> rcases le_total y scale with b|b
  · rw [max_eq_left (sub_nonneg.mpr a),max_eq_left (sub_nonneg.mpr b)]
    constructor <;> linarith only [t,e]
  · rw [max_eq_left (sub_nonneg.mpr a),max_eq_right (sub_nonpos.mpr b)]
    constructor <;> linarith only [t,e,a,b]
  · rw [max_eq_right (sub_nonpos.mpr a),max_eq_left (sub_nonneg.mpr b)]
    constructor <;> linarith only [t,e,a,b]
  rw [max_eq_right (sub_nonpos.mpr a),max_eq_right (sub_nonpos.mpr b)]
  constructor <;> linarith only [t,e]

lemma isle_sub (a : ∀ j, IslePair (2^j) (W₀ j) (R₁ j)) :
    Summable (fun j => isleLoss (isleScore (W₀ j)) - isleLoss (lakeLevel (R₁ j))) := by
  refine Summable.of_norm_bounded (isle_series a) fun j => ?_
  rw [Real.norm_eq_abs]
  exact isle_loss ..

/-- The positive part of the deficit on a dyadic sequence of full
levels has exactly the same summability test on the central intervals. -/
theorem isle_test (a : ∀ j, IslePair (2^j) (W₀ j) (R₁ j)) :
    Summable (fun j => isleLoss (isleScore (W₀ j))) ↔
      Summable (fun j => isleLoss (lakeLevel (R₁ j))) := by
  have h := isle_sub a
  constructor
  · intro l
    exact (l.sub h).congr fun j => by simp only [sub_sub_cancel]
  intro l
  exact (h.add l).congr fun j => by simp only [sub_add_cancel]

lemma isle_standard (j : ℕ) : IslePair (2^j) (4^j) (2^j) := by
  have b : ((2:ℕ)^j)^2 = 4^j := by rw [← pow_mul,mul_comm j,pow_mul];norm_num
  refine ⟨by positivity,b.le,?_,le_rfl,by omega⟩
  rw [← b]
  exact Nat.pow_le_pow_left (by omega) _

theorem isle_fixed :
    Summable (fun j : ℕ => |isleScore (4^j)-lakeLevel (2^j)|) :=
  isle_series (W₀:=fun j => 4^j) (R₁:=fun j => 2^j) isle_standard

theorem isle_fixed_test :
    Summable (fun j : ℕ => isleLoss (isleScore (4^j))) ↔
      Summable (fun j : ℕ => isleLoss (lakeLevel (2^j))) :=
  isle_test (W₀:=fun j => 4^j) (R₁:=fun j => 2^j) isle_standard

end CollatzConjecture.Ceiling.InverseLevelOctaves
