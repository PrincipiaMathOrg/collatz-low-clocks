import Collatz.Community.Ledger.HarmonicCentral
import Collatz.Community.Ledger.FiniteReturnAgreement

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
# First arrival on one central interval with no odd-count condition

For Matthew Hart n-9443a4ec93, Anton Shakov n-1fbb83c62a, and the
central-bit, Gaussian and inverse-level questions. Uses the trit and
density results of jtsonis based on work of Lech Mazur, Eric Hou's
progression method n-a8a4989b01, and n-2420257816, n-89c1319653,
n-9dbcb86095 and n-fb1b581e58.

* coast_rule. A test set whose visits have spacing at least sqrt(k)
  has reciprocal mass changing by only O(1/k) on changing the date
  by one, for log lower endpoint >= 9k, date >= 3k, large k.
* coast_rate. This applies to first hits of any fixed finite odd
  target set, even if it contains several points of the same cycle.
* coast_local. First-hit local limit on a factor-three interval.
  At logarithmic lower endpoint Xm+o(m) and date r with
  (scale*r-log lower endpoint)/sqrt(m) tending to Y, the raw
  reciprocal mass of first hits at r times sqrt(m) tends to the
  Gaussian density at Y times log(3), scale, and visiting density.
  Variance is X*(log(3)/2)^2/scale. The log endpoint is required to
  be at least m/8 and r at least m/2 plus a fixed target lag.
* coast_limit, coast_ratio. For (4/3)^m <= x < 3*(4/3)^m, take the
  sum of 1/x on T^(2m-2)x=4 and multiply by sqrt(pi*m). This reads
  the full reciprocal inverse level at 4 up to a ratio tending to 1,
  with no condition on reaching 1 from every positive integer.
* coast_test. Its limit is scale times the density visiting 1. The
  lower bound up to scale = log(4/3)/2 is equivalent to Collatz and
  remains open. No rate claim on the difference of these two scores.
-/

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

lemma coast_nn (P : ℕ → Prop) (Y : ℝ) (r : ℕ) (X : ℝ) :
    0 ≤ shoalWindow (shoalFlag P) Y r X := by
  unfold shoalWindow shoalBand shoalRead
  exact sum_nonneg fun _ _ => div_nonneg (shoal_flag ..).1 (by positivity)

lemma coast_sub (P : ℕ → Prop) (v : Y ≤ shoreWidth) (r : ℕ) (X : ℝ) :
    |shoalWindow (shoalFlag P) Y r X| ≤ shoalMass (shoalFlag P) r X := by
  rw [abs_of_nonneg (coast_nn ..)]
  have b : Ico (strandCut X) (strandCut (X+Y)) ⊆
      Ico (strandCut X) (strandCut (X+shoreWidth)) := by
    intro x h
    obtain ⟨i,j⟩ := mem_Ico.mp h
    exact mem_Ico.mpr ⟨i,j.trans_le (shoal_le (by linarith only [v]))⟩
  exact sum_le_sum_of_subset_of_nonneg b fun _ _ _ =>
    div_nonneg (shoal_flag ..).1 (by positivity)

lemma coast_small (a : ShoalVariation D C) (v : Y ≤ shoreWidth)
    (d : D ≤ k) (t : 2*k ≤ r) (g : 7*k ≤ X) (h : DuneGap P L)
    (u : 0 < k) (w : √(k:ℝ) ≤ L) :
    |shoalWindow (shoalFlag P) Y r X| ≤ (C+2)/√(k:ℝ) := by
  have b : 0 < L := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < √(k:ℝ)) w)
  refine (coast_sub P v _ _).trans ?_
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact dune_mass a d t g h b w

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

lemma coast_smooth (a : ShoalRule D C) (_c : 0 ≤ C) (o : ShoalVariation E B)
    (b : 0 ≤ B) (u : 0 ≤ Y) (v : Y ≤ shoreWidth)
    (d : D ≤ k) (e : E ≤ k) (l : 3*k ≤ r) (p : 8*k ≤ X) (h : 0 < k)
    (g : DuneGap P L) (w : √(k:ℝ) ≤ L) :
    (k:ℝ)*|shoalMass (shoalFlag P) r (X+Y)-shoalMass (shoalFlag P) r X| ≤
      2*(B+2)+2*C := by
  rw [shoal_exchange _ _ _ u]
  have z : 6*(k:ℝ) ≤ X := by linarith only [p,Nat.cast_nonneg (α:=ℝ) k]
  have t := shoal_stage a (shoal_unit P) u v d (show k ≤ r-k by omega) z h
  have j := shoal_stage a (shoal_unit P) u v d (show k ≤ r-k by omega)
    (by linarith only [z,shore_const.2.2.2.2.1] : 6*k ≤ X+shoreWidth) h
  rw [Nat.sub_add_cancel (by omega)] at t j
  let f := shoalWindow (shoalFlag P) Y (r-k)
  have f₁ (x : ℝ) (i : X-k ≤ x) (_ : x ≤ X+k+shoreWidth) : |f x| ≤ (B+2)/√(k:ℝ) :=
    coast_small o v e (by omega) (by linarith only [p,i]) g h w
  have q := shore_smooth (Real.sqrt_nonneg (k:ℝ))
    (by rw [Real.sq_sqrt (by positivity)];linarith : √(k:ℝ)^2 ≤ (k:ℝ)+1)
    (by positivity) f₁
  have x := mul_le_mul_of_nonneg_left q (Real.sqrt_nonneg (k:ℝ))
  rw [← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _),mul_left_comm,
    mul_div_cancel₀ _ (by positivity),shoreDelta] at x
  have y (i j m n : ℝ) : |i-j| ≤ |i-m|+|m-n|+|j-n| := by
    have r := abs_sub_le i n j
    rw [abs_sub_comm n j] at r
    linarith only [r,abs_sub_le i m n]
  let F := shoreWalk k f
  have s := y (shoalWindow (shoalFlag P) Y r (X+shoreWidth))
    (shoalWindow (shoalFlag P) Y r X) (F (X+shoreWidth)) (F X)
  unfold F f at s
  have m := mul_le_mul_of_nonneg_left (s.trans (add_le_add (add_le_add j le_rfl) t))
    (Nat.cast_nonneg (α:=ℝ) k)
  rw [mul_add,mul_add,mul_div_cancel₀ _ (by positivity)] at m
  unfold f at x
  linarith only [x,m]

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

def CoastRule (D : ℕ) (C : ℝ) :=
  ∀ k r L : ℕ, D ≤ k → 3*k ≤ r → ∀ X : ℝ, 9*k ≤ X → ∀ P : ℕ → Prop,
    DuneGap P L → √(k:ℝ) ≤ L →
      (k:ℝ)*|shoalMass (shoalFlag P) (r+1) X-shoalMass (shoalFlag P) r X| ≤ C

/-- Finite separation of returns improves the one-date bound to
inverse first power uniformly in the chosen endpoint set. -/
theorem coast_rule : ∃ D C, 2 ≤ D ∧ 0 < C ∧ CoastRule D C := by
  obtain ⟨D,C,d,c,a⟩ := shoal_step
  obtain ⟨E,B,_,b,o⟩ := shoal_variation
  refine ⟨max D E,C+(2*(B+2)+2*C),by omega,by positivity,?_⟩
  intro k r L v l X p P g w
  have h : 0 < k := by omega
  have m : (1:ℝ) ≤ k := by exact_mod_cast h
  obtain ⟨i,j,y,z,u,_⟩ := shore_const
  have t := coast_smooth a c.le o b.le i.le (j.trans u) (by omega) (by omega) l
    (by linarith only [m,p,j] : 8*k ≤ X-harborLeft) h g w
  rw [sub_add_cancel,abs_sub_comm] at t
  have e := coast_smooth a c.le o b.le y.le (z.trans u) (by omega) (by omega) l
    (by linarith only [m,p] : 8*k ≤ X) h g w
  refine shoal_join (Nat.cast_nonneg _) ?_ t e
  have f : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith only [m]
  exact (mul_le_mul f (a k r (by omega) (by omega) _ _ (by linarith only [p,m])
    (by linarith only [u]) le_rfl _ (shoal_unit P)) (abs_nonneg _) (sq_nonneg _)).trans_eq
      (mul_div_cancel₀ _ (by positivity))

lemma coast_once (a : CoastRule D C) (v : D ≤ k) (t : 3*k ≤ r)
    (u : 9*k ≤ X) (h : ShoalOnce P) :
    (k:ℝ)*|shoalMass (shoalFlag P) (r+1) X-shoalMass (shoalFlag P) r X| ≤ C :=
  a k r ⌈√(k:ℝ)⌉₊ v t X u P (fun x p i _ => h x p i) (Nat.le_ceil _)

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

def CoastHit (S : Finset ℕ) (n x : ℕ) :=
  AshReach S x ∧ cedarTime S x = n

noncomputable def coastLag (S : Finset ℕ) := (∑ p ∈ S, cedarTime S (T p))+1

lemma coast_step (v : coastLag S ≤ n) (x : ℕ) :
    CoastHit S (n+1) x ↔ CoastHit S n (T x) := by
  constructor
  · rintro ⟨b,t⟩
    have d : x ∉ S := (cedar_first b).2 0 (by omega)
    rw [cedar_step d b] at t
    exact ⟨(ash_reach_step d).mpr b,by omega⟩
  rintro ⟨b,t⟩
  have d : x ∉ S := by
    intro w
    have g : cedarTime S (T x) ≤ ∑ p ∈ S, cedarTime S (T p) :=
      single_le_sum (f:=fun p => cedarTime S (T p)) (fun _ _ => Nat.zero_le _) w
    unfold coastLag at v
    omega
  have h := (ash_reach_step d).mp b
  exact ⟨h,by rw [cedar_step d h,t,add_comm]⟩

lemma coast_shift (S : Finset ℕ) (s x : ℕ) :
    CoastHit S (s+coastLag S) x ↔ CoastHit S (coastLag S) (T^[s] x) := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    rw [show s+1+coastLag S=s+coastLag S+1 by omega,coast_step (by omega),ih,
      Function.iterate_succ_apply]

lemma coast_transient (S : Finset ℕ) : ShoalOnce (CoastHit S (coastLag S)) := by
  intro x h i v
  have b := ((coast_shift S (i+1) x).mpr v).2
  have t := h.2
  omega

noncomputable def coastMass (S : Finset ℕ) (n : ℕ) (X : ℝ) :=
  shoalBand (shoalFlag (CoastHit S n)) (strandCut X) (strandCut (X+shoreWidth))

lemma coast_mass (u : coastLag S ≤ n) (X : ℝ) :
    coastMass S n X = shoalMass (shoalFlag (CoastHit S (coastLag S))) (n-coastLag S) X := by
  unfold coastMass shoalMass shoalWindow shoalBand
  refine sum_congr rfl fun x _ => ?_
  have h := coast_shift S (n-coastLag S) x
  rw [Nat.sub_add_cancel u] at h
  simp only [shoalRead,shoalFlag,h]

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

lemma coast_nonneg (S : Finset ℕ) (n : ℕ) (X : ℝ) :
    0 ≤ coastMass S n X := by
  unfold coastMass shoalBand
  exact sum_nonneg fun _ _ => div_nonneg (shoal_flag ..).1 (by positivity)

theorem coast_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ S : Finset ℕ,
    ∀ n : ℕ, m + 2*coastLag S ≤ 2*n → ∀ X : ℝ, (m:ℝ) ≤ 8*X →
      √(m:ℝ)*|coastMass S n X| ≤ C ∧
      (m:ℝ)*|coastMass S (n+1) X-coastMass S n X| ≤ C := by
  obtain ⟨D,C,d,c,a⟩ := coast_rule
  obtain ⟨E,B,_,b,h⟩ := shoal_variation
  refine ⟨256*(C+B),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (128*(D+E))] with m v
  intro S n g X l
  let k := m/128
  have i : (m:ℝ) ≤ 256*(k:ℝ) := by exact_mod_cast (show m ≤ 256*k by unfold k;omega)
  have f : 128*(k:ℝ) ≤ m := by exact_mod_cast (show 128*k ≤ m by unfold k;omega)
  have y : 9*(k:ℝ) ≤ X := by linarith only [f,l,Nat.cast_nonneg (α:=ℝ) k]
  have z : √(m:ℝ) ≤ 256*√(k:ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg k)]
    linarith only [i,Nat.cast_nonneg (α:=ℝ) k]
  have w := coast_transient S
  have t := shoal_once h (show E ≤ k by unfold k;omega) (show 2*k ≤ n-coastLag S by unfold k;omega)
    (show 7*(k:ℝ) ≤ X by linarith only [y,Nat.cast_nonneg (α:=ℝ) k]) w
  have u := coast_once a (show D ≤ k by unfold k;omega)
    (show 3*k ≤ n-coastLag S by unfold k;omega) y w
  rw [abs_of_nonneg (coast_nonneg ..),coast_mass (show coastLag S ≤ n by omega),
    coast_mass (show coastLag S ≤ n+1 by omega),show n+1-coastLag S = n-coastLag S+1 by omega]
  constructor
  · have j := mul_le_mul_of_nonneg_right z (coast_nn (CoastHit S (coastLag S))
      shoreWidth (n-coastLag S) X)
    unfold shoalMass at t ⊢
    linarith only [t,j,c]
  have j := mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 256)
  rw [← mul_assoc] at j
  exact (mul_le_mul_of_nonneg_right i (abs_nonneg _)).trans (j.trans (by linarith only [b]))

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

noncomputable def coastBand (S : Finset ℕ) (n m : ℕ) (X δ : ℝ) :=
  ∑ i ∈ range (duneSlots m δ), coastMass S (n+1+i) X

theorem coast_estimate (a : ∀ᶠ m in atTop, m+2*coastLag S ≤ 2*R₁ m)
    (b : ∀ᶠ m : ℕ in atTop, (m:ℝ) ≤ 8*a₀ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ δ : ℝ, 0 ≤ δ →
      |coastBand S (R₁ m) m (a₀ m) δ-δ*(√(m:ℝ)*coastMass S (R₁ m+1) (a₀ m))|
        ≤ δ^2*C+C/√(m:ℝ) := by
  obtain ⟨C,c,d⟩ := coast_rate
  refine ⟨C,c,?_⟩
  filter_upwards [a,b,d,eventually_gt_atTop 0] with m u v t h
  intro δ g
  refine dune_shrink (f:=fun i => coastMass S (R₁ m+1+i) (a₀ m))
    c.le ?_ (t S _ (by omega) _ v).1 g h
  intro i
  rw [← Nat.add_assoc]
  exact (t S _ (by omega) _ v).2

theorem coast_transfer {F : ℝ → ℝ} (a : ∀ᶠ m in atTop, m+2*coastLag S ≤ 2*R₁ m)
    (h : ∀ᶠ m : ℕ in atTop, (m:ℝ) ≤ 8*a₀ m)
    (b : ∀ δ : ℝ, 0 < δ → Tendsto (fun m => coastBand S (R₁ m) m (a₀ m) δ)
      atTop (𝓝 (F δ)))
    (d : Tendsto (fun δ => F δ/δ) (𝓝[>] 0) (𝓝 ρ)) :
    Tendsto (fun m : ℕ => √(m:ℝ)*coastMass S (R₁ m+1) (a₀ m)) atTop (𝓝 ρ) := by
  obtain ⟨C,c,e⟩ := coast_estimate a h
  refine Metric.tendsto_nhds.mpr fun ε u => ?_
  have h : 0 < ε/4 := by positivity
  have g : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have f : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < ε/4/C :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity : (0:ℝ) < ε/4/C))
  obtain ⟨δ,p,v,z⟩ := (g.and (f.and ((Metric.tendsto_nhds.mp d) _ h))).exists
  have l : δ^2*C < δ*(ε/4) := by
    rw [sq,mul_assoc]
    exact mul_lt_mul_of_pos_left ((lt_div_iff₀ c).mp v) p
  rw [Real.dist_eq] at z
  have x := mul_lt_mul_of_pos_left z p
  have eq (y : ℝ) : δ*|y| = |δ*y| := by rw [abs_mul,abs_of_pos p]
  rw [eq,mul_sub,mul_div_cancel₀ _ p.ne',abs_lt] at x
  have m₀ : Tendsto (fun m : ℕ => C/√(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [e,(Metric.tendsto_nhds.mp (b δ p)) (δ*(ε/4)) (by positivity),
    m₀.eventually (gt_mem_nhds (by positivity : 0 < δ*(ε/4)))] with m g t w
  have k := g _ p.le
  rw [Real.dist_eq] at t ⊢
  apply lt_of_mul_lt_mul_left _ p.le
  rw [eq,mul_sub,abs_lt]
  rw [abs_lt] at t
  rw [abs_le] at k
  constructor <;> linarith only [l,t.1,t.2,x.1,x.2,k.1,k.2,w]

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

lemma coast_variation (a : ∀ᶠ m in atTop, m+2*coastLag S ≤ 2*R₁ m)
    (h : ∀ᶠ m : ℕ in atTop, (m:ℝ) ≤ 8*a₀ m) :
    Tendsto (fun m : ℕ => √(m:ℝ)*coastMass S (R₁ m+1) (a₀ m) -
      √(m:ℝ)*coastMass S (R₁ m) (a₀ m)) atTop (𝓝 0) := by
  obtain ⟨C,c,d⟩ := coast_rate
  have v : Tendsto (fun m : ℕ => C/√(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ v
  filter_upwards [d,a,h,eventually_gt_atTop 0] with m b l y e
  rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    le_div_iff₀ (by positivity),mul_right_comm,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact (b S _ l _ y).2

theorem coast_center {F : ℝ → ℝ} (a : ∀ᶠ m in atTop, m+2*coastLag S ≤ 2*R₁ m)
    (h : ∀ᶠ m : ℕ in atTop, (m:ℝ) ≤ 8*a₀ m)
    (b : ∀ δ : ℝ, 0 < δ → Tendsto (fun m => coastBand S (R₁ m) m (a₀ m) δ)
      atTop (𝓝 (F δ)))
    (d : Tendsto (fun δ => F δ/δ) (𝓝[>] 0) (𝓝 ρ)) :
    Tendsto (fun m : ℕ => √(m:ℝ)*coastMass S (R₁ m) (a₀ m)) atTop (𝓝 ρ) := by
  have v := (coast_transfer a h b d).sub (coast_variation a h)
  rw [sub_zero] at v
  exact v.congr fun _ => sub_sub_cancel ..

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

lemma coast_normal (h : Y ≤ X) :
    harborPhi X - harborPhi Y = ∫ t in Y..X, gaussianPDFReal 0 1 t := by
  let μ := gaussianReal 0 1
  have b : Set.Iic X \ Set.Iic Y = Set.Ioc Y X := by
    ext x
    simp [and_comm]
  change μ.real (Set.Iic X)-μ.real (Set.Iic Y) = _
  rw [← measureReal_sdiff (Set.Iic_subset_Iic.mpr h) measurableSet_Iic,b,Measure.real,
    intervalIntegral.integral_of_le h]
  unfold μ
  rw [gaussianReal_apply_eq_integral 0 (by norm_num : (1:ℝ≥0) ≠ 0),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun t _ => gaussianPDFReal_nonneg ..)]

lemma coast_phi (X Y : ℝ) :
    harborPhi X - harborPhi Y = ∫ t in Y..X, gaussianPDFReal 0 1 t := by
  rcases le_total Y X with h|h
  · exact coast_normal h
  rw [intervalIntegral.integral_symm,← coast_normal h,neg_sub]

lemma coast_density (X : ℝ) : HasDerivAt harborPhi (gaussianPDFReal 0 1 X) X := by
  have b : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal;fun_prop
  have d : HasDerivAt (fun y : ℝ => ∫ t in X..y, gaussianPDFReal 0 1 t)
      (gaussianPDFReal 0 1 X) X := intervalIntegral.integral_hasDerivAt_right
    IntervalIntegrable.refl (b.stronglyMeasurableAtFilter _ _) b.continuousAt
  have e : (fun y : ℝ => (∫ t in X..y, gaussianPDFReal 0 1 t) + harborPhi X) =
      harborPhi := by
    funext y
    rw [← coast_phi y X,sub_add_cancel]
  rw [← e]
  exact d.add_const _

lemma coast_slope (X Y ρ : ℝ) :
    Tendsto (fun δ => (ρ*(harborPhi (X+δ*Y)-harborPhi X)*Real.log 3)/δ)
      (𝓝[>] 0) (𝓝 (ρ*(gaussianPDFReal 0 1 X*Y)*Real.log 3)) := by
  have d : HasDerivAt (fun δ : ℝ => X+δ*Y) Y 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const Y).const_add X)
  have f : HasDerivAt harborPhi (gaussianPDFReal 0 1 X) (X+0*Y) := by
    rw [zero_mul,add_zero]
    exact coast_density X
  have g := f.comp (h:=fun δ : ℝ => X+δ*Y) 0 d
  refine ((((hasDerivAt_iff_tendsto_slope.mp g).mono_left (nhdsGT_le_nhdsNE 0)).const_mul ρ
    ).mul_const (Real.log 3)).congr fun δ => ?_
  rw [slope_def_field,sub_zero]
  simp only [Function.comp_def,zero_mul,add_zero]
  ring

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

def CoastBy (S : Finset ℕ) (n x : ℕ) := AshReach S x ∧ cedarTime S x ≤ n

noncomputable def coastPrefix (S : Finset ℕ) (n N : ℕ) :=
  positiveStartsFraction (CoastBy S n) N

lemma coast_order (u : 1 < N) (i j : ℕ) :
    harborTime (Real.log N) i ≤ harborTime (Real.log N) j ↔ i ≤ j := by
  have v := Real.log_pos (by exact_mod_cast u : (1:ℝ) < N)
  have f := scale_pos
  have h : 0 < harborRoot (Real.log N) := Real.sqrt_pos.mpr (div_pos f v)
  have b : 0 < Real.log 3 / 2 := by have := Real.log_pos (by norm_num : (1:ℝ) < 3);positivity
  rw [harborTime,harborTime,div_le_div_iff_of_pos_right b,mul_le_mul_iff_left₀ h,
    sub_le_sub_iff_right,mul_le_mul_iff_right₀ f,Nat.cast_le]

lemma coast_sandwich (u : 1 < N) (b : X ≤ harborTime (Real.log N) n)
    (c : harborTime (Real.log N) n ≤ Y) (S : Finset ℕ) :
    harborFraction S 1 0 X N ≤ coastPrefix S n N ∧
    coastPrefix S n N ≤ harborFraction S 1 0 Y N := by
  simp only [harborFraction,harborClock,one_mul,zero_mul,add_zero,coastPrefix,
    positiveStartsFraction,harborHits]
  constructor
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
    intro x h
    obtain ⟨z,t⟩ := mem_filter.mp h
    obtain ⟨v,q⟩ := mem_filter.mp z
    exact mem_filter.mpr ⟨v,q,(coast_order u _ _).mp (t.trans b)⟩
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro x h
  obtain ⟨v,q,t⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨v,q⟩,((coast_order u _ _).mpr t).trans c⟩

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

lemma coast_finite (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ))
    (h : Tendsto W₀ atTop atTop)
    (z : Tendsto (fun m => harborTime (Real.log (W₀ m)) (R₁ m)) atTop (𝓝 X)) :
    Tendsto (fun m => coastPrefix S (R₁ m) (W₀ m)) atTop (𝓝 (ρ * harborPhi X)) := by
  refine Metric.tendsto_nhds.mpr fun ε u => ?_
  have e := (coast_density X).continuousAt.tendsto.const_mul ρ
  have b := Metric.tendsto_nhds.mp e (ε/2) (half_pos u)
  have f : ∀ᶠ t : ℝ in 𝓝[<] X, t < X := self_mem_nhdsWithin
  have g : ∀ᶠ t : ℝ in 𝓝[>] X, X < t := self_mem_nhdsWithin
  obtain ⟨i,p,c⟩ := (f.and (b.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨j,q,d⟩ := (g.and (b.filter_mono nhdsWithin_le_nhds)).exists
  have w (t : ℝ) := Metric.tendsto_nhds.mp
    ((harbor_fraction s a (show (1:ℝ)+0=1 by norm_num) t).comp h) (ε/2) (half_pos u)
  filter_upwards [h.eventually (eventually_gt_atTop 1),z.eventually (lt_mem_nhds p),
    z.eventually (gt_mem_nhds q),w i,w j] with m v y l n k
  obtain ⟨r,t⟩ := coast_sandwich v y.le l.le S
  simp only [Function.comp_apply,Real.dist_eq,abs_lt] at c d n k ⊢
  constructor
  · linarith only [c.1,n.1,r]
  · linarith only [d.2,k.2,t]

lemma coast_av (P : ℕ → Prop) (N : ℕ) :
    |Av (shoalFlag P) N - positiveStartsFraction P N| ≤ 1/(N:ℝ) := by
  have a := sum_range_succ' (shoalFlag P) N
  rw [sum_range_succ] at a
  rw [Av,positiveStartsFraction,← sum_boole,← sub_div,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  change |(∑ i ∈ range N, shoalFlag P i)-(∑ i ∈ range N, shoalFlag P (i+1))| ≤ 1
  obtain ⟨b,c⟩ := shoal_flag P N
  obtain ⟨d,e⟩ := shoal_flag P 0
  rw [abs_le]
  constructor <;> linarith only [a,b,c,d,e]

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

def CoastSize (a₀ : ℕ → ℝ) (W₀ : ℕ → ℕ) :=
  ∀ m : ℕ, strandCut (a₀ m) ≤ W₀ m ∧ W₀ m ≤ 6*strandCut (a₀ m)

lemma coast_log (v : 0 ≤ X) (p : strandCut X ≤ N)
    (q : N ≤ 6*strandCut X) : |Real.log N-X| ≤ 12 := by
  obtain ⟨i,j⟩ := strand_ceil X
  have x := Real.one_le_exp_iff.mpr v
  have y := i.trans (Nat.cast_le.mpr p)
  have w := Real.log_le_log (Real.exp_pos _) y
  rw [Real.log_exp] at w
  have b : (N:ℝ) ≤ 6*(strandCut X:ℝ) := by exact_mod_cast q
  have h : (N:ℝ) ≤ 12*Real.exp X := by linarith only [x,b,j]
  have z := Real.log_le_log ((Real.exp_pos _).trans_le y) h
  rw [Real.log_mul (by norm_num) (Real.exp_pos X).ne',Real.log_exp] at z
  rw [abs_of_nonneg (sub_nonneg.mpr w)]
  linarith only [z,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)]

lemma coast_high (h : ∀ᶠ m : ℕ in atTop, (m:ℝ) ≤ 8*a₀ m) :
    Tendsto (fun m => strandCut (a₀ m)) atTop atTop := by
  have t : Tendsto a₀ atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    filter_upwards [h,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8*A))]
      with m u v
    linarith only [u,v]
  have b := Real.tendsto_exp_atTop.comp t
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [b.eventually (eventually_ge_atTop (N:ℝ))] with m d
  exact Nat.cast_le.mp (d.trans (strand_ceil _).1)

lemma coast_zero (s : CoastSize a₀ W₀) (h : ∀ᶠ m : ℕ in atTop, (m:ℝ) ≤ 8*a₀ m)
    (t : Tendsto b₀ atTop atTop) :
    Tendsto (fun m => (Real.log (W₀ m) - a₀ m) / b₀ m) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (show Tendsto (fun m => 12/b₀ m) atTop (𝓝 0) from tendsto_const_nhds.div_atTop t)
  filter_upwards [h,t.eventually (eventually_gt_atTop 0)] with m b d
  rw [Real.norm_eq_abs,abs_div,abs_of_pos d]
  exact div_le_div_of_nonneg_right (coast_log (by linarith only [b,Nat.cast_nonneg (α:=ℝ) m])
    (s m).1 (s m).2) d.le

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

noncomputable def coastWidth (X : ℝ) := harborRoot X / (Real.log 3 / 2)

lemma coast_time_value (u : 0 < m) (N r : ℕ) :
    harborTime (Real.log N) r =
      (scale*r-Real.log N)/√(m:ℝ) * coastWidth (Real.log N/m) := by
  have b : scale/(Real.log N/m) = scale/Real.log N * m := by
    rw [div_div_eq_mul_div,div_mul_eq_mul_div]
  unfold harborTime coastWidth harborRoot
  rw [b,Real.sqrt_mul' _ (Nat.cast_nonneg _)]
  field_simp

lemma coast_clock (s : CoastSize a₀ W₀) (h : ∀ᶠ m : ℕ in atTop, (m:ℝ) ≤ 8*a₀ m)
    (x : 0 < X) (v : Tendsto (fun m => a₀ m/m) atTop (𝓝 X))
    (p : Tendsto (fun m => (scale*R₁ m-a₀ m)/√(m:ℝ)) atTop (𝓝 Y)) :
    Tendsto (fun m => harborTime (Real.log (W₀ m)) (R₁ m)) atTop (𝓝 (Y*coastWidth X)) := by
  have g : Tendsto (fun m => Real.log (W₀ m)/m) atTop (𝓝 X) := by
    have e := (coast_zero s h tendsto_natCast_atTop_atTop).add v
    rw [zero_add] at e
    exact e.congr fun m => by rw [← add_div,sub_add_cancel]
  have z : Tendsto (fun m => (scale*R₁ m-Real.log (W₀ m))/√(m:ℝ)) atTop (𝓝 Y) := by
    have e := p.sub (coast_zero s h (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    rw [sub_zero] at e
    exact e.congr fun m => by simp only [Function.comp_apply,← sub_div,sub_sub_sub_cancel_right]
  have w : Tendsto (fun m => coastWidth (Real.log (W₀ m)/m)) atTop (𝓝 (coastWidth X)) :=
    ((tendsto_const_nhds.div g x.ne').sqrt).div_const _
  refine (z.mul w).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m u
  exact (coast_time_value u _ _).symm

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

lemma coast_av_limit (s : AshSet S) (u : CoastSize a₀ W₀)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ))
    (h : ∀ᶠ m : ℕ in atTop, (m:ℝ) ≤ 8*a₀ m) (x : 0 < X)
    (v : Tendsto (fun m => a₀ m/m) atTop (𝓝 X))
    (p : Tendsto (fun m => (scale*R₁ m-a₀ m)/√(m:ℝ)) atTop (𝓝 Y)) :
    Tendsto (fun m => Av (shoalFlag (CoastBy S (R₁ m))) (W₀ m)) atTop
      (𝓝 (ρ * harborPhi (Y*coastWidth X))) := by
  have t := tendsto_atTop_mono (fun m => (u m).1) (coast_high h)
  have f := coast_finite s a t (coast_clock u h x v p)
  have d : Tendsto (fun m => 1/(W₀ m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp t)
  have b : Tendsto (fun m => Av (shoalFlag (CoastBy S (R₁ m))) (W₀ m) -
      coastPrefix S (R₁ m) (W₀ m)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) d
    rw [Real.norm_eq_abs]
    exact coast_av _ _
  simpa only [sub_add_cancel,zero_add] using b.add f

lemma coast_cut (b : ∀ i, |f i| ≤ 1) (X : ℝ) :
    |shoalBand f (strandCut X) (strandCut (X+shoreWidth)) -
      shoalBand f (strandCut X) (3*strandCut X)| ≤ 3/(strandCut X:ℝ) := by
  have g : strandCut X ≤ strandCut (X+shoreWidth) :=
    shoal_le (by linarith only [shore_const.2.2.2.2.1])
  have h := shoal_three X (le_refl shoreWidth)
  have v : 3*strandCut X ≤ strandCut (X+shoreWidth)+3 := by
    have d := (strand_ceil (X+shoreWidth)).1
    rw [shoreWidth,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 3)] at d
    change Real.exp X*3 ≤ (strandCut (X+shoreWidth):ℝ) at d
    exact_mod_cast (show 3*(strandCut X:ℝ) ≤ (strandCut (X+shoreWidth):ℝ)+3 by
      linarith only [d,(strand_ceil X).2])
  rw [abs_sub_comm,shoal_four f g (g.trans h) le_rfl h,
    show shoalBand f (strandCut X) (strandCut X)=0 by simp [shoalBand],sub_zero]
  exact (shoal_size b (strand_cut_pos _) h).trans (div_le_div₀ (by norm_num)
    (by exact_mod_cast (show 3*strandCut X-strandCut (X+shoreWidth) ≤ 3 by omega))
    (by exact_mod_cast strand_cut_pos X) (by exact_mod_cast g))

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

lemma coast_uniform {f : ℕ → ℕ → ℝ}
    (a : ∀ W, CoastSize a₀ W → Tendsto (fun m => f m (W m)) atTop (𝓝 ρ)) (e : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, strandCut (a₀ m) ≤ n → n ≤ 6*strandCut (a₀ m) → |f m n-ρ| ≤ ε := by
  have b (m : ℕ) : ∃ n : ℕ, (strandCut (a₀ m) ≤ n ∧ n ≤ 6*strandCut (a₀ m)) ∧
      (|f m n-ρ| ≤ ε → ∀ j : ℕ, strandCut (a₀ m) ≤ j → j ≤ 6*strandCut (a₀ m) → |f m j-ρ| ≤ ε) := by
    by_cases h : ∀ j : ℕ, strandCut (a₀ m) ≤ j → j ≤ 6*strandCut (a₀ m) → |f m j-ρ| ≤ ε
    · exact ⟨strandCut (a₀ m),⟨le_rfl,by omega⟩,fun _ => h⟩
    push Not at h
    obtain ⟨n,u,v,w⟩ := h
    exact ⟨n,⟨u,v⟩,fun q => (w.not_ge q).elim⟩
  choose W g h using b
  filter_upwards [Metric.tendsto_nhds.mp (a W g) ε e] with m d
  rw [Real.dist_eq] at d
  exact h m d.le

lemma coast_abel {g : ℕ → ℕ → ℝ} (u : ∀ᶠ m : ℕ in atTop, (m:ℝ) ≤ 8*a₀ m)
    (a : ∀ W, CoastSize a₀ W → Tendsto (fun m => Av (g m) (W m)) atTop (𝓝 ρ)) :
    Tendsto (fun m : ℕ => ∑ y ∈ Ico (strandCut (a₀ m)) (3*strandCut (a₀ m)), g m y/(y:ℝ))
      atTop (𝓝 (ρ*Real.log 3)) := by
  have b : Tendsto (fun m : ℕ => (∑ y ∈ Ico (strandCut (a₀ m)) (3*strandCut (a₀ m)), g m y/(y:ℝ)) -
      ρ*∑ y ∈ Ico (strandCut (a₀ m)) (3*strandCut (a₀ m)), 1/(y:ℝ)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    filter_upwards [coast_uniform (f:=fun m => Av (g m)) a (by positivity : 0 < ε/9)] with m h
    rw [Real.dist_eq,sub_zero]
    exact (InvariantDensity.abel ρ (ε/9) (strandCut (a₀ m)) (strandCut (a₀ m)) (3*strandCut (a₀ m)) (strand_cut_pos _)
      le_rfl (by omega) (by omega) h).trans_lt (by linarith only [e])
  have t := (harmonic_window (by decide : 1 ≤ 1) (by decide : 1 ≤ 3)).comp (coast_high u)
  simp only [Function.comp_def,one_mul,Nat.cast_ofNat,Nat.cast_one,Real.log_one,sub_zero] at t
  simpa only [sub_add_cancel,zero_add] using b.add (t.const_mul ρ)

noncomputable def coastCDF (S : Finset ℕ) (n : ℕ) (X : ℝ) :=
  shoalBand (shoalFlag (CoastBy S n)) (strandCut X) (strandCut (X+shoreWidth))

theorem coast_cdf (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ))
    (h : ∀ᶠ m : ℕ in atTop, (m:ℝ) ≤ 8*a₀ m) (x : 0 < X)
    (v : Tendsto (fun m => a₀ m/m) atTop (𝓝 X))
    (p : Tendsto (fun m => (scale*R₁ m-a₀ m)/√(m:ℝ)) atTop (𝓝 Y)) :
    Tendsto (fun m => coastCDF S (R₁ m) (a₀ m)) atTop
      (𝓝 (ρ * harborPhi (Y*coastWidth X) * Real.log 3)) := by
  let g (m : ℕ) := shoalFlag (CoastBy S (R₁ m))
  let G (m : ℕ) := shoalBand (g m) (strandCut (a₀ m)) (3*strandCut (a₀ m))
  have b : Tendsto G atTop (𝓝 (ρ * harborPhi (Y*coastWidth X) * Real.log 3)) :=
    coast_abel (g:=g) h fun _ u => coast_av_limit s u a h x v p
  have t : Tendsto (fun m => 3/(strandCut (a₀ m):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (coast_high h))
  have z : Tendsto (fun m => coastCDF S (R₁ m) (a₀ m) - G m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) t
    rw [Real.norm_eq_abs]
    exact coast_cut (shoal_unit _) _
  simpa only [sub_add_cancel,zero_add] using z.add b

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

lemma coast_one (S : Finset ℕ) (n x : ℕ) :
    shoalFlag (CoastBy S (n+1)) x -
      shoalFlag (CoastBy S n) x = shoalFlag (CoastHit S (n+1)) x := by
  by_cases a : AshReach S x
  · rcases lt_trichotomy (cedarTime S x) (n+1) with b|b|b
    · simp [shoalFlag,CoastBy,CoastHit,a,b.le,b.ne,show cedarTime S x ≤ n by omega]
    · simp [shoalFlag,CoastBy,CoastHit,a,b]
    simp [shoalFlag,CoastBy,CoastHit,a,b.not_ge,b.ne',show ¬ cedarTime S x ≤ n by omega]
  simp [shoalFlag,CoastBy,CoastHit,a]

lemma coast_step_cdf (S : Finset ℕ) (n : ℕ) (X : ℝ) :
    coastCDF S (n+1) X-coastCDF S n X = coastMass S (n+1) X := by
  unfold coastCDF coastMass shoalBand
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by rw [← sub_div,coast_one]

lemma coast_band (S : Finset ℕ) (n m : ℕ) (X δ : ℝ) :
    coastBand S n m X δ =
      coastCDF S (n+duneSlots m δ) X-coastCDF S n X := by
  have e (i : ℕ) : coastMass S (n+1+i) X =
      coastCDF S (n+(i+1)) X-coastCDF S (n+i) X := by
    rw [show n+1+i=n+i+1 by omega,← Nat.add_assoc,coast_step_cdf]
  simp only [coastBand,e]
  simpa only [add_zero] using sum_range_sub (fun j => coastCDF S (n+j) X) (duneSlots m δ)

lemma coast_slots (u : 0 ≤ δ) :
    Tendsto (fun m : ℕ => (duneSlots m δ:ℝ)/√(m:ℝ)) atTop (𝓝 δ) := by
  have t : Tendsto (fun m : ℕ => 1/√(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [t.eventually (gt_mem_nhds e),eventually_gt_atTop 0] with m b h
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ b
  have v : (duneSlots m δ:ℝ) ≤ δ*√(m:ℝ) := Nat.floor_le (by positivity)
  have f : δ*√(m:ℝ) < duneSlots m δ+1 := Nat.lt_floor_add_one _
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ (by positivity)).mpr v)),neg_sub,
    le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [f]

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

open ProbabilityTheory

lemma coast_moved (p : Tendsto (fun m => (scale*R₁ m-a₀ m)/√(m:ℝ)) atTop (𝓝 Y))
    (u : 0 ≤ δ) :
    Tendsto (fun m : ℕ => (scale*↑(R₁ m+duneSlots m δ)-a₀ m)/√(m:ℝ)) atTop
      (𝓝 (Y+δ*scale)) := by
  refine (p.add ((coast_slots u).mul_const scale)).congr fun m => ?_
  rw [Nat.cast_add]
  ring

/-- Local limit for the actual first shortcut arrival at an odd
target set. The centers and the observation dates may move. -/
theorem coast_local (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ))
    (g : ∀ᶠ m in atTop, m+2*coastLag S ≤ 2*R₁ m)
    (h : ∀ᶠ m : ℕ in atTop, (m:ℝ) ≤ 8*a₀ m) (x : 0 < X)
    (v : Tendsto (fun m => a₀ m/m) atTop (𝓝 X))
    (p : Tendsto (fun m => (scale*R₁ m-a₀ m)/√(m:ℝ)) atTop (𝓝 Y)) :
    Tendsto (fun m : ℕ => √(m:ℝ)*coastMass S (R₁ m) (a₀ m)) atTop
      (𝓝 (ρ*(gaussianPDFReal 0 1 (Y*coastWidth X)*(scale*coastWidth X))*Real.log 3)) := by
  refine coast_center g h ?_ (coast_slope (Y*coastWidth X) (scale*coastWidth X) ρ)
  intro δ u
  have b := (coast_cdf s a h x v (coast_moved p u.le)).sub (coast_cdf s a h x v p)
  rw [add_mul,mul_assoc δ,← sub_mul,← mul_sub] at b
  exact b.congr fun m => (coast_band ..).symm

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

open ProbabilityTheory
open scoped NNReal

lemma coast_constant (ρ : ℝ) :
    ρ*(gaussianPDFReal 0 1 (0*coastWidth (2*scale))*(scale*coastWidth (2*scale)))*
      Real.log 3 = scale*ρ/√Real.pi := by
  have v := Real.log_pos (by norm_num : (1:ℝ) < 3)
  have w := Real.pi_pos
  have q := scale_pos
  have t : scale/(2*scale) = 1/2 := by field_simp
  rw [zero_mul,coastWidth,harborRoot,t,Real.sqrt_div (by norm_num),Real.sqrt_one,
    gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,zero_pow (by decide : 2 ≠ 0),
    neg_zero,zero_div,Real.exp_zero,mul_one,Real.sqrt_mul (by norm_num)]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]

lemma coast_base (S : Finset ℕ) : ∀ᶠ m : ℕ in atTop, m+2*coastLag S ≤ 2*(2*m) := by
  filter_upwards [eventually_ge_atTop (coastLag S)] with m h
  omega

lemma coast_raise : ∀ᶠ m : ℕ in atTop, (m:ℝ) ≤ 8*(scale*↑(2*m:ℕ)) := by
  refine Eventually.of_forall fun m => ?_
  push_cast
  linarith only [mul_le_mul_of_nonneg_right creek_scale (Nat.cast_nonneg (α:=ℝ) m),
    Nat.cast_nonneg (α:=ℝ) m]

lemma coast_height : Tendsto (fun m : ℕ => scale*↑(2*m:ℕ)/m) atTop (𝓝 (2*scale)) := by
  suffices h : (fun _ : ℕ => 2*scale) =ᶠ[atTop] (fun m : ℕ => scale*↑(2*m:ℕ)/m) from
    tendsto_const_nhds.congr' h
  filter_upwards [eventually_gt_atTop 0] with m u
  push_cast
  field_simp

lemma coast_centered : Tendsto (fun m : ℕ =>
    (scale*↑(2*m:ℕ)-scale*↑(2*m:ℕ))/√(m:ℝ)) atTop (𝓝 0) := by
  simp only [sub_self,zero_div]
  exact tendsto_const_nhds

theorem coast_central (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) :
    Tendsto (fun m : ℕ => √(m:ℝ)*coastMass S (2*m) (scale*↑(2*m:ℕ))) atTop
      (𝓝 (scale*ρ/√Real.pi)) := by
  let R : ℕ → ℕ := fun m => 2*m
  let U : ℕ → ℝ := fun m => scale*↑(R m)
  have f : Tendsto (fun m => (scale*R m-U m)/√(m:ℝ)) atTop (𝓝 (0:ℝ)) := by
    unfold U
    simp only [sub_self,zero_div]
    exact tendsto_const_nhds
  have t := coast_local (X:=2*scale) (Y:=0) (R₁:=R) (a₀:=U) s a (coast_base S)
    coast_raise (mul_pos (by norm_num) scale_pos) coast_height f
  rw [coast_constant ρ] at t
  exact t

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

/-- The factor-three central interval and just one date at 4.
No odd count and no conditioning on final success. -/
noncomputable def coastFour (m : ℕ) :=
  ∑ x ∈ Ico (strandLower m) (strandUpper m), (if T^[2*m-2] x = 4 then 1/(x:ℝ) else 0)

noncomputable def coastScore (m : ℕ) :=
  √Real.pi * (√(m:ℝ) * coastFour m)

lemma coast_four (u : 0 < m) :
    coastMass {1} (2*m) (scale*↑(2*m)) = coastFour m := by
  obtain ⟨i,j⟩ := strand_dates m
  rw [coastMass,shoalBand,i,j,coastFour]
  refine sum_congr rfl fun x _ => ?_
  have e : CoastHit {1} (2*m) x ↔ T^[2*m-2] x = 4 := by
    rw [← fir_entry,show 2*m-2+2=2*m by omega]
    rfl
  by_cases h : T^[2*m-2] x = 4
  · rw [shoalFlag,ite_eq_left (e.mpr h),ite_eq_left h]
  rw [shoalFlag,ite_eq_right (mt e.mp h),ite_eq_right h,zero_div]

theorem coast_limit (a : Tendsto basinOneFraction atTop (𝓝 ρ)) :
    Tendsto coastScore atTop (𝓝 (scale*ρ)) := by
  have b : Tendsto (positiveStartsFraction (AshReach {1})) atTop (𝓝 ρ) := by
    rw [ash_home]
    exact a
  have t := (coast_central ash_one b).const_mul (√Real.pi)
  rw [mul_div_cancel₀ _ (by have := Real.pi_pos;positivity)] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m u
  rw [coast_four u,coastScore]

theorem coast_test :
    Tendsto coastScore atTop (𝓝 scale) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  obtain ⟨ρ,a,_⟩ := harmonic_law ash_one
  rw [ash_home] at a
  have h := coast_limit a
  rw [← (pond_laws a).2]
  constructor
  · exact fun z => mul_left_cancel₀ scale_pos.ne'
      ((tendsto_nhds_unique h z).trans (mul_one _).symm)
  intro w
  rwa [w,mul_one] at h

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

/-- Compare to the full reciprocal inverse level at 4.
The date on the full tree may run on any divergent clock. -/
theorem coast_link (p : BasinLaw ρ) (t : Tendsto R₁ atTop atTop) :
    Tendsto (fun m => coastScore m-lakeLevel (R₁ m)) atTop (𝓝 0) := by
  have b := (coast_limit p).sub ((lake_limit p).comp t)
  rw [sub_self] at b
  exact b

lemma coast_floor (p : Tendsto basinOneFraction atTop (𝓝 ρ)) (δ : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ n ≥ A, scale*(1-δ)-ε < coastScore n) ↔
      1-ρ ≤ δ := by
  have a := coast_limit p
  constructor
  · intro h
    by_contra! b
    have d := mul_lt_mul_of_pos_left (show ρ < 1-δ by linarith only [b]) scale_pos
    let ε := (scale*(1-δ)-scale*ρ)/2
    have e : 0 < ε := half_pos (sub_pos.mpr d)
    obtain ⟨A,t⟩ := eventually_atTop.mp (a.eventually
      (gt_mem_nhds (show scale*ρ < scale*(1-δ)-ε by unfold ε;linarith only [d])))
    obtain ⟨n,u,v⟩ := h _ e A
    exact (t n u).not_ge v.le
  intro b ε e A
  have f := mul_le_mul_of_nonneg_left (show 1-δ ≤ ρ by linarith only [b]) scale_pos.le
  exact ((eventually_ge_atTop A).and (a.eventually (lt_mem_nhds
    (show scale*(1-δ)-ε < scale*ρ by linarith only [f,e])))).exists

end CollatzConjecture.Ceiling.CentralFirstArrival

namespace CollatzConjecture.Ceiling.CentralFirstArrival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement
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

variable {W₀ R₁ : ℕ → ℕ} {c d₂ : ℝ} {a₀ b₀ : ℕ → ℝ} {F₁ : ℝ → ℝ}

lemma coast_positive (p : Tendsto basinOneFraction atTop (𝓝 ρ)) : 0 < ρ := by
  obtain ⟨δ,e,M,t⟩ := positiveUnitPredecessorMass_fromMazur 1 (by decide) (by decide)
  refine lt_of_lt_of_le e (ge_of_tendsto p ?_)
  filter_upwards [eventually_ge_atTop M] with N h
  exact t N h

/-- No hypothesis about the value of the basin density. -/
theorem coast_ratio (p : BasinLaw ρ) :
    Tendsto (fun m => coastScore m/lakeLevel (2*m-2)) atTop (𝓝 1) := by
  have t : Tendsto (fun m : ℕ => 2*m-2) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop (N+2)] with m h
    omega
  have b := mul_pos scale_pos (coast_positive p)
  have g := (coast_limit p).div ((lake_limit p).comp t) b.ne'
  rw [div_self b.ne'] at g
  exact g

end CollatzConjecture.Ceiling.CentralFirstArrival
