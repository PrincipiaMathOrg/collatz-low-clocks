import Collatz.Community.Ledger.CommonRayCoefficient
import Collatz.Community.Ledger.HighComponentPower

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
# Two endpoint readings in place of return checks

For Matthew Hart's positive difference in the companion to n-5c339fad7b.
This proof gives a different choice of second date. See n-c6334bdb8f,
n-17bb19852c and n-2420257816, and the community common-set law.
It uses only a one-step bound on reciprocal endpoints and the earlier
band comparison, without a higher-order asymptotic expansion.

At one date r >= 8m read the uniform endpoints from [1,2^m] and the
unnormalised reciprocal masses V at the endpoints from [2^m,3*2^m).
Advance just the reciprocal sample by d > 8m further steps. Average
the positive part of V_r minus V_{r+d} on the uniform endpoints.
This contains no tests of returns or unknown thresholds.

* pier_cross. The retained cross term at the separated dates is negligible.
* pier_uniform. At every vertex the positive drop in reciprocal mass
  is O(1/sqrt(m)), uniformly in the number of further steps, even on cycles.
* pier_limit. If each fixed positive integer eventually divides d,
  multiplying the average by sqrt(m) gives the same limiting coefficient
  as in CommonRayCoefficient. There is no bound on other cycle lengths.
* pier_gap, pier_score. Take r=8m and d the first multiple of the
  largest factorial <= m strictly after 8m. The total is at most 17m.
* pier_test. A vanishing limit is equivalent to NoDivergentOrbit.

The upper estimate needed to prove vanishing remains open.
-/

namespace CollatzConjecture.Ceiling.TwoDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

variable {μ : (Set ℕ → Prop) → ℝ}

/-- After a gap of more than 8m, two dates cannot give one of the
retained matches unless the two starts fall in the old exceptional set. -/
lemma pier_separate (a : 8*m ≤ r) (d : r+8*m < s) (v : FjordReady (fjordList M) m)
    (h : DuneFar m (T^[r] x)) (e : T^[r] x = T^[s] y) : FjordWaste M m x y := by
  by_contra b
  have i : ¬FjordSlow M m x := fun t => b (Or.inr (Or.inl t))
  have j : ¬FjordSlow M m y := fun t => b (Or.inr (Or.inr t))
  have g : ∃ p ∈ fjordList M, p ∈ Common x y := by
    by_contra! w
    exact b (Or.inl ⟨⟨_,fjord_step x r,e.symm ▸ fjord_step y s⟩,w⟩)
  obtain ⟨p,u,t,l⟩ := g
  have z := (fjord_visit (fjord_member u).1).mpr t
  have k := (fjord_visit (fjord_member u).1).mpr l
  have f := fjord_fast a u i z
  have c := fjord_fast (le_refl (8*m)) u j k
  have q := fjord_live v u z f h
  rw [fjord_position z f,fjord_position k (by omega : cedarTime {p} y ≤ s)] at e
  have := fjord_injective q e
  omega

lemma pier_band (a : 8*m ≤ r) (d : r+8*m < s) (v : FjordReady (fjordList M) m)
    (l : duneSlots m δ ≤ m) :
    |duneBand m r s δ| ≤ duneArea m (FjordWaste M m) := by
  rw [dune_area l]
  have g : duneArea m (fun _ _ => False) = 0 := by simp [duneArea,shoalFlag]
  rw [← sub_zero (duneArea m _),← g]
  apply fjord_delta
  intro x y b
  exact iff_false_intro fun ⟨h,i,_,e⟩ => b (pier_separate a (by omega) v h e)

end CollatzConjecture.Ceiling.TwoDateAgreement

namespace CollatzConjecture.Ceiling.TwoDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

variable {R S : ℕ → ℕ}

theorem pier_band_limit (a : ∀ᶠ m in atTop, 8*m ≤ R m)
    (d : ∀ᶠ m in atTop, R m+8*m < S m) (l : 0 < δ) :
    Tendsto (fun m => duneBand m (R m) (S m) δ) atTop (𝓝 0) := by
  obtain ⟨μ,h⟩ := common_law
  refine Metric.tendsto_nhds.mpr fun ε u => ?_
  have p : 0 < ε/65 := by positivity
  obtain ⟨M,_,b⟩ := fjord_approx h p
  filter_upwards [a,d,fjord_ready M,dune_slots _ l.le,fjord_cost p b] with m t g v q z
  rw [Real.dist_eq,sub_zero]
  exact ((pier_band t g v q).trans z).trans_lt (by linarith only [u])

theorem pier_cross (a : ∀ᶠ m in atTop, 8*m ≤ R m)
    (d : ∀ᶠ m in atTop, R m+8*m < S m) :
    Tendsto (fun m : ℕ => √(m:ℝ)*dunePair m (R m) (S m)) atTop (𝓝 0) := by
  refine dune_transfer (F:=fun _ => 0) ?_ (fun _ q => pier_band_limit a d q) ?_
  · filter_upwards [a,d] with m t g
    omega
  simpa only [zero_div] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 0) (𝓝 0))

end CollatzConjecture.Ceiling.TwoDateAgreement

namespace CollatzConjecture.Ceiling.TwoDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

/-- Remove complete turns around any cycle of y. -/
lemma pier_residue (y n : ℕ) :
    ∃ t ≤ n, (∀ i : ℕ, 0 < i → i ≤ t → T^[i] y ≠ y) ∧
      ∀ x, T^[t] x = y → T^[n] x = y := by
  let a := Nat.findGreatest (fun j => T^[j] y = y) n
  have b : a ≤ n := Nat.findGreatest_le _
  have p : T^[a] y = y :=
    Nat.findGreatest_spec (P:=fun j => T^[j] y = y) (Nat.zero_le n) rfl
  refine ⟨n-a,by omega,?_,?_⟩
  · intro i h v e
    have q : T^[a+i] y = y := by rw [Function.iterate_add_apply,e,p]
    have w : a+i ≤ a := Nat.le_findGreatest (P:=fun j => T^[j] y = y)
      (by omega : a+i ≤ n) q
    omega
  intro x g
  calc
    _ = T^[a] (T^[n-a] x) := by rw [← Function.iterate_add_apply,Nat.add_sub_of_le b]
    _ = y := by rw [g,p]

def PierWindow (y t x : ℕ) := ∃ i < t, T^[i] x = y

lemma pier_arc (d : ∀ i : ℕ, 0 < i → i ≤ t → T^[i] y ≠ y)
    (v : ∀ x, T^[t] x = y → T^[n] x = y) (x : ℕ) :
    shoalFlag (· = y) x - shoalFlag (· = y) (T^[n] x) ≤
      shoalFlag (PierWindow y t) x - shoalFlag (PierWindow y t) (T x) := by
  by_cases a : x = y
  · subst x
    have b : ¬PierWindow y t (T y) := by
      rintro ⟨i,u,q⟩
      exact d (i+1) (by omega) (by omega) (by rw [Function.iterate_succ_apply];exact q)
    rcases Nat.eq_zero_or_pos t with u|u
    · have h := v y (by rw [u];rfl)
      simpa [shoalFlag,b,h] using (shoal_flag (PierWindow y t) y).1
    have w : PierWindow y t y := ⟨0,u,rfl⟩
    rw [shoalFlag,ite_eq_left rfl,show shoalFlag (PierWindow y t) y = 1 by rw [shoalFlag,ite_eq_left w],
      show shoalFlag (PierWindow y t) (T y) = 0 by rw [shoalFlag,ite_eq_right b]]
    exact sub_le_sub le_rfl (shoal_flag ..).1
  have g : 0 ≤ shoalFlag (· = y) (T^[n] x) := (shoal_flag ..).1
  have h : 0 ≤ shoalFlag (PierWindow y t) x := (shoal_flag ..).1
  rw [shoalFlag,ite_eq_right a]
  by_cases z : PierWindow y t (T x)
  · rw [show shoalFlag (PierWindow y t) (T x) = 1 by rw [shoalFlag,ite_eq_left z]]
    obtain ⟨i,u,q⟩ := z
    have f : T^[i+1] x = y := by rw [Function.iterate_succ_apply];exact q
    rcases (show i+1 ≤ t by omega).eq_or_lt with l|l
    · rw [l] at f
      rw [show shoalFlag (· = y) (T^[n] x) = 1 by rw [shoalFlag,ite_eq_left (v _ f)]]
      linarith only [h]
    have w : PierWindow y t x := ⟨i+1,l,f⟩
    rw [show shoalFlag (PierWindow y t) x = 1 by rw [shoalFlag,ite_eq_left w]]
    linarith only [g]
  rw [show shoalFlag (PierWindow y t) (T x) = 0 by rw [shoalFlag,ite_eq_right z]]
  linarith only [g,h]

end CollatzConjecture.Ceiling.TwoDateAgreement

namespace CollatzConjecture.Ceiling.TwoDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

noncomputable def pierMass (m r y : ℕ) :=
  shoalMass (shoalFlag (· = y)) r (Real.log ↑(2^m:ℕ))

noncomputable def pierDrop (m r s y : ℕ) :=
  max (pierMass m r y - pierMass m s y) 0

lemma pier_mass (m r y : ℕ) : pierMass m r y =
    ∑ x ∈ Ico (2^m) (3*2^m), shoalFlag (· = y) (T^[r] x)/(x:ℝ) := by
  obtain ⟨a,b⟩ := shoal_int (by positivity : 0 < 2^m)
  rw [pierMass,shoalMass,shoalWindow,a,b]
  rfl

lemma pier_positive (m r y : ℕ) : 0 ≤ pierMass m r y := by
  rw [pier_mass]
  exact sum_nonneg fun x _ => div_nonneg (shoal_flag ..).1 (by positivity)

lemma pier_step (h : r ≤ s) (y m : ℕ) : ∃ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) ∧
    pierDrop m r s y ≤ |shoalMass f (r+1) (Real.log ↑(2^m:ℕ))-
      shoalMass f r (Real.log ↑(2^m:ℕ))| := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨t,_,p,d⟩ := pier_residue y n
  let f := shoalFlag (PierWindow y t)
  refine ⟨f,shoal_unit _,max_le ?_ (abs_nonneg _)⟩
  rw [abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  rw [pierMass,pierMass,shoal_mass_step]
  unfold shoalMass shoalWindow shoalBand shoalRead
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sub_div,← sub_div,add_comm r n,Function.iterate_add_apply]
  exact div_le_div_of_nonneg_right (pier_arc p d (T^[r] x)) (by positivity)

end CollatzConjecture.Ceiling.TwoDateAgreement

namespace CollatzConjecture.Ceiling.TwoDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

/-- The constant is independent of the later date, even at a point
with an unknown or arbitrarily long return time. -/
theorem pier_uniform :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ m : ℕ in atTop, ∀ r ≥ m, ∀ s ≥ r, ∀ y,
      √(m:ℝ)*pierDrop m r s y ≤ B := by
  obtain ⟨D,C,d,c,a⟩ := shoal_variation
  refine ⟨36*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (15*D)] with m w
  intro r t s l y
  let k := m/15
  have g : 15*(k:ℝ) ≤ m := by exact_mod_cast (show 15*k ≤ m by unfold k;omega)
  have f : (m:ℝ) ≤ 36*(k:ℝ) := by exact_mod_cast (show m ≤ 36*k by unfold k;omega)
  have g₁ : 7*(k:ℝ) ≤ Real.log ↑(2^m:ℕ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    linarith only [g,mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
      (Nat.cast_nonneg m),Nat.cast_nonneg (α:=ℝ) k]
  have z : √(m:ℝ) ≤ 36*√(k:ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [f,Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨f,b,h⟩ := pier_step l y m
  have v := a k r (by unfold k;omega) (by unfold k;omega) _ g₁ f b
  exact (mul_le_mul z h (le_max_right ..) (by positivity)).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left v (by norm_num))

lemma pier_cancel (v : Function.IsPeriodicPt T n y) (m r : ℕ) :
    pierDrop m r (r+n) y = 0 := by
  unfold pierDrop
  apply max_eq_right
  rw [sub_nonpos,pier_mass,pier_mass]
  refine sum_le_sum fun x _ => div_le_div_of_nonneg_right ?_ (by positivity)
  by_cases a : T^[r] x = y
  · have g : T^[r+n] x = y := by rw [add_comm,Function.iterate_add_apply,a];exact v
    simp [shoalFlag,a,g]
  rw [shoalFlag,ite_eq_right a]
  exact (shoal_flag ..).1

end CollatzConjecture.Ceiling.TwoDateAgreement

namespace CollatzConjecture.Ceiling.TwoDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

/-- Any period holding downstream of a periodic point also holds there. -/
lemma pier_pull (h : Function.IsPeriodicPt T (i+1) y)
    (v : Function.IsPeriodicPt T n (T^[j] y)) : Function.IsPeriodicPt T n y := by
  have a : T^[j*i] (T^[j] y) = y := by
    rw [← Function.iterate_add_apply,← Nat.mul_succ]
    exact h.const_mul j
  simpa only [a] using v.apply_iterate (j*i)

lemma pier_back (g : StationaryShell.InComponent a y)
    (v : Function.IsPeriodicPt T (i+1) y)
    (h : Function.IsPeriodicPt T n (T^[t] a)) : Function.IsPeriodicPt T n y := by
  obtain ⟨j,k,e⟩ := g
  change T^[j] y = T^[k] a at e
  apply pier_pull (j:=t+j) v
  rw [Function.iterate_add_apply,e,← Function.iterate_add_apply,add_comm t k,
    Function.iterate_add_apply]
  exact h.apply_iterate _

def PierSchedule (d : ℕ → ℕ) :=
  ∀ j : ℕ, 0 < j → ∀ᶠ m in atTop, j ∣ d m

lemma pier_fixed {d : ℕ → ℕ} (u : PierSchedule d) (a : ℕ) :
    ∀ᶠ m in atTop, ∀ y, StationaryShell.InComponent a y → ∀ i : ℕ,
      Function.IsPeriodicPt T (i+1) y → Function.IsPeriodicPt T (d m) y := by
  by_cases b : Bounded a
  · obtain ⟨t,j,h⟩ := fjord_periodic b
    filter_upwards [u (j+1) (by omega)] with m e
    intro y g i v
    obtain ⟨k,p⟩ := e
    rw [p]
    exact (pier_back g v h).mul_const k
  refine Eventually.of_forall fun m y g i v => ?_
  obtain ⟨j,k,e⟩ := g
  change T^[j] y = T^[k] a at e
  have f := v.apply_iterate j
  rw [e] at f
  exact (b ((fjord_bound (fjord_step a k)).mpr (fjord_recur f))).elim

end CollatzConjecture.Ceiling.TwoDateAgreement

namespace CollatzConjecture.Ceiling.TwoDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

lemma pier_high {d : ℕ → ℕ} (u : PierSchedule d) (H : ℕ) :
    ∀ᶠ m in atTop, ∀ x r, ¬ DuneFar m (T^[r] x) →
      ¬HighComponent H x → pierDrop m r (r+d m) (T^[r] x) = 0 := by
  have a : ∀ᶠ m in atTop, ∀ b ∈ range H, ∀ y, StationaryShell.InComponent b y →
      ∀ i : ℕ, Function.IsPeriodicPt T (i+1) y → Function.IsPeriodicPt T (d m) y :=
    (eventually_all_finset _).mpr (fun b _ => pier_fixed u b)
  filter_upwards [a] with m e
  intro x r h l
  unfold HighComponent at l
  unfold DuneFar at h
  push Not at h l
  obtain ⟨b,_,g,z⟩ := l
  obtain ⟨i,_,v⟩ := h
  have f : StationaryShell.InComponent b (T^[r] x) := by
    obtain ⟨p,q,w⟩ := g
    change T^[p] x = T^[q] b at w
    refine ⟨p,r+q,?_⟩
    change T^[p] (T^[r] x) = T^[r+q] b
    rw [← Function.iterate_add_apply,add_comm p r,Function.iterate_add_apply,w,
      Function.iterate_add_apply]
  exact pier_cancel (e b (mem_range.mpr z) _ f i v) _ _

lemma pier_small (e : 0 < ε) :
    ∃ H, ∀ N : ℕ, 0 < N → positiveStartsFraction (HighComponent H) N < ε := by
  obtain ⟨B,h,b⟩ := high_uniform
  have v : Tendsto (fun j : ℕ => B/(2:ℝ)^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨j,q,l⟩ := ((eventually_ge_atTop 1).and (v.eventually (gt_mem_nhds e))).exists
  refine ⟨2^(350*j),fun N p => lt_of_le_of_lt ?_ l⟩
  rw [← population_rate,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show j ≤ 5*(350*j/350) by omega)) (Nat.cast_nonneg _)).trans (b _ (by omega) N)

end CollatzConjecture.Ceiling.TwoDateAgreement

namespace CollatzConjecture.Ceiling.TwoDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

/-- Uniform positive starts through 2^m, always recording the endpoint. -/
noncomputable def pierMean (m r : ℕ) (f : ℕ → ℝ) :=
  (∑ x ∈ range (2^m), f (T^[r] (x+1)))/↑(2^m:ℕ)

noncomputable def pierCut (m s y : ℕ) :=
  if DuneFar m y then pierMass m s y else 0

/-- Convert the mixed pair definition to an average of reciprocal endpoint masses. -/
lemma pier_mean (m r s : ℕ) : dunePair m r s = pierMean m r (pierCut m s) := by
  rw [dune_pair]
  simp only [dune_hit,div_right_comm _ (↑(2^m:ℕ):ℝ)]
  rw [← sum_div,pierMean]
  congr 1
  simp only [sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  unfold pierCut
  rw [pier_mass]
  have z (P : Prop) [Decidable P] (S : Finset ℕ) (g : ℕ → ℝ) :
      (if P then ∑ y ∈ S, g y else 0) = ∑ y ∈ S, if P then g y else 0 := by
    by_cases v : P <;> simp [v]
  rw [z]
  refine sum_congr rfl fun y _ => ?_
  by_cases a : T^[r] (x+1) = T^[s] y
  · by_cases d : DuneFar m (T^[s] y) <;> simp [shoalFlag,DuneMatch,a,d]
  simp [shoalFlag,DuneMatch,a,Ne.symm a]

/-- At every endpoint take only the positive drop in reciprocal mass.
No return predicate appears here. -/
noncomputable def pierReading (m r s : ℕ) :=
  √(m:ℝ)*pierMean m r (pierDrop m r s)

lemma pier_lower (m r s : ℕ) :
    √(m:ℝ)*dunePair m r r - √(m:ℝ)*dunePair m r s ≤ pierReading m r s := by
  rw [pierReading,pier_mean,pier_mean,← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [pierMean,pierMean,pierMean,← sub_div,← sum_sub_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  unfold pierCut pierDrop
  split
  · exact le_max_left ..
  rw [sub_self]
  exact le_max_right ..

end CollatzConjecture.Ceiling.TwoDateAgreement

namespace CollatzConjecture.Ceiling.TwoDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

lemma pier_bound (b : 0 < B) (d : ∀ y, √(m:ℝ)*pierDrop m r s y ≤ B)
    (a : ∀ x, ¬ DuneFar m (T^[r] x) → ¬HighComponent H x →
      pierDrop m r s (T^[r] x) = 0) :
    pierReading m r s ≤ √(m:ℝ)*dunePair m r r +
      B*positiveStartsFraction (HighComponent H) (2^m) := by
  rw [pierReading,pier_mean,pierMean,pierMean,positiveStartsFraction,
    ← sum_boole,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold pierCut
  split
  · have g (y : ℕ) : pierDrop m r s y ≤ pierMass m r y :=
      max_le (sub_le_self _ (pier_positive m s y)) (pier_positive m r y)
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (g _) (Real.sqrt_nonneg _))
      (by split <;> positivity)
  rename_i h
  rw [mul_zero,zero_add]
  by_cases t : HighComponent H (x+1)
  · rw [ite_eq_left t,mul_one]
    exact d _
  rw [ite_eq_right t,a _ h t,mul_zero,mul_zero]

theorem pier_upper {R d : ℕ → ℕ} (u : PierSchedule d)
    (a : ∀ᶠ m in atTop, 8*m ≤ R m) (e : 0 < ε) :
    ∀ᶠ m in atTop, pierReading m (R m) (R m+d m) ≤
      √(m:ℝ)*dunePair m (R m) (R m)+ε := by
  obtain ⟨B,h,b⟩ := pier_uniform
  obtain ⟨H,z⟩ := pier_small (show 0 < ε/B by positivity)
  filter_upwards [b,pier_high u H,a] with m c g q
  exact (pier_bound h (c (R m) (by omega) _ (Nat.le_add_right _ _)) (fun x => g x _)).trans
    (by gcongr;rw [mul_comm];exact ((lt_div_iff₀ h).mp (z _ (by positivity))).le)

end CollatzConjecture.Ceiling.TwoDateAgreement

namespace CollatzConjecture.Ceiling.TwoDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

variable {R d : ℕ → ℕ} {μ : (Set ℕ → Prop) → ℝ}

/-- The two-date comparison has the same exact limit as the
return-filtered one-date coefficient. -/
theorem pier_limit (h : CommonLaw μ) (u : PierSchedule d)
    (a : ∀ᶠ m in atTop, 8*m ≤ R m) (g : ∀ᶠ m in atTop, 8*m < d m) :
    Tendsto (fun m => pierReading m (R m) (R m+d m)) atTop
      (𝓝 (μ Set.Infinite * bayCoefficient)) := by
  have v := fjord_limit_mass h a
  have z := pier_cross (S:=fun m => R m+d m) a (by filter_upwards [g] with m b;omega)
  have l := v.sub z
  rw [sub_zero] at l
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have p : 0 < ε/2 := by positivity
  filter_upwards [pier_upper u a p,(Metric.tendsto_nhds.mp v) _ p,
    (Metric.tendsto_nhds.mp l) _ p] with m b x y
  simp only [Real.dist_eq,abs_lt] at x y ⊢
  constructor <;> linarith only [pier_lower m (R m) (R m+d m),b,x.2,y.1,e]

end CollatzConjecture.Ceiling.TwoDateAgreement

namespace CollatzConjecture.Ceiling.TwoDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

/-- Largest factorial at most m when m is positive. -/
def pierFactor (m : ℕ) :=
  (Nat.findGreatest (fun j => j.factorial ≤ m) m).factorial

/-- First multiple of the chosen factorial strictly after 8m. -/
def pierGap (m : ℕ) :=
  pierFactor m * (8*m/pierFactor m + 1)

lemma pier_factor (p : 0 < m) : pierFactor m ≤ m :=
  Nat.findGreatest_spec (P:=fun j => j.factorial ≤ m) (Nat.zero_le m) p

theorem pier_gap (p : 0 < m) : 8*m < pierGap m ∧ pierGap m ≤ 9*m := by
  have v : 0 < pierFactor m := Nat.factorial_pos _
  have g := Nat.mod_add_div (8*m) (pierFactor m)
  have f := Nat.mod_lt (8*m) v
  have a := pier_factor p
  rw [pierGap,Nat.mul_succ]
  omega

theorem pier_schedule : PierSchedule pierGap := by
  intro j u
  filter_upwards [eventually_ge_atTop j.factorial] with m h
  have g : j ≤ m := (Nat.self_le_factorial j).trans h
  have d : j ∣ pierFactor m :=
    Nat.dvd_factorial u (Nat.le_findGreatest (P:=fun i => i.factorial ≤ m) g h)
  exact dvd_mul_of_dvd_left d _

noncomputable def pierScore (m : ℕ) := pierReading m (8*m) (8*m+pierGap m)

theorem pier_score {μ : (Set ℕ → Prop) → ℝ} (h : CommonLaw μ) :
    Tendsto pierScore atTop (𝓝 (μ Set.Infinite *
      (Real.log 3 / (2 * √Real.pi * gullWidth)))) := by
  rw [← bay_slope_eq]
  refine pier_limit (R:=fun m => 8*m) h pier_schedule (Eventually.of_forall fun _ => le_rfl) ?_
  filter_upwards [eventually_gt_atTop 0] with m p
  exact (pier_gap p).1

theorem pier_test : Tendsto pierScore atTop (𝓝 0) ↔ NoDivergentOrbit := by
  obtain ⟨μ,h⟩ := common_law
  have a := pier_score h
  rw [← bay_slope_eq] at a
  rw [← h.infinite_zero]
  constructor
  · intro l
    exact (mul_eq_zero.mp (tendsto_nhds_unique a l)).resolve_right bay_coefficient_pos.ne'
  intro l
  rw [l,zero_mul] at a
  exact a

end CollatzConjecture.Ceiling.TwoDateAgreement
