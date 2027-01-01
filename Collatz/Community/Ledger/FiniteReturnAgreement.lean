import Collatz.Community.Ledger.EndpointVariation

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
# Long cycles and agreement at one date from a band of dates

Follows EndpointVariation and the same-date square. Uses trit and density
work of jtsonis based on work of Lech Mazur, and Eric Hou's progression
method n-a8a4989b01. The questions of Bradley and Anton Shakov led
to retaining a reciprocal sample on an interval of ratio three.

* dune_uniform. A set of endpoints has mass at most C/sqrt(k) if
  no orbit starting there returns to the set in fewer than sqrt(k)
  positive steps. Uniform positive starts through N, k large,
  2k <= r and 2^(15k) <= N. Later returns are allowed.
* dunePair m r s. Uniform starts through 2^m and reciprocal
  starts on [2^m,3*2^m) with weights 1/y. Read at dates r,s.
  Keep equal endpoints except those returning before m steps.
* dune_regular. With r,s >= m the mass is O(1/sqrt(m)). Increasing
  s by one changes it by O(1/m). Both bounds are uniform.
* dune_area. The sum over floor(delta*sqrt(m)) consecutive dates
  starting at s is a single pair event, for band length at most m.
* dune_transfer. If the limiting band mass F(delta) is known at
  every positive width and F(delta)/delta tends to rho at 0 from
  above, then sqrt(m) times the one-date mass tends to rho.
  The two base dates may vary with m.

The derivative transfer is conditional. This file does not use or
prove a conjectural rate of escape or a cycle exclusion.
-/

namespace CollatzConjecture.Ceiling.FiniteReturnAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

/-- No visit to P is followed by another one less than L steps later. -/
def DuneGap (P : ℕ → Prop) (L : ℕ) :=
  ∀ x, P x → ∀ i : ℕ, i+1 < L → ¬P (T^[i+1] x)

def DuneSoon (P : ℕ → Prop) (i x : ℕ) := ∃ j ≤ i, P (T^[j] x)

noncomputable def duneSum (P : ℕ → Prop) (L x : ℕ) :=
  ∑ i ∈ range L, shoalFlag (DuneSoon P i) x

noncomputable def duneTest (P : ℕ → Prop) (L x : ℕ) := duneSum P L x/L

lemma dune_sum (P : ℕ → Prop) (L x : ℕ) :
    0 ≤ duneSum P L x ∧ duneSum P L x ≤ L := by
  refine ⟨sum_nonneg fun _ _ => (shoal_flag _ _).1,?_⟩
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun _ _ => (shoal_flag ..).2).trans_eq ?_
  simp

lemma dune_unit (P : ℕ → Prop) (u : 0 < L) (x : ℕ) : |duneTest P L x| ≤ 1 := by
  obtain ⟨a,b⟩ := dune_sum P L x
  rw [duneTest,abs_of_nonneg (div_nonneg a (by positivity)),div_le_iff₀ (by positivity),one_mul]
  exact b

lemma dune_off (q : ¬P x) (L : ℕ) : duneSum P L (T x) ≤ duneSum P L x+1 := by
  have b : duneSum P L (T x) ≤ ∑ i ∈ range L, shoalFlag (DuneSoon P (i+1)) x := by
    refine sum_le_sum fun i _ => ?_
    by_cases h : DuneSoon P i (T x)
    · obtain ⟨j,f,g⟩ := h
      have e : DuneSoon P (i+1) x :=
        ⟨j+1,by omega,by rw [Function.iterate_succ_apply];exact g⟩
      rw [show shoalFlag (DuneSoon P (i+1)) x = 1 by rw [shoalFlag,ite_eq_left e]]
      exact (shoal_flag ..).2
    rw [shoalFlag,ite_eq_right h]
    exact (shoal_flag ..).1
  have a : ¬DuneSoon P 0 x := by simpa [DuneSoon] using q
  have t := sum_range_succ' (fun i => shoalFlag (DuneSoon P i) x) L
  rw [sum_range_succ,show shoalFlag (DuneSoon P 0) x = 0 by rw [shoalFlag,ite_eq_right a],add_zero] at t
  rw [← t] at b
  exact b.trans (add_le_add le_rfl (shoal_flag ..).2)

lemma dune_on (h : DuneGap P L) (u : 0 < L) (q : P x) :
    duneSum P L x = L ∧ duneSum P L (T x) ≤ 1 := by
  constructor
  · have a (i : ℕ) : DuneSoon P i x := ⟨0,Nat.zero_le _,q⟩
    simp [duneSum,shoalFlag,a]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  have e : duneSum P k (T x) = 0 := by
    refine sum_eq_zero fun i v => ?_
    have d : ¬DuneSoon P i (T x) := by
      rintro ⟨j,f,g⟩
      have w := mem_range.mp v
      exact h x q j (by omega) (by rwa [Function.iterate_succ_apply])
    rw [shoalFlag,ite_eq_right d]
  rw [duneSum,sum_range_succ,← duneSum,e,zero_add]
  exact (shoal_flag ..).2

end CollatzConjecture.Ceiling.FiniteReturnAgreement

namespace CollatzConjecture.Ceiling.FiniteReturnAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

lemma dune_flag (h : DuneGap P L) (u : 0 < L) (x : ℕ) :
    shoalFlag P x ≤ duneTest P L x - duneTest P L (T x) + 1/L := by
  rw [duneTest,duneTest,← sub_div,← add_div,le_div_iff₀ (by positivity)]
  by_cases q : P x
  · obtain ⟨a,b⟩ := dune_on h u q
    rw [shoalFlag,ite_eq_left q,one_mul,a]
    linarith only [b]
  rw [shoalFlag,ite_eq_right q,zero_mul]
  linarith only [dune_off q L]

lemma dune_mean (h : DuneGap P L) (u : 0 < L) (r : ℕ) (X : ℝ) :
    shoalMass (shoalFlag P) r X ≤
      |shoalMass (duneTest P L) (r+1) X-shoalMass (duneTest P L) r X| + 2/L := by
  let v := fun _ : ℕ => (1:ℝ)
  let f := duneTest P L
  have b : shoalMass v r X ≤ 2 :=
    (le_abs_self _).trans (shoal_bound (f:=v) (by simp [v]) (by
      linarith only [shore_const.2.2.2.2.1]) (le_refl shoreWidth) r X)
  have e : shoalMass (shoalFlag P) r X ≤
      shoalMass f r X-shoalMass f (r+1) X+shoalMass v r X/L := by
    rw [shoal_mass_step]
    unfold shoalMass shoalWindow shoalBand shoalRead
    rw [sum_div,← sum_sub_distrib,← sum_add_distrib]
    simp only [Function.comp_apply]
    refine sum_le_sum fun x _ => ?_
    have a := div_le_div_of_nonneg_right (dune_flag h u (T^[r] x)) (Nat.cast_nonneg (α:=ℝ) x)
    rw [add_div,sub_div,div_right_comm (1:ℝ)] at a
    exact a
  exact e.trans (add_le_add (by rw [abs_sub_comm];exact le_abs_self _)
    (div_le_div_of_nonneg_right b (by positivity)))

/-- The gap only has to hold for sqrt(k) steps. No information
about a possible later return is needed. -/
theorem dune_mass (a : ShoalVariation D C) (v : D ≤ k) (t : 2*k ≤ r)
    (g : 7*k ≤ X) (h : DuneGap P L) (u : 0 < L) (w : √(k:ℝ) ≤ L) :
    √(k:ℝ)*shoalMass (shoalFlag P) r X ≤ C+2 := by
  refine (mul_le_mul_of_nonneg_left (dune_mean h u r X) (Real.sqrt_nonneg (k:ℝ))).trans ?_
  rw [mul_add]
  refine add_le_add (a k r v t X g _ (dune_unit P u)) ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [w]

end CollatzConjecture.Ceiling.FiniteReturnAgreement

namespace CollatzConjecture.Ceiling.FiniteReturnAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

/-- Transfer a reciprocal estimate on each large dyadic shell to
the initial segment. This includes arbitrary nonnegative predicates. -/
lemma dune_count (c : 0 ≤ C) (v : 1 ≤ k) (t : 2^(15*k) ≤ N)
    (b : ∀ X : ℝ, 7*k ≤ X → √(k:ℝ)*shoalMass (shoalFlag P) r X ≤ C) :
    √(k:ℝ)*shoalCount P r N ≤ (2*C+1)*2*N := by
  have a (n : ℕ) : √(k:ℝ)*shoalCount P r (2^n) ≤ 2*2^n*C+√(k:ℝ)*2^(14*k) := by
    induction n with
    | zero =>
      apply le_add_of_nonneg_of_le (by positivity)
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact (shoal_count ..).2.trans (by simp; exact one_le_pow₀ (by norm_num))
    | succ n ih =>
      by_cases g : 14*k ≤ n
      · have f : 7*(k:ℝ) ≤ Real.log ↑(2^n:ℕ) := by
          rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
          have w : 14*(k:ℝ) ≤ n := by exact_mod_cast g
          linarith only [w,mul_le_mul_of_nonneg_left
            (show (1:ℝ)/2 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
            (Nat.cast_nonneg n)]
        have l := mul_le_mul_of_nonneg_left (shoal_shell P r (by positivity : 0 < 2^n))
          (Real.sqrt_nonneg (k:ℝ))
        rw [mul_left_comm _ (2*(↑(2^n:ℕ):ℝ))] at l
        have d := l.trans (mul_le_mul_of_nonneg_left (b _ f) (by positivity))
        rw [Nat.cast_pow,Nat.cast_ofNat] at d
        rw [pow_succ',pow_succ (2:ℝ)]
        linarith only [d,ih]
      apply le_add_of_nonneg_of_le (by positivity)
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact (shoal_count ..).2.trans (by
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1 ≤ 14*k by omega)))
  have l : 0 < N := lt_of_lt_of_le (by positivity) t
  let m := Nat.log 2 N
  have z : (2:ℝ)^m ≤ N := by exact_mod_cast (Nat.pow_log_le_self 2 l.ne')
  have u : N ≤ 2^(m+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have g : 15*k ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) t
  refine (mul_le_mul_of_nonneg_left (shoal_mono P r u) (Real.sqrt_nonneg (k:ℝ))).trans
    ((a (m+1)).trans ?_)
  rw [pow_succ (2:ℝ)]
  linarith only [shoal_small v g,z,mul_le_mul_of_nonneg_left z c]

theorem dune_uniform :
    ∃ D C, 1 ≤ D ∧ 0 < C ∧ ∀ k r N L : ℕ, D ≤ k → 2*k ≤ r → 2^(15*k) ≤ N →
      √(k:ℝ) ≤ L → ∀ P : ℕ → Prop, DuneGap P L →
        √(k:ℝ)*shoalCount P r N ≤ C*N := by
  obtain ⟨D,C,d,c,a⟩ := shoal_variation
  refine ⟨D,(2*(C+2)+1)*2,by omega,by positivity,?_⟩
  intro k r N L v t g w P h
  have p : 0 < L := by
    have e : 0 < k := by omega
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < √(k:ℝ)) w
  exact dune_count (by positivity) (by omega) g (fun _ z => dune_mass a v t z h p w)

end CollatzConjecture.Ceiling.FiniteReturnAgreement

namespace CollatzConjecture.Ceiling.FiniteReturnAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

/-- No positive return before date L. Uses only L finite iterates. -/
def DuneFar (L y : ℕ) := ∀ i : ℕ, i+1 < L → T^[i+1] y ≠ y

lemma dune_single (q : DuneFar L y) : DuneGap (· = y) L := by
  intro x e
  subst x
  exact q

/-- Uniform probability at one endpoint outside the short cycles. -/
noncomputable def duneAtom (N r L y : ℕ) :=
  if DuneFar L y then shoalCount (· = y) r N / N else (0:ℝ)

lemma dune_nn (N r L y : ℕ) : 0 ≤ duneAtom N r L y := by
  unfold duneAtom
  split
  · exact div_nonneg (shoal_count ..).1 (by positivity)
  exact le_rfl

/-- One start uniform through N, one on the reciprocal interval.
Only the latter has unnormalised mass. -/
noncomputable def duneJoin (N r L s : ℕ) (X : ℝ) :=
  shoalMass (duneAtom N r L) s X

lemma dune_scale (f : ℕ → ℝ) (s : ℕ) (X Y : ℝ) :
    shoalMass (fun i => Y*f i) s X = Y*shoalMass f s X := by
  unfold shoalMass shoalWindow shoalBand shoalRead
  simp only [mul_sum,mul_div_assoc]

lemma dune_mixed (a : ShoalVariation D C) (v : D ≤ k) (t : 2*k ≤ s)
    (g : 7*k ≤ X) (c : 0 < B) (b : ∀ i, √(k:ℝ)*|f i| ≤ B) :
    (k:ℝ)*|shoalMass f (s+1) X-shoalMass f s X| ≤ B*C := by
  let Y := √(k:ℝ)/B
  have p : 0 ≤ Y := by unfold Y;positivity
  have z (i : ℕ) : |Y*f i| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg p]
    unfold Y
    rw [div_mul_eq_mul_div,div_le_iff₀ c,one_mul]
    exact b _
  have e := a k s v t X g _ z
  rw [dune_scale,dune_scale,← mul_sub,abs_mul,abs_of_nonneg p,← mul_assoc] at e
  unfold Y at e
  rw [← mul_div_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _),div_mul_eq_mul_div,
    div_le_iff₀ c,mul_comm C] at e
  exact e

end CollatzConjecture.Ceiling.FiniteReturnAgreement

namespace CollatzConjecture.Ceiling.FiniteReturnAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

lemma dune_size (b : ∀ i, √(k:ℝ)*|f i| ≤ B) (s : ℕ) (X : ℝ) :
    √(k:ℝ)*|shoalMass f s X| ≤ 2*B := by
  let v := fun _ : ℕ => (1:ℝ)
  have e : shoalMass v s X ≤ 2 :=
    (le_abs_self _).trans (shoal_bound (f:=v) (by simp [v]) (by
      linarith only [shore_const.2.2.2.2.1]) (le_refl shoreWidth) s X)
  have p : 0 ≤ B := le_trans (by positivity) (b 0)
  rw [← abs_of_nonneg (Real.sqrt_nonneg (k:ℝ)),← abs_mul,← dune_scale]
  apply le_trans _ (mul_le_mul_of_nonneg_right e p)
  unfold shoalMass shoalWindow shoalBand shoalRead
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [abs_div,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg x : (0:ℝ) ≤ x),div_mul_eq_mul_div]
  unfold v
  rw [one_mul]
  exact div_le_div_of_nonneg_right (b _) (by positivity)

/-- The next-date change costs 1/k instead of 1/sqrt(k).
It is essential to test for returns on the common endpoint. -/
theorem dune_shift :
    ∃ D C, 1 ≤ D ∧ 0 < C ∧ ∀ k r N L s : ℕ, D ≤ k → 2*k ≤ r → 2^(15*k) ≤ N →
      √(k:ℝ) ≤ L → 2*k ≤ s → ∀ X : ℝ, 7*k ≤ X →
      √(k:ℝ)*|duneJoin N r L s X| ≤ C ∧
      (k:ℝ)*|duneJoin N r L (s+1) X-duneJoin N r L s X| ≤ C := by
  obtain ⟨D,C,d,c,a⟩ := shoal_variation
  obtain ⟨E,B,e,b,z⟩ := dune_uniform
  refine ⟨max D E,2*B+B*C,by omega,by positivity,?_⟩
  intro k r N L s v t u w j X l
  have n : 0 < N := lt_of_lt_of_le (by positivity) u
  have f (i : ℕ) : √(k:ℝ)*|duneAtom N r L i| ≤ B := by
    rw [abs_of_nonneg (dune_nn ..),duneAtom]
    split
    next h =>
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      exact z k r N L (by omega) t u w _ (dune_single h)
    rw [mul_zero]
    exact b.le
  exact ⟨(dune_size f s X).trans (le_add_of_nonneg_right (by positivity)),
    (dune_mixed a (by omega) j l b f).trans (le_add_of_nonneg_left (by positivity))⟩

end CollatzConjecture.Ceiling.FiniteReturnAgreement

namespace CollatzConjecture.Ceiling.FiniteReturnAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

/-- A common reading date on 1,...,2^m and an independently chosen
date on [2^m,3*2^m). Delete endpoints returning in fewer than m steps. -/
noncomputable def dunePair (m r s : ℕ) :=
  duneJoin (2^m) r m s (Real.log ↑(2^m:ℕ))

lemma dune_pair (m r s : ℕ) :
    dunePair m r s =
    ∑ y ∈ Ico (2^m) (3*2^m), duneAtom (2^m) r m (T^[s] y)/(y:ℝ) := by
  obtain ⟨a,b⟩ := shoal_int (by positivity : 0 < 2^m)
  rw [dunePair,duneJoin,shoalMass,shoalWindow,a,b]
  rfl

theorem dune_regular : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ r ≥ m, ∀ s ≥ m,
    √(m:ℝ)*|dunePair m r s| ≤ C ∧
    (m:ℝ)*|dunePair m r (s+1)-dunePair m r s| ≤ C := by
  obtain ⟨D,C,d,c,a⟩ := dune_shift
  refine ⟨36*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (15*D)] with m w
  intro r t s l
  let k := m/15
  have g : 15*(k:ℝ) ≤ m := by exact_mod_cast (show 15*k ≤ m by unfold k;omega)
  have f : (m:ℝ) ≤ 36*(k:ℝ) := by exact_mod_cast (show m ≤ 36*k by unfold k;omega)
  have p : √(k:ℝ) ≤ m := by
    have e : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [g,e]⟩
  have y : 7*(k:ℝ) ≤ Real.log ↑(2^m:ℕ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    linarith only [g,mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
      (Nat.cast_nonneg m),Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨u,v⟩ := a k r (2^m) m s (by unfold k;omega) (by unfold k;omega)
    (Nat.pow_le_pow_right (by decide) (by unfold k;omega)) p (by unfold k;omega) _ y
  have z : √(m:ℝ) ≤ 36*√(k:ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [f,Nat.cast_nonneg (α:=ℝ) k]
  constructor
  · exact (mul_le_mul_of_nonneg_right z (abs_nonneg _)).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left u (by norm_num))
  exact (mul_le_mul_of_nonneg_right f (abs_nonneg _)).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left v (by norm_num))

end CollatzConjecture.Ceiling.FiniteReturnAgreement

namespace CollatzConjecture.Ceiling.FiniteReturnAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

lemma dune_telescope (_c : 0 ≤ C) (a : ∀ i, (m:ℝ)*|f (i+1)-f i| ≤ C) (i : ℕ) :
    (m:ℝ)*|f i-f 0| ≤ i*C := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ C]
    refine (mul_le_mul_of_nonneg_left (abs_sub_le (f (i+1)) (f i) (f 0))
      (Nat.cast_nonneg (α:=ℝ) m)).trans ?_
    rw [mul_add]
    exact add_le_add (a i) ih

lemma dune_window (c : 0 ≤ C) (a : ∀ i, (m:ℝ)*|f (i+1)-f i| ≤ C) (n : ℕ) :
    (m:ℝ)*|∑ i ∈ range n, f i - (n:ℝ)*f 0| ≤ (n:ℝ)^2*C := by
  have v : (n:ℝ)*f 0 = ∑ _ ∈ range n, f 0 := by simp
  rw [v,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..)
    (Nat.cast_nonneg (α:=ℝ) m)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g:=fun _ => (n:ℝ)*C) fun i g => (dune_telescope c a i).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp g).le) c)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,sq,mul_assoc]

noncomputable def duneSlots (m : ℕ) (δ : ℝ) := ⌊δ*√(m:ℝ)⌋₊

lemma dune_shrink (c : 0 ≤ C) (a : ∀ i, (m:ℝ)*|f (i+1)-f i| ≤ C)
    (b : √(m:ℝ)*|f 0| ≤ C) (p : 0 ≤ δ) (u : 0 < m) :
    |∑ i ∈ range (duneSlots m δ), f i - δ*(√(m:ℝ)*f 0)| ≤ δ^2*C+C/√(m:ℝ) := by
  let n := duneSlots m δ
  have v : (n:ℝ) ≤ δ*√(m:ℝ) := Nat.floor_le (by positivity)
  have e : |(n:ℝ)-δ*√(m:ℝ)| ≤ 1 := by
    have g : δ*√(m:ℝ) < n+1 := Nat.lt_floor_add_one _
    rw [abs_le]
    constructor <;> linarith only [v,g]
  refine (abs_sub_le _ ((n:ℝ)*f 0) _).trans (add_le_add ?_ ?_)
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ))
    refine (dune_window c a n).trans ?_
    have q := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) v 2) c
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at q
    linarith only [q]
  rw [← mul_assoc,← sub_mul,abs_mul,le_div_iff₀ (by positivity)]
  have w := mul_le_mul_of_nonneg_right e (abs_nonneg (f 0))
  rw [one_mul] at w
  exact (mul_le_mul_of_nonneg_right w (by positivity)).trans (by rw [mul_comm];exact b)

end CollatzConjecture.Ceiling.FiniteReturnAgreement

namespace CollatzConjecture.Ceiling.FiniteReturnAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

/-- Mass of a band of permitted nonnegative differences between
the two observation dates. -/
noncomputable def duneBand (m r s : ℕ) (δ : ℝ) :=
  ∑ i ∈ range (duneSlots m δ), dunePair m r (s+i)

theorem dune_estimate : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ r ≥ m, ∀ s ≥ m,
    ∀ δ : ℝ, 0 ≤ δ →
      |duneBand m r s δ-δ*(√(m:ℝ)*dunePair m r s)| ≤ δ^2*C+C/√(m:ℝ) := by
  obtain ⟨C,c,a⟩ := dune_regular
  refine ⟨C,c,?_⟩
  filter_upwards [a,eventually_gt_atTop 0] with m b d
  intro r t s l δ v
  refine dune_shrink (f:=fun i => dunePair m r (s+i)) c.le ?_ (b r t s l).1 v d
  intro i
  rw [← Nat.add_assoc]
  exact (b r t (s+i) (by omega)).2

/-- Recover a value at one date from a derivative after taking
limits of windows of fixed positive normalized width. -/
theorem dune_transfer {R S : ℕ → ℕ} {F : ℝ → ℝ}
    (a : ∀ᶠ m in atTop, m ≤ R m ∧ m ≤ S m)
    (b : ∀ δ : ℝ, 0 < δ → Tendsto (fun m => duneBand m (R m) (S m) δ)
      atTop (𝓝 (F δ)))
    (d : Tendsto (fun δ => F δ/δ) (𝓝[>] 0) (𝓝 ρ)) :
    Tendsto (fun m : ℕ => √(m:ℝ)*dunePair m (R m) (S m)) atTop (𝓝 ρ) := by
  obtain ⟨C,c,e⟩ := dune_estimate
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
  filter_upwards [a,e,(Metric.tendsto_nhds.mp (b δ p)) (δ*(ε/4)) (by positivity),
    m₀.eventually (gt_mem_nhds (by positivity : 0 < δ*(ε/4)))] with m j g t w
  have k := g _ j.1 _ j.2 _ p.le
  rw [Real.dist_eq] at t ⊢
  apply lt_of_mul_lt_mul_left _ p.le
  rw [eq,mul_sub,abs_lt]
  rw [abs_lt] at t
  rw [abs_le] at k
  constructor <;> linarith only [l,t.1,t.2,x.1,x.2,k.1,k.2,w]

end CollatzConjecture.Ceiling.FiniteReturnAgreement

namespace CollatzConjecture.Ceiling.FiniteReturnAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

def DuneMatch (r s L x y : ℕ) :=
  DuneFar L (T^[s] y) ∧ T^[r] (x+1) = T^[s] y

def DuneMeet (r s L n x y : ℕ) := ∃ i < n, DuneMatch r (s+i) L x y

lemma dune_match (r s L x y : ℕ) {j : ℕ} (a : DuneMatch r (s+i) L x y)
    (b : DuneMatch r (s+j) L x y) (u : i ≤ j) (v : j < L) : i = j := by
  by_contra g
  have t : i < j := by omega
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_lt t
  have w : T^[k+1] (T^[s+i] y) = T^[s+j] y := by
    rw [← Function.iterate_add_apply,show k+1+(s+i)=s+j by omega]
  exact a.1 k (by omega) (w.trans (b.2.symm.trans a.2))

lemma dune_one (v : n ≤ L) (r s x y : ℕ) :
    (∑ i ∈ range n, shoalFlag (DuneMatch r (s+i) L x) y) =
      shoalFlag (DuneMeet r s L n x) y := by
  by_cases a : DuneMeet r s L n x y
  · rw [show shoalFlag (DuneMeet r s L n x) y = 1 by rw [shoalFlag,ite_eq_left a]]
    obtain ⟨i,u,h⟩ := a
    rw [sum_eq_single_of_mem i (mem_range.mpr u)]
    · rw [shoalFlag,ite_eq_left h]
    intro j g d
    have e : ¬ DuneMatch r (s+j) L x y := by
      intro b
      have l := mem_range.mp g
      rcases le_total j i with p|p
      · exact d (dune_match r s L x y b h p (by omega))
      exact d (dune_match r s L x y h b p (by omega)).symm
    rw [shoalFlag,ite_eq_right e]
  rw [show shoalFlag (DuneMeet r s L n x) y = 0 by rw [shoalFlag,ite_eq_right a]]
  refine sum_eq_zero fun j g => ?_
  have e : ¬ DuneMatch r (s+j) L x y := fun b => a ⟨j,mem_range.mp g,b⟩
  rw [shoalFlag,ite_eq_right e]

lemma dune_hit (N r s L y : ℕ) :
    duneAtom N r L (T^[s] y) =
    (∑ x ∈ range N, shoalFlag (DuneMatch r s L x) y)/N := by
  by_cases z : DuneFar L (T^[s] y)
  · rw [duneAtom,ite_eq_left z,shoalCount]
    congr 1
    exact sum_congr rfl fun x _ => by simp [shoalFlag,DuneMatch,z]
  simp [duneAtom,shoalFlag,DuneMatch,z]

end CollatzConjecture.Ceiling.FiniteReturnAgreement

namespace CollatzConjecture.Ceiling.FiniteReturnAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

/-- The probability convention of dunePair on an arbitrary pair event.
The coordinates are the actual (positive) starts. -/
noncomputable def duneArea (m : ℕ) (Q : ℕ → ℕ → Prop) :=
  ∑ y ∈ Ico (2^m) (3*2^m), ((∑ x ∈ range (2^m), shoalFlag (Q (x+1)) y)/
    ↑(2^m:ℕ))/(y:ℝ)

lemma dune_area (v : duneSlots m δ ≤ m) (r s : ℕ) :
    duneBand m r s δ = duneArea m (fun x y =>
       DuneFar m (T^[r] x) ∧ ∃ i < duneSlots m δ, T^[r] x = T^[s+i] y) := by
  simp only [duneBand,dune_pair,dune_hit,duneArea]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_div,← sum_div,sum_comm]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  rw [dune_one v]
  have e : DuneMeet r s m (duneSlots m δ) x y ↔
      DuneFar m (T^[r] (x+1)) ∧ ∃ i < duneSlots m δ, T^[r] (x+1) = T^[s+i] y := by
    constructor
    · rintro ⟨i,u,q,t⟩
      exact ⟨t.symm ▸ q,i,u,t⟩
    rintro ⟨q,i,u,t⟩
    exact ⟨i,u,t ▸ q,t⟩
  by_cases a : DuneMeet r s m (duneSlots m δ) x y
  · simp [shoalFlag,a,e.mp a]
  simp [shoalFlag,a,mt e.mpr a]

lemma dune_slots (δ : ℝ) (p : 0 ≤ δ) : ∀ᶠ m : ℕ in atTop, duneSlots m δ ≤ m := by
  have z : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [z.eventually (eventually_ge_atTop δ)] with m h
  have v := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (m:ℝ))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at v
  exact_mod_cast (show (duneSlots m δ:ℝ) ≤ m from
    (Nat.floor_le (by positivity : 0 ≤ δ*√(m:ℝ))).trans v)

end CollatzConjecture.Ceiling.FiniteReturnAgreement
