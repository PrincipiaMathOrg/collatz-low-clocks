import Collatz.Community.Ledger.ParityCommonDates
import Collatz.Community.Ledger.HarmonicClockLaw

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
# Gaussian first-hit clocks with the missing mass explicit

For Bradley n-2d3d3e03f3, Anton Shakov n-1fbb83c62a and
Jack Richardson n-a380d79ad8 / n-b80508297e.
Uses the actual Collatz map, the project's trit and density theorems
by jtsonis based on work of Lech Mazur, and the progression method
of Eric Hou n-a8a4989b01. Compare the inverse law in HarmonicClockLaw.

Fix a finite set S of positive odd targets. Take positive starts
through N with weight 1/N. Retain only those that ever visit S.
At first hit write t for the shortcut time, n for the number of
odd departures. Let u=log N, b=log 2, a=(log 3)/2, d=b-a.

* harbor_law. Uniform characteristic profile at every pair of
  frequencies tending to zero. The height can be arbitrarily
  large relative to the inverse frequencies.
* harbor_joint. The pair ((d*t-u)/a,(2*d*n-u)/b)*sqrt(d/u)
  has limiting characteristic function
  rho * exp(-(alpha+beta)^2/2). Here rho is the actual natural
  density of hits, which exists by harmonic_law.
* harbor_weak. Condition on successes when rho>0. Every linear
  combination with weights summing to one converges weakly to the
  standard Gaussian by Levy's theorem.
* harbor_fraction, harbor_home. The count through a fixed normal
  threshold divided by N tends to rho times the standard Gaussian
  CDF, in particular on first visits to 1.
* harbor_median, harbor_test_iff. The finite integer test 4^t <=
  N^2 * 3^t counts a fraction tending to rho/2. For S={1}, reaching
  one half up to arbitrarily small losses on unbounded sample sizes
  is equivalent to Collatz.

Proof by deterministic one-step progression erasure and a comparison
principle for two shifts of negative mean. Neither a stopping-time
hypothesis nor an independent-bit model is used. Determining rho
for S={1} remains open.
-/

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

/-- Left and right jumps of the natural cutoff in logarithmic units. -/
noncomputable def harborLeft := Real.log 2
noncomputable def harborRight := Real.log 3 - Real.log 2

lemma harbor_slopes : 0 < harborLeft ∧ 0 < harborRight ∧
    harborLeft - harborRight = 2*scale := by
  refine ⟨Real.log_pos (by norm_num),sub_pos.mpr
    (Real.log_lt_log (by norm_num) (by norm_num)),?_⟩
  rw [harborLeft,harborRight,brook_scale]
  ring

/-- A bounded subsolution with nonpositive boundary data cannot be
positive in the interior. No measurability or decay assumed. -/
theorem harbor_max (h : ∀ u ≥ L₀, d₀ u ≤ B)
    (base : ∀ u ≥ L₀, u ≤ L₀+harborLeft → d₀ u ≤ 0)
    (step : ∀ u ≥ L₀+harborLeft,
      d₀ u ≤ (d₀ (u-harborLeft)+d₀ (u+harborRight))/2) :
    ∀ u ≥ L₀, d₀ u ≤ 0 := by
  obtain ⟨j,k,l⟩ := harbor_slopes
  intro u hu
  by_contra! p
  let a := d₀ u/(u-L₀+1)
  have f : 0 < a := div_pos p (by linarith)
  have g : a*(u-L₀+1) = d₀ u := div_mul_cancel₀ _ (by linarith)
  let F (v : ℝ) := d₀ v-a*(v-L₀)
  let R := F '' Set.Ici L₀
  have b : BddAbove R := by
    refine ⟨B,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact (sub_le_self _ (mul_nonneg f.le (sub_nonneg.mpr hv))).trans (h v hv)
  have t (v : ℝ) (hv : L₀ ≤ v) : F v ≤ sSup R := le_csSup b ⟨v,hv,rfl⟩
  have q : a ≤ sSup R := le_trans (by unfold F;linarith only [g]) (t u hu)
  have r : sSup R ≤ max 0 (sSup R-a*scale) := by
    refine csSup_le ⟨F u, u, hu, rfl⟩ ?_
    rintro _ ⟨v,hv,rfl⟩
    change L₀ ≤ v at hv
    rcases le_total v (L₀+harborLeft) with m|m
    · exact le_max_of_le_left
        ((sub_le_self _ (mul_nonneg f.le (sub_nonneg.mpr hv))).trans (base v hv m))
    refine le_max_of_le_right ?_
    have s := t (v-harborLeft) (by linarith only [m])
    have w := t (v+harborRight) (by linarith only [hv,k])
    unfold F at s w ⊢
    linarith only [s,w,step v m,congrArg (fun z => a*z) l]
  exact (not_lt_of_ge r) (max_lt (f.trans_le q)
    (sub_lt_self _ (mul_pos f scale_pos)))

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

lemma harbor_tangent (u : 0 < X) (v : 0 < Y) (k : 0 ≤ β) :
    β/X + β*(X-Y)/X^2 ≤ β/Y := by
  field_simp
  nlinarith only [mul_nonneg k (sq_nonneg (X-Y))]

lemma harbor_curve (x y p : ℝ) :
    Real.exp (-(p*x)) + Real.exp (-(p*x)) * (p*(x-y)) ≤ Real.exp (-(p*y)) := by
  have f := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (p*(x-y)))
    (Real.exp_pos (-(p*x))).le
  rwa [← Real.exp_add,show -(p*x)+p*(x-y) = -(p*y) by ring,mul_add,mul_one,add_comm] at f

noncomputable def harborPrice (β ε α u : ℝ) :=
  β/u + ε*Real.exp (-(α*u))

lemma harbor_price (u : harborLeft < X) (k : 0 ≤ β) (e : 0 ≤ ε) (α : ℝ) :
    harborPrice β ε α X + β*scale/X^2 + ε*(α*scale)*Real.exp (-(α*X)) ≤
    (harborPrice β ε α (X-harborLeft)+harborPrice β ε α (X+harborRight))/2 := by
  obtain ⟨j,l,g⟩ := harbor_slopes
  have z := j.trans u
  have a := harbor_tangent z (sub_pos.mpr u) k
  have b := harbor_tangent z (add_pos z l) k
  have t := mul_le_mul_of_nonneg_left (harbor_curve X (X-harborLeft) α) e
  have w := mul_le_mul_of_nonneg_left (harbor_curve X (X+harborRight) α) e
  unfold harborPrice
  have i : β*(harborLeft-harborRight)/X^2 = β*(2*scale)/X^2 := by rw [g]
  have o : ε*Real.exp (-(α*X))*α*(harborLeft-harborRight) =
      ε*Real.exp (-(α*X))*α*(2*scale) := by rw [g]
  simp only [div_eq_mul_inv] at a b i ⊢
  linarith only [a,b,t,w,i,o]

lemma harbor_price_bounds (k : 0 ≤ β) (e : 0 ≤ ε) (p : 0 ≤ α)
    (l : 0 < L₀) (m : β/L₀ ≤ ε) (x : L₀ ≤ X) :
    0 ≤ harborPrice β ε α X ∧ harborPrice β ε α X ≤ 2*ε := by
  have z := l.trans_le x
  have a := (div_le_div_of_nonneg_left k l x).trans m
  have b := mul_le_of_le_one_right e (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg p z.le)))
  unfold harborPrice
  exact ⟨by positivity,by linarith only [a,b]⟩

/-- Stability at all starting heights, uniform even for arbitrarily slow
decay of the exponential. The two inhomogeneous costs are independent. -/
theorem harbor_wall (k : 0 ≤ β) (e : 0 ≤ ε) (p : 0 ≤ α)
    (l : 0 < L₀) (m : β/L₀ ≤ ε) (h : ∀ u ≥ L₀, d₀ u ≤ B)
    (base : ∀ u ≥ L₀, u ≤ L₀+harborLeft → d₀ u ≤ ε)
    (step : ∀ u ≥ L₀+harborLeft, d₀ u ≤
      (d₀ (u-harborLeft)+d₀ (u+harborRight))/2 +
      β*scale/u^2 + ε*(α*scale)*Real.exp (-(α*u))) :
    ∀ u ≥ L₀, d₀ u ≤ 3*ε := by
  let F (u : ℝ) := d₀ u + harborPrice β ε α u - 3*ε
  have z := fun {u : ℝ} (t : L₀ ≤ u) => harbor_price_bounds k e p l m t
  have j (u : ℝ) (t : L₀ ≤ u) : F u ≤ B := by
    unfold F
    linarith only [h u t,(z t).2,e]
  have a (u : ℝ) (t : L₀ ≤ u) (w : u ≤ L₀+harborLeft) : F u ≤ 0 := by
    unfold F
    linarith only [base u t w,(z t).2]
  have b (u : ℝ) (t : L₀+harborLeft ≤ u) :
      F u ≤ (F (u-harborLeft)+F (u+harborRight))/2 := by
    unfold F
    linarith only [step u t,harbor_price (show harborLeft < u by linarith only [l,t]) k e α]
  intro u t
  have s := harbor_max j a b u t
  unfold F at s
  linarith only [s,(z t).1]

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

/-- Quadratic attenuation in the centered clock. -/
noncomputable def harborRate (θ : ℝ) := θ^2/(2*scale)

lemma harbor_rate (θ : ℝ) :
    0 ≤ harborRate θ ∧ harborRate θ ≤ 4*θ^2 ∧ harborRate θ*scale = θ^2/2 := by
  have s := scale_pos
  unfold harborRate
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_,by field_simp⟩
  nlinarith only [mul_le_mul_of_nonneg_right creek_scale (sq_nonneg θ)]

lemma harbor_cubic (h : ‖Z₁‖ ≤ 1) :
    ‖Complex.exp Z₁-(1+Z₁+Z₁^2/2)‖ ≤ ‖Z₁‖^3 := by
  have f := Complex.exp_bound h (n:=3) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at f
  linarith only [f,pow_nonneg (norm_nonneg Z₁) 3]

lemma harbor_i (θ : ℝ) : ‖(θ:ℂ)*Complex.I‖ = |θ| := by
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

lemma harbor_taylor (v : |θ| ≤ 1/2) (m : |X| ≤ 4*θ^2) :
    ‖Complex.exp ((X:ℂ)+(θ:ℂ)*Complex.I)-
      (1+(X:ℂ)+(θ:ℂ)*Complex.I-(θ:ℂ)^2/2)‖ ≤ 25*|θ|^3 := by
  let z := (θ:ℂ)*Complex.I
  have a : ‖z‖ = |θ| := harbor_i _
  have t : ‖z‖ ≤ 1 := by rw [a];linarith
  have u : ‖(X:ℂ)‖ ≤ 4*|θ|^2 := by rw [sq_abs,Complex.norm_real,Real.norm_eq_abs];exact m
  have k : ‖(X:ℂ)‖ ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg _) v 2
    linarith
  have e : Complex.exp ((X:ℂ)+z)-
      (1+(X:ℂ)+z-(θ:ℂ)^2/2) =
      (Complex.exp (X:ℂ)-1-X)*Complex.exp z + X*(Complex.exp z-1) +
        (Complex.exp z-(1+z+z^2/2)) := by
    rw [Complex.exp_add,show z^2= - (θ:ℂ)^2 by
      unfold z;rw [mul_pow,Complex.I_sq];ring]
    ring
  rw [e]
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) (harbor_cubic t)).trans ?_)
  rw [norm_mul,show ‖Complex.exp z‖ = 1 from Complex.norm_exp_ofReal_mul_I θ,
    mul_one,norm_mul]
  have i := (Complex.norm_exp_sub_one_sub_id_le k).trans (pow_le_pow_left₀ (norm_nonneg _) u 2)
  have j := mul_le_mul u (Complex.norm_exp_sub_one_le t) (norm_nonneg _) (by positivity)
  refine (add_le_add_left (add_le_add i j) _).trans ?_
  rw [a]
  nlinarith only [mul_le_mul_of_nonneg_right v (show 0 ≤ |θ|^3 by positivity),
    show 0 ≤ |θ|^3 by positivity]

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

noncomputable def harborPhase (u : ℝ) : ℂ := Complex.exp (u * Complex.I)
noncomputable def harborWave (ξ θ u : ℝ) : ℂ :=
  Complex.exp ((ξ:ℂ)*u*Complex.I - harborRate θ * (u:ℂ))

lemma harbor_norm (u : ℝ) : ‖harborPhase u‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma harbor_add (u v : ℝ) : harborPhase (u+v) = harborPhase u * harborPhase v := by
  rw [harborPhase,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

lemma harbor_wave (ξ θ u : ℝ) :
    ‖harborWave ξ θ u‖ = Real.exp (-(harborRate θ*u)) := by
  simp [harborWave,Complex.norm_exp]

noncomputable def harborMix (ξ θ : ℝ) (x y : ℂ) : ℂ :=
  (harborPhase (harborLeft*ξ-θ)*x + harborPhase (-harborRight*ξ+θ)*y)/2

lemma harbor_lipschitz (ξ θ : ℝ) (x y z w : ℂ) :
    ‖harborMix ξ θ x y - harborMix ξ θ z w‖ ≤ (‖x-z‖+‖y-w‖)/2 := by
  have e : harborMix ξ θ x y - harborMix ξ θ z w = harborMix ξ θ (x-z) (y-w) := by
    unfold harborMix
    ring
  rw [e,harborMix,norm_div,Complex.norm_ofNat]
  refine div_le_div_of_nonneg_right ((norm_add_le ..).trans ?_) (by norm_num)
  rw [norm_mul,norm_mul,harbor_norm,harbor_norm,one_mul,one_mul]

/-- The factor left by substituting the proposed profile into the
averaging equation. The frequency in the direction of drift disappears. -/
noncomputable def harborFactor (θ : ℝ) :=
  (Complex.exp (↑(harborRate θ*harborLeft) + (↑(-θ):ℂ)*Complex.I) +
    Complex.exp (↑(harborRate θ*(-harborRight)) + (θ:ℂ)*Complex.I))/2

lemma harbor_rescale (ξ θ u v : ℝ) :
    harborPhase (v*ξ+θ) * harborWave ξ θ (u-v) =
    harborWave ξ θ u * Complex.exp (↑(harborRate θ*v)+(θ:ℂ)*Complex.I) := by
  unfold harborPhase harborWave
  rw [← Complex.exp_add,← Complex.exp_add]
  push_cast
  ring_nf

lemma harbor_factor (ξ θ u : ℝ) (a : ℂ) :
    harborMix ξ θ (a * harborWave ξ θ (u-harborLeft)) (a * harborWave ξ θ (u+harborRight)) =
    a * harborWave ξ θ u * harborFactor θ := by
  have f : harborPhase (harborLeft*ξ-θ)*harborWave ξ θ (u-harborLeft) =
      harborWave ξ θ u * Complex.exp (↑(harborRate θ*harborLeft)+(↑(-θ):ℂ)*Complex.I) := by
    unfold harborPhase harborWave
    rw [← Complex.exp_add,← Complex.exp_add]
    push_cast
    ring_nf
  have g := harbor_rescale ξ θ u (-harborRight)
  rw [sub_neg_eq_add] at g
  rw [harborMix,mul_left_comm _ a, mul_left_comm (harborPhase (-harborRight*ξ+θ)) a,
    f,g,harborFactor]
  ring

lemma harbor_small (θ : ℝ) (v : |θ| ≤ 1/2) : ‖harborFactor θ - 1‖ ≤ 25*|θ|^3 := by
  obtain ⟨j,k,l⟩ := harbor_slopes
  obtain ⟨i,h,g⟩ := harbor_rate θ
  have h₁ : harborLeft ≤ 1 := by unfold harborLeft;linarith only [Real.log_two_lt_d9]
  have h₂ : harborRight ≤ 1 := by linarith only [h₁,l,scale_pos]
  have a := harbor_taylor (θ:=-θ) (X:=harborRate θ*harborLeft) (by rwa [abs_neg]) (by
    rw [abs_of_nonneg (mul_nonneg i j.le),neg_sq]
    exact (mul_le_of_le_one_right i h₁).trans h)
  have b := harbor_taylor (θ:=θ) (X:=harborRate θ*(-harborRight)) v (by
    rw [abs_mul,abs_neg,abs_of_nonneg i,abs_of_pos k]
    exact (mul_le_of_le_one_right i h₂).trans h)
  rw [abs_neg] at a
  have z := (norm_add_le ..).trans (add_le_add a b)
  have w : (harborRate θ:ℂ)*(harborLeft-harborRight:ℝ) = (θ:ℂ)^2 := by
    exact_mod_cast (show harborRate θ * (harborLeft - harborRight) = θ^2 by
      rw [l];linarith only [g])
  push_cast at w z
  have u : ‖2*(harborFactor θ-1)‖ ≤ 25*|θ|^3 + 25*|θ|^3 := by
    refine le_trans (le_of_eq ?_) z
    congr 1
    unfold harborFactor
    push_cast
    linear_combination w
  rw [norm_mul,Complex.norm_ofNat] at u
  linarith only [u]

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

variable {F₅ : ℝ → ℝ → ℕ → ℂ} {A₀ : ℝ → ℂ}

noncomputable def harborError (A : ℝ → ℂ) (z : ℂ) (ξ θ u : ℝ) :=
  ‖A u - z * harborWave ξ θ u‖

lemma harbor_wave_le (ξ θ : ℝ) (u : 0 ≤ X) : ‖harborWave ξ θ X‖ ≤ 1 := by
  rw [harbor_wave]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (harbor_rate θ).1 u))

lemma harbor_approx (v : |θ| ≤ 1/2) (d : 50*|θ| ≤ ε) (u ξ : ℝ) (h : ‖Z₁‖ ≤ 1) :
    ‖harborMix ξ θ (Z₁*harborWave ξ θ (u-harborLeft)) (Z₁*harborWave ξ θ (u+harborRight)) -
      Z₁*harborWave ξ θ u‖ ≤ ε*(harborRate θ*scale)*Real.exp (-(harborRate θ*u)) := by
  have g : ‖harborFactor θ - 1‖ ≤ ε*(harborRate θ*scale) := by
    refine (harbor_small θ v).trans ?_
    rw [(harbor_rate θ).2.2,← sq_abs]
    linarith only [mul_le_mul_of_nonneg_right d (sq_nonneg |θ|)]
  rw [harbor_factor,← mul_sub_one,norm_mul,norm_mul,harbor_wave,mul_comm (ε*_)]
  exact mul_le_mul (mul_le_of_le_one_left (Real.exp_pos _).le h) g
    (norm_nonneg _) (Real.exp_pos _).le

lemma harbor_error (v : |θ| ≤ 1/2) (d : 50*|θ| ≤ ε) (h : ‖Z₁‖ ≤ 1)
    (a : ‖A₀ X - harborMix ξ θ (A₀ (X-harborLeft)) (A₀ (X+harborRight))‖ ≤ β*scale/X^2) :
    harborError A₀ Z₁ ξ θ X ≤
      (harborError A₀ Z₁ ξ θ (X-harborLeft)+harborError A₀ Z₁ ξ θ (X+harborRight))/2 +
      β*scale/X^2 + ε*(harborRate θ*scale)*Real.exp (-(harborRate θ*X)) := by
  unfold harborError
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (harborMix ξ θ (Z₁*harborWave ξ θ (X-harborLeft))
      (Z₁*harborWave ξ θ (X+harborRight))) _).trans (add_le_add ?_ (harbor_approx v d _ _ h))
  rw [add_comm _ (β*scale/X^2)]
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (harborMix ξ θ (A₀ (X-harborLeft)) (A₀ (X+harborRight))) _).trans
    (add_le_add a (harbor_lipschitz ..))

theorem harbor_stable (e : 0 ≤ ε) (v : |θ| ≤ 1/2) (d : 50*|θ| ≤ ε)
    (h : ‖Z₁‖ ≤ 1) (k : 0 ≤ β) (l : 0 < L₀) (m : β/L₀ ≤ ε)
    (a : ∀ u ≥ L₀, ‖A₀ u‖ ≤ 1)
    (base : ∀ u ≥ L₀, u ≤ L₀+harborLeft → harborError A₀ Z₁ ξ θ u ≤ ε)
    (step : ∀ u ≥ L₀+harborLeft, ‖A₀ u - harborMix ξ θ
      (A₀ (u-harborLeft)) (A₀ (u+harborRight))‖ ≤ β*scale/u^2) :
    ∀ u ≥ L₀, harborError A₀ Z₁ ξ θ u ≤ 3*ε := by
  refine harbor_wall k e (harbor_rate θ).1 l m (B:=2) ?_ base
    (fun u z => harbor_error v d h (step u z))
  intro u z
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul]
  have i := mul_le_of_le_one_left (norm_nonneg (harborWave ξ θ u)) h
  linarith only [i,a u z,harbor_wave_le ξ θ (l.le.trans z)]

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

lemma harbor_mask (hf : ∀ x, |f x| ≤ 1) (N : ℕ) :
    |∑ x ∈ range N, elmMask 3 2 x*f x| ≤ (N:ℝ) := by
  simpa using elm_round (by decide : 0 < 3) 2 hf (Nat.zero_le N)

lemma harbor_erase (h : CedarEstimate 6 D C) (m : 0 < t) (v : D ≤ t)
    (w : 16^t ≤ N) (f₀ : ∀ x, |f x| ≤ 1) (f₁ : CedarRead t f) :
    |(∑ x ∈ range N, f (3*x+2)) - (∑ x ∈ range (3*N), f x)/3| ≤
      2*16^t + elmRate 6 C t * N := by
  obtain ⟨g,g₀,g₁⟩ := f₁ t le_rfl
  have b : 16^t ≤ 3*N := by omega
  have a := h t 1 2 (3*N) m (by omega) (by decide) b g g₀
  let G (j : ℕ) (u : ℕ → ℝ) := ∑ x ∈ range j, elmMask 3 2 x * u x
  have p : |G (3*N) (elmRead t g)| ≤ elmRate 6 C t * N := by
    norm_num only [pow_one,Nat.cast_mul,Nat.cast_ofNat] at a
    unfold G
    linarith only [a]
  have i : |G (16^t) f| ≤ (16:ℝ)^t := by simpa [G] using harbor_mask f₀ (16^t)
  have j : |G (16^t) (elmRead t g)| ≤ (16:ℝ)^t := by
    simpa [G] using harbor_mask (f:=elmRead t g) (fun _ => g₀ ..) (16^t)
  have e : G (3*N) f - G (16^t) f = G (3*N) (elmRead t g) - G (16^t) (elmRead t g) := by
    unfold G
    rw [← sum_Ico_eq_sub _ b,← sum_Ico_eq_sub _ b]
    exact sum_congr rfl fun x u => by rw [g₁ x (mem_Ico.mp u).1]
  have r : G (3*N) f = (∑ x ∈ range N, f (3*x+2)) - (∑ x ∈ range (3*N), f x)/3 := by
    simpa [G] using elm_group (by decide : 2 < 3) N f
  rw [← r, abs_le]
  rw [abs_le] at p i j
  constructor <;> linarith only [p.1,p.2,i.1,i.2,j.1,j.2,e]

def HarborRead (t : ℕ) (F : ℕ → ℂ) :=
  CedarRead t (fun x => (F x).re) ∧ CedarRead t (fun x => (F x).im)

theorem harbor_trit (h : CedarEstimate 6 D C) (m : 0 < t) (v : D ≤ t)
    (w : 16^t ≤ N) (f₀ : ∀ x, ‖F₀ x‖ ≤ 1) (f₁ : HarborRead t F₀) :
    ‖(∑ x ∈ range N, F₀ (3*x+2)) - (∑ x ∈ range (3*N), F₀ x)/3‖ ≤
      2*(2*16^t + elmRate 6 C t * N) := by
  have a := harbor_erase h m v w (fun x => (Complex.abs_re_le_norm _).trans (f₀ x)) f₁.1
  have b := harbor_erase h m v w (fun x => (Complex.abs_im_le_norm _).trans (f₀ x)) f₁.2
  have r (s : Finset ℕ) (g : ℕ → ℂ) : (∑ x ∈ s, g x).re = ∑ x ∈ s, (g x).re :=
    map_sum Complex.reAddGroupHom _ _
  have i (s : Finset ℕ) (g : ℕ → ℂ) : (∑ x ∈ s, g x).im = ∑ x ∈ s, (g x).im :=
    map_sum Complex.imAddGroupHom _ _
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,show (3:ℂ)=↑(3:ℝ) by norm_num,
    Complex.div_ofReal_re,Complex.div_ofReal_im,r,r,i,i,two_mul]
  exact add_le_add a b

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

/-- Choose the erasure depth from the cutoff. The small portion
below 16^t can then be paid for outright, even with a quadratic loss. -/
lemma harbor_depth (m : 0 < t) (v : 256^t ≤ N) (w : N < 256^(t+1))
    (p : 0 ≤ X) (q : Real.exp X/2 < (N:ℝ)+1) :
    (t:ℝ)^2*16^t ≤ N ∧ (t:ℝ)^2 ≤ N ∧ X^2 ≤ 576*(t:ℝ)^2 := by
  have a : (t:ℝ)^2 * 16^t ≤ N := by
    refine (mul_le_mul_of_nonneg_right (brook_sq t) (by positivity : 0 ≤ (16:ℝ)^t)).trans ?_
    rw [← mul_pow, show (16:ℝ)*16=256 by norm_num]
    exact_mod_cast v
  have b : (N:ℝ)+1 ≤ 256^(t+1) := by exact_mod_cast w
  have i : Real.exp X ≤ 256^(t+2) := by
    rw [pow_succ]
    linarith only [q,b,show 0 ≤ (N:ℝ) from Nat.cast_nonneg _]
  have z : Real.log 256 ≤ 8 := by
    rw [show (256:ℝ)=2^8 by norm_num,Real.log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9]
  have g := Real.log_le_log (Real.exp_pos _) i
  rw [Real.log_exp,Real.log_pow] at g
  push_cast at g
  have y : X ≤ 24*t := by
    have e : (1:ℝ) ≤ t := by exact_mod_cast m
    linarith only [g,e,mul_le_mul_of_nonneg_left z (show 0 ≤ (t:ℝ)+2 by positivity)]
  exact ⟨a,(le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by norm_num))).trans a,
    (pow_le_pow_left₀ p y 2).trans_eq (by ring)⟩

noncomputable def harborPriceAt (R t N : ℕ) (C : ℝ) :=
  2*R + 4 + 2*(2*16^t + elmRate 6 C t * N)

lemma harbor_pay (m : 0 < t) (v : 256^t ≤ N) (w : N < 256^(t+1))
    (p : 0 ≤ X) (q : Real.exp X/2 < (N:ℝ)+1) (r : (N:ℝ) ≤ Real.exp X)
    (b : 0 ≤ B) (hc : 0 ≤ C) (h : (t:ℝ)^2*elmRate 6 C t ≤ B) (R : ℕ) :
    X^2 * harborPriceAt R t N C ≤ 576*(2*R+8+2*B)*Real.exp X := by
  obtain ⟨a,e,z⟩ := harbor_depth m v w p q
  have j := elm_nn 6 hc t
  refine (mul_le_mul_of_nonneg_right z (show 0 ≤ harborPriceAt R t N C by
    unfold harborPriceAt;positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left r
    (show 0 ≤ 576*(2*(R:ℝ)+8+2*B) by positivity))
  unfold harborPriceAt
  linarith only [a,mul_le_mul_of_nonneg_left e
    (show 0 ≤ 2*(R:ℝ)+4 by positivity),
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) N)]

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

/-- The two branches may have arbitrary phases. The odd branch can
have any exceptions among the first R indices. -/
def HarborStep (F : ℕ → ℂ) (R : ℕ) (z w : ℂ) :=
  (∀ x, F (2*x) = z * F x) ∧ (∀ x ≥ R, F (2*x+1) = w * F (3*x+2))

lemma harbor_round (h : ∀ x, ‖F₀ x‖ ≤ 1) (u : M ≤ N) (v : N ≤ M+K) :
    ‖(∑ x ∈ range N, F₀ x) - ∑ x ∈ range M, F₀ x‖ ≤ (K:ℝ) := by
  rw [← sum_Ico_eq_sub _ u]
  refine (norm_sum_le ..).trans ((sum_le_sum
    (fun x _ => h x)).trans ?_)
  simp
  omega

lemma harbor_pair (f₀ : ∀ x, ‖F₀ x‖ ≤ 1) (e : ‖Z₂‖ = 1)
    (a : HarborStep F₀ R Z₁ Z₂) (N : ℕ) :
    ‖(∑ x ∈ range (2*N), F₀ x) -
       (Z₁*(∑ x ∈ range N, F₀ x)+Z₂*(∑ x ∈ range N, F₀ (3*x+2)))‖ ≤ 2*R := by
  let G (x : ℕ) := F₀ (2*x+1) - Z₂ * F₀ (3*x+2)
  have f (j : ℕ) : (∑ x ∈ range (2*j), F₀ x) -
      (Z₁*(∑ x ∈ range j, F₀ x)+Z₂*(∑ x ∈ range j, F₀ (3*x+2))) =
      ∑ x ∈ range j, G x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
        sum_range_succ,← ih,a.1]
      unfold G
      ring
  rw [f]
  have t : ∑ x ∈ range N, G x = ∑ x ∈ range (min R N), G x := by
    symm
    refine sum_subset (range_mono (min_le_right ..)) ?_
    intro x u v
    rw [mem_range] at u v
    exact sub_eq_zero.mpr (a.2 _ (by omega))
  rw [t]
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => (2:ℝ)) (fun x _ => ?_)).trans ?_)
  · refine (norm_sub_le ..).trans ?_
    rw [norm_mul,e,one_mul]
    linarith only [f₀ (2*x+1),f₀ (3*x+2)]
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left ..)) (by norm_num)

lemma harbor_split (h : CedarEstimate 6 D C) (m : 0 < t) (v : D ≤ t)
    (w : 16^t ≤ N) (f₀ : ∀ x, ‖F₀ x‖ ≤ 1) (f₁ : HarborRead t F₀)
    (e : ‖Z₂‖ = 1) (a : HarborStep F₀ R Z₁ Z₂)
    (l : 2*N ≤ H) (u : H ≤ 2*N+2) (i : 3*N ≤ L) (j : L ≤ 3*N+3) :
    ‖(∑ x ∈ range H, F₀ x) -
       (Z₁*(∑ x ∈ range N, F₀ x)+Z₂*((∑ x ∈ range L, F₀ x)/3))‖ ≤
      harborPriceAt R t N C := by
  have b := harbor_round f₀ l u
  have c := harbor_pair f₀ e a N
  have d := harbor_trit h m v w f₀ f₁
  have s := harbor_round f₀ i j
  have g : ‖(∑ x ∈ range N, F₀ (3*x+2)) - (∑ x ∈ range L, F₀ x)/3‖ ≤
      2*(2*16^t+elmRate 6 C t * N) + 1 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _
      ((∑ x ∈ range (3*N), F₀ x)/3) _).trans (add_le_add d ?_)
    rw [norm_sub_rev,← sub_div,norm_div,Complex.norm_ofNat,div_le_one (by norm_num)]
    exact_mod_cast s
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ x ∈ range (2*N), F₀ x) _).trans ?_
  have z := norm_sub_le_norm_sub_add_norm_sub (∑ x ∈ range (2*N), F₀ x)
    (Z₁*(∑ x ∈ range N, F₀ x)+Z₂*(∑ x ∈ range N, F₀ (3*x+2)))
    (Z₁*(∑ x ∈ range N, F₀ x)+Z₂*((∑ x ∈ range L, F₀ x)/3))
  rw [add_sub_add_left_eq_sub,← mul_sub,norm_mul,e,one_mul] at z
  unfold harborPriceAt
  push_cast at b
  linarith only [b,c,z,g]

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

/-- Real height and a continuous normalizer, with a discrete numerator. -/
noncomputable def harborAverage (F : ℕ → ℂ) (u : ℝ) :=
  (∑ x ∈ range ⌊Real.exp u⌋₊, F x) / (Real.exp u:ℂ)

lemma harbor_unit (h : ∀ x, ‖F₀ x‖ ≤ 1) (u : ℝ) :
    ‖harborAverage F₀ u‖ ≤ 1 := by
  rw [harborAverage,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    div_le_one (Real.exp_pos _)]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun x _ => h x)).trans ?_)
  simpa using Nat.floor_le (Real.exp_pos u).le

lemma harbor_floor (x : ℝ) (n : ℕ) :
    n*⌊Real.exp x/2⌋₊ ≤ ⌊(n:ℝ)*(Real.exp x/2)⌋₊ ∧
    ⌊(n:ℝ)*(Real.exp x/2)⌋₊ ≤ n*⌊Real.exp x/2⌋₊+n := by
  have t := Real.exp_pos x
  have j := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ Real.exp x/2))
    (Nat.cast_nonneg (α:=ℝ) n)
  have k := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (Real.exp x/2)).le
    (Nat.cast_nonneg (α:=ℝ) n)
  refine ⟨Nat.le_floor (by push_cast;exact j),?_⟩
  have g := (Nat.floor_le (show 0 ≤ (n:ℝ)*(Real.exp x/2) by positivity)).trans k
  rw [mul_add,mul_one] at g
  exact_mod_cast g

lemma harbor_shift (u : ℝ) :
    Real.exp (u-harborLeft) = Real.exp u/2 ∧
    Real.exp (u+harborRight) = 3*(Real.exp u/2) := by
  rw [harborLeft,harborRight,Real.exp_sub,Real.exp_add,Real.exp_sub,
    Real.exp_log (by norm_num),Real.exp_log (by norm_num)]
  exact ⟨rfl,by ring⟩

lemma harbor_exact (F : ℕ → ℂ) (ξ θ u : ℝ) :
    (Real.exp u:ℂ)*(harborAverage F u - harborMix ξ θ
      (harborAverage F (u-harborLeft)) (harborAverage F (u+harborRight))) =
    (∑ x ∈ range ⌊Real.exp u⌋₊, F x) -
       (harborPhase (harborLeft*ξ-θ)*(∑ x ∈ range ⌊Real.exp u/2⌋₊, F x)+
        harborPhase (-harborRight*ξ+θ)*((∑ x ∈ range ⌊3*(Real.exp u/2)⌋₊, F x)/3)) := by
  have g : (Real.exp u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  simp only [harborAverage,harborMix,(harbor_shift u).1,(harbor_shift u).2,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_mul]
  field_simp

def HarborRule (R t : ℕ) (u B : ℝ) :=
  ∀ (F : ℕ → ℂ) (ξ θ : ℝ), (∀ x, ‖F x‖ ≤ 1) → HarborRead t F →
    HarborStep F R (harborPhase (harborLeft*ξ-θ)) (harborPhase (-harborRight*ξ+θ)) →
    ‖harborAverage F u - harborMix ξ θ
      (harborAverage F (u-harborLeft)) (harborAverage F (u+harborRight))‖ ≤ B*scale/u^2

theorem harbor_rule (R T₀ : ℕ) : ∃ B, 0 ≤ B ∧ ∀ᶠ u in atTop, HarborRule R T₀ u B := by
  obtain ⟨D,C,d,hc,h⟩ := cedar_estimate 6
  obtain ⟨K,k,b⟩ := brook_cost hc.le
  let J (u : ℝ) := ⌊Real.exp u/2⌋₊
  let M := 576*(2*(R:ℝ)+8+2*K)
  have l := scale_pos
  refine ⟨M/scale,by unfold M;positivity,?_⟩
  have q : Tendsto J atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0:ℝ)<2))
  filter_upwards [eventually_gt_atTop 0,q.eventually (eventually_ge_atTop (256^(D+T₀)))]
    with u p r
  let n := J u
  let t := Nat.log 256 n
  have i : D+T₀ ≤ t := Nat.le_log_of_pow_le (by decide) r
  have m : 0 < t := by omega
  have j : 0 < n := lt_of_lt_of_le (by positivity) r
  have v : 256^t ≤ n := Nat.pow_log_le_self _ j.ne'
  have w : n < 256^(t+1) := Nat.lt_pow_succ_log_self (by decide) _
  have g := Real.exp_pos u
  have x : (n:ℝ) ≤ Real.exp u := (Nat.floor_le
    (show 0 ≤ Real.exp u/2 by positivity)).trans (by linarith only [g])
  have y := harbor_pay m v w p.le (Nat.lt_floor_add_one _) x k hc.le (b t) R
  intro F ξ θ a z e
  have h₁ := harbor_floor u 2
  norm_num only [Nat.cast_ofNat,show 2*(Real.exp u/2) = Real.exp u by ring] at h₁
  have h₂ := harbor_floor u 3
  norm_num only [Nat.cast_ofNat] at h₂
  have f : HarborRead t F := ⟨fun _ j => z.1 _ (by omega),fun _ j => z.2 _ (by omega)⟩
  have s := harbor_split h m (by omega) ((Nat.pow_le_pow_left (by decide : 16 ≤ 256) _).trans v)
    a f (harbor_norm _) e h₁.1 h₁.2 h₂.1 h₂.2
  rw [← harbor_exact, norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos g] at s
  rw [div_mul_cancel₀ _ l.ne',le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ g
  calc
    _ = u^2 * (Real.exp u * ‖harborAverage F u - harborMix ξ θ
      (harborAverage F (u-harborLeft)) (harborAverage F (u+harborRight))‖) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left s (sq_nonneg _)).trans (y.trans_eq (mul_comm M _))

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

/-- The two coordinates of a stopped shortcut trajectory.  One is the
logarithm of the inverse slope, the other the excess of odd steps. -/
noncomputable def harborAngle (ξ θ : ℝ) (t n : ℕ) : ℝ :=
  (harborLeft*t - Real.log 3*n)*ξ + (2*(n:ℝ)-t)*θ

/-- Only actual first hits contribute. A miss always has weight zero. -/
noncomputable def harborMark (S : Finset ℕ) (ξ θ : ℝ) (x : ℕ) : ℂ :=
  if AshReach S x then harborPhase (harborAngle ξ θ (cedarTime S x) (ashDepth S x)) else 0

lemma harbor_bound (S : Finset ℕ) (ξ θ : ℝ) (x : ℕ) :
    ‖harborMark S ξ θ x‖ ≤ 1 := by
  rw [harborMark]
  split <;> simp [harbor_norm]

lemma harbor_read (s : AshSet S) (v : S ⊆ range (2^t)) (ξ θ : ℝ)
    (φ : ℂ → ℝ) (p : ∀ z, |φ z| ≤ ‖z‖) :
    CedarRead t (fun x => φ (harborMark S ξ θ x)) := by
  intro l e
  let g (j x : ℕ) := φ (if AshReach S x then harborPhase
    (harborAngle ξ θ (l+cedarTime S x) (j+ashDepth S x)) else 0)
  refine ⟨g,fun i x => (p _).trans ?_,fun x u => ?_⟩
  · split <;> simp [harbor_norm]
  have w : 2^l * 2^t ≤ x := by
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) e)) ?_
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left (by decide) _).trans u
  let f (n : ℕ) := (n:ℝ)+1
  have a := elm_clock s v w f
  rw [elmTake,elmTake,zero_add] at a
  simp only [elmRead,g,harborMark]
  by_cases z : AshReach S x
  · obtain ⟨h,i⟩ := cedar_clock v w z
    change AshReach S (shortcutStep^[l] x) at h
    rw [ite_eq_left z,ite_eq_left h] at a
    have j : ashDepth S x = shortcutOddCount l x + ashDepth S (shortcutStep^[l] x) :=
      Nat.cast_injective (R:=ℝ) (add_right_cancel a)
    rw [ite_eq_left z,ite_eq_left h,i,j]
    rfl
  have h : ¬AshReach S (shortcutStep^[l] x) := by
    intro h
    rw [ite_eq_right z,ite_eq_left h] at a
    unfold f at a
    exact (ne_of_gt (by positivity)) a.symm
  rw [ite_eq_right z,ite_eq_right h]

lemma harbor_access (s : AshSet S) (v : S ⊆ range (2^t)) (ξ θ : ℝ) :
    HarborRead t (harborMark S ξ θ) :=
  ⟨harbor_read s v ξ θ _ Complex.abs_re_le_norm,harbor_read s v ξ θ _ Complex.abs_im_le_norm⟩

lemma harbor_move (s : AshSet S) (v : x ∉ S) (ξ θ : ℝ) :
    harborMark S ξ θ x = harborPhase (harborAngle ξ θ 1 (x%2))*harborMark S ξ θ (T x) := by
  unfold harborMark
  by_cases z : AshReach S (T x)
  · have h := (ash_reach_step v).mp z
    rw [ite_eq_left z,ite_eq_left h,elm_date s v z,cedar_step v h,← harbor_add]
    congr 1
    unfold harborAngle
    push_cast
    ring
  rw [ite_eq_right z,ite_eq_right (mt (ash_reach_step v).mpr z),mul_zero]

lemma harbor_continuous (S : Finset ℕ) (x : ℕ) :
    Continuous (fun z : ℝ × ℝ => harborMark S z.1 z.2 x) := by
  by_cases h : AshReach S x
  · simp only [harborMark,ite_eq_left h,harborPhase,harborAngle]
    fun_prop
  simp only [harborMark,ite_eq_right h]
  exact continuous_const

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

variable {F₅ : ℝ → ℝ → ℕ → ℂ} {A₀ : ℝ → ℂ}

lemma harbor_even (s : AshSet S) (x : ℕ) : 2*x ∉ S :=
  fun p => Nat.not_odd_iff_even.mpr (show Even (2*x) from ⟨x,two_mul _⟩) (s _ p)

lemma harbor_step (s : AshSet S) (v : S ⊆ range R) (ξ θ : ℝ) :
    HarborStep (harborMark S ξ θ) R (harborPhase (harborLeft*ξ-θ))
      (harborPhase (-harborRight*ξ+θ)) := by
  constructor
  · intro x
    rw [harbor_move s (harbor_even s x),T_even,Nat.mul_mod_right,
      show harborAngle ξ θ 1 0 = harborLeft*ξ-θ by simp [harborAngle];ring]
  intro x l
  have t : T (2*x+1) = 3*x+2 := by have := T_odd (odd_two_mul_add_one x);omega
  have g : 2*x+1 ∉ S := fun p => by have := mem_range.mp (v p);omega
  rw [harbor_move s g,t,show (2*x+1)%2=1 by omega,
    show harborAngle ξ θ 1 1 = -harborRight*ξ+θ by
      unfold harborAngle harborRight harborLeft;push_cast;ring]

lemma harbor_mean (s : AshSet S) (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) :
    Tendsto (Av (fun x => flag (AshReach S x))) atTop (𝓝 ρ) := by
  obtain ⟨R,t⟩ := exists_nat_subset_range S
  exact flag_mean (fun x => by rw [← ash_reach_step (harbor_even s x),T_even])
    (R:=R) (fun x h => ash_reach_step (fun u => (not_lt.mpr h.le) (mem_range.mp (t u)))) a

lemma harbor_zero (s : AshSet S) (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) :
    Tendsto (harborAverage (harborMark S 0 0)) atTop (𝓝 (ρ:ℂ)) := by
  have f := (harbor_mean s a).comp (tendsto_nat_floor_atTop.comp Real.tendsto_exp_atTop)
  have g := f.mul (tendsto_nat_floor_div_atTop.comp Real.tendsto_exp_atTop)
  rw [mul_one] at g
  refine ((Complex.continuous_ofReal.tendsto _).comp g).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x w
  have h : 0 < (⌊Real.exp x⌋₊:ℝ) := by
    exact_mod_cast Nat.floor_pos.mpr (Real.one_le_exp_iff.mpr w)
  have m (i : ℕ) : harborMark S 0 0 i = ↑(flag (AshReach S i)) := by
    by_cases q : AshReach S i <;> simp [harborMark,harborAngle,harborPhase,flag,q]
  simp only [Function.comp_apply,Av,harborAverage,m,← Complex.ofReal_sum,← Complex.ofReal_div]
  congr 1
  field_simp

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

variable {F₅ : ℝ → ℝ → ℕ → ℂ} {A₀ : ℝ → ℂ}

/-- Only the finitely many starts below the upper end of the fixed
boundary interval are used here. -/
lemma harbor_finite (g : ∀ x, Continuous (fun z : ℝ × ℝ => F₅ z.1 z.2 x)) (Y : ℝ)
    (e : 0 < ε) : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ u : ℝ, 0 ≤ u → u ≤ Y →
      ‖harborAverage (F₅ z.1 z.2) u - harborAverage (F₅ 0 0) u‖ ≤ ε := by
  let G (z : ℝ × ℝ) (x : ℕ) := ‖F₅ z.1 z.2 x - F₅ 0 0 x‖
  let H (z : ℝ × ℝ) := ∑ x ∈ range ⌊Real.exp Y⌋₊, G z x
  have b : Continuous H := continuous_finsetSum _ (fun x _ => ((g x).sub continuous_const).norm)
  have f : H 0 = 0 := by simp [H,G]
  filter_upwards [(b.tendsto 0).eventually (gt_mem_nhds (f.trans_lt e))] with z h
  intro u v w
  rw [harborAverage,harborAverage,← sub_div,← sum_sub_distrib,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine (div_le_self (norm_nonneg _) (Real.one_le_exp_iff.mpr v)).trans
    ((norm_sum_le ..).trans ?_)
  exact le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.floor_mono (Real.exp_le_exp.mpr w))) (fun _ _ _ => norm_nonneg _))
    (show H z < ε from h).le

lemma harbor_flat (Y : ℝ) (e : 0 < ε) : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ u : ℝ, 0 ≤ u → u ≤ Y →
    ‖harborWave z.1 z.2 u - 1‖ ≤ ε := by
  let f (z : ℝ × ℝ) := (|z.1|+harborRate z.2)*Y
  have g : Continuous f := by unfold f harborRate;fun_prop
  have b : f 0 < min 1 (ε/2) := by simp [f,harborRate];positivity
  filter_upwards [(g.tendsto 0).eventually (gt_mem_nhds b)] with z h
  obtain ⟨i,j⟩ := lt_min_iff.mp (show f z < min 1 (ε/2) from h)
  intro u v w
  have a : ‖(z.1:ℂ)*u*Complex.I - harborRate z.2*(u:ℂ)‖ ≤ f z := by
    refine (norm_sub_le ..).trans ?_
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg v,abs_of_nonneg (harbor_rate z.2).1]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left w (add_nonneg (abs_nonneg _) (harbor_rate _).1)
  exact (Complex.norm_exp_sub_one_le (a.trans i.le)).trans
    (by linarith only [a,j])

lemma harbor_start (g : ∀ x, Continuous (fun z : ℝ × ℝ => F₅ z.1 z.2 x))
    (l : 0 < L₀) (e : 0 < ε) (h : ‖Z₁‖ ≤ 1)
    (b : ∀ u ≥ L₀, ‖harborAverage (F₅ 0 0) u-Z₁‖ ≤ ε/3) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ u ≥ L₀, u ≤ L₀+harborLeft →
      harborError (harborAverage (F₅ z.1 z.2)) Z₁ z.1 z.2 u ≤ ε := by
  have p := show 0 < ε/3 by positivity
  filter_upwards [harbor_finite g (L₀+harborLeft) p,harbor_flat (L₀+harborLeft) p] with z i j
  intro u v w
  have a : ‖Z₁ - Z₁ * harborWave z.1 z.2 u‖ ≤ ε/3 := by
    rw [norm_sub_rev,← mul_sub_one,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (j u (l.le.trans v) w)
  rw [show ε = ε/3 + (ε/3 + ε/3) by ring]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (harborAverage (F₅ 0 0) u) _).trans
    (add_le_add (i u (l.le.trans v) w)
      ((norm_sub_le_norm_sub_add_norm_sub _ Z₁ _).trans (add_le_add (b u v) a)))

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

variable {F₅ : ℝ → ℝ → ℕ → ℂ} {A₀ : ℝ → ℂ}

/-- Joint uniformity. Take the two frequencies as small as needed and
then any height above a fixed bound, independently in the same estimate. -/
def HarborProfile (F : ℝ → ℝ → ℕ → ℂ) (z : ℂ) :=
  ∀ ε > (0:ℝ), ∃ L > (0:ℝ), ∀ᶠ v : ℝ × ℝ in 𝓝 0, ∀ u ≥ L,
    harborError (harborAverage (F v.1 v.2)) z v.1 v.2 u < ε

theorem harbor_profile (g : ∀ x, Continuous (fun z : ℝ × ℝ => F₅ z.1 z.2 x))
    (h : ∀ ξ θ x, ‖F₅ ξ θ x‖ ≤ 1) (r : ∀ ξ θ, HarborRead t (F₅ ξ θ))
    (j : ∀ ξ θ, HarborStep (F₅ ξ θ) R (harborPhase (harborLeft*ξ-θ))
      (harborPhase (-harborRight*ξ+θ)))
    (d : Tendsto (harborAverage (F₅ 0 0)) atTop (𝓝 Z₁)) : HarborProfile F₅ Z₁ := by
  have z : ‖Z₁‖ ≤ 1 := le_of_tendsto' d.norm (harbor_unit (h 0 0))
  obtain ⟨B,k,c⟩ := harbor_rule R t
  intro ε e
  let δ := ε/4
  have y : 0 < δ := by unfold δ;positivity
  have p := Metric.tendsto_nhds.mp d (δ/3) (by positivity)
  obtain ⟨L,q⟩ := eventually_atTop.mp (p.and (c.and ((eventually_gt_atTop 0).and
    (eventually_ge_atTop (B/δ)))))
  have l := (q L le_rfl).2.2.1
  have m := (q L le_rfl).2.2.2
  have v : B / L ≤ δ := (div_le_iff₀ l).mpr (by rw [mul_comm];exact (div_le_iff₀ y).mp m)
  have f (u : ℝ) (w : L ≤ u) : ‖harborAverage (F₅ 0 0) u-Z₁‖ ≤ δ/3 := by
    rw [← dist_eq_norm]
    exact (q u w).1.le
  have a : ∀ᶠ v : ℝ × ℝ in 𝓝 0, |v.2| ≤ 1/2 ∧ 50*|v.2| ≤ δ := by
    have u := (continuous_snd.abs.tendsto (0 : ℝ × ℝ)).eventually
      (gt_mem_nhds (show |(0 : ℝ × ℝ).2| < min (1/2) (δ/50) by simp;positivity))
    filter_upwards [u] with x w
    obtain ⟨i,b⟩ := lt_min_iff.mp w
    exact ⟨i.le,by linarith only [b]⟩
  refine ⟨L,l,?_⟩
  filter_upwards [a,harbor_start g l y z f] with x w b
  intro u i
  refine lt_of_le_of_lt (harbor_stable y.le w.1 w.2 z k l v
    (fun Y _ => harbor_unit (h x.1 x.2) Y) b ?_ u i) (by unfold δ;linarith only [e])
  intro Y m
  have s : L ≤ Y := by linarith only [harbor_slopes.1,m]
  exact (q Y s).2.1 _ _ _ (h x.1 x.2) (r x.1 x.2) (j x.1 x.2)

/-- Actual joint first-hit clocks, with the density of hits retained.
For S = {1} this neither assumes nor concludes that all starts succeed. -/
theorem harbor_law (s : AshSet S) (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) :
    HarborProfile (harborMark S) ρ := by
  obtain ⟨R,v⟩ := exists_nat_subset_range S
  have w : S ⊆ range (2^R) := v.trans (range_mono (Nat.lt_two_pow_self (n:=R)).le)
  exact harbor_profile (harbor_continuous S) (harbor_bound S) (harbor_access s w)
    (harbor_step s v) (harbor_zero s a)

theorem HarborProfile.limit (a : HarborProfile F₅ Z₁) {ι : Type*} {l : Filter ι}
    {X ξ θ : ι → ℝ} (u : Tendsto X l atTop) (v : Tendsto ξ l (𝓝 0))
    (w : Tendsto θ l (𝓝 0)) :
    Tendsto (fun i => harborError (harborAverage (F₅ (ξ i) (θ i))) Z₁ (ξ i) (θ i) (X i))
      l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨L,_,f⟩ := a ε e
  have t : Tendsto (fun i => (ξ i,θ i)) l (𝓝 0) := v.prodMk_nhds w
  filter_upwards [u.eventually (eventually_ge_atTop L),t.eventually f] with i h b
  rw [Real.dist_eq,sub_zero,harborError,abs_of_nonneg (norm_nonneg _)]
  exact b _ h

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

variable {F₅ : ℝ → ℝ → ℕ → ℂ} {A₀ : ℝ → ℂ}

noncomputable def harborRoot (u : ℝ) := Real.sqrt (scale/u)
noncomputable def harborTime (u : ℝ) (t : ℕ) :=
  (scale*t - u) * harborRoot u / (Real.log 3/2)
noncomputable def harborOdd (u : ℝ) (n : ℕ) :=
  (2*scale*n - u) * harborRoot u / harborLeft

noncomputable def harborXi (α β u : ℝ) :=
  (α/(Real.log 3/2)+β/harborLeft)*harborRoot u
noncomputable def harborTheta (α β u : ℝ) := (α+β)*harborRoot u

lemma harbor_root_limit : Tendsto harborRoot atTop (𝓝 0) := by
  unfold harborRoot
  simpa only [Real.sqrt_zero] using
    (show Tendsto (fun u : ℝ => scale/u) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_id).sqrt

lemma harbor_normalize (α β u : ℝ) (t n : ℕ) :
    harborAngle (harborXi α β u) (harborTheta α β u) t n + (-(harborXi α β u*u)) =
      α*harborTime u t + β*harborOdd u n := by
  have b : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have c : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<3)).ne'
  unfold harborTime harborOdd harborAngle harborXi harborTheta harborLeft
  rw [brook_scale]
  field_simp
  ring

lemma harbor_gauss (α β : ℝ) (u : 0 < X) :
    harborRate (harborTheta α β X)*X = (α+β)^2/2 := by
  have p := scale_pos
  rw [harborRate,harborTheta,mul_pow,harborRoot,Real.sq_sqrt (by positivity)]
  field_simp

lemma harbor_center (α β : ℝ) (u : 0 < X) :
    harborWave (harborXi α β X) (harborTheta α β X) X * harborPhase (-(harborXi α β X*X)) =
      ↑(Real.exp (-((α+β)^2/2))) := by
  rw [harborWave,harborPhase,← Complex.exp_add,Complex.ofReal_exp,
    ← harbor_gauss α β u]
  push_cast
  ring_nf

noncomputable def harborTest (S : Finset ℕ) (α β u : ℝ) (x : ℕ) : ℂ :=
  if AshReach S x then harborPhase
    (α*harborTime u (cedarTime S x) + β*harborOdd u (ashDepth S x)) else 0

lemma harbor_test (S : Finset ℕ) (α β u : ℝ) (x : ℕ) :
    harborTest S α β u x =
      harborMark S (harborXi α β u) (harborTheta α β u) x * harborPhase (-(harborXi α β u*u)) := by
  unfold harborTest harborMark
  split
  · rw [← harbor_add,harbor_normalize]
  rw [zero_mul]

lemma harbor_test_bound (S : Finset ℕ) (α β u : ℝ) (x : ℕ) :
    ‖harborTest S α β u x‖ ≤ 1 := by
  rw [harbor_test,norm_mul,harbor_norm,mul_one]
  exact harbor_bound ..

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

variable {F₅ : ℝ → ℝ → ℕ → ℂ} {A₀ : ℝ → ℂ}

lemma harbor_sample (S : Finset ℕ) (α β ρ : ℝ) (u : 0 < X) :
    ‖harborAverage (harborTest S α β X) X - (ρ:ℂ)*↑(Real.exp (-((α+β)^2/2)))‖ =
      harborError (harborAverage (harborMark S (harborXi α β X) (harborTheta α β X)))
        ρ (harborXi α β X) (harborTheta α β X) X := by
  rw [← harbor_center α β u]
  simp only [harborAverage,harborError,harbor_test,← sum_mul]
  rw [← div_mul_eq_mul_div,← mul_assoc,← sub_mul,norm_mul,harbor_norm,mul_one]

lemma harbor_continuum (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (α β : ℝ) :
    Tendsto (fun u => harborAverage (harborTest S α β u) u) atTop
      (𝓝 ((ρ:ℂ)*↑(Real.exp (-((α+β)^2/2))))) := by
  have v : Tendsto (harborXi α β) atTop (𝓝 0) := by
    unfold harborXi
    simpa only [mul_zero] using harbor_root_limit.const_mul (α/(Real.log 3/2)+β/harborLeft)
  have w : Tendsto (harborTheta α β) atTop (𝓝 0) := by
    unfold harborTheta
    simpa only [mul_zero] using harbor_root_limit.const_mul (α+β)
  have q := (harbor_law s a).limit tendsto_id v w
  refine tendsto_iff_dist_tendsto_zero.mpr (q.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with u b
  rw [dist_eq_norm,harbor_sample S α β ρ b]
  rfl

/-- Average over exactly the positive starts 1,...,N. -/
noncomputable def harborEmpirical (S : Finset ℕ) (α β : ℝ) (N : ℕ) :=
  (∑ x ∈ range N, harborTest S α β (Real.log N) (x+1))/(N:ℂ)

lemma harbor_change (S : Finset ℕ) (α β : ℝ) (v : 0 < N) :
    ‖harborEmpirical S α β N -
       harborAverage (harborTest S α β (Real.log N)) (Real.log N)‖ ≤ 2/(N:ℝ) := by
  let G := harborTest S α β (Real.log N)
  have e := sum_range_succ' G N
  rw [sum_range_succ] at e
  have i : (∑ x ∈ range N, G (x+1)) - (∑ x ∈ range N, G x) = G N - G 0 := by
    rw [sub_eq_sub_iff_add_eq_add,add_comm (G N)]
    exact e.symm
  have j : ‖G N - G 0‖ ≤ 2 := (norm_sub_le ..).trans (by
    linarith only [show ‖G N‖ ≤ 1 from harbor_test_bound ..,
      show ‖G 0‖ ≤ 1 from harbor_test_bound ..])
  rw [harborEmpirical,harborAverage,Real.exp_log (by positivity),Nat.floor_natCast,
    Complex.ofReal_natCast,← sub_div,norm_div,Complex.norm_natCast]
  change ‖(∑ x ∈ range N, G (x+1)) - (∑ x ∈ range N, G x)‖ / (N:ℝ) ≤ _
  rw [i]
  exact div_le_div_of_nonneg_right j (by positivity)

/-- Joint central limit law in characteristic functions. The missing
mass is retained. The limiting pair is (Z,Z) with Z a single standard
normal, multiplied as a measure by the actual hit density. -/
theorem harbor_joint (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (α β : ℝ) :
    Tendsto (harborEmpirical S α β) atTop
      (𝓝 ((ρ:ℂ)*↑(Real.exp (-((α+β)^2/2))))) := by
  have g : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have e : Tendsto (fun n : ℕ => (2:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have v := (harbor_continuum s a α β).comp g
  refine Metric.tendsto_nhds.mpr fun ε u => ?_
  filter_upwards [eventually_gt_atTop 0, e.eventually (gt_mem_nhds (half_pos u)),
    Metric.tendsto_nhds.mp v _ (half_pos u)] with n i j k
  refine (dist_triangle _
    (harborAverage (harborTest S α β (Real.log n)) (Real.log n)) _).trans_lt ?_
  nth_rw 1 [← add_halves ε]
  exact add_lt_add (by rw [dist_eq_norm];exact (harbor_change S α β i).trans_lt j) k

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

variable {F₅ : ℝ → ℝ → ℕ → ℂ} {A₀ : ℝ → ℂ}

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Conditional empirical distribution on a finite sample. An empty
sample may be assigned any probability law, here the atom at zero. -/
noncomputable def harborProb (A : Finset ℕ) (f : ℕ → ℝ) : ProbabilityMeasure ℝ :=
  if h : 0 < A.card then
    ⟨(A.card:ℝ≥0∞)⁻¹ • ∑ x ∈ A, Measure.dirac (f x), by
      refine ⟨?_⟩
      rw [smul_apply,sum_apply]
      simp only [measure_univ,sum_const,nsmul_eq_mul,mul_one,smul_eq_mul]
      exact ENNReal.inv_mul_cancel (by positivity) (by simp)⟩
  else ⟨Measure.dirac 0, by infer_instance⟩

lemma harbor_char (h : 0 < A.card) (f : ℕ → ℝ) (t : ℝ) :
    charFun (harborProb A f : Measure ℝ) t =
      (∑ x ∈ A, harborPhase (t*f x))/(A.card:ℂ) := by
  erw [harborProb,dite_eq_left h,charFun_apply_real]
  change (∫ x : ℝ, Complex.exp (↑t * ↑x * Complex.I)
    ∂((A.card:ℝ≥0∞)⁻¹ • ∑ x ∈ A, Measure.dirac (f x))) = _
  rw [integral_smul_measure,integral_finsetSum_measure (μ:=fun x => Measure.dirac (f x))
    (f:=fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I)) (s:=A)
    (fun _ _ => integrable_dirac (by simp)),
    ENNReal.toReal_inv,ENNReal.toReal_natCast,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,inv_mul_eq_div]
  simp only [integral_dirac,harborPhase,Complex.ofReal_mul]

lemma harbor_cumulative (h : 0 < A.card) (f : ℕ → ℝ) (t : ℝ) :
    ((harborProb A f : Measure ℝ) (Set.Iic t)).toReal =
      ((A.filter fun x => f x ≤ t).card:ℝ)/A.card := by
  erw [harborProb,dite_eq_left h]
  change (((A.card:ℝ≥0∞)⁻¹ • ∑ x ∈ A, Measure.dirac (f x)) (Set.Iic t)).toReal = _
  rw [smul_apply,sum_apply]
  have z (x : ℕ) : Measure.dirac (f x) (Set.Iic t) =
      if f x ≤ t then (1:ℝ≥0∞) else 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iic]
    simp [Set.indicator]
  simp only [z,sum_boole,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,inv_mul_eq_div]

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

variable {F₅ : ℝ → ℝ → ℕ → ℂ} {A₀ : ℝ → ℂ}

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable def harborHits (S : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (range N).filter (fun x => AshReach S (x+1))

noncomputable def harborClock (S : Finset ℕ) (α β : ℝ) (N x : ℕ) :=
  α*harborTime (Real.log N) (cedarTime S (x+1)) + β*harborOdd (Real.log N) (ashDepth S (x+1))

noncomputable def harborConditional (S : Finset ℕ) (α β : ℝ) (N : ℕ) :=
  harborProb (harborHits S N) (harborClock S α β N)

noncomputable def harborNormal : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 1,by infer_instance⟩

lemma harbor_hits (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ))
    (p : 0 < ρ) : ∀ᶠ n in atTop, 0 < (harborHits S n).card := by
  filter_upwards [a.eventually (lt_mem_nhds p)] with n h
  by_contra! i
  have t : (harborHits S n).card = 0 := by omega
  change (0:ℝ) < ((harborHits S n).card:ℝ)/n at h
  simp [t] at h

lemma harbor_ratio (S : Finset ℕ) (α β t : ℝ) (j : 0 < N)
    (h : 0 < (harborHits S N).card) :
    charFun (harborConditional S α β N : Measure ℝ) t =
      harborEmpirical S (t*α) (t*β) N / (positiveStartsFraction (AshReach S) N:ℂ) := by
  have z : (N:ℂ) ≠ 0 := by exact_mod_cast j.ne'
  rw [harborConditional,harbor_char h,harborEmpirical]
  change _ = _ / (↑(((harborHits S N).card:ℝ)/N):ℂ)
  rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,div_div_div_cancel_right₀ z]
  congr 1
  rw [harborHits,sum_filter]
  exact sum_congr rfl fun x _ => by
    unfold harborTest harborClock
    rw [mul_add,← mul_assoc,← mul_assoc]

lemma harbor_standard (t : ℝ) :
    charFun (harborNormal : Measure ℝ) t = ↑(Real.exp (-(t^2/2))) := by
  change charFun (gaussianReal 0 1) t = _
  rw [charFun_gaussianReal,Complex.ofReal_exp]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, NNReal.coe_one, Complex.ofReal_neg,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  ring_nf

/-- Weak convergence on the successful starts, for every linear
combination of the two normalized clocks whose weights sum to one.
The choice (1,0) gives the shortcut date, (0,1) the odd count. -/
theorem harbor_weak (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ))
    (p : 0 < ρ) (r : α+β = 1) :
    Tendsto (harborConditional S α β) atTop (𝓝 harborNormal) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  have h := (harbor_joint s a (t*α) (t*β)).div ((Complex.continuous_ofReal.tendsto _).comp a)
    (Complex.ofReal_ne_zero.mpr p.ne')
  rw [← mul_add,r,mul_one,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr p.ne')] at h
  rw [harbor_standard]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0,harbor_hits a p] with n i j
  exact (harbor_ratio S α β t i j).symm

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

variable {F₅ : ℝ → ℝ → ℕ → ℂ} {A₀ : ℝ → ℂ}

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Standard Gaussian cumulative distribution function. -/
noncomputable def harborPhi (t : ℝ) :=
  ((gaussianReal 0 1) (Set.Iic t)).toReal

noncomputable def harborFraction (S : Finset ℕ) (α β t : ℝ) (N : ℕ) :=
  (((harborHits S N).filter (fun x => harborClock S α β N x ≤ t)).card:ℝ)/N

lemma harbor_boundary (t : ℝ) :
    (harborNormal : Measure ℝ) (frontier (Set.Iic t)) = 0 := by
  apply gaussianReal_absolutelyContinuous 0 (by norm_num : (1:ℝ≥0) ≠ 0)
  rw [frontier_Iic]
  exact measure_singleton _

theorem harbor_fraction_pos (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ))
    (p : 0 < ρ) (r : α+β = 1) (t : ℝ) :
    Tendsto (harborFraction S α β t) atTop (𝓝 (ρ * harborPhi t)) := by
  have g := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (harbor_weak s a p r) (harbor_boundary t)
  have f := (ENNReal.tendsto_toReal (measure_ne_top (harborNormal : Measure ℝ) _)).comp g
  refine (a.mul f).congr' ?_
  filter_upwards [harbor_hits a p] with n i
  simp only [Function.comp_apply,harborConditional,harbor_cumulative i,harborFraction]
  change ((harborHits S n).card:ℝ)/n * (_ / (harborHits S n).card) = _
  have j : ((harborHits S n).card:ℝ) ≠ 0 := by positivity
  field_simp

/-- All starts in the denominator. The Gaussian cumulative law has
mass exactly the density of eventual hits, including when that is zero. -/
theorem harbor_fraction (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ))
    (r : α+β = 1) (t : ℝ) :
    Tendsto (harborFraction S α β t) atTop (𝓝 (ρ * harborPhi t)) := by
  have h : 0 ≤ ρ := ge_of_tendsto' a (fun n => by unfold positiveStartsFraction;positivity)
  rcases h.eq_or_lt with g|p
  · subst ρ
    rw [zero_mul]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a ?_ ?_
    · intro n
      unfold harborFraction
      positivity
    intro n
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)
  exact harbor_fraction_pos s a p r t

/-- Shortcut stops at 1 on the natural sample, including the unknown
mass of misses. -/
theorem harbor_home (a : Tendsto basinOneFraction atTop (𝓝 ρ)) (t : ℝ) :
    Tendsto (harborFraction {1} 1 0 t) atTop (𝓝 (ρ * harborPhi t)) :=
  harbor_fraction ash_one (by rw [ash_home];exact a) (by norm_num) t

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

variable {F₅ : ℝ → ℝ → ℕ → ℂ} {A₀ : ℝ → ℂ}

/-- A finite first-hit test. The loop bound is logarithmic.
The comparison and the orbit both use only natural numbers. -/
def harborGate (S : Finset ℕ) (N x : ℕ) : Bool :=
  (List.range (8*(Nat.log 2 N + 1)+1)).any (fun j =>
    decide (4^j ≤ N^2*3^j ∧ T^[j] x ∈ S))

def harborCount (S : Finset ℕ) (N : ℕ) :=
  ((range N).filter (fun x => harborGate S N (x+1))).card

lemma harbor_date (u : 0 < N) (j : ℕ) :
    4^j ≤ N^2*3^j ↔ scale*j ≤ Real.log N := by
  have a : (4:ℝ)^j ≤ (N:ℝ)^2*3^j ↔ 4^j ≤ N^2*3^j := by norm_cast
  rw [← a,← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    scale,Real.log_div (by norm_num) (by norm_num)]
  push_cast
  constructor <;> intro h <;> linarith only [h]

lemma harbor_early (u : 0 < N) (p : scale*j ≤ Real.log N) :
    j ≤ 8*(Nat.log 2 N + 1) := by
  have a := Real.log_le_log (by positivity : 0 < (N:ℝ))
    (show (N:ℝ) ≤ 2^(Nat.log 2 N+1) by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le)
  rw [Real.log_pow] at a
  push_cast at a
  have b : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have z : (j:ℝ) ≤ 8*((Nat.log 2 N:ℝ) + 1) := by
    linarith only [p,a,mul_le_mul_of_nonneg_right creek_scale (Nat.cast_nonneg (α:=ℝ) j),
      mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (Nat.log 2 N:ℝ)+1)]
  exact_mod_cast z

lemma harbor_gate (u : 0 < N) (S : Finset ℕ) (x : ℕ) :
    harborGate S N x = true ↔ AshReach S x ∧ scale*cedarTime S x ≤ Real.log N := by
  rw [harborGate,List.any_eq_true]
  simp only [decide_eq_true_eq,List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨j,_,a,b⟩
    have d : AshReach S x := ⟨j,b⟩
    have e : cedarTime S x ≤ j := le_of_not_gt (fun z => (cedar_first d).2 j z b)
    exact ⟨d,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) scale_pos.le).trans
      ((harbor_date u _).mp a)⟩
  rintro ⟨d,e⟩
  exact ⟨_,harbor_early u e,(harbor_date u _).mpr e,(cedar_first d).1⟩

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

variable {F₅ : ℝ → ℝ → ℕ → ℂ} {A₀ : ℝ → ℂ}

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

lemma harbor_half : harborPhi 0 = 1/2 := by
  let μ := gaussianReal 0 1
  have v : μ {0} = 0 := gaussianReal_absolutelyContinuous 0
    (by norm_num : (1:ℝ≥0) ≠ 0) (measure_singleton _)
  have f : μ (Set.Iic 0) = μ (Set.Ici 0) := by
    have e : μ.map (fun x => -x) = μ := by
      unfold μ
      rw [gaussianReal_map_neg,neg_zero]
    have w : (fun x : ℝ => -x) ⁻¹' Set.Iic 0 = Set.Ici 0 := by ext;simp
    calc
      _ = (μ.map (fun x => -x)) (Set.Iic 0) := by rw [e]
      _ = _ := by rw [Measure.map_apply (by fun_prop) measurableSet_Iic,w]
  have z := probReal_add_probReal_compl (μ:=μ) (s:=Set.Iic 0) measurableSet_Iic
  rw [Set.compl_Iic,Measure.real,Measure.real,measure_congr (Ioi_ae_eq_Ici' v),← f] at z
  change (μ (Set.Iic 0)).toReal = 1/2
  linarith only [z]

lemma harbor_mid (u : 1 < N) (S : Finset ℕ) (x : ℕ) :
    harborClock S 1 0 N x ≤ 0 ↔ scale*cedarTime S (x+1) ≤ Real.log N := by
  have p := scale_pos
  have f := Real.log_pos (show (1:ℝ) < N by exact_mod_cast u)
  have t : 0 < harborRoot (Real.log N) := Real.sqrt_pos.mpr (div_pos p f)
  have b : 0 < Real.log 3/2 := half_pos (Real.log_pos (by norm_num))
  rw [harborClock,one_mul,zero_mul,add_zero,harborTime,div_le_iff₀ b,zero_mul]
  constructor
  · intro h
    by_contra! p'
    exact (not_lt.mpr h) (mul_pos (sub_pos.mpr p') t)
  · exact fun h => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) t.le

lemma harbor_match (u : 1 < N) (S : Finset ℕ) :
    harborFraction S 1 0 0 N = (harborCount S N:ℝ)/N := by
  rw [harborFraction,harborHits,harborCount,filter_filter]
  congr 3
  exact filter_congr fun x _ => by rw [harbor_gate (by omega : 0 < N),harbor_mid u]

/-- At the exact integer cutoff the tested fraction tends to one half
of the full visiting density. This applies to every fixed odd target set. -/
theorem harbor_median (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) :
    Tendsto (fun N => (harborCount S N:ℝ)/N) atTop (𝓝 (ρ/2)) := by
  have g := harbor_fraction s a (by norm_num : (1:ℝ)+0=1) 0
  rw [harbor_half,← mul_div_assoc,mul_one] at g
  exact g.congr' ((eventually_gt_atTop 1).mono (fun _ i => harbor_match i S))

noncomputable def harborScore (N : ℕ) := 2*((harborCount {1} N:ℝ)/N)

theorem harbor_score (a : Tendsto basinOneFraction atTop (𝓝 ρ)) :
    Tendsto harborScore atTop (𝓝 ρ) := by
  have g := (harbor_median ash_one (ρ:=ρ) (by rw [ash_home];exact a)).const_mul 2
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at g
  exact g

end CollatzConjecture.Ceiling.FirstHitGaussian

namespace CollatzConjecture.Ceiling.FirstHitGaussian
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates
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

variable {F₀ : ℕ → ℂ} {Z₁ Z₂ Z₃ Z₄ : ℂ}

variable {F₅ : ℝ → ℝ → ℕ → ℂ} {A₀ : ℝ → ℂ}

lemma harbor_floor_iff (a : Tendsto basinOneFraction atTop (𝓝 ρ)) (δ : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ N ≥ A, 1-δ-ε < harborScore N) ↔ 1-ρ ≤ δ := by
  have t := harbor_score a
  constructor
  · intro h
    by_contra! p
    have e : 0 < (1-δ-ρ)/2 := by linarith only [p]
    obtain ⟨A,u⟩ := eventually_atTop.mp (t.eventually
      (gt_mem_nhds (show ρ < 1-δ-(1-δ-ρ)/2 by linarith only [p])))
    obtain ⟨n,l,g⟩ := h _ e A
    exact g.not_ge (u n l).le
  intro h ε e A
  exact ((eventually_ge_atTop A).and
    (t.eventually (lt_mem_nhds (by linarith only [h,e])))).exists

/-- Finite integer comparisons on a uniform sample. The needed lower
bound at this one deadline remains open. -/
theorem harbor_test_iff :
    (∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ N ≥ A, 1-ε < harborScore N) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨ρ,p,t⟩ := harmonic_law ash_one
  have a : ρ ≤ 1 := le_of_tendsto' p fun n => prob_le n _
  rw [ash_home] at p
  have g : Tendsto basinOneFraction atTop (𝓝 ρ) := p
  have h := harbor_floor_iff g 0
  rw [sub_zero] at h
  rw [h,← harmonic_exact]
  constructor
  · intro l
    rwa [show ρ=1 by linarith only [a,l],mul_one] at t
  intro v
  have j := tendsto_nhds_unique t v
  have z : ρ = 1 := mul_left_cancel₀ scale_pos.ne' (j.trans (mul_one _).symm)
  rw [z,sub_self]

end CollatzConjecture.Ceiling.FirstHitGaussian
