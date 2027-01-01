import Collatz.Community.Ledger.BilinearVisitTest
import Collatz.Community.Ledger.IncomparableVisitProduct
import Collatz.Community.Ledger.UniformSurvivalClock
import Collatz.Community.Ledger.CommonSetClockLaw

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
# Integer visit products and variable Gaussian deadlines

A finite version of BilinearVisitTest and n-759f500af9. The contribution
of x is twice the product of the two visit counts at x and 6*x+2 for
odd x>1 prime to three, zero otherwise. The credit is the square of
the count at 8. Count distinct starts including date zero.

* jaconette_readout. Give each parent its own sample size and deadline.
  Divide the observed fraction by its Gaussian quantile. The signed
  finite score tends to gambierScore, with convergence of the entire
  sum of 19/20 powers of row errors as well. Require one positive
  quantile floor, growth of each fixed target sample and eventual
  inclusion of each fixed row. Use CommonSetClockLaw.noon_limit,
  UniformSurvivalClock.gauge_uniform and the maximal unit bound
  IncomparableVisitProduct.pinwale_units.
* jaconette_center, jaconette_last. A common central date accepts just
  4^i <= 3^i*N^3, only i below nine binary lengths can qualify.
* jaconette_finite. Four times the difference of the integer counts,
  divided by N^2, converges to gambierScore.
* jaconette_test. Both open steps are equivalent to arbitrarily late
  success at each fixed integer precision d, allowing slack N^2/d.
  Both sample sizes and list lengths may grow arbitrarily slowly.

These are implications and convergence statements. No claim is made
that the upper bound holds at the required precisions.
-/

namespace CollatzConjecture.Ceiling.FiniteVisitProducts
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RayAccounting InwardBalance LocalBalanceSupport MaximalClassFrequencies ParentBalancePowers CommonOrbitPower InverseSquareAgreement
open RetainedRecordBounds (burlap_track)
open CertifiedTargetMargin (normal_vertex)
open BilinearVisitTest IncomparableVisitProduct UniformSurvivalClock CommonSetClockLaw FirstHitGaussian
open FourthLevelFlux (scale scale_pos)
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

/-- A triangular array of estimates of visits to targets prime to three.
The rows may use different sample sizes and observation rules. -/
structure Jaconette (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (B : ℝ) : Prop where
  nn : 0 ≤ B
  cap : ∀ n z, ¬3 ∣ z → 0 ≤ g n z ∧ g n z ≤ B * f z
  tends : ∀ z, ¬3 ∣ z → Tendsto (fun n => g n z) atTop (𝓝 (f z))

variable {h : ℕ → ℕ → ℝ}

lemma jaconette_bound (u : Jaconette f g B) (v : Jaconette f h C)
    (n x : ℕ) :
    0 ≤ gambierPair (g n) (h n) x ∧
    gambierPair (g n) (h n) x ≤ B * C * gambierPair f f x := by
  unfold gambierPair
  split
  next b =>
    obtain ⟨i,a⟩ := u.cap n x b.2.1
    obtain ⟨j,d⟩ := v.cap n (entrance x) (by unfold entrance;omega)
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ 2 * (B * f x) * (C * f (entrance x)) := by
        exact mul_le_mul (by gcongr) d j (by have := i.trans a; positivity)
      _ = _ := by ring
  simp

lemma jaconette_one (u : Jaconette f g B) (v : Jaconette f h C) (x : ℕ) :
    Tendsto (fun n => gambierPair (g n) (h n) x) atTop (𝓝 (gambierPair f f x)) := by
  by_cases b : GambierOdd x
  · simp only [gambierPair, ite_eq_left b]
    exact ((u.tends x b.2.1).const_mul 2).mul
      (v.tends (entrance x) (by unfold entrance;omega))
  simpa only [gambierPair, ite_eq_right b] using
    (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))

end CollatzConjecture.Ceiling.FiniteVisitProducts

namespace CollatzConjecture.Ceiling.FiniteVisitProducts
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RayAccounting InwardBalance LocalBalanceSupport MaximalClassFrequencies ParentBalancePowers CommonOrbitPower InverseSquareAgreement
open RetainedRecordBounds (burlap_track)
open CertifiedTargetMargin (normal_vertex)
open BilinearVisitTest IncomparableVisitProduct UniformSurvivalClock CommonSetClockLaw FirstHitGaussian
open FourthLevelFlux (scale scale_pos)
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

variable {h : ℕ → ℕ → ℝ}

noncomputable def jaconetteError (f : ℕ → ℝ) (g h : ℕ → ℕ → ℝ) (ρ : ℝ) (n x : ℕ) :=
  |gambierPair (g n) (h n) x - gambierPair f f x| ^ ρ

lemma jaconette_error (p : DensityList f) (u : Jaconette f g B) (v : Jaconette f h C)
    (a : 0 < ρ) (n x : ℕ) :
    jaconetteError f g h ρ n x ≤ (B*C+1)^ρ * gambierPair f f x ^ ρ := by
  obtain ⟨i,d⟩ := jaconette_bound u v n x
  have b := gambier_nn p x
  have l := u.nn
  have r := v.nn
  rw [← Real.mul_rpow (by positivity) b]
  apply Real.rpow_le_rpow (abs_nonneg _) _ a.le
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg i,abs_of_nonneg b,add_mul,one_mul];gcongr)

theorem jaconette_power (p : DensityList f) (u : Jaconette f g B) (v : Jaconette f h C)
    (a : 0 < ρ) (q : Summable fun x => gambierPair f f x ^ ρ) :
    (∀ n, Summable (jaconetteError f g h ρ n)) ∧
    Tendsto (fun n => ∑' x, jaconetteError f g h ρ n x) atTop (𝓝 0) := by
  have r := q.mul_left ((B*C+1)^ρ)
  have l (n x) : 0 ≤ jaconetteError f g h ρ n x := Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨fun n => Summable.of_nonneg_of_le (l n) (jaconette_error p u v a n) r,?_⟩
  have e (x) : Tendsto (fun n => jaconetteError f g h ρ n x) atTop (𝓝 0) := by
    simpa only [jaconetteError,sub_self,abs_zero,Real.zero_rpow a.ne'] using
      (((jaconette_one u v x).sub_const (gambierPair f f x)).abs.rpow_const (p:=ρ) (Or.inr a.le))
  have b : ∀ᶠ n in atTop, ∀ x, ‖jaconetteError f g h ρ n x‖ ≤
      (B*C+1)^ρ * gambierPair f f x ^ ρ := by
    filter_upwards with n x
    rw [Real.norm_eq_abs,abs_of_nonneg (l n x)]
    exact jaconette_error p u v a n x
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (f:=jaconetteError f g h ρ) (g:=fun _ => 0) r e b

/-- All the permitted clocks and sample sizes may vary, including at the home row. -/
theorem jaconette_score (p : DensityList f) (u : Jaconette f g B) (v : Jaconette f h C) :
    Tendsto (fun n => (∑' x, gambierPair (g n) (h n) x) - h n 8 ^ 2)
      atTop (𝓝 (gambierScore f)) := by
  have d : ∀ᶠ n in atTop, ∀ x, ‖gambierPair (g n) (h n) x‖ ≤
      B*C*gambierPair f f x := by
    filter_upwards with n x
    obtain ⟨a,b⟩ := jaconette_bound u v n x
    rwa [Real.norm_eq_abs,abs_of_nonneg a]
  exact (tendsto_tsum_of_dominated_convergence (f:=fun n => gambierPair (g n) (h n))
    ((gambier_sum p).mul_left (B*C)) (jaconette_one u v) d).sub
      ((v.tends 8 (by decide)).pow 2)

end CollatzConjecture.Ceiling.FiniteVisitProducts

namespace CollatzConjecture.Ceiling.FiniteVisitProducts
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RayAccounting InwardBalance LocalBalanceSupport MaximalClassFrequencies ParentBalancePowers CommonOrbitPower InverseSquareAgreement
open RetainedRecordBounds (burlap_track)
open CertifiedTargetMargin (normal_vertex)
open BilinearVisitTest IncomparableVisitProduct UniformSurvivalClock CommonSetClockLaw FirstHitGaussian
open FourthLevelFlux (scale scale_pos)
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

lemma jaconette_shares (z : ℕ) (α : ℝ) (N : ℕ) :
    0 ≤ noonShare z α N ∧ noonShare z α N ≤ predecessorFraction z N := by
  constructor
  · unfold noonShare positiveStartsFraction
    positivity
  apply positiveStartsFraction_mono
  rintro x ⟨i,r,_⟩
  exact ⟨i,r⟩

lemma jaconette_uniform (p : DensityList f) (y : ¬3 ∣ z) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ t, |noonShare z t N - f z * harborPhi t| ≤ ε := by
  refine gauge_uniform (visit_nonneg p _) (p z)
    (noon_limit p (by omega)) (jaconette_shares z) ?_ e
  intro a b d N
  apply positiveStartsFraction_mono
  rintro x ⟨i,r,q⟩
  exact ⟨i,r,q.trans d⟩

/-- At each entry divide the fraction observed by the chosen Gaussian quantile. -/
noncomputable def jaconetteTable (m : ℕ → ℕ → ℕ) (t : ℕ → ℕ → ℝ) (n z : ℕ) :=
  noonShare z (t n z) (m n z) / harborPhi (t n z)

theorem jaconette_calibrated (p : DensityList f)
    {m : ℕ → ℕ → ℕ} {t : ℕ → ℕ → ℝ}
    (a : ∀ z, ¬3 ∣ z → Tendsto (fun n => m n z) atTop atTop)
    (l : 0 < θ) (r : ∀ n z, ¬3 ∣ z → θ ≤ harborPhi (t n z)) :
    ∃ B, Jaconette f (jaconetteTable m t) B := by
  obtain ⟨B,h,d⟩ := pinwale_units
  refine ⟨B/θ,div_nonneg h.le l.le,?_,?_⟩
  · intro n z y
    have q := r n z y
    have b := jaconette_shares z (t n z) (m n z)
    unfold jaconetteTable
    refine ⟨div_nonneg b.1 (l.le.trans q),?_⟩
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (b.2.trans (d f p y _)) (l.le.trans q)).trans
      (div_le_div_of_nonneg_left (mul_nonneg h.le (visit_nonneg p _)) l q)
  intro z y
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [(a z y).eventually
    (jaconette_uniform p y (show 0 < ε*θ/2 by positivity))] with n b
  have q := r n z y
  have j := l.trans_le q
  rw [Real.dist_eq,jaconetteTable,div_sub' j.ne',mul_comm (harborPhi _),abs_div,abs_of_pos j,div_lt_iff₀ j]
  refine (b (t n z)).trans_lt ?_
  exact (half_lt_self (by positivity)).trans_le (mul_le_mul_of_nonneg_left q e.le)

end CollatzConjecture.Ceiling.FiniteVisitProducts

namespace CollatzConjecture.Ceiling.FiniteVisitProducts
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RayAccounting InwardBalance LocalBalanceSupport MaximalClassFrequencies ParentBalancePowers CommonOrbitPower InverseSquareAgreement
open RetainedRecordBounds (burlap_track)
open CertifiedTargetMargin (normal_vertex)
open BilinearVisitTest IncomparableVisitProduct UniformSurvivalClock CommonSetClockLaw FirstHitGaussian
open FourthLevelFlux (scale scale_pos)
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

variable {h : ℕ → ℕ → ℝ} {S₀ : ℕ → Finset ℕ}

/-- The lists need only exhaust each fixed row eventually. -/
lemma jaconette_cut (u : Jaconette f g B)
    (a : ∀ z, ∀ᶠ n in atTop, z ∈ S₀ n) :
    Jaconette f (fun n z => if z ∈ S₀ n then g n z else 0) B := by
  refine ⟨u.nn,?_,?_⟩
  · intro n z y
    obtain ⟨i,d⟩ := u.cap n z y
    split
    · exact ⟨i,d⟩
    exact ⟨le_rfl,i.trans d⟩
  intro z y
  apply (u.tends z y).congr'
  filter_upwards [a z] with n b
  simp only [ite_eq_left b]

noncomputable def jaconetteList (S : Finset ℕ) (g h : ℕ → ℝ) :=
  (∑ x ∈ S, gambierPair g h x) - h 8 ^ 2

lemma jaconette_list (p : DensityList f) (u : Jaconette f g B) (v : Jaconette f h C)
    (a : ∀ z, ∀ᶠ n in atTop, z ∈ S₀ n) :
    Tendsto (fun n => jaconetteList (S₀ n) (g n) (h n)) atTop (𝓝 (gambierScore f)) := by
  apply (jaconette_score p (jaconette_cut u a) v).congr
  intro n
  unfold jaconetteList
  congr 1
  rw [tsum_eq_sum (s:=S₀ n) (fun x b => by simp [gambierPair,b])]
  exact sum_congr rfl fun x b => by simp only [gambierPair,ite_eq_left b]

/-- Every sample size and deadline on both sides may vary. Each fixed
unit target must receive growing samples and quantile at least θ>0. -/
theorem jaconette_readout (p : DensityList f) (l : 0 < θ)
    {m k : ℕ → ℕ → ℕ} {t w : ℕ → ℕ → ℝ}
    (a : ∀ z, ¬3 ∣ z → Tendsto (fun n => m n z) atTop atTop)
    (b : ∀ z, ¬3 ∣ z → Tendsto (fun n => k n z) atTop atTop)
    (i : ∀ n z, ¬3 ∣ z → θ ≤ harborPhi (t n z))
    (j : ∀ n z, ¬3 ∣ z → θ ≤ harborPhi (w n z))
    (s : ∀ z, ∀ᶠ n in atTop, z ∈ S₀ n) :
    Tendsto (fun n => jaconetteList (S₀ n) (jaconetteTable m t n)
        (jaconetteTable k w n)) atTop (𝓝 (gambierScore f)) ∧
    Tendsto (fun n => ∑' x, jaconetteError f
      (fun r z => if z ∈ S₀ r then jaconetteTable m t r z else 0)
      (jaconetteTable k w) (19/20) n x) atTop (𝓝 0) := by
  obtain ⟨_,u⟩ := jaconette_calibrated p a l i
  obtain ⟨_,v⟩ := jaconette_calibrated p b l j
  exact ⟨jaconette_list p u v s,
    (jaconette_power p (jaconette_cut u s) v (by norm_num) (gambier_power p)).2⟩

end CollatzConjecture.Ceiling.FiniteVisitProducts

namespace CollatzConjecture.Ceiling.FiniteVisitProducts
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RayAccounting InwardBalance LocalBalanceSupport MaximalClassFrequencies ParentBalancePowers CommonOrbitPower InverseSquareAgreement
open RetainedRecordBounds (burlap_track)
open CertifiedTargetMargin (normal_vertex)
open BilinearVisitTest IncomparableVisitProduct UniformSurvivalClock CommonSetClockLaw FirstHitGaussian
open FourthLevelFlux (scale scale_pos)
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

lemma jaconette_center (a : 1 < N) (i : ℕ) :
    noonPhase N i ≤ 0 ↔ (4:ℕ)^i ≤ 3^i*N^3 := by
  have b : 1 < (N:ℝ) := by exact_mod_cast a
  have h : 0 < (N:ℝ) := by linarith
  have v : 0 < harborRoot (Real.log N) :=
    Real.sqrt_pos.mpr (div_pos scale_pos (Real.log_pos b))
  have d : ((4:ℕ)^i ≤ 3^i*N^3) ↔ (4:ℝ)^i ≤ 3^i*(N:ℝ)^3 := by norm_cast
  rw [d,noonPhase,div_le_iff₀ noon_ln,zero_mul,← zero_mul (harborRoot _),
    mul_le_mul_iff_left₀ v,scale,Real.log_div (by norm_num) (by norm_num),
    ← Real.log_le_log_iff (by positivity : 0 < (4:ℝ)^i) (by positivity : 0 < (3:ℝ)^i*N^3),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  constructor <;> intro t <;> linarith only [t]

/-- A finite search range for i, logarithmic in the ordinary sample size. -/
lemma jaconette_last (a : (4:ℕ)^i ≤ 3^i*N^3) : i < 9*(Nat.log 2 N + 1) := by
  let k := Nat.log 2 N + 1
  have v : (4/3:ℝ)^i ≤ (N:ℝ)^3 := by
    rw [div_pow,div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast a
  have j : (N:ℝ) < 2^k := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have d : (N:ℝ)^3 < (4/3:ℝ)^(9*k) := by
    rw [show 9*k=3*k*3 by ring,pow_mul,pow_mul]
    exact pow_lt_pow_left₀ (j.trans_le
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ (4/3)^3) _))
      (by positivity) (by decide)
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 4/3)).mp (v.trans_lt d)

end CollatzConjecture.Ceiling.FiniteVisitProducts

namespace CollatzConjecture.Ceiling.FiniteVisitProducts
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RayAccounting InwardBalance LocalBalanceSupport MaximalClassFrequencies ParentBalancePowers CommonOrbitPower InverseSquareAgreement
open RetainedRecordBounds (burlap_track)
open CertifiedTargetMargin (normal_vertex)
open BilinearVisitTest IncomparableVisitProduct UniformSurvivalClock CommonSetClockLaw FirstHitGaussian
open FourthLevelFlux (scale scale_pos)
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

/-- Distinct starts ever observed by the integer center date.
All the quantities inside the filter are natural numbers. -/
def jaconetteCount (N z : ℕ) : ℕ :=
  #((range N).filter fun j =>
    ∃ i < 9*(Nat.log 2 N + 1), 4^i ≤ 3^i*N^3 ∧ collatzStep^[i] (j+1) = z)

lemma jaconette_seen (a : 1 < N) (z : ℕ) :
    noonShare z 0 N = (jaconetteCount N z:ℝ) / N := by
  unfold noonShare positiveStartsFraction jaconetteCount
  congr 3
  apply filter_congr
  intro j _
  constructor
  · rintro ⟨i,r,b⟩
    have d := (jaconette_center a i).mp b
    exact ⟨i,jaconette_last d,d,r⟩
  rintro ⟨i,_,d,r⟩
  exact ⟨i,r,(jaconette_center a i).mpr d⟩

noncomputable def jaconetteMid (N z : ℕ) := noonShare z 0 N / harborPhi 0

def jaconetteRow (N x : ℕ) : ℕ :=
  if Odd x ∧ ¬3 ∣ x ∧ x ≠ 1 then 2 * jaconetteCount N x * jaconetteCount N (6*x+2) else 0

lemma jaconette_mid (a : 1 < N) (z : ℕ) :
    jaconetteMid N z = 2 * (jaconetteCount N z:ℝ) / N := by
  rw [jaconetteMid,jaconette_seen a,harbor_half]
  ring

lemma jaconette_row (a : 1 < N) (x : ℕ) :
    gambierPair (jaconetteMid N) (jaconetteMid N) x =
      4/(N:ℝ)^2 * (jaconetteRow N x:ℝ) := by
  rw [gambierPair,jaconetteRow,GambierOdd,show entrance x = 6*x+2 by unfold entrance;omega]
  split
  · rw [jaconette_mid a,jaconette_mid a]
    push_cast
    ring
  simp

end CollatzConjecture.Ceiling.FiniteVisitProducts

namespace CollatzConjecture.Ceiling.FiniteVisitProducts
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RayAccounting InwardBalance LocalBalanceSupport MaximalClassFrequencies ParentBalancePowers CommonOrbitPower InverseSquareAgreement
open RetainedRecordBounds (burlap_track)
open CertifiedTargetMargin (normal_vertex)
open BilinearVisitTest IncomparableVisitProduct UniformSurvivalClock CommonSetClockLaw FirstHitGaussian
open FourthLevelFlux (scale scale_pos)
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

def jaconetteLoad (N : ℕ) (S : Finset ℕ) : ℕ := ∑ x ∈ S, jaconetteRow N x

noncomputable def jaconetteScore (N : ℕ) (S : Finset ℕ) :=
  4/(N:ℝ)^2 * ((jaconetteLoad N S:ℝ) - (jaconetteCount N 8:ℝ)^2)

lemma jaconette_exact (a : 1 < N) (S : Finset ℕ) :
    jaconetteList S (jaconetteMid N) (jaconetteMid N) = jaconetteScore N S := by
  unfold jaconetteScore jaconetteList jaconetteLoad
  rw [Nat.cast_sum,mul_sub,mul_sum]
  have u := sum_congr (s₁:=S) rfl (fun x _ => jaconette_row a x)
  rw [u,jaconette_mid a]
  ring

variable {S₀ : ℕ → Finset ℕ} {m : ℕ → ℕ}

theorem jaconette_finite (p : DensityList f)
    (u : Tendsto m atTop atTop) (v : ∀ z, ∀ᶠ n in atTop, z ∈ S₀ n) :
    Tendsto (fun n => jaconetteScore (m n) (S₀ n)) atTop (𝓝 (gambierScore f)) := by
  have b : ∀ n z : ℕ, ¬3 ∣ z → 1/2 ≤ harborPhi ((fun _ _ : ℕ => 0) n z) :=
    fun _ _ _ => harbor_half.ge
  have r := (jaconette_readout p (by norm_num : (0:ℝ) < 1/2)
    (m:=fun n _ => m n) (k:=fun n _ => m n)
    (fun _ _ => u) (fun _ _ => u) b b v).1
  apply r.congr'
  filter_upwards [u.eventually (eventually_gt_atTop 1)] with n a
  exact jaconette_exact a _

end CollatzConjecture.Ceiling.FiniteVisitProducts

namespace CollatzConjecture.Ceiling.FiniteVisitProducts
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RayAccounting InwardBalance LocalBalanceSupport MaximalClassFrequencies ParentBalancePowers CommonOrbitPower InverseSquareAgreement
open RetainedRecordBounds (burlap_track)
open CertifiedTargetMargin (normal_vertex)
open BilinearVisitTest IncomparableVisitProduct UniformSurvivalClock CommonSetClockLaw FirstHitGaussian
open FourthLevelFlux (scale scale_pos)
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

/-- No real-valued data are needed to check a successful finite comparison. -/
def JaconettePass (d N : ℕ) (S : Finset ℕ) : Prop :=
  d * jaconetteLoad N S ≤ d * jaconetteCount N 8 ^ 2 + N ^ 2

lemma jaconette_pass (i : 0 < d) (a : 1 < N) (S : Finset ℕ) :
    JaconettePass d N S ↔ jaconetteScore N S ≤ 4/(d:ℝ) := by
  have b : 0 < (d:ℝ) := by exact_mod_cast i
  have v : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have q : JaconettePass d N S ↔
      (d:ℝ)*jaconetteLoad N S ≤ (d:ℝ)*jaconetteCount N 8^2+(N:ℝ)^2 := by
    unfold JaconettePass
    norm_cast
  rw [q,jaconetteScore,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) b]
  constructor <;> intro t <;> linarith only [t]

/-- Passing arbitrarily large samples at each fixed integer precision is enough.
Full Collatz implies eventual success at each such precision. -/
theorem jaconette_test (p : DensityList f)
    {S₀ : ℕ → Finset ℕ} {m : ℕ → ℕ}
    (u : Tendsto m atTop atTop) (v : ∀ z, ∀ᶠ n in atTop, z ∈ S₀ n) :
    (∀ d, 0 < d → ∀ k, ∃ n ≥ k, JaconettePass d (m n) (S₀ n)) ↔
      ∀ n : ℕ, 0 < n → ∃ j, collatzStep^[j] n = 1 := by
  have a := jaconette_finite p u v
  have b := u.eventually (eventually_gt_atTop 1)
  rw [← gambier_sign p]
  constructor
  · intro j
    by_contra! h
    obtain ⟨d,r⟩ := exists_nat_gt (4/gambierScore f)
    have l : 0 < (d:ℝ) := lt_trans (by positivity) r
    have i : 0 < d := by exact_mod_cast l
    have t : 4/(d:ℝ) < gambierScore f := by
      rwa [div_lt_iff₀ l,mul_comm,← div_lt_iff₀ h]
    obtain ⟨k,w⟩ := eventually_atTop.mp (b.and (a.eventually (lt_mem_nhds t)))
    obtain ⟨n,e,g⟩ := j d i k
    exact (show 4/(d:ℝ) < jaconetteScore (m n) (S₀ n) from (w n e).2).not_ge
      ((jaconette_pass i (w n e).1 _).mp g)
  intro h d i k
  have t := h.trans_lt (show 0 < 4/(d:ℝ) by positivity)
  obtain ⟨n,e,g,r⟩ := ((eventually_ge_atTop k).and (b.and (a.eventually (gt_mem_nhds t)))).exists
  exact ⟨n,e,(jaconette_pass i g _).mpr (le_of_lt r)⟩

end CollatzConjecture.Ceiling.FiniteVisitProducts
