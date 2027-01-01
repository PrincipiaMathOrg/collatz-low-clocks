import Collatz.Community.Ledger.FutureReciprocalLevels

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
# Rates for signed level deficits at 4

For DreamingOfClouds in general chat b1e8a47c. Generalizes
wharf_delay_iff of FutureReciprocalLevels using the same two
finite inequalities. The input w is nonnegative, nondecreasing,
at most linear, with w(3n) <= A w(n) from n=1.

* challis_iff, challis_equiv. Each of the following three
  sequences is bounded above if and only if the other two are.
    w(n) * (scale-lakeLevel n)
    w(n) * deltaDelay delta_gate n
    w(n) times the mean signed level deficit over [n,2n)
* challis_power, challis_beta, challis_intervals. This includes
  every power n^beta with real beta in [0,1].
* challis_test. A bound for the signed interval expression at
  any such w tending to infinity implies both official steps.
  challis_log_test uses w(n) = log(n+1).

No decay estimate on the actual map is assumed established.
-/

namespace CollatzConjecture.Ceiling.WeightedReciprocalRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParitySurvivors PositiveStopLaw FutureReciprocalLevels HarmonicLevels
open Frontier (density_list)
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

/-- Nonnegative increasing weight with at most linear growth
and a bounded ratio on a tripling of the date. -/
def ChallisScale (w : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ w n) ∧ Monotone w ∧
  ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n → w n ≤ A*n ∧ w (3*n) ≤ A*w n

/-- Only the upper bound is imposed. -/
def ChallisRate (w f : ℕ → ℝ) : Prop :=
  ∃ (L : ℕ) (B : ℝ), 0 < B ∧ ∀ n ≥ L, w n * f n ≤ B

def ChallisWindow (w : ℕ → ℝ) : Prop :=
  ∃ (L : ℕ) (B : ℝ), 0 < B ∧ ∀ n ≥ L,
    w n * ((n:ℝ)*scale-wharfSum n n) ≤ n*B

noncomputable def challisGap (n : ℕ) := scale - lakeLevel n

theorem challis_power (p : 0 ≤ β) (q : β ≤ 1) :
    ChallisScale (fun n => (n:ℝ)^β) := by
  refine ⟨fun _ => by positivity,fun a b h =>
    Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h) p,3,by norm_num,?_⟩
  intro n v
  have g : (1:ℝ) ≤ n := by exact_mod_cast v
  have r := Real.rpow_le_rpow_of_exponent_le g q
  rw [Real.rpow_one] at r
  refine ⟨by linarith,?_⟩
  have a := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) q
  rw [Real.rpow_one] at a
  dsimp only
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_right a (by positivity)

lemma challis_window (h : ChallisScale w) (g : ChallisRate w challisGap) :
    ChallisWindow w := by
  obtain ⟨L,B,p,v⟩ := g
  refine ⟨L,B,p,?_⟩
  intro m u
  have c (i : ℕ) (_ : i ∈ range m) : w m * (scale-lakeLevel (i+m)) ≤ B := by
    by_cases q : 0 ≤ scale - lakeLevel (i+m)
    · exact (mul_le_mul_of_nonneg_right (h.2.1 (by omega : m ≤ i+m)) q).trans
        (v (i+m) (by omega))
    exact (mul_nonpos_of_nonneg_of_nonpos (h.1 m) (le_of_not_ge q)).trans p.le
  have d := sum_le_sum c
  rw [← mul_sum,sum_sub_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,
    ← wharfSum] at d
  exact d

end CollatzConjecture.Ceiling.WeightedReciprocalRates

namespace CollatzConjecture.Ceiling.WeightedReciprocalRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParitySurvivors PositiveStopLaw FutureReciprocalLevels HarmonicLevels
open Frontier (density_list)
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

lemma challis_delay (h : ChallisScale w) (g : ChallisWindow w) :
    ChallisRate w (deltaDelay delta_gate) := by
  obtain ⟨L,B,u,b⟩ := g
  obtain ⟨A,a,r⟩ := h.2.2
  obtain ⟨D,s⟩ := eventually_atTop.1
    (wharf_loss_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  refine ⟨2*(L+D+1),A*(B+A),by positivity,?_⟩
  intro n v
  let m := n / 2
  have y : L+D+1 ≤ m := by unfold m;omega
  have p : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨c,d⟩ := r m (by omega)
  have f : (m:ℝ)*deltaDelay delta_gate n ≤ (m*scale-wharfSum m m)+1 := by
    refine (mul_le_mul_of_nonneg_left (delta_decreasing delta_gate
      (by unfold m;omega : m+m ≤ n)) p.le).trans ?_
    have l : wharfLoss m < 1 := s m (by omega)
    linarith only [wharf_mean m m,l]
  have z : w m * deltaDelay delta_gate n ≤ B+A := by
    apply le_of_mul_le_mul_left _ p
    have e := mul_le_mul_of_nonneg_left f (h.1 m)
    rw [mul_add,mul_one] at e
    linarith only [e,b m (by omega),c]
  apply (mul_le_mul_of_nonneg_right ((h.2.1
    (by unfold m;omega : n ≤ 3*m)).trans d) (delta_tail_nn delta_gate n)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left z a.le

lemma challis_level (h : ChallisScale w) (g : ChallisRate w (deltaDelay delta_gate)) :
    ChallisRate w challisGap := by
  obtain ⟨L,B,u,b⟩ := g
  obtain ⟨A,a,r⟩ := h.2.2
  obtain ⟨R,C,_,s,f⟩ := wharf_slack
  refine ⟨2*(L+R+1),A*(B+A*C),by positivity,?_⟩
  intro n v
  let m := n / 2
  have y : L+R+1 ≤ m := by unfold m;omega
  have p : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have z : 0 < (m:ℝ) := by linarith
  obtain ⟨c,d⟩ := r m (by omega)
  have l := (h.2.1 (by unfold m;omega : n ≤ 3*m)).trans d
  have e := f n m m (by omega) (by unfold m;omega)
  apply (mul_le_mul_of_nonneg_left e (h.1 n)).trans
  apply (mul_le_mul_of_nonneg_right l (add_nonneg (delta_tail_nn delta_gate m)
    (by positivity))).trans
  rw [mul_assoc,mul_add]
  apply mul_le_mul_of_nonneg_left _ a.le
  apply add_le_add (b m (by omega))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have q : (m:ℝ) ≤ (m:ℝ)^4 := le_self_pow₀ p (by decide)
  linarith only [mul_le_mul_of_nonneg_right (c.trans (mul_le_mul_of_nonneg_left q a.le)) s.le]

end CollatzConjecture.Ceiling.WeightedReciprocalRates

namespace CollatzConjecture.Ceiling.WeightedReciprocalRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParitySurvivors PositiveStopLaw FutureReciprocalLevels HarmonicLevels
open Frontier (density_list)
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

theorem challis_iff (h : ChallisScale w) :
    ChallisRate w challisGap ↔ ChallisRate w (deltaDelay delta_gate) :=
  ⟨fun g => challis_delay h (challis_window h g),challis_level h⟩

theorem challis_equiv (h : ChallisScale w) :
    ChallisRate w challisGap ↔ ChallisWindow w :=
  ⟨challis_window h,fun g => challis_level h (challis_delay h g)⟩

theorem challis_beta (p : 0 ≤ β) (q : β ≤ 1) :
    ChallisRate (fun n => (n:ℝ)^β) challisGap ↔
      ChallisRate (fun n => (n:ℝ)^β) (deltaDelay delta_gate) :=
  challis_iff (challis_power p q)

theorem challis_intervals (p : 0 ≤ β) (q : β ≤ 1) :
    ChallisRate (fun n => (n:ℝ)^β) challisGap ↔
      ChallisWindow (fun n => (n:ℝ)^β) :=
  challis_equiv (challis_power p q)

/-- A sub-power example with unbounded weight. -/
theorem challis_log : ChallisScale (fun n => Real.log ((n:ℝ)+1)) := by
  refine ⟨fun n => Real.log_nonneg (by simp),fun a b h =>
    Real.log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr h) _),
    3,by norm_num,?_⟩
  intro n v
  have g : (1:ℝ) ≤ n := by exact_mod_cast v
  dsimp only
  constructor
  · linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)+1),g]
  · have f : ((3*n:ℕ):ℝ)+1 ≤ ((n:ℝ)+1)^3 := by
      push_cast
      nlinarith only [sq_nonneg (n:ℝ),pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3]
    rw [show (3:ℝ)=((3:ℕ):ℝ) by simp,← Real.log_pow]
    exact Real.log_le_log (by positivity) f

end CollatzConjecture.Ceiling.WeightedReciprocalRates

namespace CollatzConjecture.Ceiling.WeightedReciprocalRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParitySurvivors PositiveStopLaw FutureReciprocalLevels HarmonicLevels
open Frontier (density_list)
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

theorem challis_zero : Tendsto (deltaDelay delta_gate) atTop (𝓝 0) ↔
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  obtain ⟨f,p⟩ := density_list
  have v := delta_limit delta_gate p
  have g : Tendsto basinOneFraction atTop (𝓝 (f 1)) := p 1
  have e := harmonic_home g
  constructor
  · intro l
    have d := tendsto_nhds_unique v l
    have s : scale*f 1 = scale := by linarith
    rw [s] at e
    exact open_steps_of_collatz (harmonic_exact.mp e)
  intro h
  have r := tendsto_nhds_unique e (harmonic_exact.mpr (collatz_of_open_steps h.1 h.2))
  rwa [show scale*(1-f 1) = 0 by linarith] at v

theorem challis_test (h : ChallisScale w) (u : Tendsto w atTop atTop)
    (g : ChallisWindow w) : NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply challis_zero.mp
  obtain ⟨L,B,_,t⟩ := challis_delay h g
  have d : Tendsto (fun n => B/w n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d
    (Eventually.of_forall (delta_tail_nn delta_gate))
  filter_upwards [eventually_ge_atTop L,u.eventually_gt_atTop 0] with n p q
  exact (le_div_iff₀ q).mpr (by rw [mul_comm];exact t n p)

theorem challis_log_test (g : ChallisRate (fun n => Real.log ((n:ℝ)+1)) challisGap) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  have u : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (show Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop from
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num))
        tendsto_natCast_atTop_atTop)
  exact challis_test challis_log u (challis_window challis_log g)

end CollatzConjecture.Ceiling.WeightedReciprocalRates
