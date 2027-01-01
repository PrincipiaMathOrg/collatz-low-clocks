import Collatz.Community.Ledger.HighCostMoment
import Collatz.Community.Ledger.ConditionalCostLaw
import Collatz.Community.Ledger.HarmonicCentral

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
# Exact central cost counts at every positive integer

Use the project's comparison at depth n, conditioned by an output
residue. Let N(n,y,l) count lists of n positive gaps of sum l with
output y modulo 3^n. B_n is the unconditioned sum law.

* anise_trace. At every positive integer y,
  2 * 3^n * N(n,y,2n) / binom(2n,n) tends to traceValue y.
* anise_center. Its difference from h n y is o(1) y^2, uniformly
  over all positive y.
* anise_point. More generally on every layer 6l >= 11n,
  3^n * N(n,y,l) / 2^l = h n y * B_n(l) + o(B_n(2n)) y^2,
  with the same uniformity, even when l changes. Far from the
  centre the error is in units of central mass.

Split at m = n - floor(n/4). Earlier errors are smoothed out by
the atom bound in HarmonicCentral and the total variation estimate
in ConditionalCostLaw. For the later errors use HighCostMoment
above 5k/3. Below it a central endpoint requires a long independent
remainder, so the fair variance bound applies.

Inspired by Eric Hou's question on cost layers. Total variation
alone would not imply a local limit on a single layer. No exclusion
of an escaping path or second cycle is asserted here.
-/

namespace CollatzConjecture.Ceiling.IntegerCentralLayer
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation ConditionalCostLaw HighCostMoment IntegerTritTrace HarmonicClockLaw HarmonicCentral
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

open Erdos1135.Tao Erdos1135.ND.PositiveDensity

variable {w : List ℕ+}

/-- A late low-cost defect needs an unusually long independent remainder
    to influence an individual central layer. -/
lemma anise_chebyshev (p : 0 < j) (q : j ≤ n) (u : 24*j+12*b+n ≤ 12*l) :
    (n:ℝ) * pineClock j (firAt l) b ≤ 288 := by
  rcases Nat.eq_zero_or_pos n with rfl|e
  · norm_num
  have g : (n:ℝ)^2 * pineClock j (firAt l) b ≤ 144 * (2*(j:ℝ)) := by
    refine le_of_tendsto_of_tendsto' (((pine_clock_sum j b (fir_test_at l)).mul_left
      ((n:ℝ)^2)).tendsto_sum_nat) (((pine_variance p).mul_left 144).tendsto_sum_nat) ?_
    intro t
    refine sum_le_sum fun i _ => ?_
    unfold firAt
    split
    · rename_i h
      have a : (n:ℝ) ≤ 12*((i:ℝ)-j) := by
        have v : n+12*j ≤ 12*i := by omega
        have z : (n:ℝ)+12*j ≤ 12*i := by exact_mod_cast v
        linarith only [z]
      have r : (n:ℝ)^2 ≤ 144*((i:ℝ)-j)^2 := by
        nlinarith only [pow_le_pow_left₀ (by positivity) a 2]
      rw [mul_one,← mul_assoc]
      exact mul_le_mul_of_nonneg_right r (pine_nn ..)
    rw [mul_zero,mul_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (pine_nn ..))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  have b : (j:ℝ) ≤ n := by exact_mod_cast q
  linarith only [g,b]

lemma anise_low (jkn : k+j+1=n) (v : 3*n ≤ 4*k) (t : 11*n ≤ 6*l)
    (u : 3*b < 5*k) :
    (n:ℝ) * pineClock j (firAt l) b ≤ 288 := by
  rcases Nat.eq_zero_or_pos j with rfl|p
  · rw [pine_clock_zero,firAt,ite_eq_right (by omega : b ≠ l),mul_zero]
    norm_num
  exact anise_chebyshev p (by omega) (by omega)

end CollatzConjecture.Ceiling.IntegerCentralLayer

namespace CollatzConjecture.Ceiling.IntegerCentralLayer
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation ConditionalCostLaw HighCostMoment IntegerTritTrace HarmonicClockLaw HarmonicCentral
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

open Erdos1135.Tao Erdos1135.ND.PositiveDensity

variable {w : List ℕ+}

lemma anise_cell (jkn : k+j+1=n) (v : 3*n ≤ 4*k) (t : 11*n ≤ 6*l)
    (y b : ℕ) :
    (n:ℝ)*(|oatDelta k y b| * pineClock j (firAt l) b) ≤
      288*|oatDelta k y b| + 2*((k+2:ℝ)*cuminFast k y b) := by
  rw [mul_left_comm]
  unfold cuminFast
  split
  · have g : (n:ℝ) ≤ 2*(k+2:ℝ) := by exact_mod_cast (show n ≤ 2*(k+2) by omega)
    have h := (mul_le_of_le_one_right (Nat.cast_nonneg n)
      (pine_clock_test j (fir_test_at l) b).2).trans g
    refine le_trans (mul_le_mul_of_nonneg_left h (abs_nonneg _)) ?_
    linarith only [abs_nonneg (oatDelta k y b)]
  · rename_i h
    rw [mul_zero,mul_zero,add_zero,mul_comm (288:ℝ)]
    exact mul_le_mul_of_nonneg_left (anise_low jkn v t (lt_of_not_ge h)) (abs_nonneg _)

lemma anise_update (jkn : k+j+1=n) (v : 3*n ≤ 4*k) (t : 11*n ≤ 6*l)
    (p : 0 < y)
    (b : ∀ s, ryeAbs k s y ≤ (y:ℝ)^2*B)
    (c : ∀ s, (k+2:ℝ)*cuminAmount k s y ≤ (y:ℝ)^2*C) :
    (n:ℝ) * |dillRead (k+1) y (pineClock j (firAt l)) -
      dillRead k y (pineClock (j+1) (firAt l))| ≤ (y:ℝ)^2*(288*B+2*C) := by
  have g := (dill_read (k+1) y (pine_clock_test j (fir_test_at l))).sub
    (dill_shifted p k j (fir_test_at l))
  refine le_of_tendsto' (g.tendsto_sum_nat.abs.const_mul (n:ℝ)) fun s => ?_
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (Nat.cast_nonneg n)) ?_
  rw [mul_sum]
  have z : (∑ i ∈ range s, (288*|oatDelta k y i| + 2*((k+2:ℝ)*cuminFast k y i))) ≤
      (y:ℝ)^2*(288*B+2*C) := by
    rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
    change 288*ryeAbs k s y + 2*((k+2:ℝ)*cuminAmount k s y) ≤ _
    linarith only [b s,c s]
  refine le_trans (sum_le_sum ?_) z
  intro i _
  rw [← sub_mul,abs_mul,abs_of_nonneg (pine_clock_test j (fir_test_at l) i).1]
  exact anise_cell jkn v t y i

end CollatzConjecture.Ceiling.IntegerCentralLayer

namespace CollatzConjecture.Ceiling.IntegerCentralLayer
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation ConditionalCostLaw HighCostMoment IntegerTritTrace HarmonicClockLaw HarmonicCentral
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

open Erdos1135.Tao Erdos1135.ND.PositiveDensity

variable {w : List ℕ+}

lemma anise_steps :
    ∃ E : ℕ → ℝ, Summable E ∧ (∀ k, 0 ≤ E k) ∧
    ∀ k j n l y : ℕ, k+j+1=n → 3*n ≤ 4*k → 11*n ≤ 6*l → 0 < y →
      (n:ℝ) * |dillRead (k+1) y (pineClock j (firAt l)) -
        dillRead k y (pineClock (j+1) (firAt l))| ≤ (y:ℝ)^2*E k := by
  obtain ⟨B,h,b,d⟩ := rye_envelope
  obtain ⟨C,j,c,g⟩ := cumin_joint
  refine ⟨fun k => 288*B k+2*C k,(h.mul_left 288).add (j.mul_left 2),fun k =>
    add_nonneg (mul_nonneg (by norm_num) (b k)) (mul_nonneg (by norm_num) (c k)),?_⟩
  exact fun k i n l y u v t p =>
    anise_update u v t p (fun s => d k y s p) (fun s => g k y s p)

set_option maxHeartbeats 85000 in
theorem anise_span (e : 0 < ε) :
    ∃ K : ℕ, ∀ n m l y : ℕ, K ≤ m → m ≤ n → 3*n ≤ 4*m → 11*n ≤ 6*l → 0 < y →
      (n:ℝ)*|dillRead n y (firAt l) - dillRead m y (pineClock (n-m) (firAt l))| ≤
        (y:ℝ)^2*ε := by
  obtain ⟨E,v,z,h⟩ := anise_steps
  obtain ⟨K,b⟩ := ((tendsto_sum_nat_add E).eventually (gt_mem_nhds e)).exists
  refine ⟨K,fun n m l y a u r t p => ?_⟩
  have q : ∑ i ∈ Ico m n, E i ≤ ε := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (show Ico m n ⊆ Ico K n from fun i hi => mem_Ico.mpr
        ⟨a.trans (mem_Ico.mp hi).1,(mem_Ico.mp hi).2⟩) (fun i _ _ => z i)) ?_
    rw [sum_Ico_eq_sum_range]
    simp_rw [Nat.add_comm K]
    exact (((summable_nat_add_iff K).mpr v).sum_le_tsum _ (fun i _ => z _)).trans b.le
  let g := fun i => dillRead i y (pineClock (n-i) (firAt l))
  have j : g n = dillRead n y (firAt l) := by simp [g,pine_clock_zero]
  have w : g m = dillRead m y (pineClock (n-m) (firAt l)) := rfl
  rw [← j,← w, ← sum_Ico_sub g u]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (Nat.cast_nonneg n))
    (le_trans ?_ (mul_le_mul_of_nonneg_left q (sq_nonneg _)))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨i₁,i₂⟩ := mem_Ico.mp hi
  dsimp only [g]
  rw [show n-i=n-(i+1)+1 by omega]
  exact h i _ n l y (by omega) (by omega) t p

end CollatzConjecture.Ceiling.IntegerCentralLayer

namespace CollatzConjecture.Ceiling.IntegerCentralLayer
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation ConditionalCostLaw HighCostMoment IntegerTritTrace HarmonicClockLaw HarmonicCentral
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

open Erdos1135.Tao Erdos1135.ND.PositiveDensity

variable {w : List ℕ+}

lemma anise_scale (C : ℝ) (n y : ℕ) (f : ℕ → ℝ) :
    dillRead n y (fun i => C * f i) = C * dillRead n y f := by
  rw [dillRead,dillRead,← tsum_mul_left]
  exact tsum_congr fun _ => mul_left_comm ..

lemma anise_early (e : 0 < ε) :
    ∃ K : ℕ, ∀ n m a l y : ℕ, K ≤ m → m ≤ n → 2 ≤ n-m → a^2 < n-m → 0 < y →
      (a:ℝ)*|dillRead m y (pineClock (n-m) (firAt l)) - h n y * pineClock n (firAt l) 0| <
        (y:ℝ)^2*ε := by
  obtain ⟨k,g⟩ := dill_reserve (half_pos e)
  obtain ⟨r,h₁⟩ := eventually_atTop.mp (dill_uniform (half_pos e))
  refine ⟨max k r,fun n m a l y b u t q p => ?_⟩
  have v := h₁ m ((le_max_right ..).trans b) y p _ (fir_atom_test t q l)
  rw [anise_scale,fir_clock_mul,pine_compose (fir_test_at l),Nat.add_sub_of_le u,
    mul_left_comm (h m y),← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg a)] at v
  have w : (a:ℝ)*|h m y * pineClock n (firAt l) 0 -
      h n y * pineClock n (firAt l) 0| ≤ (y:ℝ)^2*(ε/2) := by
    rw [← sub_mul,abs_mul,mul_left_comm,abs_sub_comm]
    have z := pine_test (fir_atom_test (by omega : 2 ≤ n) (by omega : a^2 < n) l) 0
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg a)] at z
    refine le_trans (mul_le_of_le_one_right (abs_nonneg _) z) ((dill_stable p u).trans ?_)
    exact le_trans (sum_le_sum_of_subset_of_nonneg
      (show Ico m n ⊆ Ico k n from fun i hi => by
        simp only [mem_Ico] at hi ⊢
        omega) (fun _ _ _ => dill_loss_nn ..)) (g n y p)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (abs_sub_le _ (h m y * pineClock n (firAt l) 0) _) (Nat.cast_nonneg a)) ?_
  rw [mul_add]
  linarith only [v,w]

end CollatzConjecture.Ceiling.IntegerCentralLayer

namespace CollatzConjecture.Ceiling.IntegerCentralLayer
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation ConditionalCostLaw HighCostMoment IntegerTritTrace HarmonicClockLaw HarmonicCentral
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

open Erdos1135.Tao Erdos1135.ND.PositiveDensity

variable {w : List ℕ+}

lemma anise_atom (n y l : ℕ) :
    dillRead n y (firAt l) = oatMass n y l := by
  simp [dillRead,firAt]

/-- At every layer above 11n/6, the atom error is o(y² / sqrt(n))
    with a single onset for all layer and output choices. -/
theorem anise_uniform (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a l y : ℕ, 4*(a^2+2) ≤ n → 11*n ≤ 6*l → 0 < y →
      (a:ℝ)*|oatMass n y l - h n y * pineClock n (firAt l) 0| < (y:ℝ)^2*ε := by
  obtain ⟨K,r⟩ := anise_span (half_pos e)
  obtain ⟨L,s⟩ := anise_early (half_pos e)
  filter_upwards [eventually_ge_atTop (4*(K+L))] with n b
  intro a l y q w p
  let m := n-n/4
  have v := r n m l y (by unfold m;omega) (by unfold m;omega) (by unfold m;omega) w p
  have t := s n m a l y (by unfold m;omega) (by unfold m;omega) (by unfold m;omega)
    (by unfold m;omega) p
  have j : (a:ℝ) ≤ n := by
    have d : a ≤ a^2 := Nat.le_self_pow (by decide) _
    exact_mod_cast (show a ≤ n by omega)
  rw [← anise_atom n y l]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_sub_le _
    (dillRead m y (pineClock (n-m) (firAt l))) _) (Nat.cast_nonneg a)) ?_
  rw [mul_add]
  have u := (mul_le_mul_of_nonneg_right j (abs_nonneg _)).trans v
  linarith only [u,t]

end CollatzConjecture.Ceiling.IntegerCentralLayer

namespace CollatzConjecture.Ceiling.IntegerCentralLayer
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation ConditionalCostLaw HighCostMoment IntegerTritTrace HarmonicClockLaw HarmonicCentral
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

open Erdos1135.Tao Erdos1135.ND.PositiveDensity

variable {w : List ℕ+}

/-- A relative estimate in units of one central atom of the fair clock.
    The actual mass at an integer is not used as a divisor. -/
theorem anise_point (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ l y : ℕ, 11*n ≤ 6*l → 0 < y →
      |oatMass n y l / firCenter n -
        h n y * pineClock n (firAt l) 0 / firCenter n| < (y:ℝ)^2*ε := by
  filter_upwards [anise_uniform (by positivity : 0 < ε/128),
    eventually_ge_atTop 256] with n q b
  intro l y t p
  have v := fir_root (by omega : 2 ≤ n/128)
  have g : n ≤ 1024*(firRoot (n/128))^2 := by omega
  have u := q (firRoot (n/128)) l y (by omega) t p
  refine (fir_normalize (by omega : 0 < n) g _ _).trans_lt ?_
  rw [div_mul_cancel₀ _ (fir_center_pos n).ne']
  linarith only [u]

lemma anise_identity (n y : ℕ) :
    oatMass n y (2*n) / firCenter n =
      2*3^n*ryeCount n y (2*n)/(n.centralBinom:ℝ) := by
  rw [rye_probability,firCenter,pow_mul,show (2:ℝ)^2=4 by norm_num]
  have z := Nat.centralBinom_pos n
  field_simp

theorem anise_center (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, 0 < y →
      |2*3^n*ryeCount n y (2*n)/(n.centralBinom:ℝ) - h n y| < (y:ℝ)^2*ε := by
  filter_upwards [anise_point e,eventually_gt_atTop 0] with n q u
  intro y p
  have v := q (2*n) y (by omega) p
  rw [anise_identity,fir_center_eq u,mul_div_cancel_right₀ _ (fir_center_pos n).ne'] at v
  exact v

/-- For every positive integer, a single unweighted count in each table
    converges, after normalization, to the full integer trace. -/
theorem anise_trace (p : 0 < y) :
    Tendsto (fun n => 2*3^n*ryeCount n y (2*n)/(n.centralBinom:ℝ))
      atTop (𝓝 (traceValue y)) := by
  have g : Tendsto (fun n => 2*3^n*ryeCount n y (2*n)/(n.centralBinom:ℝ) - h n y)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε e
    filter_upwards [anise_center (by positivity : 0 < ε/(y:ℝ)^2)] with n q
    have d := q y p
    rw [mul_div_cancel₀ _ (by positivity)] at d
    rwa [Real.dist_eq,sub_zero]
  have t := g.add (positive_integer_trace y p)
  rw [zero_add] at t
  exact t.congr fun _ => sub_add_cancel ..

end CollatzConjecture.Ceiling.IntegerCentralLayer
