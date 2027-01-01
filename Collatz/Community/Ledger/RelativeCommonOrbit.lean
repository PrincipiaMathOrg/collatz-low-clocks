import Collatz.Community.Ledger.SharpSurvivalComparison
import Collatz.Community.Ledger.CommonOrbitPower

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
# Relative precision for the full common-set law on arbitrary rectangles

Thanks to the CommonLaw and first-landing work and to the estimate
of Sven Ullrich in RareOctaveFlux. Use the ordinary map F. For x,y
write C(x,y) for the intersection of full forward orbits, with no
deadline or bound on heights. Write mu for any CommonLaw.

* breeze_law. Extend the relative estimate for stable events to
  [1,N] of arbitrary length. Use the grids in RelativeOctaveMean
  on the last incomplete octave.
* mist_row. Uniform comparison with any one fixed reference orbit.
  The reference may change at every comparison. In particular
  mist_visits allows targets larger than both samples.
* mist_law. Draw x and y independently from [1,N] and [1,M].
  For any a and epsilon>0, for large t, both N,M >= 2^(1200*t),
  every predicate Q on sets of naturals satisfies
     |Pr(Q(C(x,y))) - mu(Q)| <= epsilon*mu(Q) + B/t^a.
  The error is simultaneous for the events and both sizes.
* mist_rare. The ratio tends uniformly to 1 if mu(Q) >= t^(-a).

Trim the first orbit to its first odd landing. For any one
reference orbit the change to the whole intersection has
exponentially small frequency by CommonOrbitPower. Trimming
produces a stable predicate above the cutoff. Compare one
coordinate at a time and take the limit on the diagonal.

This improves the observation of the common-set law. It does
not assert the vanishing of any term of the law.
-/

namespace CollatzConjecture.Ceiling.RelativeCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison
open CommonOrbitPower (orbit_landing_power)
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
lemma breeze_cross (z : 0 < X) (p : 1 ≤ Y) (q : Y ≤ 2) :
    ∃ h ∈ range (⌊Real.log 2 / X⌋₊+1), Real.exp X ^ h ≤ Y ∧ Y ≤ Real.exp X ^ (h+1) := by
  let d := Real.log Y / X
  have t : 0 < Y := by linarith
  have f : 0 ≤ d := div_nonneg (Real.log_nonneg p) z.le
  have g : (↑⌊d⌋₊:ℝ)*X ≤ Real.log Y := (le_div_iff₀ z).mp (Nat.floor_le f)
  have l := (div_lt_iff₀ z).mp (Nat.lt_floor_add_one (Real.log Y/X))
  refine ⟨⌊d⌋₊,mem_range.mpr (Nat.lt_succ_of_le ?_),?_,?_⟩
  · exact Nat.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log t q) z.le)
  · rw [← Real.exp_nat_mul]
    exact (Real.exp_le_exp.mpr g).trans (Real.exp_log t).le
  · rw [← Real.exp_nat_mul,Nat.cast_succ]
    exact (Real.exp_log t).symm.le.trans (Real.exp_le_exp.mpr l.le)

lemma breeze_cell (z : 0 < X) (v : ℕ → ℝ) (p : ∀ n, 1 ≤ v n) (q : ∀ n, v n ≤ 2) :
    ∃ h : ℕ, ∀ᶠ n in windAlong, Real.exp X ^ h ≤ v n ∧ v n ≤ Real.exp X ^ (h+1) := by
  have f : ∀ᶠ n in windAlong, ∃ h ∈ range (⌊Real.log 2 / X⌋₊+1),
      Real.exp X ^ h ≤ v n ∧ v n ≤ Real.exp X ^ (h+1) :=
    Eventually.of_forall fun n => breeze_cross z (p n) (q n)
  obtain ⟨h,_,u⟩ := (Finset.frequently_exists _).mp f.frequently
  exact ⟨h,Ultrafilter.frequently_iff_eventually.mp u⟩

end CollatzConjecture.Ceiling.RelativeCommonOrbit

namespace CollatzConjecture.Ceiling.RelativeCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison
open CommonOrbitPower (orbit_landing_power)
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
lemma breeze_squeeze (p : 0 ≤ ρ) (x : ℝ) (h : ℕ)
    (l : Real.exp x ^ h ≤ Y) (u : Y ≤ Real.exp x ^ (h+1))
    (v : (∑ k ∈ range h, Real.exp x^k) * (ρ*x) ≤ X)
    (w : X ≤ Real.exp x * ((∑ k ∈ range (h+1), Real.exp x^k) * (ρ*x))) :
    ρ * (Y-Real.exp x) ≤ Real.exp x^2 * X ∧
      X ≤ Real.exp x * ρ * (Y*Real.exp x-1) := by
  let A (m : ℕ) := ∑ k ∈ range m, Real.exp x^k
  have s (m : ℕ) : 0 ≤ A m := sum_nonneg fun _ _ => by positivity
  have r (m : ℕ) : A m * (Real.exp x - 1) = Real.exp x^m - 1 := geom_sum_mul _ _
  obtain ⟨b,c⟩ := wind_factor x
  constructor
  · calc
      _ ≤ ρ * (Real.exp x^(h+1) - Real.exp x) :=
        mul_le_mul_of_nonneg_left (sub_le_sub u le_rfl) p
      _ = Real.exp x * ρ * (A h*(Real.exp x-1)) := by rw [r,pow_succ];ring
      _ ≤ Real.exp x * ρ * (A h*(Real.exp x*x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (s _)) (by positivity)
      _ = Real.exp x^2 * (A h * (ρ*x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left v (sq_nonneg _)
  · calc
      _ ≤ Real.exp x * ρ * (A (h+1) * x) := w.trans_eq (by unfold A;ring)
      _ ≤ Real.exp x * ρ * (A (h+1)*(Real.exp x-1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c (s _)) (by positivity)
      _ ≤ _ := by
        rw [r,pow_succ]
        exact mul_le_mul_of_nonneg_left
          (sub_le_sub (mul_le_mul_of_nonneg_right l (Real.exp_pos x).le) le_rfl) (by positivity)

lemma breeze_pin (h : ∀ i j, 0 < windLog i j →
    ρ * (Y-Real.exp (windLog i j)) ≤ Real.exp (windLog i j)^2 * X ∧
      X ≤ Real.exp (windLog i j) * ρ * (Y*Real.exp (windLog i j)-1)) :
    X = ρ * (Y-1) := by
  obtain ⟨i,j,p,t⟩ := wind_seeds
  have e := t.rexp
  rw [Real.exp_zero] at e
  have a := le_of_tendsto_of_tendsto' ((e.const_sub Y).const_mul ρ)
    ((e.pow 2).mul_const X) (fun n => (h _ _ (p n)).1)
  have b := ge_of_tendsto' ((e.mul_const ρ).mul ((e.const_mul Y).sub_const 1))
    (fun n => (h _ _ (p n)).2)
  linarith only [a,b]

end CollatzConjecture.Ceiling.RelativeCommonOrbit

namespace CollatzConjecture.Ceiling.RelativeCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison
open CommonOrbitPower (orbit_landing_power)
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
noncomputable def breezeRatio (u : WindRow) (m : ℕ) := (m:ℝ)/(2:ℝ)^u.j
noncomputable def breezeRaw (a : ℕ) (u : WindRow) (m : ℕ) := windPlain a u (2^u.j) m

lemma breeze_range (u : WindRow) (p : 2^u.j ≤ N) (q : N ≤ 2*2^u.j) :
    1 ≤ breezeRatio u N ∧ breezeRatio u N ≤ 2 := by
  rw [breezeRatio,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),one_mul]
  exact ⟨by exact_mod_cast p,by exact_mod_cast q⟩

lemma breeze_bracket (a : ℕ) (u : WindRow) (z : 0 < windLog i j) (h : ℕ)
    (l : i*(h+1) ≤ u.j) (p : Real.exp (windLog i j)^h ≤ breezeRatio u N)
    (q : breezeRatio u N ≤ Real.exp (windLog i j)^(h+1)) :
    windPack a u i j h ≤ breezeRaw a u N ∧
    breezeRaw a u N ≤ Real.exp (windLog i j)*windPack a u i j (h+1) := by
  have v := (Nat.mul_le_mul_left i (Nat.le_succ h)).trans l
  have x : windGrid u i j h ≤ N := by
    rw [← Nat.cast_le (α:=ℝ),wind_power u v]
    exact (le_div_iff₀' (by positivity)).mp p
  have y : N ≤ windGrid u i j (h+1) := by
    rw [← Nat.cast_le (α:=ℝ),wind_power u l]
    exact (div_le_iff₀' (by positivity)).mp q
  exact ⟨(wind_pack a u z h v).1.trans (wind_plain_le _ _ _ x),
    (wind_plain_le _ _ _ y).trans (wind_pack a u z (h+1) l).2⟩

variable {w : ℕ → WindRow}

lemma breeze_raw_limit (b : WindLarge w) (a : ℕ) (m : ℕ → ℕ)
    (p : ∀ n, 2^(w n).j ≤ m n) (q : ∀ n, m n ≤ 2*2^(w n).j) :
    ∃ B, Tendsto (fun n => breezeRaw a (w n) (m n)) windAlong (𝓝 B) := by
  obtain ⟨C,_,s⟩ := wind_raw_limit b a 0 0
  have t := s.eventually (gt_mem_nhds (show C < C+1 by linarith))
  have g : ∀ᶠ n in windAlong, |breezeRaw a (w n) (m n)| ≤ C+1 := by
    filter_upwards [t] with n v
    have d := wind_plain_le a (w n) (2^(w n).j) (q n)
    rw [wind_plain_raw] at d
    have r := wind_plain_le a (w n) (2^(w n).j) (p n)
    rw [show windPlain a (w n) (2^(w n).j) (2^(w n).j) = 0 by simp [windPlain]] at r
    rw [breezeRaw,abs_of_nonneg r]
    exact d.trans (le_of_lt v)
  obtain ⟨B,_,u⟩ := wind_take g
  exact ⟨B,u⟩

end CollatzConjecture.Ceiling.RelativeCommonOrbit

namespace CollatzConjecture.Ceiling.RelativeCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison
open CommonOrbitPower (orbit_landing_power)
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
variable {w : ℕ → WindRow}

theorem breeze_read (b : WindLarge w) (r : 0 ≤ ρ) (m : ℕ → ℕ)
    (p : ∀ n, 2^(w n).j ≤ m n) (q : ∀ n, m n ≤ 2*2^(w n).j)
    (t : Tendsto (fun n => windRatio a (w n)) windAlong (𝓝 ρ))
    (d : Tendsto (fun n => breezeRatio (w n) (m n)) windAlong (𝓝 Y))
    (v : Tendsto (fun n => breezeRaw a (w n) (m n)) windAlong (𝓝 X)) :
    X = ρ * (Y-1) := by
  apply breeze_pin
  intro i j z
  have f n := breeze_range _ (p n) (q n)
  obtain ⟨h,u⟩ := breeze_cell z _ (fun n => (f n).1) (fun n => (f n).2)
  have g : ∀ᶠ n in windAlong, i*(h+1) < (w n).j := wind_apart b _
  apply breeze_squeeze r _ h (ge_of_tendsto d (u.mono fun _ s => s.1))
    (le_of_tendsto d (u.mono fun _ s => s.2))
  · exact le_of_tendsto_of_tendsto (wind_pack_limit b t i j h) v
      ((g.and u).mono fun _ s => (breeze_bracket a _ z h s.1.le s.2.1 s.2.2).1)
  exact le_of_tendsto_of_tendsto v ((wind_pack_limit b t i j (h+1)).const_mul _)
    ((g.and u).mono fun _ s => (breeze_bracket a _ z h s.1.le s.2.1 s.2.2).2)

theorem breeze_uniform (a : ℕ) (e : 0 < ε) :
    ∃ D : ℕ, ∀ u : WindRow, D ≤ u.t → ∀ N, 2^u.j ≤ N → N ≤ 2*2^u.j →
      |breezeRaw a u N - windRatio a u * (breezeRatio u N - 1)| ≤ ε := by
  by_contra! h
  choose v l m p q g using h
  have b := wind_row_limit v l
  obtain ⟨r,o,_,t⟩ := wind_ratio_limit a v
  obtain ⟨X,k⟩ := breeze_raw_limit b a m p q
  have f n := breeze_range _ (p n) (q n)
  have z : ∀ᶠ n in windAlong, |breezeRatio (v n) (m n)| ≤ 2 :=
    Eventually.of_forall fun n => abs_le.mpr ⟨(by norm_num : (-2:ℝ) ≤ 1).trans (f n).1,(f n).2⟩
  obtain ⟨Y,_,d⟩ := wind_take z
  have s := (k.sub (t.mul (d.sub_const 1))).abs
  rw [breeze_read b o m p q t d k,sub_self,abs_zero] at s
  exact e.not_ge (ge_of_tendsto' s fun n => (g n).le)

end CollatzConjecture.Ceiling.RelativeCommonOrbit

namespace CollatzConjecture.Ceiling.RelativeCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison
open CommonOrbitPower (orbit_landing_power)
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
lemma breeze_clear (u : WindRow) (a N : ℕ)
    (p : |breezeRaw a u N - windRatio a u * (breezeRatio u N - 1)| ≤ ε) :
    |(∑ x ∈ Ico (2^u.j) N, u.f x) - u.ρ*((N:ℝ)-2^u.j)| ≤
      (ε*u.ρ+ε/(u.t:ℝ)^a)*2^u.j := by
  let L := (2:ℝ)^u.j
  have f : breezeRaw a u N - windRatio a u * (breezeRatio u N - 1) =
      ((∑ x ∈ Ico (2^u.j) N, u.f x)-u.ρ*(N-L)) / L / windPrice a u := by
    have t : 0 < L := by unfold L;positivity
    have y := wind_price a u
    change ((_ / L / windPrice a u) - u.ρ/windPrice a u*((N:ℝ)/L-1)) = _
    field_simp
  rw [f,abs_div,abs_div,abs_of_pos (wind_price a u),abs_of_pos (by unfold L;positivity : 0 < L),
    div_le_iff₀ (wind_price a u),div_le_iff₀ (by unfold L;positivity : 0 < L),
    windPrice,mul_add,mul_one_div] at p
  exact p

lemma breeze_slice (a : ℕ) (e : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ t j H N, D ≤ t → 6*t ≤ j → H ≤ 2^(3*t) →
    2^j ≤ N → N ≤ 2*2^j → ∀ P : ℕ → Prop, facetStable H P → ∀ ρ, facetMean P ρ →
    |(∑ x ∈ Ico (2^j) N, flag (P x)) - ρ*((N:ℝ)-2^j)| ≤
      (ε*ρ + ε/(t:ℝ)^a)*2^j := by
  obtain ⟨D,s⟩ := breeze_uniform a e
  refine ⟨D+1,by omega,?_⟩
  intro t j H N p q v l h P f ρ u
  have g : 2^(2*t)*H ≤ 2^j := by
    refine (Nat.mul_le_mul_left _ v).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let w : WindRow := ⟨t,j,H,fun x => flag (P x),ρ,by omega,by omega,g,
    fun _ => (flag_bounds _).1,delta_flag P,skerry_stable f,u.nn,skerry_mean u⟩
  exact breeze_clear w a N (s w (show D ≤ t by omega) _ l h)

end CollatzConjecture.Ceiling.RelativeCommonOrbit

namespace CollatzConjecture.Ceiling.RelativeCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison
open CommonOrbitPower (orbit_landing_power)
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
lemma breeze_shift (P : ℕ → Prop) (q : 0 < N) :
    |positiveStartsFraction P N*N - ∑ x ∈ range N, flag (P x)| ≤ 1 := by
  have t : 0 < (N:ℝ) := by positivity
  have v := gust_difference P N
  rw [Av,sub_div' (by positivity),abs_div,abs_of_pos t,div_le_div_iff_of_pos_right t] at v
  exact v

lemma breeze_add {V W : ℝ} (p : 0 ≤ V) (q : 0 ≤ W) (l : 2^j ≤ N)
    (u : |positiveStartsFraction P (2^j)-ρ| ≤ V)
    (h : |(∑ x ∈ Ico (2^j) N, flag (P x)) - ρ*((N:ℝ)-2^j)| ≤ W*2^j) :
    |positiveStartsFraction P N - ρ| ≤ V+W+2/(N:ℝ) := by
  have t : 0 < N := lt_of_lt_of_le (by positivity) l
  have r : 0 < (N:ℝ) := by positivity
  have a : (2:ℝ)^j ≤ N := by exact_mod_cast l
  have b := breeze_shift P (by positivity : 0 < 2^j)
  have c := breeze_shift P t
  rw [sum_Ico_eq_sub _ l] at h
  rw [Nat.cast_pow,Nat.cast_ofNat] at b
  rw [abs_le] at u h b c ⊢
  have d := mul_le_mul_of_nonneg_right u.1 (by positivity : 0 ≤ (2:ℝ)^j)
  have f := mul_le_mul_of_nonneg_right u.2 (by positivity : 0 ≤ (2:ℝ)^j)
  have m := mul_le_mul_of_nonneg_left a p
  have g := mul_le_mul_of_nonneg_left a q
  constructor <;> apply (mul_le_mul_iff_left₀ r).mp <;>
    linarith only [c.1,c.2,b.1,b.2,h.1,h.2,d,f,m,g,div_mul_cancel₀ (2:ℝ) r.ne']

end CollatzConjecture.Ceiling.RelativeCommonOrbit

namespace CollatzConjecture.Ceiling.RelativeCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison
open CommonOrbitPower (orbit_landing_power)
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
/-- Relative precision on the full initial interval of arbitrary length,
including changing predicates and heights. -/
theorem breeze_law (a : ℕ) (e : 0 < ε) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧
    ∀ t N H, D ≤ t → 2^(6*t) ≤ N → H ≤ 2^(3*t) →
      ∀ P : ℕ → Prop, facetStable H P → ∀ ρ, facetMean P ρ →
        |positiveStartsFraction P N - ρ| ≤ ε*ρ + C/(t:ℝ)^a := by
  obtain ⟨D,C,d,q,w⟩ := gust_law a (half_pos e)
  obtain ⟨E,_,v⟩ := breeze_slice a (half_pos e)
  obtain ⟨A,h,b⟩ := gulf_exp a 1 (by decide)
  refine ⟨D+E,C+ε/2+2*A,by omega,by positivity,?_⟩
  intro t N H u l f P s ρ r
  let j := Nat.log 2 N
  have t₀ : 0 < t := by omega
  have m : 0 < N := lt_of_lt_of_le (by positivity) l
  have i : 6*t ≤ j := Nat.le_log_of_pow_le (by decide) l
  have n : 2^j ≤ N := Nat.pow_log_le_self _ m.ne'
  have k : N ≤ 2*2^j := by
    rw [← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  have z := r.nn
  have p := w t j H (by omega) i f _ s _ r
  have y := v t j H N (by omega) i f n k _ s _ r
  have o := breeze_add (by positivity) (by positivity) n p y
  have g : (1:ℝ)/N ≤ A/(t:ℝ)^a := by
    have L : (2:ℝ)^j ≤ N := by exact_mod_cast n
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) L).trans
      ((gulf_one t₀ j).trans (b t j t₀ (by omega)))
  rw [add_div,add_div,mul_div_assoc]
  rw [show (2:ℝ)/N = 2*(1/N) by ring] at o
  linarith only [o,g]

end CollatzConjecture.Ceiling.RelativeCommonOrbit

namespace CollatzConjecture.Ceiling.RelativeCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison
open CommonOrbitPower (orbit_landing_power)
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
lemma mist_step (p : R < x) :
    firstOddLanding R (collatzStep x) = some z ↔ firstOddLanding R x = some z := by
  rw [cell_iff,cell_iff]
  constructor
  · rintro ⟨i,h,b,d,f⟩
    refine ⟨i+1,by simpa only [Function.iterate_succ_apply] using h,b,d,?_⟩
    intro j q
    cases j with
    | zero => exact fun g => p.not_ge g.1
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact f j (by omega)
  rintro ⟨_ | i,h,b,d,f⟩
  · exact False.elim (p.not_ge (show x ≤ R from h.le.trans b))
  exact ⟨i,by simpa only [Function.iterate_succ_apply] using h,b,d,
    fun j q => by simpa only [Function.iterate_succ_apply] using f (j+1) (by omega)⟩

lemma mist_above (p : R < x) :
    firstOddLanding R (T x) = some z ↔ firstOddLanding R x = some z := by
  rcases Nat.even_or_odd x with e|o
  · have u : T x = collatzStep x := by rw [T,collatzStep,ite_eq_left e,ite_eq_left e]
    rw [u,mist_step p]
  have u : collatzStep x = 2*T x := by rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),T_odd o]
  have l : R < collatzStep x := by rw [u,T_odd o];omega
  have v : collatzStep (collatzStep x) = T x := by
    rw [u,collatzStep,ite_eq_left (even_two_mul _),Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact (show firstOddLanding R (T x) = some z ↔ _ from v ▸ mist_step (z:=z) l).trans (mist_step p)

def MistTrim (R y : ℕ) (Q : Set ℕ → Prop) (x : ℕ) :=
  ∃ z, firstOddLanding R x = some z ∧ Q (Common z y)

lemma mist_stable (R y : ℕ) (Q : Set ℕ → Prop) : facetStable (R+1) (MistTrim R y Q) := by
  intro x p
  simp only [MistTrim,mist_above (R:=R) (x:=x) p]

end CollatzConjecture.Ceiling.RelativeCommonOrbit

namespace CollatzConjecture.Ceiling.RelativeCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison
open CommonOrbitPower (orbit_landing_power)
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
lemma mist_trim (Q : Set ℕ → Prop) (h : ¬landingFailsOrLiesOnOrbit R y x) :
    Q (Common x y) ↔ MistTrim R y Q x := by
  obtain ⟨i,f,g⟩ := arm_safe h le_rfl
  have t : Common x y = Common (collatzStep^[i] x) y := by
    ext z
    constructor
    · rintro ⟨⟨p,hp⟩,q,hq⟩
      have r := g p q (hp.trans hq.symm)
      exact ⟨⟨p-i,by rwa [← Function.iterate_add_apply,Nat.sub_add_cancel r.le]⟩,q,hq⟩
    · rintro ⟨a,b⟩
      exact ⟨follows ⟨i,rfl⟩ a,b⟩
  rw [t]
  constructor
  · exact fun v => ⟨_,f,v⟩
  rintro ⟨z,e,v⟩
  rwa [Option.some.inj (f.symm.trans e)]

lemma mist_error {Q E : ℕ → Prop} (f : ∀ x, ¬E x → (P x ↔ Q x)) (N : ℕ) :
    |positiveStartsFraction P N-positiveStartsFraction Q N| ≤ positiveStartsFraction E N := by
  have step (P Q : ℕ → Prop) (g : ∀ x, ¬E x → (P x → Q x)) :
      positiveStartsFraction P N ≤ positiveStartsFraction Q N + positiveStartsFraction E N := by
    have v : population P N ⊆ population Q N ∪ population E N := by
      intro x h
      obtain ⟨a,b⟩ := mem_filter.mp h
      by_cases l : E x
      · exact mem_union_right _ (mem_filter.mpr ⟨a,l⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨a,g _ l b⟩)
    rw [← population_rate,← population_rate,← population_rate,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (card_le_card v).trans (card_union_le ..))
      (by positivity)
  rw [abs_le]
  constructor <;> linarith only [step P Q (fun x e => (f x e).mp),step Q P (fun x e => (f x e).mpr)]

theorem mist_thin :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ, 64 ≤ t → ∀ N ≥ 2^(400*t), ∀ y : ℕ, ∀ Q : Set ℕ → Prop,
      |positiveStartsFraction (fun x => Q (Common x y)) N -
        positiveStartsFraction (MistTrim (2^(400*t)-1) y Q) N| ≤ B/2^(5*t) := by
  obtain ⟨B,h,v⟩ := orbit_landing_power
  refine ⟨B,h,?_⟩
  intro t d N l y Q
  have p : 0 < N := lt_of_lt_of_le (by positivity) l
  refine (mist_error (E:=landingFailsOrLiesOnOrbit (2^(400*t)-1) y)
    (fun _ z => mist_trim Q z) N).trans ?_
  rw [← population_rate,div_le_div_iff₀ (by positivity) (by positivity)]
  exact v _ d _ l _

end CollatzConjecture.Ceiling.RelativeCommonOrbit

namespace CollatzConjecture.Ceiling.RelativeCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison
open CommonOrbitPower (orbit_landing_power)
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
noncomputable def mistRow (N y : ℕ) (Q : Set ℕ → Prop) :=
  positiveStartsFraction (fun x => Q (Common x y)) N

lemma mist_nn (N y : ℕ) (Q : Set ℕ → Prop) : 0 ≤ mistRow N y Q := by
  unfold mistRow positiveStartsFraction
  positivity

lemma mist_approx (a : ℕ) (e : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ y : ℕ, ∀ Q : Set ℕ → Prop,
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ N ≥ 2^(1200*t),
        |mistRow N y Q - ρ| ≤ ε*ρ+B/(t:ℝ)^a := by
  obtain ⟨A,p,v⟩ := mist_thin
  obtain ⟨D,C,_,q,h⟩ := breeze_law a e
  obtain ⟨W,r,g⟩ := gulf_exp a 1 (by decide)
  refine ⟨A*W+C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (D+64)] with t l y Q
  let R := 2^(400*t)-1
  have j := mist_stable R y Q
  obtain ⟨ρ,b⟩ := facet_mean j
  refine ⟨ρ,b.nn,?_⟩
  intro N m
  have t₀ : 0 < t := by omega
  have f : 2^(400*t) ≤ N := (Nat.pow_le_pow_right (by decide) (by omega)).trans m
  have u : R+1 ≤ 2^(3*(200*t)) := by
    have d : 0 < (2:ℕ)^(400*t) := by positivity
    unfold R
    rw [Nat.sub_add_cancel d]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have x := h (200*t) N _ (by omega) (by rwa [show 6*(200*t)=1200*t by omega]) u _ j _ b
  have z : C/(↑(200*t:ℕ):ℝ)^a ≤ C/(t:ℝ)^a :=
    div_le_div_of_nonneg_left q.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show t ≤ 200*t by omega)) a)
  have k := mul_le_mul_of_nonneg_left ((gulf_one t₀ (5*t)).trans (g t _ t₀ (by omega))) p.le
  rw [← mul_div_assoc,mul_one] at k
  rw [add_div,mul_div_assoc]
  refine (abs_sub_le _ (positiveStartsFraction (MistTrim R y Q) N) _).trans
    ((add_le_add (v t (by omega) N f y Q) x).trans ?_)
  linarith only [k,z]

end CollatzConjecture.Ceiling.RelativeCommonOrbit

namespace CollatzConjecture.Ceiling.RelativeCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison
open CommonOrbitPower (orbit_landing_power)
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
lemma mist_factor (e : 0 < ε)
    (x : |X-ρ| ≤ ε/(2+ε)*ρ+C) (y : |Y-ρ| ≤ ε/(2+ε)*ρ+C) :
    X ≤ (1+ε)*Y+(2+ε)*C := by
  have t : 0 < 2+ε := by positivity
  have v := mul_le_mul_of_nonneg_left (abs_le.mp y).1 (by positivity : 0 ≤ 1+ε)
  have f : (2+ε)*(ε/(2+ε))*ρ = ε*ρ := by rw [mul_div_cancel₀ _ t.ne']
  linarith only [v,(abs_le.mp x).2,f]

/-- Comparison with an arbitrary fixed reference orbit, for all events
on the entire intersection. The reference can change at every comparison. -/
theorem mist_row (a : ℕ) (e : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ N M, 2^(1200*t) ≤ N → 2^(1200*t) ≤ M →
      ∀ y : ℕ, ∀ Q : Set ℕ → Prop,
        mistRow N y Q ≤ (1+ε)*mistRow M y Q+B/(t:ℝ)^a := by
  obtain ⟨B,h,v⟩ := mist_approx a (by positivity : 0 < ε/(2+ε))
  refine ⟨(2+ε)*B,by positivity,?_⟩
  filter_upwards [v] with t l N M p q y Q
  obtain ⟨ρ,_,g⟩ := l y Q
  rw [mul_div_assoc]
  exact mist_factor e (g N p) (g M q)

/-- Uniform relative precision for visits to arbitrary targets.
The target can exceed the sample size. -/
theorem mist_visits (a : ℕ) (e : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ N M, 2^(1200*t) ≤ N → 2^(1200*t) ≤ M →
    ∀ z : ℕ, positiveStartsFraction (reachesTarget z) N ≤
     (1+ε)*positiveStartsFraction (reachesTarget z) M+B/(t:ℝ)^a := by
  obtain ⟨B,h,v⟩ := mist_row a e
  refine ⟨B,h,?_⟩
  filter_upwards [v] with t l N M p q z
  have f : reachesTarget z z := ⟨0,rfl⟩
  simpa only [mistRow,Common,Set.mem_ofPred_eq,f,and_true] using
    l N M p q z (fun s => z ∈ s)

end CollatzConjecture.Ceiling.RelativeCommonOrbit

namespace CollatzConjecture.Ceiling.RelativeCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison
open CommonOrbitPower (orbit_landing_power)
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
noncomputable def mistRect (N M : ℕ) (Q : Set ℕ → Prop) :=
  (∑ y ∈ range M, mistRow N (y+1) Q)/(M:ℝ)

lemma mist_symm (x y : ℕ) : Common x y = Common y x := by
  ext
  exact and_comm

lemma mist_flip (N M : ℕ) (Q : Set ℕ → Prop) : mistRect N M Q = mistRect M N Q := by
  simp only [mistRect,mistRow,positiveStartsFraction,← sum_boole,← sum_div]
  rw [div_right_comm,sum_comm]
  congr 2
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mist_symm]

lemma mist_diag (N : ℕ) (Q : Set ℕ → Prop) : mistRect N N Q = observation N Q := by
  rw [mistRect,observation,pairFraction]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  unfold mistRow
  congr 1
  ext y
  rw [mist_symm]

lemma mist_rect_nn (N M : ℕ) (Q : Set ℕ → Prop) : 0 ≤ mistRect N M Q := by
  unfold mistRect
  exact div_nonneg (sum_nonneg fun _ _ => mist_nn ..) (by positivity)

lemma mist_combine {Q : Set ℕ → Prop} (p : 0 < K)
    (b : ∀ y, mistRow N y Q ≤ X*mistRow M y Q+C) :
    mistRect N K Q ≤ X*mistRect M K Q+C := by
  have t := sum_le_sum (s:=range K) (fun y _ => b (y+1))
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at t
  have v := div_le_div_of_nonneg_right t (by positivity : 0 ≤ (K:ℝ))
  rw [add_div,mul_div_assoc,mul_div_cancel_left₀ _ (by positivity : (K:ℝ) ≠ 0)] at v
  exact v

end CollatzConjecture.Ceiling.RelativeCommonOrbit

namespace CollatzConjecture.Ceiling.RelativeCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison
open CommonOrbitPower (orbit_landing_power)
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
lemma mist_double (a : ℕ) (e : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ N M L K,
      2^(1200*t) ≤ N → 2^(1200*t) ≤ M → 2^(1200*t) ≤ L → 2^(1200*t) ≤ K →
      ∀ Q : Set ℕ → Prop, mistRect N M Q ≤ (1+ε)*mistRect L K Q+B/(t:ℝ)^a := by
  let δ := min (1:ℝ) (ε/3)
  have f : 0 < δ := by unfold δ;positivity
  have d : δ ≤ 1 := min_le_left ..
  have g : δ ≤ ε/3 := min_le_right ..
  have r : (1+δ)*(1+δ) ≤ 1+ε := by nlinarith
  obtain ⟨B,h,v⟩ := mist_row a f
  refine ⟨(2+δ)*B,by positivity,?_⟩
  filter_upwards [v] with t b N M L K n m l k Q
  have x := mist_combine (Q:=Q) (lt_of_lt_of_le (by positivity) m)
    (fun y => b N L n l y Q)
  have y := mist_combine (Q:=Q) (lt_of_lt_of_le (by positivity) l)
    (fun y => b M K m k y Q)
  rw [mist_flip M L,mist_flip K L] at y
  have z := mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ 1+δ)
  have w := mul_le_mul_of_nonneg_right r (mist_rect_nn L K Q)
  rw [mul_div_assoc]
  linarith only [x,z,w]

lemma mist_two (q : 0 ≤ Y) (p : 0 ≤ C) (e : 0 < ε)
    (h : X ≤ (1+ε)*Y+C) (v : Y ≤ (1+ε)*X+C) :
    |X-Y| ≤ ε*Y+C := by
  rw [abs_le]
  constructor
  · by_cases g : X ≤ Y
    · linarith only [v,mul_le_mul_of_nonneg_left g e.le]
    · have r : Y ≤ X := le_of_not_ge g
      linarith only [r,p,mul_nonneg e.le q]
  linarith only [h]

end CollatzConjecture.Ceiling.RelativeCommonOrbit

namespace CollatzConjecture.Ceiling.RelativeCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison
open CommonOrbitPower (orbit_landing_power)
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

/-- The entire limiting intersection law with relative precision,
uniform in both sample lengths and the choice of event. -/
theorem mist_law (v : CommonLaw μ) (a : ℕ) (e : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ N M, 2^(1200*t) ≤ N → 2^(1200*t) ≤ M →
      ∀ Q : Set ℕ → Prop, |mistRect N M Q-μ Q| ≤ ε*μ Q + B/(t:ℝ)^a := by
  obtain ⟨B,h,w⟩ := mist_double a e
  refine ⟨B,h,?_⟩
  filter_upwards [w] with t b N M p q Q
  have g : Tendsto (fun n => mistRect n n Q) atTop (𝓝 (μ Q)) := by
    simpa only [mist_diag] using v.at_event Q
  have u := ge_of_tendsto' g fun n => mist_rect_nn n n Q
  apply mist_two u (by positivity) e
  · exact ge_of_tendsto ((g.const_mul (1+ε)).add_const (B/(t:ℝ)^a))
      ((eventually_ge_atTop (2^(1200*t))).mono fun n l => b N M n n p q l l Q)
  exact le_of_tendsto g
    ((eventually_ge_atTop (2^(1200*t))).mono fun n l => b n n N M l l p q Q)

/-- Relative error tending to zero even at an inverse power of the
logarithmic sample size. -/
theorem mist_rare (v : CommonLaw μ) (a : ℕ) (e : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ N M, 2^(1200*t) ≤ N → 2^(1200*t) ≤ M →
      ∀ Q : Set ℕ → Prop, 1/(t:ℝ)^a ≤ μ Q →
        |mistRect N M Q-μ Q| ≤ ε*μ Q := by
  obtain ⟨B,_,w⟩ := mist_law v (a+1) (half_pos e)
  obtain ⟨D,s⟩ := exists_nat_gt (B/(ε/2))
  filter_upwards [w,eventually_gt_atTop D] with t b l N M p q Q g
  have r : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have f : B/(t:ℝ) ≤ ε/2 := by
    rw [div_le_iff₀ r,mul_comm]
    exact (div_le_iff₀ (half_pos e)).mp (s.le.trans (Nat.cast_le.mpr l.le))
  have k := div_le_div_of_nonneg_right f (by positivity : 0 ≤ (t:ℝ)^a)
  rw [show B/(t:ℝ)/(t:ℝ)^a = B/((t:ℝ)*(t:ℝ)^a) by ring] at k
  have j := mul_le_mul_of_nonneg_left g (half_pos e).le
  rw [mul_one_div] at j
  refine (b N M p q Q).trans ?_
  rw [pow_succ']
  linarith only [k,j]

end CollatzConjecture.Ceiling.RelativeCommonOrbit
