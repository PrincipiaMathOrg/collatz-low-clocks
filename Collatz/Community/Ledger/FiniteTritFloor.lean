import Collatz.Community.Ledger.UniformTraceFloor
import Collatz.Community.Ledger.TritPeakSlope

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
# A uniform lower bound at every finite unit residue

For every c > 0, the following are equivalent (quince_floor).
* The limits of h_k(y) are at least c for all positive integers y
  coprime to 3.
* At every positive depth m, h_m(a) >= c for every unit a mod 3^m.

Equivalently the same c gives h_n(y) >= c h_m(y) for every
n >= m >= 1 and every y (lychee_refine). For any fixed depth gap
the worst ratio already occurs starting from depth 1 (lychee_sharp).
The positive operator defining a new level preserves inequalities.

The first assertion for some c is hosted in UniformTraceFloor.
For the new direction, the signed deficits c-h_k(y) at units below
3^k are bounded by y B(y), B nonnegative and summable, by
SparseTritDeficit and TritPeakSlope. Average on any fixed cylinder
and use exact projectivity of the PMF. The total price divided by
the size of the full period tends to zero.

For every odd d >= 5 prime to 3, at y=(d-3)/2 the dZ law has a
strictly positive term coming from -1. Thus even if its integer
limits exist, they fail the positive-integer harmonic equation
at y for the shortcut with odd branch (3x+d)/2 (quince_shift).

Thanks to Sonata for suggesting the +5 comparison. This result uses
the project's trit bounds, occupation and positive-density inputs.
No numerical value or rate for the floor is asserted.
-/

namespace CollatzConjecture.Ceiling.FiniteTritFloor
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace UniformTraceFloor SparseTritDeficit TritPeakSlope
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


/-- In a common interval all ordinary first-fit errors, finite or limiting,
are controlled by a single summable sequence outside one sparse set. -/
theorem quince_trace :
    ∃ B : ℕ → ℝ, Summable B ∧ (∀ y, 0 ≤ B y) ∧
      ∀ y k : ℕ, 0 < y → y < 3^k → ¬reefZone y →
      |traceValue y - h k y| ≤ (y:ℝ) * B y := by
  obtain ⟨g,b,z,w⟩ := reef_uniform
  refine ⟨fun y => g y + g y,b.add b,fun y => add_nonneg (z y) (z y),?_⟩
  intro y k p v e
  have t : kk y ≤ k := by
    unfold kk
    by_contra! r
    have := Nat.pow_le_pow_right (n:=3) (by decide)
      (show k ≤ Nat.log 3 y by omega)
    exact v.not_ge (this.trans (Nat.pow_log_le_self _ p.ne'))
  have q : ‖rootValue y - TaoDensity.H y‖ ≤ g y :=
    le_of_tendsto ((root_limit y).sub_const (TaoDensity.H y)).norm
      (Eventually.of_forall fun n => (w y n).2 e)
  have f := (norm_sub_le_norm_sub_add_norm_sub (rootValue y) (TaoDensity.H y)
    (shiftedH (k-kk y) y))
  rw [norm_sub_rev (TaoDensity.H y)] at f
  have r := f.trans (add_le_add q ((w y (k-kk y)).2 e))
  rw [shiftedH,Nat.add_sub_of_le t,Real.norm_eq_abs] at r
  have i : (0:ℝ) < y := by exact_mod_cast p
  convert mul_le_mul_of_nonneg_right r i.le using 1
  · conv_rhs => rhs; rw [← abs_of_pos i]
    rw [← abs_mul,traceValue,sub_mul,div_mul_cancel₀ _ i.ne']
  exact mul_comm _ _

end CollatzConjecture.Ceiling.FiniteTritFloor

namespace CollatzConjecture.Ceiling.FiniteTritFloor
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace UniformTraceFloor SparseTritDeficit TritPeakSlope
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


theorem quince_bill (p : 0 < C) (f : ∀ y : ℕ, ¬3 ∣ y → C ≤ traceValue y) :
    ∃ B : ℕ → ℝ, Summable B ∧ (∀ y, 0 ≤ B y) ∧
      ∀ y k : ℕ, ¬3 ∣ y → y < 3^k → C - h k y ≤ (y:ℝ) * B y := by
  obtain ⟨g,b,z,w⟩ := quince_trace
  refine ⟨fun y => g y + C * swellZone y, b.add (swell_zone_sum.mul_left C),
    fun y => add_nonneg (z y) (mul_nonneg p.le (swell_zone_nn _)),?_⟩
  intro y k u v
  have t : 0 < y := by omega
  by_cases r : reefZone y
  · have l : (1:ℝ) ≤ kk y := by exact_mod_cast (show 1 ≤ kk y by unfold kk;omega)
    have d : 1 ≤ (y:ℝ) * swellZone y := by
      rw [swellZone,ite_eq_left r,swellCut,mul_div_cancel₀ _ (by positivity : (y:ℝ) ≠ 0)]
      exact one_le_pow₀ l
    refine le_trans (sub_le_self _ (h_nonneg k y)) ?_
    dsimp
    rw [mul_add,mul_left_comm (y:ℝ) C]
    exact le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) (z y))
      (le_mul_of_one_le_right p.le d)
  refine (sub_le_sub (f y u) (le_refl (h k y))).trans ?_
  exact ((le_abs_self _).trans (w y k t v r)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg p.le
      (swell_zone_nn _))) (Nat.cast_nonneg _))

lemma quince_weight (b : Summable w) (z : ∀ y, 0 ≤ w y) :
    Tendsto (fun k : ℕ => (∑ y ∈ range (3^k), (y:ℝ) * w y) / 3^k)
      atTop (𝓝 0) := by
  let f (k y : ℕ) := if y < 3^k then (y:ℝ) * w y / 3^k else 0
  have l : Tendsto (fun k => ∑' y, f k y) atTop (𝓝 (∑' _y : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (g:=fun _ => (0:ℝ)) b ?_ ?_
    · intro y
      have q := tendsto_const_nhds (x:=(y:ℝ)*w y) (f:=atTop (α:=ℕ))
      refine (q.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
        (by norm_num : (1:ℝ) < 3))).congr' ?_
      filter_upwards [tendsto_pow_atTop_atTop_of_one_lt
        (by decide : (1:ℕ) < 3) |>.eventually (eventually_gt_atTop y)] with k h
      exact (ite_eq_left h).symm
    filter_upwards with k y
    have l := z y
    unfold f
    split
    · rename_i h
      have t : (y:ℝ) ≤ 3^k := by exact_mod_cast h.le
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),mul_comm]
      exact mul_le_mul_of_nonneg_left t l
    rwa [norm_zero]
  rw [tsum_zero] at l
  refine l.congr fun k => ?_
  rw [tsum_eq_sum (s:=range (3^k)),sum_div]
  · exact sum_congr rfl fun y h => ite_eq_left (mem_range.mp h)
  intro y h
  exact ite_eq_right (fun v => h (mem_range.mpr v))

end CollatzConjecture.Ceiling.FiniteTritFloor

namespace CollatzConjecture.Ceiling.FiniteTritFloor
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace UniformTraceFloor SparseTritDeficit TritPeakSlope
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


open Erdos1135.Tao

def quinceFiber (m k a : ℕ) :=
  (range (3^k)).filter fun y => y ≡ a [MOD 3^m]

lemma quince_fiber (u : m ≤ k) (a : ℕ) (g : ZMod (3^k) → ℝ) :
    (∑ y ∈ quinceFiber m k a, g (y : ZMod (3^k))) =
      ∑ y : ZMod (3^k), if taoZModThreeProjection u y = (a : ZMod (3^m))
        then g y else 0 := by
  let t (y : ZMod (3^k)) := if taoZModThreeProjection u y = (a : ZMod (3^m))
    then g y else 0
  rw [← sum_range_zmod k t,quinceFiber,sum_filter]
  exact sum_congr rfl fun y _ => by
    unfold t
    simp only [taoZModThreeProjection_natCast,ZMod.natCast_eq_natCast_iff]

lemma quince_card (u : m ≤ k) (a : ℕ) :
    ((quinceFiber m k a).card:ℝ) = 3^(k-m) := by
  have t := quince_fiber u a (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,← sum_filter] at t
  rw [t]
  have z := taoZModThreeProjection_fiber_card u (a : ZMod (3^m))
  rw [Fintype.card_subtype] at z
  exact_mod_cast z

lemma quince_lift (u : m ≤ k) (a : ℕ) :
    ∑ y ∈ quinceFiber m k a, h k y = 3^(k-m) * h m a := by
  have t := quince_fiber u a (syracPMFMassVector k)
  have f := zmodPowFiberSum_syracPMFMassVector_eq_projection u (a : ZMod (3^k))
  simp only [zmodPowFiberSum,zmodSameResidueModPow_iff_projection_eq u,
    taoZModThreeProjection_natCast] at f
  have e (i y : ℕ) : h i y = (3:ℝ)^i * syracPMFMassVector i (y : ZMod (3^i)) := rfl
  simp only [e,← mul_sum,t,f,← mul_assoc,← pow_add,Nat.sub_add_cancel u]

end CollatzConjecture.Ceiling.FiniteTritFloor

namespace CollatzConjecture.Ceiling.FiniteTritFloor
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace UniformTraceFloor SparseTritDeficit TritPeakSlope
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


lemma quince_compare (b : ∀ y, 0 ≤ w y)
    (d : ∀ y k : ℕ, ¬3 ∣ y → y < 3^k → C - h k y ≤ (y:ℝ) * w y)
    (u : ¬3 ∣ a) (l : 0 < m) (v : m ≤ k) :
    (C - h m a) / 3^m ≤ (∑ y ∈ range (3^k), (y:ℝ)*w y) / 3^k := by
  have t : ∑ y ∈ quinceFiber m k a, (C - h k y) ≤ ∑ y ∈ range (3^k), (y:ℝ)*w y := by
    refine le_trans (b:=∑ y ∈ quinceFiber m k a, (y:ℝ)*w y) (sum_le_sum fun y p => ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun y _ _ => mul_nonneg (Nat.cast_nonneg _) (b y)))
    obtain ⟨i,r⟩ := mem_filter.mp p
    have q : 3 ∣ 3^m := dvd_pow_self 3 l.ne'
    exact d y k (fun e => u ((Nat.ModEq.dvd_iff r q).mp e)) (mem_range.mp i)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,quince_card v,quince_lift v,← mul_sub] at t
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ t
  rw [show (3:ℝ)^k = 3^m * 3^(k-m) by rw [← pow_add,Nat.add_sub_of_le v],
    ← mul_assoc,div_mul_cancel₀ _ (by positivity),mul_comm]

/-- Every common positive lower bound on the integer limits also holds
at every finite resolution on every unit. No loss of constant. -/
theorem quince_floor (p : 0 < C) :
    (∀ y : ℕ, ¬3 ∣ y → C ≤ traceValue y) ↔
      ∀ m a : ℕ, 0 < m → ¬3 ∣ a → C ≤ h m a := by
  constructor
  · intro f m a l u
    obtain ⟨g,b,z,d⟩ := quince_bill p f
    have v : (C - h m a) / 3^m ≤ 0 := by
      refine ge_of_tendsto (quince_weight b z) ?_
      filter_upwards [eventually_ge_atTop m] with k s
      exact quince_compare z d u l s
    rw [div_le_iff₀ (by positivity),zero_mul] at v
    exact sub_nonpos.mp v
  intro f y u
  refine ge_of_tendsto (positive_integer_trace y (by omega)) ?_
  filter_upwards [eventually_ge_atTop 1] with k l
  exact f k y l u

theorem quince_uniform : ∃ c : ℝ, 0 < c ∧
    ∀ m a : ℕ, 0 < m → ¬3 ∣ a → c ≤ h m a := by
  obtain ⟨c,p,f⟩ := unit_trace_floor
  exact ⟨c,p,(quince_floor p).mp f⟩

end CollatzConjecture.Ceiling.FiniteTritFloor

namespace CollatzConjecture.Ceiling.FiniteTritFloor
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace UniformTraceFloor SparseTritDeficit TritPeakSlope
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


lemma quince_inverse (e : ¬3 ∣ d) (k y : ℕ) :
    ∃ a : ℕ, d*a ≡ y [MOD 3^k] := by
  let c := (Nat.prime_three.coprime_iff_not_dvd.mpr e).symm.pow_right k
  let v := ZMod.unitOfCoprime d c
  let w : ZMod (3^k) := (↑v⁻¹ : ZMod (3^k)) * y
  refine ⟨w.val,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val]
  change (v : ZMod (3^k)) * ((↑v⁻¹ : ZMod (3^k)) * y) = _
  rw [← mul_assoc,Units.mul_inv,one_mul]

/-- At the integer target y with 2y+3=d, the missing branch comes
from a unit, at every resolution from 2 onwards. -/
lemma quince_input (e : ¬3 ∣ d) (g : 2*y+3 = d) (u : d*z ≡ y [MOD 9]) :
    ∃ x : ℕ, 2*z = 3*x+1 ∧ ¬3 ∣ x := by
  have b := (u.mul_left 2).add_right 3
  rw [g,mul_left_comm] at b
  have h := b.of_dvd (show 3 ∣ 9 by decide)
  have f : d*(2*z) ≡ d*1 [MOD 3] := by
    rw [mul_one]
    exact (show d*(2*z) ≡ d*(2*z)+3 [MOD 3] from by simp [Nat.ModEq]).trans h
  have l := f.cancel_left_of_coprime (Nat.prime_three.coprime_iff_not_dvd.mpr e)
  change 2*z%3 = 1%3 at l
  let x := 2*z/3
  have a : 2*z = 3*x+1 := by unfold x;omega
  refine ⟨x,a,?_⟩
  rintro ⟨v,q⟩
  have t : d*(2*z) = 9*(d*v)+d := by rw [a,q];ring
  rw [t] at b
  have j : d+3 ≡ d [MOD 9] := by
    rw [add_assoc] at b
    simpa [Nat.ModEq,Nat.mul_add_mod] using b
  unfold Nat.ModEq at j
  omega

noncomputable def quinceScaled (d k y : ℕ) :=
  if v : ¬3 ∣ d then h k (Nat.find (quince_inverse v k y)) else 0

lemma quince_scaled (e : ¬3 ∣ d) (u : d*z ≡ y [MOD 3^k]) :
    quinceScaled d k y = h k z := by
  rw [quinceScaled,dite_eq_left e]
  apply h_congr
  rw [ZMod.natCast_eq_natCast_iff]
  exact ((Nat.find_spec (quince_inverse e k y)).trans u.symm).cancel_left_of_coprime
    ((Nat.prime_three.coprime_iff_not_dvd.mpr e).pow_left k)

end CollatzConjecture.Ceiling.FiniteTritFloor

namespace CollatzConjecture.Ceiling.FiniteTritFloor
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace UniformTraceFloor SparseTritDeficit TritPeakSlope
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


/-- For d = 2y+3 coprime to 3, at target y the map using 3x+d has
only the even parent on positive integers. But the law of dZ assigns
a uniformly positive extra contribution at all resolutions >= 2. -/
theorem quince_missing :
    ∃ c : ℝ, 0 < c ∧ ∀ d y k : ℕ, ¬3 ∣ d → 2*y+3 = d → 0 < k →
      3/2*c + 1/2*quinceScaled d (k+1) (2*y) ≤ quinceScaled d (k+1) y := by
  obtain ⟨c,p,f⟩ := quince_uniform
  refine ⟨c,p,fun d y k e g l => ?_⟩
  obtain ⟨z,u⟩ := quince_inverse e (k+1) y
  have t := u.of_dvd (show 9 ∣ 3^(k+1) from Nat.pow_dvd_pow 3 (show 2 ≤ k+1 by omega))
  obtain ⟨x,q,h⟩ := quince_input e g t
  have w := u.mul_left 2
  rw [mul_left_comm] at w
  rw [quince_scaled e w,quince_scaled e u]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (f k x l h)
    (by norm_num : (0:ℝ) ≤ 3/2)) le_rfl) (h_step k _ _ q)

theorem quince_no_balance {d y : ℕ} (e : ¬3 ∣ d) (g : 2*y+3 = d)
    {A B : ℝ} (p : Tendsto (fun k => quinceScaled d k y) atTop (𝓝 A))
    (q : Tendsto (fun k => quinceScaled d k (2*y)) atTop (𝓝 B)) :
    B/2 < A := by
  obtain ⟨c,w,f⟩ := quince_missing
  have h : 3/2*c+1/2*B ≤ A := by
    refine le_of_tendsto_of_tendsto' (((q.const_mul (1/2)).const_add (3/2*c)).comp
      (tendsto_add_atTop_nat 2)) (p.comp (tendsto_add_atTop_nat 2)) ?_
    exact fun k => f d y (k+1) e g (Nat.succ_pos k)
  linarith

theorem quince_shift (e : ¬3 ∣ d) (g : Odd d) (l : 5 ≤ d) :
    ∃ y : ℕ, 0 < y ∧ (∀ x : ℕ, 2*y < 3*x+d) ∧
      ∀ A B : ℝ, Tendsto (fun k => quinceScaled d k y) atTop (𝓝 A) →
        Tendsto (fun k => quinceScaled d k (2*y)) atTop (𝓝 B) → B/2 < A := by
  obtain ⟨x,h⟩ := g
  exact ⟨x-1,by omega,fun a => by omega,fun _ _ => quince_no_balance e (by omega)⟩

end CollatzConjecture.Ceiling.FiniteTritFloor

namespace CollatzConjecture.Ceiling.FiniteTritFloor
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace UniformTraceFloor SparseTritDeficit TritPeakSlope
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


lemma lychee_one (e : y%3=1) : h 1 y = 1 := by
  have t := h_sum 1
  have i : h 1 0 = 0 := h_three 0 _ (dvd_zero _)
  rw [pow_one,show (3:ℕ)=2+1 by rfl,sum_range_succ,sum_range_succ,
    sum_range_succ,sum_range_zero,i] at t
  have u := trit_step 0 1
  norm_num at t u
  rw [← h_reduce 1 y,pow_one,e]
  linarith

lemma lychee_half (e : y%3=2) (k : ℕ) :
    ∃ x, x%3 = 1 ∧ h (k+1) y = 2*h (k+1) x := by
  obtain ⟨x,q⟩ := quince_inverse (by decide : ¬3 ∣ 2) (k+1) y
  have g : x%3 = 1 := by
    have := q.of_dvd (dvd_pow_self 3 (show k+1 ≠ 0 by omega))
    unfold Nat.ModEq at this
    omega
  have u : h (k+1) (2*x) = h (k+1) y :=
    h_congr ((ZMod.natCast_eq_natCast_iff ..).mpr q)
  have f := trit_step k x
  rw [u,ite_eq_right (by omega : x%3≠2)] at f
  exact ⟨x,g,by linarith only [f]⟩

lemma lychee_pair (e : y%3=2) : h 1 y = 2 := by
  obtain ⟨x,g,t⟩ := lychee_half e 0
  rw [t,lychee_one g,mul_one]

lemma lychee_start (k : ℕ)
    (b : ∀ y, ¬3 ∣ y → C ≤ h (k+1) y) (a : ℕ) :
    C * h 1 a ≤ h (k+1) a := by
  by_cases e : 3 ∣ a
  · rw [show h 1 a = 0 from h_three 0 a e,mul_zero]
    exact h_nonneg ..
  by_cases s : a%3=1
  · rw [lychee_one s,mul_one]
    exact b a e
  have f : a%3=2 := by omega
  obtain ⟨x,g,t⟩ := lychee_half f k
  rw [t,lychee_pair f,mul_comm C]
  exact mul_le_mul_of_nonneg_left (b x (by omega)) (by norm_num)

end CollatzConjecture.Ceiling.FiniteTritFloor

namespace CollatzConjecture.Ceiling.FiniteTritFloor
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace UniformTraceFloor SparseTritDeficit TritPeakSlope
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


/-- Relative domination is preserved under one additional trit on both sides. -/
lemma lychee_step (v : m ≤ n) (p : ∀ a, C*h m a ≤ h n a) (a : ℕ) :
    C*h (m+1) a ≤ h (n+1) a := by
  let f (z : ℕ) := C*h (m+1) z - h (n+1) z
  have t (z : ℕ) : f z ≤ 1/2*f (2*z) := by
    unfold f
    rw [trit_step m z,trit_step n z]
    by_cases q : z%3=2
    · rw [ite_eq_left q,ite_eq_left q]
      linarith only [p (inputAt z)]
    rw [ite_eq_right q,ite_eq_right q]
    exact le_of_eq (by ring)
  obtain ⟨z,_,e⟩ := exists_max_image (range (3^(n+1))) f ⟨0,mem_range.mpr (by positivity)⟩
  have g (y : ℕ) : f y ≤ f z := by
    have d : 3^(m+1) ∣ 3^(n+1) := Nat.pow_dvd_pow _ (by omega)
    have r : y%3^(n+1) ≡ y [MOD 3^(n+1)] := by simp [Nat.ModEq]
    have w := e _ (mem_range.mpr (Nat.mod_lt y (by positivity : 0 < 3^(n+1))))
    unfold f at w
    rw [h_congr ((ZMod.natCast_eq_natCast_iff ..).mpr (r.of_dvd d)),
      h_congr ((ZMod.natCast_eq_natCast_iff ..).mpr r)] at w
    exact w
  suffices f a ≤ 0 from sub_nonpos.mp this
  linarith only [t z,g (2*z),g a]

theorem lychee_gap (k : ℕ) (b : ∀ y, ¬3 ∣ y → C ≤ h (k+1) y) :
    ∀ m a : ℕ, C * h (m+1) a ≤ h (k+1+m) a := by
  intro m
  induction m with
  | zero => exact lychee_start k b
  | succ m ih => exact lychee_step (show m+1 ≤ k+1+m by omega) ih

end CollatzConjecture.Ceiling.FiniteTritFloor

namespace CollatzConjecture.Ceiling.FiniteTritFloor
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace UniformTraceFloor SparseTritDeficit TritPeakSlope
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


/-- For a fixed gap k the worst factor over all base resolutions
is already attained from depth one. -/
theorem lychee_sharp (k : ℕ) :
    (∀ y, ¬3 ∣ y → C ≤ h (k+1) y) ↔
      ∀ m a : ℕ, C * h (m+1) a ≤ h (k+1+m) a := by
  refine ⟨lychee_gap k,?_⟩
  intro f y u
  by_cases q : y%3=1
  · simpa only [lychee_one q,mul_one] using f 0 y
  obtain ⟨x,g,t⟩ := lychee_half (show y%3=2 by omega) k
  have b := f 0 x
  rw [lychee_one g,mul_one,Nat.add_zero] at b
  rw [t]
  linarith only [b,h_nonneg (k+1) x]

theorem lychee_refine (p : 0 < C) :
    (∀ y : ℕ, ¬3 ∣ y → C ≤ traceValue y) ↔
      ∀ m n a : ℕ, 0 < m → m ≤ n → C*h m a ≤ h n a := by
  rw [quince_floor p]
  constructor
  · intro f m n a l t
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
    have v := lychee_gap (n-(i+1)) (fun y u => f _ y (by omega) u) i a
    rwa [show n-(i+1)+1+i=n by omega] at v
  intro f m a l u
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  exact (lychee_sharp i).mpr (fun m a => f _ _ a (by omega) (by omega)) a u

theorem lychee_uniform :
    ∃ c : ℝ, 0 < c ∧ ∀ m n a : ℕ, 0 < m → m ≤ n → c*h m a ≤ h n a := by
  obtain ⟨c,p,f⟩ := unit_trace_floor
  exact ⟨c,p,(lychee_refine p).mp f⟩

theorem lychee_cylinder (p : 0 < C)
    (f : ∀ y : ℕ, ¬3 ∣ y → C ≤ traceValue y) (l : 0 < m) (t : m ≤ n)
    (s : S ⊆ quinceFiber m n a) :
    (S.card:ℝ) * (C * h m a) ≤ ∑ y ∈ S, h n y := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y e => ?_
  have q := (mem_filter.mp (s e)).2
  rw [← h_congr ((ZMod.natCast_eq_natCast_iff ..).mpr q)]
  exact (lychee_refine p).mp f _ _ _ l t

end CollatzConjecture.Ceiling.FiniteTritFloor
