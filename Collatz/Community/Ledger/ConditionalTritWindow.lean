import Collatz.Community.Ledger.ConditionalTritDecay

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
# Variation distance on a trit window with the cost retained

The first k digits and the total weight of the gap word are kept.
Compare the next d trits with independent uniform digits. All
distances here use the full sum of absolute differences.

* cady_entropy and cady_finite work at an exact total.
* cady_error passes to a geometric law.
* cady_band and cady_fair address digits above the gap count.
* cady_window keeps m^6 low digits and reaches through n+d digits.

The argument controls the joint residue law. It does not assert an
upper bound on the actual continuation of the integer orbit.
-/

namespace CollatzConjecture.Ceiling.ConditionalTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay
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
open scoped ComplexConjugate

lemma cady_upper {x m : ℝ} (p : 0 ≤ x) (q : 0 < m) :
    x*Real.log (3*x/m)*m ≤ 3*x^2-m*x := by
  rcases p.eq_or_lt with a|a
  · rw [← a]
    simp
  have v := Real.log_le_sub_one_of_pos (by positivity : 0 < 3*x/m)
  have w := (le_div_iff₀ q).mp (show Real.log (3*x/m)+1 ≤ 3*x/m by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left w p]

lemma cady_root {x y : ℝ} (p : 0 ≤ x) (u : 0 < x → 0 < y) (q : 0 ≤ y) :
    (Real.sqrt x - Real.sqrt y)^2 ≤ x*Real.log (x/y)-x+y := by
  rcases p.eq_or_lt with a|a
  · rw [← a]
    simp [q]
  have b := u a
  have l := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt y/Real.sqrt x)
  rw [Real.log_div (by positivity) (by positivity),Real.log_sqrt q,Real.log_sqrt p] at l
  have t := (le_div_iff₀ (show 0 < Real.sqrt x by positivity)).mp
    (show Real.log y/2-Real.log x/2+1 ≤ Real.sqrt y/Real.sqrt x by linarith)
  have w := mul_le_mul_of_nonneg_left t (Real.sqrt_nonneg x)
  rw [← mul_assoc,mul_comm (Real.sqrt x) (_ + _),mul_assoc,Real.mul_self_sqrt p] at w
  rw [Real.log_div a.ne' b.ne']
  nlinarith only [w,Real.sq_sqrt p,Real.sq_sqrt q]

lemma cady_scalar {x y : ℝ} (p : 0 ≤ x) (u : 0 < x → 0 < y) (q : 0 ≤ y) (a : ℝ) :
    2*a*|x-y| ≤ x*Real.log (x/y)-x+y+2*a^2*(x+y) := by
  have h := cady_root p u q
  have w := mul_nonneg (sq_nonneg a) (sq_nonneg (Real.sqrt x-Real.sqrt y))
  have g : (Real.sqrt x)^2=x := Real.sq_sqrt p
  have e : (Real.sqrt y)^2=y := Real.sq_sqrt q
  rcases le_total y x with l|l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    have b := sq_nonneg ((Real.sqrt x-Real.sqrt y)-a*(Real.sqrt x+Real.sqrt y))
    nlinarith only [h,b,w,g,e,congrArg (fun z => a*z) g,congrArg (fun z => a*z) e,
      congrArg (fun z => a^2*z) g,congrArg (fun z => a^2*z) e]
  · rw [abs_of_nonpos (sub_nonpos.mpr l)]
    have b := sq_nonneg ((Real.sqrt x-Real.sqrt y)+a*(Real.sqrt x+Real.sqrt y))
    nlinarith only [h,b,w,g,e,congrArg (fun z => a*z) g,congrArg (fun z => a*z) e,
      congrArg (fun z => a^2*z) g,congrArg (fun z => a^2*z) e]

end CollatzConjecture.Ceiling.ConditionalTritWindow

namespace CollatzConjecture.Ceiling.ConditionalTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay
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
open scoped ComplexConjugate

variable {ι : Type} {ζ : ℂ}

lemma cady_log (c : ζ^3=1) (e : ζ ≠ 1)
    {x y z m : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (r : 0 ≤ z)
    (s : x+y+z=m) :
    x*Real.log (3*x/m)+y*Real.log (3*y/m)+z*Real.log (3*z/m) ≤
      2*(Complex.normSq ((x:ℂ)+y*ζ+z*ζ^2)/m) := by
  have t : 0 ≤ m := by linarith
  rcases t.eq_or_lt with g|g
  · have a : x=0 := by linarith
    have b : y=0 := by linarith
    have d : z=0 := by linarith
    simp [a,b,d]
  have h := batik_norm c e x y z
  rw [s] at h
  rw [← mul_div_assoc,le_div_iff₀ g]
  nlinarith only [h,cady_upper p g,cady_upper q g,cady_upper r g,
    congrArg (fun t => m*t) s]

lemma cady_row (c : ζ^3=1) (e : ζ ≠ 1) (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, Real.log (3*((batikPart s f (f i%3)).card:ℝ)/s.card) ≤
      2*moquetteRow s (fun i => ζ^f i) := by
  rw [moquetteRow,batik_part_sum s f (fun i => ζ^f i),batik_power c,
    batik_power c,batik_power c,pow_zero,pow_one,mul_one,
    batik_part_sum s f,batik_row_log,batik_row_log,batik_row_log]
  exact cady_log c e (by positivity) (by positivity) (by positivity) (batik_part_card s f)


lemma cady_inc (c : ζ^3=1) (e : ζ ≠ 1) (n k t : ℕ) :
    ∑ w ∈ oatWords n t, batikInc (oatWords n t) k w ≤ 2*moquetteEnergy ζ n k t := by
  have b : ∀ w ∈ oatWords n t, moquetteNum w % 3^k ∈ range (3^k) :=
    fun w _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  rw [← sum_fiberwise_of_maps_to b,moquetteEnergy,mul_sum]
  refine sum_le_sum fun r _ =>
    le_trans (le_of_eq ?_) (cady_row c e _ (fun w => moquetteNum w/3^k))
  refine sum_congr rfl fun w hw => ?_
  have h := (mem_filter.mp hw).2
  have u : batikCell (oatWords n t) k w =
      (oatWords n t).filter fun v => moquetteNum v % 3^k = r := by
    unfold batikCell
    rw [h]
  rw [batikInc,← u,batik_next]

end CollatzConjecture.Ceiling.ConditionalTritWindow

namespace CollatzConjecture.Ceiling.ConditionalTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay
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
open scoped ComplexConjugate

/-- Counts within the given finite set of gap words. -/
noncomputable def cadyCount (s : Finset (List ℕ+)) (k r : ℕ) : ℝ :=
  ((s.filter fun w => moquetteNum w % 3^k = r).card:ℝ)

/-- Keep k trits and complete the next d independently and uniformly. -/
noncomputable def cadyFlat (s : Finset (List ℕ+)) (k d r : ℕ) : ℝ :=
  cadyCount s k (r%3^k)/3^d

lemma cady_count (s : Finset (List ℕ+)) (k : ℕ) (g : ℕ → ℝ) :
    ∑ r ∈ range (3^k), cadyCount s k r * g r =
      ∑ w ∈ s, g (moquetteNum w % 3^k) := by
  have b : ∀ w ∈ s, moquetteNum w % 3^k ∈ range (3^k) :=
    fun w _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  rw [← sum_fiberwise_of_maps_to b]
  refine sum_congr rfl fun r _ => ?_
  unfold cadyCount
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun w e => by rw [(mem_filter.mp e).2]

lemma cady_total (s : Finset (List ℕ+)) (k : ℕ) :
    ∑ r ∈ range (3^k), cadyCount s k r = s.card := by
  simpa using cady_count s k (fun _ => 1)

lemma cady_mod (f : ℕ → ℝ) (n m : ℕ) :
    ∑ r ∈ range (n*m), f (r%n) = m* ∑ r ∈ range n, f r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    exact sum_congr rfl fun i h => by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp h)]

lemma cady_flat (s : Finset (List ℕ+)) (k d : ℕ) :
    ∑ r ∈ range (3^(k+d)), cadyFlat s k d r = s.card := by
  unfold cadyFlat
  rw [← sum_div,pow_add,cady_mod,cady_total]
  push_cast
  field_simp

lemma cady_pos (s : Finset (List ℕ+)) (k d r : ℕ)
    (a : 0 < cadyCount s (k+d) r) : 0 < cadyFlat s k d r := by
  unfold cadyFlat cadyCount
  unfold cadyCount at a
  obtain ⟨w,h⟩ := card_pos.mp (Nat.cast_pos.mp a)
  have f := (mem_filter.mp h).2
  have b : 0 < (s.filter fun v => moquetteNum v%3^k=r%3^k).card := by
    refine card_pos.mpr ⟨w,mem_filter.mpr ⟨(mem_filter.mp h).1,?_⟩⟩
    rw [← f,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (Nat.le_add_right k d))]
  positivity

end CollatzConjecture.Ceiling.ConditionalTritWindow

namespace CollatzConjecture.Ceiling.ConditionalTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay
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
open scoped ComplexConjugate

variable {ζ : ℂ}

noncomputable def cadyKL (s : Finset (List ℕ+)) (k d : ℕ) :=
  ∑ r ∈ range (3^(k+d)), cadyCount s (k+d) r *
    Real.log (cadyCount s (k+d) r/cadyFlat s k d r)

lemma cady_telescoping (s : Finset (List ℕ+)) (k d : ℕ) :
    cadyKL s k d = ∑ j ∈ range d, ∑ w ∈ s, batikInc s (k+j) w := by
  unfold cadyKL
  rw [cady_count s (k+d) (fun r => Real.log (cadyCount s (k+d) r/cadyFlat s k d r)),
    sum_comm]
  refine sum_congr rfl fun w hw => ?_
  have hp (i : ℕ) : 0 < ((batikCell s i w).card:ℝ) := by
    exact_mod_cast batik_inner hw i
  let V := fun i : ℕ => (i:ℝ)*Real.log 3+Real.log ((batikCell s (k+i) w).card)
  have st (i : ℕ) : batikInc s (k+i) w = V (i+1)-V i := by
    dsimp only [V,batikInc]
    rw [add_assoc k, Real.log_div (mul_pos (by norm_num) (hp _)).ne' (hp _).ne',
      Real.log_mul (by norm_num) (hp _).ne',Nat.cast_add,Nat.cast_one]
    ring
  simp_rw [st]
  rw [sum_range_sub,cadyFlat,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (Nat.le_add_right k d))]
  change Real.log (((batikCell s (k+d) w).card:ℝ)/
      ((batikCell s k w).card/(3:ℝ)^d)) = _
  rw [Real.log_div (hp _).ne' (div_pos (hp _) (by positivity)).ne',
    Real.log_div (hp _).ne' (by positivity),Real.log_pow]
  dsimp only [V]
  rw [add_zero,Nat.cast_zero]
  ring

/-- Two-sided comparison at fixed gap total t, in nats. -/
theorem cady_entropy (c : ζ^3=1) (e : ζ ≠ 1) (n k t d : ℕ) :
    (∑ j ∈ range d, moquetteEnergy ζ n (k+j) t) ≤ 2*cadyKL (oatWords n t) k d ∧
    cadyKL (oatWords n t) k d ≤ 2*∑ j ∈ range d, moquetteEnergy ζ n (k+j) t := by
  rw [cady_telescoping,mul_sum,mul_sum]
  exact ⟨sum_le_sum fun j _ => batik_inc c e _ _ _,sum_le_sum fun j _ => cady_inc c e _ _ _⟩

end CollatzConjecture.Ceiling.ConditionalTritWindow

namespace CollatzConjecture.Ceiling.ConditionalTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay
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
open scoped ComplexConjugate

variable {ζ : ℂ}

/-- L¹ error with the first k digits retained and d more trits tested. -/
noncomputable def cadyL1 (s : Finset (List ℕ+)) (k d : ℕ) :=
  ∑ r ∈ range (3^(k+d)), |cadyCount s (k+d) r-cadyFlat s k d r|

lemma cady_nn (s : Finset (List ℕ+)) (k d : ℕ) : 0 ≤ cadyL1 s k d :=
  sum_nonneg (fun _ _ => abs_nonneg _)

lemma cady_card (s : Finset (List ℕ+)) (k d : ℕ) : cadyL1 s k d ≤ 2*s.card := by
  calc
    _ ≤ ∑ r ∈ range (3^(k+d)), (cadyCount s (k+d) r+cadyFlat s k d r) := by
      apply sum_le_sum
      intro i _
      unfold cadyFlat cadyCount
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    _ = _ := by rw [sum_add_distrib,cady_total,cady_flat,two_mul]

lemma cady_line (s : Finset (List ℕ+)) (k d : ℕ) (u : ℝ) :
    2*u*cadyL1 s k d ≤ cadyKL s k d + 4*u^2*s.card := by
  unfold cadyL1
  rw [mul_sum]
  have h (r : ℕ) := cady_scalar (by unfold cadyCount; positivity)
    (cady_pos s k d r) (by unfold cadyFlat cadyCount; positivity) u
  refine (sum_le_sum (s:=range (3^(k+d))) (fun r _ => h r)).trans (le_of_eq ?_)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_sub_distrib,sum_add_distrib,
      cady_flat,cady_total]
  unfold cadyKL
  ring

theorem cady_finite (c : ζ^3=1) (e : ζ ≠ 1) (n k t d : ℕ) :
    cadyL1 (oatWords n t) k d ^ 2 ≤
      8*(oatWords n t).card * ∑ j ∈ range d, moquetteEnergy ζ n (k+j) t := by
  let s := oatWords n t
  by_cases q : s.card = 0
  · have h := cady_card s k d
    rw [q,Nat.cast_zero,mul_zero] at h
    change cadyL1 s k d ^ 2 ≤ 8*s.card * _
    rw [h.antisymm (cady_nn _ _ _),q,Nat.cast_zero]
    simp
  have p : 0 < (s.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero q
  have b := cady_line s k d (cadyL1 s k d/(4*s.card))
  field_simp at b
  have u := (cady_entropy c e n k t d).2
  change cadyL1 s k d ^ 2 ≤ 8*s.card * _
  change cadyKL s k d ≤ _ at u
  linarith only [b,mul_le_mul_of_nonneg_left u p.le]

end CollatzConjecture.Ceiling.ConditionalTritWindow

namespace CollatzConjecture.Ceiling.ConditionalTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay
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
open scoped ComplexConjugate

variable {p : ℝ} {ζ : ℂ}

noncomputable def cadySlice (p : ℝ) (n k d t : ℕ) :=
  moquetteAtom p n t * cadyL1 (oatWords n t) k d

/-- Full L¹ distance on the pair of cost and residue. -/
noncomputable def cadyError (p : ℝ) (n k d : ℕ) :=
  ∑' t, cadySlice p n k d t

lemma cady_summable (h : 0 < p) (e : p < 1) (n k d : ℕ) :
    Summable (cadySlice p n k d) := by
  refine Summable.of_nonneg_of_le (fun t =>
    mul_nonneg (moquette_atom_pos h e n t).le (cady_nn _ _ _)) ?_
      ((moquette_mass_total h e n).mul_left 2).summable
  intro t
  unfold cadySlice
  refine (mul_le_mul_of_nonneg_left (cady_card _ _ _) (moquette_atom_pos h e n t).le).trans ?_
  unfold moquetteMass
  exact le_of_eq (by ring)

lemma cady_aux (c : ζ^3=1) (a : ζ ≠ 1) (h : 0 < p) (e : p < 1)
    (n k d t : ℕ) (u : ℝ) :
    2*u*cadySlice p n k d t ≤
      2*(∑ j ∈ range d, moquetteSlice ζ p n (k+j) t) + 4*u^2*moquetteMass p n t := by
  have g := ((cady_line (oatWords n t) k d u).trans
    (add_le_add_left (cady_entropy c a n k t d).2 _))
  have v := mul_le_mul_of_nonneg_left g (moquette_atom_pos h e n t).le
  unfold cadySlice moquetteSlice moquetteMass
  rw [← mul_sum]
  linarith only [v]

/-- The gap total and all lower trits are retained in the comparison.
The upper digits become conditionally uniform at a cost controlled by
the sum of the one-trit energies. -/
theorem cady_error (c : ζ^3=1) (a : ζ ≠ 1) (h : 0 < p) (e : p < 1)
    (n k d : ℕ) :
    cadyError p n k d ^ 2 ≤ 8*∑ j ∈ range d, moquetteF ζ p n (k+j) := by
  let u := cadyError p n k d / 4
  have t : HasSum (fun t => ∑ j ∈ range d, moquetteSlice ζ p n (k+j) t)
      (∑ j ∈ range d, moquetteF ζ p n (k+j)) :=
    hasSum_sum (f:=fun j => moquetteSlice ζ p n (k+j))
      (fun j _ => (moquette_summable c h e n (k+j)).hasSum)
  have f := (cady_summable h e n k d).hasSum.mul_left (2*u)
  have g := (t.mul_left 2).add ((moquette_mass_total h e n).mul_left (4*u^2))
  have v := f.summable.tsum_le_tsum (fun i => cady_aux c a h e n k d i u) g.summable
  rw [f.tsum_eq,g.tsum_eq] at v
  dsimp only [u,cadyError] at v
  unfold cadyError
  linarith only [v]

end CollatzConjecture.Ceiling.ConditionalTritWindow

namespace CollatzConjecture.Ceiling.ConditionalTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay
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
open scoped ComplexConjugate

variable {p : ℝ} {ζ : ℂ}

/-- For d additional trits beyond n this tends to zero whenever
d is little-oh of n^(7/13), uniformly in the bias range. -/
theorem cady_band (c : ζ^3=1) (a : ζ ≠ 1) (h : 1/2 ≤ p) (e : p ≤ 21/40) (n d : ℕ) :
    (n:ℝ)^7 * cadyError p n n d ^ 12 ≤
      8^6 * (d:ℝ)^6 * (100000000000+2000*(d:ℝ))^7 := by
  have b := cady_error c a (by linarith : 0 < p) (by linarith) n n d
  rw [show 12=2*6 by decide,pow_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) b 6)
    (by positivity : 0 ≤ (n:ℝ)^7)).trans ?_
  rw [mul_pow,mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (dornix_band c a h e n d) (by positivity)

/-- At the fair law the permitted band depends on the requested power. -/
theorem cady_fair (c : ζ^3=1) (a : ζ ≠ 1) (A : ℕ)
    (b : 13^(2*A)*(100000000000+2000*d) ≤ n) :
    (n:ℝ)^A * cadyError (1/2) n n d ^ 2 ≤ 8*d*2^(2*A*(2*A+6)) := by
  have g := cady_error c a (by norm_num : (0:ℝ)<1/2) (by norm_num) n n d
  refine (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (n:ℝ)^A)).trans ?_
  rw [mul_left_comm, mul_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← nsmul_eq_mul,← card_range d,← sum_const,card_range]
  refine sum_le_sum fun i l => dornix_power c a A (le_trans ?_ b)
  exact Nat.mul_le_mul_left _ (by have := mem_range.mp l; omega)

end CollatzConjecture.Ceiling.ConditionalTritWindow

namespace CollatzConjecture.Ceiling.ConditionalTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay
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
open scoped ComplexConjugate

variable {p : ℝ} {ζ : ℂ}

lemma cady_decay (c : ζ^3=1) (a : ζ ≠ 1) (h : 1/2 ≤ p) (e : p ≤ 21/40)
    (b : 0 < m) (l : m^6 ≤ k) (v : k ≤ n) :
    moquetteF ζ p n k ≤ 10000000000000/(m:ℝ)^7 := by
  have g : (m:ℝ)^6 ≤ k := by exact_mod_cast l
  have t := moquette_nonneg (by linarith : 0 < p) (by linarith) ζ n k
  rw [le_div_iff₀ (by positivity)]
  apply (pow_le_pow_iff_left₀ (n:=6) (by positivity) (by norm_num) (by decide)).mp
  rw [mul_pow,← pow_mul (m:ℝ),show 7*6=6*7 by decide,pow_mul,mul_comm]
  exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) g 7)
    (by positivity : 0 ≤ moquetteF ζ p n k ^ 6)).trans
      (dornix_low_rate c a h e v)).trans (by norm_num)

lemma cady_shell (c : ζ^3=1) (a : ζ ≠ 1) (h : 1/2 ≤ p) (e : p ≤ 21/40)
    (b : 0 < m) (l : r ≤ (2*m)^6) (v : r ≤ n) :
    ∑ i ∈ Ico (m^6) r, moquetteF ζ p n i ≤ 630000000000000/m := by
  have w : r-m^6 ≤ 63*m^6 := by
    rw [mul_pow] at l
    omega
  have d : ((r-m^6:ℕ):ℝ) ≤ 63*m^6 := by exact_mod_cast w
  refine (sum_le_card_nsmul _ _ _ (fun i z =>
    cady_decay c a h e b (mem_Ico.mp z).1 ((mem_Ico.mp z).2.le.trans v))).trans ?_
  rw [Nat.card_Ico,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ 10000000000000/(m:ℝ)^7)).trans ?_
  exact le_of_eq (by field_simp; ring)

end CollatzConjecture.Ceiling.ConditionalTritWindow

namespace CollatzConjecture.Ceiling.ConditionalTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay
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
open scoped ComplexConjugate

variable {p : ℝ} {ζ : ℂ}

lemma cady_low_tail (c : ζ^3=1) (a : ζ ≠ 1) (h : 1/2 ≤ p) (e : p ≤ 21/40)
    (b : 0 < m) (n : ℕ) :
    ∑ i ∈ Ico (m^6) n, moquetteF ζ p n i ≤ 1260000000000000/m := by
  suffices ∀ (l m : ℕ), 0 < m → n-m^6=l →
      ∑ i ∈ Ico (m^6) n, moquetteF ζ p n i ≤ 1260000000000000/m from
    this _ _ b rfl
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro M w f
    rcases le_total n ((2*M)^6) with v|v
    · exact (cady_shell c a h e w v le_rfl).trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    have y : M^6 < (2*M)^6 :=
      Nat.pow_lt_pow_left (by omega) (by decide)
    have g := ih (n-(2*M)^6) (by omega) (2*M) (by omega) rfl
    rw [← sum_Ico_consecutive _ y.le v]
    refine (add_le_add (cady_shell c a h e w le_rfl v) g).trans ?_
    push_cast
    exact le_of_eq (by field_simp; ring)

/-- Replace all trits above m^6 through n+d. The sum through n costs
O(1/m) in squared L¹ independently of n and the extra d digits. -/
theorem cady_low (c : ζ^3=1) (a : ζ ≠ 1) (h : 1/2 ≤ p) (e : p ≤ 21/40)
    (b : 0 < m) (v : m^6 ≤ n) (d : ℕ) :
    cadyError p n (m^6) (n-m^6+d)^2 ≤
      8*(1260000000000000/m+∑ j ∈ range d, moquetteF ζ p n (n+j)) := by
  refine (cady_error c a (by linarith : 0 < p) (by linarith) n (m^6) (n-m^6+d)).trans ?_
  rw [sum_range_add]
  have z := cady_low_tail c a h e b n
  rw [sum_Ico_eq_sum_range] at z
  simp_rw [← add_assoc, Nat.add_sub_of_le v]
  exact mul_le_mul_of_nonneg_left (add_le_add z le_rfl) (by norm_num)

end CollatzConjecture.Ceiling.ConditionalTritWindow

namespace CollatzConjecture.Ceiling.ConditionalTritWindow
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation ConditionalTritProduct ConditionalTritBudget ConditionalTritDecay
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
open scoped ComplexConjugate

variable {p : ℝ} {ζ : ℂ}

lemma cady_high (c : ζ^3=1) (a : ζ ≠ 1) (h : 1/2 ≤ p) (e : p ≤ 21/40)
    (b : 0 < m) (v : m^6 ≤ n) (u : m^6*d^13 ≤ n^7) :
    (m:ℝ)*(∑ j ∈ range d, moquetteF ζ p n (n+j)) ≤ 20000000000000 := by
  rcases Nat.eq_zero_or_pos d with q|q
  · norm_num [q]
  have z : (1:ℝ) ≤ d := by exact_mod_cast q
  have t : 0 < n := lt_of_lt_of_le (by positivity) v
  have w : (m:ℝ)^6*d^13 ≤ n^7 := by exact_mod_cast u
  let E := ∑ j ∈ range d, moquetteF ζ p n (n+j)
  have f : 0 ≤ E := sum_nonneg fun _ _ =>
    moquette_nonneg (by linarith : 0 < p) (by linarith) ζ _ _
  change (m:ℝ)*E ≤ _
  apply (pow_le_pow_iff_left₀ (n:=6) (by positivity) (by norm_num) (by decide)).mp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)^7)
  rw [mul_pow,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (dornix_band c a h e n d)
    (by positivity : 0 ≤ (m:ℝ)^6)).trans ?_
  calc
    _ ≤ (m:ℝ)^6 * (d^6 * (200000000000*(d:ℝ))^7) := by gcongr; linarith
    _ = (m:ℝ)^6*d^13 * 200000000000^7 := by ring
    _ ≤ _ := mul_le_mul w (by norm_num) (by positivity) (by positivity)

/-- One uniform replacement bound. The m^6 low digits are kept, the
residue is tested through n+d digits, and the total cost is unchanged. -/
theorem cady_window (c : ζ^3=1) (a : ζ ≠ 1) (h : 1/2 ≤ p) (e : p ≤ 21/40)
    (b : 0 < m) (v : m^6 ≤ n) (u : m^6*d^13 ≤ n^7) :
    (m:ℝ)*cadyError p n (m^6) (n-m^6+d)^2 ≤ 10240000000000000 := by
  have r := mul_le_mul_of_nonneg_left (cady_low c a h e b v d) (Nat.cast_nonneg m)
  have q := cady_high c a h e b v u
  have z : (m:ℝ)*(1260000000000000/m)=1260000000000000 := by field_simp
  linarith only [r,q,z]

end CollatzConjecture.Ceiling.ConditionalTritWindow
