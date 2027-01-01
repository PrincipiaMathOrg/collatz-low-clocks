import Collatz.Community.Ledger.TiltedBranchBalance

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
# A finite lower potential at every prescribed inverse scale

Part of n-d6b5035b58. Keep histories from y whose suffixes ending
at y have R=2^t/3^q at least C^(-t). Fix sqrt(3)/2 < C < 1 and
a positive a with 1+3^a < 2*(2C)^a as in TiltedBranchBalance.
At a row use the weight g(C^t R)/R per history with
g(u) = max(0, 1-1/u^a). The two ideal extensions have average g
at least the parent g. A forbidden child has zero weight.

For all sufficiently large seed times k and U > 2^k, the sum of
weights at k is at most the number of origins counted at scales
U <= R < 2U on a finite range of later dates, divided by U, plus
B/k^2. The count here is summed over dates. See TiltBalance.crossing.

This transfers a lower bound at k over an arbitrarily large gap.
No asymptotic threshold or stopping-time theorem is needed in this
step. Good seeds, uniqueness across dates, and short lookahead are
the other parts of the lower comparison.
-/

namespace CollatzConjecture.Ceiling.InverseTiltPotential
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux TiltedRecordUpper TiltedBranchBalance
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

variable {W₀ : ℕ → ℕ → Prop}

noncomputable def tiltGain (α u : ℝ) : ℝ := max 0 (1-1/u^α)

lemma tilt_gain_nonneg (α u : ℝ) : 0 ≤ tiltGain α u := le_max_left ..

lemma tilt_gain_le (α : ℝ) (u : 0 < X) : tiltGain α X ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

lemma tilt_gain_zero (a : 0 < α) (u : 0 < X) (v : X ≤ 1) : tiltGain α X = 0 := by
  apply max_eq_left
  rw [sub_nonpos,le_div_iff₀ (by positivity),one_mul]
  exact Real.rpow_le_one u.le v a.le

lemma tilt_gain_pos (a : 0 < α) (u : 1 < X) : 0 < tiltGain α X := by
  apply lt_of_lt_of_le _ (le_max_right ..)
  apply sub_pos.mpr
  have b := Real.one_lt_rpow u a
  rw [div_lt_iff₀ (by linarith : 0 < X^α),one_mul]
  exact b

/-- Under the fair inverse walk the killed weight has nonnegative drift. -/
theorem TiltMoment.step (g : TiltMoment C α) (u : 0 < X) :
    2*tiltGain α X ≤ tiltGain α (2*C*X) + tiltGain α (2*C*X/3) := by
  have c := g.pos
  rcases le_total X 1 with q|q
  · rw [tilt_gain_zero g.power u q,mul_zero]
    exact add_nonneg (tilt_gain_nonneg ..) (tilt_gain_nonneg ..)
  have f : 1 ≤ X^α := Real.one_le_rpow q g.power.le
  have b : tiltGain α X = 1-1/X^α := by
    apply max_eq_right
    rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]
    exact f
  rw [b]
  refine le_trans ?_ (add_le_add (le_max_right ..) (le_max_right ..))
  rw [Real.div_rpow (by positivity) (by norm_num),Real.mul_rpow (by positivity) u.le]
  field_simp
  nlinarith only [g.good]

end CollatzConjecture.Ceiling.InverseTiltPotential

namespace CollatzConjecture.Ceiling.InverseTiltPotential
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux TiltedRecordUpper TiltedBranchBalance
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

variable {W₀ : ℕ → ℕ → Prop}

lemma CoutilAt.extend (v : CoutilAt C t q y (T x))
    (b : 1 ≤ C^(t+1)*coutilR (t+1) (q+x%2)) :
    CoutilAt C (t+1) (q+x%2) y x := by
  have e : shortcutOddCount (t+1) x = q+x%2 := by rw [shortcutOddCount_succ_mod];exact congrArg (· + x%2) v.2.1
  refine ⟨by rw [Function.iterate_succ_apply,v.1],e,?_⟩
  intro i h
  rcases i with _|i
  · rw [e,Nat.sub_zero]
    simpa only [show coutilR 0 (shortcutOddCount 0 x) = 1 by norm_num [coutilR,shortcutOddCount]] using b
  rw [Nat.add_comm i 1,Nat.add_comm t 1,shortcutOddCount_add,shortcutOddCount_add,
    coutil_add,coutil_add,Nat.add_sub_add_left,mul_left_comm (C^(t-i))]
  exact mul_le_mul_of_nonneg_left (v.2.2 i (by omega)) (coutil_pos ..).le

lemma samite_even (b : 1 ≤ C^(t+1)*coutilR (t+1) q) (y : ℕ) :
    (coutilCell C t q y).card ≤ (coutilEven C t q y).card := by
  refine card_le_card_of_injOn (fun x => 2*x) ?_ ?_
  · intro x l
    have e : (2*x)%2=0 := by omega
    refine mem_filter.mpr ⟨coutil_cell.mpr ?_,e⟩
    have a : T (2*x)=x := by
      rw [T,ite_eq_left (Nat.even_iff.mpr e)]
      omega
    have v := coutil_cell.mp l
    have k : CoutilAt C t q y (T (2*x)) := by rw [a];exact v
    simpa only [e,add_zero] using CoutilAt.extend k (by simpa only [e,add_zero] using b)
  intro x _ z _ h
  change 2*x=2*z at h
  omega

lemma samite_odd (b : 1 ≤ C^(t+1)*coutilR (t+1) (q+1)) (y : ℕ) :
    (coutilTwo (coutilCell C t q y)).card ≤ (coutilOdd C t (q+1) y).card := by
  refine card_le_card_of_injOn (fun x => 2*(x/3)+1) ?_ ?_
  · intro x l
    obtain ⟨u,i⟩ := mem_filter.mp l
    let m := 2*(x/3)+1
    have e : m%2=1 := by unfold m;omega
    refine mem_filter.mpr ⟨coutil_cell.mpr ?_,by change m%2≠0;omega⟩
    have a : T m=x := by
      have f := T_odd (Nat.odd_iff.mpr e)
      unfold m at f ⊢
      omega
    have v := coutil_cell.mp u
    have k : CoutilAt C t q y (T m) := by rw [a];exact v
    simpa only [e] using CoutilAt.extend k (by simpa only [e] using b)
  intro x a z r h
  have u := (mem_filter.mp a).2
  have v := (mem_filter.mp r).2
  change 2*(x/3)+1=2*(z/3)+1 at h
  omega

end CollatzConjecture.Ceiling.InverseTiltPotential

namespace CollatzConjecture.Ceiling.InverseTiltPotential
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux TiltedRecordUpper TiltedBranchBalance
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

variable {W₀ : ℕ → ℕ → Prop}

noncomputable def tiltPrice (C α : ℝ) (t q : ℕ) :=
  tiltGain α (C^t*coutilR t q) / coutilR t q

lemma tilt_price_nonneg (C α : ℝ) (t q : ℕ) : 0 ≤ tiltPrice C α t q :=
  div_nonneg (tilt_gain_nonneg ..) (coutil_pos ..).le

lemma tilt_price_cap (p : 0 < C) (α : ℝ) (t q : ℕ) :
    tiltPrice C α t q*coutilR t q ≤ 1 := by
  rw [tiltPrice,div_mul_cancel₀ _ (coutil_pos ..).ne']
  exact tilt_gain_le _ (mul_pos (pow_pos p _) (coutil_pos ..))

lemma tilt_price_zero (a : 0 < α) (p : 0 < C) (v : C^t*coutilR t q < 1) :
    tiltPrice C α t q = 0 := by
  rw [tiltPrice,tilt_gain_zero a (mul_pos (pow_pos p t) (coutil_pos ..)) v.le,zero_div]

lemma TiltMoment.prices (g : TiltMoment C α) (t q : ℕ) :
    tiltPrice C α t q ≤ tiltPrice C α (t+1) q + tiltPrice C α (t+1) (q+1)/3 := by
  have p := coutil_pos t q
  have v := TiltMoment.step g (mul_pos (pow_pos g.pos t) p)
  unfold tiltPrice
  rw [coutil_even,coutil_odd,pow_succ,
    show C^t*C*(2*coutilR t q)=2*C*(C^t*coutilR t q) by ring,
    show C^t*C*(2*coutilR t q/3)=2*C*(C^t*coutilR t q)/3 by ring]
  field_simp
  ring_nf at v ⊢
  exact v

end CollatzConjecture.Ceiling.InverseTiltPotential

namespace CollatzConjecture.Ceiling.InverseTiltPotential
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux TiltedRecordUpper TiltedBranchBalance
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

variable {W₀ : ℕ → ℕ → Prop}

lemma samite_expand (C : ℝ) (t y : ℕ) (f : ℕ → ℝ)
    (z : ∀ q, C^(t+1)*coutilR (t+1) q < 1 → f q = 0) :
    (∑ q ∈ range (t+1),
      (f q*(coutilCell C t q y).card + f (q+1)*(coutilTwo (coutilCell C t q y)).card)) =
    ∑ q ∈ range (t+1+1), f q*(coutilCell C (t+1) q y).card := by
  have a (q : ℕ) : ((coutilCell C (t+1) q y).card:ℝ) =
      (coutilEven C t q y).card + ((coutilOdd C t q y).card:ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=coutilCell C (t+1) q y)
      (fun x => x%2=0)).symm
  simp only [a,mul_add,sum_add_distrib]
  rw [sum_range_succ (fun q => f q*(coutilEven C t q y).card),
      sum_range_succ' (fun q => f q*(coutilOdd C t q y).card),
      coutil_even_top,coutil_odd_zero,card_empty,Nat.cast_zero,mul_zero,mul_zero,add_zero,add_zero]
  congr 1
  · refine sum_congr rfl ?_
    intro q _
    rcases lt_or_ge (C^(t+1)*coutilR (t+1) q) 1 with h|h
    · simp only [z _ h,zero_mul]
    rw [le_antisymm (coutil_even_card C t q y) (samite_even h y)]
  refine sum_congr rfl ?_
  intro q _
  rcases lt_or_ge (C^(t+1)*coutilR (t+1) (q+1)) 1 with h|h
  · simp only [z _ h,zero_mul]
  rw [le_antisymm (coutil_odd_card C t q y) (samite_odd h y)]

end CollatzConjecture.Ceiling.InverseTiltPotential

namespace CollatzConjecture.Ceiling.InverseTiltPotential
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux TiltedRecordUpper TiltedBranchBalance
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

variable {W₀ : ℕ → ℕ → Prop}

lemma TiltMoment.advance (g : TiltMoment C α) (t q : ℕ) (u : 0 ≤ X) (e : 0 ≤ B)
    (h : X ≤ 3*Y + B*coutilR t q) :
    tiltPrice C α t q*X ≤ tiltPrice C α (t+1) q*X +
      tiltPrice C α (t+1) (q+1)*Y + B := by
  have b := tilt_price_cap g.pos α (t+1) (q+1)
  rw [coutil_odd] at b
  linarith only [mul_le_mul_of_nonneg_right (TiltMoment.prices g t q) u,
    mul_le_mul_of_nonneg_left h (tilt_price_nonneg C α (t+1) (q+1)),
    mul_le_mul_of_nonneg_left b e,e]

noncomputable def tiltUnder (C α U₀ : ℝ) (t q : ℕ) :=
  if coutilR t q < U₀ then tiltPrice C α t q else 0

lemma tilt_under_nonneg (C α U₀ : ℝ) (t q : ℕ) :
    0 ≤ tiltUnder C α U₀ t q := by
  unfold tiltUnder
  split
  · exact tilt_price_nonneg ..
  exact le_rfl

lemma TiltMoment.advanceUnder (g : TiltMoment C α) (t q : ℕ)
    (u : 0 ≤ X) (v : 0 ≤ Y) (e : 0 ≤ B) (h : X ≤ 3*Y + B*coutilR t q) (U₀ : ℝ) :
    tiltUnder C α U₀ t q*X ≤ tiltUnder C α (2*U₀) (t+1) q*X +
      tiltUnder C α (2*U₀) (t+1) (q+1)*Y + B := by
  rcases lt_or_ge (coutilR t q) U₀ with l|l
  · have a := coutil_pos t q
    have r : coutilR (t+1) q < 2*U₀ := by rw [coutil_even];linarith
    have s : coutilR (t+1) (q+1) < 2*U₀ := by rw [coutil_odd];linarith
    simp only [tiltUnder,ite_eq_left l,ite_eq_left r,ite_eq_left s]
    exact TiltMoment.advance g t q u e h
  rw [tiltUnder,ite_eq_right l.not_gt,zero_mul]
  exact add_nonneg (add_nonneg (mul_nonneg (tilt_under_nonneg ..) u)
    (mul_nonneg (tilt_under_nonneg ..) v)) e

end CollatzConjecture.Ceiling.InverseTiltPotential

namespace CollatzConjecture.Ceiling.InverseTiltPotential
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux TiltedRecordUpper TiltedBranchBalance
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

variable {W₀ : ℕ → ℕ → Prop}

noncomputable def tiltMass (C α U₀ : ℝ) (y t : ℕ) :=
  ∑ q ∈ range (t+1), tiltUnder C α U₀ t q*(coutilCell C t q y).card

noncomputable def tiltSeed (C α : ℝ) (y t : ℕ) :=
  ∑ q ∈ range (t+1), tiltPrice C α t q*(coutilCell C t q y).card

lemma tilt_seed (a : (2:ℝ)^t < U₀) (C α : ℝ) (y : ℕ) :
    tiltMass C α U₀ y t = tiltSeed C α y t := by
  refine sum_congr rfl ?_
  intro q _
  rw [tiltUnder,ite_eq_left ((coutil_upper t q).trans_lt a)]

lemma tilt_mass_zero (p : 0 < C) (h : C^t*U₀ ≤ 1) (α : ℝ) (y : ℕ) :
    tiltMass C α U₀ y t = 0 := by
  refine sum_eq_zero ?_
  intro q _
  rcases (coutilCell C t q y).eq_empty_or_nonempty with z|z
  · rw [z,card_empty,Nat.cast_zero,mul_zero]
  obtain ⟨x,l⟩ := z
  have v := (coutil_cell.mp l).large
  have b := le_of_mul_le_mul_left (h.trans v) (pow_pos p t)
  rw [tiltUnder,ite_eq_right b.not_gt,zero_mul]

theorem TiltBalance.flow (v : TiltBalance C B H) (g : TiltMoment C α)
    (w : H ≤ t) (U₀ : ℝ) (y : ℕ) :
    tiltMass C α U₀ y t ≤ tiltMass C α (2*U₀) y (t+1) + B*(1/((t:ℝ)+1)^3) := by
  have z (q : ℕ) (u : C^(t+1)*coutilR (t+1) q < 1) :
      tiltUnder C α (2*U₀) (t+1) q = 0 := by
    simp [tiltUnder,tilt_price_zero g.power g.pos u]
  have m : B*(1/((t:ℝ)+1)^3) = ∑ _q ∈ range (t+1), B/((t:ℝ)+1)^4 := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  rw [tiltMass,tiltMass,← samite_expand C t y _ z,m,← sum_add_distrib]
  refine sum_le_sum ?_
  intro q _
  have f := v.budget
  exact TiltMoment.advanceUnder g t q (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
    (v.branch t q y w) U₀

end CollatzConjecture.Ceiling.InverseTiltPotential

namespace CollatzConjecture.Ceiling.InverseTiltPotential
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux TiltedRecordUpper TiltedBranchBalance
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

variable {W₀ : ℕ → ℕ → Prop}

noncomputable def tiltBand (C U₀ : ℝ) (y t q : ℕ) :=
  if U₀ ≤ coutilR t q ∧ coutilR t q < 2*U₀ then coutilCell C t q y else ∅

noncomputable def tiltDeck (C U₀ : ℝ) (y t : ℕ) :=
  (range (t+1)).biUnion fun q => tiltBand C U₀ y t q

lemma tilt_band : x ∈ tiltBand C U₀ y t q ↔
    U₀ ≤ coutilR t q ∧ coutilR t q < 2*U₀ ∧ CoutilAt C t q y x := by
  unfold tiltBand
  rw [← and_assoc]
  split
  · rename_i h
    exact coutil_cell.trans (and_iff_right h).symm
  rename_i h
  simp [h]

lemma tilt_deck : x ∈ tiltDeck C U₀ y t ↔
    ∃ q, U₀ ≤ coutilR t q ∧ coutilR t q < 2*U₀ ∧ CoutilAt C t q y x := by
  constructor
  · intro l
    obtain ⟨q,_,h⟩ := mem_biUnion.mp l
    exact ⟨q,tilt_band.mp h⟩
  rintro ⟨q,u,v,a⟩
  have b : q < t+1 := by rw [← a.2.1]; exact Nat.lt_succ_of_le (shortcutOddCount_le ..)
  exact mem_biUnion.mpr ⟨q,mem_range.mpr b,tilt_band.mpr ⟨u,v,a⟩⟩

lemma tilt_deck_card (C U₀ : ℝ) (y t : ℕ) : (tiltDeck C U₀ y t).card =
    ∑ q ∈ range (t+1), (tiltBand C U₀ y t q).card := by
  refine card_biUnion ?_
  intro q _ j _ e
  apply Finset.disjoint_left.mpr
  intro x a b
  exact e ((tilt_band.mp a).2.2.2.1.symm.trans (tilt_band.mp b).2.2.2.1)

lemma samite_charge (p : 0 < C) (h : 0 < U₀) (α : ℝ) (t q y : ℕ) :
    tiltUnder C α (2*U₀) t q*(coutilCell C t q y).card ≤
      tiltUnder C α U₀ t q*(coutilCell C t q y).card + (tiltBand C U₀ y t q).card/U₀ := by
  rcases lt_or_ge (coutilR t q) (2*U₀) with r|r
  · rcases lt_or_ge (coutilR t q) U₀ with a|a
    · simp only [tiltUnder,ite_eq_left r,ite_eq_left a]
      exact le_add_of_nonneg_right (by positivity)
    rw [tiltUnder,ite_eq_left r,tiltUnder,ite_eq_right a.not_gt,tiltBand,
      ite_eq_left (And.intro a r),zero_mul,zero_add,le_div_iff₀ h,mul_right_comm]
    exact mul_le_of_le_one_left (by positivity)
      ((mul_le_mul_of_nonneg_left a (tilt_price_nonneg C α t q)).trans
        (tilt_price_cap p α t q))
  rw [tiltUnder,ite_eq_right r.not_gt,zero_mul]
  exact add_nonneg (mul_nonneg (tilt_under_nonneg ..) (Nat.cast_nonneg _)) (by positivity)

end CollatzConjecture.Ceiling.InverseTiltPotential

namespace CollatzConjecture.Ceiling.InverseTiltPotential
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux TiltedRecordUpper TiltedBranchBalance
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

variable {W₀ : ℕ → ℕ → Prop}

lemma TiltBalance.carry (v : TiltBalance C B H) (g : TiltMoment C α)
    (w : H ≤ t) (u : 0 < U₀) (y : ℕ) :
    tiltMass C α U₀ y t ≤ tiltMass C α U₀ y (t+1) +
      (tiltDeck C U₀ y (t+1)).card/U₀ + B*(1/((t:ℝ)+1)^3) := by
  refine (TiltBalance.flow v g w U₀ y).trans (add_le_add_left ?_ _)
  rw [tiltMass,tiltMass,tilt_deck_card,Nat.cast_sum,Finset.sum_div,← sum_add_distrib]
  exact sum_le_sum fun _ _ => samite_charge g.pos u α _ _ y

noncomputable def tiltTail (k n : ℕ) := ∑ i ∈ range n, 1/(((k+i:ℕ):ℝ)+1)^3

lemma tilt_tail (l : 0 < k) (n : ℕ) : tiltTail k n ≤ 1/(k:ℝ)^2 := by
  have a : tiltTail k n + 1/((↑(k+n:ℕ):ℝ))^2 ≤ 1/(k:ℝ)^2 := by
    induction n with
    | zero => simp [tiltTail]
    | succ i ih =>
      rw [tiltTail,sum_range_succ,add_assoc,Nat.add_succ,Nat.cast_succ]
      refine le_trans (add_le_add_right ?_ _) ih
      have u : 0 < ((k+i:ℕ):ℝ) := by positivity
      field_simp
      nlinarith
  exact le_trans (le_add_of_nonneg_right (by positivity)) a

lemma TiltBalance.collect (v : TiltBalance C B H) (g : TiltMoment C α)
    (w : H ≤ k) (u : 0 < U₀) (y n : ℕ) :
    tiltMass C α U₀ y k ≤ tiltMass C α U₀ y (k+n) +
      (∑ i ∈ range n, ((tiltDeck C U₀ y (k+i+1)).card:ℝ))/U₀ + B*tiltTail k n := by
  induction n with
  | zero => simp [tiltTail]
  | succ i ih =>
    rw [sum_range_succ,tiltTail,sum_range_succ,Nat.add_succ,add_div,mul_add]
    rw [tiltTail] at ih
    linarith only [ih,TiltBalance.carry v g (by omega : H ≤ k+i) u y]

end CollatzConjecture.Ceiling.InverseTiltPotential

namespace CollatzConjecture.Ceiling.InverseTiltPotential
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux TiltedRecordUpper TiltedBranchBalance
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

variable {W₀ : ℕ → ℕ → Prop}

/-- A finite collection of adjacent rows accounts for the seed mass,
up to the sum of all trit errors from k onward. -/
theorem TiltBalance.crossing (v : TiltBalance C B H) (g : TiltMoment C α)
    (w : H ≤ k) (p : 0 < k) (u : (2:ℝ)^k < U₀) (y : ℕ) :
    ∃ n : ℕ, tiltSeed C α y k ≤
      (∑ i ∈ range n, ((tiltDeck C U₀ y (k+i+1)).card:ℝ))/U₀ + B/(k:ℝ)^2 := by
  have b : 0 < U₀ := lt_trans (by positivity) u
  obtain ⟨n,d⟩ := exists_pow_lt_of_lt_one (show 0 < 1/U₀ by positivity) v.short
  have h : C^(k+n)*U₀ ≤ 1 := by
    rw [← le_div_iff₀ b]
    exact (pow_le_pow_of_le_one v.pos.le v.short.le (Nat.le_add_left n k)).trans d.le
  have z := TiltBalance.collect v g w b y n
  rw [tilt_seed u,tilt_mass_zero v.pos h,zero_add] at z
  refine ⟨n,z.trans (add_le_add_right ?_ _)⟩
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (tilt_tail p n) v.budget.le

end CollatzConjecture.Ceiling.InverseTiltPotential
