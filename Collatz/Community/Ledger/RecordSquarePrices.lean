import Collatz.Community.Ledger.DescentSquareTail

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
# Inverse-square prices of strict records by date

A cover with arbitrary clocks, following Eric Hou's strict
record count in PassageCount. Each record costs a summable
series if the required drop grows fast enough in its date.
The elementary estimates in n-7ec9de729d. The cover and
the upper bound for survivors must be supplied separately.
-/

namespace CollatzConjecture.Ceiling.RecordSquarePrices
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

/-- Eric Hou's strict record estimate in PassageCount applied to a
single annulus. Every launch pays its own inverse square. -/
lemma buckskin_band (v : S ⊆ Ico k (2*k)) (l : 0 < y) (m : 0 < k)
    (g : ∀ x ∈ S, RecordAt t x y) :
    baftMass S*y ≤ 6*(t+1)/k := by
  have a : (S.card:ℝ)*y ≤ 6*(t+1)*k := by
    have e := record_count v l g
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at e
    exact e
  have e : baftMass S ≤ (S.card:ℝ)*(1/(k:ℝ)^2) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x u
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (mem_Ico.mp (v u)).1) _)
  apply le_trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg y))
  calc
    _ = ((S.card:ℝ)*y)*(1/(k:ℝ)^2) := by ring
    _ ≤ (6*(t+1)*k)*(1/(k:ℝ)^2) := mul_le_mul_of_nonneg_right a (by positivity)
    _ = _ := by field_simp

end CollatzConjecture.Ceiling.RecordSquarePrices

namespace CollatzConjecture.Ceiling.RecordSquarePrices
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

/-- The factor 12 comes from geometric summation over the successive
annuli starting at the actual minimum. No rounding of the lower cutoff. -/
lemma buckskin_radii (l : 0 < y)
    (g : ∀ x ∈ S, RecordAt t x y) (q : 0 < X)
    (v : ∀ x ∈ S, X ≤ (x:ℝ)) :
    (∑ x ∈ S, (1:ℝ)/(x:ℝ)^2)*y ≤ 12*(t+1)/X := by
  induction S using Finset.strongInductionOn generalizing X with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty,zero_mul]
      positivity
    let a := S.min' h
    have e : a ∈ S := S.min'_mem h
    have u := v a e
    have z : 0 < a := by exact_mod_cast q.trans_le u
    let D := S.filter fun x => x < 2*a
    let E := S.filter fun x => ¬x < 2*a
    have z₁ : E ⊂ S := by
      refine ⟨filter_subset ..,fun r => ?_⟩
      exact (mem_filter.mp (r e)).2 (by omega)
    have b : D ⊆ Ico a (2*a) := by
      intro x f
      exact mem_Ico.mpr ⟨S.min'_le x (mem_filter.mp f).1,(mem_filter.mp f).2⟩
    have r := buckskin_band b l z (fun x f => g x (mem_filter.mp f).1)
    have o := ih E z₁ (fun x f => g x (mem_filter.mp f).1)
      (X:=2*(a:ℝ)) (by positivity)
      (fun x f => by exact_mod_cast le_of_not_gt (mem_filter.mp f).2)
    rw [← sum_filter_add_sum_filter_not S (fun x => x < 2*a),add_mul]
    refine le_trans (add_le_add r o) ?_
    rw [show 6*(t+1)/(a:ℝ)+12*(t+1)/(2*a)=12*(t+1)/a by ring]
    exact div_le_div_of_nonneg_left (by positivity) q u



def BuckskinStep (w : ℕ → ℝ) (t y x : ℕ) :=
  RecordAt t x y ∧ w t*y ≤ x

noncomputable def buckskinRate (w : ℕ → ℝ) (t : ℕ) := 12*(t+1)/w t

theorem buckskin_fee (l : 0 < y) (p : 0 < w t)
    (g : ∀ x ∈ S, BuckskinStep w t y x) :
    baftMass S ≤ buckskinRate w t / (y:ℝ)^2 := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < y by positivity)
  have f : 0 < w t * y := by positivity
  refine le_trans (buckskin_radii l (fun x e => (g x e).1) f (fun x e => (g x e).2)) ?_
  unfold buckskinRate
  exact le_of_eq (by field_simp)

end CollatzConjecture.Ceiling.RecordSquarePrices

namespace CollatzConjecture.Ceiling.RecordSquarePrices
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

def BuckskinTo (w : ℕ → ℝ) (t : ℕ) (A : Finset ℕ) (x : ℕ) :=
  ∃ y ∈ A, BuckskinStep w t y x

lemma buckskin_targets (p : 0 < w t)
    (l : ∀ y ∈ A, 0 < y) (g : ∀ x ∈ S, BuckskinTo w t A x) :
    baftMass S ≤ buckskinRate w t * baftMass A := by
  unfold baftMass
  rw [mul_sum]
  apply baft_cover S A (BuckskinStep w t) _ g
  intro y f
  rw [← mul_div_assoc,mul_one]
  exact buckskin_fee (l y f) p (fun _ z => (mem_filter.mp z).2)

def BuckskinRow (w : ℕ → ℝ) (J : ℕ → ℕ) (A : Finset ℕ) (b t x : ℕ) :=
  ∃ y ∈ A, J y ≤ b ∧ b ≤ J y + t ∧ BuckskinStep w t y x

lemma buckskin_rows (p : 0 < w t) (J : ℕ → ℕ)
    (l : ∀ y ∈ A, 0 < y)
    (v : ∀ i ≤ b, baftMass (A.filter fun y => J y = i) ≤ X)
    (g : ∀ x ∈ S, BuckskinRow w J A b t x) :
    baftMass S ≤ (min b t + (1:ℝ)) * (buckskinRate w t * X) := by
  let R (i : ℕ) := A.filter fun y => J y = b-i
  have a : ∀ x ∈ S, ∃ i ∈ range (min b t+1), BuckskinTo w t (R i) x := by
    intro x e
    obtain ⟨y,f,h,c,r⟩ := g x e
    exact ⟨b-J y,mem_range.mpr (by omega),y,mem_filter.mpr ⟨f,by omega⟩,r⟩
  refine le_trans (baft_cover S (range (min b t+1)) (fun i => BuckskinTo w t (R i))
    (fun _ => buckskinRate w t * X) a ?_) ?_
  · intro i _
    exact (buckskin_targets (A:=R i) p (fun _ f => l _ (mem_filter.mp f).1)
      (fun _ e => (mem_filter.mp e).2)).trans (mul_le_mul_of_nonneg_left
        (v _ (Nat.sub_le b i)) (by unfold buckskinRate; positivity))
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]

end CollatzConjecture.Ceiling.RecordSquarePrices

namespace CollatzConjecture.Ceiling.RecordSquarePrices
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

noncomputable def buckskinCost (w : ℕ → ℝ) (b t : ℕ) :=
  (min b t + (1:ℝ)) * buckskinRate w t

theorem buckskin_dates (p : ∀ t, 0 < w t) (J : ℕ → ℕ)
    (l : ∀ y ∈ A, 0 < y)
    (v : ∀ i ≤ b, baftMass (A.filter fun y => J y = i) ≤ X)
    (g : ∀ x ∈ S, ∃ t, BuckskinRow w J A b t x) :
    ∃ n : ℕ, baftMass S ≤ (∑ t ∈ range n, buckskinCost w b t)*X := by
  choose! T p' using g
  let n := S.sup T + 1
  refine ⟨n,?_⟩
  rw [sum_mul]
  apply baft_cover S (range n) (BuckskinRow w J A b)
  · intro x e
    exact ⟨T x,mem_range.mpr (Nat.lt_succ_of_le (le_sup e)),p' x e⟩
  intro t _
  rw [buckskinCost,mul_assoc]
  exact buckskin_rows (p t) J l v (fun _ z => (mem_filter.mp z).2)

theorem buckskin_weighted (p : ∀ t, 0 < w t) (J : ℕ → ℕ)
    (h : 0 < H) (a : 0 ≤ W)
    (l : ∀ y ∈ A, 0 < y)
    (v : ∀ i ≤ b, H * baftMass (A.filter fun y => J y = i) ≤ Z)
    (r : ∀ x ∈ S, f x ≤ W)
    (g : ∀ x ∈ S, ∃ t, BuckskinRow w J A b t x) :
    ∃ n : ℕ, H*(∑ x ∈ S, f x/(x:ℝ)^2) ≤ W*Z*(∑ t ∈ range n, buckskinCost w b t) := by
  have v' : ∀ i ≤ b, baftMass (A.filter fun y => J y = i) ≤ Z/H := by
    intro i e
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact v i e
  obtain ⟨n,d⟩ := buckskin_dates p J l v' g
  have u : (∑ x ∈ S, f x/(x:ℝ)^2) ≤ W*baftMass S := by
    unfold baftMass
    rw [mul_sum]
    apply sum_le_sum
    intro x e
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (r x e) (sq_nonneg _)
  refine ⟨n,le_trans (mul_le_mul_of_nonneg_left
    (u.trans (mul_le_mul_of_nonneg_left d a)) (Nat.cast_nonneg H)) ?_⟩
  exact le_of_eq (by field_simp)

end CollatzConjecture.Ceiling.RecordSquarePrices

namespace CollatzConjecture.Ceiling.RecordSquarePrices
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

lemma buckskin_rate_pos (p : ∀ t, 0 < w t) (t : ℕ) : 0 < buckskinRate w t := by
  unfold buckskinRate
  exact div_pos (by positivity) (p _)

theorem buckskin_bounded (p : ∀ t, 0 < w t)
    (h : Summable fun t : ℕ => ((t:ℝ)+1)*buckskinRate w t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b n : ℕ, ∑ t ∈ range n, buckskinCost w b t ≤ K := by
  have a : ∀ t : ℕ, 0 ≤ ((t:ℝ)+1)*buckskinRate w t :=
    fun t => mul_nonneg (by positivity) (buckskin_rate_pos p _).le
  refine ⟨∑' t : ℕ, ((t:ℝ)+1)*buckskinRate w t,tsum_nonneg a,fun b n => ?_⟩
  refine le_trans (sum_le_sum ?_) (h.sum_le_tsum (range n) (fun t _ => a t))
  intro t _
  exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr (min_le_right _ _)) _) (buckskin_rate_pos p _).le

theorem buckskin_little (p : ∀ t, 0 < w t)
    (h : Summable (buckskinRate w)) (e : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ n : ℕ, ∑ t ∈ range n, buckskinCost w b t ≤ ε*(b+1) := by
  let F (b t : ℕ) : ℝ := buckskinCost w b t / (b+1)
  have a : ∀ b t, 0 ≤ F b t := by
    intro b t
    unfold F buckskinCost
    exact div_nonneg (mul_nonneg (by positivity) (buckskin_rate_pos p _).le) (by positivity)
  have u : ∀ b t, F b t ≤ buckskinRate w t := by
    intro b t
    unfold F buckskinCost
    rw [div_le_iff₀ (by positivity),mul_comm (buckskinRate w t)]
    exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr (min_le_left _ _)) _) (buckskin_rate_pos p _).le
  have l : ∀ t : ℕ, Tendsto (fun b => F b t) atTop (𝓝 0) := by
    intro t
    refine Tendsto.congr' ?_ ((tendsto_const_nhds (x:=((t:ℝ)+1)*buckskinRate w t)).div_atTop
      (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_ge_atTop t] with b hb
    simp [F,buckskinCost,min_eq_right (show (t:ℝ) ≤ b by exact_mod_cast hb)]
  have l' := tendsto_tsum_of_dominated_convergence (f:=F) (g:=fun _ => 0) h l
    (Eventually.of_forall fun b t => by simpa [Real.norm_eq_abs,abs_of_nonneg (a b t)] using u b t)
  rw [tsum_zero] at l'
  filter_upwards [l'.eventually (gt_mem_nhds e)] with b hb
  intro n
  rw [← div_le_iff₀ (by positivity),sum_div]
  exact ((Summable.of_nonneg_of_le (a b) (u b) h).sum_le_tsum (range n)
    (fun t _ => a b t)).trans (le_of_lt hb)

end CollatzConjecture.Ceiling.RecordSquarePrices

namespace CollatzConjecture.Ceiling.RecordSquarePrices
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

structure BuckskinWeight (w : ℕ → ℝ) : Prop where
  zero : w 0 = 1
  positive : ∀ i, 0 < w i
  strict : StrictMono w
  submul : ∀ t s, w (t+s) ≤ w t * w s

noncomputable def buckskinPoly (α ρ : ℝ) (t : ℕ) := ((α+t)/α)^ρ

lemma buckskin_power (a : 0 < α) (r : 0 < ρ) : BuckskinWeight (buckskinPoly α ρ) := by
  constructor
  · simp [buckskinPoly,a.ne']
  · intro i
    unfold buckskinPoly
    positivity
  · intro i j h
    unfold buckskinPoly
    apply Real.rpow_lt_rpow (by positivity) _ r
    exact div_lt_div_of_pos_right (by gcongr) a
  intro t s
  unfold buckskinPoly
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ r.le
  push_cast
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (Nat.cast_nonneg (α:=ℝ) t)]

lemma buckskin_series (r : 1 < ρ) (C : ℝ) :
    Summable fun t : ℕ => C / ((t:ℝ)+1)^ρ := by
  have a := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.mpr r)
  simpa only [Nat.cast_add,Nat.cast_one,mul_one_div] using a.mul_left C

lemma buckskin_rate_bound (a : 1 ≤ α) (r : 0 ≤ ρ) (t : ℕ) :
    buckskinRate (buckskinPoly α ρ) t ≤ 12*α^ρ/((t:ℝ)+1)^(ρ-1) := by
  have a' : 0 < α := by linarith
  unfold buckskinRate buckskinPoly
  rw [Real.div_rpow (by positivity) a'.le,Real.rpow_sub (by positivity),Real.rpow_one]
  rw [div_div_eq_mul_div,div_div_eq_mul_div,mul_right_comm (12:ℝ)]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact Real.rpow_le_rpow (by positivity) (by linarith) r

end CollatzConjecture.Ceiling.RecordSquarePrices

namespace CollatzConjecture.Ceiling.RecordSquarePrices
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

theorem buckskin_summable (a : 1 ≤ α) (r : 2 < ρ) :
    Summable (buckskinRate (buckskinPoly α ρ)) := by
  apply Summable.of_nonneg_of_le _ (buckskin_rate_bound a (by linarith : 0 ≤ ρ))
  · exact buckskin_series (by linarith : 1 < ρ-1) _
  exact fun t => (buckskin_rate_pos (buckskin_power (by linarith : 0 < α)
    (by linarith : 0 < ρ)).positive t).le

theorem buckskin_moment (a : 1 ≤ α) (r : 3 < ρ) :
    Summable fun t : ℕ => ((t:ℝ)+1)*buckskinRate (buckskinPoly α ρ) t := by
  have u := (buckskin_power (by linarith : 0 < α) (by linarith : 0 < ρ)).positive
  refine Summable.of_nonneg_of_le
    (fun t => mul_nonneg (by positivity) (buckskin_rate_pos u _).le) ?_
    (buckskin_series (by linarith : 1 < ρ-2) (12*α^ρ))
  intro t
  refine le_trans (mul_le_mul_of_nonneg_left (buckskin_rate_bound a
    (by linarith : 0 ≤ ρ) t) (by positivity)) ?_
  rw [show ρ-2=ρ-1-1 by ring,Real.rpow_sub (by positivity) (ρ-1),Real.rpow_one,div_div_eq_mul_div]
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.RecordSquarePrices
