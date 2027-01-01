import Collatz.Community.Ledger.GeometricSurvivalTail
import Collatz.Community.Ledger.RetainedRecordBounds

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
# One reciprocal tail bound for every allowed destination rule

GeometricSurvivalTail covers sites x still above the tilted line
at floor(log2 x). The first strict drop of all other retained sites
is a record landing on a periodic site, regardless of which allowed
rule was used. Apply the project's records_charge from PassageCount
and vale_cycles from SparseNonperiodicCover.

bolton_power gives one B > 0 such that any finite set of retained
positive sites x >= 2^(20k) has sum of reciprocals <= B/2^k.
The slope may be any number at least 999999/1000000. Every rule
must allow all nonperiodic destinations. Rules and slopes can vary
with x. There is no restriction on divisibility by 3. No assumption
is made on periods or the sizes of other points on a cycle.

bolton_tail gives the general geometric version. No practical
numerical value of the leading constant is claimed.
-/

namespace CollatzConjecture.Ceiling.SimultaneousRecordTail
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier FourthLevelFlux PassageCount CommonOrbitTwentieth SparseNonperiodicCover CommonSetClockLaw GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail RetainedRecordBounds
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

/-- If the retained site fails the final plain test then its first
tilted drop is a strict record, excluded only by periodicity. -/
theorem bolton_drop (c : 0 < C) (d : C < 1) (a : BurlapAllows P)
    (xj : x ∈ Ico (2^j) (2*2^j)) (h : CamletStay C P camletLog x)
    (e : ¬MeltonHigh C j x) :
    ∃ t ≤ j, ∃ y, Cyclic y ∧ RecordAt t x y ∧ (2*C)^j ≤ 2*(y:ℝ) := by
  obtain ⟨p,_⟩ := mem_Ico.mp xj
  have u : ∃ t : ℕ, (T^[t] x:ℝ) < C^t*x := ⟨j,lt_of_not_ge e⟩
  let t := Nat.find u
  have g : (T^[t] x:ℝ) < C^t*x := Nat.find_spec u
  have z : t ≤ j := Nat.find_min' u (lt_of_not_ge e)
  have f : ∀ i < t, C^i*x ≤ (T^[i] x:ℝ) := fun _ q => le_of_not_gt (Nat.find_min u q)
  have o : 0 < t := Nat.pos_of_ne_zero fun i => by simp [i] at g
  have l : ∀ i < t, C^t*x ≤ (T^[i] x:ℝ) :=
    fun i q => (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one c.le d.le q.le) (Nat.cast_nonneg x)).trans (f _ q)
  refine ⟨t,z,_,a _ (fun b => h ⟨t,o,z.trans (Nat.le_log_of_pow_le (by decide) p),g,b⟩),
    ⟨rfl,fun i q => by exact_mod_cast g.trans_le (l i q)⟩,?_⟩
  have b := lower_clock (T^[t-1] x) 1
  rw [← Function.iterate_add_apply,show 1+(t-1)=t by omega,pow_one] at b
  rw [mul_pow,mul_comm]
  exact ((mul_le_mul (pow_le_pow_of_le_one c.le d.le z)
    (show (2:ℝ)^j ≤ x by exact_mod_cast p) (by positivity) (by positivity)).trans
      (l (t-1) (by omega))).trans (by exact_mod_cast b)

end CollatzConjecture.Ceiling.SimultaneousRecordTail

namespace CollatzConjecture.Ceiling.SimultaneousRecordTail
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier FourthLevelFlux PassageCount CommonOrbitTwentieth SparseNonperiodicCover CommonSetClockLaw GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail RetainedRecordBounds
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

noncomputable def boltonBand (C : ℝ) (j : ℕ) :=
  (valeCycles (j/20+1)).filter fun y : ℕ => (2*C)^j ≤ 2*(y:ℝ)

lemma bolton_mem (c : 0 < C) (d : C < 1) (a : BurlapAllows P)
    (xj : x ∈ Ico (2^j) (2*2^j)) (h : CamletStay C P camletLog x)
    (e : ¬MeltonHigh C j x) :
    ∃ t ≤ j, ∃ y ∈ boltonBand C j, RecordAt t x y := by
  obtain ⟨t,z,y,v,r,w⟩ := bolton_drop c d a xj h e
  have b : y < cragH (j/20+1) := by
    refine r.start.trans_lt ((mem_Ico.mp xj).2.trans_le ?_)
    rw [← pow_succ',cragH]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  exact ⟨t,z,y,mem_filter.mpr ⟨vale_cyclic b v,w⟩,r⟩

lemma bolton_pos (c : 0 < C) (e : y ∈ boltonBand C j) : 0 < y := by
  have w := (mem_filter.mp e).2
  by_contra! h
  have q : y = 0 := by omega
  rw [q,Nat.cast_zero,mul_zero] at w
  exact (not_le_of_gt (by positivity)) w

lemma bolton_fee (c : 0 < C) (j : ℕ) :
    (2*C)^j*targetFee (boltonBand C j) ≤ 2*((valeCycles (j/20+1)).card:ℝ) := by
  have u : boltonBand C j ⊆ valeCycles (j/20+1) := filter_subset ..
  rw [targetFee,mul_sum]
  refine (sum_le_sum (g:=fun _ => (2:ℝ)) fun y v => ?_).trans ?_
  · have f := bolton_pos c v
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    exact (mem_filter.mp v).2
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card u)) (by norm_num)

lemma bolton_charge (c : 0 < C) (d : C < 1) (a : BurlapAllows P)
    (w : S ⊆ Ico (2^j) (2*2^j)) (h : ∀ x ∈ S, CamletStay C P camletLog x)
    (e : ∀ x ∈ S, ¬MeltonHigh C j x) :
    (2*C)^j*targetFee S ≤ 12*((j:ℝ)+1)^2*(valeCycles (j/20+1)).card := by
  have r := records_charge w (B:=boltonBand C j) (D:=j) (fun _ m => bolton_pos c m)
    (fun x m => bolton_mem c d a (w m) (h _ m) (e _ m))
  rw [Nat.cast_pow,Nat.cast_ofNat] at r
  have u : targetFee S ≤ 6*((j:ℝ)+1)^2*targetFee (boltonBand C j) := by
    refine (melton_recip w).trans ((div_le_iff₀ (by positivity)).mpr ?_)
    exact r.trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left u (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (bolton_fee c j) (sq_nonneg ((j:ℝ)+1))]

end CollatzConjecture.Ceiling.SimultaneousRecordTail

namespace CollatzConjecture.Ceiling.SimultaneousRecordTail
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier FourthLevelFlux PassageCount CommonOrbitTwentieth SparseNonperiodicCover CommonSetClockLaw GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail RetainedRecordBounds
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

lemma bolton_exp {u : ℝ} (p : 1 < u) (l : 524272 < u^20) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ,
      12*((j:ℝ)+1)^2*(valeCycles (j/20+1)).card ≤ B*u^j := by
  let r := (524272:ℝ)/u^20
  have b := zero_lt_one.trans p
  have n : 0 ≤ r := by unfold r; positivity
  have a : r < 1 := (div_lt_one (by positivity)).mpr l
  obtain ⟨A,t⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one 4 n a).bddAbove_range
  let D := max 1 A
  have d : 0 < D := by unfold D;positivity
  refine ⟨16526400*D*u^40,by positivity,?_⟩
  intro j
  let k := j/20+2
  have f : (k:ℝ)^4*r^k ≤ D := (t (Set.mem_range_self k)).trans (le_max_right ..)
  have g : (k:ℝ)^4*524272^k ≤ D*u^(20*k) := by
    unfold r at f
    rw [div_pow,← mul_div_assoc,← pow_mul,div_le_iff₀ (by positivity)] at f
    exact f
  have h : ((valeCycles (j/20+1)).card:ℝ) ≤ 3443*(k:ℝ)^2*524272^k := by
    exact_mod_cast vale_cycles (j/20+1)
  have w : (j:ℝ)+1 ≤ 20*k := by exact_mod_cast (show j+1 ≤ 20*k by unfold k;omega)
  calc
    _ ≤ 12*(20*(k:ℝ))^2*(3443*(k:ℝ)^2*524272^k) := by gcongr
    _ = 16526400*((k:ℝ)^4*524272^k) := by ring
    _ ≤ 16526400*(D*u^(20*k)) := mul_le_mul_of_nonneg_left g (by norm_num)
    _ ≤ 16526400*(D*u^(40+j)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ p.le (by unfold k;omega)) d.le) (by norm_num)
    _ = _ := by rw [pow_add];ring

end CollatzConjecture.Ceiling.SimultaneousRecordTail

namespace CollatzConjecture.Ceiling.SimultaneousRecordTail
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier FourthLevelFlux PassageCount CommonOrbitTwentieth SparseNonperiodicCover CommonSetClockLaw GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail RetainedRecordBounds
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

structure BoltonGap (C α ρ : ℝ) : Prop extends TiltMoment C α where
  bound : meltonRatio C α ≤ ρ
  small : ρ < 1
  room : 1 < 2*C*ρ
  margin : 524272 < (2*C*ρ)^20

lemma BoltonGap.positive (g : BoltonGap C α ρ) : 0 < ρ :=
  (melton_gap g.toTiltMoment).1.trans_le g.bound

theorem bolton_shell (g : BoltonGap C α ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {P}, BurlapAllows P → ∀ {j : ℕ} {S : Finset ℕ},
      S ⊆ Ico (2^j) (2*2^j) → (∀ x ∈ S, CamletStay C P camletLog x) →
      targetFee S ≤ B*ρ^j := by
  obtain ⟨B,h,l⟩ := bolton_exp g.room g.margin
  have c := g.pos
  refine ⟨2^α+B,by positivity,?_⟩
  intro P a j S w e
  let A := S.filter (MeltonHigh C j)
  let D := S.filter fun x => ¬MeltonHigh C j x
  have p : targetFee S = targetFee A + targetFee D :=
    (sum_filter_add_sum_filter_not S (MeltonHigh C j) (fun x => (1:ℝ)/x)).symm
  have m : targetFee A ≤ 2^α*ρ^j :=
    (melton_shell g.toTiltMoment ((filter_subset ..).trans w)
      (fun x q => (mem_filter.mp q).2)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (melton_gap g.toTiltMoment).1.le g.bound _) (by positivity))
  have r : targetFee D ≤ B*ρ^j := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (2*C)^j by positivity)
    have v := bolton_charge c g.short a
      (show D ⊆ _ from (filter_subset ..).trans w)
      (fun x q => e _ (mem_filter.mp q).1) (fun x q => (mem_filter.mp q).2)
    refine (v.trans (l j)).trans_eq ?_
    rw [mul_pow (2*C) ρ]
    ring
  rw [p,add_mul]
  exact add_le_add m r

end CollatzConjecture.Ceiling.SimultaneousRecordTail

namespace CollatzConjecture.Ceiling.SimultaneousRecordTail
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier FourthLevelFlux PassageCount CommonOrbitTwentieth SparseNonperiodicCover CommonSetClockLaw GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail RetainedRecordBounds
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

/-- Simultaneous over all steeper slopes and all rules allowing
nonperiodic destinations, even when both depend on x. -/
def BoltonUnion (C : ℝ) (x : ℕ) :=
  ∃ (D : ℝ) (P : ℕ → Prop), C ≤ D ∧ BurlapAllows P ∧ CamletStay D P camletLog x

lemma bolton_union (c : 0 < C) (h : BoltonUnion C x) :
    CamletStay C (fun y => ¬Cyclic y) camletLog x := by
  obtain ⟨D,P,b,u,v⟩ := h
  rintro ⟨i,p,q,f,g⟩
  exact g (u _ (fun m => v ⟨i,p,q,f.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ c.le b i) (Nat.cast_nonneg _)),m⟩))

def BoltonRate (C ρ B : ℝ) :=
  0 < B ∧ ∀ {k : ℕ} {S : Finset ℕ}, (∀ x ∈ S, 2^k ≤ x) →
    (∀ x ∈ S, BoltonUnion C x) → targetFee S ≤ B*ρ^k

theorem bolton_tail (g : BoltonGap C α ρ) : ∃ B, BoltonRate C ρ B := by
  obtain ⟨B,h,v⟩ := bolton_shell g
  have p := g.positive
  have l := sub_pos.mpr g.small
  refine ⟨B/(1-ρ),by positivity,?_⟩
  intro k S t w
  refine melton_geometric (a:=fun j => B/(1-ρ)*ρ^j) t ?_ (fun _ => by positivity)
  intro j _
  let A := S.filter fun x => Nat.log 2 x = j
  have u : A ⊆ Ico (2^j) (2*2^j) := by
    intro x m
    obtain ⟨q,rfl⟩ := mem_filter.mp m
    exact melton_bin (lt_of_lt_of_le (by positivity) (t _ q))
  have a : BurlapAllows (fun x => ¬Cyclic x) := fun _ e => not_not.mp e
  refine (v a u (fun x m => bolton_union g.pos (w x (mem_filter.mp m).1))).trans_eq ?_
  rw [pow_succ]
  field_simp

end CollatzConjecture.Ceiling.SimultaneousRecordTail

namespace CollatzConjecture.Ceiling.SimultaneousRecordTail
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier FourthLevelFlux PassageCount CommonOrbitTwentieth SparseNonperiodicCover CommonSetClockLaw GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail RetainedRecordBounds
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

noncomputable def boltonC : ℝ := 999999/1000000
noncomputable def boltonR : ℝ := 965936/1000000

lemma bolton_gap : BoltonGap boltonC (1/2) boltonR := by
  have g : TiltSlope boltonC := ⟨by norm_num [boltonC],by norm_num [boltonC],
    by norm_num [boltonC]⟩
  have c := g.pos
  have b : boltonR < 1 := by norm_num [boltonR]
  have q : 1+(3:ℝ)^((1:ℝ)/2) < boltonR*(2*(2*boltonC)^((1:ℝ)/2)) := by
    rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
    have u : Real.sqrt 3 ≤ 1732051/1000000 := Real.sqrt_le_iff.mpr (by norm_num)
    have v : (1414212:ℝ)/1000000 ≤ Real.sqrt (2*boltonC) :=
      (Real.le_sqrt' (by norm_num)).mpr (by norm_num [boltonC])
    unfold boltonR
    linarith only [u,v]
  have a : TiltMoment boltonC (1/2) :=
    ⟨g,by norm_num,q.trans_le (mul_le_of_le_one_left (by positivity) b.le)⟩
  refine ⟨a,(div_le_iff₀ (by positivity)).mpr q.le,b,?_,?_⟩ <;> norm_num [boltonR,boltonC]

lemma bolton_twenty : boltonR^20 ≤ 1/2 := by norm_num [boltonR]

theorem bolton_power :
    ∃ B : ℝ, 0 < B ∧ ∀ {k : ℕ} {S : Finset ℕ}, (∀ x ∈ S, 2^(20*k) ≤ x) →
      (∀ x ∈ S, BoltonUnion boltonC x) → targetFee S ≤ B/(2:ℝ)^k := by
  obtain ⟨B,h,v⟩ := bolton_tail bolton_gap
  refine ⟨B,h,?_⟩
  intro k S p w
  refine (v p w).trans ?_
  rw [pow_mul,div_eq_mul_inv,← inv_pow,← one_div]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (pow_nonneg bolton_gap.positive.le _) bolton_twenty _) h.le

end CollatzConjecture.Ceiling.SimultaneousRecordTail
