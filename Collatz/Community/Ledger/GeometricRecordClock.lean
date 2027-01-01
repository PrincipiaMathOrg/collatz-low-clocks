import Collatz.Community.Ledger.PassageCount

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
# Geometric records, a linear clock, and a per-date estimate

The deterministic part of n-08b085553c. Extends Eric Hou's strict
record count (n-470c81cb72) in PassageCount. Use T for the shortcut.
For 0 < C < 1 permit a drop from x at date i > 0 if
T^[i] x < C^i x, the destination satisfies P, and i is within the
chosen lookahead. Both the unrestricted lookahead and floor(log2 x)
satisfy CamletRule. CamletFirst takes the first site y admitting
no such drop, at date t. Put B=C/(3(1-C)).

* CamletFirst.line proves y < C^(t-s) T^[s] x at all s < t.
  After a jump overshooting t the remaining part still fits the
  lookahead at y. For x < 2^L and C^m <= 1/2 we have t <= m L.
* CamletFirst.loss bounds (1 - product) y by B. The product uses
  3u/(3u+1) at odd departures before the stop. This removes any
  date dependence from the per-date cost.
* camlet_price prices arbitrary finite date lists chosen per target.
  camlet_octave bounds the fraction of inputs in [N,2N) stopping in A
  by max(3B,2+2B)(mL+1) times the sum of 1/y over A when 2N <= 2^L.
  The high-target refinement camlet_peak keeps the additive one.
* Extending the horizon or raising C only moves the stopping site
  downwards and the date upwards (CamletFirst.compare). For every
  input both stabilize as C increases to one (CamletFirst.stabilizes).
  With all dates available, for P closed under taking predecessors,
  the result is the earliest minimum over allowed sites and the start.
  Before the limit the score is T^[s] x / C^s (CamletFirst.profile).

This module does not claim uniform convergence of the clocks, the
probabilistic refinement in the note, or either open Collatz step.
-/

namespace CollatzConjecture.Ceiling.GeometricRecordClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount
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

/-- At date s the remaining part of any permitted lookahead still fits. -/
def CamletRule (W₀ : ℕ → ℕ → Prop) :=
  ∀ (x s i : ℕ), W₀ x (s+i) → W₀ (T^[s] x) i

def camletLog (x i : ℕ) := i ≤ Nat.log 2 x

lemma camlet_log : CamletRule camletLog := by
  intro x s i h
  by_cases a : x = 0
  · have v : s+i ≤ 0 := by simpa [a,camletLog] using h
    exact (show i = 0 by omega) ▸ Nat.zero_le _
  have f : 2^(s+i) ≤ x := (Nat.le_log_iff_pow_le (by decide : 1 < 2) a).mp h
  rw [pow_add] at f
  have t := Nat.le_of_mul_le_mul_left (f.trans (lower_clock x s))
    (by positivity : 0 < (2:ℕ)^s)
  exact Nat.le_log_of_pow_le (by decide) t

lemma camlet_all : CamletRule (fun _ _ => True) := fun _ _ _ _ => trivial

def CamletStay (C : ℝ) (P : ℕ → Prop) (W₀ : ℕ → ℕ → Prop) (x : ℕ) :=
  ¬∃ i : ℕ, 0 < i ∧ W₀ x i ∧ (T^[i] x:ℝ) < C^i*x ∧ P (T^[i] x)

lemma camlet_next (c : 0 < C) (d : C < 1) (l : ¬ CamletStay C P W₀ x) :
    ∃ i : ℕ, 0 < i ∧ W₀ x i ∧ (T^[i] x:ℝ) < C^i*x ∧ T^[i] x < x ∧ P (T^[i] x) := by
  obtain ⟨i,u,v,r,g⟩ := not_not.mp l
  have b := r.trans_le (mul_le_of_le_one_left (Nat.cast_nonneg x)
    (pow_le_one₀ c.le d.le))
  exact ⟨i,u,v,r,by exact_mod_cast b,g⟩

lemma camlet_exists (c : 0 < C) (d : C < 1) (P : ℕ → Prop) (W₀ : ℕ → ℕ → Prop)
    (x : ℕ) : ∃ t, CamletStay C P W₀ (T^[t] x) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases v : CamletStay C P W₀ x
    · exact ⟨0,v⟩
    obtain ⟨i,_,_,_,u,_⟩ := camlet_next c d v
    obtain ⟨t,a⟩ := ih _ u
    exact ⟨t+i,by rwa [Function.iterate_add_apply]⟩

end CollatzConjecture.Ceiling.GeometricRecordClock

namespace CollatzConjecture.Ceiling.GeometricRecordClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount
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

structure CamletFirst (C : ℝ) (P : ℕ → Prop) (W₀ : ℕ → ℕ → Prop) (t x y : ℕ) : Prop where
  endpt : T^[t] x = y
  stop : CamletStay C P W₀ y
  before : ∀ i < t, ¬ CamletStay C P W₀ (T^[i] x)

lemma camlet_first (c : 0 < C) (d : C < 1) (P : ℕ → Prop) (W₀ : ℕ → ℕ → Prop)
    (x : ℕ) : ∃ t y, CamletFirst C P W₀ t x y := by
  have v := camlet_exists c d P W₀ x
  exact ⟨_,_,rfl,Nat.find_spec v,fun _ l => Nat.find_min v l⟩

lemma CamletFirst.shift (v : CamletFirst C P W₀ t x y) (l : s ≤ t) :
    CamletFirst C P W₀ (t-s) (T^[s] x) y := by
  refine ⟨?_,v.stop,?_⟩
  · rw [← Function.iterate_add_apply,Nat.sub_add_cancel l,v.endpt]
  intro i e
  rw [← Function.iterate_add_apply]
  exact v.before _ (by omega)

lemma CamletFirst.overshoot (w : CamletRule W₀) (c : 0 < C)
    (v : CamletFirst C P W₀ t x y) (u : t ≤ i)
    (h : W₀ x i) (a : (T^[i] x:ℝ) < C^i*x) (p : P (T^[i] x)) :
    (y:ℝ) < C^t*x := by
  rcases u.eq_or_lt with rfl|b
  · rwa [v.endpt] at a
  have f : T^[i-t] y = T^[i] x := by
    rw [← v.endpt,← Function.iterate_add_apply,Nat.sub_add_cancel u]
  have r : C^(i-t)*y ≤ (T^[i] x:ℝ) := by
    apply le_of_not_gt
    intro e
    apply v.stop
    have d : W₀ y (i-t) := by
      rw [← v.endpt]
      exact w x t _ (by rwa [Nat.add_sub_of_le u])
    exact ⟨i-t,by omega,d,by rwa [f],by rwa [f]⟩
  apply lt_of_mul_lt_mul_left _ (pow_nonneg c.le (i-t))
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel u]
  exact r.trans_lt a

end CollatzConjecture.Ceiling.GeometricRecordClock

namespace CollatzConjecture.Ceiling.GeometricRecordClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount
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

lemma CamletFirst.initial (w : CamletRule W₀) (c : 0 < C) (d : C < 1)
    (v : CamletFirst C P W₀ t x y) (l : 0 < t) : (y:ℝ) < C^t*x := by
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    obtain ⟨i,p,h,a,_,z⟩ := camlet_next c d (v.before 0 l)
    change W₀ x i at h
    change (T^[i] x:ℝ) < C^i*x at a
    rcases lt_or_ge i t with f|f
    · have r := ih (t-i) (by omega) (v.shift f.le) (by omega)
      have e := r.trans (mul_lt_mul_of_pos_left a (pow_pos c (t-i)))
      rwa [← mul_assoc,← pow_add,Nat.sub_add_cancel f.le] at e
    exact v.overshoot w c f h a z

/-- All earlier values lie strictly above the backwards geometric profile. -/
theorem CamletFirst.line (w : CamletRule W₀) (c : 0 < C) (d : C < 1)
    (v : CamletFirst C P W₀ t x y) (l : s < t) :
    (y:ℝ) < C^(t-s)*(T^[s] x:ℝ) :=
  (v.shift l.le).initial w c d (by omega)

lemma CamletFirst.record (w : CamletRule W₀) (c : 0 < C) (d : C < 1)
    (v : CamletFirst C P W₀ t x y) : RecordAt t x y := by
  refine ⟨v.endpt,fun s l => ?_⟩
  have a := (v.line w c d l).trans_le
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ c.le d.le))
  exact_mod_cast a

theorem CamletFirst.time (w : CamletRule W₀) (c : 0 < C) (d : C < 1) (b : C^m ≤ 1/2)
    (v : CamletFirst C P W₀ t x y) (p : 0 < x) (u : x < 2^L) : t ≤ m*L := by
  by_contra! h
  have r := v.initial w c d (by omega)
  have f : C^t ≤ ((1:ℝ)/2)^L := by
    refine (pow_le_pow_of_le_one c.le d.le h.le).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg c.le m) b _
  have s : 0 < y := by
    have e := lower_clock x t
    rw [v.endpt] at e
    exact Nat.pos_of_ne_zero fun i => by rw [i,Nat.mul_zero] at e; omega
  have i : (1:ℝ) ≤ y := by exact_mod_cast s
  have e := i.trans_lt (r.trans_le (mul_le_mul_of_nonneg_right f (Nat.cast_nonneg x)))
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,lt_div_iff₀ (by positivity),one_mul] at e
  exact u.not_ge (by exact_mod_cast e.le)

end CollatzConjecture.Ceiling.GeometricRecordClock

namespace CollatzConjecture.Ceiling.GeometricRecordClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount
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

lemma camlet_fee (c : 0 < C) (h : (y:ℝ) ≤ C^t*x) :
    3*(1-factor x)*(y:ℝ) ≤ C^t := by
  by_cases a : Odd x
  · have v : 1-factor x=1/(3*(x:ℝ)+1) := by
      rw [factor,ite_eq_left a]
      field_simp
      ring
    rw [v,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [h,pow_pos c t]
  rw [factor,ite_eq_right a,sub_self]
  simpa only [zero_mul,mul_zero] using pow_nonneg c.le t

/-- The correction costs a bounded amount divided by the destination.
The constant is independent of every height and date. -/
theorem CamletFirst.loss_sum (w : CamletRule W₀) (c : 0 < C) (d : C < 1)
    (v : CamletFirst C P W₀ t x y) :
    (1-C)*(3*(1-pathWeight x t)*(y:ℝ)) ≤ C*(1-C^t) := by
  induction t generalizing x with
  | zero => simp [pathWeight]
  | succ t ih =>
    have u : CamletFirst C P W₀ t (T x) y := v.shift (by omega : 1 ≤ t+1)
    have i := ih u
    have e := camlet_fee c (v.initial w c d (by omega)).le
    have a : 3*(1-pathWeight x (t+1))*(y:ℝ) ≤
        C^(t+1)+3*(1-pathWeight (T x) t)*(y:ℝ) := by
      have f := mul_nonneg (sub_nonneg.mpr (factor_le x))
        (sub_nonneg.mpr (path_range (T x) t).2)
      rw [pathWeight]
      linarith only [e,mul_nonneg f (Nat.cast_nonneg (α:=ℝ) y)]
    refine (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr d.le)).trans ?_
    rw [pow_succ]
    linarith only [i]

theorem CamletFirst.loss (w : CamletRule W₀) (c : 0 < C) (d : C < 1)
    (v : CamletFirst C P W₀ t x y) :
    (1-pathWeight x t)*(y:ℝ) ≤ C/(3*(1-C)) := by
  rw [le_div_iff₀ (by have := sub_pos.mpr d;positivity)]
  linarith only [v.loss_sum w c d,mul_nonneg c.le (pow_nonneg c.le t)]

end CollatzConjecture.Ceiling.GeometricRecordClock

namespace CollatzConjecture.Ceiling.GeometricRecordClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount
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

open NeighbourSlopeWalk

lemma camlet_odd (f : RecordAt t x y) (g : RecordAt t z y)
    (u : x ≤ 2*z) (q : 2 < 3*pathWeight x t) (l : 0 < y) : odds t z ≤ odds t x := by
  by_contra! h
  have v : (3:ℝ)^(odds t x+1) ≤ 3^odds t z := pow_le_pow_right₀ (by norm_num) h
  have e : (x:ℝ) ≤ 2*z := by exact_mod_cast u
  have s : 3 * (3^(odds t x)*(x:ℝ)) ≤ 2 * (3^(odds t z)*(z:ℝ)) := by
    rw [pow_succ] at v
    linarith only [mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 3^(odds t x) by positivity),
      mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α:=ℝ) z)]
  rw [f.scale,g.scale,← mul_assoc,← mul_assoc (2:ℝ)] at s
  have p := le_of_mul_le_mul_right s (show (0:ℝ) < 2^t*y by positivity)
  linarith only [p,q,(path_range z t).2]

theorem camlet_width (f : RecordAt t x y) (g : RecordAt t z y)
    (a : z ≤ 2*x) (b : x ≤ 2*z) (l : 0 < y)
    (u : (1-pathWeight x t)*y ≤ B) (v : (1-pathWeight z t)*y ≤ B)
    (p : 3*B < y) : (y:ℝ)*z ≤ y*(x:ℝ)+B*z := by
  have r : 2 < 3*pathWeight x t := by
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α:=ℝ) y)
    linarith only [p,u]
  have s : 2 < 3*pathWeight z t := by
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α:=ℝ) y)
    linarith only [p,v]
  have q := le_antisymm (camlet_odd f g b r l) (camlet_odd g f a s l)
  have e : pathWeight x t*(z:ℝ) = pathWeight z t*(x:ℝ) := by
    apply mul_right_cancel₀ (by positivity : (2:ℝ)^t*y ≠ 0)
    rw [mul_right_comm,← f.scale,mul_right_comm (pathWeight z t),← g.scale,q]
    ring
  have i := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) x) (path_range z t).2
  rw [← e] at i
  linarith only [mul_le_mul_of_nonneg_right i (Nat.cast_nonneg (α:=ℝ) y),
    mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) z)]

end CollatzConjecture.Ceiling.GeometricRecordClock

namespace CollatzConjecture.Ceiling.GeometricRecordClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount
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

/-- Price a date with its actual path loss, regardless of the stopping rule. -/
theorem camlet_count_large (v : S ⊆ Ico N (2*N)) (l : 0 < y)
    (e : ∀ x ∈ S, RecordAt t x y) (r : ∀ x ∈ S, (1-pathWeight x t)*y ≤ B)
    (p : 0 ≤ B) (h : 3*B < y) : (S.card:ℝ)*y ≤ y+2*B*N := by
  rcases S.eq_empty_or_nonempty with u|u
  · rw [u,card_empty,Nat.cast_zero,zero_mul];positivity
  let a := S.min' u
  let b := S.max' u
  have m : a ∈ S := min'_mem S u
  have n : b ∈ S := max'_mem S u
  have i := mem_Ico.mp (v m)
  have f := mem_Ico.mp (v n)
  have w := camlet_width (e a m) (e b n) (by omega) (by omega) l (r a m) (r b n) h
  have d : S ⊆ Icc a b :=
    fun x g => mem_Icc.mpr ⟨min'_le S x g,le_max' S x g⟩
  have c := card_le_card d
  rw [Nat.card_Icc] at c
  have k : a ≤ b := min'_le S b n
  have j : (S.card:ℝ)+a ≤ b+1 := by exact_mod_cast (show S.card+a ≤ b+1 by omega)
  have s : (b:ℝ) ≤ 2*N := by exact_mod_cast f.2.le
  linarith only [mul_le_mul_of_nonneg_right j (Nat.cast_nonneg (α:=ℝ) y),
    w,mul_le_mul_of_nonneg_left s p]

theorem camlet_count (v : S ⊆ Ico N (2*N)) (l : 0 < y)
    (e : ∀ x ∈ S, RecordAt t x y) (r : ∀ x ∈ S, (1-pathWeight x t)*y ≤ B)
    (p : 0 ≤ B) :
    (S.card:ℝ) ≤ max (3*B) (2+2*B)*N*(1/(y:ℝ)) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  rcases le_or_gt (y:ℝ) (3*B) with h|h
  · have u : (S.card:ℝ) ≤ N := by
      have z := card_le_card v
      rw [Nat.card_Ico] at z
      exact_mod_cast (show S.card ≤ N by omega)
    rw [mul_comm (max _ _)]
    exact mul_le_mul u (h.trans (le_max_left ..)) (by positivity) (by positivity)
  rcases S.eq_empty_or_nonempty with u|u
  · rw [u,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (le_trans (by positivity) (le_max_right ..)) (by positivity)
  obtain ⟨x,a⟩ := u
  have z : (y:ℝ) ≤ 2*N :=
    by exact_mod_cast (e x a).start.trans (mem_Ico.mp (v a)).2.le
  refine (camlet_count_large v l e r p h).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg (α:=ℝ) N)))
  linarith only [z]

end CollatzConjecture.Ceiling.GeometricRecordClock

namespace CollatzConjecture.Ceiling.GeometricRecordClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount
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

noncomputable def camletFactor (B : ℝ) := max (3*B) (2+2*B)

noncomputable def camletSources (N t y : ℕ) (B : ℝ) :=
  (Ico N (2*N)).filter fun x => RecordAt t x y ∧ (1-pathWeight x t)*y ≤ B

/-- Each target may request different dates. Only their cardinalities
enter the estimate. Loss bounds are only needed on the paying rows. -/
theorem camlet_price (v : S ⊆ Ico N (2*N)) (l : ∀ y ∈ A, 0 < y)
    (p : 0 ≤ B) (dates : ℕ → Finset ℕ) (k : ∀ y ∈ A, (dates y).card ≤ D)
    (e : ∀ x ∈ S, ∃ y ∈ A, ∃ t ∈ dates y, RecordAt t x y ∧ (1-pathWeight x t)*y ≤ B) :
    (S.card:ℝ) ≤ camletFactor B*D*N*targetFee A := by
  let R (y : ℕ) := (dates y).biUnion fun t => camletSources N t y B
  have u : S ⊆ A.biUnion R := by
    intro x h
    obtain ⟨y,a,t,b,f,g⟩ := e x h
    exact mem_biUnion.mpr ⟨y,a,mem_biUnion.mpr ⟨t,b,mem_filter.mpr ⟨v h,f,g⟩⟩⟩
  have f := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card u).trans card_biUnion_le)
  rw [Nat.cast_sum] at f
  refine f.trans ?_
  rw [targetFee,mul_sum]
  refine sum_le_sum fun y a => ?_
  have z : ((R y).card:ℝ) ≤ ∑ t ∈ dates y, ((camletSources N t y B).card:ℝ) :=
    by exact_mod_cast (show (R y).card ≤ ∑ t ∈ dates y, (camletSources N t y B).card
      from card_biUnion_le)
  have w (t : ℕ) (_ : t ∈ dates y) :
      ((camletSources N t y B).card:ℝ) ≤ camletFactor B*N*(1/(y:ℝ)) :=
    camlet_count (t:=t) (filter_subset ..) (l _ a) (fun _ q => (mem_filter.mp q).2.1)
      (fun _ q => (mem_filter.mp q).2.2) p
  refine (z.trans (sum_le_sum w)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have i : 0 ≤ camletFactor B := le_trans (by positivity) (le_max_left ..)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (k y a))
    (by positivity)).trans_eq (by ring)

end CollatzConjecture.Ceiling.GeometricRecordClock

namespace CollatzConjecture.Ceiling.GeometricRecordClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount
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

noncomputable def camletColumn (C : ℝ) (P : ℕ → Prop) (W₀ : ℕ → ℕ → Prop)
    (N : ℕ) (A : Finset ℕ) :=
  (Ico N (2*N)).filter fun x => ∃ t, ∃ y ∈ A, CamletFirst C P W₀ t x y

/-- Count the full input octave. The coefficient is linear in its log height. -/
theorem camlet_octave (w : CamletRule W₀) (c : 0 < C) (d : C < 1) (b : C^m ≤ 1/2)
    (P : ℕ → Prop) (l : ∀ y ∈ A, 0 < y) (a : 0 < N) (u : 2*N ≤ 2^L) :
    ((camletColumn C P W₀ N A).card:ℝ) ≤
      camletFactor (C/(3*(1-C)))*((m:ℝ)*L+1)*N*targetFee A := by
  have s := sub_pos.mpr d
  rw [← Nat.cast_mul,← Nat.cast_add_one]
  refine camlet_price (filter_subset ..) l (by positivity)
    (fun _ => range (m*L+1)) (fun _ _ => le_of_eq (card_range _)) ?_
  intro x h
  obtain ⟨e,t,y,g,v⟩ := mem_filter.mp h
  obtain ⟨i,f⟩ := mem_Ico.mp e
  have q := v.time w c d b (a.trans_le i) (f.trans_le u)
  exact ⟨y,g,t,mem_range.mpr (Nat.lt_succ_of_le q),v.record w c d,v.loss w c d⟩

/-- A deterministic estimate with a smaller coefficient if all targets
are far above the absolute loss and well below the sample. -/
theorem camlet_peak (w : CamletRule W₀) (c : 0 < C) (d : C < 1) (l : 0 < y)
    (h : 3*(C/(3*(1-C))) < y) (v : S ⊆ Ico N (2*N))
    (e : ∀ x ∈ S, CamletFirst C P W₀ t x y) :
    (S.card:ℝ)*y ≤ y+2*(C/(3*(1-C)))*N := by
  have s := sub_pos.mpr d
  exact camlet_count_large (t:=t) v l (fun x a => (e x a).record w c d)
    (fun x a => (e x a).loss w c d) (by positivity) h

end CollatzConjecture.Ceiling.GeometricRecordClock

namespace CollatzConjecture.Ceiling.GeometricRecordClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount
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

variable {W₁ : ℕ → ℕ → Prop} {Q : ℕ → Prop}

theorem camlet_nested (c : 0 < C) (r : C ≤ X) (p : ∀ y, P y → Q y)
    (w : ∀ y i, W₀ y i → W₁ y i) (h : CamletStay X Q W₁ x) : CamletStay C P W₀ x := by
  rintro ⟨i,l,v,a,e⟩
  exact h ⟨i,l,w _ _ v,a.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ c.le r _) (Nat.cast_nonneg x)),p _ e⟩

theorem CamletFirst.nested (c : 0 < C) (r : C ≤ X) (p : ∀ y, P y → Q y)
    (w : ∀ y i, W₀ y i → W₁ y i)
    (a : CamletFirst C P W₀ t x y) (b : CamletFirst X Q W₁ s x z) :
    t ≤ s ∧ CamletFirst X Q W₁ (s-t) y z := by
  have v : t ≤ s := by
    refine le_of_not_gt fun h => a.before _ h ?_
    rw [b.endpt]
    exact camlet_nested c r p w b.stop
  exact ⟨v,a.endpt ▸ b.shift v⟩

/-- Extending the horizon or raising the threshold only moves to
a smaller site. The clock moves in the opposite direction. -/
theorem CamletFirst.compare (c : 0 < C) (r : C ≤ X) (d : X < 1)
    (p : ∀ y, P y → Q y) (w : ∀ y i, W₀ y i → W₁ y i)
    (u : CamletRule W₁)
    (a : CamletFirst C P W₀ t x y) (b : CamletFirst X Q W₁ s x z) :
    (t=s ∧ y=z) ∨ (t<s ∧ (z:ℝ) < X^(s-t)*y) := by
  obtain ⟨e,f⟩ := a.nested c r p w b
  rcases e.eq_or_lt with e|e
  · exact Or.inl ⟨e,by rw [← a.endpt,e,b.endpt]⟩
  exact Or.inr ⟨e,f.initial u (c.trans_le r) d (by omega)⟩

theorem CamletFirst.unique (a : CamletFirst C P W₀ t x y) (b : CamletFirst C P W₀ s x z) :
    t = s ∧ y = z := by
  have v : t = s := by
    rcases lt_trichotomy t s with h|h|h
    · exact (b.before t h (by rw [a.endpt];exact a.stop)).elim
    · exact h
    exact (a.before s h (by rw [b.endpt];exact b.stop)).elim
  exact ⟨v,by rw [← a.endpt,v,b.endpt]⟩

end CollatzConjecture.Ceiling.GeometricRecordClock

namespace CollatzConjecture.Ceiling.GeometricRecordClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount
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

lemma camlet_one_exists (P : ℕ → Prop) (W₀ : ℕ → ℕ → Prop) (x : ℕ) :
    ∃ t, CamletStay 1 P W₀ (T^[t] x) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases v : CamletStay 1 P W₀ x
    · exact ⟨0,v⟩
    obtain ⟨i,_,_,u,_⟩ := not_not.mp v
    rw [one_pow,one_mul] at u
    obtain ⟨t,a⟩ := ih _ (Nat.cast_lt.mp u)
    exact ⟨t+i,by rwa [Function.iterate_add_apply]⟩

lemma camlet_one (P : ℕ → Prop) (W₀ : ℕ → ℕ → Prop) (x : ℕ) :
    ∃ t y, CamletFirst 1 P W₀ t x y := by
  have v := camlet_one_exists P W₀ x
  exact ⟨_,_,rfl,Nat.find_spec v,fun _ l => Nat.find_min v l⟩

/-- At every individual input the clock and site are eventually
literally equal to those for strict descent as C increases to one. -/
theorem CamletFirst.stabilizes (v : CamletFirst 1 P W₀ t x y) :
    ∀ᶠ C : ℝ in 𝓝[<] 1, CamletFirst C P W₀ t x y := by
  have z : ∀ᶠ C : ℝ in 𝓝[<] 1, ∀ i ∈ range t, ¬ CamletStay C P W₀ (T^[i] x) := by
    refine (eventually_all_finset _).mpr ?_
    intro i l
    obtain ⟨j,h,a,b,d⟩ := not_not.mp (v.before i (mem_range.mp l))
    have r : ContinuousAt (fun C : ℝ => C^j*(T^[i] x:ℝ)) 1 := by fun_prop
    have e := (tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Iio 1) r.tendsto).eventually
      (lt_mem_nhds b)
    filter_upwards [e] with C f
    exact fun g => g ⟨j,h,a,f,d⟩
  have u : ∀ᶠ C : ℝ in 𝓝[<] 1, C < 1 := self_mem_nhdsWithin
  have p : ∀ᶠ C : ℝ in 𝓝[<] 1, 0 < C :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [z,u,p] with C e f h
  exact ⟨v.endpt,camlet_nested h f.le (fun _ q => q) (fun _ _ q => q) v.stop,
    fun i a => e i (mem_range.mpr a)⟩

end CollatzConjecture.Ceiling.GeometricRecordClock

namespace CollatzConjecture.Ceiling.GeometricRecordClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount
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

lemma CamletFirst.record_one (w : CamletRule W₀) (v : CamletFirst 1 P W₀ t x y) :
    RecordAt t x y := by
  have p : ∀ᶠ C : ℝ in 𝓝[<] 1, 0 < C :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))
  have u : ∀ᶠ C : ℝ in 𝓝[<] 1, C < 1 := self_mem_nhdsWithin
  obtain ⟨_,f,h,k⟩ := (v.stabilizes.and (p.and u)).exists
  exact f.record w h k

/-- At threshold one and with unrestricted lookahead we have the first
minimum among the start and all allowed later values. -/
theorem CamletFirst.minimum (p : ∀ i u, P (T^[i] u) → P u)
    (v : CamletFirst 1 P (fun _ _ => True) t x y) :
    RecordAt t x y ∧ (t = 0 ∨ P y) ∧ ∀ s, P (T^[s] x) → y ≤ T^[s] x := by
  have r := v.record_one camlet_all
  refine ⟨r,?_,?_⟩
  · rcases t.eq_zero_or_pos with e|e
    · exact Or.inl e
    right
    obtain ⟨j,h,_,_,g⟩ := not_not.mp (v.before (t-1) (by omega))
    rw [← Function.iterate_add_apply,show j+(t-1)=j-1+t by omega,Function.iterate_add_apply,v.endpt] at g
    exact p _ _ g
  intro s h
  rcases lt_trichotomy s t with e|e|e
  · exact (r.2 s e).le
  · rw [e,r.1]
  by_contra! a
  have f : T^[s-t] y = T^[s] x := by
    rw [← r.1,← Function.iterate_add_apply,Nat.sub_add_cancel e.le]
  exact v.stop ⟨s-t,by omega,trivial,by rw [f,one_pow,one_mul];exact_mod_cast a,by rwa [f]⟩

end CollatzConjecture.Ceiling.GeometricRecordClock

namespace CollatzConjecture.Ceiling.GeometricRecordClock
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount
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

/-- With all future dates available, the record minimizes T^[s] x / C^s
over all allowed endpoints and the starting point. Ties use the first date. -/
theorem CamletFirst.profile (p : ∀ i u, P (T^[i] u) → P u) (c : 0 < C) (d : C < 1)
    (v : CamletFirst C P (fun _ _ => True) t x y) :
    (t = 0 ∨ P y) ∧ (∀ s < t, C^s*y < C^t*(T^[s] x:ℝ)) ∧
    ∀ s, s = 0 ∨ P (T^[s] x) → C^s*y ≤ C^t*(T^[s] x:ℝ) := by
  have e : ∀ s < t, C^s*y < C^t*(T^[s] x:ℝ) := by
    intro s h
    have q := mul_lt_mul_of_pos_left (v.line camlet_all c d h) (pow_pos c s)
    rwa [← mul_assoc,← pow_add,Nat.add_sub_of_le h.le] at q
  refine ⟨?_,e,?_⟩
  · rcases t.eq_zero_or_pos with l|l
    · exact Or.inl l
    obtain ⟨j,h,_,_,_,g⟩ := camlet_next c d (v.before (t-1) (by omega))
    rw [← Function.iterate_add_apply,show j+(t-1)=j-1+t by omega,Function.iterate_add_apply,v.endpt] at g
    exact Or.inr (p _ _ g)
  intro s h
  rcases lt_trichotomy s t with r|r|r
  · exact (e s r).le
  · rw [r,v.endpt]
  have f : T^[s-t] y = T^[s] x := by
    rw [← v.endpt,← Function.iterate_add_apply,Nat.sub_add_cancel r.le]
  have u : C^(s-t)*y ≤ (T^[s] x:ℝ) := by
    apply le_of_not_gt
    intro b
    exact v.stop ⟨s-t,by omega,trivial,by rwa [f],by rw [f];exact h.resolve_left (by omega)⟩
  have a := mul_le_mul_of_nonneg_left u (pow_nonneg c.le t)
  rwa [← mul_assoc,← pow_add,Nat.add_sub_of_le r.le] at a

end CollatzConjecture.Ceiling.GeometricRecordClock
