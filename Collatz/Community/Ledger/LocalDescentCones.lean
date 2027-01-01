import Collatz.Community.Ledger.TiltedRecordUpper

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
# Removing exactly the overlaps in local descent

For the tilted comparison in n-d6b5035b58. The cone at y consists
of those starts reaching y with a strict drop below C^i v by both
floor(log2 v) and the date of y at every earlier site v.

* nainsook_iff recognizes this relation by the first-stop rule with
  only targets at least y allowed.
* nainsook_first gives exact equality with the first-stop event
  for a retained y when all its predecessors are allowed. The
  simultaneous lower event works for longer clocks as well.
* nainsook_loss isolates the earlier plain stops that could obstruct
  logarithmic lookahead on a path already above the geometric line.
* DescentCone.nested and nainsook_sum give exact pruning. Delete y
  if it points to a smaller member of the target set. The remaining
  origin sets are disjoint, and the union has not changed.
* nainsook_pruned_upper charges only the final list by sum 1/y.

The lower estimate for an individual cone is separate.
-/

namespace CollatzConjecture.Ceiling.LocalDescentCones
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper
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

/-- Each earlier site admits a drop by its own clock and by the endpoint. -/
structure LocalDescent (C : ℝ) (t x y : ℕ) : Prop where
  endpt : T^[t] x = y
  drop : ∀ s < t, ∃ i : ℕ, 0 < i ∧ i+s ≤ t ∧ camletLog (T^[s] x) i ∧
    (T^[i] (T^[s] x):ℝ) < C^i * T^[s] x

def DescentCone (C : ℝ) (y x : ℕ) := ∃ t, LocalDescent C t x y

lemma LocalDescent.refl (C : ℝ) (x : ℕ) : LocalDescent C 0 x x :=
  ⟨rfl,fun _ e => False.elim (Nat.not_lt_zero _ e)⟩

lemma LocalDescent.shift (p : LocalDescent C t x y) (a : s ≤ t) :
    LocalDescent C (t-s) (T^[s] x) y := by
  refine ⟨by rw [← Function.iterate_add_apply,Nat.sub_add_cancel a,p.endpt],?_⟩
  intro u l
  obtain ⟨i,r,b,h,f⟩ := p.drop (u+s) (by omega)
  rw [← Function.iterate_add_apply]
  exact ⟨i,r,by omega,h,f⟩

lemma LocalDescent.trans (p : LocalDescent C t x y) (v : LocalDescent C s y z) :
    LocalDescent C (s+t) x z := by
  refine ⟨by rw [Function.iterate_add_apply,p.endpt,v.endpt],?_⟩
  intro u l
  rcases lt_or_ge u t with a|a
  · obtain ⟨i,r,b,h,f⟩ := p.drop u a
    exact ⟨i,r,by omega,h,f⟩
  have b : T^[u] x=T^[u-t] y := by
    rw [← p.endpt,← Function.iterate_add_apply,Nat.sub_add_cancel a]
  rw [b]
  obtain ⟨i,r,e,h,f⟩ := v.drop (u-t) (by omega)
  exact ⟨i,r,by omega,h,f⟩

lemma DescentCone.refl (C : ℝ) (x : ℕ) : DescentCone C x x :=
  ⟨0,LocalDescent.refl C x⟩

lemma DescentCone.trans (p : DescentCone C y x) (v : DescentCone C z y) :
    DescentCone C z x := by
  obtain ⟨_,u⟩ := p
  obtain ⟨_,w⟩ := v
  exact ⟨_,u.trans w⟩

theorem DescentCone.compare (p : DescentCone C y x) (v : DescentCone C z x) :
    DescentCone C z y ∨ DescentCone C y z := by
  obtain ⟨i,r⟩ := p
  obtain ⟨j,s⟩ := v
  rcases le_total i j with a|a
  · exact Or.inl ⟨_,by rw [← r.endpt]; exact s.shift a⟩
  exact Or.inr ⟨_,by rw [← s.endpt]; exact r.shift a⟩

theorem DescentCone.nested (p : DescentCone C y x) (v : DescentCone C z x) :
    (∀ u, DescentCone C y u → DescentCone C z u) ∨
    (∀ u, DescentCone C z u → DescentCone C y u) := by
  rcases p.compare v with a|a
  · exact Or.inl (fun _ f => f.trans a)
  exact Or.inr (fun _ f => f.trans a)

end CollatzConjecture.Ceiling.LocalDescentCones

namespace CollatzConjecture.Ceiling.LocalDescentCones
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper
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

lemma LocalDescent.initial (c : 0 < C) (p : LocalDescent C t x y) (l : 0 < t) :
    (y:ℝ) < C^t*x := by
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    obtain ⟨i,u,v,_,f⟩ := p.drop 0 l
    change (T^[i] x:ℝ) < C^i*x at f
    rw [Nat.add_zero] at v
    rcases v.eq_or_lt with rfl|a
    · rwa [p.endpt] at f
    have e := (ih (t-i) (by omega) (p.shift v) (by omega)).trans
      (mul_lt_mul_of_pos_left f (pow_pos c (t-i)))
    rwa [← mul_assoc,← pow_add,Nat.sub_add_cancel v] at e

theorem LocalDescent.line (c : 0 < C) (p : LocalDescent C t x y) (l : s < t) :
    (y:ℝ) < C^(t-s)*T^[s] x :=
  (p.shift l.le).initial c (by omega)

lemma LocalDescent.floor (c : 0 < C) (d : C < 1)
    (p : LocalDescent C t x y) (l : s ≤ t) : y ≤ T^[s] x := by
  rcases l.eq_or_lt with rfl|a
  · exact p.endpt.ge
  have v := (p.line c a).le.trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ c.le d.le))
  exact_mod_cast v

theorem LocalDescent.first (c : 0 < C) (d : C < 1) (p : LocalDescent C t x y) :
    CamletFirst C (y ≤ ·) camletLog t x y := by
  refine ⟨p.endpt,?_,?_⟩
  · rintro ⟨i,_,_,l,h⟩
    exact (not_le_of_gt (l.trans_le (mul_le_of_le_one_left (Nat.cast_nonneg _)
      (pow_le_one₀ c.le d.le)))) (by exact_mod_cast h)
  intro s l f
  obtain ⟨i,u,v,k,h⟩ := p.drop s l
  exact f ⟨i,u,k,h,by rw [← Function.iterate_add_apply]; exact p.floor c d v⟩

lemma nainsook_shorten (a : T^[t] x = y)
    (b : ∀ s < t, (y:ℝ) < C^(t-s)*T^[s] x)
    (f : ∀ s < t, ¬ CamletStay C P camletLog (T^[s] x)) : LocalDescent C t x y := by
  refine ⟨a,?_⟩
  intro s l
  obtain ⟨i,u,v,h,_⟩ := not_not.mp (f s l)
  rcases le_total (i+s) t with e|e
  · exact ⟨i,u,e,v,h⟩
  refine ⟨t-s,by omega,by omega,(show t-s ≤ i by omega).trans v,?_⟩
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel l.le,a]
  exact b s l

theorem nainsook_iff (c : 0 < C) (d : C < 1) :
    LocalDescent C t x y ↔ CamletFirst C (y ≤ ·) camletLog t x y :=
  ⟨LocalDescent.first c d,fun v =>
    nainsook_shorten v.endpt (fun _ l => v.line camlet_log c d l) v.before⟩

end CollatzConjecture.Ceiling.LocalDescentCones

namespace CollatzConjecture.Ceiling.LocalDescentCones
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper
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

/-- Simultaneous lower event, including adaptive choices of the slope and clock. -/
theorem LocalDescent.retained (p : LocalDescent C t x y) (c : 0 < C) (e : C ≤ ρ)
    (w : ∀ v i, camletLog v i → W₀ v i)
    (h : ∀ v k, T^[k] v = y → P v)
    (u : CamletStay ρ P W₀ y) : CamletFirst ρ P W₀ t x y := by
  refine ⟨p.endpt,u,?_⟩
  intro s l f
  obtain ⟨i,a,b,k,g⟩ := p.drop s l
  have v := g.trans_le
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c.le e _) (Nat.cast_nonneg _))
  refine f ⟨i,a,w _ _ k,v,h _ (t-(i+s)) ?_⟩
  rw [← Function.iterate_add_apply (n := i),← Function.iterate_add_apply,
    Nat.add_assoc,Nat.sub_add_cancel b,p.endpt]

theorem nainsook_first (c : 0 < C) (d : C < 1)
    (h : ∀ v k, T^[k] v = y → P v) (u : CamletStay C P camletLog y) :
    CamletFirst C P camletLog t x y ↔ LocalDescent C t x y :=
  ⟨fun v => nainsook_shorten v.endpt (fun _ l => v.line camlet_log c d l) v.before,
    fun p => p.retained c le_rfl (fun _ _ => id) h u⟩

lemma DescentCone.any (p : DescentCone C y x) (c : 0 < C) (d : C < 1) :
    CoutilAny C y x := by
  obtain ⟨t,a⟩ := p
  exact ⟨C,_,_,t,c,le_rfl,camlet_log,a.first c d⟩

noncomputable def descentOrigins (C : ℝ) (N y : ℕ) :=
  (Icc 1 N).filter (DescentCone C y)

theorem nainsook_upper (c : 0 < C) (d : C < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ N y : ℕ, 0 < y →
      ((descentOrigins C N y).card:ℝ)*y ≤ B*N := by
  obtain ⟨B,h,v⟩ := coutil_target d
  exact ⟨B,h,fun N y a => v N y a _ (filter_subset ..)
    (fun _ i => (mem_filter.mp i).2.any c d)⟩

/-- Only early plain first stops can obstruct the local condition. -/
theorem nainsook_loss (c : 0 < C) (d : C < 1)
    (p : T^[t] x = y) (f : ∀ s < t, (y:ℝ) < C^(t-s)*T^[s] x)
    (u : ¬DescentCone C y x) :
    ∃ s < t, CamletFirst C (fun _ => True) camletLog s x (T^[s] x) ∧
      Nat.log 2 (T^[s] x) < t-s := by
  obtain ⟨s,v,e⟩ := camlet_first c d (fun _ => True) camletLog x
  rcases lt_or_ge s t with l|l
  · have g := e.endpt
    subst v
    refine ⟨s,l,e,lt_of_not_ge fun r => ?_⟩
    refine e.stop ⟨t-s,by omega,r,?_,trivial⟩
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel l.le,p]
    exact f s l
  exact False.elim (u ⟨_,nainsook_shorten p f (fun i a => e.before i (a.trans_le l))⟩)

end CollatzConjecture.Ceiling.LocalDescentCones

namespace CollatzConjecture.Ceiling.LocalDescentCones
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper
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

lemma DescentCone.le (c : 0 < C) (d : C < 1) (p : DescentCone C y x) : y ≤ x := by
  obtain ⟨_,r⟩ := p
  exact r.floor c d (Nat.zero_le _)

noncomputable def descentPrune (C : ℝ) (A : Finset ℕ) :=
  A.filter fun y => ∀ z ∈ A, DescentCone C z y → y ≤ z

lemma descent_subset (C : ℝ) (A : Finset ℕ) : descentPrune C A ⊆ A :=
  filter_subset ..

lemma DescentCone.prune (p : DescentCone C y x) (h : y ∈ A) :
    ∃ z ∈ descentPrune C A, DescentCone C z x := by
  let G := A.filter fun v => DescentCone C v x
  have b : G.Nonempty := ⟨y,mem_filter.mpr ⟨h,p⟩⟩
  let z := G.min' b
  obtain ⟨k,w⟩ := mem_filter.mp (min'_mem G b)
  refine ⟨z,mem_filter.mpr ⟨k,?_⟩,w⟩
  intro u a f
  exact min'_le G u (mem_filter.mpr ⟨a,w.trans f⟩)

theorem nainsook_disjoint (c : 0 < C) (d : C < 1)
    (u : y ∈ descentPrune C A) (v : z ∈ descentPrune C A)
    (p : DescentCone C y x) (w : DescentCone C z x) : y = z := by
  obtain ⟨a,b⟩ := mem_filter.mp u
  obtain ⟨m,n⟩ := mem_filter.mp v
  rcases p.compare w with h|h
  · exact le_antisymm (b z m h) (h.le c d)
  exact le_antisymm (h.le c d) (n y a h)

theorem nainsook_union (C : ℝ) (A : Finset ℕ) (N : ℕ) :
    A.biUnion (descentOrigins C N) =
      (descentPrune C A).biUnion (descentOrigins C N) := by
  ext x
  simp only [mem_biUnion,descentOrigins,mem_filter]
  constructor
  · rintro ⟨y,h,u,p⟩
    obtain ⟨z,k,w⟩ := p.prune h
    exact ⟨z,k,u,w⟩
  rintro ⟨z,h,b⟩
  exact ⟨z,descent_subset C A h,b⟩

theorem nainsook_sum (c : 0 < C) (d : C < 1) (A : Finset ℕ) (N : ℕ) :
    (A.biUnion (descentOrigins C N)).card =
      ∑ y ∈ descentPrune C A, (descentOrigins C N y).card := by
  rw [nainsook_union]
  refine card_biUnion ?_
  intro y u z v e
  apply Finset.disjoint_left.mpr
  intro x a b
  exact e (nainsook_disjoint c d u v (mem_filter.mp a).2 (mem_filter.mp b).2)

end CollatzConjecture.Ceiling.LocalDescentCones

namespace CollatzConjecture.Ceiling.LocalDescentCones
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper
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

lemma descent_double (c : (1:ℝ)/2 < C) (a : 0 < y) : LocalDescent C 1 (2*y) y := by
  have v : T (2*y)=y := by
    rw [T,ite_eq_left (show Even (2*y) by exact ⟨y,by omega⟩)]
    omega
  refine ⟨v,?_⟩
  intro s l
  obtain rfl : s = 0 := by omega
  refine ⟨1,by omega,le_rfl,?_,?_⟩
  · exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by change 2^1 ≤ 2*y; omega)
  change (T (2*y):ℝ) < C^1*(↑(2*y:ℕ))
  rw [v,pow_one,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [mul_lt_mul_of_pos_right c (by positivity : 0 < (y:ℝ))]

theorem descent_doubles (c : (1:ℝ)/2 < C) (a : 0 < y) (i : ℕ) :
    DescentCone C y (2^i*y) := by
  induction i with
  | zero => simpa only [pow_zero,one_mul] using DescentCone.refl C y
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    exact DescentCone.trans ⟨_,descent_double c (by positivity)⟩ ih

theorem nainsook_priced (c : 0 < C) (d : C < 1)  
    (l : ∀ y ∈ A, B*N/(y:ℝ) ≤ ((descentOrigins C N y).card:ℝ))
    (u : ∀ y ∈ A, ((descentOrigins C N y).card:ℝ) ≤ X*N/(y:ℝ)) :
    B*N*targetFee (descentPrune C A) ≤ ((A.biUnion (descentOrigins C N)).card:ℝ) ∧
    ((A.biUnion (descentOrigins C N)).card:ℝ) ≤ X*N*targetFee (descentPrune C A) := by
  rw [nainsook_sum c d,Nat.cast_sum,targetFee,mul_sum,mul_sum]
  constructor
  · refine sum_le_sum ?_
    intro y k
    rw [← mul_div_assoc,mul_one]
    exact l y (descent_subset C A k)
  refine sum_le_sum ?_
  intro y k
  rw [← mul_div_assoc,mul_one]
  exact u y (descent_subset C A k)

theorem nainsook_pruned_upper (c : 0 < C) (d : C < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) (A : Finset ℕ), (∀ y ∈ A, 0 < y) →
    ((A.biUnion (descentOrigins C N)).card:ℝ) ≤ B*N*targetFee (descentPrune C A) := by
  obtain ⟨B,h,v⟩ := nainsook_upper c d
  refine ⟨B,h,?_⟩
  intro N A p
  apply (nainsook_priced (B:=0) (X:=B) (N:=N) (A:=A) c d (fun y _ => by simp) ?_).2
  intro y e
  have f := p y e
  exact (le_div_iff₀ (by positivity)).mpr (v N y f)

end CollatzConjecture.Ceiling.LocalDescentCones
