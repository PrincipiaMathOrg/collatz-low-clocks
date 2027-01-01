import Collatz.Community.Ledger.LocalDescentCones
import Collatz.Community.Ledger.InverseTiltSeed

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
# Two-sided reciprocal counts with logarithmic lookahead

Finishes (1) of n-d6b5035b58. For every fixed slope r strictly
between sqrt(3)/2 and 1 there are constants 0 < X,Y such that for
every positive y <= N with 3 not dividing y,

  X*N <= y * #(descentOrigins r N y) <= Y*N.

These origins reach y by T. Every earlier site v has a strict drop
below r^i v by both floor(log2 v) and the date of y. There is no
assumption about the eventual orbit or retention at y.

descent_lower uses the good seeds in InverseTiltSeed, then the
finite scale crossing in InverseTiltPotential. The second loss
in TiltedBranchBalance and the upper in TiltedRecordUpper control
the cost of origins that stop too soon. The remaining histories are
distinct and meet the short local requirement. See lustring_account.
The lost fraction is O(1/k^2) of the relevant inverse scale,
independently of the target and sample. Append boundedly many
halvings to recover y.

descent_prices combines the estimates. DescentPrices.pruned extends
them to every finite target list after exact deletion of overlaps.
DescentPrices.packing bounds the sum of 1/y over the pruned list.

Credit for the tilted first-stop bounds and the L15073 connection
goes to Matthew Hart in #general bc0a147d9e1643c9b8f0bff670b8b3f1.
The application to limiting parent squares is a separate step.
-/

namespace CollatzConjecture.Ceiling.LocalDescentLower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance LocalDescentCones InverseTiltPotential InverseTiltSeed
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

structure TiltRoom (C ρ : ℝ) (y : ℕ) : Prop where
  large : 1+1/(1-C) ≤ (y:ℝ)
  twice : 2*(1/(1-C)) ≤ (y:ℝ)
  slack : (y:ℝ) < ρ/C*((y:ℝ)-1/(1-C))

theorem tilt_room (g : TiltSlope C) (h : C < ρ) :
    ∃ M : ℕ, ∀ y : ℕ, M ≤ y → TiltRoom C ρ y := by
  let B := 1/(1-C)
  have f := sub_pos.mpr g.short
  have p := g.pos
  have o := p.trans h
  have v := sub_pos.mpr h
  have e : 0 < B := by unfold B; positivity
  obtain ⟨M,w⟩ := exists_nat_gt (1+2*B+ρ*B/(ρ-C))
  refine ⟨M,?_⟩
  intro y u
  have j := w.trans_le (Nat.cast_le.mpr u)
  have k : 0 ≤ ρ*B/(ρ-C) := by positivity
  refine ⟨?_,?_,?_⟩
  · change 1+B ≤ (y:ℝ)
    linarith
  · change 2*B ≤ (y:ℝ)
    linarith
  change (y:ℝ) < ρ/C*((y:ℝ)-B)
  have r := (div_lt_iff₀ v).mp (show ρ*B/(ρ-C) < (y:ℝ) by linarith)
  rw [div_mul_eq_mul_div,lt_div_iff₀ p]
  linarith

lemma tilt_room_pos (g : TiltSlope C) (w : TiltRoom C ρ y) : 0 < y := by
  have f := sub_pos.mpr g.short
  exact_mod_cast (show (0:ℝ) < y from lt_of_lt_of_le (by positivity) w.large)

lemma tilt_room_line (g : TiltSlope C) (h : C < ρ) (w : TiltRoom C ρ y)
    (a : CoutilAt C t q y x) (u : 0 < t) : (y:ℝ) < ρ^t*x := by
  have p := g.pos
  have m := p.trans h
  have b : 0 ≤ (y:ℝ)-1/(1-C) := by linarith only [w.large]
  have v : ρ/C ≤ (ρ/C)^t := le_self_pow₀ (one_le_div p |>.mpr h.le) u.ne'
  have j : (ρ/C)^t ≤ ρ^t*coutilR t q := by
    rw [div_pow,div_le_iff₀ (pow_pos p t),mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by rw [mul_comm];exact a.large)
  have z : coutilR t q*((y:ℝ)-1/(1-C)) ≤ x := by linarith only [(orlon_span a g).2]
  refine w.slack.trans_le ((mul_le_mul_of_nonneg_right (v.trans j) b).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left z (pow_nonneg m.le _)

end CollatzConjecture.Ceiling.LocalDescentLower

namespace CollatzConjecture.Ceiling.LocalDescentLower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance LocalDescentCones InverseTiltPotential InverseTiltSeed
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

lemma lustring_suffix (a : CoutilAt C t q y x) (h : s ≤ t) :
    CoutilAt C (t-s) (shortcutOddCount (t-s) (T^[s] x)) y (T^[s] x) := by
  refine ⟨by rw [← Function.iterate_add_apply,Nat.sub_add_cancel h,a.1],rfl,?_⟩
  have b : CoutilPath C (s+(t-s)) x := by rw [Nat.add_sub_of_le h];exact a.2.2
  exact b.skip

lemma lustring_line (g : TiltSlope C) (h : C < ρ) (w : TiltRoom C ρ y)
    (a : CoutilAt C t q y x) (l : s < t) :
    (y:ℝ) < ρ^(t-s)*T^[s] x :=
  tilt_room_line g h w (lustring_suffix a l.le) (by omega)

lemma lustring_record (g : TiltSlope C) (h : C < ρ) (p : ρ < 1)
    (w : TiltRoom C ρ y) (a : CoutilAt C t q y x) (l : s < t) : y < T^[s] x := by
  have r := (lustring_line g h w a l).trans_le
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ (g.pos.trans h).le p.le))
  exact_mod_cast r

lemma lustring_unique (g : TiltSlope C) (h : C < ρ) (p : ρ < 1)
    (w : TiltRoom C ρ y) (a : CoutilAt C t q y x) (b : CoutilAt C s k y x) : t = s := by
  rcases lt_trichotomy t s with u|u|u
  · exact False.elim ((lustring_record g h p w b u).ne a.1.symm)
  · exact u
  exact False.elim ((lustring_record g h p w a u).ne b.1.symm)

lemma lustring_half (g : TiltSlope C) (w : TiltRoom C ρ y) (a : CoutilAt C t q y x) :
    coutilR t q*(y:ℝ) ≤ 2*x := by
  linarith only [(orlon_span a g).2,mul_le_mul_of_nonneg_right w.twice (coutil_pos t q).le]

lemma lustring_pos (g : TiltSlope C) (w : TiltRoom C ρ y) (a : CoutilAt C t q y x) :
    0 < x := by
  exact_mod_cast ((coutil_pos ..).trans_le (orlon_big g a w.large))

end CollatzConjecture.Ceiling.LocalDescentLower

namespace CollatzConjecture.Ceiling.LocalDescentLower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance LocalDescentCones InverseTiltPotential InverseTiltSeed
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

noncomputable def earlySites (C ρ : ℝ) (y t q : ℕ) :=
  (coutilCell C t q y).filter (CamletStay ρ (fun _ => True) camletLog)

noncomputable def earlyOrigins (C ρ : ℝ) (y N t q : ℕ) :=
  (Icc 1 N).filter fun x => ∃ v ∈ earlySites C ρ y t q, CoutilAny ρ v x

lemma lustring_site (b : v ∈ earlySites C ρ y t q) : CoutilAt C t q y v :=
  coutil_cell.mp (mem_filter.mp b).1

lemma lustring_fee (b : TiltBalance C B H) (h : C < ρ) (w : TiltRoom C ρ y)
    (u : H ≤ t) (q : ℕ) :
    targetFee (earlySites C ρ y t q) ≤ (2*B/(y:ℝ))/((t:ℝ)+1)^4 := by
  let S := earlySites C ρ y t q
  let R := coutilR t q
  have r : 0 < R := coutil_pos ..
  have p := tilt_room_pos b.toTiltSlope w
  have d : targetFee S ≤ ∑ _v ∈ S, 2/(R*y) := by
    refine sum_le_sum ?_
    intro v l
    have e := lustring_site l
    have a := lustring_pos b.toTiltSlope w e
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact lustring_half b.toTiltSlope w e
  have f : (S.card:ℝ) ≤ B/((t:ℝ)+1)^4*R := b.localBound ρ t q y u h.le w.large
  rw [sum_const,nsmul_eq_mul] at d
  exact d.trans ((mul_le_mul_of_nonneg_right f (by positivity)).trans_eq (by field_simp))

def EarlyPrice (ρ A : ℝ) : Prop :=
  ∀ (N : ℕ) (S G : Finset ℕ), S ⊆ Icc 1 N →
    (∀ x ∈ S, ∃ y ∈ G, 0 < y ∧ CoutilAny ρ y x) →
    (S.card:ℝ) ≤ A*N*targetFee G

lemma lustring_price (b : TiltBalance C B H) (h : C < ρ) (w : TiltRoom C ρ y)
    (a : 0 < X) (d : EarlyPrice ρ X) (u : H ≤ t) (q N : ℕ) :
    ((earlyOrigins C ρ y N t q).card:ℝ) ≤
      (X*N*(2*B/(y:ℝ)))/((t:ℝ)+1)^4 := by
  have z : ((earlyOrigins C ρ y N t q).card:ℝ) ≤ X*N*targetFee (earlySites C ρ y t q) := by
    refine d _ _ _ (filter_subset ..) ?_
    intro x l
    obtain ⟨v,p,k⟩ := (mem_filter.mp l).2
    exact ⟨v,p,lustring_pos b.toTiltSlope w (lustring_site p),k⟩
  exact z.trans ((mul_le_mul_of_nonneg_left (lustring_fee b h w u q)
    (by positivity : 0 ≤ X*N)).trans_eq (by ring))

end CollatzConjecture.Ceiling.LocalDescentLower

namespace CollatzConjecture.Ceiling.LocalDescentLower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance LocalDescentCones InverseTiltPotential InverseTiltSeed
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

noncomputable def earlyLayer (C ρ : ℝ) (y N t : ℕ) :=
  (range (t+1)).biUnion fun q => earlyOrigins C ρ y N t q

noncomputable def earlyLost (C ρ : ℝ) (y N k n : ℕ) :=
  (range n).biUnion fun i => earlyLayer C ρ y N (k+i+1)

lemma lustring_layer (b : TiltBalance C B H) (h : C < ρ) (w : TiltRoom C ρ y)
    (a : 0 < X) (d : EarlyPrice ρ X) (u : H ≤ t) (N : ℕ) :
    ((earlyLayer C ρ y N t).card:ℝ) ≤
      X*N*(2*B/(y:ℝ))*(1/((t:ℝ)+1)^3) := by
  apply (Nat.cast_le (α:=ℝ) |>.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  refine (sum_le_sum (s:=range (t+1)) (fun q _ => lustring_price b h w a d u q N)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  field_simp

theorem lustring_lost (b : TiltBalance C B H) (h : C < ρ) (w : TiltRoom C ρ y)
    (a : 0 < X) (d : EarlyPrice ρ X) (u : H ≤ k) (p : 0 < k) (N n : ℕ) :
    ((earlyLost C ρ y N k n).card:ℝ) ≤ X*N*(2*B/(y:ℝ))*(1/(k:ℝ)^2) := by
  have v := b.budget
  have l := tilt_room_pos b.toTiltSlope w
  apply (Nat.cast_le (α:=ℝ) |>.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tilt_tail p n)
    (by positivity : 0 ≤ X*N*(2*B/(y:ℝ))))
  rw [tiltTail,mul_sum]
  refine sum_le_sum ?_
  intro i _
  refine (lustring_layer b h w a d (by omega : H ≤ k+i+1) N).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add_left
      (Nat.cast_le.mpr (show k+i ≤ k+i+1 by omega)) _) _)

end CollatzConjecture.Ceiling.LocalDescentLower

namespace CollatzConjecture.Ceiling.LocalDescentLower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance LocalDescentCones InverseTiltPotential InverseTiltSeed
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

noncomputable def scaleOrigins (C U₀ : ℝ) (y k n : ℕ) :=
  (range n).biUnion fun i => tiltDeck C U₀ y (k+i+1)

lemma scale_count (g : TiltSlope C) (h : C < ρ) (p : ρ < 1)
    (w : TiltRoom C ρ y) (U₀ : ℝ) (k n : ℕ) :
    ((scaleOrigins C U₀ y k n).card:ℝ) =
    ∑ i ∈ range n, ((tiltDeck C U₀ y (k+i+1)).card:ℝ) := by
  rw [← Nat.cast_sum]
  congr 1
  refine card_biUnion ?_
  intro i _ j _ e
  apply Finset.disjoint_left.mpr
  intro x a b
  obtain ⟨_,_,_,v⟩ := tilt_deck.mp a
  obtain ⟨_,_,_,z⟩ := tilt_deck.mp b
  have u := lustring_unique g h p w v z
  exact e (by omega)

lemma scale_below (g : TiltSlope C) (w : TiltRoom C ρ y)
    (v : 2*U₀*(y:ℝ) ≤ N) (a : x ∈ tiltDeck C U₀ y t) : x ∈ Icc 1 N := by
  obtain ⟨q,_,h,b⟩ := tilt_deck.mp a
  refine mem_Icc.mpr ⟨lustring_pos g w b,?_⟩
  have u := ((orlon_span b g).1.trans
    (mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg _))).trans v
  exact_mod_cast u

theorem lustring_cover (g : TiltSlope C) (h : C < ρ) (p : ρ < 1)
    (w : TiltRoom C ρ y) (v : 2*U₀*(y:ℝ) ≤ N) (r : 2^k ≤ y) (n : ℕ) :
    scaleOrigins C U₀ y k n ⊆ descentOrigins ρ N y ∪ earlyLost C ρ y N k n := by
  intro x l
  obtain ⟨i,u,m⟩ := mem_biUnion.mp l
  have z := scale_below g w v m
  by_cases a : DescentCone ρ y x
  · exact mem_union_left _ (mem_filter.mpr ⟨z,a⟩)
  obtain ⟨q,_,_,b⟩ := tilt_deck.mp m
  have f := g.pos.trans h
  obtain ⟨s,o,j,e⟩ := nainsook_loss f p b.1 (fun _ l => lustring_line g h w b l) a
  have t := lustring_suffix b o.le
  have d := r.trans (lustring_record g h p w b o).le
  have c := Nat.le_log_of_pow_le (by decide : 1 < 2) d
  have l₁ := mem_range.mp u
  let i₁ := k+i+1-s-(k+1)
  have e₁ : k+i₁+1 = k+i+1-s := by unfold i₁;omega
  refine mem_union_right _ (mem_biUnion.mpr ⟨i₁,mem_range.mpr (by unfold i₁;omega),?_⟩)
  rw [e₁]
  exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (shortcutOddCount_le ..)),
    mem_filter.mpr ⟨z,T^[s] x,mem_filter.mpr ⟨coutil_cell.mpr t,j.stop⟩,
      ρ,_,_,s,f,le_rfl,camlet_log,j⟩⟩

end CollatzConjecture.Ceiling.LocalDescentLower

namespace CollatzConjecture.Ceiling.LocalDescentLower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance LocalDescentCones InverseTiltPotential InverseTiltSeed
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

theorem lustring_account (b : TiltBalance C B H) (g : TiltMoment C α)
    (h : C < ρ) (p : ρ < 1) (w : TiltRoom C ρ y)
    (a : 0 < X) (d : EarlyPrice ρ X) (u : H ≤ k) (v : 0 < k)
    (r : 2^k ≤ y) (l : (2:ℝ)^k < U₀) (e : 2*U₀*(y:ℝ) = N) :
    tiltSeed C α y k ≤ (descentOrigins ρ N y).card/U₀ + (1+4*X)*B/(k:ℝ)^2 := by
  obtain ⟨n,j⟩ := TiltBalance.crossing b g u v l y
  rw [← scale_count g.toTiltSlope h p w] at j
  have t := (card_le_card (lustring_cover g.toTiltSlope h p w e.le r n)).trans (card_union_le ..)
  have f : ((scaleOrigins C U₀ y k n).card:ℝ) ≤
      (descentOrigins ρ N y).card + ((earlyLost C ρ y N k n).card:ℝ) := by exact_mod_cast t
  have z := f.trans (add_le_add_right (lustring_lost b h w a d u v N n) _)
  have m : 0 < U₀ := lt_trans (by positivity) l
  have y₁ := tilt_room_pos b.toTiltSlope w
  refine j.trans ((add_le_add_left (div_le_div_of_nonneg_right z m.le) _).trans_eq ?_)
  rw [← e]
  field_simp
  ring

end CollatzConjecture.Ceiling.LocalDescentLower

namespace CollatzConjecture.Ceiling.LocalDescentLower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance LocalDescentCones InverseTiltPotential InverseTiltSeed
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

lemma lustring_choose (v : 0 < δ) (H : ℕ) :
    ∃ k : ℕ, 0 < k ∧ H ≤ k ∧ 1/(2:ℝ)^k < δ ∧
      (1+4*X)*B/(k:ℝ)^2 ≤ δ/2 := by
  obtain ⟨k,w⟩ := exists_nat_gt (max (H:ℝ) (max (1/δ) ((1+4*X)*B/(δ/2))))
  obtain ⟨i,j⟩ := max_lt_iff.mp w
  obtain ⟨m,n⟩ := max_lt_iff.mp j
  have h : H < k := by exact_mod_cast i
  have p : 0 < k := by omega
  refine ⟨k,p,h.le,?_,?_⟩
  · have c := m.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=k)) :
      (k:ℝ) < 2^k)
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ v] at c
    linarith
  have e : (1:ℝ) ≤ k := by exact_mod_cast p
  have s := n.trans_le (show (k:ℝ) ≤ (k:ℝ)^2 by nlinarith)
  rw [div_lt_iff₀ (by positivity)] at s
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma descent_sub (d : DescentCone ρ y z) (N : ℕ) :
    descentOrigins ρ N z ⊆ descentOrigins ρ N y := by
  intro x l
  obtain ⟨a,p⟩ := mem_filter.mp l
  exact mem_filter.mpr ⟨a,p.trans d⟩

lemma descent_one (a : 0 < y) (l : y ≤ N) (ρ : ℝ) :
    (1:ℝ) ≤ (descentOrigins ρ N y).card := by
  have h : y ∈ descentOrigins ρ N y := mem_filter.mpr ⟨mem_Icc.mpr ⟨a,l⟩,DescentCone.refl ..⟩
  exact_mod_cast (show 1 ≤ (descentOrigins ρ N y).card from card_pos.mpr ⟨y,h⟩)

end CollatzConjecture.Ceiling.LocalDescentLower

namespace CollatzConjecture.Ceiling.LocalDescentLower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance LocalDescentCones InverseTiltPotential InverseTiltSeed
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

lemma lustring_factor (a : 0 < y) (l : y ≤ N) (d : DescentCone ρ y z)
    (w : 0 < z) (h : z ≤ 2^j*y)
    (b : (2:ℝ)^k < N/(2*(z:ℝ)) → δ/2 ≤ (descentOrigins ρ N z).card/(N/(2*(z:ℝ)))) :
    min (δ/4) (1/(2*(2:ℝ)^k))/(2:ℝ)^j * N ≤ ((descentOrigins ρ N y).card:ℝ)*y := by
  have p := a.trans_le l
  let D := min (δ/4) (1/(2*(2:ℝ)^k))
  have u : (z:ℝ) ≤ 2^j*(y:ℝ) := by exact_mod_cast h
  have f : D*N ≤ ((descentOrigins ρ N y).card:ℝ)*z := by
    rcases lt_or_ge ((2:ℝ)^k) (N/(2*(z:ℝ))) with r|r
    · have e := b r
      rw [div_div_eq_mul_div,le_div_iff₀ (by positivity)] at e
      have m := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (descent_sub d N))
      have c : D ≤ δ/4 := min_le_left ..
      linarith only [e,mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α:=ℝ) z),
        mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) N)]
    have c : D ≤ 1/(2*(2:ℝ)^k) := min_le_right ..
    refine (mul_le_mul_of_nonneg_right c (Nat.cast_nonneg _)).trans ?_
    apply le_trans _ (le_mul_of_one_le_left (Nat.cast_nonneg _) (descent_one a l ρ))
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at r
    linarith only [r]
  change D/(2:ℝ)^j*N ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact f.trans ((mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)).trans_eq (by ring))

end CollatzConjecture.Ceiling.LocalDescentLower

namespace CollatzConjecture.Ceiling.LocalDescentLower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance LocalDescentCones InverseTiltPotential InverseTiltSeed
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

/-- Every unit target, all initial samples down to N=y. -/
theorem descent_lower (s : Real.sqrt 3/2 < ρ) (p : ρ < 1) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ N y : ℕ, 0 < y → y ≤ N → ¬3 ∣ y →
      Z*N ≤ ((descentOrigins ρ N y).card:ℝ)*y := by
  obtain ⟨C,c,h⟩ := exists_between s
  have v := tilt_slope c (h.trans p)
  obtain ⟨α,g⟩ := TiltSlope.moment v
  obtain ⟨B,H,b⟩ := TiltSlope.balance v
  obtain ⟨X,a,d⟩ := coutil_cost p
  have f := TiltMoment.floor_pos g
  obtain ⟨k,u,o,t,w⟩ := lustring_choose (B:=B) (X:=X) f H
  obtain ⟨M,m⟩ := tilt_room v h
  obtain ⟨J,j⟩ := TiltMoment.seed g u t (max M (2^k))
  refine ⟨min (tiltFloor C α/4) (1/(2*(2:ℝ)^k))/(2:ℝ)^J,by positivity,?_⟩
  intro N y l r z
  obtain ⟨i,e,q,σ⟩ := j y l z
  have h₀ := m _ ((le_max_left ..).trans q)
  have f₀ := (le_max_right ..).trans q
  have s₀ := tilt_room_pos v h₀
  refine lustring_factor l r (descent_doubles (v.half.trans h) l i) s₀
    (Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0 < 2) e)) ?_
  intro a₀
  have r₀ : (2:ℝ)*(N/(2*((2^i*y:ℕ):ℝ)))*((2^i*y:ℕ):ℝ)=N := by field_simp
  have u₀ := lustring_account b g h p h₀ a d o u f₀ a₀ r₀
  linarith only [σ,w,u₀]

end CollatzConjecture.Ceiling.LocalDescentLower

namespace CollatzConjecture.Ceiling.LocalDescentLower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper TiltedBranchBalance LocalDescentCones InverseTiltPotential InverseTiltSeed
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

structure DescentPrices (ρ X Y : ℝ) : Prop where
  lower : 0 < X
  upper : 0 < Y
  price : ∀ N y : ℕ, 0 < y → y ≤ N → ¬3 ∣ y →
    X*N ≤ ((descentOrigins ρ N y).card:ℝ)*y ∧
    ((descentOrigins ρ N y).card:ℝ)*y ≤ Y*N

theorem descent_prices (s : Real.sqrt 3/2 < ρ) (p : ρ < 1) :
    ∃ X Y, DescentPrices ρ X Y := by
  obtain ⟨X,a,f⟩ := descent_lower s p
  obtain ⟨Y,b,h⟩ := nainsook_upper (tilt_slope s p).pos p
  exact ⟨X,Y,a,b,fun N y u v w => ⟨f N y u v w,h N y u⟩⟩

theorem DescentPrices.pruned (b : DescentPrices ρ X Y) (c : 0 < ρ) (p : ρ < 1)
    (u : ∀ y ∈ A, 0 < y ∧ y ≤ N ∧ ¬3 ∣ y) :
    X*N*targetFee (descentPrune ρ A) ≤ ((A.biUnion (descentOrigins ρ N)).card:ℝ) ∧
    ((A.biUnion (descentOrigins ρ N)).card:ℝ) ≤ Y*N*targetFee (descentPrune ρ A) := by
  apply nainsook_priced c p
  · intro y l
    obtain ⟨f,h,v⟩ := u y l
    exact (div_le_iff₀ (by positivity)).mpr (b.price N y f h v).1
  intro y l
  obtain ⟨f,h,v⟩ := u y l
  exact (le_div_iff₀ (by positivity)).mpr (b.price N y f h v).2

theorem DescentPrices.packing (b : DescentPrices ρ X Y) (c : 0 < ρ) (p : ρ < 1)
    (A : Finset ℕ) (u : ∀ y ∈ A, 0 < y ∧ ¬3 ∣ y) :
    X*targetFee (descentPrune ρ A) ≤ 1 := by
  let L := A.sup id + 1
  have t : 0 < L := Nat.succ_pos _
  have f : ∀ y ∈ A, 0 < y ∧ y ≤ L ∧ ¬3 ∣ y := fun y l =>
    ⟨(u y l).1, (show y ≤ A.sup id from le_sup (f:=id) l).trans (Nat.le_succ _),(u y l).2⟩
  have v := (b.pruned c p f).1
  have z : A.biUnion (descentOrigins ρ L) ⊆ Icc 1 L := by
    intro x h
    obtain ⟨_,_,a⟩ := mem_biUnion.mp h
    exact (mem_filter.mp a).1
  have a : ((A.biUnion (descentOrigins ρ L)).card:ℝ) ≤ L := by
    exact_mod_cast (card_le_card z).trans_eq (by rw [Nat.card_Icc,Nat.add_sub_cancel])
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<L by positivity)
  rw [mul_right_comm,one_mul]
  exact v.trans a

end CollatzConjecture.Ceiling.LocalDescentLower
