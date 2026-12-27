import Collatz.Community.Ledger.StopAtomBounds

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
# All finite moments at the reciprocal scale for true stop atoms

Take k_R(y) to be the unnormalised positive stop law of StopAtomBounds.
Write lambda for its total mass scale. For every p>=0, R>=4, finite A,

  R^p sum_{y in A} k_R(y)^(p+1) <= C_p,                         plume_moment
  R^p (sum_{y in A} k_R(y))^(p+1) <= C_p |A|^p.                 plume_subset

For A=[0,R] the first left side, with R+1 in the prefactor, eventually
exceeds any fixed c < 2^p lambda^(p+1) (plume_lower).

Use q as a free parameter. If R<2^(2000q), replay from a high octave
as in StopAtomBounds. If R is larger, put h=floor(log_2 R) and take
one octave starting at 2^(h+4q+1) instead. First entry at or below R
now takes <=350q shortcuts outside an exponentially small fraction by
the parity moment of OrdinarySurvivalLimit. Use RareOctaveFlux on this
entry event. Stopping above R costs exponentially little in q.

In both ranges the same O(q^2/R) peak plus O_a(q^-a) once per SET is
valid. The total mass where R k_R(y) > C q^2 is O_a(q^-a). Apply this
with exponent 2p+2 to the increments of the capped moment and telescope.
Here the constants need not be effective. No return bound after a stop.

Thanks to Eric Hou, Matthew Hart, Sven Ullrich, Lech Mazur, jtsonis
and the community contributors to the first-entry and density estimates.
-/

namespace CollatzConjecture.Ceiling.StopAtomMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds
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

open MovingLanding (entry immediate entry_above entry_le)
variable {h : ℕ}

def plumeN (h q : ℕ) := 2^(h+4*q+1)

lemma plume_width (_u : 1 ≤ q) (_e : 2^h ≤ R) (b : R < 2^(h+1)) :
    0 < plumeN h q ∧ 16^q ≤ plumeN h q ∧
    2^q*(R+1) ≤ plumeN h q ∧ R < plumeN h q ∧
    2*plumeN h q = 2^(h+4*q+2) := by
  have t : 16^q = 2^(4*q) := by rw [pow_mul];rfl
  have g : 2^q*(R+1) ≤ plumeN h q := by
    refine (Nat.mul_le_mul_left _ b).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold plumeN at *
  rw [t]
  refine ⟨by positivity,Nat.pow_le_pow_right (by decide) (by omega),g,
    b.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  rw [mul_comm,← pow_succ]

def PlumeLate (R q x : ℕ) := R < T^[350*q] x

lemma plume_late (u : 1 ≤ q) (l : 2000*q ≤ h) (e : 2^h ≤ R) (b : R < 2^(h+1)) :
    (((Ico (plumeN h q) (2*plumeN h q)).filter (PlumeLate R q)).card:ℝ) /
       plumeN h q ≤ 2*((175:ℝ)/176)^q := by
  obtain ⟨a,_,_,_,w⟩ := plume_width u e b
  let S := (Ico (plumeN h q) (2*plumeN h q)).filter (PlumeLate R q)
  let n := 2^(h+4*q+2-350*q)
  have f : 2^(350*q)*n = 2*plumeN h q := by
    unfold n
    rw [← pow_add,w,show 350*q+(h+4*q+2-350*q)=h+4*q+2 by omega]
  have z (x : ℕ) (g : x ∈ S) : x < 2*plumeN h q := (mem_Ico.mp (mem_filter.mp g).1).2
  have i : S ⊆ range (2^(350*q)*n) := fun x g => mem_range.mpr ((z x g).trans_eq f.symm)
  have j := gulf_rare i (m:=q) (by
    intro x g
    by_contra! h'
    have v := gulf_drop ((z x g).trans_eq w) (by omega : 350*q ≤ h+4*q+2)
      (by omega : h+4*q+2+1 ≤ h+71*q) h'
    exact (show R < T^[350*q] x from (mem_filter.mp g).2).not_ge (v.le.trans e))
  have p : (2:ℝ)^(350*q)*n = 2*plumeN h q := by exact_mod_cast f
  rw [p] at j
  rw [div_le_iff₀ (by positivity),show ((175:ℝ)/176)=(176/175:ℝ)⁻¹ by norm_num,
    inv_pow,mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact j

end CollatzConjecture.Ceiling.StopAtomMoments

namespace CollatzConjecture.Ceiling.StopAtomMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds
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

open MovingLanding (entry immediate entry_above entry_le)

lemma plume_hit (l : K ≤ R) (u : K ≤ entry R x)
    (b : ¬PlumeLate R q x) :
    ∃ i ≤ 350*q, T^[i] x = entry R x ∧ ∀ j ≤ i, K ≤ T^[j] x := by
  have g : T^[350*q] x ≤ R := le_of_not_gt b
  have h : ∃ t, T^[t] x ≤ R := ⟨_,g⟩
  have v : T^[Nat.find h] x = entry R x := by
    rw [entry,dite_eq_left h]
  refine ⟨Nat.find h,Nat.find_min' h g,v,?_⟩
  intro j a
  rcases a.eq_or_lt with r|r
  · rwa [r,v]
  exact l.trans (le_of_not_ge (Nat.find_min h r))

lemma plume_cell (q N : ℕ) (l : K ≤ R) (e : K ≤ y) :
    (((Ico N (2*N)).filter fun x =>
      entry R x = y ∧ ¬PlumeLate R q x).card:ℝ) ≤
      ((visitPairs (Ico N (2*N)) K (350*q) y).card:ℝ) := by
  let A := (Ico N (2*N)).filter fun x => entry R x = y ∧ ¬PlumeLate R q x
  have b : A ⊆ (visitPairs (Ico N (2*N)) K (350*q) y).image Prod.fst := by
    intro x h
    obtain ⟨i,a,r⟩ := mem_filter.mp h
    obtain ⟨n,p,g,j⟩ := plume_hit l (e.trans a.ge) r
    exact mem_image.mpr ⟨(x,n),in_visitPairs.mpr ⟨i,p,g.trans a,j⟩,rfl⟩
  exact Nat.cast_le.mpr ((card_le_card b).trans card_image_le)

end CollatzConjecture.Ceiling.StopAtomMoments

namespace CollatzConjecture.Ceiling.StopAtomMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds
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
open MovingLanding (entry immediate entry_above entry_le)
lemma plume_count (q N : ℕ) (l : K ≤ R) (s : ∀ y ∈ S, K ≤ y) :
    (∑ x ∈ Ico N (2*N), flag (entry R x ∈ S)) ≤
      (((Ico N (2*N)).filter (PlumeLate R q)).card:ℝ) +
      ∑ y ∈ S, ((visitPairs (Ico N (2*N)) K (350*q) y).card:ℝ) := by
  let f := entry R
  let A := (Ico N (2*N)).filter fun x => ¬PlumeLate R q x
  have b : ((Ico N (2*N)).filter fun x => f x ∈ S) ⊆
      (Ico N (2*N)).filter (PlumeLate R q) ∪ A.filter (fun x => f x ∈ S) := by
    intro x h
    obtain ⟨a,t₀⟩ := mem_filter.mp h
    by_cases g : PlumeLate R q x
    · exact mem_union_left _ (mem_filter.mpr ⟨a,g⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨a,g⟩,t₀⟩)
  have m (x : ℕ) : flag (entry R x ∈ S) = (if f x ∈ S then (1:ℝ) else 0) := by
    change flag (f x ∈ S) = _
    by_cases v : f x ∈ S <;> simp [flag,v]
  simp only [m,sum_boole]
  refine le_trans (Nat.cast_le.mpr ((card_le_card b).trans (card_union_le ..))) ?_
  rw [Nat.cast_add,← sum_card_fiberwise_eq_card_filter, Nat.cast_sum]
  refine add_le_add le_rfl (sum_le_sum fun y h => ?_)
  rw [show A.filter (fun x => f x = y) =
      (Ico N (2*N)).filter fun x => f x = y ∧ ¬PlumeLate R q x by
        ext x; simp only [A,mem_filter]; exact and_assoc.trans (and_congr_right (fun _ => and_comm))]
  exact plume_cell q N l (s y h)

end CollatzConjecture.Ceiling.StopAtomMoments

namespace CollatzConjecture.Ceiling.StopAtomMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds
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

open MovingLanding (entry immediate entry_above entry_le)

lemma plume_rule (R : ℕ) (Q : ℕ → Prop) : AboveRule (R+1) (fun x => Q (entry R x)) := by
  intro x v
  change Q (entry R (T x)) ↔ Q (entry R x)
  rw [entry_above v]

lemma plume_mass (S : Finset ℕ) (d : Tendsto (positiveStartsFraction
    (fun x => entry R x ∈ S)) atTop (𝓝 ρ)) :
    (∑ y ∈ S, deltaAtom (delta_region R) y) ≤
      scale*ρ + deltaMass delta_gate (fun y => flag (R < y)) := by
  rw [← atlas_atoms]
  have b := atlas_high (le_refl R) (fun y => y ∈ S)
  have e := plume_rule R (fun y => y ∈ S)
  refine (sub_le_iff_le_add'.mp b).trans (add_le_add (atlas_low le_rfl e d ?_) le_rfl)
  intro y i w
  rw [delta_fix (delta_region R) (Or.inl i)] at w
  rwa [immediate i]

lemma plume_tail :
    ∃ B : ℝ, 0 < B ∧ ∀ q R : ℕ, 1 ≤ q → 2^(2000*q) ≤ R →
      deltaMass delta_gate (fun y => flag (R < y)) ≤ B/2^(23*q) := by
  obtain ⟨B,h,v⟩ := atlas_tail
  refine ⟨B,h,fun q R l p =>
    le_trans (delta_mono delta_gate (fun _ => (flag_bounds _).1) ?_
      (fun _ => (flag_bounds _).2)) (v q l)⟩
  intro y
  by_cases a : R < y
  · rw [flag_yes a,flag_yes (by omega : 2^(2000*q)-1 < y)]
  rw [flag_no a]
  exact (flag_bounds _).1

end CollatzConjecture.Ceiling.StopAtomMoments

namespace CollatzConjecture.Ceiling.StopAtomMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds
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
open MovingLanding (entry immediate entry_above entry_le)
lemma plume_octave (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ R N : ℕ, 2^(2000*q) ≤ R → 16^q ≤ N → 2^q*(R+1) ≤ N →
    ∀ A : Finset ℕ,
    2*(∑ y ∈ A, deltaAtom (delta_region R) y) ≤
      (∑ x ∈ Ico (N) (2*N),
        flag (entry R x ∈ A))/(N:ℝ) + B/(q:ℝ)^a := by
  obtain ⟨D,B,_,b,f⟩ := headland_octave u
  obtain ⟨U,p,g⟩ := plume_tail
  obtain ⟨C,c,d⟩ := gulf_exp a 1 (by decide)
  refine ⟨B+2*U*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop 1] with q r l
  intro R N h u₁ u₂ A
  have e := plume_rule R (fun y => y ∈ A)
  obtain ⟨ρ,m⟩ := AboveRule.limit e
  have z := (plume_mass A m).trans (add_le_add le_rfl (g q R l h))
  have t : 0 ≤ ρ := ge_of_tendsto' m fun i => by
    unfold positiveStartsFraction
    positivity
  let Q := fun x => entry R x ∈ A
  have v := (f q _ _ r u₁ u₂ (fun x => flag (Q x)) (fun _ => (flag_bounds _).1)
    (delta_flag Q) (skerry_stable (P:=Q) e) _ t (skerry_mean (P:=Q) m)).1
  unfold Q at v
  have w := mul_le_mul_of_nonneg_left ((gulf_one l (23*q)).trans
    (d q (23*q) l (by omega))) p.le
  rw [add_div,mul_assoc (2:ℝ),mul_div_assoc (2:ℝ)]
  rw [← mul_div_assoc,← mul_div_assoc,mul_one] at w
  linarith only [v,w,z]

end CollatzConjecture.Ceiling.StopAtomMoments

namespace CollatzConjecture.Ceiling.StopAtomMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds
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

open MovingLanding (entry immediate entry_above entry_le)

noncomputable def plumeUnit : ℝ := 14*2000000^2

lemma plume_unit : 0 < plumeUnit := by unfold plumeUnit;positivity

lemma plume_near (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ R K : ℕ, 2^(2000*q) ≤ R → 2 ≤ K → K ≤ R →
    ∀ A : Finset ℕ, (∀ y ∈ A, K ≤ y) →
    (∑ y ∈ A, deltaAtom (delta_region R) y) ≤
      A.card*(plumeUnit*(q:ℝ)^2/K) + B/(q:ℝ)^a := by
  obtain ⟨B,h,v⟩ := plume_octave a u
  obtain ⟨C,c,d⟩ := headland_exp a (by norm_num : (0:ℝ) ≤ 175/176) (by norm_num)
  refine ⟨B+2*C,by positivity,?_⟩
  filter_upwards [v,eventually_ge_atTop 1] with q r l
  intro R K e k p A s
  let j := Nat.log 2 R
  let N := plumeN j q
  have g : 2000*q ≤ j := by
    have := Nat.log_mono_right (b:=2) e
    rwa [Nat.log_pow (by decide : 1 < 2)] at this
  have b : 2^j ≤ R := Nat.pow_log_le_self _ (lt_of_lt_of_le (by positivity) e).ne'
  have w : R < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨p₀,t₁,t₂,t₃,_⟩ := plume_width l b w
  have m := r R N e t₁ t₂ A
  have t := (plume_late l g b w).trans (mul_le_mul_of_nonneg_left (d q l) (by norm_num))
  have a₀ := div_le_div_of_nonneg_right (plume_count q N p s) (Nat.cast_nonneg (α:=ℝ) N)
  rw [add_div] at a₀
  let V := fun y => ((visitPairs (Ico N (2*N)) K (350*q) y).card:ℝ)
  have f : (∑ y ∈ A, V y)/N ≤ A.card*(plumeUnit*(q:ℝ)^2/K) := by
    rw [sum_div]
    refine le_trans (sum_le_sum (g:=fun _ => plumeUnit*(q:ℝ)^2/K) (fun y _ => ?_)) ?_
    · have h₀ : 0 < N := p₀
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have j₀ : K ≤ 2*N := by change R < N at t₃;omega
      have q₀ : (350:ℝ)*q+1 ≤ 2000000*q := by
        exact_mod_cast (show 350*q+1 ≤ 2000000*q by omega)
      have v₀ := visitPairs_peak Subset.rfl k j₀ (350*q) y
      push_cast at v₀
      unfold V plumeUnit
      refine v₀.trans ?_
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) q₀ 2) (by norm_num : (0:ℝ) ≤ 14))
        (Nat.cast_nonneg N)) ?_
      exact le_of_eq (by ring)
    rw [sum_const,nsmul_eq_mul]
  have z : 0 ≤ ∑ y ∈ A, deltaAtom (delta_region R) y := sum_nonneg fun _ _ => delta_atom_nn ..
  rw [add_div,mul_div_assoc (2:ℝ)]
  unfold V at f
  change _ ≤ (2:ℝ)*(C/(q:ℝ)^a) at t
  unfold N at *
  linarith only [m,t,a₀,f,z]

end CollatzConjecture.Ceiling.StopAtomMoments

namespace CollatzConjecture.Ceiling.StopAtomMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds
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

lemma plume_far (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ R K : ℕ, R < 2^(2000*q) → 2 ≤ K → K ≤ R →
    ∀ A : Finset ℕ, (∀ y ∈ A, K ≤ y) →
    (∑ y ∈ A, deltaAtom (delta_region R) y) ≤
      A.card*(plumeUnit*(q:ℝ)^2/K) + B/(q:ℝ)^a := by
  obtain ⟨B,h,v⟩ := atlas_dominate a u
  refine ⟨B,h,?_⟩
  filter_upwards [v,eventually_ge_atTop 1] with q r l
  intro R K e k p A s
  refine le_trans (r R K e p A s) (add_le_add ?_ le_rfl)
  have f (y : ℕ) (_ : y ∈ A) : atlasOccupation q K y ≤ plumeUnit*(q:ℝ)^2/K := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact atlas_peak l k (p.trans_lt e) y
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum f

lemma plume_all (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ R K : ℕ, 2 ≤ K → K ≤ R →
    ∀ A : Finset ℕ, (∀ y ∈ A, K ≤ y) →
    (∑ y ∈ A, deltaAtom (delta_region R) y) ≤
      A.card*(plumeUnit*(q:ℝ)^2/K) + B/(q:ℝ)^a := by
  obtain ⟨B,h,v⟩ := plume_far a u
  obtain ⟨C,c,d⟩ := plume_near a u
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [v,d] with q r f
  intro R K k p A s
  rw [add_div]
  rcases lt_or_ge R (2^(2000*q)) with e|e
  · exact (r R K e k p A s).trans (add_le_add le_rfl (le_add_of_nonneg_right (by positivity)))
  exact (f R K e k p A s).trans (add_le_add le_rfl (le_add_of_nonneg_left (by positivity)))

end CollatzConjecture.Ceiling.StopAtomMoments

namespace CollatzConjecture.Ceiling.StopAtomMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds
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

noncomputable def plumeMass (R y : ℕ) := deltaAtom (delta_region R) y
noncomputable def plumeCut (q : ℕ) := 6*plumeUnit*(q:ℝ)^2

lemma plume_nn (R y : ℕ) : 0 ≤ plumeMass R y := delta_atom_nn ..

lemma plume_total (R : ℕ) (S : Finset ℕ) : (∑ y ∈ S, plumeMass R y) ≤ scale := by
  rw [← delta_point_total (delta_region R)]
  exact (delta_point_sum _).sum_le_tsum S (fun _ _ => delta_atom_nn ..)

lemma plume_large (p : 4 ≤ R) (u : plumeCut q < R*plumeMass R y) :
    R/2 ≤ y ∧
    2*(plumeUnit*(q:ℝ)^2/((R/2:ℕ):ℝ)) ≤ plumeMass R y := by
  have v := plume_unit
  unfold plumeCut at u
  have z : 0 ≤ 6*plumeUnit*(q:ℝ)^2 := by positivity
  have g : R/2 ≤ y := by
    by_contra! h
    unfold plumeMass at u
    rw [lagoon_off (by omega : 2*y ≤ R),mul_zero] at u
    exact u.not_ge z
  have t := mul_le_mul_of_nonneg_right
    (show (R:ℝ) ≤ 3*((R/2:ℕ):ℝ) by exact_mod_cast (show R ≤ 3*(R/2) by omega))
    (plume_nn R y)
  have f : 0 < R/2 := by omega
  refine ⟨g,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [t,u]

/-- At scale q, the mass on labels whose relative weight exceeds
    a constant times q^2 is O(q^-a), independently of R. -/
theorem plume_tail_bound (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ R : ℕ, 4 ≤ R →
    ∀ A : Finset ℕ,
    (∑ y ∈ A.filter (fun y => plumeCut q < R*plumeMass R y), plumeMass R y)
       ≤ B/(q:ℝ)^a := by
  obtain ⟨B,h,v⟩ := plume_all a u
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [v] with q r
  intro R p A
  let S := A.filter fun y => plumeCut q < R*plumeMass R y
  have e := r R (R/2) (by omega) (by omega) S
    (fun _ i => (plume_large p (mem_filter.mp i).2).1)
  have d := sum_le_sum (s:=S) fun _ i => (plume_large p (mem_filter.mp i).2).2
  rw [sum_const,nsmul_eq_mul] at d
  rw [mul_div_assoc]
  change (∑ y ∈ S, plumeMass R y) ≤ _
  unfold plumeMass at d ⊢
  linarith only [e,d]

end CollatzConjecture.Ceiling.StopAtomMoments

namespace CollatzConjecture.Ceiling.StopAtomMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds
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

lemma plume_cut_nn (n : ℕ) : 0 ≤ plumeCut n := by
  have := plume_unit
  unfold plumeCut
  positivity

lemma plume_cut_ge (q : ℕ) : (q:ℝ) ≤ plumeCut q := by
  have e : (q:ℝ) ≤ (q:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) q
  exact e.trans (le_mul_of_one_le_left (sq_nonneg _)
    (show (1:ℝ) ≤ 6*plumeUnit by unfold plumeUnit;norm_num))

noncomputable def plumeLayer (R q p : ℕ) (A : Finset ℕ) :=
  ∑ y ∈ A, plumeMass R y * min ((R:ℝ)*plumeMass R y) (plumeCut q)^p

lemma plume_layer_le (R q p : ℕ) (A : Finset ℕ) :
    plumeLayer R q p A ≤ scale * plumeCut q ^ p := by
  refine le_trans (b:=(∑ y ∈ A, plumeMass R y) * plumeCut q ^ p) ?_
    (mul_le_mul_of_nonneg_right (plume_total R A) (pow_nonneg (plume_cut_nn _) _))
  rw [sum_mul]
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (plume_nn R y)
  exact pow_le_pow_left₀ (le_min (mul_nonneg (Nat.cast_nonneg _) (plume_nn ..))
    (plume_cut_nn _)) (min_le_right ..) p

lemma plume_increment (R q p : ℕ) (A : Finset ℕ) :
    plumeLayer R (q+1) p A - plumeLayer R q p A ≤
    (∑ y ∈ A.filter (fun y => plumeCut q < R*plumeMass R y), plumeMass R y)
      * plumeCut (q+1)^p := by
  rw [plumeLayer,plumeLayer,← sum_sub_distrib,sum_mul,sum_filter]
  refine sum_le_sum fun y _ => ?_
  have h := plume_nn R y
  have t := mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) h
  split
  · exact (sub_le_self _ (mul_nonneg h (pow_nonneg (le_min t (plume_cut_nn _)) _))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_min t (plume_cut_nn _))
        (min_le_right ..) p) h)
  rename_i e
  rw [sub_nonpos,min_eq_left (le_of_not_gt e)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_min t (plume_cut_nn _))
    (min_le_left ..) p) h

end CollatzConjecture.Ceiling.StopAtomMoments

namespace CollatzConjecture.Ceiling.StopAtomMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds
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

lemma plume_next (l : 1 ≤ q) (p : ℕ) :
    plumeCut (q+1)^p ≤ (24*plumeUnit)^p*(q:ℝ)^(2*p) := by
  rw [pow_mul,← mul_pow]
  refine pow_le_pow_left₀ (plume_cut_nn _) ?_ p
  have t := plume_unit
  have v := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (q+1))
    (show (↑(q+1):ℝ) ≤ 2*q by exact_mod_cast (show q+1 ≤ 2*q by omega)) 2
  exact (mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ 6*plumeUnit by positivity)).trans_eq (by ring)

lemma plume_recip (l : 1 ≤ q) :
    (1:ℝ)/(q:ℝ)^2 ≤ 2*((1:ℝ)/q - 1/(↑(q+1):ℝ)) := by
  have t : (1:ℝ) ≤ q := by exact_mod_cast l
  push_cast
  field_simp
  linarith

lemma plume_price (c : 0 < B) (l : 1 ≤ q) (p : ℕ) :
    B/(q:ℝ)^(2*p+2)*plumeCut (q+1)^p ≤
    2*B*(24*plumeUnit)^p*((1:ℝ)/q-1/(↑(q+1):ℝ)) := by
  have t := plume_unit
  refine (mul_le_mul_of_nonneg_left (plume_next l p) (by positivity :
    0 ≤ B/(q:ℝ)^(2*p+2))).trans ?_
  have e : B/(q:ℝ)^(2*p+2)*((24*plumeUnit)^p*(q:ℝ)^(2*p)) =
      (B*(24*plumeUnit)^p)*(1/(q:ℝ)^2) := by
    rw [pow_add]
    field_simp
  rw [e]
  exact (mul_le_mul_of_nonneg_left (plume_recip l) (show (0:ℝ) ≤ B*(24*plumeUnit)^p by
    positivity)).trans_eq (by ring)

end CollatzConjecture.Ceiling.StopAtomMoments

namespace CollatzConjecture.Ceiling.StopAtomMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds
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

lemma plume_bound (p : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∃ D : ℕ, ∀ q : ℕ, D ≤ q →
    ∀ R : ℕ, 4 ≤ R → ∀ A : Finset ℕ, plumeLayer R q p A ≤ B := by
  obtain ⟨B,h,v⟩ := plume_tail_bound (2*p+2) (by omega)
  obtain ⟨D,s⟩ := eventually_atTop.1 (v.and (eventually_ge_atTop 1))
  let C := 2*B*(24*plumeUnit)^p
  have t := plume_unit
  have g : 0 < C := by unfold C;positivity
  have u := plume_cut_nn D
  have l := (s D le_rfl).2
  have e := scale_pos
  refine ⟨scale * plumeCut D ^ p+C*(1/D),by positivity,D,?_⟩
  intro q i R r A
  have b : plumeLayer R q p A + C*(1/q) ≤ scale * plumeCut D ^ p+C*(1/D) := by
    induction q, i using Nat.le_induction with
    | base => exact add_le_add (plume_layer_le ..) le_rfl
    | succ q i ih =>
      obtain ⟨d,k⟩ := s q i
      have z := (plume_increment R q p A).trans
        ((mul_le_mul_of_nonneg_right (d R r A) (pow_nonneg (plume_cut_nn _) _)).trans
            (plume_price h k p))
      change plumeLayer R (q+1) p A-plumeLayer R q p A ≤ C*((1:ℝ)/q-1/(↑(q+1):ℝ)) at z
      linarith only [z,ih]
  exact (le_add_of_nonneg_right (by positivity)).trans b

end CollatzConjecture.Ceiling.StopAtomMoments

namespace CollatzConjecture.Ceiling.StopAtomMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds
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

/-- All fixed collision moments of the enlarged stop law are bounded
    at the natural scale, uniformly in R and in the finite set. -/
theorem plume_moment (p : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℕ, 4 ≤ R → ∀ A : Finset ℕ,
      (R:ℝ)^p*(∑ y ∈ A, deltaAtom (delta_region R) y^(p+1)) ≤ B := by
  obtain ⟨B,h,D,v⟩ := plume_bound p
  refine ⟨B,h,?_⟩
  intro R r A
  obtain ⟨n,t⟩ := exists_nat_gt ((R:ℝ)*scale)
  let q := max D n
  have g : (R:ℝ)*scale ≤ plumeCut q :=
    t.le.trans ((Nat.cast_le.mpr (le_max_right D n)).trans (plume_cut_ge q))
  refine le_trans (le_of_eq ?_) (v q (le_max_left ..) R r A)
  rw [mul_sum,plumeLayer]
  refine sum_congr rfl fun y _ => ?_
  have e : plumeMass R y ≤ scale := by simpa using plume_total R {y}
  rw [min_eq_left ((mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) R)).trans g),
      mul_pow,pow_succ]
  unfold plumeMass
  ring

theorem plume_square :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℕ, 4 ≤ R → ∀ A : Finset ℕ,
      (R:ℝ)*(∑ y ∈ A, deltaAtom (delta_region R) y^2) ≤ B := by
  simpa only [pow_one] using plume_moment 1

end CollatzConjecture.Ceiling.StopAtomMoments

namespace CollatzConjecture.Ceiling.StopAtomMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds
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

lemma plume_jensen (A : Finset ℕ) (p : ℕ) (t : ∀ i, 0 ≤ f i) :
    (∑ i ∈ A, f i)^(p+1) ≤ (A.card:ℝ)^p*(∑ i ∈ A, f i^(p+1)) := by
  rcases A.eq_empty_or_nonempty with h|h
  · simp [h]
  have z : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr h
  have v := (convexOn_pow (𝕜:=ℝ) (p+1)).map_sum_le
    (t:=A) (w:=fun _ => (A.card:ℝ)⁻¹) (p:=f)
    (fun _ _ => by positivity) (by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ z.ne'])
    (fun i _ => t i)
  simp only [smul_eq_mul,inv_mul_eq_div,← sum_div,div_pow,pow_succ (A.card:ℝ)] at v
  rw [← div_div, div_le_div_iff_of_pos_right z, div_le_iff₀ (by positivity),mul_comm] at v
  exact v

/-- An arbitrary selected list of stops, with its original mass.
    There is no lower bound on the size of the list. -/
theorem plume_subset (p : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℕ, 4 ≤ R → ∀ A : Finset ℕ,
      (R:ℝ)^p*(∑ y ∈ A, deltaAtom (delta_region R) y)^(p+1) ≤ B*(A.card:ℝ)^p := by
  obtain ⟨B,h,v⟩ := plume_moment p
  refine ⟨B,h,?_⟩
  intro R r A
  refine (mul_le_mul_of_nonneg_left (plume_jensen A p (delta_atom_nn (delta_region R)))
    (pow_nonneg (Nat.cast_nonneg _) p)).trans ?_
  rw [mul_left_comm,mul_comm B]
  exact mul_le_mul_of_nonneg_left (v R r A) (by positivity)

end CollatzConjecture.Ceiling.StopAtomMoments

namespace CollatzConjecture.Ceiling.StopAtomMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds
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

lemma plume_half (R p : ℕ) :
    (2:ℝ)^p*(∑ y ∈ range (R+1), deltaAtom (delta_region R) y)^(p+1) ≤
      ((R:ℝ)+1)^p*(∑ y ∈ range (R+1), deltaAtom (delta_region R) y^(p+1)) := by
  let I := Ico (R/2+1) (R+1)
  have s : I ⊆ range (R+1) := fun _ h => mem_range.mpr (mem_Ico.mp h).2
  have b : (∑ y ∈ I, deltaAtom (delta_region R) y) =
      ∑ y ∈ range (R+1), deltaAtom (delta_region R) y := by
    refine sum_subset s ?_
    intro y h u
    simp only [I,mem_range,mem_Ico] at h u
    exact lagoon_off (by omega)
  have v := plume_jensen I p (delta_atom_nn (delta_region R))
  rw [b] at v
  have j : 2*(I.card:ℝ) ≤ R+1 := by
    exact_mod_cast (show 2*I.card ≤ R+1 by unfold I;rw [Nat.card_Ico];omega)
  refine (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (2:ℝ)^p)).trans ?_
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) j p)
    (sum_le_sum_of_subset_of_nonneg s fun i _ _ => pow_nonneg (delta_atom_nn _ i) _)
    (sum_nonneg fun i _ => pow_nonneg (delta_atom_nn _ i) _) (by positivity)

/-- Matching power for every moment. -/
theorem plume_lower (p : ℕ) (u : C < 2^p*scale^(p+1)) :
    ∀ᶠ R : ℕ in atTop, C ≤
      ((R:ℝ)+1)^p*(∑ y ∈ range (R+1), deltaAtom (delta_region R) y^(p+1)) := by
  filter_upwards [((atlas_window.pow (p+1)).const_mul (2^p)).eventually
    (lt_mem_nhds u)] with R h
  exact h.le.trans (plume_half R p)

end CollatzConjecture.Ceiling.StopAtomMoments
