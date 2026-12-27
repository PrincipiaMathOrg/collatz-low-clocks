import Collatz.Community.Ledger.StopAtomMoments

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
# Binary residues and trits of true first stops

Write rippleStop R P for the weight under the true stop law of
PositiveStopLaw. Its mass is scale = log(4/3)/2. No return assumption.

* ripple_shift. Uniformly for R >= 2^(2000q), 3^(350q) dividing s,
  2^(400q)*s <= R, the weight of P(y+s) differs from that of P(y)
  by O_a(q^-a) for every fixed positive integer a, for every test P.
* ripple_mix. For 2^(1100q)*M <= R and M>0 coprime to 3, replace y mod M
  by an independent uniform residue in any joint event with y mod 3^(350q)
  at the same accuracy. One may take M a large power of two.

Use the signed estimate RareOctaveFlux on entry into [0,R]. On a
fixed first date d<=350q shift x by 2^d*(s/3^o), where o is its odd
count. Every previous value increases weakly, the entry shifts by s,
and the map is injective while the landing still fits. Count the last
s sites by the first date and the source residue. Also pay for the top
of each interval, the change in reciprocal weight, late paths, and
the true stops above R. Average the translation over M shifts.

The estimate concerns the indication of an event on all those digits
at once. It does not give a relative bound for individual rare words
or a survival estimate through a whole descent.
Thanks to Eric Hou, Matthew Hart, Sven Ullrich, Lech Mazur, jtsonis
and the community contributors to the first-entry and density estimates.
-/

namespace CollatzConjecture.Ceiling.StopResidueMixing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux EndpointVariation SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds StopAtomMoments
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

noncomputable def rippleDate (R x : ℕ) :=
  if h : ∃ t, T^[t] x ≤ R then Nat.find h else 0

def RippleFirst (R x d : ℕ) :=
  T^[d] x ≤ R ∧ ∀ i < d, R < T^[i] x

lemma ripple_first (e : RippleFirst R x d) :
    rippleDate R x = d ∧ entry R x = T^[d] x := by
  have a : ∃ t, T^[t] x ≤ R := ⟨_,e.1⟩
  have h : Nat.find a = d :=
    (Nat.find_eq_iff a).mpr ⟨e.1,fun i l => (e.2 i l).not_ge⟩
  simp only [rippleDate,entry,dite_eq_left a,h,and_self]

lemma ripple_hit (e : T^[D] x ≤ R) :
    RippleFirst R x (rippleDate R x) ∧ rippleDate R x ≤ D ∧
    entry R x = T^[rippleDate R x] x := by
  have a : ∃ t, T^[t] x ≤ R := ⟨_,e⟩
  simp only [rippleDate,entry,dite_eq_left a]
  exact ⟨⟨Nat.find_spec a,fun _ l => lt_of_not_ge (Nat.find_min a l)⟩,Nat.find_min' a e,trivial⟩

lemma ripple_affine (i x t : ℕ) :
    T^[i] (x+2^i*t) = T^[i] x + 3^shortcutOddCount i x*t :=
  shortcutIterate_add_two_pow_mul .. 

lemma ripple_strict (l : x%2^i = y%2^i) (e : T^[i] x = T^[i] y) : x=y := by
  have g (a : ℕ) :
      T^[i] a = T^[i] (a%2^i) + 3^shortcutOddCount i (a%2^i)*(a/2^i) := by
    rw [← ripple_affine,Nat.mod_add_div]
  rw [g x,g y,l] at e
  have w := Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel e)
  exact (Nat.mod_add_div x (2^i)).symm.trans (by rw [l,w,Nat.mod_add_div])

end CollatzConjecture.Ceiling.StopResidueMixing

namespace CollatzConjecture.Ceiling.StopResidueMixing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux EndpointVariation SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds StopAtomMoments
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

noncomputable def rippleLift (R s x : ℕ) :=
  x + 2^rippleDate R x * (s / 3^shortcutOddCount (rippleDate R x) x)

def RippleGood (D R s x : ℕ) := T^[D] x ≤ R ∧ entry R x + s ≤ R

lemma ripple_lift (a : 3^D ∣ s) (h : RippleGood D R s x) :
    x ≤ rippleLift R s x ∧ rippleLift R s x ≤ x + 2^D*s ∧
    rippleDate R (rippleLift R s x) = rippleDate R x ∧
    entry R (rippleLift R s x) = entry R x + s := by
  obtain ⟨g,b,e⟩ := ripple_hit h.1
  let d := rippleDate R x
  let u := s / 3^shortcutOddCount d x
  have v : T^[d] (x + 2^d*u) = entry R x + s := by
    rw [ripple_affine,e,Nat.mul_div_cancel' (dvd_trans
      (pow_dvd_pow 3 ((shortcutOddCount_le d x).trans b)) a)]
  have l : RippleFirst R (x + 2^d*u) d := by
    refine ⟨v.trans_le h.2,?_⟩
    intro i p
    have m : 2^d*u = 2^i*(2^(d-i)*u) := by
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le p.le]
    rw [m,ripple_affine]
    exact (g.2 i p).trans_le (Nat.le_add_right ..)
  obtain ⟨f,r⟩ := ripple_first l
  exact ⟨Nat.le_add_right ..,Nat.add_le_add_left
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) b) (Nat.div_le_self ..)) _,f,r.trans v⟩

lemma ripple_inj (a : 3^D ∣ s) (u : RippleGood D R s x) (v : RippleGood D R s y)
    (e : rippleLift R s x = rippleLift R s y) : x=y := by
  obtain ⟨_,_,p,r⟩ := ripple_lift a u
  obtain ⟨_,_,z,w⟩ := ripple_lift a v
  rw [e,z] at p
  rw [e,w] at r
  symm at p
  have g : T^[rippleDate R y] x = T^[rippleDate R y] y := by
    rw [← p,← (ripple_hit u.1).2.2,p,← (ripple_hit v.1).2.2]
    exact Nat.add_right_cancel r.symm
  apply ripple_strict _ g
  unfold rippleLift at e
  rw [p] at e
  have k := congrArg (fun t : ℕ => t % (2^rippleDate R y)) e
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at k
  exact k

end CollatzConjecture.Ceiling.StopResidueMixing

namespace CollatzConjecture.Ceiling.StopResidueMixing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux EndpointVariation SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds StopAtomMoments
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

lemma ripple_edge (S : Finset ℕ) (D R s : ℕ) :
    (S.filter fun x => T^[D] x ≤ R ∧ R < entry R x + s).card ≤ (D+1)*2^D*s := by
  let f := fun x => ((rippleDate R x,x%2^rippleDate R x),R-entry R x)
  let A := S.filter fun x => T^[D] x ≤ R ∧ R < entry R x + s
  let B := (range (D+1) ×ˢ range (2^D)) ×ˢ range s
  have p : Set.MapsTo f (↑A) (↑B) := by
    intro x h
    obtain ⟨_,u,v⟩ := mem_filter.mp h
    obtain ⟨a,b,c⟩ := ripple_hit u
    have g := c.trans_le a.1
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr b),
      mem_range.mpr ((Nat.mod_lt x (by positivity)).trans_le
        (Nat.pow_le_pow_right (by decide) b))⟩,mem_range.mpr (show R-entry R x < s by omega)⟩
  have e : Set.InjOn f (↑A) := by
    intro x h y k j
    obtain ⟨d,_,r⟩ := ripple_hit (mem_filter.mp h).2.1
    obtain ⟨u,_,v⟩ := ripple_hit (mem_filter.mp k).2.1
    simp only [f, Prod.mk.injEq] at j
    obtain ⟨⟨a,b⟩,c⟩ := j
    have z := d.1
    have w := u.1
    rw [r,v] at c
    rw [a] at b c z
    exact ripple_strict b (by omega)
  simpa only [B,card_product,card_range] using card_le_card_of_injOn f p e

end CollatzConjecture.Ceiling.StopResidueMixing

namespace CollatzConjecture.Ceiling.StopResidueMixing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux EndpointVariation SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds StopAtomMoments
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

def RippleSafe (D R s M x : ℕ) :=
  RippleGood D R s x ∧ x+2^D*s < M

def rippleLate (D R L : ℕ) := ((Ico L (4*L)).filter fun x => R < T^[D] x).card

lemma ripple_bad (l : L ≤ N) (m : M ≤ 4*L) (D R s : ℕ) :
    ((Ico N M).filter fun x => ¬RippleSafe D R s M x).card ≤
    rippleLate D R L + (D+1)*2^D*s + 2^D*s := by
  let A := (Ico L (4*L)).filter fun x => R < T^[D] x
  let B := (Ico N M).filter fun x => T^[D] x ≤ R ∧ R < entry R x + s
  let C := Ico (M-2^D*s) M
  have b : ((Ico N M).filter fun x => ¬RippleSafe D R s M x) ⊆ A ∪ B ∪ C := by
    intro x h
    obtain ⟨i,p⟩ := mem_filter.mp h
    obtain ⟨v,u⟩ := mem_Ico.mp i
    by_cases g : R < T^[D] x
    · exact mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨mem_Ico.mpr ⟨l.trans v,u.trans_le m⟩,g⟩))
    by_cases k : R < entry R x + s
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨i,le_of_not_gt g,k⟩))
    have z := not_lt.mp fun y => p ⟨⟨le_of_not_gt g,le_of_not_gt k⟩,y⟩
    exact mem_union_right _ (mem_Ico.mpr ⟨by omega,u⟩)
  have hc : C.card ≤ 2^D*s := by unfold C;rw [Nat.card_Ico];omega
  exact ((card_le_card b).trans (card_union_le ..)).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left
      (ripple_edge (Ico N M) D R s) _)) hc)

end CollatzConjecture.Ceiling.StopResidueMixing

namespace CollatzConjecture.Ceiling.StopResidueMixing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux EndpointVariation SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds StopAtomMoments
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
lemma ripple_weight (p : 0 < L) (v : L ≤ x) (t : x ≤ y) (b : y ≤ x+H)
    (Q : Prop) : flag Q / x ≤ flag Q / y + H/(L:ℝ)^2 := by
  by_cases a : Q
  · rw [flag_yes a,← sub_le_iff_le_add', one_div,one_div,
      inv_sub_inv (show (x:ℝ) ≠ 0 by exact_mod_cast (p.trans_le v).ne')
        (show (y:ℝ) ≠ 0 by exact_mod_cast ((p.trans_le v).trans_le t).ne')]
    exact div_le_div₀ (by positivity) (by rw [sub_le_iff_le_add']; exact_mod_cast b)
      (by positivity) (by
        rw [sq]
        exact_mod_cast Nat.mul_le_mul v (v.trans t))
  rw [flag_no a,zero_div,zero_div,zero_add]
  positivity

lemma ripple_good_sum (p : 0 < L) (l : L ≤ N) (a : 3^D ∣ s)
    (e : ∀ x ∈ S, x ∈ Ico N M ∧ RippleSafe D R s M x) (P : ℕ → Prop) :
    (∑ x ∈ S, flag (P (entry R x + s)) / x) ≤
      (∑ x ∈ Ico N M, flag (P (entry R x)) / x) + S.card*(((2^D*s:ℕ):ℝ)/(L:ℝ)^2) := by
  let v := rippleLift R s
  have i : Set.InjOn v (↑S) := fun x g y h => ripple_inj a (e x g).2.1 (e y h).2.1
  have u : S.image v ⊆ Ico N M := by
    intro y h
    obtain ⟨x,g,rfl⟩ := mem_image.mp h
    obtain ⟨b,t,j⟩ := e x g
    obtain ⟨q,r,_⟩ := ripple_lift a t
    exact mem_Ico.mpr ⟨(mem_Ico.mp b).1.trans q,r.trans_lt j⟩
  have z : (∑ x ∈ S.image v, flag (P (entry R x)) / x) ≤
      (∑ x ∈ Ico N M, flag (P (entry R x)) / x) :=
    sum_le_sum_of_subset_of_nonneg u (fun _ _ _ =>
      div_nonneg (flag_bounds _).1 (by positivity))
  rw [sum_image i] at z
  refine le_trans ?_ (add_le_add z le_rfl)
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun x h => ?_
  obtain ⟨b,t,_⟩ := e x h
  obtain ⟨q,r,_,w⟩ := ripple_lift a t
  unfold v
  rw [w]
  exact ripple_weight p (l.trans (mem_Ico.mp b).1) q r _

end CollatzConjecture.Ceiling.StopResidueMixing

namespace CollatzConjecture.Ceiling.StopResidueMixing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux EndpointVariation SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds StopAtomMoments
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

noncomputable def rippleBand (R s N M : ℕ) (P : ℕ → Prop) :=
  ∑ x ∈ Ico N M, flag (P (entry R x+s)) / x

noncomputable def ripplePrice (D R L s : ℕ) :=
  ((rippleLate D R L:ℝ) + (((D+6)*2^D*s:ℕ):ℝ))/(L:ℝ)

lemma ripple_band (p : 0 < L) (l : L ≤ N) (m : M ≤ 4*L) (a : 3^D ∣ s) (R : ℕ)
    (P : ℕ → Prop) :
    rippleBand R s N M P ≤ rippleBand R 0 N M P + ripplePrice D R L s := by
  let G := (Ico N M).filter (RippleSafe D R s M)
  let A := (Ico N M).filter fun x => ¬RippleSafe D R s M x
  have b : (∑ x ∈ A, flag (P (entry R x+s)) / x) ≤ (A.card:ℝ)/L := by
    refine le_trans (sum_le_sum (g:=fun _ => 1/(L:ℝ)) fun x h =>
      div_le_div₀ (by norm_num) (flag_bounds _).2 (by positivity)
        (by exact_mod_cast l.trans (mem_Ico.mp (mem_filter.mp h).1).1)) ?_
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  have z := ripple_good_sum p l a (S:=G) (R:=R) (M:=M) (fun _ i => mem_filter.mp i) P
  have i : (G.card:ℝ) ≤ 4*(L:ℝ) := by
    exact_mod_cast (show G.card ≤ 4*L from
      (card_filter_le ..).trans (by rw [Nat.card_Ico];omega))
  have g : (G.card:ℝ)*(((2^D*s:ℕ):ℝ)/(L:ℝ)^2) ≤ 4*(((2^D*s:ℕ):ℝ)/(L:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right i (by positivity :
      0 ≤ ((2^D*s:ℕ):ℝ)/(L:ℝ)^2)).trans (le_of_eq ?_)
    field_simp
  have j : ((A.card:ℝ)+4*((2^D*s:ℕ):ℝ)) ≤
      (rippleLate D R L:ℝ) + (((D+6)*2^D*s:ℕ):ℝ) := by
    exact_mod_cast (show A.card + 4*(2^D*s) ≤ rippleLate D R L + (D+6)*2^D*s by
      refine (Nat.add_le_add_right (ripple_bad l m D R s) _).trans (le_of_eq ?_)
      ring)
  have f := div_le_div_of_nonneg_right j (Nat.cast_nonneg (α:=ℝ) L)
  rw [add_div,mul_div_assoc] at f
  unfold rippleBand ripplePrice
  rw [← sum_filter_add_sum_filter_not (s:=Ico N M) (p:=RippleSafe D R s M)]
  simp only [Nat.add_zero]
  unfold G at z g
  unfold A at b f
  linarith only [z,b,g,f]

end CollatzConjecture.Ceiling.StopResidueMixing

namespace CollatzConjecture.Ceiling.StopResidueMixing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux EndpointVariation SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds StopAtomMoments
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

lemma ripple_compl (R s N M : ℕ) (P : ℕ → Prop) :
    rippleBand R s N M (fun x => ¬P x) =
    (∑ x ∈ Ico N M, 1/(x:ℝ)) - rippleBand R s N M P := by
  unfold rippleBand
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : P (entry R x+s) <;> simp [flag,h]

lemma ripple_signed (p : 0 < L) (a : 3^D ∣ s) (R : ℕ) (P : ℕ → Prop) :
    |headlandFlux (fun x => flag (P (entry R x+s))) L -
      headlandFlux (fun x => flag (P (entry R x))) L| ≤ 2*ripplePrice D R L s := by
  have g (i j : ℕ) (b : L ≤ i) (h : j ≤ 4*L) :
      |rippleBand R s i j P - rippleBand R 0 i j P| ≤ ripplePrice D R L s := by
    have d := ripple_band p b h a R P
    have e := ripple_band p b h a R (fun x => ¬P x)
    rw [ripple_compl,ripple_compl] at e
    exact abs_le.mpr ⟨by linarith only [e],by linarith only [d]⟩
  have b := abs_le.mp (g L (2*L) le_rfl (by omega))
  have c := abs_le.mp (g (2*L) (3*L) (by omega) (by omega))
  unfold headlandFlux shoalBand
  unfold rippleBand at b c
  simp only [Nat.add_zero] at b c
  exact abs_le.mpr ⟨by linarith only [b.1,c.2],by linarith only [b.2,c.1]⟩

end CollatzConjecture.Ceiling.StopResidueMixing

namespace CollatzConjecture.Ceiling.StopResidueMixing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux EndpointVariation SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds StopAtomMoments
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

variable {h : ℕ}

lemma ripple_late (u : 1 ≤ q) (l : 2000*q ≤ h) (e : 2^h ≤ R) (b : R < 2^(h+1)) :
    (rippleLate (350*q) R (plumeN h q):ℝ) /
       plumeN h q ≤ 4*((175:ℝ)/176)^q := by
  obtain ⟨a,_,_,_,w'⟩ := plume_width u e b
  have w : 4*plumeN h q = 2^(h+4*q+3) := by
    rw [show 4*plumeN h q = 2*plumeN h q*2 by ring,w',← pow_succ]
  let S := (Ico (plumeN h q) (4*plumeN h q)).filter fun x => R < T^[350*q] x
  let n := 2^(h+4*q+3-350*q)
  have f : 2^(350*q)*n = 4*plumeN h q := by
    unfold n
    rw [← pow_add,w,show 350*q+(h+4*q+3-350*q)=h+4*q+3 by omega]
  have z (x : ℕ) (g : x ∈ S) : x < 4*plumeN h q := (mem_Ico.mp (mem_filter.mp g).1).2
  have i : S ⊆ range (2^(350*q)*n) := fun x g => mem_range.mpr ((z x g).trans_eq f.symm)
  have j := gulf_rare i (m:=q) (by
    intro x g
    by_contra! h'
    have v := gulf_drop ((z x g).trans_eq w) (by omega : 350*q ≤ h+4*q+3)
      (by omega : h+4*q+3+1 ≤ h+71*q) h'
    exact (show R < T^[350*q] x from (mem_filter.mp g).2).not_ge (v.le.trans e))
  have p : (2:ℝ)^(350*q)*n = 4*plumeN h q := by exact_mod_cast f
  rw [p] at j
  rw [div_le_iff₀ (by positivity),show ((175:ℝ)/176)=(176/175:ℝ)⁻¹ by norm_num,
    inv_pow,mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact j

end CollatzConjecture.Ceiling.StopResidueMixing

namespace CollatzConjecture.Ceiling.StopResidueMixing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux EndpointVariation SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds StopAtomMoments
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

variable {h : ℕ}

lemma ripple_limit (u : 1 ≤ q) (e : 2^(400*q)*s ≤ R) :
    2^q*((350*q+6)*2^(350*q)*s) ≤ R := by
  have a : 350*q+6 ≤ 2^(9+q) := by
    refine le_trans (b:=512*q) (by omega) ?_
    rw [pow_add]
    exact Nat.mul_le_mul_left 512 (Nat.lt_two_pow_self (n:=q)).le
  refine le_trans ?_ e
  rw [← mul_assoc,← mul_assoc]
  refine Nat.mul_le_mul_right _ (le_trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)) ?_)
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma ripple_cost (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ q h R s : ℕ, 1 ≤ q → 2000*q ≤ h →
    2^h ≤ R → R < 2^(h+1) → 2^(400*q)*s ≤ R →
    ripplePrice (350*q) R (plumeN h q) s ≤ B/(q:ℝ)^a := by
  obtain ⟨B,h₀,v⟩ := headland_exp a (by norm_num : (0:ℝ) ≤ 175/176) (by norm_num)
  obtain ⟨C,c,d⟩ := gulf_exp a 1 (by decide)
  refine ⟨4*B+C,by positivity,?_⟩
  intro q h R s u l e b j
  obtain ⟨p,_,_,f,_⟩ := plume_width u e b
  rw [ripplePrice,add_div,add_div,mul_div_assoc (4:ℝ)]
  refine add_le_add ((ripple_late u l e b).trans
    (mul_le_mul_of_nonneg_left (v q u) (by norm_num))) ?_
  refine le_trans ?_ ((gulf_one u q).trans (d q q u (by omega)))
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast (ripple_limit u j).trans f.le

end CollatzConjecture.Ceiling.StopResidueMixing

namespace CollatzConjecture.Ceiling.StopResidueMixing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux EndpointVariation SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds StopAtomMoments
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

noncomputable def rippleStop (R : ℕ) (P : ℕ → Prop) :=
  deltaMass (delta_region R) (fun y => flag (P y))

lemma ripple_change (R : ℕ) {Q : ℕ → Prop} (d : ∀ y ≤ R, P y ↔ Q y) :
    rippleStop R P - rippleStop R Q ≤ deltaMass delta_gate (fun y => flag (R < y)) := by
  refine le_trans (sub_le_sub_left ?_ _) (atlas_high (le_refl R) P)
  apply delta_mono (delta_region R) (fun _ => (flag_bounds _).1) _ (fun _ => (flag_bounds _).2)
  intro x
  by_cases v : x ≤ R ∧ P x
  · rw [flag_yes v,flag_yes ((d x v.1).mp v.2)]
  rw [flag_no v]
  exact (flag_bounds _).1

lemma ripple_mean (R : ℕ) (P : ℕ → Prop)
    (m : Tendsto (positiveStartsFraction (fun x => P (entry R x))) atTop (𝓝 ρ)) :
    |rippleStop R P - scale*ρ| ≤ deltaMass delta_gate (fun y => flag (R < y)) := by
  have e := plume_rule R P
  have j : rippleStop R (fun x => P (entry R x)) = scale*ρ :=
    delta_density (delta_region R) (R:=R) (Q:=fun x => P (entry R x))
      (fun x z => e x (lt_of_not_ge (fun v => z (Or.inl v))))
      (fun x z => e x z) m
  rw [← j,abs_sub_le_iff]
  exact ⟨ripple_change R (fun y v => by rw [immediate v]),
    ripple_change R (fun y v => by rw [immediate v])⟩

end CollatzConjecture.Ceiling.StopResidueMixing

namespace CollatzConjecture.Ceiling.StopResidueMixing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux EndpointVariation SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds StopAtomMoments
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

lemma ripple_density (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ R L : ℕ,
    2^(2000*q) ≤ R → 16^q ≤ L → 2^q*(R+1) ≤ L →
    ∀ P : ℕ → Prop,
    |headlandFlux (fun x => flag (P (entry R x))) L - 2*rippleStop R P| ≤ B/(q:ℝ)^a := by
  obtain ⟨D,B,_,b,f⟩ := headland_flux u
  obtain ⟨U,p,g⟩ := plume_tail
  obtain ⟨C,c,d⟩ := gulf_exp a 1 (by decide)
  refine ⟨B+2*U*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop 1] with q r l
  intro R L h u₁ u₂ P
  have e := plume_rule R P
  obtain ⟨ρ,m⟩ := AboveRule.limit e
  let Q := fun x => P (entry R x)
  have v := f q _ _ r u₁ u₂ (fun x => flag (Q x)) (delta_flag Q)
    (skerry_stable (P:=Q) e) _ (skerry_mean (P:=Q) m)
  have z := (ripple_mean R P m).trans (g q R l h)
  have w := mul_le_mul_of_nonneg_left ((gulf_one l (23*q)).trans
    (d q (23*q) l (by omega))) p.le
  rw [← mul_div_assoc,← mul_div_assoc,mul_one] at w
  rw [add_div,mul_assoc (2:ℝ),mul_div_assoc (2:ℝ)]
  unfold Q at v
  obtain ⟨v₁,v₂⟩ := abs_le.mp v
  obtain ⟨z₁,z₂⟩ := abs_le.mp (z.trans w)
  exact abs_le.mpr ⟨by linarith only [v₁,z₂],by linarith only [v₂,z₁]⟩

end CollatzConjecture.Ceiling.StopResidueMixing

namespace CollatzConjecture.Ceiling.StopResidueMixing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux EndpointVariation SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds StopAtomMoments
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

/-- All translated stop tests. No smoothness assumption on the test and
    no restriction to a bounded list of stops. -/
theorem ripple_shift (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ R s : ℕ,
    2^(2000*q) ≤ R → 3^(350*q) ∣ s → 2^(400*q)*s ≤ R →
    ∀ P : ℕ → Prop,
    |rippleStop R (fun y => P (y+s)) - rippleStop R P| ≤ B/(q:ℝ)^a := by
  obtain ⟨B,h,v⟩ := ripple_density a u
  obtain ⟨C,c,d⟩ := ripple_cost a
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [v,eventually_ge_atTop 1] with q r l
  intro R s e b p P
  let j := Nat.log 2 R
  let N := plumeN j q
  have g : 2000*q ≤ j := by
    have := Nat.log_mono_right (b:=2) e
    rwa [Nat.log_pow (by decide : 1 < 2)] at this
  have t : 2^j ≤ R := Nat.pow_log_le_self _ (lt_of_lt_of_le (by positivity) e).ne'
  have w : R < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨p₀,t₁,t₂,_,_⟩ := plume_width l t w
  have x := abs_le.mp (r R N e t₁ t₂ P)
  have y := abs_le.mp (r R N e t₁ t₂ (fun z => P (z+s)))
  have z := abs_le.mp ((ripple_signed p₀ b R P).trans
    (mul_le_mul_of_nonneg_left (d q j R s l g t w p) (by norm_num)))
  unfold N at x y
  rw [add_div]
  exact abs_le.mpr ⟨by linarith only [x.1,y.2,z.1],by linarith only [x.2,y.1,z.2]⟩

end CollatzConjecture.Ceiling.StopResidueMixing

namespace CollatzConjecture.Ceiling.StopResidueMixing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux EndpointVariation SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds StopAtomMoments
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

lemma ripple_permutation (n : ℕ) (u : 0 < M) (l : Nat.Coprime H M)
    (F : ℕ → ℝ) :
    (∑ i ∈ range M, F ((n+H*i)%M)) = ∑ i ∈ range M, F i := by
  let f := fun i => (n+H*i)%M
  have v : Set.InjOn f (↑(range M)) := by
    intro x h y k j
    have e : n+H*x ≡ n+H*y [MOD M] := j
    exact ((Nat.ModEq.add_left_cancel' _ e).cancel_left_of_coprime l.symm).eq_of_lt_of_lt
      (mem_range.mp h) (mem_range.mp k)
  have g : (range M).image f = range M := by
    apply eq_of_subset_of_card_le
    · intro y h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (Nat.mod_lt _ u)
    exact (card_image_of_injOn v).ge
  exact (sum_image (f:=F) v).symm.trans (congrArg (fun t => ∑ i ∈ t, F i) g)

lemma ripple_sum (R M : ℕ) (Q : ℕ → ℕ → Prop) :
    (∑ i ∈ range M, rippleStop R (Q i)) =
    ∑' y, (∑ i ∈ range M, flag (Q i y))*plumeMass R y := by
  have e (i : ℕ) : rippleStop R (Q i) = ∑' y, flag (Q i y)*plumeMass R y :=
    delta_discrete (delta_region R) (delta_flag _)
  simp only [e,sum_mul]
  refine (Summable.tsum_finsetSum (f:=fun i y => flag (Q i y)*plumeMass R y) ?_).symm
  intro i _
  refine Summable.of_norm_bounded (delta_point_sum (delta_region R)) (fun y => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (plume_nn R y)]
  exact mul_le_of_le_one_left (plume_nn R _) (delta_flag _ _)

lemma ripple_uniform (R : ℕ) (u : 0 < M) (l : Nat.Coprime H M)
    (Q : ℕ → ℕ → Prop) :
    (∑ i ∈ range M, rippleStop R (fun y => Q ((y+H*i)%H) ((y+H*i)%M))) =
    ∑ i ∈ range M, rippleStop R (fun y => Q (y%H) i) := by
  rw [ripple_sum,ripple_sum]
  refine tsum_congr fun y => ?_
  simp only [Nat.add_mul_mod_self_left]
  rw [ripple_permutation y u l (fun i => flag (Q (y%H) i))]

end CollatzConjecture.Ceiling.StopResidueMixing

namespace CollatzConjecture.Ceiling.StopResidueMixing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux EndpointVariation SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin StopAtomBounds StopAtomMoments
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

lemma ripple_average (p : 0 < M) (h : ∀ i < M, |f i - X| ≤ B) :
    |X - (∑ i ∈ range M, f i)/M| ≤ B := by
  have b := (abs_sum_le_sum_abs (fun i => f i - X) (range M)).trans
    (sum_le_sum (g:=fun _ => B) fun i v => h _ (mem_range.mp v))
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at b
  rw [abs_sub_comm,div_sub' (show (M:ℝ) ≠ 0 by positivity),abs_div,
    abs_of_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M),div_le_iff₀ (by positivity),mul_comm B]
  exact b

lemma ripple_stride (v : 2^(1100*q)*M ≤ R) (u : i < M) :
    2^(400*q)*(3^(350*q)*i) ≤ R := by
  rw [← mul_assoc]
  refine le_trans (Nat.mul_le_mul ?_ u.le) v
  refine le_trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) (350*q))) ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Independence in total variation of all low trits through 350q
and a uniform residue of any indicated modulus coprime to three. -/
theorem ripple_mix (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ R M : ℕ,
    2^(2000*q) ≤ R → 0 < M → Nat.Coprime 3 M → 2^(1100*q)*M ≤ R →
    ∀ Q : ℕ → ℕ → Prop,
    |rippleStop R (fun y => Q (y%3^(350*q)) (y%M)) -
      (∑ i ∈ range M, rippleStop R (fun y => Q (y%3^(350*q)) i))/M| ≤ B/(q:ℝ)^a := by
  obtain ⟨B,h,v⟩ := ripple_shift a u
  refine ⟨B,h,?_⟩
  filter_upwards [v] with q r
  intro R M e b p t Q
  rw [← ripple_uniform R b (p.pow_left (350*q)) Q]
  apply ripple_average b
  exact fun i k => r R _ e (dvd_mul_right ..) (ripple_stride t k)
    (fun y => Q (y%3^(350*q)) (y%M))

end CollatzConjecture.Ceiling.StopResidueMixing
