import Collatz.Community.Ledger.MovingArrowThreshold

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
# Last low exits select almost the entire high collision square

For a high missing source z>=3H on any fixed finite arrow table,
a path from below H reaches z if and only if a last ascent via
y -> 2a -> a has both arrows recorded, H<=a<3H/2, a=5 mod 6 and
a reaches z without going back below H. This is a support statement.

* slate_lower, slate_return. If all shell sources [H,2H) are present
  the same columns occur from returning shell starts by using 2y.
* slateList and slate_card. With H=2^(20*j), 3H<=2N<=H*2^n, 33j<=n,
  each such exit is among at most 1700*524272^j rare sites fixed
  before choosing the original interval, the depth or the high gap.
* slate_mass, slate_error, slate_limit. Keep all high columns selected
  by this list. Omitted mass is O(2^(-j)) and the omitted collision
  square O(4^(-j)). Under 2N<=5*2^n the retained square thus still
  tends to the infinite-common-set probability.

Uses the last crossing idea of OrdinaryArrowSparsity, the community
shortcut odd-count moment and the access estimate of MovingArrowThreshold.
No decay of the retained square is assumed or proved.
-/

namespace CollatzConjecture.Ceiling.SharedArrowExits
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth OrdinaryArrowSparsity MovingArrowThreshold SharedArrowThreshold ShortcutSparsity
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

lemma slate_later (w : RubyStop S x z) (v : RubyWalk S x y) : RubyStop S y z := by
  obtain ⟨q,i,e,r⟩ := w
  obtain ⟨k,rfl,f⟩ := v
  have t : k ≤ i := le_of_not_gt fun h => q (e ▸ f i h)
  refine ⟨q,i-k,?_,?_⟩
  · rw [← Function.iterate_add_apply,Nat.sub_add_cancel t,e]
  intro a u
  rw [← Function.iterate_add_apply]
  exact r _ (by omega)

lemma slate_source (w : RubyStop S x z) (a : x ≠ z) : x ∈ S := by
  obtain ⟨_,i,e,r⟩ := w
  rcases i with _|i
  · exact (a e).elim
  exact r 0 (Nat.zero_lt_succ i)

lemma slate_follow (a : x ∈ S) : RubyWalk S x (collatzStep x) := by
  refine ⟨1,rfl,?_⟩
  intro i h
  rw [show i=0 by omega]
  exact a

lemma slate_front (a : x ∈ S) (v : RubyStop S (collatzStep x) z) :
    RubyStop S x z := ⟨v.1,(slate_follow a).follow v.2⟩

end CollatzConjecture.Ceiling.SharedArrowExits

namespace CollatzConjecture.Ceiling.SharedArrowExits
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth OrdinaryArrowSparsity MovingArrowThreshold SharedArrowThreshold ShortcutSparsity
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

/-- The final crossing has a stronger safety property than a
bounded suffix. Every walk out of the next site stays above H. -/
lemma slate_last (a : x < H) (b : H ≤ z) (v : RubyStop S x z) :
    ∃ y < H, y ∈ S ∧ RubyStop S (collatzStep y) z ∧
      ∀ t, RubyWalk S (collatzStep y) t → H ≤ t := by
  obtain ⟨r,f,g⟩ := v.2
  let L := (range (r+1)).filter (fun i => collatzStep^[i] x < H)
  have h : L.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),a⟩⟩
  let i := L.max' h
  obtain ⟨j,l⟩ := mem_filter.mp (L.max'_mem h)
  change collatzStep^[i] x < H at l
  have u : i < r := by
    have := mem_range.mp j
    change i < r+1 at this
    have w : i ≠ r := fun e => l.not_ge ((congrArg (fun k => collatzStep^[k] x) e).trans f ▸ b)
    omega
  have w : RubyWalk S x (collatzStep^[i] x) := ⟨_,rfl,fun _ e => g _ (e.trans u)⟩
  refine ⟨_,l,g i u,slate_later v (w.follow (slate_follow (g i u))),?_⟩
  have z1 : collatzStep (collatzStep^[i] x) = collatzStep^[i+1] x :=
    (Function.iterate_succ_apply' ..).symm
  rintro t ⟨k,e,p⟩
  have s : k+(i+1) ≤ r := by
    by_contra! d
    have o : r-(i+1) < k := by omega
    have q := p _ o
    rw [z1,← Function.iterate_add_apply,
        Nat.sub_add_cancel (by omega : i+1 ≤ r),f] at q
    exact v.1 q
  rw [z1,← Function.iterate_add_apply] at e
  by_contra! d
  have q : k+(i+1) ∈ L := mem_filter.mpr ⟨mem_range.mpr (by omega),e ▸ d⟩
  have := le_max' L _ q
  change k+(i+1) ≤ i at this
  omega

end CollatzConjecture.Ceiling.SharedArrowExits

namespace CollatzConjecture.Ceiling.SharedArrowExits
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth OrdinaryArrowSparsity MovingArrowThreshold SharedArrowThreshold ShortcutSparsity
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

def SlateExit (S : Finset ℕ) (H a : ℕ) :=
  H ≤ a ∧ 2*a < 3*H ∧ a%6 = 5 ∧ (2*a-1)/3 ∈ S ∧ 2*a ∈ S ∧
  ∀ t, RubyWalk S a t → H ≤ t

lemma slate_pair (a : ℕ) : collatzStep (2*a) = a := by
  simp [collatzStep]

lemma slate_jump (b : 3*H ≤ z) (l : y < H) (h : y ∈ S)
    (p : RubyStop S (collatzStep y) z)
    (g : ∀ t, RubyWalk S (collatzStep y) t → H ≤ t) :
    ∃ a, SlateExit S H a ∧ RubyStop S a z := by
  have u := g _ (beryl_refl ..)
  have f : ¬ Even y := by
    intro e
    rw [collatzStep,ite_eq_left e] at u
    omega
  let a := (3*y+1)/2
  have eq : 2*a = 3*y+1 := by unfold a;simp only [Nat.even_iff] at f;omega
  have e : collatzStep y = 2*a := by rw [collatzStep,ite_eq_right f,eq]
  rw [e] at p g
  have t := slate_source p (by omega)
  have w := slate_follow t
  rw [slate_pair] at w
  have q := slate_later p w
  have r : ∀ x, RubyWalk S a x → H ≤ x := fun _ v => g _ (w.follow v)
  have m := r _ (beryl_refl ..)
  have s := slate_source q (by omega)
  have d := r _ (slate_follow s)
  have o : ¬ Even a := by
    intro k
    rw [collatzStep,ite_eq_left k] at d
    omega
  simp only [Nat.even_iff] at o
  have c : (2*a-1)/3 = y := by omega
  exact ⟨a,⟨m,by omega,by omega,c.symm ▸ h,t,r⟩,q⟩

end CollatzConjecture.Ceiling.SharedArrowExits

namespace CollatzConjecture.Ceiling.SharedArrowExits
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth OrdinaryArrowSparsity MovingArrowThreshold SharedArrowThreshold ShortcutSparsity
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

lemma slate_back (s : SlateExit S H a) (v : RubyStop S a z) :
    ∃ y < H, H ≤ 2*y ∧ RubyStop S y z := by
  obtain ⟨l,h,r,b,c,_⟩ := s
  let y := (2*a-1)/3
  have e : collatzStep y = 2*a := by
    unfold y
    rw [collatzStep,ite_eq_right (by rw [Nat.even_iff];omega)]
    omega
  have f : RubyStop S (collatzStep y) z := by
    rw [e]
    apply slate_front c
    rwa [slate_pair]
  exact ⟨y,by unfold y;omega,by unfold y;omega,slate_front b f⟩

/-- Equality of supports. No multiplicity comparison is implicit. -/
theorem slate_lower (b : 3*H ≤ z) (S : Finset ℕ) :
    (∃ x < H, RubyStop S x z) ↔ ∃ a, SlateExit S H a ∧ RubyStop S a z := by
  constructor
  · rintro ⟨x,g,v⟩
    obtain ⟨y,l,h,p,q⟩ := slate_last g (by omega) v
    exact slate_jump b l h p q
  rintro ⟨a,s,v⟩
  obtain ⟨y,l,_,q⟩ := slate_back s v
  exact ⟨y,l,q⟩

def SlateReturn (S : Finset ℕ) (H x z : ℕ) :=
  x ∈ Ico H (2*H) ∧ RubyStop S x z ∧ ∃ y < H, RubyWalk S x y

theorem slate_return (b : 3*H ≤ z) (t : ∀ x ∈ Ico H (2*H), x ∈ S) :
    (∃ x, SlateReturn S H x z) ↔ ∃ a, SlateExit S H a ∧ RubyStop S a z := by
  constructor
  · rintro ⟨_,_,p,y,l,w⟩
    exact (slate_lower b S).mp ⟨y,l,slate_later p w⟩
  rintro ⟨a,s,v⟩
  obtain ⟨y,l,m,q⟩ := slate_back s v
  have h : 2*y ∈ Ico H (2*H) := mem_Ico.mpr ⟨m,by omega⟩
  have f := slate_follow (t _ h)
  rw [slate_pair] at f
  refine ⟨_,h,?_,y,l,f⟩
  exact ⟨q.1,f.follow q.2⟩

end CollatzConjecture.Ceiling.SharedArrowExits

namespace CollatzConjecture.Ceiling.SharedArrowExits
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth OrdinaryArrowSparsity MovingArrowThreshold SharedArrowThreshold ShortcutSparsity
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

/-- A list depending only on the scale. It can be tabulated without
knowing N, the recording depth, or even the chosen missing source. -/
def slateList (j : ℕ) :=
  (Ico (cragH j) (2*cragH j)).filter fun a =>
    2*a < 3*cragH j ∧ a%6 = 5 ∧
      429*j < 34*(shortcutOddCount (20*j) a+14)

lemma slate_period (g : a ∈ Ico (cragH j) (2*cragH j)) :
    JasperRare j (a-cragH j) ↔ JasperRare j a := by
  obtain ⟨l,h⟩ := mem_Ico.mp g
  have v : a%cragH j = a-cragH j := by
    rw [Nat.mod_eq_sub_mod l,Nat.mod_eq_of_lt (by omega : a-cragH j < cragH j)]
  rw [← v]
  exact jasper_period j a

theorem slate_card (j : ℕ) : (slateList j).card ≤ 1700*524272^j := by
  let A := (range (cragH j)).filter (JasperRare j)
  have f : A.card ≤ 1700*524272^j :=
    rare_twenty (filter_subset ..) fun _ v => (mem_filter.mp v).2
  refine le_trans ?_ f
  refine card_le_card_of_injOn (fun a => a-cragH j) ?_ ?_
  · intro a h
    obtain ⟨g,_,_,r⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_range.mpr ?_,(slate_period g).mpr r⟩
    obtain ⟨l,p⟩ := mem_Ico.mp g
    change a-cragH j < cragH j
    omega
  intro a h m u e
  have l := (mem_Ico.mp (mem_filter.mp h).1).1
  have r := (mem_Ico.mp (mem_filter.mp u).1).1
  change a-cragH j=m-cragH j at e
  omega

lemma slate_rare (l : 16 < N) (b : 1 ≤ j) (p : 2*N ≤ cragH j*2^n)
    (q : 33*j ≤ n) (r : x < 2*N) (t : x < 2*cragH j)
    (g : BerylAvoid N n j x) : JasperRare j x := by
  by_contra f
  have c := beryl_free l b p r g _ ((beryl_time f le_rfl).trans_le q)
  have e := actual_time x (20*j)
  rw [odds_count] at e
  have s := g _ c
  rw [e] at s
  have v := beryl_drop g.large f
  omega

end CollatzConjecture.Ceiling.SharedArrowExits

namespace CollatzConjecture.Ceiling.SharedArrowExits
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth OrdinaryArrowSparsity MovingArrowThreshold SharedArrowThreshold ShortcutSparsity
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

def slateBins (N n j : ℕ) :=
  rubyBins N n ∩ (slateList j).image (rubyEnd N n)

lemma slate_sub (N n j : ℕ) : slateBins N n j ⊆ rubyBins N n :=
  inter_subset_left

lemma slate_size (N n j : ℕ) : (slateBins N n j).card ≤ 1700*524272^j :=
  (card_le_card inter_subset_right).trans (card_image_le.trans (slate_card j))

lemma slate_site (l : 16 < N) (b : 1 ≤ j) (p : 2*N ≤ cragH j*2^n)
    (q : 33*j ≤ n) (r : 3*cragH j ≤ 2*N)
    (s : SlateExit (onyxSources N n) (cragH j) a) : a ∈ slateList j := by
  obtain ⟨g,f,c,_,_,w⟩ := s
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨g,by omega⟩,f,c,slate_rare l b p q
    (by omega) (by omega) w⟩

lemma slate_keep (l : 16 < N) (b : 1 ≤ j) (p : 2*N ≤ cragH j*2^n)
    (q : 33*j ≤ n) (r : 3*cragH j ≤ 2*N)
    (u : z ∈ rubyBins N n) (h : x < cragH j)
    (v : RubyStop (onyxSources N n) x z) : z ∈ slateBins N n j := by
  have g := (mem_filter.mp u).2.1
  obtain ⟨a,s,t⟩ := (slate_lower (r.trans g) _).mp ⟨_,h,v⟩
  exact mem_inter.mpr ⟨u,mem_image.mpr ⟨a,slate_site l b p q r s,
    ((ruby_stop ..).mp t).1⟩⟩

lemma slate_omit (l : 16 < N) (b : 1 ≤ j) (p : 2*N ≤ cragH j*2^n)
    (q : 33*j ≤ n) (r : 3*cragH j ≤ 2*N)
    (u : rubyEnd N n x ∈ rubyBins N n \ slateBins N n j) : BerylAvoid N n j x := by
  obtain ⟨m,h⟩ := mem_sdiff.mp u
  have v : RubyStop (onyxSources N n) x (rubyEnd N n x) :=
    (ruby_stop ..).mpr ⟨rfl,(mem_filter.mp m).2.2⟩
  intro y w
  exact le_of_not_gt fun t => h (slate_keep l b p q r m t (slate_later v w))

end CollatzConjecture.Ceiling.SharedArrowExits

namespace CollatzConjecture.Ceiling.SharedArrowExits
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth OrdinaryArrowSparsity MovingArrowThreshold SharedArrowThreshold ShortcutSparsity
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

lemma slate_row (l : 16 < N) (b : 1 ≤ j) (p : 2*N ≤ cragH j*2^n)
    (q : 33*j ≤ n) (r : 3*cragH j ≤ 2*N) :
    (∑ z ∈ rubyBins N n \ slateBins N n j, (rubyCount N n z:ℝ))/N ≤
      onyxMean N (BerylAvoid N n j) := by
  unfold onyxMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [← ruby_count]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  by_cases h : rubyEnd N n x ∈ rubyBins N n \ slateBins N n j
  · rw [sum_eq_single_of_mem _ h (fun z _ t => flag_no t.symm),
      flag_yes (slate_omit l b p q r h)]
    exact (flag_bounds _).2
  apply le_trans _ (flag_bounds _).1
  exact le_of_eq (sum_eq_zero (fun z hz =>
    flag_no (fun p : rubyEnd N n x = z => h (p.symm ▸ hz))))

theorem slate_mass :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ N n : ℕ,
    3*cragH j ≤ 2*N → 2*N ≤ cragH j*2^n → 33*j ≤ n →
      (∑ z ∈ rubyBins N n \ slateBins N n j, (rubyCount N n z:ℝ))/N ≤ B/2^j := by
  obtain ⟨B,h,v⟩ := beryl_mass
  refine ⟨B,h,?_⟩
  filter_upwards [v,eventually_ge_atTop 1] with j f b N n r p q
  have x : 16 < cragH j :=
    lt_of_lt_of_le (by decide : 16 < 2^5)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ 20*j))
  have a : 16 < N := by omega
  exact (slate_row a b p q r).trans (f N n a p q)

end CollatzConjecture.Ceiling.SharedArrowExits

namespace CollatzConjecture.Ceiling.SharedArrowExits
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth OrdinaryArrowSparsity MovingArrowThreshold SharedArrowThreshold ShortcutSparsity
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

def slateSquare (N n j : ℕ) :=
  ∑ z ∈ slateBins N n j, rubyCount N n z ^ 2

lemma slate_square (N n j : ℕ) :
    rubyRate N (RubyMeet N n)-(slateSquare N n j:ℝ)/(N:ℝ)^2 =
      (∑ z ∈ rubyBins N n \ slateBins N n j, (rubyCount N n z:ℝ)^2)/(N:ℝ)^2 := by
  rw [ruby_square,← sub_div,rubySquare,slateSquare]
  simp only [Nat.cast_sum,Nat.cast_pow]
  rw [sum_sdiff_eq_sub (slate_sub N n j)]

lemma slate_bound (N n j : ℕ) :
    |rubyRate N (RubyMeet N n)-(slateSquare N n j:ℝ)/(N:ℝ)^2| ≤
      ((∑ z ∈ rubyBins N n \ slateBins N n j, (rubyCount N n z:ℝ))/N)^2 := by
  rw [slate_square,abs_of_nonneg (by positivity),div_pow]
  exact div_le_div_of_nonneg_right
    (sum_sq_le_sq_sum_of_nonneg (fun _ _ => by positivity)) (by positivity)

/-- A list of at most 1700*524272^j columns reads the high collision
square to order 4^(-j), independently of the size of the interval. -/
theorem slate_error :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ N n : ℕ,
    3*cragH j ≤ 2*N → 2*N ≤ cragH j*2^n → 33*j ≤ n →
      |rubyRate N (RubyMeet N n)-(slateSquare N n j:ℝ)/(N:ℝ)^2| ≤ B/4^j := by
  obtain ⟨B,h,v⟩ := slate_mass
  refine ⟨B^2,by positivity,?_⟩
  filter_upwards [v] with j f N n r p q
  refine (slate_bound N n j).trans ?_
  have t := pow_le_pow_left₀ (by positivity) (f N n r p q) 2
  have w : (B/2^j)^2 = B^2/4^j := by
    rw [div_pow,← pow_mul,mul_comm j, pow_mul]
    norm_num
  exact t.trans_eq w

end CollatzConjecture.Ceiling.SharedArrowExits

namespace CollatzConjecture.Ceiling.SharedArrowExits
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth OrdinaryArrowSparsity MovingArrowThreshold SharedArrowThreshold ShortcutSparsity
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ}

variable {μ : (Set ℕ → Prop) → ℝ}

theorem slate_limit (p : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ N n : ℕ,
    3*cragH j ≤ 2*N → 2*N ≤ 5*2^n → 33*j ≤ n →
      |(slateSquare N n j:ℝ)/(N:ℝ)^2-μ Set.Infinite| ≤ ε := by
  obtain ⟨B,h,v⟩ := slate_error
  have a : Tendsto (fun j : ℕ => B/(4:ℝ)^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have g : 0 < ε/2 := by positivity
  obtain ⟨A,t⟩ := eventually_atTop.1 (ruby_rate p g)
  filter_upwards [v,a.eventually (gt_mem_nhds g),eventually_ge_atTop (A+5)]
    with j f b d N n r u q
  have w : j < cragH j :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : j ≤ 20*j))
  have l := t N (by omega) n u
  have y := (f N n r (u.trans (Nat.mul_le_mul_right _ (by omega))) q).trans b.le
  rw [abs_sub_comm] at y
  exact (abs_sub_le _ _ _).trans ((add_le_add y l).trans_eq (add_halves ε))

end CollatzConjecture.Ceiling.SharedArrowExits
