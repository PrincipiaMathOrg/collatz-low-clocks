import Collatz.Community.Ledger.SharedArrowInverse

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
# Limit of the full terminal and gate square on the original interval

Record n ordinary steps per input from [N,2*N), stopping at 8.
If 2*N <= 5*2^n, the complete recorded square basaltPrice/N^2
tends uniformly to the limiting positive parent sum with the
credit at 8 removed. The same holds for basaltSquare/N^2.

* glade_high includes every first missing source other than 8.
  Low false stops are controlled by the visiting density at 8
  and the ordinary table transition. The limit is mu(Infinite).
* glade_cycles uses every detected off-cycle gate, including gates
  above the sample. The limit is mu(OtherFork).
* glade_total and glade_test give the combined result. The tests
  use finite, executable counts and take no orbit data as parameters.

Follows the high-gap and known-door arguments from MissingArrowSquare
and SharedArrowGates on the original sample, retaining the entire
period test instead of imposing a separate cycle cut.
-/

namespace CollatzConjecture.Ceiling.SharedArrowLimit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover SharedArrowComplete SharedArrowInverse PositiveParentTest
open CertifiedTargetMargin (at_eight)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

/-- Any common unmarked terminal. No size filter. -/
def GladeStop (N n x y : ℕ) :=
  ∃ z, z ≠ 8 ∧ RubyStop (onyxSources N n) x z ∧ RubyStop (onyxSources N n) y z

def GladeGate (N n x y : ℕ) :=
  ∃ a ∈ basaltDoors (onyxSources N n),
    RubyWalk (onyxSources N n) x a ∧ RubyWalk (onyxSources N n) y a

lemma glade_stop (b : x ∈ Ico N (2*N)) (n y : ℕ) : GladeStop N n x y ↔
    rubyEnd N n x ∈ basaltBins N n ∧ rubyEnd N n y = rubyEnd N n x := by
  simp only [GladeStop,ruby_stop,basaltBins,mem_filter,rubyEnd]
  constructor
  · rintro ⟨z,l,⟨rfl,a⟩,f,_⟩
    exact ⟨⟨mem_image.mpr ⟨x,b,rfl⟩,l,a⟩,f⟩
  rintro ⟨⟨_,l,a⟩,f⟩
  exact ⟨_,l,⟨rfl,a⟩,f,a⟩

lemma glade_cell (b : x ∈ Ico N (2*N)) (n y : ℕ) :
    flag (GladeStop N n x y) = ∑ z ∈ basaltBins N n,
      flag (rubyEnd N n x = z)*flag (rubyEnd N n y = z) := by
  rw [glade_stop b]
  simp only [flag,ite_mul,one_mul,zero_mul,sum_ite_eq]
  by_cases g : rubyEnd N n x ∈ basaltBins N n <;> simp [g]

lemma glade_gate (N n x y : ℕ) :
    flag (GladeGate N n x y) = ∑ a ∈ basaltDoors (onyxSources N n),
      flag (RubyWalk (onyxSources N n) x a)*flag (RubyWalk (onyxSources N n) y a) := by
  by_cases e : GladeGate N n x y
  · rw [flag_yes e]
    obtain ⟨a,p,u,v⟩ := e
    rw [sum_eq_single_of_mem a p,flag_yes u,flag_yes v,mul_one]
    intro z b h
    rw [flag_no (show ¬ RubyWalk (onyxSources N n) x z from
      fun t => h (basalt_unique b p t u)),zero_mul]
  rw [flag_no e]
  symm
  refine sum_eq_zero fun a p => ?_
  by_cases t : RubyWalk (onyxSources N n) x a
  · rw [flag_no (show ¬ RubyWalk (onyxSources N n) y a from fun u => e ⟨a,p,t,u⟩),mul_zero]
  rw [flag_no t,zero_mul]

end CollatzConjecture.Ceiling.SharedArrowLimit

namespace CollatzConjecture.Ceiling.SharedArrowLimit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover SharedArrowComplete SharedArrowInverse PositiveParentTest
open CertifiedTargetMargin (at_eight)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

lemma glade_stops (N n : ℕ) :
    rubyRate N (GladeStop N n) =
      (∑ z ∈ basaltBins N n, (rubyCount N n z:ℝ)^2)/(N:ℝ)^2 := by
  let I := Ico N (2*N)
  have f (y : ℕ) : ∑ x ∈ I, flag (GladeStop N n x y) =
      ∑ z ∈ basaltBins N n, (rubyCount N n z:ℝ)*flag (rubyEnd N n y = z) := by
    rw [sum_congr rfl (fun x (h : x ∈ I) => glade_cell h n y),sum_comm]
    simp only [← sum_mul,I,ruby_count]
  rw [rubyRate,rubyArea]
  change (∑ y ∈ I, ∑ x ∈ I, flag (GladeStop N n x y))/(N:ℝ)^2 = _
  simp only [f]
  rw [sum_comm]
  simp only [← mul_sum,I,ruby_count,sq]

lemma glade_gates (N n : ℕ) :
    rubyRate N (GladeGate N n) =
      (∑ a ∈ basaltDoors (onyxSources N n), (basaltCount N n a:ℝ)^2)/(N:ℝ)^2 := by
  let I := Ico N (2*N)
  have f (y : ℕ) : ∑ x ∈ I, flag (GladeGate N n x y) =
      ∑ a ∈ basaltDoors (onyxSources N n), (basaltCount N n a:ℝ)*
        flag (RubyWalk (onyxSources N n) y a) := by
    simp only [glade_gate]
    rw [sum_comm]
    simp only [← sum_mul,I,basalt_count]
  rw [rubyRate,rubyArea]
  change (∑ y ∈ I, ∑ x ∈ I, flag (GladeGate N n x y))/(N:ℝ)^2 = _
  simp only [f]
  rw [sum_comm]
  simp only [← mul_sum,I,basalt_count,sq]

lemma glade_square (N n : ℕ) :
    (basaltSquare N n:ℝ)/(N:ℝ)^2 =
      rubyRate N (GladeStop N n) + rubyRate N (GladeGate N n) := by
  rw [glade_stops,glade_gates,← add_div,basaltSquare]
  push_cast
  rfl

end CollatzConjecture.Ceiling.SharedArrowLimit

namespace CollatzConjecture.Ceiling.SharedArrowLimit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover SharedArrowComplete SharedArrowInverse PositiveParentTest
open CertifiedTargetMargin (at_eight)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

def GladeMiss (N n x : ℕ) := reachesTarget 8 x ∧ ¬OnyxMark N n x

lemma glade_miss (N n : ℕ) :
    onyxMean N (GladeMiss N n) =
      onyxMean N (reachesTarget 8) - onyxMass N n := by
  rw [onyxMass,onyxMean,onyxMean,onyxMean,← sub_div,← sum_sub_distrib]
  refine congrArg (fun t : ℝ => t/N) (sum_congr rfl fun x _ => ?_)
  by_cases h : OnyxMark N n x
  · have g := (garnet_stop h).2.reach
    simp [GladeMiss,h,g,flag]
  simp [GladeMiss,h,flag]

lemma glade_small (p : DensityList f) (s : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 2*N ≤ 5*2^n → onyxMean N (GladeMiss N n) ≤ ε := by
  filter_upwards [onyx_high p 8 (half_pos s),onyx_clock p (half_pos s)] with N l h n q
  have b := h n
  rw [onyxCurve,ite_eq_left (show 2*N ≤ 16*2^n by omega),ite_eq_left q] at b
  rw [glade_miss]
  linarith only [l,(abs_le.mp b).1]

lemma glade_split (v : 4 < x) (q : 2*N ≤ 5*2^n) (g : GladeStop N n x y) :
    RubyMeet N n x y ∨ GladeMiss N n x := by
  obtain ⟨z,l,w,t⟩ := g
  rcases le_or_gt (2*N) z with a|a
  · exact Or.inl ⟨z,a,w,t⟩
  have r : One x := by
    by_contra h
    obtain ⟨i,u⟩ := w.2.reach
    have d := (garnet_clean h (by omega) i).1
    rw [u] at d
    exact w.1 ((onyx_sources ..).mpr (onyx_halves d l a (q.trans (Nat.mul_le_mul_right _ d))))
  exact Or.inr ⟨at_eight v r,fun k => l (w.unique (garnet_stop k))⟩

end CollatzConjecture.Ceiling.SharedArrowLimit

namespace CollatzConjecture.Ceiling.SharedArrowLimit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover SharedArrowComplete SharedArrowInverse PositiveParentTest
open CertifiedTargetMargin (at_eight)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

theorem glade_high (p : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 2*N ≤ 5*2^n →
      |rubyRate N (GladeStop N n) - μ Set.Infinite| ≤ ε := by
  obtain ⟨f,z⟩ := density_list
  filter_upwards [eventually_gt_atTop 8,glade_small z (half_pos e),ruby_rate p (half_pos e)]
    with N k b h n q
  have v : rubyRate N (RubyMeet N n) ≤ rubyRate N (GladeStop N n) := by
    refine ruby_rate_order ?_
    rintro x _ y _ ⟨w,a,s,t⟩
    exact ⟨w,by omega,s,t⟩
  have u : rubyRate N (GladeStop N n) ≤
      rubyRate N (RubyMeet N n) + rubyRate N (fun x _ => GladeMiss N n x) :=
    ruby_union fun x a _ _ => glade_split
      (lt_of_lt_of_le (by omega : 4 < N) (mem_Ico.mp a).1) q
  rw [ruby_left (by omega : 0 < N)] at u
  rw [abs_le]
  constructor
  · linarith only [v,(abs_le.mp (h n q)).1,e]
  linarith only [u,(abs_le.mp (h n q)).2,b n q]

def GladeLate (K : ℕ) (s : Set ℕ) := OtherFork s ∧ ¬KnownFork K s

lemma glade_late (x y : ℕ) : ∀ᶠ K : ℕ in atTop, ¬GladeLate K (Common x y) := by
  filter_upwards [known_eventually x y] with K v
  exact fun h => h.2 (v.mp h.1)

end CollatzConjecture.Ceiling.SharedArrowLimit

namespace CollatzConjecture.Ceiling.SharedArrowLimit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover SharedArrowComplete SharedArrowInverse PositiveParentTest
open CertifiedTargetMargin (at_eight)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

lemma glade_below (v : x ∈ Ico N (2*N)) (w : y ∈ Ico N (2*N))
    (g : 0 < N) (q : 2*N ≤ 5*2^n) (s : shown K ⊆ basaltDoors (onyxSources N n))
    (p : OtherFork (Common x y)) :
    GladeGate N n x y ∨ GladeLate K (Common x y) ∨ RubyLoss K N n x ∨ RubyLoss K N n y := by
  by_cases b : KnownFork K (Common x y)
  · obtain ⟨a,t,u⟩ := b
    have r := mem_range.mp (mem_filter.mp t).1
    by_cases h : OnyxRead N n a x
    · by_cases l : OnyxRead N n a y
      · exact Or.inl ⟨_,s t,garnet_path v g t q h,garnet_path w g t q l⟩
      exact Or.inr (Or.inr (Or.inr ⟨_,r,u.2,l⟩))
    exact Or.inr (Or.inr (Or.inl ⟨_,r,u.1,h⟩))
  exact Or.inr (Or.inl ⟨p,b⟩)

lemma glade_floor (g : 0 < N) (q : 2*N ≤ 5*2^n)
    (s : shown K ⊆ basaltDoors (onyxSources N n)) :
    rubyRate N (fun x y => OtherFork (Common x y)) ≤
    rubyRate N (GladeGate N n) + rubyRate N (fun x y => GladeLate K (Common x y)) +
      2*onyxMean N (RubyLoss K N n) := by
  let L := RubyLoss K N n
  let A (x y : ℕ) := GladeLate K (Common x y)
  have f : rubyRate N (fun x y => L x ∨ L y) ≤
      rubyRate N (fun x _ => L x) + rubyRate N (fun _ y => L y) :=
    ruby_union fun _ _ _ _ => id
  rw [ruby_left g,ruby_right g] at f
  have b : rubyRate N (fun x y => A x y ∨ L x ∨ L y) ≤
      rubyRate N A + rubyRate N (fun x y => L x ∨ L y) :=
    ruby_union fun _ _ _ _ => id
  have c : rubyRate N (fun x y => OtherFork (Common x y)) ≤
      rubyRate N (GladeGate N n) + rubyRate N (fun x y => A x y ∨ L x ∨ L y) :=
    ruby_union fun _ h _ j => glade_below h j g q s
  change _ ≤ rubyRate N (GladeGate N n) + rubyRate N A + 2*onyxMean N L
  linarith only [f,b,c]

end CollatzConjecture.Ceiling.SharedArrowLimit

namespace CollatzConjecture.Ceiling.SharedArrowLimit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover SharedArrowComplete SharedArrowInverse PositiveParentTest
open CertifiedTargetMargin (at_eight)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

theorem glade_cycles (p : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 2*N ≤ 5*2^n →
      |rubyRate N (GladeGate N n) - μ OtherFork| ≤ ε := by
  have v : 0 < ε/4 := by positivity
  obtain ⟨K,w⟩ := ruby_tail GladeLate glade_late v
  obtain ⟨M,z⟩ := garnet_show K
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop K,eventually_ge_atTop M,
    ruby_loss K 5 v,ruby_sample p v] with N g k m l h n q
  have f := abs_le.mp (h OtherFork)
  have y := w N k K le_rfl
  have s : shown K ⊆ basaltDoors (onyxSources N n) :=
    fun _ t => basalt_includes (z N m N n (by omega) q t)
  have u : rubyRate N (GladeGate N n) ≤ rubyRate N (fun x y => OtherFork (Common x y)) := by
    refine ruby_rate_order ?_
    rintro x _ y _ ⟨a,b,c,d⟩
    exact other_door.mpr ⟨a,⟨c.reach,d.reach⟩,basalt_door b⟩
  rw [abs_le]
  constructor
  · linarith only [glade_floor g q s,l n q,y,f.1]
  linarith only [u,f.2,e]

theorem glade_both (p : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 2*N ≤ 5*2^n →
      |(basaltSquare N n:ℝ)/(N:ℝ)^2 - opalValue μ| ≤ ε := by
  filter_upwards [glade_high p (half_pos e),glade_cycles p (half_pos e)] with N f g n q
  rw [glade_square,opalValue,add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add (f n q) (g n q)).trans_eq (add_halves ε))

end CollatzConjecture.Ceiling.SharedArrowLimit

namespace CollatzConjecture.Ceiling.SharedArrowLimit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover SharedArrowComplete SharedArrowInverse PositiveParentTest
open CertifiedTargetMargin (at_eight)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

lemma glade_credit (g : 0 < N) (n : ℕ) :
    loamValue N n ≤ (basaltSquare N n:ℝ)/(N:ℝ)^2 + 1/(N:ℝ) := by
  have t : (basaltPrice N n:ℝ) ≤ (basaltSquare N n:ℝ)+N :=
    by exact_mod_cast (basalt_credit N n).2
  refine (div_le_div_of_nonneg_right t (sq_nonneg _)).trans_eq ?_
  rw [add_div]
  congr 1
  field_simp

theorem glade_total (p : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 2*N ≤ 5*2^n →
      |loamValue N n - opalValue μ| ≤ ε := by
  have u := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [glade_both p (half_pos e),eventually_gt_atTop 0,
    u.eventually (gt_mem_nhds (half_pos e))] with N f g l n q
  have b := abs_le.mp (f n q)
  change 1/(N:ℝ) < ε/2 at l
  rw [abs_le]
  constructor
  · linarith only [loam_compare N n,b.1,e]
  linarith only [glade_credit g n,b.2,l]

theorem glade_limit (p : CommonLaw μ) {D : ℕ → ℕ} (b : ∀ᶠ N in atTop, 2*N ≤ 5*2^(D N)) :
    Tendsto (fun N => loamValue N (D N)) atTop (𝓝 (opalValue μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [b,glade_total p (half_pos e)] with N h u
  rw [Real.dist_eq]
  exact (u _ h).trans_lt (half_lt_self e)

theorem glade_test {D : ℕ → ℕ} (b : ∀ᶠ N in atTop, 2*N ≤ 5*2^(D N)) :
    Tendsto (fun N => loamValue N (D N)) atTop (𝓝 0) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  obtain ⟨μ,p⟩ := common_law
  rw [← obstruction_zero_iff p]
  have i := event_nonneg p Set.Infinite
  have k := event_nonneg p OtherFork
  constructor
  · intro l
    have e := tendsto_nhds_unique (glade_limit p b) l
    unfold opalValue at e
    unfold obstruction
    linarith only [e,i,k]
  intro l
  have e : opalValue μ = 0 := by
    unfold opalValue
    unfold obstruction at l
    linarith only [l,i,k]
  exact e ▸ glade_limit p b

end CollatzConjecture.Ceiling.SharedArrowLimit
