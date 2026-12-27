import Collatz.Community.Ledger.RecordedParentMovement
import Collatz.Community.Ledger.SharedArrowLimit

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
# The two tails of the recording clock for signed rows

For each depth n pool n arrows until 8 from each input in [N,2*N).
Use the integer torchRow. Sum absolute changes of the rows over all
targets and every consecutive pair in any increasing list of depths.

* If the last depth n satisfies 2^(20*j)*2^n <= 2*N, the sum is
  at most C*N^2/2^j for an absolute C and every j >= 1. This follows
  from CommonOrbitTwentieth, as there are no recorded sources below
  2^(20*j). See summit_all, summit_early, summit_price_bound.
* If the first depth n satisfies 2*N <= 5*2^n, the sum is o(N^2)
  uniformly over all lists, independently of length and spacing.
  See bastion_value and bastion_total. The potential from
  RecordedParentMovement is twice the agreement on any vertex
  less the agreement at a missing source other than 8.

These are accumulated bounds. The unresolved magnitude of the
agreement after opening remains a separate question.
-/

namespace CollatzConjecture.Ceiling.RecordedParentWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit RecordedParentMovement SharedArrowLimit CommonOrbitTwentieth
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

def BastionLate (K : ℕ) (s : Set ℕ) := s.Nonempty ∧ ∀ z ∈ s, K ≤ z

lemma bastion_late (x y : ℕ) :
    ∀ᶠ K in atTop, ¬BastionLate K (Common x y) := by
  by_cases q : (Common x y).Nonempty
  · obtain ⟨z,p⟩ := q
    filter_upwards [eventually_gt_atTop z] with K l h
    exact l.not_ge (h.2 z p)
  exact Eventually.of_forall fun _ h => q h.1

def BastionLost (K N n x : ℕ) := reachesTarget 3 x ∨ RubyLoss (K+9) N n x

lemma bastion_read (r : x ∈ Ico N (2*N)) (g : 4 < N) (q : 2*N ≤ 5*2^n)
    (b : ¬BastionLost K N n x) (t : z ∉ torchHome) (p : reachesTarget z x) (l : z < K+9) :
    RubyWalk (onyxSources N n) x z :=
  torch_read r (by omega) t q (fun h => b (Or.inl h))
    (by_contra fun a => b (Or.inr ⟨z,l,p,a⟩))

lemma bastion_visible (r : x ∈ Ico N (2*N)) (s : y ∈ Ico N (2*N))
    (g : 4 < N) (q : 2*N ≤ 5*2^n) (p : (Common x y).Nonempty) :
    CairnMeet (onyxSources N n) x y ∨
    BastionLate K (Common x y) ∨ BastionLost K N n x ∨ BastionLost K N n y := by
  by_cases b : BastionLost K N n x
  · exact Or.inr (Or.inr (Or.inl b))
  by_cases c : BastionLost K N n y
  · exact Or.inr (Or.inr (Or.inr c))
  by_cases u : ∀ z ∈ Common x y, K ≤ z
  · exact Or.inr (Or.inl ⟨p,u⟩)
  push Not at u
  obtain ⟨z,⟨i,j⟩,l⟩ := u
  left
  by_cases h : z ∈ torchHome
  · have a := (torch_hit h (g.trans_le (mem_Ico.mp r).1)).mp i
    have d := (torch_hit h (g.trans_le (mem_Ico.mp s).1)).mp j
    exact ⟨8,bastion_read r g q b (by decide) a (by omega),
      bastion_read s g q c (by decide) d (by omega)⟩
  exact ⟨z,bastion_read r g q b h i (by omega),bastion_read s g q c h j (by omega)⟩

end CollatzConjecture.Ceiling.RecordedParentWindow

namespace CollatzConjecture.Ceiling.RecordedParentWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit RecordedParentMovement SharedArrowLimit CommonOrbitTwentieth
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

lemma bastion_rate (N n : ℕ) :
    rubyRate N (CairnMeet (onyxSources N n)) = ((cairnAll N n).card:ℝ)/(N:ℝ)^2 := by
  let I := Ico N (2*N)
  have t : cairnAll N n =
      (I ×ˢ I).filter (fun p => CairnMeet (onyxSources N n) p.1 p.2) := by
    ext ⟨x,y⟩
    rw [cairn_all,mem_filter,mem_product]
    exact and_assoc.symm
  rw [rubyRate,rubyArea,t,← sum_boole,sum_product,sum_comm]
  rfl

lemma bastion_floor (g : 4 < N) (q : 2*N ≤ 5*2^n) (K : ℕ) :
    rubyRate N (fun x y => (Common x y).Nonempty) ≤
    rubyRate N (CairnMeet (onyxSources N n)) +
      rubyRate N (fun x y => BastionLate K (Common x y)) +
      2*(onyxMean N (reachesTarget 3) + onyxMean N (RubyLoss (K+9) N n)) := by
  let L := BastionLost K N n
  let A (x y : ℕ) := BastionLate K (Common x y)
  have f : rubyRate N (fun x y => L x ∨ L y) ≤
      rubyRate N (fun x _ => L x) + rubyRate N (fun _ y => L y) :=
    ruby_union fun _ _ _ _ => id
  have t : 0 < N := by omega
  rw [ruby_left t,ruby_right t] at f
  have b : rubyRate N (fun x y => A x y ∨ L x ∨ L y) ≤
      rubyRate N A + rubyRate N (fun x y => L x ∨ L y) :=
    ruby_union fun _ _ _ _ => id
  have c : rubyRate N (fun x y => (Common x y).Nonempty) ≤
      rubyRate N (CairnMeet (onyxSources N n)) + rubyRate N (fun x y => A x y ∨ L x ∨ L y) :=
    ruby_union fun _ u _ v => bastion_visible u v g q
  have z : onyxMean N L ≤ onyxMean N (reachesTarget 3) + onyxMean N (RubyLoss (K+9) N n) :=
    onyx_combine fun _ _ => id
  change _ ≤ rubyRate N (CairnMeet (onyxSources N n)) + rubyRate N A + _
  linarith only [f,b,c,z]

end CollatzConjecture.Ceiling.RecordedParentWindow

namespace CollatzConjecture.Ceiling.RecordedParentWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit RecordedParentMovement SharedArrowLimit CommonOrbitTwentieth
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

theorem bastion_all (p : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 2*N ≤ 5*2^n →
      |((cairnAll N n).card:ℝ)/(N:ℝ)^2 - μ Set.Nonempty| ≤ ε := by
  obtain ⟨f,z⟩ := density_list
  have v : 0 < ε/6 := by positivity
  obtain ⟨K,b⟩ := ruby_tail BastionLate bastion_late v
  filter_upwards [eventually_gt_atTop 4,eventually_ge_atTop K,ruby_loss (K+9) 5 v,
    onyx_high z 3 v,ruby_sample p v] with N g u l w t n q
  rw [← bastion_rate,abs_le]
  have r := abs_le.mp (t Set.Nonempty)
  have a := b N u K le_rfl
  have d : rubyRate N (CairnMeet (onyxSources N n)) ≤
      rubyRate N (fun x y => (Common x y).Nonempty) := by
    refine ruby_rate_order ?_
    rintro x _ y _ ⟨i,j,k⟩
    exact ⟨i,j.reach,k.reach⟩
  rw [topaz_three z] at w
  constructor
  · linarith only [r.1,bastion_floor g q K,a,l n q,w]
  linarith only [r.2,d,e]

noncomputable def bastionValue (N n : ℕ) :=
  2*(((cairnAll N n).card:ℝ)/(N:ℝ)^2) - (cairnFlux N n:ℝ)/(N:ℝ)^2

lemma bastion_value (p : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 2*N ≤ 5*2^n →
      |bastionValue N n - (2*μ Set.Nonempty - μ Set.Infinite)| ≤ ε := by
  have v : 0 < ε/3 := by positivity
  filter_upwards [bastion_all p v,glade_high p v] with N b l n q
  have z := l n q
  rw [glade_stops] at z
  have t := abs_le.mp z
  have u := abs_le.mp (b n q)
  simp only [bastionValue,cairnFlux,Nat.cast_sum,Nat.cast_pow]
  rw [abs_le]
  constructor <;> linarith only [t.1,t.2,u.1,u.2]

end CollatzConjecture.Ceiling.RecordedParentWindow

namespace CollatzConjecture.Ceiling.RecordedParentWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit RecordedParentMovement SharedArrowLimit CommonOrbitTwentieth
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

lemma bastion_chain (N : ℕ) (u : Monotone D) (L : ℕ) (U : ℕ → Finset ℕ) :
    ((∑ i ∈ range L, cairnCost N (D i) (D (i+1)) (U i):ℕ):ℝ)/(N:ℝ)^2 ≤
      bastionValue N (D L) - bastionValue N (D 0) := by
  have t := (Nat.cast_le (α:=ℝ)).mpr (cairn_chain N u L U)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at t
  have h := div_le_div_of_nonneg_right t (sq_nonneg (N:ℝ))
  simp only [add_div,mul_div_assoc] at h
  unfold bastionValue
  linarith only [h]

/-- No limit on the number, heights, or spacings of later dates.
Even their *accumulated* absolute movement tends to zero after
the opening depth. The lists may vary with the comparisons. -/
theorem bastion_total (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ D : ℕ → ℕ, Monotone D → 2*N ≤ 5*2^(D 0) →
      ∀ L : ℕ, ∀ U : ℕ → Finset ℕ,
      ((∑ i ∈ range L, cairnCost N (D i) (D (i+1)) (U i):ℕ):ℝ)/(N:ℝ)^2 ≤ ε := by
  obtain ⟨μ,p⟩ := common_law
  filter_upwards [bastion_value p (half_pos e)] with N v D u q L U
  have t : 2*N ≤ 5*2^(D L) :=
    q.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (u (Nat.zero_le L))))
  have b := abs_le.mp (v _ t)
  have f := abs_le.mp (v _ q)
  exact (bastion_chain N u L U).trans (by linarith only [b.2,f.1])

end CollatzConjecture.Ceiling.RecordedParentWindow

namespace CollatzConjecture.Ceiling.RecordedParentWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit RecordedParentMovement SharedArrowLimit CommonOrbitTwentieth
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

lemma summit_price (N n : ℕ) :
    onyxScan N n ^ 2 + basaltSquare N n ≤ (cairnAll N n).card := by
  let L := wickWindow N n
  have v : Set.PairwiseDisjoint (↑L : Set ℕ) (cairnRoots N n) :=
    fun _ _ _ _ => cairn_disjoint N n
  have b : L.biUnion (cairnRoots N n) ⊆ cairnAll N n := by
    refine biUnion_subset.mpr ?_
    rintro z _ ⟨x,y⟩ h
    obtain ⟨a,t,u⟩ := cairn_roots.mp h
    exact cairn_all.mpr ⟨a,t,z,u.1,u.2.1⟩
  have w := card_le_card b
  rw [card_biUnion v] at w
  simpa only [cairn_price,L,wick_plus] using w

lemma summit_flux (N n : ℕ) : cairnFlux N n ≤ (cairnAll N n).card := by
  have t := summit_price N n
  unfold basaltSquare at t
  unfold cairnFlux
  omega

lemma summit_total (N : ℕ) (u : Monotone D) (L : ℕ) (U : ℕ → Finset ℕ) :
    (∑ i ∈ range L, cairnCost N (D i) (D (i+1)) (U i)) ≤
      2*(cairnAll N (D L)).card := by
  have t := cairn_chain N u L U
  have s := summit_flux N (D 0)
  omega

end CollatzConjecture.Ceiling.RecordedParentWindow

namespace CollatzConjecture.Ceiling.RecordedParentWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit RecordedParentMovement SharedArrowLimit CommonOrbitTwentieth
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

lemma summit_cut (b : 0 < H) (q : H*2^n ≤ 2*N)
    (v : CairnMeet (onyxSources N n) x y) : ¬ CutPair (H-1) (H-1) x y := by
  rintro ⟨i,j,e,_,t⟩
  obtain ⟨z,⟨a,r,u⟩,k,s,_⟩ := v
  obtain ⟨_,_,l,_⟩ := cell_iff.mp e
  have g : i < a := (t a k (r.trans s.symm)).1
  have h := q.trans (onyx_source ((onyx_sources N n _).mp (u i g)))
  exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))

theorem summit_all :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, 1 ≤ j → ∀ N n : ℕ, 2^(20*j)*2^n ≤ 2*N →
      ((cairnAll N n).card:ℝ) ≤ B/2^j*(N:ℝ)^2 := by
  obtain ⟨B,h,v⟩ := crag_common
  refine ⟨4*B,by positivity,?_⟩
  intro j u N n q
  have s : 2^(20*j) ≤ 2*N :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans q
  obtain ⟨E,p,w⟩ := v j u (2*N) s
  have g : 0 < N := by
    have : 0 < 2^(20*j) := by positivity
    omega
  have d : Ico N (2*N) ⊆ Icc 1 (2*N) :=
    fun a i => mem_Icc.mpr ⟨g.trans_le (mem_Ico.mp i).1,(mem_Ico.mp i).2.le⟩
  have t : cairnAll N n ⊆ E := by
    rintro ⟨x,y⟩ a
    obtain ⟨i,k,r⟩ := cairn_all.mp a
    by_contra b
    exact summit_cut (by positivity) q r (w x (d i) y (d k) b _ le_rfl _ le_rfl)
  refine ((Nat.cast_le.mpr (card_le_card t)).trans p).trans_eq ?_
  push_cast
  ring

end CollatzConjecture.Ceiling.RecordedParentWindow

namespace CollatzConjecture.Ceiling.RecordedParentWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit RecordedParentMovement SharedArrowLimit CommonOrbitTwentieth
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

/-- Exponentially little movement at the early dates, with an
absolute constant. The sum covers an arbitrary increasing schedule
from depth zero through the stated endpoint. -/
theorem summit_early :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, 1 ≤ j → ∀ N : ℕ, ∀ D : ℕ → ℕ, Monotone D →
      ∀ L : ℕ, 2^(20*j)*2^(D L) ≤ 2*N → ∀ U : ℕ → Finset ℕ,
      ((∑ i ∈ range L, cairnCost N (D i) (D (i+1)) (U i):ℕ):ℝ) ≤
        B/2^j*(N:ℝ)^2 := by
  obtain ⟨B,h,v⟩ := summit_all
  refine ⟨2*B,by positivity,?_⟩
  intro j u N D b L q U
  have t := (Nat.cast_le (α:=ℝ)).mpr (summit_total N b L U)
  rw [Nat.cast_mul,Nat.cast_ofNat] at t
  refine t.trans ((mul_le_mul_of_nonneg_left (v j u N _ q)
    (show (0:ℝ) ≤ 2 by norm_num)).trans_eq ?_)
  ring

theorem summit_price_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, 1 ≤ j → ∀ N n : ℕ, 2^(20*j)*2^n ≤ 2*N →
      (onyxScan N n:ℝ)^2 + (basaltSquare N n:ℝ) ≤ B/2^j*(N:ℝ)^2 := by
  obtain ⟨B,h,v⟩ := summit_all
  refine ⟨B,h,?_⟩
  intro j u N n q
  exact le_trans (by exact_mod_cast summit_price N n) (v j u N n q)

end CollatzConjecture.Ceiling.RecordedParentWindow
