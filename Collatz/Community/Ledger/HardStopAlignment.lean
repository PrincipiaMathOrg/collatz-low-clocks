import Collatz.Community.Ledger.FirstHardTail
import Collatz.Community.Ledger.PairMergeRate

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
First hard triples for the coupled Collatz callers.

Following Anton's first stops (n-980b285a20), Matthew Hart's use of the
classwise pair theorem (general ce66b8c5), and the finite experiment in
n-39eea30770. T is the shortcut. J counts all odd inputs, including at a
site where the map is modified.

* warp_offset and warp_triple_iff prove the deterministic transfer
  exactly. On hard z replace T by 2^(z+1)-1, which stays hard and
  increases strictly. A common hard label and any modified counted
  match force a counted match at the very first label.
* warp_sample gives the cost of replacing an infinite match query
  by one finite date on an arbitrary subevent. Only one marginal
  deadline and the two comparison errors are needed.
* warp_residue_rate and warp_off_rate give unconditional O(2^b/sqrt b)
  bounds for the date mismatches and the full first-hard mismatches
  inside any subset of the octave with y=9x-1. The latter counts
  mismatched dates or odd clocks even at coincident hard labels.
* warp_early_height uses the full b-bit odd count even after a stop.
  Together with FirstHardTail this gives the exponential estimate
  warp_quick_rate and the injection warp_off_count.

The relative comparison errors and the limiting independence in the
paper argument are separate inputs from Plasma AI L15458. This file
does not formalize that theorem or deduce a zero signed balance.
-/

namespace CollatzConjecture.Ceiling.HardStopAlignment
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail PairMergeRate
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

/-- The first n shortcuts from a word ending in n ones never go down. -/
lemma warp_ladder (b : 0 < m) (a : i ≤ n) :
    2^n*m-1 ≤ T^[i] (2^n*m-1) := by
  induction i generalizing n m with
  | zero => simp
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h : 0 < 2^n*m := by positivity
      have g : Odd (2^(n+1)*m-1) := by
        refine ⟨2^n*m-1, ?_⟩
        rw [pow_succ', mul_assoc]
        omega
      have r : T (2^(n+1)*m-1) = 2^n*(3*m)-1 := by
        have d := T_odd g
        rw [pow_succ', mul_assoc] at d ⊢
        rw [mul_left_comm (2^n) 3]
        omega
      rw [Function.iterate_succ_apply, r]
      apply le_trans _ (ih (m := 3*m) (n := n) (by omega) (by omega))
      rw [pow_succ', mul_assoc, mul_left_comm (2^n) 3]
      omega

lemma warp_mersenne (n : ℕ) : warpHard (2^n-1) := by
  intro i p
  have a : i ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (p.trans (Nat.sub_le ..))
  have b := warp_ladder (by decide : 0 < 1) a
  rw [mul_one] at b
  omega

end CollatzConjecture.Ceiling.HardStopAlignment

namespace CollatzConjecture.Ceiling.HardStopAlignment
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail PairMergeRate
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

/-- A fixed replacement at every hard site. The values reached there
increase strictly and are again hard. -/
noncomputable def warpNext (x : ℕ) :=
  if warpHard x then 2^(x+1)-1 else T x

lemma warpNext_off (a : ¬ warpHard x) : warpNext x = T x := ite_eq_right a

lemma warpNext_on (h : warpHard x) : x < warpNext x ∧ warpHard (warpNext x) := by
  rw [warpNext, ite_eq_left h]
  exact ⟨by have := Nat.lt_two_pow_self (n := x+1); omega, warp_mersenne _⟩

lemma warpNext_pos (a : 0 < x) : 0 < warpNext x := by
  by_cases b : warpHard x
  · exact a.trans (warpNext_on b).1
  rw [warpNext_off b,T]
  split
  · rename_i d
    obtain ⟨k,g⟩ := d
    omega
  · omega

lemma warpNext_iter (h : warpHard x) (t : ℕ) : warpHard (warpNext^[t] x) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (warpNext_on ih).2

lemma warpNext_strict (h : warpHard x) : StrictMono (fun i => warpNext^[i] x) := by
  apply strictMono_nat_of_lt_succ
  intro i
  simp only [Function.iterate_succ_apply']
  exact (warpNext_on (warpNext_iter h i)).1

end CollatzConjecture.Ceiling.HardStopAlignment

namespace CollatzConjecture.Ceiling.HardStopAlignment
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail PairMergeRate
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

/-- Count odd inputs, including the ones at modified sites. -/
noncomputable def warpJ : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => warpJ n x + warpNext^[n] x % 2

lemma warpJ_add (n m x : ℕ) :
    warpJ (n+m) x = warpJ n x + warpJ m (warpNext^[n] x) := by
  induction m with
  | zero => simp [warpJ]
  | succ m ih =>
    rw [← Nat.add_assoc,warpJ,ih,warpJ,Nat.add_comm n m,Function.iterate_add_apply,
      Nat.add_assoc]

lemma warpFirst.prefix_eq (h : warpFirst x t) (u : i ≤ t) :
    warpNext^[i] x = T^[i] x ∧ warpJ i x = shortcutOddCount i x := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',warpJ,
      shortcutOddCount_succ_last, a, b, warpNext_off (h.2 i u)]
    exact ⟨rfl,rfl⟩

end CollatzConjecture.Ceiling.HardStopAlignment

namespace CollatzConjecture.Ceiling.HardStopAlignment
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail PairMergeRate
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

/-- A common hard label forces both offset equations at every modified
meeting. No restriction on the sign of either difference. -/
theorem warp_offset (h : warpFirst x t) (k : warpFirst y s)
    (a : T^[t] x = T^[s] y) (b : warpNext^[i] x = warpNext^[j] y) :
    i+s = j+t ∧ warpJ i x + shortcutOddCount s y =
      warpJ j y + shortcutOddCount t x := by
  obtain ⟨u,v⟩ := warpFirst.prefix_eq h le_rfl
  obtain ⟨p,q⟩ := warpFirst.prefix_eq k le_rfl
  have g : i+s = j+t := by
    apply (warpNext_strict k.1).injective
    change warpNext^[i+s] (T^[s] y) = warpNext^[j+t] (T^[s] y)
    conv_lhs => rw [← a, ← u]
    rw [← p,← Function.iterate_add_apply,← Function.iterate_add_apply,
      show i+s+t=t+s+i by omega,show j+t+s=t+s+j by omega,
      Function.iterate_add_apply, Function.iterate_add_apply warpNext (t+s) j, b]
  have z := warpJ_add i (t+s) x
  have w := warpJ_add j (t+s) y
  rw [b, show i+(t+s)=t+(i+s) by omega, warpJ_add t (i+s),u,a,v,g] at z
  rw [show j+(t+s)=s+(j+t) by omega, warpJ_add s (j+t),p,q] at w
  exact ⟨g,by omega⟩

end CollatzConjecture.Ceiling.HardStopAlignment

namespace CollatzConjecture.Ceiling.HardStopAlignment
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail PairMergeRate
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

/-- The arithmetic of the first-label test, with j supplied by the
slope of the pair. -/
def warpTriple (d x t y s : ℕ) :=
  T^[t] x = T^[s] y ∧ t = s ∧ shortcutOddCount t x = shortcutOddCount s y + d

def warpMatch (d x y : ℕ) :=
  ∃ i : ℕ, warpNext^[i] x = warpNext^[i] y ∧ warpJ i x = warpJ i y + d

theorem warp_triple_iff (h : warpFirst x t) (k : warpFirst y s) :
    warpTriple d x t y s ↔ T^[t] x = T^[s] y ∧ warpMatch d x y := by
  constructor
  · rintro ⟨a,rfl,v⟩
    refine ⟨a,t,?_⟩
    rw [(warpFirst.prefix_eq h le_rfl).1,(warpFirst.prefix_eq h le_rfl).2,
      (warpFirst.prefix_eq k le_rfl).1,(warpFirst.prefix_eq k le_rfl).2]
    exact ⟨a,v⟩
  · rintro ⟨a,i,b,c⟩
    obtain ⟨u,v⟩ := warp_offset h k a b
    exact ⟨a,by omega,by omega⟩

lemma warpAligned_later (h : Aligned d i x y) (a : i ≤ n) : Aligned d n x y := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨u,v⟩ := h
  unfold Aligned
  rw [shortcutOddCount_add,shortcutOddCount_add,Nat.add_comm i r,
    Function.iterate_add_apply,Function.iterate_add_apply,u,v]
  exact ⟨rfl,by omega⟩

lemma warpTriple.aligned (h : warpTriple d x t y s) (a : t ≤ n) : Aligned d n x y := by
  rcases h with ⟨g,rfl,b⟩
  exact warpAligned_later ⟨g.symm,b⟩ a

end CollatzConjecture.Ceiling.HardStopAlignment

namespace CollatzConjecture.Ceiling.HardStopAlignment
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail PairMergeRate
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

/-- The two comparison errors from the relative pair theorem. -/
def warpLost (d x t y s : ℕ) :=
  (∃ i : ℕ, Aligned d i x y) ∧ (T^[t] x ≠ T^[s] y ∨ ¬ warpMatch d x y)

/-- Every spurious finite mismatch is charged either to a comparison
error or to the first hard date on the x arm alone. -/
theorem warp_filter (h : warpFirst x t) (k : warpFirst y s)
    (a : ∃ i : ℕ, Aligned d i x y) (b : ¬ Aligned d n x y) :
    warpLost d x t y s ∨ n < t := by
  rcases lt_or_ge n t with u|u
  · exact Or.inr u
  left
  refine ⟨a,?_⟩
  by_cases e : T^[t] x = T^[s] y
  · exact Or.inr fun v => b (((warp_triple_iff h k).mpr ⟨e,v⟩).aligned u)
  · exact Or.inl e

lemma warp_any_triple (h : warpFirst x t) (k : warpFirst y s)
    (a : ¬ warpLost d x t y s) :
    (∃ i : ℕ, Aligned d i x y) ↔ warpTriple d x t y s := by
  constructor
  · intro b
    rw [warp_triple_iff h k]
    exact ⟨Classical.byContradiction fun e => a ⟨b,Or.inl e⟩,Classical.byContradiction fun e => a ⟨b,Or.inr e⟩⟩
  · intro b
    exact ⟨t,b.aligned le_rfl⟩

end CollatzConjecture.Ceiling.HardStopAlignment

namespace CollatzConjecture.Ceiling.HardStopAlignment
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail PairMergeRate
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

/-- A finite-sample error bound, uniform over the chosen subevent.
S may enforce a residue class, a common-stem test, or any combination. -/
theorem warp_sample (X Y t s : ℕ → ℕ)
    (h : ∀ i ∈ S, warpFirst (X i) (t i)) (k : ∀ i ∈ S, warpFirst (Y i) (s i))
    (d n : ℕ) :
    let q := #{i ∈ S | ¬ ∃ j : ℕ, Aligned d j (X i) (Y i)}
    let r := #{i ∈ S | ¬ Aligned d n (X i) (Y i)}
    let e := #{i ∈ S | warpLost d (X i) (t i) (Y i) (s i)}
    let a := #{i ∈ S | n < t i}
    q ≤ r ∧ r ≤ q + e + a := by
  dsimp only
  constructor
  · apply card_le_card
    intro i p
    obtain ⟨u,v⟩ := mem_filter.mp p
    exact mem_filter.mpr ⟨u,fun w => v ⟨n,w⟩⟩
  apply le_trans _ (Nat.add_le_add_right (card_union_le _ _) _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i p
  obtain ⟨u,v⟩ := mem_filter.mp p
  by_cases b : ∃ j : ℕ, Aligned d j (X i) (Y i)
  · rcases warp_filter (h i u) (k i u) b v with z | z
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨u,z⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨u,z⟩)
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨u,b⟩))

end CollatzConjecture.Ceiling.HardStopAlignment

namespace CollatzConjecture.Ceiling.HardStopAlignment
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail PairMergeRate
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

/-- The actual pairs on an arbitrary subset of one octave, indexed
from zero. -/
noncomputable def warpResidue (b n : ℕ) (S : Finset ℕ) :=
  S.filter fun i => ¬ Aligned 2 n (2^b+i) (9*(2^b+i)-1)

lemma warp_octave (u : b ≤ n) (p : S ⊆ range (2^b)) :
    ((warpResidue b n S).card : ℝ) ≤ unpaired 2 b (2^b) (9*2^b-1) := by
  let G := fun i : ℕ => ¬ Aligned 2 b (2^b+i) (9*2^b-1+3^2*i)
  have a : warpResidue b n S ⊆ (range (2^b)).filter G := by
    intro i h
    obtain ⟨r,s⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨p r,?_⟩
    intro q
    apply s
    have d : 0 < (2:ℕ)^b := by positivity
    rw [show 9*(2^b+i)-1=9*2^b-1+3^2*i by norm_num; omega]
    exact warpAligned_later q u
  have g : ((warpResidue b n S).card : ℝ) ≤ (((range (2^b)).filter G).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card a)
  refine g.trans_eq ?_
  change _ = ∑ i ∈ range (2^b), bitMark (G i)
  unfold bitMark
  calc
    _ = ∑ _i ∈ (range (2^b)).filter G, (1:ℝ) := by simp
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases h : G i
      · rw [ite_eq_left h]
        exact (ite_eq_left h).symm
      · rw [ite_eq_right h]
        exact (ite_eq_right h).symm

end CollatzConjecture.Ceiling.HardStopAlignment

namespace CollatzConjecture.Ceiling.HardStopAlignment
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail PairMergeRate
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

/-- An unconditional finite bound for the actual date test in
n-39eea30770, for every date from b onwards. -/
theorem warp_residue_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ b n : ℕ, b ≤ n → ∀ S : Finset ℕ, S ⊆ range (2^b) →
      Real.sqrt ((b:ℝ)+1) * (warpResidue b n S).card ≤ B * (2:ℝ)^b := by
  obtain ⟨C,c,f⟩ := affine_block_rate
  refine ⟨C*3,by linarith,?_⟩
  intro b n a S u
  have p : 0 < (2:ℕ)^b := by positivity
  have z : relation 2 (-9) (2^b) (9*2^b-1) := by
    unfold relation
    omega
  have e := f 2 b (2^b) (9*2^b-1) 0 (-9) z (by decide)
  refine (mul_le_mul_of_nonneg_left (warp_octave a u) (by positivity)).trans ?_
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Real.sqrt_zero,add_zero,
    show (1:ℝ)+2=3 by norm_num] using e

end CollatzConjecture.Ceiling.HardStopAlignment

namespace CollatzConjecture.Ceiling.HardStopAlignment
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail PairMergeRate
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

/-- A stop by the end of the first fair block is already high if
there are many odd inputs in that block, including after the stop. -/
lemma warp_early_height (a : 2^b ≤ x) (h : t ≤ b) :
    2^shortcutOddCount b x ≤ T^[t] x := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  have v := (shortcut_affine_bounds x t).1
  rw [odds_count] at v
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^t)
  rw [shortcutOddCount_add,pow_add (2:ℕ) (shortcutOddCount t x)]
  calc
    _ ≤ 2^t * (3^shortcutOddCount t x * 2^i) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
        (Nat.pow_le_pow_right (by decide) (shortcutOddCount_le ..)))
    _ = 3^shortcutOddCount t x * 2^(t+i) := by rw [pow_add, mul_left_comm]
    _ ≤ 3^shortcutOddCount t x * x := Nat.mul_le_mul_left _ a
    _ ≤ 2^t*T^[t] x := v

end CollatzConjecture.Ceiling.HardStopAlignment

namespace CollatzConjecture.Ceiling.HardStopAlignment
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail PairMergeRate
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

lemma warp_few_odds (p : S ⊆ range (2^b*R))
    (h : ∀ x ∈ S, shortcutOddCount b x ≤ i) :
    (S.card:ℝ) ≤ R * (3/2:ℝ)^b * 2^i := by
  calc
    _ = ∑ _x ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ S, (1/2:ℝ)^shortcutOddCount b x * 2^i := by
      apply sum_le_sum
      intro x u
      rw [one_div, inv_pow, ← div_eq_inv_mul, one_le_div (by positivity)]
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (h x u))
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (sum_le_sum_of_subset_of_nonneg p (fun _ _ _ => by positivity)).trans_eq ?_
      rw [sum_shortcutOddCount_pow_dyadic,nsmul_eq_mul,
        show (1:ℝ)+1/2=3/2 by norm_num]

lemma warp_light_scale (a : 932*k ≤ b) :
    (3/2:ℝ)^b * 2^(233*k) ≤ (2:ℝ)^b * (9/10)^b := by
  have p : (2:ℝ)^(233*k) ≤ (6/5:ℝ)^b :=
    calc
      _ ≤ ((6/5:ℝ)^4)^(233*k) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [← mul_pow, show (2:ℝ)*(9/10)=3/2*(6/5) by norm_num, mul_pow]
  exact mul_le_mul_of_nonneg_left p (by positivity)

end CollatzConjecture.Ceiling.HardStopAlignment

namespace CollatzConjecture.Ceiling.HardStopAlignment
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail PairMergeRate
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

def warpQuick (b x : ℕ) := ∃ i ≤ b, warpFirst x i

/-- An exponential bound through the end of one full binary block.
The range multiplier R may cover both arms simultaneously. -/
theorem warp_quick_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ (b k R : ℕ) (S : Finset ℕ), 932*k ≤ b →
      S ⊆ Ico (2^b) (2^b*R) → (∀ x ∈ S, warpQuick b x) →
      (S.card:ℝ) ≤ R * 2^b * ((9/10)^b + B*warpRate^k) := by
  obtain ⟨B,h,f⟩ := warp_hard_tail
  refine ⟨B,h,?_⟩
  intro b k R S a p v
  let G := fun x => shortcutOddCount b x ≤ 233*k
  have u : S.filter G ⊆ range (2^b*R) := by
    intro x g
    exact mem_range.mpr (mem_Ico.mp (p (mem_filter.mp g).1)).2
  have c := warp_few_odds (i := 233*k) u (fun _ g => (mem_filter.mp g).2)
  rw [mul_assoc] at c
  have d := c.trans (mul_le_mul_of_nonneg_left (warp_light_scale a) (by positivity))
  let A := S.filter fun x => ¬ G x
  have w : A ⊆ Icc 1 (2^b*R) := by
    intro x g
    obtain ⟨l,r⟩ := mem_Ico.mp (p (mem_filter.mp g).1)
    exact mem_Icc.mpr ⟨le_trans (by positivity : 0 < (2:ℕ)^b) l,r.le⟩
  have e : ∀ x ∈ A, ∃ t, warpFirst x t ∧ warpBlock k ≤ T^[t] x := by
    intro x g
    obtain ⟨l,r⟩ := mem_filter.mp g
    obtain ⟨t,tb,y⟩ := v x l
    have q := warp_early_height (mem_Ico.mp (p l)).1 tb
    exact ⟨t,y,le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (le_of_not_ge r)) q⟩
  have z := f k _ A w e
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at z
  have j : (S.card:ℝ) = (S.filter G).card + (A.card:ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=S) G).symm
  rw [j]
  exact (add_le_add d z).trans_eq (by ring)

end CollatzConjecture.Ceiling.HardStopAlignment

namespace CollatzConjecture.Ceiling.HardStopAlignment
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail PairMergeRate
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

lemma warpFirst.uniqueness (h : warpFirst x t) (k : warpFirst x s) : t = s := by
  rcases lt_trichotomy t s with u|u|u
  · exact (k.2 t u h.1).elim
  · exact u
  · exact (h.2 s u k.1).elim

lemma warpFirst.restart (h : warpFirst x (b+t)) : warpFirst (T^[b] x) t := by
  constructor
  · rw [← Function.iterate_add_apply, Nat.add_comm]
    exact h.1
  · intro j a
    rw [← Function.iterate_add_apply]
    exact h.2 _ (by omega)

lemma warpTriple.before (h : warpFirst x t) (k : warpFirst y s)
    (u : b ≤ t) (v : b ≤ s) (a : Aligned d b x y) : warpTriple d x t y s := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le u
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le v
  obtain ⟨e,g⟩ := a
  change T^[b] y = T^[b] x at e
  have p := warpFirst.restart k
  rw [e] at p
  have r := warpFirst.uniqueness (warpFirst.restart h) p
  subst j
  unfold warpTriple
  rw [shortcutOddCount_add, shortcutOddCount_add, Nat.add_comm b i,
    Function.iterate_add_apply,Function.iterate_add_apply,e,g]
  change _ ∧ _ ∧ _ + shortcutOddCount i (T^[b] x) =
    _ + shortcutOddCount i (T^[b] y) + d
  rw [e]
  exact ⟨rfl,rfl,by omega⟩

end CollatzConjecture.Ceiling.HardStopAlignment

namespace CollatzConjecture.Ceiling.HardStopAlignment
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail PairMergeRate
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

/-- Failure of the three equalities at the two first hard sites. -/
def warpOff (d x y : ℕ) :=
  ∃ t s, warpFirst x t ∧ warpFirst y s ∧ ¬warpTriple d x t y s

lemma warpOff.split (h : warpOff d x y) (a : Aligned d b x y) :
    warpQuick b x ∨ warpQuick b y := by
  obtain ⟨t,s,u,v,z⟩ := h
  rcases le_total t b with e|e
  · exact Or.inl ⟨t,e,u⟩
  rcases le_total s b with g|g
  · exact Or.inr ⟨s,g,v⟩
  exact (z (warpTriple.before u v e g a)).elim

noncomputable def warpOffSet (b : ℕ) (S : Finset ℕ) :=
  S.filter fun i => warpOff 2 (2^b+i) (9*(2^b+i)-1)

noncomputable def warpCheap (b : ℕ) :=
  (Ico (2^b) (2^b*18)).filter (warpQuick b)

lemma warp_off_count (p : S ⊆ range (2^b)) :
    (warpOffSet b S).card ≤ (warpResidue b b S).card + (warpCheap b).card := by
  let f := fun i : ℕ => if warpQuick b (2^b+i) then 2^b+i else 9*(2^b+i)-1
  let U := warpOffSet b S \ warpResidue b b S
  have a {i} (u : i ∈ U) : i < 2^b ∧
      (warpQuick b (2^b+i) ∨ warpQuick b (9*(2^b+i)-1)) := by
    obtain ⟨v,w⟩ := mem_sdiff.mp u
    obtain ⟨r,s⟩ := mem_filter.mp v
    exact ⟨mem_range.mp (p r),s.split (Classical.byContradiction fun z =>
      w (mem_filter.mpr ⟨r,z⟩))⟩
  have l : 0 < (2:ℕ)^b := by positivity
  have c : U.image f ⊆ warpCheap b := by
    intro x h
    obtain ⟨i,u,rfl⟩ := mem_image.mp h
    obtain ⟨v,w⟩ := a u
    apply mem_filter.mpr
    unfold f
    split
    · exact ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by assumption⟩
    · exact ⟨mem_Ico.mpr ⟨by omega,by omega⟩,w.resolve_left (by assumption)⟩
  have e : Set.InjOn f U := by
    intro i r j s
    have := (a r).1
    have := (a s).1
    unfold f
    split <;> split <;> omega
  have v := card_le_card c
  rw [card_image_of_injOn e] at v
  have w : (warpOffSet b S).card ≤ ((warpResidue b b S) ∪ U).card := by
    apply card_le_card
    intro i h
    by_cases q : i ∈ warpResidue b b S
    · exact mem_union_left _ q
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,q⟩)
  exact w.trans ((card_union_le _ _).trans (Nat.add_le_add_left v _))

end CollatzConjecture.Ceiling.HardStopAlignment

namespace CollatzConjecture.Ceiling.HardStopAlignment
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail PairMergeRate
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

lemma warp_geom (p : 0 ≤ C) (h : C < 1) (k : ℕ) :
    (k+1:ℝ)*C^k ≤ 1/(1-C) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_add,pow_zero,mul_one]
    rw [one_le_div (by linarith)]
    linarith
  | succ k ih =>
    have u := mul_le_mul_of_nonneg_right ih p
    have v := pow_le_one₀ p h.le (n:=k+1)
    have e : 1/(1-C)*C+1 = 1/(1-C) := by
      have z : 1-C ≠ 0 := by linarith
      field_simp
      ring
    calc
      _ = ((k+1:ℝ)*C^k)*C+C^(k+1) := by push_cast; ring
      _ ≤ _ := (add_le_add u v).trans_eq e

lemma warp_sqrt_pay (p : 0 ≤ C) (h : C < 1) (a : b < 932*(k+1)) :
    Real.sqrt ((b:ℝ)+1)*C^k ≤ 932*(1/(1-C)) := by
  have b1 : Real.sqrt ((b:ℝ)+1) ≤ (b:ℝ)+1 := by
    have u := Real.sq_sqrt (show 0 ≤ (b:ℝ)+1 by positivity)
    nlinarith [Nat.cast_nonneg (α:=ℝ) b]
  have v : (b:ℝ)+1 ≤ 932*((k:ℝ)+1) := by exact_mod_cast a
  exact (mul_le_mul_of_nonneg_right (b1.trans v) (pow_nonneg p k)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (warp_geom p h k) (by norm_num))

end CollatzConjecture.Ceiling.HardStopAlignment

namespace CollatzConjecture.Ceiling.HardStopAlignment
open Finset Filter Topology InvariantDensity TaoDensity FirstHardTail PairMergeRate
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

set_option maxRecDepth 4096 in
/-- Unconditional upper at the square-root scale on the mismatch
of the full first-hard triples. This includes coincident hard labels. -/
theorem warp_off_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ (b : ℕ) (S : Finset ℕ), S ⊆ range (2^b) →
      Real.sqrt ((b:ℝ)+1) * (warpOffSet b S).card ≤ B * (2:ℝ)^b := by
  obtain ⟨B,h,u⟩ := warp_quick_rate
  obtain ⟨C,c,d⟩ := warp_residue_rate
  have y := sub_pos.mpr warpRate_small
  refine ⟨C + 18*(10+B*(932*(1/(1-warpRate)))),by positivity,?_⟩
  intro b S p
  let k := b / 932
  have a : 932*k ≤ b := by unfold k; omega
  have v := warp_sqrt_pay (b:=b) warpRate_pos.le warpRate_small
    (by unfold k; omega : b < 932*(k+1))
  have g : Real.sqrt ((b:ℝ)+1)*(9/10)^b ≤ 10 := by
    have z := Real.sq_sqrt (show 0 ≤ (b:ℝ)+1 by positivity)
    have e : Real.sqrt ((b:ℝ)+1) ≤ (b:ℝ)+1 := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) b]
    exact (mul_le_mul_of_nonneg_right e (by positivity)).trans
      ((warp_geom (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num) b).trans_eq (by norm_num))
  have w := u b k 18 (warpCheap b) a (filter_subset ..) (fun _ z => (mem_filter.mp z).2)
  rw [Nat.cast_ofNat] at w
  have q : ((warpOffSet b S).card : ℝ) ≤
      (warpResidue b b S).card + ((warpCheap b).card:ℝ) := by
    exact_mod_cast warp_off_count p
  refine (mul_le_mul_of_nonneg_left q (by positivity)).trans ?_
  rw [mul_add,add_mul]
  refine add_le_add (d b b le_rfl S p) ?_
  refine (mul_le_mul_of_nonneg_left w (by positivity)).trans ?_
  calc
    _ = 18 * (Real.sqrt ((b:ℝ)+1)*(9/10)^b +
        B * (Real.sqrt ((b:ℝ)+1)*warpRate^k)) * (2:ℝ)^b := by ring
    _ ≤ _ := by gcongr

end CollatzConjecture.Ceiling.HardStopAlignment
