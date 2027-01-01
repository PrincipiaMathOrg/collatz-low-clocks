import Collatz.Community.Ledger.AdaptivePrefixLabels
import Collatz.Community.Ledger.EntranceSampleMaximal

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
# Two errors of replacing a first payment by a terminal readout

In the ordinary graph through N sample 1 through R, with R <= N.
Keep the starts that stay inside through j shortcuts. Use the first
payment of the endpoint after a further t shortcuts as a proxy for
the first payment of the start. Give no label if the endpoint is
outside or has no payment.

Each lost true payment at z starts within 2*(j+t) ordinary predecessor
steps of z. There are at most 3^(2*(j+t)) such starts for each z
and at most R in total. Added payments come from later peaks only.
For 2^(j+t) <= R their total count is at most 240*(39/40)^j*R by
the dyadic parity moment of DiagonalVisibility.

For j=200*d and 2^(8*d+4*(200*d+t)) <= R, kasha_cost bounds the two
sums of squared counts over labels by R^2 / (d^4*9^d) for losses
and 240^2 times that for additions, in denominator-free form.
This accounts for the two exceptional sets in n-8dce2e2c66.
-/

namespace CollatzConjecture.Ceiling.EntranceReadoutErrors
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels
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

variable {W₀ : ℕ → ℕ → Prop}

noncomputable def kashaPeak (N R i : ℕ) :=
  (Icc 1 R).filter fun x => N < 2*(T^[i] x)

noncomputable def kashaLate (N R j t : ℕ) :=
  (Ico j (t+1)).biUnion (kashaPeak N R)

lemma kasha_need (n : R ≤ N) (s : 2^i ≤ R) (l : x ∈ kashaPeak N R i) :
    2^i ≤ 8*3^shortcutOddCount i x := by
  obtain ⟨v,h⟩ := mem_filter.mp l
  have g := (mem_Icc.mp v).2
  have b : 0 < T^[i] x := by omega
  have a := (shortcut_affine_bounds x i).2
  rw [odds_count] at a
  apply Nat.le_of_mul_le_mul_right _ b
  refine a.trans ?_
  rw [mul_comm 8,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

lemma kasha_peak (n : R ≤ N) (s : 2^i ≤ R) :
    ((kashaPeak N R i).card:ℝ) ≤ 6*crestRatio^i*R := by
  have q : R < 2^i*(R/2^i+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have f : kashaPeak N R i ⊆ range (2^i*(R/2^i+1)) :=
    fun x m => mem_range.mpr (((mem_Icc.mp (mem_filter.mp m).1).2).trans_lt q)
  have a : (2:ℝ)^i*((R/2^i:ℕ)+1:ℕ) ≤ 2*R := by
    have r := Nat.mul_div_le R (2^i)
    exact_mod_cast show 2^i*(R/2^i+1) ≤ 2*R by rw [mul_add,mul_one];omega
  have c := crestRatio_pos
  refine (crest_moment f (fun _ m => kasha_need n s m)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ crestRatio^i)]

end CollatzConjecture.Ceiling.EntranceReadoutErrors

namespace CollatzConjecture.Ceiling.EntranceReadoutErrors
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels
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

variable {W₀ : ℕ → ℕ → Prop}

lemma kasha_tail (h : j ≤ t+1) (R : ℕ) :
    (∑ i ∈ Ico j (t+1), 6*crestRatio^i*R) ≤ 240*crestRatio^j*R := by
  let f := fun i : ℕ => 240*crestRatio^i*R
  have a : ∀ i, 6*crestRatio^i*R = f i-f (i+1) := by
    intro i
    unfold f
    rw [pow_succ]
    unfold crestRatio
    ring
  simp_rw [a]
  rw [sum_sub_distrib,← neg_sub,← sum_sub_distrib,sum_Ico_sub _ h,neg_sub]
  have c := crestRatio_pos
  exact sub_le_self _ (by unfold f;positivity)

theorem kasha_late (n : R ≤ N) (s : 2^t ≤ R) (h : j ≤ t) :
    ((kashaLate N R j t).card:ℝ) ≤ 240*crestRatio^j*R := by
  have b : ((kashaLate N R j t).card:ℝ) ≤ ∑ i ∈ Ico j (t+1), ((kashaPeak N R i).card:ℝ) := by
    unfold kashaLate
    exact_mod_cast card_biUnion_le
  refine b.trans ((sum_le_sum ?_).trans (kasha_tail (by omega) R))
  intro i l
  have g : i ≤ t := Nat.le_of_lt_succ (mem_Ico.mp l).2
  exact kasha_peak n ((Nat.pow_le_pow_right (by decide : 0 < 2) g).trans s)

lemma kasha_power (d : ℕ) :
    (d:ℝ)^4 * (3^d)^2 * crestRatio^(200*d) ≤ 1 := by
  have h := crestRatio_pos
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ninon_four d) (sq_nonneg _)) (by positivity)).trans ?_
  rw [pow_mul,← pow_mul (3:ℝ),mul_comm d 2,pow_mul 3,pow_mul crestRatio,← mul_pow,← mul_pow]
  exact pow_le_one₀ (by positivity) (by norm_num [crestRatio])

end CollatzConjecture.Ceiling.EntranceReadoutErrors

namespace CollatzConjecture.Ceiling.EntranceReadoutErrors
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels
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

variable {W₀ : ℕ → ℕ → Prop}

lemma kasha_step (g : x ≤ N) (a : collatzStep x ≤ N) : Inside N x (T x) := by
  have b := Inside.step g a
  rcases Nat.even_or_odd x with e|e
  · simpa only [collatzStep,T,ite_eq_left e] using b
  have m : collatzStep x = 2*T x := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr e),T_odd e]
  have r : collatzStep (collatzStep x)=T x := by rw [m]; simp [collatzStep]
  have d : collatzStep (collatzStep x) ≤ N := by rw [r];omega
  simpa only [r] using b.trans (Inside.step a d)

lemma kasha_inside (g : x ≤ N) (a : OttomanSafe N t x) : Inside N x (T^[t] x) := by
  induction t with
  | zero => exact Inside.refl g
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have b := ih fun i e => a i (by omega)
    exact b.trans (kasha_step (inside_end b) (a t (by omega)))

lemma kasha_extend (l : x ∈ Icc 1 R) (a : OttomanSafe N j x)
    (b : x ∉ kashaLate N R j t) : OttomanSafe N t x := by
  intro i h
  by_cases e : i < j
  · exact a i e
  have c : 2*T^[i+1] x ≤ N := le_of_not_gt fun d =>
    b (mem_biUnion.mpr ⟨i+1,mem_Ico.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨l,d⟩⟩)
  rw [Function.iterate_succ_apply'] at c
  rcases Nat.even_or_odd (T^[i] x) with r|r
  · rw [collatzStep,ite_eq_left r]
    rw [T,ite_eq_left r] at c
    omega
  rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr r),← T_odd r]
  exact c

end CollatzConjecture.Ceiling.EntranceReadoutErrors

namespace CollatzConjecture.Ceiling.EntranceReadoutErrors
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels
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

variable {W₀ : ℕ → ℕ → Prop}

lemma kasha_clock (b : x ∉ taffetaPre {z} (2*t)) (e : collatzStep (collatzStep^[i] x)=z) :
    2*t ≤ i := by
  by_contra! h
  have g : collatzStep^[i+1] x ∈ ({z} : Finset ℕ) := by
    rw [Function.iterate_succ_apply',e,mem_singleton]
  exact b (taffeta_hit g h)

/-- All original payments still appear in the terminal readout, except
possibly on a small set of predecessors of the specified label. -/
lemma kasha_keep (p : 0 < velvetAt N x z) (b : x ∉ taffetaPre {z} (2*t)) :
    OttomanSafe N t x ∧ T^[t] x ≤ N ∧ 0 < velvetAt N (T^[t] x) z := by
  obtain ⟨i,u,v⟩ := taffeta_parent p
  have h := kasha_clock b v
  obtain ⟨m,l,e⟩ := visible_clock x t
  have g : Inside N x (T^[t] x) := ⟨m,e,fun k d => u k (by omega)⟩
  refine ⟨?_,inside_end g,velvet_inherit p g ?_⟩
  · intro j a
    obtain ⟨r,o,d⟩ := visible_clock x j
    have w := u (r+1) (by omega)
    rw [Function.iterate_succ_apply',d] at w
    exact w
  intro w r
  obtain ⟨q,f⟩ := mem_filter.mp r
  obtain ⟨k,rfl,c⟩ := mem_path.mp q
  have a := kasha_clock b f
  refine mem_filter.mpr ⟨mem_path.mpr ?_,f⟩
  rw [← e]
  exact suffix_inside (by omega) c

end CollatzConjecture.Ceiling.EntranceReadoutErrors

namespace CollatzConjecture.Ceiling.EntranceReadoutErrors
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels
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

variable {W₀ : ℕ → ℕ → Prop}

lemma kasha_unique (p : x ≤ N) (u : a ∈ ginghamRange N) (v : z ∈ ginghamRange N)
    (b : 0 < velvetAt N x a) (c : 0 < velvetAt N x z) : a=z := by
  by_contra e
  have g : ({a,z}:Finset ℕ) ⊆ ginghamRange N := insert_subset u (singleton_subset_iff.mpr v)
  have f := velvet_once p g
  rw [sum_insert (by simpa using e : a ∉ ({z}:Finset ℕ)),sum_singleton] at f
  linarith only [f,bengaline_paid b,c]

noncomputable def kashaLabel (N x : ℕ) :=
  if h : ∃ z ∈ ginghamRange N, x ≤ N ∧ 0 < velvetAt N x z then
    Classical.choose h
  else 3*N+2

lemma kasha_label (v : z ∈ ginghamRange N) :
    kashaLabel N x=z ↔ x ≤ N ∧ 0 < velvetAt N x z := by
  unfold kashaLabel
  split
  · next h =>
    obtain ⟨m,y,b⟩ := Classical.choose_spec h
    exact ⟨fun e => ⟨y,e ▸ b⟩,fun d => kasha_unique y m v b d.2⟩
  next h =>
    have g : z < 3*N+2 := mem_range.mp v
    exact ⟨fun e => False.elim (g.ne' e),fun d => False.elim (h ⟨z,v,d⟩)⟩

noncomputable def kashaRead (N t y : ℕ) := kashaLabel N (T^[t] y)

lemma kasha_read (N t : ℕ) : ShantungRead t (kashaRead N t) :=
  fun _ _ _ e => congrArg (kashaLabel N) e

noncomputable def kashaProxy (N R j t z : ℕ) :=
  ottomanSample N R j (kashaRead N t) z

lemma kasha_proxy (v : z ∈ ginghamRange N) :
    x ∈ kashaProxy N R j t z ↔ x ∈ Icc 1 R ∧ OttomanSafe N j x ∧
      T^[j+t] x ≤ N ∧ 0 < velvetAt N (T^[j+t] x) z := by
  rw [kashaProxy,ottomanSample,mem_filter,kashaRead,kasha_label v,
    add_comm j t,Function.iterate_add_apply]

end CollatzConjecture.Ceiling.EntranceReadoutErrors

namespace CollatzConjecture.Ceiling.EntranceReadoutErrors
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels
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

variable {W₀ : ℕ → ℕ → Prop}

noncomputable def kashaLost (N R j t z : ℕ) :=
  bengalineBox N R z \ kashaProxy N R j t z

noncomputable def kashaAdded (N R j t z : ℕ) :=
  kashaProxy N R j t z \ bengalineBox N R z

lemma kasha_lost (v : z ∈ ginghamRange N) :
    kashaLost N R j t z ⊆ taffetaPre {z} (2*(j+t)) := by
  intro x m
  obtain ⟨b,h⟩ := mem_sdiff.mp m
  obtain ⟨g,p⟩ := bengaline_mem.mp b
  by_contra e
  obtain ⟨a,y,r⟩ := kasha_keep p e
  exact h ((kasha_proxy v).mpr ⟨g,fun i l => a i (by omega),y,r⟩)

lemma kasha_added (n : R ≤ N) (v : z ∈ ginghamRange N) :
    kashaAdded N R j t z ⊆ kashaLate N R j (j+t) := by
  intro x m
  obtain ⟨b,h⟩ := mem_sdiff.mp m
  obtain ⟨g,p,_,r⟩ := (kasha_proxy v).mp b
  by_contra e
  have a := kasha_inside ((mem_Icc.mp g).2.trans n) (kasha_extend g p e)
  exact h (bengaline_mem.mpr ⟨g,bengaline_ancestor r a⟩)

lemma kasha_few (v : z ∈ ginghamRange N) :
    ((kashaLost N R j t z).card:ℝ) ≤ 3^(2*(j+t)) := by
  have m := (card_le_card (kasha_lost (R:=R) (j:=j) (t:=t) v)).trans (taffeta_count ..)
  rw [card_singleton,mul_one] at m
  exact_mod_cast m

end CollatzConjecture.Ceiling.EntranceReadoutErrors

namespace CollatzConjecture.Ceiling.EntranceReadoutErrors
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels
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

variable {W₀ : ℕ → ℕ → Prop}

lemma kasha_budget {g : ℕ → Finset ℕ}
    (h : ∀ z ∈ G, g z ⊆ S)
    (u : ∀ a ∈ G, ∀ z ∈ G, ∀ x ∈ g a, x ∈ g z → a=z) :
    (∑ z ∈ G, ((g z).card:ℝ)) ≤ S.card := by
  have b : (G:Set ℕ).PairwiseDisjoint g := by
    intro a p z q e
    exact disjoint_left.mpr fun x l r => e (u a p z q x l r)
  have m : G.biUnion g ⊆ S := by
    intro x g₀
    obtain ⟨z,l,r⟩ := mem_biUnion.mp g₀
    exact h z l r
  rw [← Nat.cast_sum,← card_biUnion b]
  exact_mod_cast card_le_card m

theorem kasha_total (n : R ≤ N) (v : G ⊆ ginghamRange N) :
    (∑ z ∈ G, ((bengalineBox N R z).card:ℝ)) ≤ R := by
  have g : ((Icc 1 R).card:ℝ)=R := by simp
  refine le_trans (kasha_budget (S:=Icc 1 R) (fun _ _ => filter_subset ..) ?_) g.le
  intro a p z q x l r
  obtain ⟨b,t⟩ := bengaline_mem.mp l
  exact kasha_unique ((mem_Icc.mp b).2.trans n) (v p) (v q) t (bengaline_mem.mp r).2

theorem kasha_lost_sum (n : R ≤ N) (v : G ⊆ ginghamRange N) (j t : ℕ) :
    (∑ z ∈ G, ((kashaLost N R j t z).card:ℝ)) ≤ R := by
  exact (sum_le_sum (fun _ _ => Nat.cast_le.mpr (card_le_card sdiff_subset))).trans
    (kasha_total n v)

theorem kasha_added_sum (n : R ≤ N) (v : G ⊆ ginghamRange N) (s : 2^(j+t) ≤ R) :
    (∑ z ∈ G, ((kashaAdded N R j t z).card:ℝ)) ≤ 240*crestRatio^j*R := by
  refine le_trans (kasha_budget (fun _ p => kasha_added n (v p)) ?_)
    (kasha_late n s (by omega))
  intro a p z q x l r
  have b := (mem_filter.mp (Finset.mem_sdiff.mp l).1).2.2
  have c := (mem_filter.mp (Finset.mem_sdiff.mp r).1).2.2
  exact b.symm.trans c

end CollatzConjecture.Ceiling.EntranceReadoutErrors

namespace CollatzConjecture.Ceiling.EntranceReadoutErrors
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels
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

variable {W₀ : ℕ → ℕ → Prop}

/-- The early loss may be common, but for each label there are
few predecessors. This gives a square bound without counting labels. -/
theorem kasha_lost_square (n : R ≤ N) (v : G ⊆ ginghamRange N) (j t : ℕ) :
    (∑ z ∈ G, ((kashaLost N R j t z).card:ℝ)^2) ≤ 3^(2*(j+t))*R := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (kasha_lost_sum n v j t) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun z a => by rw [sq];gcongr;exact kasha_few (v a)

/-- The false positives all lie in the late peak set. Here the
total number of starts suffices, even if they all select one label. -/
theorem kasha_added_square (n : R ≤ N) (v : G ⊆ ginghamRange N) (s : 2^(j+t) ≤ R) :
    (∑ z ∈ G, ((kashaAdded N R j t z).card:ℝ)^2) ≤ (240*crestRatio^j*R)^2 := by
  refine (sum_sq_le_sq_sum_of_nonneg (fun _ _ => by positivity)).trans ?_
  exact pow_le_pow_left₀ (by positivity) (kasha_added_sum n v s) _

lemma kasha_late_cost (R d : ℕ) :
    (d:ℝ)^4*(3^d)^2*(240*crestRatio^(200*d)*R)^2 ≤ 240^2*(R:ℝ)^2 := by
  have g : crestRatio^(200*d) ≤ 1 := pow_le_one₀ crestRatio_pos.le (by norm_num [crestRatio])
  have b := crestRatio_pos
  calc
    _ = (d:ℝ)^4*(3^d)^2*crestRatio^(200*d)*crestRatio^(200*d)*(240^2*(R:ℝ)^2) := by ring
    _ ≤ 1*1*(240^2*(R:ℝ)^2) := by gcongr;exact kasha_power d
    _ = _ := by ring

end CollatzConjecture.Ceiling.EntranceReadoutErrors

namespace CollatzConjecture.Ceiling.EntranceReadoutErrors
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels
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

variable {W₀ : ℕ → ℕ → Prop}

lemma kasha_early_cost (s : 2^(8*d + 4*(j+t)) ≤ R) :
    (d:ℝ)^4*(3^d)^2*(3^(2*(j+t))*R) ≤ (R:ℝ)^2 := by
  rw [← mul_assoc,sq (R:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have f : (2:ℝ)^(8*d+4*(j+t)) ≤ R := by exact_mod_cast s
  refine le_trans ?_ f
  rw [show 8*d+4*(j+t) = (4*d+2*d*2)+2*(2*(j+t)) by omega,
    pow_add,pow_add,pow_mul (2:ℝ) (2*d)]
  exact mul_le_mul (mul_le_mul (ninon_four d)
    (pow_le_pow_left₀ (by positivity) (ninon_three le_rfl) 2)
    (by positivity) (by positivity)) (ninon_three le_rfl) (by positivity) (by positivity)

theorem kasha_cost (n : R ≤ N) (v : G ⊆ ginghamRange N)
    (s : 2^(8*d+4*(200*d+t)) ≤ R) :
    (d:ℝ)^4*(3^d)^2*(∑ z ∈ G, ((kashaLost N R (200*d) t z).card:ℝ)^2) ≤ (R:ℝ)^2 ∧
    (d:ℝ)^4*(3^d)^2*(∑ z ∈ G, ((kashaAdded N R (200*d) t z).card:ℝ)^2) ≤
      240^2*(R:ℝ)^2 := by
  have b : 2^(200*d+t) ≤ R :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 200*d+t ≤ 8*d+4*(200*d+t))).trans s
  exact ⟨(mul_le_mul_of_nonneg_left (kasha_lost_square n v _ _) (by positivity)).trans
    (kasha_early_cost s),(mul_le_mul_of_nonneg_left (kasha_added_square n v b) (by positivity)).trans
    (kasha_late_cost R d)⟩

end CollatzConjecture.Ceiling.EntranceReadoutErrors
