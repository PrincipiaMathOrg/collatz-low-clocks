import Collatz.Community.Ledger.FirstLandingSurvival
import Collatz.Community.Ledger.FullOccupation
import Collatz.Community.Ledger.CommonOrbitPower
import Collatz.Community.Ledger.SparseTritDeficit
import Collatz.Community.Ledger.CertifiedTargetMargin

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
# First landings before meetings, with error O(H^(-1/20))

Fix H=2^(20n), n>=1. All estimates are uniform for every N>=H,
with original denominator on starts from 1 to N.

* crag_all and crag_thin. For arbitrary tests stable under T at and
  above H, having at most C*n^k*524272^n low positive marks, the
  probability is O_{C,k}(2^(-n)). The cost includes never landing.
* crag_table. Choose at most 524272^n reference starts arbitrarily.
  Outside O(N/2^n) inputs, for every R>=H-1 the first odd landing
  at or below R occurs strictly before any shared vertex with
  ANY of the reference paths. There is no height or time cutoff.
* crag_common and crag_matrix. The exponent in CommonOrbitPower
  improves from 1/80 to 1/20 for the whole common-set law.
* crag_rank. Selecting at most 4H targets, one bounds the sum of
  the absolute parent balances on every omitted list by O(2^(-n)).
  These targets can be high. This is not a truncation in height.

Price a failure on the first shell with a long passage, with a
fixed deadline from all the higher shells. Use the peak bound in
FullOccupation and the strict saving 524272 < 2^19 in ShortcutSparsity.
A very slowly growing exponential choice of the top bit length
is enough. FirstLandingSurvival transfers stable events to this
shorter calculation at arbitrary inverse powers, and SparseTritDeficit
counts the union of paths. Final deductions adapt CommonOrbitPower.
Thanks to Eric Hou, Matthew Hart, Sven Ullrich, jtsonis, Lech Mazur
and the Collatz community. Neither open step is assumed or proved.
-/

namespace CollatzConjecture.Ceiling.CommonOrbitTwentieth
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork Frontier NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace MaximalOccupation ShortcutSparsity SparseTritDeficit ComponentContrast PassageCount UniformPassagePower CommonOrbitPower FullOccupation PrefixLandingLaw FirstLandingSurvival CertifiedTargetMargin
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

/-- Count a visit by a fixed deadline, including every power-of-two
interval of possible starts. -/
lemma crag_dyadic (l : 2 ≤ L) (j t y : ℕ) {A : Finset ℕ}
    (a : A ⊆ Ico 1 (2^j))
    (p : ∀ x ∈ A, ∃ i ≤ t, T^[i] x = y ∧ ∀ k ≤ i, L ≤ T^[k] x) :
    (A.card:ℝ)*L ≤ 14*((t:ℝ)+1)^2*2^j := by
  induction j generalizing A with
  | zero =>
    have e : A = ∅ := by simpa using a
    rw [e,card_empty,Nat.cast_zero,zero_mul]
    positivity
  | succ j ih =>
    let U := A.filter fun x => x < 2^j
    let V := A.filter fun x => ¬x < 2^j
    have d := ih (A:=U) (by
      intro x h
      obtain ⟨g,b⟩ := mem_filter.mp h
      exact mem_Ico.mpr ⟨(mem_Ico.mp (a g)).1,b⟩) (fun x h => p x (mem_filter.mp h).1)
    have m : V ⊆ Ico (2^j) (2*2^j) := by
      intro x h
      obtain ⟨g,b⟩ := mem_filter.mp h
      rw [← pow_succ']
      exact mem_Ico.mpr ⟨le_of_not_gt b,(mem_Ico.mp (a g)).2⟩
    have r : (V.card:ℝ)*L ≤ 14*((t:ℝ)+1)^2*2^j := by
      rcases V.eq_empty_or_nonempty with h|⟨x,h⟩
      · rw [h,card_empty,Nat.cast_zero,zero_mul]
        positivity
      have c : V ⊆ (visitPairs V L t y).image Prod.fst := by
        intro z g
        obtain ⟨i,u,b,w⟩ := p z (mem_filter.mp g).1
        exact mem_image.mpr ⟨(z,i),in_visitPairs.mpr ⟨g,u,b,w⟩,rfl⟩
      obtain ⟨i,_,_,w⟩ := p x (mem_filter.mp h).1
      have b : L ≤ x := w 0 (Nat.zero_le i)
      have v := visitPairs_peak m l (b.trans (mem_Ico.mp (m h)).2.le) t y
      push_cast at v
      exact (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((card_le_card c).trans card_image_le)) (by positivity)).trans v
    have v : U.card + V.card = A.card := card_filter_add_card_filter_not ..
    rw [← v,Nat.cast_add,pow_succ (2:ℝ) j]
    linarith only [d,r]

end CollatzConjecture.Ceiling.CommonOrbitTwentieth

namespace CollatzConjecture.Ceiling.CommonOrbitTwentieth
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork Frontier NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace MaximalOccupation ShortcutSparsity SparseTritDeficit ComponentContrast PassageCount UniformPassagePower CommonOrbitPower FullOccupation PrefixLandingLaw FirstLandingSurvival CertifiedTargetMargin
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

lemma crag_marks (l : 2 ≤ L) (S : Finset ℕ) (a : A ⊆ Icc 1 N)
    (p : ∀ x ∈ A, ∃ i ≤ t, T^[i] x ∈ S ∧ ∀ k ≤ i, L ≤ T^[k] x) :
    (A.card:ℝ) ≤ 28*((t:ℝ)+1)^2*N*(S.card/L) := by
  by_cases z : N = 0
  · have e : A = ∅ := by simpa [z] using a
    simp [e,z]
  let j := Nat.log 2 N + 1
  let V := fun y => A.filter fun x => ∃ i ≤ t, T^[i] x = y ∧ ∀ k ≤ i, L ≤ T^[k] x
  have b : A ⊆ S.biUnion V := by
    intro x g
    obtain ⟨i,u,r,w⟩ := p x g
    exact mem_biUnion.mpr ⟨_,r,mem_filter.mpr ⟨g,i,u,rfl,w⟩⟩
  have h (y : ℕ) : ((V y).card:ℝ)*L ≤ 28*((t:ℝ)+1)^2*N := by
    have e : V y ⊆ Ico 1 (2^j) := by
      intro x g
      obtain ⟨u,v⟩ := mem_Icc.mp (a (mem_filter.mp g).1)
      exact mem_Ico.mpr ⟨u,v.trans_lt (Nat.lt_pow_succ_log_self (by decide) N)⟩
    refine (crag_dyadic l j t y e (fun _ g => (mem_filter.mp g).2)).trans ?_
    have v : (2:ℝ)^j ≤ 2*N := by
      unfold j
      rw [pow_succ']
      exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 z)
    linarith only [mul_le_mul_of_nonneg_left v (sq_nonneg ((t:ℝ)+1))]
  rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast (show 0 < L by omega))]
  have e := sum_le_sum (s:=S) (fun y _ => h y)
  rw [← sum_mul,← Nat.cast_sum,sum_const,nsmul_eq_mul,mul_comm (S.card:ℝ)] at e
  exact (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card b).trans card_biUnion_le)) (by positivity)).trans e

end CollatzConjecture.Ceiling.CommonOrbitTwentieth

namespace CollatzConjecture.Ceiling.CommonOrbitTwentieth
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork Frontier NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace MaximalOccupation ShortcutSparsity SparseTritDeficit ComponentContrast PassageCount UniformPassagePower CommonOrbitPower FullOccupation PrefixLandingLaw FirstLandingSurvival CertifiedTargetMargin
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

def cragH (n : ℕ) := 2^(20*n)

lemma crag_pos (n : ℕ) : 0 < cragH n := by unfold cragH; positivity

lemma crag_two (b : 1 ≤ n) : 2 ≤ cragH n :=
  Nat.le_self_pow (by omega : 20*n ≠ 0) 2

lemma crag_step (n : ℕ) : cragH (n+1) = cragH n * 1048576 := by
  unfold cragH
  rw [mul_add,mul_one,pow_add]
  norm_num

lemma crag_first (p : facetStable H P) (h : H ≤ x) (g : P x)
    (r : ∃ i ≤ t, T^[i] x < H) :
    ∃ i ≤ t, T^[i] x ∈ population P (H-1) ∧ ∀ j ≤ i, H/2 ≤ T^[j] x := by
  obtain ⟨d,u,v⟩ := r
  have a : ∃ i, T^[i] x < H := ⟨d,v⟩
  let i := Nat.find a
  have c : T^[i] x < H := Nat.find_spec a
  have l (j : ℕ) (b : j < i) : H ≤ T^[j] x := not_lt.mp (Nat.find_min a b)
  have f : ∀ j ≤ i, P (T^[j] x) ∧ H ≤ 2*T^[j] x := by
    intro j
    induction j with
    | zero => intro _; exact ⟨g,by simp; omega⟩
    | succ j ih =>
      intro b
      have m := l j b
      rw [Function.iterate_succ_apply']
      have w : T^[j] x ≤ 2*T (T^[j] x) := by simpa using lower_clock (T^[j] x) 1
      exact ⟨(p _ m).mpr (ih (by omega)).1,m.trans w⟩
  have z : 0 < H := by omega
  have o := (f i le_rfl).2
  exact ⟨i,(Nat.find_min' a v).trans u,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(f i le_rfl).1⟩,
    fun j b => by have := (f j b).2; omega⟩

noncomputable def cragReach (P : ℕ → Prop) (n j N t : ℕ) :=
  (Icc 1 N).filter fun x => cragH n ≤ x ∧ P x ∧ ∃ i ≤ t, T^[i] x < cragH j

end CollatzConjecture.Ceiling.CommonOrbitTwentieth

namespace CollatzConjecture.Ceiling.CommonOrbitTwentieth
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork Frontier NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace MaximalOccupation ShortcutSparsity SparseTritDeficit ComponentContrast PassageCount UniformPassagePower CommonOrbitPower FullOccupation PrefixLandingLaw FirstLandingSurvival CertifiedTargetMargin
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

noncomputable def cragSlow (j : ℕ) :=
  (range (cragH j)).filter fun x => 429*j < 34*(shortcutOddCount (20*j) x+14)

noncomputable def cragRate (n : ℕ) : ℝ := ((524272:ℝ)/1048576)^n

lemma cragRate_pos (n : ℕ) : 0 < cragRate n := by unfold cragRate; positivity

lemma cragRate_eq (n : ℕ) :
    cragRate n = (524272:ℝ)^n / (cragH n:ℝ) := by
  unfold cragRate cragH
  rw [div_pow,pow_mul]
  push_cast
  norm_num

lemma crag_slow (b : n ≤ j) :
    ((cragSlow (j+1)).card:ℝ)/cragH j ≤ 2000000000*cragRate n := by
  have a : (cragSlow (j+1)).card ≤ 1700*524272^(j+1) :=
    rare_twenty (filter_subset ..) (fun _ g => (mem_filter.mp g).2)
  have f : cragRate j ≤ cragRate n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) b
  refine le_trans ?_ (mul_le_mul_of_nonneg_left f (by norm_num : (0:ℝ) ≤ 2000000000))
  rw [cragRate_eq,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have e : ((cragSlow (j+1)).card:ℝ) ≤ 1700*524272^(j+1) := by exact_mod_cast a
  rw [pow_succ] at e
  linarith only [e,show 0 ≤ (524272:ℝ)^j by positivity]

lemma crag_shell (b : 1 ≤ n) (l : n ≤ j) (N t : ℕ) (P : ℕ → Prop) :
    ((cragReach P n (j+1) N t).card:ℝ) ≤
      (cragReach P n j N (t+20*(j+1))).card +
        28*((t:ℝ)+1)^2*N*(2000000000*cragRate n) := by
  let A := cragReach P n (j+1) N t
  let B := cragReach P n j N (t+20*(j+1))
  have g : A \ B ⊆ Icc 1 N := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1
  have f : ∀ x ∈ A \ B, ∃ i ≤ t, T^[i] x ∈ cragSlow (j+1) ∧
      ∀ k ≤ i, cragH j ≤ T^[k] x := by
    intro x h
    obtain ⟨v,u⟩ := mem_sdiff.mp h
    obtain ⟨e,m,p,i,z,r⟩ := mem_filter.mp v
    have w (k : ℕ) (d : k ≤ t+20*(j+1)) : cragH j ≤ T^[k] x :=
      not_lt.mp fun y => u (mem_filter.mpr ⟨e,m,p,k,d,y⟩)
    refine ⟨i,z,mem_filter.mpr ⟨mem_range.mpr r,?_⟩,fun k d => w k (by omega)⟩
    by_contra! a
    have c := drops_twenty (n:=j) r a
    rw [← Function.iterate_add_apply] at c
    exact c.not_ge (w _ (by omega))
  have d := crag_marks (crag_two (b.trans l)) (cragSlow (j+1)) g f
  have r := d.trans (mul_le_mul_of_nonneg_left (crag_slow l) (by positivity))
  have e : A.card ≤ B.card + (A \ B).card := by
    refine le_trans ?_ (card_union_le B (A \ B))
    exact card_le_card fun x h => mem_union.mpr (or_iff_not_imp_left.mpr
      fun a => mem_sdiff.mpr ⟨h,a⟩)
  have v : (A.card:ℝ) ≤ (B.card:ℝ) + (A \ B).card := by exact_mod_cast e
  exact v.trans (add_le_add le_rfl r)

end CollatzConjecture.Ceiling.CommonOrbitTwentieth

namespace CollatzConjecture.Ceiling.CommonOrbitTwentieth
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork Frontier NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace MaximalOccupation ShortcutSparsity SparseTritDeficit ComponentContrast PassageCount UniformPassagePower CommonOrbitPower FullOccupation PrefixLandingLaw FirstLandingSurvival CertifiedTargetMargin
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

noncomputable def cragBase (n : ℕ) (P : ℕ → Prop) : ℝ :=
  ((population P (cragH n-1)).card:ℝ) / cragH n

lemma cragBase_nn (n : ℕ) (P : ℕ → Prop) : 0 ≤ cragBase n P := by
  unfold cragBase
  positivity

lemma crag_bottom (b : 1 ≤ n) (p : facetStable (cragH n) P) (N t : ℕ) :
    ((cragReach P n n N t).card:ℝ) ≤
      28*((t:ℝ)+1)^2*N*(4*cragBase n P) := by
  have v : 4 ≤ cragH n := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ 20*n by omega)
  let S := population P (cragH n-1)
  have f : ∀ x ∈ cragReach P n n N t, ∃ i ≤ t, T^[i] x ∈ S ∧
      ∀ j ≤ i, cragH n/2 ≤ T^[j] x := by
    intro x g
    obtain ⟨_,l,a,r⟩ := mem_filter.mp g
    exact crag_first p l a r
  have r := crag_marks (show 2 ≤ cragH n/2 by omega) S (filter_subset ..) f
  refine r.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change (S.card:ℝ)/↑(cragH n/2) ≤ 4*(↑S.card/↑(cragH n))
  rw [← mul_div_assoc,div_le_div_iff₀ (by exact_mod_cast (show 0 < cragH n/2 by omega))
    (by exact_mod_cast crag_pos n)]
  have g : (cragH n:ℝ) ≤ 4*↑(cragH n/2) := by
    exact_mod_cast (show cragH n ≤ 4*(cragH n/2) by omega)
  linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) S.card)]

end CollatzConjecture.Ceiling.CommonOrbitTwentieth

namespace CollatzConjecture.Ceiling.CommonOrbitTwentieth
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork Frontier NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace MaximalOccupation ShortcutSparsity SparseTritDeficit ComponentContrast PassageCount UniformPassagePower CommonOrbitPower FullOccupation PrefixLandingLaw FirstLandingSurvival CertifiedTargetMargin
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

lemma crag_walk (b : 1 ≤ n) (p : facetStable (cragH n) P)
    (l : n ≤ j) (z : t+20*j^2 ≤ d) (N : ℕ) :
    ((cragReach P n j N t).card:ℝ) ≤
      28*((d:ℝ)+1)^2*N*(4*cragBase n P + j*(2000000000*cragRate n)) := by
  have v := cragRate_pos n
  have e := cragBase_nn n P
  induction j, l using Nat.le_induction generalizing t with
  | base =>
    have w : (t:ℝ) ≤ d := by exact_mod_cast (show t ≤ d by omega)
    refine (crag_bottom b p N t).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  | succ j l ih =>
    have u := ih (t:=t+20*(j+1)) (by nlinarith only [z])
    have w : (t:ℝ) ≤ d := by exact_mod_cast (show t ≤ d by omega)
    have k : 28*((t:ℝ)+1)^2*N*(2000000000*cragRate n) ≤
        28*((d:ℝ)+1)^2*N*(2000000000*cragRate n) := by gcongr
    rw [Nat.cast_succ]
    refine (crag_shell b l N t P).trans ?_
    linarith only [u,k]

end CollatzConjecture.Ceiling.CommonOrbitTwentieth

namespace CollatzConjecture.Ceiling.CommonOrbitTwentieth
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork Frontier NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace MaximalOccupation ShortcutSparsity SparseTritDeficit ComponentContrast PassageCount UniformPassagePower CommonOrbitPower FullOccupation PrefixLandingLaw FirstLandingSurvival CertifiedTargetMargin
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

lemma crag_price (l : 1 ≤ q) {v w : ℝ} (a : 0 ≤ v) (b : 0 ≤ w) :
    v + 28*(20*(q:ℝ)^2+1)^2 * (4*v+q*(2000000000*w)) ≤
      10^14*(q:ℝ)^5*(v+w) := by
  have g : (1:ℝ) ≤ q := by exact_mod_cast l
  have c : 20*(q:ℝ)^2+1 ≤ 21*(q:ℝ)^2 := by
    linarith only [one_le_pow₀ (n:=2) g]
  have u : 4*v+q*(2000000000*w) ≤ q*(2000000000*(v+w)) := by
    linarith only [mul_le_mul_of_nonneg_right g a,a]
  have e : v ≤ (q:ℝ)^5*(v+w) :=
    (le_add_of_nonneg_right b).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ g))
  calc
    _ ≤ (q:ℝ)^5*(v+w) + 28*(21*(q:ℝ)^2)^2 * (q*(2000000000*(v+w))) := by gcongr
    _ ≤ _ := by linarith only [show 0 ≤ (q:ℝ)^5*(v+w) by positivity]

lemma crag_finite (b : 1 ≤ n) (p : facetStable (cragH n) P)
    (z : n ≤ q) (l : cragH n ≤ N) (u : N < cragH q) :
    positiveStartsFraction P N ≤ 10^14*(q:ℝ)^5*(cragBase n P+cragRate n) := by
  have m : population P N ⊆ population P (cragH n-1) ∪ cragReach P n q N 0 := by
    intro x h
    obtain ⟨v,a⟩ := mem_filter.mp h
    obtain ⟨r,j⟩ := mem_Icc.mp v
    rcases lt_or_ge x (cragH n) with k|k
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨r,by omega⟩,a⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨v,k,a,0,le_rfl,j.trans_lt u⟩)
  have f := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card m).trans (card_union_le ..))
  rw [Nat.cast_add] at f
  have g := crag_walk b p z (d:=20*q^2) (t:=0) (by omega) N
  push_cast at g
  have v : ((population P (cragH n-1)).card:ℝ) ≤ cragBase n P * N := by
    have e : (0:ℝ) < cragH n := by exact_mod_cast crag_pos n
    unfold cragBase
    conv_lhs => rw [← div_mul_cancel₀ ((population P (cragH n-1)).card:ℝ) e.ne']
    gcongr
  have w := crag_price (b.trans z) (cragBase_nn n P) (cragRate_pos n).le
  rw [← population_rate,div_le_iff₀ (by exact_mod_cast (crag_pos n).trans_le l)]
  linarith only [f,g,v,mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α:=ℝ) N)]

end CollatzConjecture.Ceiling.CommonOrbitTwentieth

namespace CollatzConjecture.Ceiling.CommonOrbitTwentieth
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork Frontier NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace MaximalOccupation ShortcutSparsity SparseTritDeficit ComponentContrast PassageCount UniformPassagePower CommonOrbitPower FullOccupation PrefixLandingLaw FirstLandingSurvival CertifiedTargetMargin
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

/-- The probability of any event unchanged until passage below 2^(20n).
One term prices the lower labels. The other pays for paths that do not
make fast passage, including all permanent misses. -/
theorem crag_all (a : ℕ) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧
    ∀ q n N, D ≤ q → 1 ≤ n → 4*n ≤ q → cragH n ≤ N →
    ∀ P : ℕ → Prop, facetStable (cragH n) P →
      positiveStartsFraction P N ≤
        3*10^14*(q:ℝ)^5*(cragBase n P+cragRate n) + C/(q:ℝ)^a := by
  obtain ⟨D,C,d,v,g⟩ := pool_law a (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨D,4*C,d,by positivity,?_⟩
  intro q n N u b z l P p
  let L := 2^(10*q)
  have f : 2^(6*q) ≤ L := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have s : 2^(4*q)*cragH n ≤ L := by
    unfold cragH
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have m : L < cragH q := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  rcases lt_or_ge N L with h|h
  · have i := crag_finite b p (by omega : n ≤ q) l (h.trans m)
    have r := cragBase_nn n P
    have e := cragRate_pos n
    linarith only [i,show 0 ≤ (q:ℝ)^5*(cragBase n P+cragRate n) by positivity,
      show 0 ≤ 4*C/(q:ℝ)^a by positivity]
  obtain ⟨r,e⟩ := facet_mean p
  have t := (abs_le.mp (g _ _ _ u f s _ p _ e)).1
  have w := (abs_le.mp (g _ _ _ u (f.trans h) (s.trans h) _ p _ e)).2
  have j := crag_finite b p (by omega : n ≤ q)
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(4*q))).trans s) m
  rw [mul_div_assoc]
  linarith only [t,w,j]

end CollatzConjecture.Ceiling.CommonOrbitTwentieth

namespace CollatzConjecture.Ceiling.CommonOrbitTwentieth
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork Frontier NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace MaximalOccupation ShortcutSparsity SparseTritDeficit ComponentContrast PassageCount UniformPassagePower CommonOrbitPower FullOccupation PrefixLandingLaw FirstLandingSurvival CertifiedTargetMargin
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

/-- The gap 524272 < 2^19 absorbs the whole observation window and
any fixed polynomial losses in the number of lower labels. -/
lemma crag_growth (k : ℕ) :
    ∃ a : ℕ, ∀ D : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ q : ℕ, D ≤ q ∧ 4*n ≤ q ∧ (2:ℝ)^n ≤ (q:ℝ)^a ∧
        (q:ℝ)^5*(n:ℝ)^k*cragRate n*2^n ≤ 32 := by
  let r : ℝ := 1000001/1000000
  let v : ℝ := r^5*(524272/1048576)*2
  have b : 1 < r := by norm_num [r]
  have z : 0 < r := zero_lt_one.trans b
  have g : v < 1 := by norm_num [v,r]
  have f : 0 ≤ v := by unfold v; positivity
  obtain ⟨a,p⟩ := pow_unbounded_of_one_lt 2 b
  refine ⟨a,fun D => ?_⟩
  have i := (tendsto_pow_const_div_const_pow_of_one_lt 1 b).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))
  have j := (tendsto_pow_const_mul_const_pow_of_lt_one k f g).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [i,j,eventually_ge_atTop D] with n u e d
  change (n:ℝ)^1 / r^n < 1/4 at u
  rw [pow_one,div_lt_div_iff₀ (by positivity) (by norm_num)] at u
  let q := ⌈r^n⌉₊
  have l : r^n ≤ q := Nat.le_ceil _
  have s : 4*n ≤ q := by exact_mod_cast (show 4*(n:ℝ) ≤ q by linarith only [u,l])
  have t : (q:ℝ) ≤ 2*r^n := by
    have m : (q:ℝ) < r^n + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [m,one_le_pow₀ (n:=n) b.le]
  refine ⟨q,by omega,s,?_,?_⟩
  · have m := pow_le_pow_left₀ (by norm_num) p.le n
    rw [← pow_mul,mul_comm a,pow_mul] at m
    exact m.trans (pow_le_pow_left₀ (by positivity) l a)
  change (n:ℝ)^k*v^n < 1 at e
  calc
    _ ≤ (2*r^n)^5*(n:ℝ)^k*cragRate n*2^n := by have := cragRate_pos n; gcongr
    _ = 32*((n:ℝ)^k*v^n) := by
      unfold cragRate v
      rw [mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,show n*5 = 5*n by omega]
      ring
    _ ≤ 32 := by linarith only [e]

end CollatzConjecture.Ceiling.CommonOrbitTwentieth

namespace CollatzConjecture.Ceiling.CommonOrbitTwentieth
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork Frontier NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace MaximalOccupation ShortcutSparsity SparseTritDeficit ComponentContrast PassageCount UniformPassagePower CommonOrbitPower FullOccupation PrefixLandingLaw FirstLandingSurvival CertifiedTargetMargin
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

/-- Uniform in the upper end of the sample and in the mark set. -/
theorem crag_thin (k : ℕ) (u : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ n N, 1 ≤ n → cragH n ≤ N →
      ∀ P : ℕ → Prop, facetStable (cragH n) P →
      ((population P (cragH n-1)).card:ℝ) ≤ C*(n:ℝ)^k*524272^n →
        positiveStartsFraction P N ≤ B/2^n := by
  obtain ⟨a,g⟩ := crag_growth k
  obtain ⟨D,E,_,v,w⟩ := crag_all a
  obtain ⟨d,r⟩ := eventually_atTop.1 (g D)
  refine ⟨3*10^14*(C+1)*32+E+2^d,by positivity,?_⟩
  intro n N b l P p f
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt d n with m|m
  · obtain ⟨q,h,j,t,z⟩ := r n m
    have e : cragBase n P ≤ C*(n:ℝ)^k*cragRate n := by
      rw [cragRate_eq,← mul_div_assoc]
      exact div_le_div_of_nonneg_right f (by positivity)
    have i : (1:ℝ) ≤ n := by exact_mod_cast b
    have y : cragBase n P + cragRate n ≤ (C+1)*(n:ℝ)^k*cragRate n := by
      linarith only [e,mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=k) i) (cragRate_pos n).le]
    have s := (w q n N h b j l P p).trans
      (add_le_add (mul_le_mul_of_nonneg_left y (by positivity)) le_rfl)
    have o : E/(q:ℝ)^a * 2^n ≤ E := by
      have x : (0:ℝ) < (q:ℝ)^a := lt_of_lt_of_le (by positivity) t
      exact (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ E/(q:ℝ)^a)).trans_eq
        (div_mul_cancel₀ _ x.ne')
    linarith only [mul_le_mul_of_nonneg_right s (show (0:ℝ) ≤ 2^n by positivity),
      mul_le_mul_of_nonneg_left z (show (0:ℝ) ≤ 3*10^14*(C+1) by positivity),o,
      show 0 ≤ (2:ℝ)^d by positivity]
  have z : positiveStartsFraction P N * 2^n ≤ 1*(2:ℝ)^d :=
    mul_le_mul (prob_le N P) (pow_le_pow_right₀ (by norm_num) m.le)
      (by positivity) (by norm_num)
  linarith only [z,show (0:ℝ) ≤ 3*10^14*(C+1)*32 by positivity,v]

end CollatzConjecture.Ceiling.CommonOrbitTwentieth

namespace CollatzConjecture.Ceiling.CommonOrbitTwentieth
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork Frontier NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace MaximalOccupation ShortcutSparsity SparseTritDeficit ComponentContrast PassageCount UniformPassagePower CommonOrbitPower FullOccupation PrefixLandingLaw FirstLandingSurvival CertifiedTargetMargin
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

def CragRows (A : Finset ℕ) (y : ℕ) := ∃ x ∈ A, reachesTarget y x

lemma crag_orbit (b : 1 ≤ n) (l : A.card ≤ 524272^n) :
    (population (CragRows A) (cragH n-1)).card ≤ 3442*n^2*524272^n := by
  let S := (range (cragH n)).filter (reefOrbit A)
  have f : population (CragRows A) (cragH n-1) ⊆ S ∪ S.image (fun z => 2*z) := by
    intro y h
    obtain ⟨v,x,u,r⟩ := mem_filter.mp h
    have d := (mem_Icc.mp v).2
    have z := crag_pos n
    rcases Nat.even_or_odd y with ⟨k,w⟩|o
    · rw [← two_mul] at w
      rw [w] at r ⊢
      exact mem_union_right _ (mem_image.mpr
        ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),x,u,from_double r⟩,rfl⟩)
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem_range.mpr (by omega),x,u,arrive_ordinary_odd o r⟩)
  have g : S.card ≤ 1701*524272^n + 20*n^2*A.card :=
    reef_many n (filter_subset ..) (fun _ m => (mem_filter.mp m).2)
  have c : S.card ≤ 1721*n^2*524272^n := by
    refine g.trans ?_
    have h := Nat.mul_le_mul_right (524272^n) (show 1701 ≤ 1701*n^2 by
      exact Nat.le_mul_of_pos_right _ (by positivity))
    linarith only [h,Nat.mul_le_mul_left (20*n^2) l]
  have z := ((card_le_card f).trans (card_union_le ..)).trans
    (Nat.add_le_add (le_refl _) card_image_le)
  linarith only [z,c]

lemma crag_low (b : 1 ≤ n) (l : A.card ≤ 524272^n) :
    ((population (MissOr (cragH n-1) (CragRows A)) (cragH n-1)).card:ℝ) ≤
      72282*(n:ℝ)^3*524272^n := by
  have v := crag_pos n
  have a : cragH n-1 < 2^(20*n) := Nat.sub_lt v (by decide)
  refine (low_miss_bound (P:=CragRows A) a).trans ?_
  have e : ((population (CragRows A) (cragH n-1)).card:ℝ) ≤
      3442*(n:ℝ)^2*524272^n := by exact_mod_cast crag_orbit b l
  have f : (↑(20*n):ℝ)+1 ≤ 21*n := by
    exact_mod_cast (show 20*n+1 ≤ 21*n by omega)
  exact (mul_le_mul f e (by positivity) (by positivity)).trans_eq (by ring)

end CollatzConjecture.Ceiling.CommonOrbitTwentieth

namespace CollatzConjecture.Ceiling.CommonOrbitTwentieth
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork Frontier NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace MaximalOccupation ShortcutSparsity SparseTritDeficit ComponentContrast PassageCount UniformPassagePower CommonOrbitPower FullOccupation PrefixLandingLaw FirstLandingSurvival CertifiedTargetMargin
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

/-- Simultaneous avoidance of a growing family of reference orbits.
Counts a missing landing as an exception. -/
theorem crag_table :
    ∃ B : ℝ, 0 < B ∧ ∀ n N, 1 ≤ n → cragH n ≤ N →
    ∀ A : Finset ℕ, A.card ≤ 524272^n →
      ∃ U : Finset ℕ, (U.card:ℝ) ≤ B/2^n*N ∧
        ∀ x ∈ Icc 1 N, x ∉ U → ∀ y ∈ A, ∀ R ≥ cragH n-1,
          ∃ i, firstOddLanding R x = some (collatzStep^[i] x) ∧
            ∀ p q : ℕ, collatzStep^[p] x = collatzStep^[q] y → i < p := by
  obtain ⟨B,h,g⟩ := crag_thin 3 (show (0:ℝ) ≤ 72282 by norm_num)
  refine ⟨B,h,?_⟩
  intro n N b e A l
  let P := MissOr (cragH n-1) (CragRows A)
  have f := g n N b e P (miss_rule (20*n) (CragRows A)) (crag_low b l)
  have v := (crag_pos n).trans_le e
  rw [← population_rate,div_le_iff₀ (by exact_mod_cast v)] at f
  refine ⟨population P N,f,?_⟩
  intro x r w y m R z
  apply arm_safe (B:=cragH n-1) _ z
  intro a
  apply w
  refine mem_filter.mpr ⟨r,?_⟩
  unfold P MissOr
  unfold landingFailsOrLiesOnOrbit at a
  cases z' : firstOddLanding (cragH n-1) x with
  | none => trivial
  | some d => exact ⟨y,m,by simpa only [z'] using a⟩

theorem crag_one :
    ∃ B : ℝ, 0 < B ∧ ∀ n N, 1 ≤ n → cragH n ≤ N → ∀ x : ℕ,
      ((population (landingFailsOrLiesOnOrbit (cragH n-1) x) N).card:ℝ) ≤ B/2^n*N := by
  obtain ⟨B,h,g⟩ := crag_thin 3 (show (0:ℝ) ≤ 72282 by norm_num)
  refine ⟨B,h,?_⟩
  intro n N b e x
  have f := g n N b e _ (miss_rule (20*n) (CragRows {x}))
    (crag_low b (A:={x}) (by rw [card_singleton]; exact Nat.succ_le_of_lt (by positivity)))
  have v := (crag_pos n).trans_le e
  rw [← population_rate,div_le_iff₀ (by exact_mod_cast v)] at f
  have j : landingFailsOrLiesOnOrbit (cragH n-1) x = MissOr (cragH n-1) (CragRows {x}) := by
    funext y
    unfold landingFailsOrLiesOnOrbit MissOr
    cases firstOddLanding (cragH n-1) y <;> simp [CragRows]
  rw [j]
  exact f

end CollatzConjecture.Ceiling.CommonOrbitTwentieth

namespace CollatzConjecture.Ceiling.CommonOrbitTwentieth
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork Frontier NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace MaximalOccupation ShortcutSparsity SparseTritDeficit ComponentContrast PassageCount UniformPassagePower CommonOrbitPower FullOccupation PrefixLandingLaw FirstLandingSurvival CertifiedTargetMargin
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

/-- One exceptional set covers all larger thresholds in both coordinates,
including thresholds chosen separately for each pair. -/
theorem crag_common :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ N : ℕ, 2^(20*n) ≤ N →
      ∃ E : Finset (ℕ × ℕ), (E.card:ℝ) ≤ B/2^n*(N:ℝ)^2 ∧
        ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, (x,y) ∉ E →
          ∀ R ≥ 2^(20*n)-1, ∀ K ≥ 2^(20*n)-1, CutPair R K x y := by
  obtain ⟨A,t,g⟩ := crag_one
  refine ⟨2*A,by positivity,fun n u N q => ?_⟩
  let R := 2^(20*n)-1
  obtain ⟨E,v,e⟩ := lost_symmetric (landingFailsOrLiesOnOrbit R) N
    (δ:=A/2^n) (g n N u q)
  refine ⟨E,v.trans_eq (by ring),fun x hx y hy m a s b r => ?_⟩
  obtain ⟨f,h⟩ := e x hx y hy m
  obtain ⟨i,j,k⟩ := arm_safe h s
  obtain ⟨l,p,z⟩ := arm_safe f r
  exact ⟨i,l,j,p,fun w d c => ⟨k w d c,z d w c.symm⟩⟩

theorem crag_finite_matrix :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ N ≥ 2^(20*n),
      ∀ R ≥ 2^(20*n)-1, ∀ Q : Set ℕ → Prop,
      |observation N Q - readMatrix R Q (cell R N)| ≤ B/2^n := by
  obtain ⟨B,t,g⟩ := crag_common
  refine ⟨B,t,fun n u N q R r Q => ?_⟩
  obtain ⟨E,v,e⟩ := g n u N q
  rw [← through_exact]
  exact pair_error (by positivity) v (fun x a y b z => (e x a y b z R r R r).query Q)

end CollatzConjecture.Ceiling.CommonOrbitTwentieth

namespace CollatzConjecture.Ceiling.CommonOrbitTwentieth
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork Frontier NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace MaximalOccupation ShortcutSparsity SparseTritDeficit ComponentContrast PassageCount UniformPassagePower CommonOrbitPower FullOccupation PrefixLandingLaw FirstLandingSurvival CertifiedTargetMargin
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

variable {w : ℕ → ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}
theorem crag_matrix (f : CellLaw w) (g : CommonLaw μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ R ≥ 2^(20*n)-1, ∀ Q : Set ℕ → Prop,
      |μ Q - readMatrix R Q (w R)| ≤ B/2^n := by
  obtain ⟨B,t,h⟩ := crag_finite_matrix
  refine ⟨B,t,fun n u R v Q => ?_⟩
  refine le_of_tendsto (((g.at_event Q).sub (table_event f R Q)).abs) ?_
  filter_upwards [eventually_ge_atTop (2^(20*n))] with N q
  exact h n u N q R v Q

end CollatzConjecture.Ceiling.CommonOrbitTwentieth

namespace CollatzConjecture.Ceiling.CommonOrbitTwentieth
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork Frontier NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace MaximalOccupation ShortcutSparsity SparseTritDeficit ComponentContrast PassageCount UniformPassagePower CommonOrbitPower FullOccupation PrefixLandingLaw FirstLandingSurvival CertifiedTargetMargin
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

variable {F : Finset (Set ℕ)} {A D₁ : Set ℕ} {w : ℕ → ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}
/-- At most 2(R+1) distinct sets carry all but O(R^(-1/20)) of the
limiting common-set law, with no bound on where two low paths will meet. -/
theorem crag_common_list (g : CommonLaw μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ R ≥ 2^(20*n)-1,
      (commonRows (range (R+1))).card ≤ 2*(R+1) ∧ μ (OutsideRows R) ≤ B/2^n := by
  obtain ⟨w,f⟩ := has_cell_law
  obtain ⟨B,t,h⟩ := crag_matrix f g
  refine ⟨B,t,fun n u R v => ⟨by simpa using commonRows_size (range (R+1)),?_⟩⟩
  have r := h n u R v (OutsideRows R)
  rw [absent_rows,sub_zero] at r
  exact (le_abs_self _).trans r

theorem crag_finite_list :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ N ≥ 2^(20*n), ∀ R ≥ 2^(20*n)-1,
      observation N (OutsideRows R) ≤ B/2^n := by
  obtain ⟨B,t,h⟩ := crag_finite_matrix
  refine ⟨B,t,fun n u N q R v => ?_⟩
  have r := h n u N q R v (OutsideRows R)
  rw [absent_rows,sub_zero] at r
  exact (le_abs_self _).trans r

end CollatzConjecture.Ceiling.CommonOrbitTwentieth

namespace CollatzConjecture.Ceiling.CommonOrbitTwentieth
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork Frontier NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace MaximalOccupation ShortcutSparsity SparseTritDeficit ComponentContrast PassageCount UniformPassagePower CommonOrbitPower FullOccupation PrefixLandingLaw FirstLandingSurvival CertifiedTargetMargin
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

variable {F : Finset (Set ℕ)} {A D₁ : Set ℕ} {w : ℕ → ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

open Fork Frontier
variable {b : ℕ → ℝ}

/-- The selected list uses x,y≤R, with no bound on where their paths meet.
The inequality holds for the limiting obstruction and for the exact empirical
test at each large enough N, using the very same list of targets. -/
theorem crag_adaptive (p : DensityList b) (h : CommonLaw μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ R ≥ 2^(20*n)-1,
      ∃ S : Finset ℕ, S.card ≤ 4*(R+1) ∧ CoversCharges R S ∧
        0 ≤ obstruction μ - selectedExcess S b ∧
        obstruction μ - selectedExcess S b ≤ B/2^n ∧
        ∀ N ≥ 2^(20*n),
          0 ≤ observation N Set.Infinite + 2*observation N OtherFork -
            selectedExcess S (densitiesAt N) ∧
          observation N Set.Infinite + 2*observation N OtherFork -
            selectedExcess S (densitiesAt N) ≤ B/2^n := by
  obtain ⟨A,t,g⟩ := crag_common_list h
  obtain ⟨B,u,f⟩ := crag_finite_list
  refine ⟨2*(A+B),by positivity,fun n l R v => ?_⟩
  obtain ⟨S,m,c⟩ := select_charges R
  obtain ⟨r,z⟩ := selected_interval p h c
  refine ⟨S,m,c,r,z.trans ?_,fun N q => ?_⟩
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((g _ l R v).2.trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right u.le) (by positivity))) (by norm_num)
  rw [← summary_selected, mul_div_assoc]
  obtain ⟨s,w⟩ := selected_bound c N
  exact ⟨s,w.trans (mul_le_mul_of_nonneg_left ((f _ l N q R v).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left t.le) (by positivity))) (by norm_num))⟩

end CollatzConjecture.Ceiling.CommonOrbitTwentieth

namespace CollatzConjecture.Ceiling.CommonOrbitTwentieth
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork Frontier NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace MaximalOccupation ShortcutSparsity SparseTritDeficit ComponentContrast PassageCount UniformPassagePower CommonOrbitPower FullOccupation PrefixLandingLaw FirstLandingSurvival CertifiedTargetMargin
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

variable {F : Finset (Set ℕ)} {A D₁ : Set ℕ} {w : ℕ → ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

open Fork Frontier
variable {b : ℕ → ℝ}
/-- An l1 estimate, hence uniform over all further target lists.
The bound counts retained targets, with no numerical bound on their height. -/
theorem crag_rank (p : DensityList b) (h : CommonLaw μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ S : Finset ℕ, S.card ≤ 4*2^(20*n) ∧
        ∀ J : Finset ℕ, (∑ z ∈ J \ S, |targetBalance b z|) ≤ B/2^n := by
  obtain ⟨B,t,g⟩ := crag_adaptive p h
  refine ⟨B,t,fun n u => ?_⟩
  obtain ⟨S,m,c,_,v,_⟩ := g n u _ le_rfl
  have z : 0 < (2:ℕ)^(20*n) := by positivity
  rw [Nat.sub_add_cancel z] at m
  exact ⟨S,m,fun J => (omitted_charge p h c J).trans v⟩

/-- At most O(2^(20*n)) individual charges can exceed B*2^(-21*n). -/
theorem crag_large (p : DensityList b) (h : CommonLaw μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ J : Finset ℕ,
      (∀ z ∈ J, B/2^(21*n) ≤ |targetBalance b z|) → J.card ≤ 5*2^(20*n) := by
  obtain ⟨B,t,g⟩ := crag_rank p h
  refine ⟨B,t,fun n u J l => ?_⟩
  obtain ⟨S,m,v⟩ := g n u
  have c : ∑ _z ∈ J \ S, B/2^(21*n) ≤ B/2^n :=
    (sum_le_sum (fun z r => l z (mem_sdiff.mp r).1)).trans (v J)
  rw [sum_const,nsmul_eq_mul] at c
  have a : ((J \ S).card:ℝ) ≤ 2^(20*n) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < B/2^(21*n) by positivity)
    refine c.trans_eq ?_
    rw [show 21*n = 20*n+n by omega,pow_add]
    field_simp
  have b : (J \ S).card ≤ 2^(20*n) := by exact_mod_cast a
  have e := le_trans (card_le_card (show J ⊆ S ∪ (J \ S) by
    intro z r
    by_cases q : z ∈ S
    · exact mem_union_left _ q
    exact mem_union_right _ (mem_sdiff.mpr ⟨r,q⟩))) (card_union_le ..)
  omega

end CollatzConjecture.Ceiling.CommonOrbitTwentieth
