import Collatz.Community.Ledger.AnyDateVisit
import Collatz.Community.Ledger.UpperTargetMaximal
import Collatz.Community.Ledger.BulkComponentLaw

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
# Uniform sparse visits and the set of sites on a component ray

Proof of items 1 and 2 of n-f20ee643ce for the ordinary graph F.
Uses AnyDateVisit (n-d6462f9c03) twice and UpperTargetMaximal
(n-e99bad3b05) at a smaller starting scale. BulkComponentLaw
provides a canonical choice of the representing ray.

* sarsenet_bound. Suppose n>=1, H>=2^(560 n), A above K,
  card(A)*2^(16 n)<=K. Among all starts 1,...,N, a fraction at
  most B/2^(5 n) reach A before first seeing [1,H]. No upper on
  N, height or duration. Includes paths never reaching that floor.
* sarsenet_union. Count starts below the middle cutoff Y directly.
  For larger starts charge the target, including skipped peaks,
  or the first landing in [Y/2,Y) which fails the low test inside K.
* sarsenet_clean. With an arbitrarily small exceptional fraction,
  every path can be read from a fixed low point before any visit
  to a sublinear list. The exceptional fraction is uniform in N.
* sarsenet_transfer and sarsenet_any. For each escaping component
  fix one representative ray. On bounded components use the empty
  set. The actual visited subset of the list and the representative
  subset agree outside a single small exceptional set, simultaneously
  for every test of the subset. Lists may be chosen after sampling.
* sarsenet_test. Uniform smallness of hits of all sparse lists is
  equivalent to NoDivergentOrbit.

The upper in the last test is open. The finite-clock measurements
of items 3 and 4 are separate.
-/

namespace CollatzConjecture.Ceiling.SparseHighVisitSets
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility UpperTargetMaximal AnyDateVisit BulkComponentLaw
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

/-- A visit on the ordinary path strictly before the first
point at or below H. A path need never reach the floor. -/
def SarsenetHit (H : ℕ) (A : Finset ℕ) (x : ℕ) :=
  ∃ i : ℕ, collatzStep^[i] x ∈ A ∧ ∀ j ≤ i, H < collatzStep^[j] x

noncomputable def sarsenetFail (K H M : ℕ) := population (fun x => ¬Low K H x) M

/-- Charge a shortcut omission at its source, so no change of
the height in the target list is necessary. -/
noncomputable def sarsenetPeers (A : Finset ℕ) := A ∪ A.image (fun z => (z-1)/3)

lemma sarsenet_size (A : Finset ℕ) : (sarsenetPeers A).card ≤ 2*A.card := by
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)

lemma sarsenet_fail (u : ∀ z ∈ A, K < z) (v : SarsenetHit H A x) : ¬ Low K H x := by
  obtain ⟨i,m,a⟩ := v
  rintro ⟨y,h,j,rfl,b⟩
  rcases le_total j i with w|w
  · exact (a j w).not_ge h
  exact (u _ m).not_ge (b i w)

lemma sarsenet_start (h : x ∈ A) (v : 2^k ≤ x) : BeforeFloor k A x :=
  ⟨0,fun j g => by rw [show j = 0 by omega,Function.iterate_zero_apply];exact v,h⟩

lemma sarsenet_prev (h : 2^k ≤ x) (v : BeforeFloor k A (T x)) : BeforeFloor k A x := by
  obtain ⟨i,t,q⟩ := v
  refine ⟨i+1,?_,by rw [Function.iterate_succ_apply];exact q⟩
  intro j b
  cases j with
  | zero => exact h
  | succ j =>
    rw [Function.iterate_succ_apply]
    exact t j (by omega)

lemma sarsenet_half (x : ℕ) : x ≤ 2 * T x := by
  rcases Nat.even_or_odd x with ⟨v,rfl⟩|o
  · rw [← two_mul,T_even]
  rw [T_odd o]
  omega

end CollatzConjecture.Ceiling.SparseHighVisitSets

namespace CollatzConjecture.Ceiling.SparseHighVisitSets
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility UpperTargetMaximal AnyDateVisit BulkComponentLaw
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

lemma sarsenet_move (m : collatzStep^[i] x ∈ A)
    (w : ∀ j ≤ i, H < collatzStep^[j] x) :
    x ∈ sarsenetPeers A ∨
    ∃ t < i, collatzStep^[t] (T x) ∈ A ∧ ∀ j ≤ t, H < collatzStep^[j] (T x) := by
  by_cases q : x ∈ sarsenetPeers A
  · exact Or.inl q
  right
  have b : 0 < i := by
    by_contra! h
    rw [show i = 0 by omega,Function.iterate_zero_apply] at m
    exact q (mem_union_left _ m)
  have a : ∃ n, 0 < n ∧ n ≤ i ∧ T x = collatzStep^[n] x := by
    rcases Nat.even_or_odd x with ⟨v,rfl⟩|o
    · exact ⟨1,by decide,b,by rw [← two_mul,T_even];simp [collatzStep]⟩
    have d : collatzStep x = 3*x+1 := by
      rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)]
    have l : 2 ≤ i := by
      by_contra! z
      rw [show i = 1 by omega,Function.iterate_one,d] at m
      exact q (mem_union_right _ (mem_image.mpr ⟨_,m,by omega⟩))
    refine ⟨2,by decide,l,?_⟩
    change T x = collatzStep (collatzStep x)
    rw [d,← T_odd o]
    simp [collatzStep]
  obtain ⟨n,u,l,h⟩ := a
  refine ⟨i-n,by omega,?_,?_⟩
  · rwa [h,← Function.iterate_add_apply,Nat.sub_add_cancel l]
  intro j c
  rw [h,← Function.iterate_add_apply]
  exact w _ (by omega)

/-- Either charge the target, or pay for a failed landing
from the first point below the intermediate power of two. -/
lemma sarsenet_branch (u : ∀ z ∈ A, K < z)
    (m : collatzStep^[i] x ∈ A) (w : ∀ j ≤ i, H < collatzStep^[j] x) (q : 2^k ≤ x) :
    BeforeFloor (k+1) (sarsenetPeers A) x ∨
      BeforeFloor k (sarsenetFail K H (2^(k+1))) x := by
  induction i using Nat.strong_induction_on generalizing x with
  | ind i ih =>
    by_cases b : 2^(k+1) ≤ x
    case neg =>
      right
      refine sarsenet_start (crest_pop.mpr ⟨mem_Icc.mpr
        ⟨(one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans q,by omega⟩,sarsenet_fail u ⟨i,m,w⟩⟩) q
    rcases sarsenet_move m w with g|⟨t,a,h,l⟩
    · exact Or.inl (sarsenet_start g b)
    have d := sarsenet_half x
    have n : 2^k ≤ T x := by rw [pow_succ] at b;omega
    exact (ih t a h l n).imp (sarsenet_prev b) (sarsenet_prev q)

end CollatzConjecture.Ceiling.SparseHighVisitSets

namespace CollatzConjecture.Ceiling.SparseHighVisitSets
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility UpperTargetMaximal AnyDateVisit BulkComponentLaw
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

/-- The first term pays for starts already below the intermediate
level, even when the whole sample extends beyond that level. -/
theorem sarsenet_union (k N H : ℕ) (u : ∀ z ∈ A, K < z) :
    (population (SarsenetHit H A) N).card ≤
    (sarsenetFail K H (min N (2^(k+1)))).card +
      ((population (BeforeFloor (k+1) (sarsenetPeers A)) N).card +
       (population (BeforeFloor k (sarsenetFail K H (2^(k+1)))) N).card) := by
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  intro x m
  obtain ⟨d,w⟩ := crest_pop.mp m
  obtain ⟨a,b⟩ := mem_Icc.mp d
  by_cases q : x ≤ 2^(k+1)
  · exact mem_union_left _ (crest_pop.mpr ⟨mem_Icc.mpr ⟨a,le_min b q⟩,sarsenet_fail u w⟩)
  obtain ⟨i,t,g⟩ := w
  rw [pow_succ] at q
  refine mem_union_right _ (mem_union.mpr ?_)
  exact (sarsenet_branch u t g (by omega : 2^k ≤ x)).imp
    (fun h => crest_pop.mpr ⟨d,h⟩) (fun h => crest_pop.mpr ⟨d,h⟩)

lemma sarsenet_square (n : ℕ) : ((n:ℝ)+1)^2 ≤ 4*2^n := by
  rcases Nat.even_or_odd n with ⟨m,rfl⟩|⟨m,rfl⟩
  · have u : (m:ℝ)+1 ≤ 2^m := by exact_mod_cast (show m+1 ≤ 2^m from Nat.lt_two_pow_self)
    have v : (↑(m+m:ℕ):ℝ)+1 ≤ 2*(2:ℝ)^m := by push_cast;linarith
    exact (pow_le_pow_left₀ (by positivity) v 2).trans_eq (by rw [pow_add];ring)
  have u : (m:ℝ)+1 ≤ 2^m := by exact_mod_cast (show m+1 ≤ 2^m from Nat.lt_two_pow_self)
  have v : (↑(2*m+1:ℕ):ℝ)+1 ≤ 2*(2:ℝ)^m := by push_cast;linarith
  refine (pow_le_pow_left₀ (by positivity) v 2).trans ?_
  rw [mul_pow,← pow_mul,show (2:ℝ)^2=4 by norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    (by omega : m*2 ≤ 2*m+1)) (by norm_num)

lemma sarsenet_price {D : ℝ} (p : (A.card:ℝ)*2^(8*n) ≤ D*2^k) :
    visitPrice k n A ≤ (1486848*D+1)*2^k := by
  have v := mul_le_mul_of_nonneg_right (sarsenet_square n)
    (by positivity : 0 ≤ (A.card:ℝ)*2^(7*n))
  rw [mul_assoc 4,← mul_assoc ((2:ℝ)^n),mul_right_comm ((2:ℝ)^n) (A.card:ℝ),← pow_add,
      show n+7*n=8*n by omega] at v
  unfold visitPrice
  linarith only [v,p]

end CollatzConjecture.Ceiling.SparseHighVisitSets

namespace CollatzConjecture.Ceiling.SparseHighVisitSets
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility UpperTargetMaximal AnyDateVisit BulkComponentLaw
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

lemma sarsenet_visits :
    ∃ B : ℝ, 0 < B ∧ ∀ k n N : ℕ, 1 ≤ n → 175*n ≤ k → ∀ A : Finset ℕ, ∀ D : ℝ,
      (A.card:ℝ)*2^(8*n) ≤ D*2^k →
      ((population (BeforeFloor k A) N).card:ℝ)*2^(5*n) ≤ B*(1486848*D+1)*N := by
  obtain ⟨B,h,v⟩ := arbitrary_visit
  refine ⟨B,h,?_⟩
  intro k n N p g A D e
  apply le_of_mul_le_mul_right _ (pow_pos (by norm_num : (0:ℝ) < 2) k)
  exact (v k n N p g A).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sarsenet_price e) h.le) (Nat.cast_nonneg _)).trans_eq (by ring))

lemma sarsenet_crest (n : ℕ) : crestRatio^(224*n)*2^(8*n) ≤ 1 := by
  rw [show 224*n=28*(8*n) by omega,pow_mul,← mul_pow]
  exact pow_le_one₀ (by unfold crestRatio;norm_num) (by unfold crestRatio;norm_num)

lemma sarsenet_age {B : ℝ} (p : 0 ≤ B) (n : ℕ) :
    B/2^(5*(560*n/350)) * 2^(8*n) ≤ B*32 := by
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_assoc,show (32:ℝ) = 2^5 by norm_num,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) p

lemma sarsenet_room (a : 1 ≤ n) (b : 2^(560*n) ≤ K) :
    64 ≤ K ∧ 3^(224*n) ≤ K ∧
    ∃ k : ℕ, 175*n ≤ k ∧ 2^(k+1)*2^(8*n) ≤ K ∧ K < 2*(2^(k+1)*2^(8*n)) := by
  have x : 0 < K := lt_of_lt_of_le (by positivity) b
  have q : 560*n ≤ Nat.log 2 K := Nat.le_log_of_pow_le (by decide) b
  refine ⟨?_,?_,Nat.log 2 K - 8*n - 1,by omega,?_,?_⟩
  · exact le_trans (show 64 = (2:ℕ)^6 by decide).le
      ((Nat.pow_le_pow_right (by decide) (by omega)).trans b)
  · refine (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _).trans ?_
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans b
  · rw [← pow_add,show Nat.log 2 K - 8*n - 1 + 1 + 8*n = Nat.log 2 K by omega]
    exact Nat.pow_log_le_self _ x.ne'
  rw [← pow_add,show Nat.log 2 K - 8*n - 1 + 1 + 8*n = Nat.log 2 K by omega,
    Nat.mul_comm,← pow_succ]
  exact Nat.lt_pow_succ_log_self (by decide) _

end CollatzConjecture.Ceiling.SparseHighVisitSets

namespace CollatzConjecture.Ceiling.SparseHighVisitSets
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility UpperTargetMaximal AnyDateVisit BulkComponentLaw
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

lemma sarsenet_first (a : 64 ≤ K) (l : M*2^(8*n) ≤ K) :
    16*(M:ℝ)^2/K * 2^(8*n) ≤ 16*M := by
  have b : (M:ℝ)*2^(8*n) ≤ K := by exact_mod_cast l
  have t : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ t).mpr
  exact le_trans (le_of_eq (by ring : 16*(M:ℝ)^2 * 2^(8*n) =
    (16*M) * ((M:ℝ)*2^(8*n)))) (mul_le_mul_of_nonneg_left b (by positivity))

lemma sarsenet_bad :
    ∃ B : ℝ, 0 < B ∧ ∀ n K M : ℕ, 1 ≤ n → 2^(560*n) ≤ K → M*2^(8*n) ≤ K →
      ((sarsenetFail K (2^(560*n)) M).card:ℝ)*2^(8*n) ≤ B*M := by
  obtain ⟨B,h,b⟩ := fustian_loss
  refine ⟨496+32*B,by positivity,?_⟩
  intro n K M a g v
  obtain ⟨l,d,_⟩ := sarsenet_room a g
  let S := sarsenetFail K (2^(560*n)) M
  have t := b (560*n) (224*n) M K (by omega) l d S
    (fun _ x => (crest_pop.mp x).1) (fun _ x => (crest_pop.mp x).2)
  refine (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (2:ℝ)^(8*n))).trans ?_
  have q := mul_le_mul_of_nonneg_right (sarsenet_crest n) (Nat.cast_nonneg (α:=ℝ) M)
  have w := mul_le_mul_of_nonneg_right (sarsenet_age h.le n) (Nat.cast_nonneg (α:=ℝ) M)
  linarith only [sarsenet_first l v,q,w]

lemma sarsenet_peers (m : A.card*2^(16*n) ≤ K) (g : K < 2*(2^(k+1)*2^(8*n))) :
    ((sarsenetPeers A).card:ℝ) * 2^(8*n) ≤ 4 * (2:ℝ)^(k+1) := by
  have w : (sarsenetPeers A).card*2^(16*n) ≤ 4*2^(k+1)*2^(8*n) := by
    refine (Nat.mul_le_mul_right _ (sarsenet_size A)).trans ?_
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 (m.trans g.le)).trans_eq (by ring)
  rw [show 16*n=8*n+8*n by omega,pow_add,← Nat.mul_assoc] at w
  exact_mod_cast Nat.le_of_mul_le_mul_right w (by positivity)

end CollatzConjecture.Ceiling.SparseHighVisitSets

namespace CollatzConjecture.Ceiling.SparseHighVisitSets
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility UpperTargetMaximal AnyDateVisit BulkComponentLaw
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

/-- A high list can be anywhere, with no constraint on the
number of turns before the visit. The bound is uniform in the
sample size, including samples starting below the middle cutoff. -/
theorem sarsenet_sparse :
    ∃ B : ℝ, 0 < B ∧ ∀ n K N : ℕ, 1 ≤ n → 2^(560*n) ≤ K → ∀ A : Finset ℕ,
      (∀ z ∈ A, K < z) → A.card*2^(16*n) ≤ K →
      ((population (SarsenetHit (2^(560*n)) A) N).card:ℝ)*2^(5*n) ≤ B*N := by
  obtain ⟨B,h,b⟩ := sarsenet_bad
  obtain ⟨C,j,c⟩ := sarsenet_visits
  refine ⟨B + (C*(1486848*4+1) + C*(1486848*(2*B)+1)),by positivity,?_⟩
  intro n K N a g A u m
  obtain ⟨_,_,k,q,r,v⟩ := sarsenet_room a g
  let M := min N (2^(k+1))
  have p := b n K M a g ((Nat.mul_le_mul_right _ (min_le_right ..)).trans r)
  have f : ((sarsenetFail K (2^(560*n)) M).card:ℝ)*2^(5*n) ≤ B*N := by
    refine le_trans ?_ (p.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (min_le_left N _)) h.le))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have t := c (k+1) n N a (by omega) _ 4 (sarsenet_peers m v)
  have y := b n K (2^(k+1)) a g r
  push_cast at y
  have w := c k n N a q _ (2*B) (y.trans_eq (by rw [pow_succ];ring))
  have x := Nat.cast_le (α:=ℝ) |>.mpr (sarsenet_union k N (2^(560*n)) u)
  rw [Nat.cast_add,Nat.cast_add] at x
  refine (mul_le_mul_of_nonneg_right x (by positivity : 0 ≤ (2:ℝ)^(5*n))).trans ?_
  rw [add_mul,add_mul,add_mul,add_mul]
  exact add_le_add f (add_le_add t w)

/-- The floor and height may have any relative size. -/
theorem sarsenet_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ n K N H : ℕ, 1 ≤ n → 2^(560*n) ≤ H → ∀ A : Finset ℕ,
      (∀ z ∈ A, K < z) → A.card*2^(16*n) ≤ K →
      ((population (SarsenetHit H A) N).card:ℝ)*2^(5*n) ≤ B*N := by
  obtain ⟨B,h,b⟩ := sarsenet_sparse
  refine ⟨B,h,?_⟩
  intro n K N H a v A u m
  let W := A.filter (H < ·)
  have s : population (SarsenetHit H A) N ⊆ population (SarsenetHit (2^(560*n)) W) N := by
    intro x g
    obtain ⟨q,i,l,r⟩ := crest_pop.mp g
    exact crest_pop.mpr ⟨q,i,mem_filter.mpr ⟨l,r _ le_rfl⟩,fun j t => v.trans_lt (r j t)⟩
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card s))
    (by positivity : 0 ≤ (2:ℝ)^(5*n))).trans ?_
  apply b n (max K H) N a (v.trans (le_max_right ..)) W
  · intro z d
    obtain ⟨q,r⟩ := mem_filter.mp d
    exact max_lt (u z q) r
  exact (Nat.mul_le_mul_right _ (card_filter_le ..)).trans (m.trans (le_max_left ..))

end CollatzConjecture.Ceiling.SparseHighVisitSets

namespace CollatzConjecture.Ceiling.SparseHighVisitSets
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility UpperTargetMaximal AnyDateVisit BulkComponentLaw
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

/-- No prescribed separation between powers of H and K.
A small enough fixed proportion of sites, at a large enough
fixed floor, works uniformly for all samples and lists. -/
theorem sarsenet_uniform (e : 0 < ε) :
    ∃ L D : ℕ, 1 ≤ L ∧ 1 ≤ D ∧ ∀ K N H : ℕ, L ≤ H → ∀ A : Finset ℕ,
      (∀ z ∈ A, K < z) → A.card*D ≤ K →
      ((population (SarsenetHit H A) N).card:ℝ) ≤ ε*N := by
  obtain ⟨B,h,b⟩ := sarsenet_bound
  have t : Tendsto (fun n : ℕ => B/(2:ℝ)^(5*n)) atTop (𝓝 0) := by
    simp_rw [pow_mul]
    exact tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n,g,a⟩ := ((t.eventually (gt_mem_nhds e)).and (eventually_ge_atTop 1)).exists
  refine ⟨2^(560*n),2^(16*n),one_le_pow₀ (by decide),one_le_pow₀ (by decide),?_⟩
  intro K N H l A u m
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(5*n) by positivity)
  have w := (div_lt_iff₀ (show (0:ℝ) < 2^(5*n) by positivity)).mp g
  exact (b n K N H a l A u m).trans ((mul_le_mul_of_nonneg_right w.le
    (Nat.cast_nonneg N)).trans_eq (by ring))

/-- The sublinear condition is in integers so that the list may
be built adaptively without specifying an asymptotic formula. -/
def SarsenetLists (U : ℕ → Finset ℕ) :=
  (∀ᶠ K : ℕ in atTop, ∀ z ∈ U K, K < z) ∧
  ∀ D : ℕ, ∀ᶠ K : ℕ in atTop, (U K).card*D ≤ K

theorem sarsenet_lists (e : 0 < ε) {U : ℕ → Finset ℕ} (a : SarsenetLists U) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ᶠ K : ℕ in atTop, ∀ N H : ℕ, L ≤ H →
      ((population (SarsenetHit H (U K)) N).card:ℝ) ≤ ε*N := by
  obtain ⟨L,D,l,_,q⟩ := sarsenet_uniform e
  exact ⟨L,l,(a.1.and (a.2 D)).mono fun K g N H v => q K N H v _ g.1 g.2⟩

end CollatzConjecture.Ceiling.SparseHighVisitSets

namespace CollatzConjecture.Ceiling.SparseHighVisitSets
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility UpperTargetMaximal AnyDateVisit BulkComponentLaw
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

/-- Can mark the low vertex before any visit to the list.
The initial and final vertices of the prefix are included. -/
def SarsenetSafe (H : ℕ) (A : Finset ℕ) (x : ℕ) :=
  ∃ i : ℕ, collatzStep^[i] x ≤ H ∧ ∀ j ≤ i, collatzStep^[j] x ∉ A

lemma sarsenet_safe (u : ∀ z ∈ A, H < z) (q : Low K H x) (t : ¬SarsenetHit H A x) :
    SarsenetSafe H A x := by
  obtain ⟨_,w,i,rfl,_⟩ := q
  have b : ∃ j : ℕ, collatzStep^[j] x ≤ H := ⟨i,w⟩
  refine ⟨Nat.find b,Nat.find_spec b,?_⟩
  intro j l m
  have v : j < Nat.find b := l.lt_of_ne (by
    rintro rfl
    exact (u _ m).not_ge (Nat.find_spec b))
  exact t ⟨j,m,fun i h => lt_of_not_ge (Nat.find_min b (h.trans_lt v))⟩

lemma sarsenet_floor (e : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ N H : ℕ, L ≤ H →
      ∃ M : ℕ, ((sarsenetFail M H N).card:ℝ) ≤ ε*N := by
  obtain ⟨B,h,b⟩ := sarsenet_bad
  have t : Tendsto (fun n : ℕ => B/(2:ℝ)^(8*n)) atTop (𝓝 0) := by
    simp_rw [pow_mul]
    exact tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n,g,a⟩ := ((t.eventually (gt_mem_nhds e)).and (eventually_ge_atTop 1)).exists
  refine ⟨2^(560*n),one_le_pow₀ (by decide),?_⟩
  intro N H l
  let M := max (2^(560*n)) (N*2^(8*n))
  refine ⟨M,?_⟩
  have s : sarsenetFail M H N ⊆ sarsenetFail M (2^(560*n)) N := by
    intro x q
    obtain ⟨i,v⟩ := crest_pop.mp q
    refine crest_pop.mpr ⟨i,?_⟩
    rintro ⟨y,d,w⟩
    exact v ⟨y,d.trans l,w⟩
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(8*n) by positivity)
  have w := (div_lt_iff₀ (show (0:ℝ) < 2^(8*n) by positivity)).mp g
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card s))
    (by positivity : 0 ≤ (2:ℝ)^(8*n))).trans ?_
  exact (b n M N a (le_max_left ..) (le_max_right ..)).trans
    ((mul_le_mul_of_nonneg_right w.le (Nat.cast_nonneg N)).trans_eq (by ring))

theorem sarsenet_clean (e : 0 < ε) {U : ℕ → Finset ℕ} (a : SarsenetLists U) :
    ∃ H, 1 ≤ H ∧ ∀ᶠ K : ℕ in atTop, ∀ N,
      ((population (fun x => ¬SarsenetSafe H (U K) x) N).card:ℝ) ≤ ε*N := by
  obtain ⟨L,l,g⟩ := sarsenet_floor (half_pos e)
  obtain ⟨D,_,t⟩ := sarsenet_lists (half_pos e) a
  let H := max L D
  refine ⟨H,l.trans (le_max_left ..),?_⟩
  filter_upwards [t,a.1,eventually_ge_atTop H] with K q u v
  intro N
  obtain ⟨M,b⟩ := g N H (le_max_left ..)
  have s : population (fun x => ¬SarsenetSafe H (U K) x) N ⊆
      sarsenetFail M H N ∪ population (SarsenetHit H (U K)) N := by
    intro x m
    obtain ⟨r,h⟩ := crest_pop.mp m
    by_cases w : SarsenetHit H (U K) x
    · exact mem_union_right _ (crest_pop.mpr ⟨r,w⟩)
    exact mem_union_left _ (crest_pop.mpr ⟨r,fun z =>
      h (sarsenet_safe (fun i d => v.trans_lt (u i d)) z w)⟩)
  have c := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card s).trans (card_union_le ..))
  rw [Nat.cast_add] at c
  exact c.trans ((add_le_add b (q N H (le_max_right ..))).trans_eq (by ring))

end CollatzConjecture.Ceiling.SparseHighVisitSets

namespace CollatzConjecture.Ceiling.SparseHighVisitSets
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility UpperTargetMaximal AnyDateVisit BulkComponentLaw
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

/-- A fixed ray on each escaping component, and the empty set
on bounded components. Any invariant family differing from the
actual orbit in only finitely many places also suffices. -/
def SarsenetRays (g : ℕ → Set ℕ) :=
  (∀ x y, Same x y → g x = g y) ∧ ∀ x, ∀ᶠ z : ℕ in atTop, reachesTarget z x ↔ z ∈ g x

noncomputable def sarsenetRay (x : ℕ) : Set ℕ :=
  if Bounded x then ∅ else {z | reachesTarget z (ridgeRoot x)}

lemma sarsenet_tail (x i : ℕ) :
    ∀ᶠ z : ℕ in atTop, reachesTarget z x ↔ reachesTarget z (collatzStep^[i] x) := by
  let L := (range (i+1)).sup fun j => collatzStep^[j] x
  filter_upwards [eventually_gt_atTop L] with z l
  refine ⟨?_,fun m => follows ⟨i,rfl⟩ m⟩
  rintro ⟨j,rfl⟩
  have b : i ≤ j := by
    by_contra! h
    exact l.not_ge (le_sup (s:=range (i+1)) (f:=fun a => collatzStep^[a] x)
      (mem_range.mpr (by omega)))
  exact ⟨j-i,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel b]⟩

lemma sarsenet_same (v : Same x y) :
    ∀ᶠ z : ℕ in atTop, reachesTarget z x ↔ reachesTarget z y := by
  obtain ⟨i,j,t⟩ := Same.iff_paths.mp v
  filter_upwards [sarsenet_tail x i,sarsenet_tail y j] with z l r
  rw [l,t,← r]

theorem sarsenet_canonical : SarsenetRays sarsenetRay := by
  constructor
  · intro x y h
    obtain ⟨i,j,t⟩ := Same.iff_paths.mp h
    have d : Bounded x ↔ Bounded y :=
      (ancestor_bounded (show reachesTarget (collatzStep^[j] y) x from ⟨i,t⟩)).trans
        (ancestor_bounded (show reachesTarget (collatzStep^[j] y) y from ⟨j,rfl⟩)).symm
    rw [sarsenetRay,sarsenetRay,ridge_same h,d]
  intro x
  unfold sarsenetRay
  by_cases a : Bounded x
  · rw [ite_eq_left a]
    obtain ⟨L,h⟩ := a
    filter_upwards [eventually_gt_atTop L] with z u
    exact iff_of_false (fun ⟨i,w⟩ => u.not_ge (w ▸ h i)) (by simp)
  rw [ite_eq_right a]
  exact sarsenet_same (ridge_true x)

end CollatzConjecture.Ceiling.SparseHighVisitSets

namespace CollatzConjecture.Ceiling.SparseHighVisitSets
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility UpperTargetMaximal AnyDateVisit BulkComponentLaw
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

def SarsenetAgree (g : ℕ → Set ℕ) (A : Finset ℕ) (x : ℕ) :=
  ∀ z ∈ A, reachesTarget z x ↔ z ∈ g x

lemma sarsenet_after (t : SarsenetSafe H A x) {g : ℕ → Set ℕ} (a : SarsenetRays g)
    (q : ∀ y ≤ H, SarsenetAgree g A y) :
    SarsenetAgree g A x := by
  obtain ⟨i,u,l⟩ := t
  have v : Same x (collatzStep^[i] x) := Same.iff_paths.mpr ⟨i,0,rfl⟩
  intro z m
  rw [a.1 _ _ v,← q _ u z m]
  refine ⟨?_,fun h => follows ⟨i,rfl⟩ h⟩
  rintro ⟨j,rfl⟩
  have r : i ≤ j := le_of_not_gt fun h => l j h.le m
  exact ⟨j-i,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel r]⟩

lemma sarsenet_fixed {g : ℕ → Set ℕ} (a : SarsenetRays g) {U : ℕ → Finset ℕ}
    (b : SarsenetLists U) (H : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ x ≤ H, SarsenetAgree g (U K) x := by
  have w : ∀ᶠ z : ℕ in atTop, ∀ x ∈ range (H+1), reachesTarget z x ↔ z ∈ g x :=
    (Finset.eventually_all _).mpr fun x _ => a.2 x
  obtain ⟨M,t⟩ := eventually_atTop.mp w
  filter_upwards [eventually_ge_atTop M,b.1] with K l u
  exact fun x h z m => t z (l.trans (u z m).le) x (mem_range.mpr (Nat.lt_succ_iff.mpr h))

/-- Whole visited subsets agree with the chosen component rays
outside one exceptional set, simultaneously for every test of the
list. No growth condition relates K to the sample size N. -/
theorem sarsenet_transfer (e : 0 < ε) {g : ℕ → Set ℕ} (a : SarsenetRays g)
    {U : ℕ → Finset ℕ} (b : SarsenetLists U) :
    ∀ᶠ K : ℕ in atTop, ∀ N,
      ((population (fun x => ¬SarsenetAgree g (U K) x) N).card:ℝ) ≤ ε*N := by
  obtain ⟨H,_,v⟩ := sarsenet_clean e b
  filter_upwards [v,sarsenet_fixed a b H] with K h t
  intro N
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h N)
  intro x m
  obtain ⟨u,l⟩ := crest_pop.mp m
  exact crest_pop.mpr ⟨u,fun w => l (sarsenet_after w a t)⟩

/-- Uniform agreement also holds for lists chosen after seeing
the sample, since the finite-scale estimate is uniform over A. -/
theorem sarsenet_any (e : 0 < ε) {g : ℕ → Set ℕ} (a : SarsenetRays g) :
    ∃ D L : ℕ, 1 ≤ D ∧ ∀ K ≥ L, ∀ A : Finset ℕ, (∀ z ∈ A, K < z) → A.card*D ≤ K →
      ∀ N, ((population (fun x => ¬SarsenetAgree g A x) N).card:ℝ) ≤ ε*N := by
  obtain ⟨P,_,h⟩ := sarsenet_floor (half_pos e)
  obtain ⟨Q,D,_,d,t⟩ := sarsenet_uniform (half_pos e)
  let H := max P Q
  have w : ∀ᶠ z : ℕ in atTop, ∀ x ∈ range (H+1), reachesTarget z x ↔ z ∈ g x :=
    (Finset.eventually_all _).mpr fun x _ => a.2 x
  obtain ⟨M,v⟩ := eventually_atTop.mp w
  refine ⟨D,max M H,d,?_⟩
  intro K l A u b N
  obtain ⟨W,r⟩ := h N H (le_max_left ..)
  have f : ∀ x ≤ H, SarsenetAgree g A x :=
    fun x i z m => v z (((le_max_left ..).trans l).trans (u z m).le) x
      (mem_range.mpr (Nat.lt_succ_iff.mpr i))
  have s : population (fun x => ¬SarsenetAgree g A x) N ⊆
      sarsenetFail W H N ∪ population (SarsenetHit H A) N := by
    intro x m
    obtain ⟨q,j⟩ := crest_pop.mp m
    by_cases g : SarsenetHit H A x
    · exact mem_union_right _ (crest_pop.mpr ⟨q,g⟩)
    exact mem_union_left _ (crest_pop.mpr ⟨q,fun y => j (sarsenet_after
      (sarsenet_safe (fun z i => ((le_max_right ..).trans l).trans_lt (u z i)) y g) a f)⟩)
  have c := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card s).trans (card_union_le ..))
  rw [Nat.cast_add] at c
  exact c.trans ((add_le_add r (t K N H (le_max_right ..) A u b)).trans_eq (by ring))

end CollatzConjecture.Ceiling.SparseHighVisitSets

namespace CollatzConjecture.Ceiling.SparseHighVisitSets
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility UpperTargetMaximal AnyDateVisit BulkComponentLaw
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

def SarsenetSeen (A : Finset ℕ) (x : ℕ) := ∃ z ∈ A, reachesTarget z x

/-- Uniform integrability of hits of arbitrary sparse lists is
equivalent to boundedness. The converse only needs singleton lists
and the sample through the putative unbounded start. -/
theorem sarsenet_test :
    NoDivergentOrbit ↔ ∀ ε : ℝ, 0 < ε →
      ∃ D L : ℕ, 1 ≤ D ∧ ∀ K ≥ L, ∀ A : Finset ℕ, (∀ z ∈ A, K < z) → A.card*D ≤ K →
        ∀ N, ((population (SarsenetSeen A) N).card:ℝ) ≤ ε*N := by
  constructor
  · intro h ε e
    obtain ⟨D,L,d,g⟩ := sarsenet_any e sarsenet_canonical
    refine ⟨D,L,d,?_⟩
    intro K l A u m N
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (g K l A u m N)
    intro x v
    obtain ⟨r,z,t,w⟩ := crest_pop.mp v
    refine crest_pop.mpr ⟨r,fun a => ?_⟩
    have q := (a z t).mp w
    rw [sarsenetRay,ite_eq_left (show Bounded x from h _ (mem_Icc.mp r).1)] at q
    exact q
  intro b x a
  have v : (0:ℝ) < x := by exact_mod_cast a
  obtain ⟨D,L,_,d⟩ := b (1/(2*x)) (by positivity)
  refine ⟨max D L,fun i => ?_⟩
  by_contra! h
  let z := collatzStep^[i] x
  have g : ∀ y ∈ ({z} : Finset ℕ), max D L < y := by
    intro y m
    rw [mem_singleton.mp m]
    exact h
  have r := d _ (le_max_right D L) _ g (by rw [card_singleton,one_mul];exact le_max_left ..) x
  have p : x ∈ population (SarsenetSeen {z}) x :=
    crest_pop.mpr ⟨mem_Icc.mpr ⟨a,le_rfl⟩,z,mem_singleton_self _,i,rfl⟩
  have f : (1:ℝ) ≤ (population (SarsenetSeen {z}) x).card :=
    by exact_mod_cast (show 1 ≤ (population (SarsenetSeen {z}) x).card from
      card_pos.mpr ⟨x,p⟩)
  have w : (1:ℝ)/(2*x)*x = 1/2 := by field_simp
  linarith only [f,r,w]

end CollatzConjecture.Ceiling.SparseHighVisitSets
