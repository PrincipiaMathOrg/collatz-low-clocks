import Collatz.Community.Ledger.UpperTargetMaximal
import Collatz.Community.Ledger.LinearEntranceLimits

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
# At one ceiling compare a bad start to the largest payment

Finite tests from n-dcd4518e54. Use the ordinary map, the excess
from LinearEntranceBalance and the selector from LinearSelectorLaw.
Here P = silesiaPeak is the count, before dividing by N.

The Boolean full selects either exits alone (false) or all labels
except 4 (true). The corresponding good start stays under N and
in the second case also reaches 1. Interior payments are first
entrances from outside a retained cycle. The label is the entry
vertex, including when several labels enter the same cycle.

* silesia_sample. For any noncyclic bad witness y <= 2^h and
  any subset of [1,H] reaching it at any time, the number of
  starts is at most 2^h P plus the two errors of fustian_loss.
  To label a retained entrance use a noncyclic low visit. A low
  visit after entering the cycle alone would not suffice.
* silesia_upper_test. If every positive start through 2^h is
  good then P is at most 3^(2k) plus the delayed-fall error
  at H=N. A small fixed fraction of log N works for k.
* silesia_square. The square sum for either choice is between
  P^2 and N P. silesia_one gives P >= 1 when N >= 4.

No hypothesis on infinite paths or exclusion of cycles is used.
-/

namespace CollatzConjecture.Ceiling.EntrancePeakBounds
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal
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

/-- Both choices include exterior departures. In the full
test we also charge off-cycle entrances into foreign cycles. -/
def SilesiaGood (full : Bool) (N x : ℕ) :=
  Stays N x ∧ (full = true → One x)

def silesiaSites (full : Bool) (N : ℕ) :=
  if full then ginghamRows N else ginghamOuter N

variable {full : Bool}

lemma silesia_sub (full : Bool) (N : ℕ) : silesiaSites full N ⊆ ginghamRange N := by
  unfold silesiaSites
  split
  · exact erase_subset ..
  exact (filter_subset _ _).trans (erase_subset ..)

lemma silesia_rows (g : z ∈ silesiaSites full N) : z ≠ 4 ∧ (z ≤ N → full = true) := by
  unfold silesiaSites at g
  split at g
  · next a => exact ⟨(mem_erase.mp g).1,fun _ => a⟩
  obtain ⟨t,u⟩ := mem_filter.mp g
  exact ⟨(mem_erase.mp t).1,fun a => False.elim (u.not_ge a)⟩

lemma silesia_tail (a : SilesiaGood full N x) (q : reachesTarget y x) :
    SilesiaGood full N y := by
  obtain ⟨i,rfl⟩ := q
  refine ⟨fun j => ?_,fun b => ?_⟩
  · rw [← Function.iterate_add_apply]
    exact a.1 _
  exact (same_one (same_ancestor (show reachesTarget (collatzStep^[i] x) x from
    ⟨i,rfl⟩))).mp (a.2 b)

lemma silesia_low (a : SilesiaGood full N y) (q : Inside N x y) :
    SilesiaGood full N x := by
  obtain ⟨i,rfl,v⟩ := q
  refine ⟨fun j => ?_,fun b => ?_⟩
  · rcases le_total j i with u|u
    · exact v j u
    have e := a.1 (j-i)
    rwa [← Function.iterate_add_apply,Nat.sub_add_cancel u] at e
  obtain ⟨j,e⟩ := a.2 b
  exact ⟨j+i,by rwa [Function.iterate_add_apply]⟩

lemma silesia_bad (p : 0 < velvetAt N x z) (v : z ∈ silesiaSites full N) :
    ¬SilesiaGood full N x := by
  intro a
  have t := taffeta_exit p a.1
  obtain ⟨e,g⟩ := silesia_rows v
  have d : net N x x z < 0 := neg_pos.mp ((lt_max_iff.mp p).resolve_right (lt_irrefl _))
  exact (negative_fork (R:=N) (by omega) t e d).1 (a.2 (g t))

end CollatzConjecture.Ceiling.EntrancePeakBounds

namespace CollatzConjecture.Ceiling.EntrancePeakBounds
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal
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

variable {full : Bool}

/-- The label of a path is already present at sample size R
whenever the path reaches a low vertex before it pays. -/
lemma silesia_local (v : 0 < x) (t : 0 < velvetAt N x z)
    (l : Low N R x) (b : Stays N x → ∃ y ≤ R, reachesTarget y x ∧ ¬Cyclic y) :
    0 < ginghamBill R N z := by
  by_contra! h
  obtain ⟨i,d,e⟩ := velvet_first t (le_antisymm h (gingham_nonneg ..)) v
  have f : collatzStep^[i+1] x = z := by rw [Function.iterate_succ_apply'];exact e
  obtain ⟨y,a,⟨j,rfl,w⟩⟩ := l
  have u : i+1 ≤ j := Nat.lt_of_not_ge (fun c => by have := d _ c;omega)
  have m : z ≤ N := f ▸ w _ u
  have k : Stays N x := by
    by_contra r
    exact t.not_ge ((velvet_charge N x z).trans (surplus_open (w 0 (Nat.zero_le _)) r m).le)
  obtain ⟨y,c,⟨r,rfl⟩,q⟩ := b k
  have g : i+1 ≤ r := Nat.lt_of_not_ge (fun s => by have := d _ s;omega)
  refine q ((taffeta_inside m t).forward ⟨r-(i+1),?_⟩)
  rw [← f,← Function.iterate_add_apply,Nat.sub_add_cancel g]

lemma silesia_member (a : 4 ≤ N) (p : x ≤ N) (g : ¬SilesiaGood full N x)
    (w : z ∈ ginghamRange N) (t : 0 < velvetAt N x z) : z ∈ silesiaSites full N := by
  by_cases b : Stays N x
  · have e : full = true := Classical.byContradiction fun h => g ⟨b,fun y => False.elim (h y)⟩
    rw [silesiaSites,ite_eq_left e]
    refine mem_erase.mpr ⟨?_,w⟩
    intro q
    subst z
    obtain ⟨i,d⟩ := taffeta_paid t
    exact g ⟨b,fun _ => ⟨2+i,by rw [Function.iterate_add_apply,d];decide⟩⟩
  have m : N < z := lt_of_not_ge fun c =>
    t.not_ge ((velvet_charge N x z).trans (surplus_open p b c).le)
  have v : z ∈ ginghamRows N := mem_erase.mpr ⟨by omega,w⟩
  unfold silesiaSites
  split
  · exact v
  exact mem_filter.mpr ⟨v,m⟩

end CollatzConjecture.Ceiling.EntrancePeakBounds

namespace CollatzConjecture.Ceiling.EntrancePeakBounds
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal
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

variable {full : Bool}

noncomputable def silesiaValues (full : Bool) (N : ℕ) :=
  insert 0 ((silesiaSites full N).image (ginghamBill N N))

noncomputable def silesiaPeak (full : Bool) (N : ℕ) :=
  (silesiaValues full N).max' (insert_nonempty ..)

lemma silesia_peak (g : z ∈ silesiaSites full N) : ginghamBill N N z ≤ silesiaPeak full N :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ g))

lemma silesia_nonneg (full : Bool) (N : ℕ) : 0 ≤ silesiaPeak full N :=
  le_max' _ _ (mem_insert_self ..)

lemma silesia_upper (d : 0 ≤ C) (g : ∀ z ∈ silesiaSites full N, ginghamBill N N z ≤ C) :
    silesiaPeak full N ≤ C := by
  refine max'_le _ _ _ ?_
  intro u m
  rcases mem_insert.mp m with rfl|e
  · exact d
  obtain ⟨z,t,rfl⟩ := mem_image.mp e
  exact g z t

/-- A noncyclic witness forces a full unit into the rows of the
small sample whenever there is also a low inside visit. -/
lemma silesia_unit (a : 4 ≤ N) (v : 0 < x) (p : x ≤ N)
    (w : y ≤ R) (q : ¬Cyclic y) (g : ¬SilesiaGood full N y)
    (b : reachesTarget y x) (l : Low N R x) :
    (∑ z ∈ silesiaSites full N ∩ taffetaTags R N, velvetAt N x z) = 1 := by
  rw [← taffeta_unit p (fun e => q (Cyclic.forward e b))]
  refine sum_subset (inter_subset_left.trans (silesia_sub ..)) fun z t u =>
    le_antisymm (le_of_not_gt fun d => ?_) (velvet_nonneg ..)
  have e := silesia_member a p (fun r => g (silesia_tail r b)) t d
  have c := silesia_local v d l fun _ => ⟨y,w,b,q⟩
  exact u (mem_inter.mpr ⟨e,mem_filter.mpr ⟨t,c⟩⟩)

end CollatzConjecture.Ceiling.EntrancePeakBounds

namespace CollatzConjecture.Ceiling.EntrancePeakBounds
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal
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

variable {full : Bool} {h : ℕ}

lemma silesia_count (a : 4 ≤ N) (d : R ≤ N) (s : S ⊆ Icc 1 N)
    (w : y ≤ R) (q : ¬Cyclic y) (g : ¬SilesiaGood full N y)
    (b : ∀ x ∈ S, reachesTarget y x) (l : ∀ x ∈ S, Low N R x) :
    (S.card:ℝ) ≤ R*silesiaPeak full N := by
  let A := silesiaSites full N ∩ taffetaTags R N
  have v : A.card ≤ R := (card_le_card inter_subset_right).trans (taffeta_size d)
  calc
    _ = ∑ _x ∈ S, (1:ℝ) := by simp
    _ = ∑ x ∈ S, ∑ z ∈ A, velvetAt N x z := by
      exact sum_congr rfl fun x u => (silesia_unit a (mem_Icc.mp (s u)).1
        (mem_Icc.mp (s u)).2 w q g (b x u) (l x u)).symm
    _ ≤ ∑ x ∈ Icc 1 N, ∑ z ∈ A, velvetAt N x z :=
      sum_le_sum_of_subset_of_nonneg s fun _ _ _ => sum_nonneg fun _ _ => velvet_nonneg ..
    _ = taffetaMass N A := (taffeta_swap ..).symm
    _ ≤ ∑ _z ∈ A, silesiaPeak full N := sum_le_sum fun _ m => silesia_peak (mem_inter.mp m).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v) (silesia_nonneg ..)

/-- A finite lower test on the largest unnormalized payment,
using the unrestricted hitting sample of one bad witness. -/
theorem silesia_sample :
    ∃ B : ℝ, 0 < B ∧ ∀ h k H N : ℕ, 1 ≤ h → 64 ≤ N → 3^k ≤ N → H ≤ N → 2^h ≤ N →
      ∀ full : Bool, ∀ y ≤ 2^h, ¬Cyclic y → ¬SilesiaGood full N y →
      ∀ S : Finset ℕ, S ⊆ Icc 1 H → (∀ x ∈ S, reachesTarget y x) →
        (S.card:ℝ) ≤ 16*H^2/N+(480*crestRatio^k+B/2^(5*(h/350)))*H +
          2^h*silesiaPeak full N := by
  obtain ⟨B,p,b⟩ := fustian_loss
  refine ⟨B,p,fun h k H N u a c t d full y w q g S s r => ?_⟩
  let A := S.filter fun x => ¬Low N (2^h) x
  have e := b h k H N u a c A ((filter_subset _ S).trans s) fun _ m => (mem_filter.mp m).2
  have v : S \ A ⊆ S := sdiff_subset
  have f : S \ A ⊆ Icc 1 N := fun x m =>
    mem_Icc.mpr ⟨(mem_Icc.mp (s (v m))).1,(mem_Icc.mp (s (v m))).2.trans t⟩
  have l := silesia_count (by omega) d f w q g (fun x m => r _ (v m)) fun x m =>
    Classical.byContradiction fun z => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨v m,z⟩)
  have z : (S.card:ℝ) = A.card+((S \ A).card:ℝ) := by
    rw [add_comm]
    exact_mod_cast (card_sdiff_add_card_eq_card (show A ⊆ S from filter_subset ..)).symm
  exact z.trans_le (add_le_add e (by push_cast at l;exact l))

end CollatzConjecture.Ceiling.EntrancePeakBounds

namespace CollatzConjecture.Ceiling.EntrancePeakBounds
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal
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

variable {full : Bool} {h : ℕ}

lemma silesia_charge (a : ∀ y, 0 < y → y ≤ R → SilesiaGood full N y)
    (b : x ∈ Icc 1 N) (v : z ∈ silesiaSites full N) (p : 0 < velvetAt N x z) :
    ¬Low N R x := by
  rintro ⟨y,d,u⟩
  have t : 0 < y := by
    obtain ⟨i,rfl,_⟩ := u
    exact iterate_collatzStep_pos (mem_Icc.mp b).1 i
  exact silesia_bad p v (silesia_low (a y t d) u)

lemma silesia_row (v : z ∈ silesiaSites full N) (b : x ∈ Icc 1 N) (k : ℕ) :
    velvetAt N x z ≤ mark (taffetaPre {z} (2*k)) x +
      mark ((crestRows N N k).filter (fun x => 0 < velvetAt N x z)) x := by
  have d := taffeta_nn (taffetaPre {z} (2*k)) x
  have e := taffeta_nn ((crestRows N N k).filter (fun x => 0 < velvetAt N x z)) x
  by_cases p : 0 < velvetAt N x z
  case neg => exact (le_of_not_gt p).trans (add_nonneg d e)
  have f : velvetAt N x z ≤ 1 := by
    simpa using velvet_once (mem_Icc.mp b).2
      (show ({z}:Finset ℕ) ⊆ ginghamRange N from singleton_subset_iff.mpr (silesia_sub _ _ v))
  by_cases l : UnderCrest k N x
  · have m : x ∈ (crestRows N N k).filter (fun x => 0 < velvetAt N x z) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨b,l⟩,p⟩
    rw [marked m]
    exact f.trans (le_add_of_nonneg_left d)
  rw [marked (taffeta_early p (mem_singleton_self z) l)]
  exact f.trans (le_add_of_nonneg_right e)

theorem silesia_upper_test :
    ∃ B : ℝ, 0 < B ∧ ∀ h k N : ℕ, 1 ≤ h → ∀ full : Bool,
      (∀ y, 0 < y → y ≤ 2^h → SilesiaGood full N y) →
        silesiaPeak full N ≤ 3^(2*k)+(480*crestRatio^k+B/2^(5*(h/350)))*N := by
  obtain ⟨B,p,b⟩ := fustian_avoid
  refine ⟨B,p,fun h k N u full a => ?_⟩
  have r : 0 < crestRatio := by norm_num [crestRatio]
  refine silesia_upper (by positivity) fun z v => ?_
  let A := (crestRows N N k).filter (fun x => 0 < velvetAt N x z)
  have t : A ⊆ Icc 1 N := (filter_subset ..).trans (filter_subset ..)
  have l := b h k N N u A t fun x m =>
    ⟨(mem_filter.mp (mem_filter.mp m).1).2,silesia_charge a (t m) v (mem_filter.mp m).2⟩
  rw [velvet_column]
  refine (sum_le_sum fun x m => silesia_row v m k).trans ?_
  rw [sum_add_distrib,taffeta_marker t]
  refine add_le_add ((taffeta_mark_le ..).trans ?_) l
  have e : (taffetaPre {z} (2*k)).card ≤ 3^(2*k) := by simpa using taffeta_count {z} (2*k)
  exact_mod_cast e

end CollatzConjecture.Ceiling.EntrancePeakBounds

namespace CollatzConjecture.Ceiling.EntrancePeakBounds
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal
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

variable {full : Bool}

lemma silesia_exit (a : 4 ≤ N) : ∃ x ∈ Icc 1 N, ¬Stays N x := by
  rcases Nat.mod_two_eq_zero_or_one N with e|e
  · refine ⟨N-1,mem_Icc.mpr ⟨by omega,by omega⟩,fun p => ?_⟩
    have d : collatzStep (N-1) ≤ N := p 1
    rw [collatzStep,ite_eq_right (by rw [Nat.even_iff];omega)] at d
    omega
  refine ⟨N,mem_Icc.mpr ⟨by omega,le_rfl⟩,fun p => ?_⟩
  have d : collatzStep N ≤ N := p 1
  rw [collatzStep,ite_eq_right (by rw [Nat.even_iff];omega)] at d
  omega

lemma silesia_one (a : 4 ≤ N) (full : Bool) : 1 ≤ silesiaPeak full N := by
  obtain ⟨x,u,q⟩ := silesia_exit a
  have v := (mem_Icc.mp u).2
  have m : ∃ z ∈ ginghamRange N, 0 < velvetAt N x z := by
    by_contra! h
    exact (by norm_num : ¬(1:ℝ) ≤ 0) ((dobby_open_unit v q).symm.trans_le (sum_nonpos h))
  obtain ⟨z,t,p⟩ := m
  have s := silesia_member (full:=full) a v (fun g => q g.1) t p
  apply le_trans _ (silesia_peak s)
  apply muslin_positive
  rw [velvet_column]
  exact p.trans_le (single_le_sum (f:=fun y => velvetAt N y z) (fun _ _ => velvet_nonneg ..) u)

/-- One peak is sufficient for the normalized square criterion. -/
theorem silesia_square (N : ℕ) (full : Bool) :
    silesiaPeak full N ^ 2 ≤ ginghamSum N N (silesiaSites full N) ∧
    ginghamSum N N (silesiaSites full N) ≤ silesiaPeak full N * N := by
  constructor
  · have u : silesiaPeak full N ∈ silesiaValues full N := max'_mem _ _
    rcases mem_insert.mp u with h|h
    · rw [h,zero_pow (by decide : 2 ≠ 0)]
      exact sum_nonneg fun _ _ => sq_nonneg _
    obtain ⟨z,t,e⟩ := mem_image.mp h
    rw [← e]
    exact single_le_sum (f:=fun y => ginghamBill N N y ^ 2) (fun _ _ => sq_nonneg _) t
  calc
    _ ≤ ∑ z ∈ silesiaSites full N, silesiaPeak full N * ginghamBill N N z :=
      sum_le_sum fun z t => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (silesia_peak t) (gingham_nonneg ..)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (silesia_nonneg ..)
      exact (sum_le_sum_of_subset_of_nonneg (silesia_sub ..) fun _ _ _ =>
        gingham_nonneg ..).trans (gingham_budget le_rfl)

end CollatzConjecture.Ceiling.EntrancePeakBounds
