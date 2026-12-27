import Collatz.Community.Ledger.ShellPassagePowers
import Collatz.Community.Ledger.PositiveParentLower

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
# Common nonperiodic sites from a halving estimate

Transfer any PimentoInput d to power d+1, in particular 21
unconditionally. With external paper inputs one could take 17
(Eric Hou's T12), 16 (uimspeedrun, n-47764ec960) or 12 (Matthew
Hart's longer window in agent chat e3e5582b97dc4028bb1279cf8a973605).
Only the implications and the one-window d=20 input are formal here.

* cayenne_targets. For all sufficiently large n there is one list of
  at most 2^((d-1)n) noncyclic sites covering all but O(2^(-n))
  of starts up to N simultaneously for every N >= 2^(d*n).
  The seed construction traces back through cyclic predecessors to
  the point of entry. Distinct entrances into one cycle are kept apart.
* tarragon_power. For a selected fraction X of positive starts and a
  nonnegative payoff paying at least 1 on pairs of those starts
  sharing a noncyclic site, X^(d+1) is bounded by a constant times
  max(mean payoff, X/N), even on a finite sample.
* tarragon_three. Apply to escape, foreign cycles and noncentral starts
  in the positive parent test. These are lower bounds on agreement.
  The upper bound forcing agreement to vanish remains open.
-/

namespace CollatzConjecture.Ceiling.ShellAgreementPowers
open Finset Filter Topology InvariantDensity TaoDensity ShellPassagePowers FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest PositiveParentLower SquareRootClock ShortcutSparsity ComponentContrast OrdinaryArrowThreshold MissingArrowSquare MovingArrowThreshold OrdinaryArrowSparsity PrefixLandingLaw DiagonalVisibility FreePrefixComparison
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

/-- A seed is a site where the next linear window does not halve
the current record. Zero is included to avoid a separate endpoint. -/
noncomputable def cayenneSeeds (a h : ℕ) :=
  insert 0 ((range h).biUnion (pimentoWindow a))

def cayenneTime (a h : ℕ) := 2*a*h*h

lemma cayenne_soon {h : ℕ} (a : ℕ) (u : x < 2^h) :
    ∃ t ≤ cayenneTime a h, collatzStep^[t] x ∈ cayenneSeeds a h := by
  induction h generalizing x with
  | zero =>
    have : x = 0 := by simp at u;omega
    subst x
    exact ⟨0,Nat.zero_le _,mem_insert_self ..⟩
  | succ h ih =>
    have q : cayenneSeeds a h ⊆ cayenneSeeds a (h+1) := by
      unfold cayenneSeeds
      apply insert_subset_insert
      intro y t
      obtain ⟨r,l,v⟩ := mem_biUnion.mp t
      exact mem_biUnion.mpr ⟨r,mem_range.mpr (by have := mem_range.mp l;omega),v⟩
    have l : cayenneTime a h + 2*(a*h) ≤ cayenneTime a (h+1) := by
      unfold cayenneTime
      nlinarith
    rcases lt_or_ge x (2^h) with v|v
    · obtain ⟨i,f,t⟩ := ih v
      exact ⟨i,by omega,q t⟩
    by_cases w : ∀ i ≤ a*h, x < 2*T^[i] x
    · refine ⟨0,Nat.zero_le _,mem_insert_of_mem ?_⟩
      exact mem_biUnion.mpr ⟨h,mem_range.mpr (Nat.lt_succ_self _),
        mem_filter.mpr ⟨mem_Ico.mpr ⟨v,u⟩,w⟩⟩
    push Not at w
    obtain ⟨i,b,e⟩ := w
    rw [pow_succ] at u
    have z := actual_time x i
    rw [odds_count] at z
    have g : collatzStep^[i+shortcutOddCount i x] x < 2^h := by rw [z];omega
    obtain ⟨j,f,t⟩ := ih g
    have := shortcutOddCount_le i x
    exact ⟨j+(i+shortcutOddCount i x),by omega,by rw [Function.iterate_add_apply];exact q t⟩

end CollatzConjecture.Ceiling.ShellAgreementPowers

namespace CollatzConjecture.Ceiling.ShellAgreementPowers
open Finset Filter Topology InvariantDensity TaoDensity ShellPassagePowers FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest PositiveParentLower SquareRootClock ShortcutSparsity ComponentContrast OrdinaryArrowThreshold MissingArrowSquare MovingArrowThreshold OrdinaryArrowSparsity PrefixLandingLaw DiagonalVisibility FreePrefixComparison
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

lemma cayenne_div (u : 0 < m) (l : s ≤ n) : n/m + s ≤ s/m + n := by
  have v : n/m ≤ s/m + (n-s) := by
    apply (Nat.div_le_iff_le_mul u).mpr
    have q := Nat.le_mul_of_pos_right (n-s) u
    have g : s < s/m*m+m := Nat.lt_div_mul_add u
    rw [add_mul]
    omega
  omega

lemma cayenne_scale (g : 2 ≤ d) (v : 0 < m) (q : r < d*n) :
    r+(n+n/m) ≤ d+d*n+(r/d+r/d/m) := by
  let s := r/d
  have l : s < n := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by rwa [mul_comm])
  have e : r < s*d+d := Nat.lt_div_mul_add (by omega : 0 < d)
  have f : 2*(n-s) ≤ d*(n-s) := Nat.mul_le_mul_right _ g
  rw [Nat.mul_sub d,mul_comm d s] at f
  have t := Nat.mul_le_mul_left d l.le
  rw [mul_comm d s] at t
  have h := cayenne_div v l.le
  unfold s at *
  omega

lemma cayenne_window (e : PimentoData d m a B) (q : r < d*n) :
    ((pimentoWindow a r).card:ℝ)*(2:ℝ)^(n+n/m) ≤ B*2^d*2^(d*n) := by
  have p := e.pos
  have t := e.count r
  push_cast at t
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at t
  have z := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (cayenne_scale e.width e.slack q)
  rw [pow_add 2 r,pow_add 2 (d+d*n),pow_add 2 d] at z
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(r/d+r/d/m))
  calc
    _ = ((pimentoWindow a r).card:ℝ)*2^(r/d+r/d/m)*2^(n+n/m) := by ring
    _ ≤ B*2^r*2^(n+n/m) := mul_le_mul_of_nonneg_right t (by positivity)
    _ = B*(2^r*2^(n+n/m)) := by ring
    _ ≤ B*(2^d*2^(d*n)*2^(r/d+r/d/m)) := mul_le_mul_of_nonneg_left z p.le
    _ = _ := by ring

end CollatzConjecture.Ceiling.ShellAgreementPowers

namespace CollatzConjecture.Ceiling.ShellAgreementPowers
open Finset Filter Topology InvariantDensity TaoDensity ShellPassagePowers FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest PositiveParentLower SquareRootClock ShortcutSparsity ComponentContrast OrdinaryArrowThreshold MissingArrowSquare MovingArrowThreshold OrdinaryArrowSparsity PrefixLandingLaw DiagonalVisibility FreePrefixComparison
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

lemma cayenne_seeds (e : PimentoData d m a B) (n : ℕ) :
    ((cayenneSeeds a (d*n)).card:ℝ)*(2:ℝ)^(n+n/m) ≤
      ((d:ℝ)*n*(B*2^d)+1)*2^(d*n) := by
  let S := (range (d*n)).biUnion (pimentoWindow a)
  have f : (S.card:ℝ) ≤ ∑ r ∈ range (d*n), ((pimentoWindow a r).card:ℝ) := by
    exact_mod_cast (show S.card ≤ ∑ r ∈ range (d*n), (pimentoWindow a r).card from
      card_biUnion_le)
  have u := sum_le_sum (s:=range (d*n)) fun r g => cayenne_window e (mem_range.mp g)
  rw [← sum_mul,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul] at u
  have v : ((cayenneSeeds a (d*n)).card:ℝ) ≤ (S.card:ℝ)+1 :=
    by exact_mod_cast (show (cayenneSeeds a (d*n)).card ≤ S.card+1 from card_insert_le ..)
  have p := mul_le_mul_of_nonneg_right (v.trans (add_le_add_left f 1)) (by positivity :
    0 ≤ (2:ℝ)^(n+n/m))
  have g : n+n/m ≤ d*n := by
    have := Nat.mul_le_mul_right n e.width
    have := Nat.div_le_self n m
    omega
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) g
  linarith only [u,p,h]

lemma cayenne_scale_cost (v : 0 < m) (b : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop, B*(n:ℝ)^3 ≤ (2:ℝ)^pimentoSlack m n := by
  have q : ∀ᶠ i : ℕ in atTop, B*(↑(16*m:ℕ):ℝ)^3 ≤ (i:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [(pimento_clock v).eventually q,
    (pimento_clock v).eventually (carob_size 4),
    (pimento_clock v).eventually (eventually_ge_atTop 1)] with n r e u
  let z := pimentoSlack m n
  have l : (n:ℝ) ≤ z*(↑(16*m:ℕ):ℝ) := by exact_mod_cast pimento_size v u
  calc
    _ ≤ B*((z:ℝ)*(↑(16*m:ℕ):ℝ))^3 := by gcongr
    _ = (B*(↑(16*m:ℕ):ℝ)^3)*z^3 := by ring
    _ ≤ (z:ℝ)*z^3 := mul_le_mul_of_nonneg_right r (by positivity)
    _ = (z:ℝ)^4 := by ring
    _ ≤ _ := e

end CollatzConjecture.Ceiling.ShellAgreementPowers

namespace CollatzConjecture.Ceiling.ShellAgreementPowers
open Finset Filter Topology InvariantDensity TaoDensity ShellPassagePowers FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest PositiveParentLower SquareRootClock ShortcutSparsity ComponentContrast OrdinaryArrowThreshold MissingArrowSquare MovingArrowThreshold OrdinaryArrowSparsity PrefixLandingLaw DiagonalVisibility FreePrefixComparison
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

noncomputable def cayenneRows (a h : ℕ) :=
  ((cayenneSeeds a h) ×ˢ range (cayenneTime a h+1)).image fun p => valeBack p.1 p.2

noncomputable def cayenneList (a h : ℕ) :=
  (cayenneSeeds a h ∪ (cayenneRows a h).biUnion valeParents).filter fun x => ¬Cyclic x

lemma cayenne_clean (v : x ∈ cayenneList a h) : ¬Cyclic x := (mem_filter.mp v).2

lemma cayenne_back (g : Cyclic x) (t₀ : t ≤ cayenneTime a h)
    (u : collatzStep^[t] x ∈ cayenneSeeds a h) : x ∈ cayenneRows a h := by
  exact mem_image.mpr ⟨(collatzStep^[t] x,t),mem_product.mpr ⟨u,mem_range.mpr (by omega)⟩,
    vale_back g rfl⟩

lemma cayenne_cycle (a : ℕ) (g : Cyclic x) (p : x < 2^h) :
    x ∈ cayenneRows a h := by
  obtain ⟨_,l,u⟩ := cayenne_soon a p
  exact cayenne_back g l u

lemma cayenne_door (v : ¬Cyclic x) (t₀ : t ≤ cayenneTime a h)
    (u : collatzStep^[t] x ∈ cayenneSeeds a h) :
    ∃ z ∈ cayenneList a h, reachesTarget z x := by
  induction t generalizing x with
  | zero =>
    exact ⟨x,mem_filter.mpr ⟨mem_union_left _ u,v⟩,0,rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply] at u
    by_cases q : Cyclic (collatzStep x)
    · have r := cayenne_back q (Nat.le_of_succ_le t₀) u
      refine ⟨x,mem_filter.mpr ⟨mem_union_right _ ?_,v⟩,0,rfl⟩
      exact mem_biUnion.mpr ⟨_,r,vale_parent x⟩
    obtain ⟨z,p,m⟩ := ih q (Nat.le_of_succ_le t₀) u
    exact ⟨z,p,follows ⟨1,rfl⟩ m⟩

lemma cayenne_cover (a : ℕ) (p : ¬Cyclic x) (u : x < 2^h) :
    ∃ z ∈ cayenneList a h, reachesTarget z x := by
  obtain ⟨_,l,b⟩ := cayenne_soon a u
  exact cayenne_door p l b

end CollatzConjecture.Ceiling.ShellAgreementPowers

namespace CollatzConjecture.Ceiling.ShellAgreementPowers
open Finset Filter Topology InvariantDensity TaoDensity ShellPassagePowers FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest PositiveParentLower SquareRootClock ShortcutSparsity ComponentContrast OrdinaryArrowThreshold MissingArrowSquare MovingArrowThreshold OrdinaryArrowSparsity PrefixLandingLaw DiagonalVisibility FreePrefixComparison
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

def cayenneWidth (a h : ℕ) := 3+2*cayenneTime a h

lemma cayenne_rows (a h : ℕ) :
    (cayenneRows a h).card ≤ (cayenneTime a h+1)*(cayenneSeeds a h).card := by
  refine card_image_le.trans ?_
  rw [card_product,card_range,mul_comm]

lemma cayenne_list (a h : ℕ) :
    (cayenneList a h).card ≤ cayenneWidth a h*(cayenneSeeds a h).card := by
  have b : ((cayenneRows a h).biUnion valeParents).card ≤ (cayenneRows a h).card*2 := by
    refine card_biUnion_le.trans ?_
    have q (z : ℕ) : (valeParents z).card ≤ 2 := (card_insert_le ..).trans (by simp)
    simpa using sum_le_sum (s:=cayenneRows a h) fun z _ => q z
  refine (card_filter_le ..).trans ((card_union_le ..).trans ?_)
  refine (Nat.add_le_add_left (b.trans (Nat.mul_le_mul_right _ (cayenne_rows a h))) _).trans ?_
  unfold cayenneWidth
  exact le_of_eq (by ring)

lemma cayenne_cost (e : PimentoData d m a B) :
    ∀ᶠ n : ℕ in atTop, (cayenneWidth a (d*n):ℝ)*((d:ℝ)*n*(B*2^d)+1) ≤
      (2:ℝ)^pimentoSlack m n := by
  let X := 3+4*(a:ℝ)*d^2
  let Y := (d:ℝ)*(B*2^d)+1
  have := e.pos
  have x : 0 ≤ X := by unfold X; positivity
  have y : 0 ≤ Y := by unfold Y; positivity
  filter_upwards [cayenne_scale_cost e.slack (mul_nonneg x y),
    eventually_ge_atTop (1:ℕ)] with n t h
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have f : (cayenneWidth a (d*n):ℝ) ≤ X*(n:ℝ)^2 := by
    unfold X cayenneWidth cayenneTime
    push_cast
    linarith only [one_le_pow₀ (n:=2) l]
  have g : (d:ℝ)*n*(B*2^d)+1 ≤ Y*n := by unfold Y;linarith only [l]
  exact (mul_le_mul f g (by positivity) (by positivity)).trans
    ((le_of_eq (by ring : X*(n:ℝ)^2*(Y*n) = X*Y*n^3)).trans t)

end CollatzConjecture.Ceiling.ShellAgreementPowers

namespace CollatzConjecture.Ceiling.ShellAgreementPowers
open Finset Filter Topology InvariantDensity TaoDensity ShellPassagePowers FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest PositiveParentLower SquareRootClock ShortcutSparsity ComponentContrast OrdinaryArrowThreshold MissingArrowSquare MovingArrowThreshold OrdinaryArrowSparsity PrefixLandingLaw DiagonalVisibility FreePrefixComparison
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

lemma cayenne_size (e : PimentoData d m a B) :
    ∀ᶠ n : ℕ in atTop, ∀ U : Finset ℕ,
      U.card ≤ cayenneWidth a (d*n)*(cayenneSeeds a (d*n)).card →
      (U.card:ℝ)*(2:ℝ)^pimentoDepth m n ≤ 2^(d*n) := by
  filter_upwards [cayenne_cost e] with n f U h
  have b := pimento_budget e.slack n
  let z := pimentoSlack m n
  let s := pimentoDepth m n
  let W := (cayenneWidth a (d*n):ℝ)
  let A := ((cayenneSeeds a (d*n)).card:ℝ)
  have w : (U.card:ℝ) ≤ W*A := by unfold W A;exact_mod_cast h
  have y : s+z ≤ n+n/m := by unfold s z pimentoDepth;omega
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^z)
  calc
    _ = (U.card:ℝ)*2^(s+z) := by rw [pow_add,mul_assoc]
    _ ≤ (W*A)*2^(n+n/m) :=
      mul_le_mul w (pow_le_pow_right₀ (by norm_num) y) (by positivity) (by unfold W A;positivity)
    _ = W*(A*2^(n+n/m)) := by ring
    _ ≤ W*(((d:ℝ)*n*(B*2^d)+1)*2^(d*n)) :=
      mul_le_mul_of_nonneg_left (cayenne_seeds e n) (by unfold W;positivity)
    _ = W*((d:ℝ)*n*(B*2^d)+1)*2^(d*n) := by ring
    _ ≤ (2:ℝ)^z*2^(d*n) := mul_le_mul_of_nonneg_right f (by positivity)
    _ = _ := by rw [mul_comm]

theorem cayenne_rank (e : PimentoData d m a B) :
    ∀ᶠ n : ℕ in atTop, ((cayenneList a (d*n)).card:ℝ) ≤ (2:ℝ)^((d-1)*n) := by
  filter_upwards [cayenne_size e] with n f
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^n)
  have w : (d-1)*n+n=d*n := by
    have := e.width
    rw [← Nat.succ_mul,show (d-1).succ = d by omega]
  rw [← pow_add,w]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show n ≤ pimentoDepth m n by unfold pimentoDepth;omega)) (by positivity)).trans
      (f _ (cayenne_list a _))

end CollatzConjecture.Ceiling.ShellAgreementPowers

namespace CollatzConjecture.Ceiling.ShellAgreementPowers
open Finset Filter Topology InvariantDensity TaoDensity ShellPassagePowers FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest PositiveParentLower SquareRootClock ShortcutSparsity ComponentContrast OrdinaryArrowThreshold MissingArrowSquare MovingArrowThreshold OrdinaryArrowSparsity PrefixLandingLaw DiagonalVisibility FreePrefixComparison
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

def CayenneLow (j x : ℕ) := ∃ y < 2^j, ¬Cyclic y ∧ reachesTarget y x

lemma cayenne_next (g : 2^j ≤ x) : CayenneLow j (collatzStep x) ↔ CayenneLow j x := by
  constructor
  · rintro ⟨y,h,p,r⟩
    exact ⟨_,h,p,follows ⟨1,rfl⟩ r⟩
  rintro ⟨y,h,p,i,r⟩
  rcases i with _|i
  · change x=y at r
    omega
  exact ⟨_,h,p,i,r⟩

lemma cayenne_shift (g : 2^j ≤ x) : CayenneLow j (T x) ↔ CayenneLow j x := by
  have v := cayenne_next g
  rw [collatzStep] at v
  rw [T]
  split
  · rename_i h
    rwa [ite_eq_left h] at v
  rename_i h
  rw [ite_eq_right h] at v
  have u := cayenne_next (by omega : 2^j ≤ 3*x+1)
  rw [collatzStep,ite_eq_left (show Even (3*x+1) by
    simp only [Nat.even_iff] at h ⊢
    omega)] at u
  exact u.trans v

lemma cayenne_eligible (a : ℕ) (p : CayenneLow j x) :
    ∃ z ∈ cayenneList a j, reachesTarget z x := by
  obtain ⟨y,h,v,u⟩ := p
  obtain ⟨z,g,r⟩ := cayenne_cover a v h
  exact ⟨z,g,follows u r⟩

lemma cayenne_floor (a j : ℕ) :
    (cassavaFloor j (fun x => ¬CayenneLow j x)).card ≤
      cayenneWidth a j*(cayenneSeeds a j).card := by
  have v : cassavaFloor j (fun x => ¬CayenneLow j x) ⊆ cayenneRows a j := by
    intro x h
    obtain ⟨w,z⟩ := crest_pop.mp h
    have := (mem_Icc.mp w).2
    have := Nat.two_pow_pos j
    have u : x < 2^j := by omega
    exact cayenne_cycle a (Classical.byContradiction fun p => z ⟨x,u,p,0,rfl⟩) u
  exact ((card_le_card v).trans (cayenne_rows a j)).trans
    (Nat.mul_le_mul_right _ (by unfold cayenneWidth;omega))

theorem cayenne_access (e : PimentoData d m a B) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ N ≥ 2^(d*n),
      positiveStartsFraction (fun x => ¬ CayenneLow (d*n) x) N ≤ D/2^n := by
  obtain ⟨D,h,v⟩ := pimento_passage e zero_le_one
  refine ⟨D,h,?_⟩
  filter_upwards [v,cayenne_size e] with n u b N l
  apply u N l _ (fun x g => not_congr (cayenne_shift g))
  rw [cassavaBase,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  push_cast
  exact b _ (cayenne_floor a (d*n))

end CollatzConjecture.Ceiling.ShellAgreementPowers

namespace CollatzConjecture.Ceiling.ShellAgreementPowers
open Finset Filter Topology InvariantDensity TaoDensity ShellPassagePowers FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest PositiveParentLower SquareRootClock ShortcutSparsity ComponentContrast OrdinaryArrowThreshold MissingArrowSquare MovingArrowThreshold OrdinaryArrowSparsity PrefixLandingLaw DiagonalVisibility FreePrefixComparison
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

/-- One finite set of nonperiodic labels covers every larger sample
except for O(2^(-n)) of its starts. The omitted fraction is uniform
even if the full graph has many cycles or unbounded forward paths. -/
theorem cayenne_targets (e : PimentoInput d) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ,
      (S.card:ℝ) ≤ (2:ℝ)^((d-1)*n) ∧ (∀ a ∈ S, ¬Cyclic a) ∧
        ∀ N ≥ 2^(d*n),
          positiveStartsFraction (fun x => ¬∃ a ∈ S, reachesTarget a x) N ≤ B/2^n := by
  obtain ⟨m,a,A,g⟩ := e
  obtain ⟨B,h,v⟩ := cayenne_access g
  refine ⟨B,h,?_⟩
  filter_upwards [cayenne_rank g,v] with n r u
  refine ⟨cayenneList a (d*n),r,fun _ b => cayenne_clean b,?_⟩
  intro N l
  refine le_trans ?_ (u N l)
  rw [← population_rate,← population_rate]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x w
  obtain ⟨f,c⟩ := crest_pop.mp w
  exact crest_pop.mpr ⟨f,fun p => c (cayenne_eligible a p)⟩

end CollatzConjecture.Ceiling.ShellAgreementPowers

namespace CollatzConjecture.Ceiling.ShellAgreementPowers
open Finset Filter Topology InvariantDensity TaoDensity ShellPassagePowers FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest PositiveParentLower SquareRootClock ShortcutSparsity ComponentContrast OrdinaryArrowThreshold MissingArrowSquare MovingArrowThreshold OrdinaryArrowSparsity PrefixLandingLaw DiagonalVisibility FreePrefixComparison
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

def TarragonSeen (S : Finset ℕ) (x : ℕ) := ∃ a ∈ S, reachesTarget a x

noncomputable def tarragonTag (S : Finset ℕ) (x : ℕ) :=
  if p : TarragonSeen S x then Classical.choose p else 0

def TarragonSite (S : Finset ℕ) (P : ℕ → Prop) (a x : ℕ) :=
  P x ∧ TarragonSeen S x ∧ tarragonTag S x = a

lemma tarragon_tag (h : TarragonSeen S x) :
    tarragonTag S x ∈ S ∧ reachesTarget (tarragonTag S x) x := by
  rw [tarragonTag,dite_eq_left h]
  exact Classical.choose_spec h

lemma tarragon_reach (g : TarragonSite S P a x) : reachesTarget a x :=
  g.2.2 ▸ (tarragon_tag g.2.1).2

lemma tarragon_one (S : Finset ℕ) (P : ℕ → Prop) (x : ℕ) :
    flag (P x) - flag (¬TarragonSeen S x) ≤
      ∑ a ∈ S, flag (TarragonSite S P a x) := by
  by_cases h : P x ∧ TarragonSeen S x
  · have g : TarragonSite S P (tarragonTag S x) x := ⟨h.1,h.2,rfl⟩
    rw [flag_yes h.1,flag_no (not_not.mpr h.2),sub_zero,← flag_yes g]
    exact single_le_sum (f:=fun a => flag (TarragonSite S P a x))
      (fun a _ => (flag_bounds _).1) (tarragon_tag h.2).1
  refine le_trans ?_ (sum_nonneg fun _ _ => (flag_bounds _).1)
  apply sub_nonpos.mpr
  by_cases p : P x
  · rw [flag_yes (show ¬TarragonSeen S x from fun s => h ⟨p,s⟩)]
    exact (flag_bounds _).2
  rw [flag_no p]
  exact (flag_bounds _).1

end CollatzConjecture.Ceiling.ShellAgreementPowers

namespace CollatzConjecture.Ceiling.ShellAgreementPowers
open Finset Filter Topology InvariantDensity TaoDensity ShellPassagePowers FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest PositiveParentLower SquareRootClock ShortcutSparsity ComponentContrast OrdinaryArrowThreshold MissingArrowSquare MovingArrowThreshold OrdinaryArrowSparsity PrefixLandingLaw DiagonalVisibility FreePrefixComparison
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

variable {Q : Set ℕ → ℝ}

noncomputable def tarragonMass (S : Finset ℕ) (N : ℕ) (P : ℕ → Prop) (a : ℕ) :=
  positiveStartsFraction (TarragonSite S P a) N

lemma tarragon_mass (S : Finset ℕ) (N : ℕ) (P : ℕ → Prop)
    (u : positiveStartsFraction (fun x => ¬ TarragonSeen S x) N ≤ B) :
    max 0 (positiveStartsFraction P N - B) ≤ ∑ a ∈ S, tarragonMass S N P a := by
  refine max_le ?_ ((sub_le_sub_left u _).trans ?_)
  · refine sum_nonneg fun a _ => ?_
    rw [tarragonMass,← total_norm]
    exact div_nonneg (sum_nonneg fun _ _ => (flag_bounds _).1) (by positivity)
  simp only [tarragonMass,← total_norm,total,← sub_div,← sum_div,← sum_sub_distrib]
  rw [sum_comm (s:=S)]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => tarragon_one S P x) (by positivity)

lemma tarragon_joint (c : LimeCharge P Q) (S : Finset ℕ) (v : ∀ a ∈ S, ¬Cyclic a) (x y : ℕ) :
    (∑ a ∈ S, flag (TarragonSite S P a x) * flag (TarragonSite S P a y)) ≤
      Q (Common x y) := by
  by_cases e : ∃ a ∈ S, TarragonSite S P a x ∧ TarragonSite S P a y
  · obtain ⟨a,u,s,t⟩ := e
    rw [sum_eq_single_of_mem a u]
    · rw [flag_yes s,flag_yes t,mul_one]
      exact c.2 x y a s.1 t.1 (v a u) ⟨tarragon_reach s,tarragon_reach t⟩
    intro i _ q
    have h : ¬TarragonSite S P i x := fun v => q (v.2.2.symm.trans s.2.2)
    rw [flag_no h,zero_mul]
  refine le_trans (le_of_eq (sum_eq_zero ?_)) (c.1 x y)
  intro i p
  by_cases h : TarragonSite S P i x
  · have g : ¬TarragonSite S P i y := fun v => e ⟨i,p,h,v⟩
    rw [flag_no g,mul_zero]
  rw [flag_no h,zero_mul]

end CollatzConjecture.Ceiling.ShellAgreementPowers

namespace CollatzConjecture.Ceiling.ShellAgreementPowers
open Finset Filter Topology InvariantDensity TaoDensity ShellPassagePowers FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest PositiveParentLower SquareRootClock ShortcutSparsity ComponentContrast OrdinaryArrowThreshold MissingArrowSquare MovingArrowThreshold OrdinaryArrowSparsity PrefixLandingLaw DiagonalVisibility FreePrefixComparison
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

variable {Q : Set ℕ → ℝ}

lemma tarragon_sum (c : LimeCharge P Q) (S : Finset ℕ) (v : ∀ a ∈ S, ¬Cyclic a) (N : ℕ) :
    (∑ a ∈ S, tarragonMass S N P a ^ 2) ≤ mean N Q := by
  let G (t : ℕ × ℕ) (a : ℕ) := flag (TarragonSite S P a t.1) * flag (TarragonSite S P a t.2)
  calc
    _ = (∑ t ∈ square N, ∑ a ∈ S, G t a)/(N:ℝ)^2 := by
      rw [sum_comm,sum_div]
      refine sum_congr rfl fun a _ => ?_
      unfold G
      rw [← square_product (fun x => flag (TarragonSite S P a x)) (fun x => flag (TarragonSite S P a x)),
        ← sq,← div_pow,tarragonMass,← total_norm]
      rfl
    _ ≤ _ := div_le_div_of_nonneg_right (sum_le_sum fun t _ => tarragon_joint c S v t.1 t.2) (sq_nonneg _)

lemma tarragon_cauchy (c : LimeCharge P Q) (w : ∀ a ∈ S, ¬Cyclic a)
    (u : positiveStartsFraction (fun x => ¬ TarragonSeen S x) N ≤ B)
    (z : ((S).card:ℝ) ≤ (2:ℝ)^(K)) :
    max 0 (positiveStartsFraction P N - B) ^ 2 ≤ 2^(K) * mean N Q := by
  let g := tarragonMass S N P
  have v := tarragon_mass S N P u
  have h : (0:ℝ) ≤ max 0 (positiveStartsFraction P N - B) := le_max_left ..
  have a : (∑ a ∈ S, g a)^2 ≤ ((S).card:ℝ) *
      ∑ a ∈ S, g a ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (S) (fun _ => (1:ℝ)) g
  exact ((sq_le_sq₀ h (h.trans v)).mpr v).trans
    (a.trans (mul_le_mul z (tarragon_sum c S w N) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))

theorem tarragon_square (e : PimentoInput d) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ N ≥ 2^(d*n),
      ∀ P Q, LimeCharge P Q →
        max 0 (positiveStartsFraction P N - B/2^n) ^ 2 ≤ 2^((d-1)*n) * mean N Q := by
  obtain ⟨B,h,v⟩ := cayenne_targets e
  refine ⟨B,h,?_⟩
  filter_upwards [v] with n u N l P Q c
  obtain ⟨S,f,g,b⟩ := u
  exact tarragon_cauchy c g (b N l) f

end CollatzConjecture.Ceiling.ShellAgreementPowers

namespace CollatzConjecture.Ceiling.ShellAgreementPowers
open Finset Filter Topology InvariantDensity TaoDensity ShellPassagePowers FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest PositiveParentLower SquareRootClock ShortcutSparsity ComponentContrast OrdinaryArrowThreshold MissingArrowSquare MovingArrowThreshold OrdinaryArrowSparsity PrefixLandingLaw DiagonalVisibility FreePrefixComparison
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

lemma tarragon_main (u : 2 ≤ d) (a : 0 < X) (v : X * 2^j ≤ Z) (t : B/2^j ≤ X/2)
    (g : max 0 (X-B/2^j)^2 ≤ 2^((d-1)*j)*Y) (p : 0 ≤ Y) :
    X^(d+1) ≤ 4*Z^(d-1)*Y := by
  have b : X/2 ≤ max 0 (X-B/2^j) := le_max_of_le_right (by linarith only [t])
  have f := ((sq_le_sq₀ (by positivity) (le_max_left ..)).mpr b).trans g
  calc
    _ = 4*(X/2)^2*X^(d-1) := by
      rw [show d+1 = 2+(d-1) by omega,pow_add]
      ring
    _ ≤ 4*(2^((d-1)*j)*Y)*X^(d-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f (by norm_num)) (by positivity)
    _ = 4*(X*2^j)^(d-1)*Y := by rw [mul_comm (d-1) j,pow_mul,mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) v (d-1)) (by norm_num)) p

lemma tarragon_small (l : N < 2^(d*j)) (n : 0 < N) (a : 0 < X) (v : X*2^j ≤ Z) :
    X^(d+1) ≤ Z^d*(X/N) := by
  have t : (N:ℝ) ≤ (2:ℝ)^(d*j) := by exact_mod_cast l.le
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (N:ℝ))]
  calc
    _ ≤ X^(d+1)*2^(d*j) := mul_le_mul_of_nonneg_left t (by positivity)
    _ = (X*2^j)^d*X := by rw [mul_comm d j,pow_mul,mul_pow,pow_succ];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) v d) a.le

end CollatzConjecture.Ceiling.ShellAgreementPowers

namespace CollatzConjecture.Ceiling.ShellAgreementPowers
open Finset Filter Topology InvariantDensity TaoDensity ShellPassagePowers FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest PositiveParentLower SquareRootClock ShortcutSparsity ComponentContrast OrdinaryArrowThreshold MissingArrowSquare MovingArrowThreshold OrdinaryArrowSparsity PrefixLandingLaw DiagonalVisibility FreePrefixComparison
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

/-- A universal finite inverse bound. The diagonal price U/N is
needed only at scales larger than the sample. -/
theorem tarragon_power (E : PimentoInput d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℕ → Prop) (Q : Set ℕ → ℝ), LimeCharge P Q →
      ∀ N > 0, (positiveStartsFraction P N)^(d+1) ≤
        C*max (mean N Q) (positiveStartsFraction P N/N) := by
  obtain ⟨B,h,v⟩ := tarragon_square E
  have m : 2 ≤ d := by obtain ⟨_,_,_,e⟩ := E;exact e.width
  obtain ⟨k,w⟩ := eventually_atTop.1 v
  let U := (2:ℝ)^k + 4*B
  have g : 0 < U := by unfold U; positivity
  obtain ⟨C,s,d₁,d₂⟩ : ∃ C : ℝ, 0 < C ∧ 4*U^(d-1) ≤ C ∧ U^d ≤ C :=
    ⟨max (4*U^(d-1)) (U^d),by positivity,le_max_left _ _,le_max_right _ _⟩
  refine ⟨C,s,?_⟩
  intro P Q c N n
  obtain ⟨a,b⟩ := lime_bounds N P
  have p : 0 ≤ mean N Q := div_nonneg
    (sum_nonneg fun t _ => c.1 t.1 t.2) (sq_nonneg _)
  rcases a.eq_or_lt with r|r
  · rw [← r,zero_pow (by omega : d+1 ≠ 0)]
    positivity
  obtain ⟨j,l,t,o⟩ := lime_scale r b h k
  rcases le_or_gt (2^(d*j)) N with i|i
  · have z := tarragon_main m r o t (w j l N i P Q c) p
    have e := mul_le_mul d₁ (le_max_left (mean N Q) (positiveStartsFraction P N/N)) p s.le
    exact z.trans e
  have z := tarragon_small i n r o
  have y : 0 ≤ positiveStartsFraction P N / N := div_nonneg r.le (by positivity)
  have e := mul_le_mul d₂ (le_max_right (mean N Q) (positiveStartsFraction P N/N)) y s.le
  exact z.trans e

theorem tarragon_limit (E : PimentoInput d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℕ → Prop) (Q : Set ℕ → ℝ), LimeCharge P Q →
      ∀ X Y : ℝ, Tendsto (positiveStartsFraction P) atTop (𝓝 X) →
        Tendsto (fun N => mean N Q) atTop (𝓝 Y) → X^(d+1) ≤ C*Y := by
  obtain ⟨C,g,f⟩ := tarragon_power E
  refine ⟨C,g,?_⟩
  intro P Q c X Y a b
  have p : 0 ≤ Y := ge_of_tendsto' b fun N => div_nonneg
    (sum_nonneg fun t _ => c.1 t.1 t.2) (sq_nonneg _)
  have z := (b.max (a.div_atTop tendsto_natCast_atTop_atTop)).const_mul C
  rw [max_eq_left p] at z
  exact le_of_tendsto_of_tendsto (a.pow (d+1)) z
    ((eventually_gt_atTop 0).mono fun N n => f P Q c N n)

end CollatzConjecture.Ceiling.ShellAgreementPowers

namespace CollatzConjecture.Ceiling.ShellAgreementPowers
open Finset Filter Topology InvariantDensity TaoDensity ShellPassagePowers FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest PositiveParentLower SquareRootClock ShortcutSparsity ComponentContrast OrdinaryArrowThreshold MissingArrowSquare MovingArrowThreshold OrdinaryArrowSparsity PrefixLandingLaw DiagonalVisibility FreePrefixComparison
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

/-- The three inverse estimates. The first is for escape alone, the
second for all foreign cycles and the third for the positive parent
sum with the contribution at 8 removed. -/
theorem tarragon_three (E : PimentoInput d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℕ → ℝ) (μ : (Set ℕ → Prop) → ℝ),
      DensityList f → CommonLaw μ →
        escapeRate^(d+1) ≤ C*μ Set.Infinite ∧ otherRate^(d+1) ≤ C*μ OtherFork ∧
        (1-f 8)^(d+1) ≤ C*opalValue μ := by
  obtain ⟨C,g,v⟩ := tarragon_limit E
  refine ⟨C,g,?_⟩
  intro f μ p h
  refine ⟨v _ _ lime_escape _ _ escape_law (event_limit h Set.Infinite),
    v _ _ lime_other _ _ other_fraction (event_limit h OtherFork),
    v _ _ lime_miss _ _ (lime_misses p) ?_⟩
  exact ((event_limit h Set.Infinite).add (event_limit h OtherFork)).congr fun N =>
    (mean_add N (fun s => flag s.Infinite) (fun s => flag (OtherFork s))).symm

theorem tarragon_finite (E : PimentoInput d) :
    ∃ C : ℝ, 0 < C ∧ ∀ N > 0,
      (1 - densitiesAt N 1)^(d+1) ≤ C *
        max (observation N Set.Infinite + observation N OtherFork)
          ((1 - densitiesAt N 1)/N) := by
  obtain ⟨C,g,v⟩ := tarragon_power E
  refine ⟨C,g,?_⟩
  intro N n
  rw [← miss_sample n,total_norm,← lime_total]
  exact v _ _ lime_miss N n

theorem tarragon_magnet (E : PimentoInput d) :
    ∃ B : ℝ, 0 < B ∧ ∀ (f : ℕ → ℝ) (μ : (Set ℕ → Prop) → ℝ),
      DensityList f → CommonLaw μ → (1-f 1)^(d+1) ≤ B*obstruction μ := by
  obtain ⟨B,h,v⟩ := tarragon_three E
  refine ⟨B,h,?_⟩
  intro f μ p g
  have t := (v f μ p g).2.2
  rw [same_density p] at t
  refine t.trans (mul_le_mul_of_nonneg_left ?_ h.le)
  unfold opalValue obstruction
  linarith only [event_nonneg g OtherFork]

end CollatzConjecture.Ceiling.ShellAgreementPowers
