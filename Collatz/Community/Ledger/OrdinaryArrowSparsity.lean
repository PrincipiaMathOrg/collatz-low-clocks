import Collatz.Community.Ledger.MissingArrowSquare
import Collatz.Community.Ledger.CommonOrbitTwentieth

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
# A single sparse list of last low crossings for all sufficiently deep tables

Start with MissingArrowSquare. Take j >= 1, N >= 2^(20j), n >= 33j.
Consider a path following the recorded arrows to its first missing
source z at least 2N. Its last y below 2N is odd, at least N/2,
and at least n-1 steps away from z. Doubling y if necessary supplies
the first n-1 steps.

* jasper_rare. If the number u of odd departures in the first
  20j shortcuts from y satisfied 34(u+14) <= 429j, those shortcuts
  would finish by date n-1 and end below y, a contradiction.
* jasper_sparse, jasper_list. All last low crossings, at all such
  depths together, lie in one list of size <= 5100 N / 2^j. For
  each depth the number of high bins has that bound too.
* jasper_saving. Take L >= 2. If 2^a (t+1)^2 N <= L*2^j,
  at most 285600 N / 2^a ORIGINAL starts reach a missing high
  source within t ordinary steps without previously falling below L.
  The depth n may be chosen separately on each path.

Uses ShortcutSparsity for a parity count and CommonOrbitTwentieth
for the price of reaching a list before a fall. Sparse bins alone
do not upper-bound their largest mass.
-/

namespace CollatzConjecture.Ceiling.OrdinaryArrowSparsity
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock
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

variable {F₁ : ℕ → Prop}

/-- The suffix after the last source below the top of the octave. -/
def JasperRun (N n y z m : ℕ) :=
  y < 2*N ∧ 0 < m ∧ collatzStep^[m] y = z ∧
  (∀ i < m, collatzStep^[i] y ∈ onyxSources N n) ∧
  ∀ i, 0 < i → i ≤ m → 2*N ≤ collatzStep^[i] y

lemma jasper_last (a : x < 2*N) (b : 2*N ≤ z)
    (w : RubyStop (onyxSources N n) x z) :
    ∃ i m : ℕ, RubyWalk (onyxSources N n) x (collatzStep^[i] x) ∧
      JasperRun N n (collatzStep^[i] x) z m ∧
      ∀ j ≤ i, collatzStep^[j] x ∈ onyxSources N n := by
  obtain ⟨_,r,f,g⟩ := w
  let L := (range (r+1)).filter (fun i => collatzStep^[i] x < 2*N)
  have h : L.Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),a⟩⟩
  let i := L.max' h
  obtain ⟨j,l⟩ := mem_filter.mp (L.max'_mem h)
  have u : i < r := by
    have := mem_range.mp j
    change i < r+1 at this
    change collatzStep^[i] x < 2*N at l
    have v : i ≠ r := fun e => l.not_ge ((congrArg (fun k => collatzStep^[k] x) e).trans f ▸ b)
    omega
  refine ⟨i,r-i,⟨i,rfl,fun _ e => g _ (e.trans u)⟩,?_,fun _ e => g _ (e.trans_lt u)⟩
  refine ⟨l,by omega,?_,?_,?_⟩
  · rw [← Function.iterate_add_apply,Nat.sub_add_cancel u.le]
    exact f
  · intro j q
    rw [← Function.iterate_add_apply]
    exact g _ (by omega)
  intro k p q
  rw [← Function.iterate_add_apply]
  by_contra! e
  have t : k+i ∈ L := mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩
  have s : k+i ≤ i := le_max' L _ t
  omega

lemma jasper_exit (p : JasperRun N n y z m) :
    N ≤ 2*y ∧ Odd y := by
  obtain ⟨a,b,_,_,w⟩ := p
  have u : 2*N ≤ collatzStep y := w 1 (by decide) b
  rw [collatzStep] at u
  split at u
  · omega
  rename_i h
  exact ⟨by omega,Nat.not_even_iff_odd.mp h⟩

end CollatzConjecture.Ceiling.OrdinaryArrowSparsity

namespace CollatzConjecture.Ceiling.OrdinaryArrowSparsity
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock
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

variable {F₁ : ℕ → Prop}

lemma jasper_late (l : 16 < N) (p : JasperRun N n y z m) (q : z ∉ onyxSources N n) :
    n ≤ m+1 := by
  obtain ⟨b,_⟩ := jasper_exit p
  obtain ⟨a,d,f,_,v⟩ := p
  have r : ∀ i ≤ m, collatzStep^[i] y ≠ 8 := by
    rintro (_|i) h
    · change y ≠ 8
      omega
    exact ne_of_gt ((show 8 < 2*N by omega).trans_le (v _ (Nat.zero_lt_succ i) h))
  by_contra! h
  apply q
  rw [onyx_sources]
  rcases le_or_gt N y with j|j
  · exact ⟨y,mem_Ico.mpr ⟨j,a⟩,m,by omega,f,r⟩
  have e : collatzStep (2*y) = y := by
    rw [collatzStep,ite_eq_left (even_two_mul y),Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  refine ⟨2*y,mem_Ico.mpr ⟨b,by omega⟩,m+1,h,?_,?_⟩
  · rw [Function.iterate_succ_apply,e,f]
  rintro (_|i) u
  · change 2*y ≠ 8
    omega
  rw [Function.iterate_succ_apply,e]
  exact r i (by omega)

lemma jasper_witness (l : 16 < N) (b : 2*N ≤ z)
    (a : x ∈ Ico N (2*N)) (h : RubyStop (onyxSources N n) x z) :
    ∃ y ∈ Ico N (2*N), collatzStep^[n] y = z ∧ ∀ j ≤ n, collatzStep^[j] y ≠ 8 := by
  obtain ⟨v,i,u,p⟩ := h
  cases i with
  | zero =>
    change x=z at u
    exact (b.not_gt (u ▸ (mem_Ico.mp a).2)).elim
  | succ i =>
    obtain ⟨y,c,j,d,f,g⟩ := (onyx_sources ..).mp (p i (by omega))
    have r : collatzStep^[j+1] y = z := by
      rw [Function.iterate_succ_apply'] at u ⊢
      rw [f,u]
    have w : ∀ k ≤ j+1, collatzStep^[k] y ≠ 8 := by
      intro k t
      rcases t.eq_or_lt with e|e
      · rw [e,r]
        omega
      exact g k (by omega)
    have m : j+1 = n := by
      by_contra q
      exact v ((onyx_sources ..).mpr ⟨y,c,j+1,by omega,r,w⟩)
    exact ⟨y,c,m ▸ r,m ▸ w⟩

end CollatzConjecture.Ceiling.OrdinaryArrowSparsity

namespace CollatzConjecture.Ceiling.OrdinaryArrowSparsity
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock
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

variable {F₁ : ℕ → Prop}

/-- Only the low 20j bits decide this restriction. -/
def JasperRare (j x : ℕ) := 429*j < 34*(shortcutOddCount (20*j) x + 14)

set_option exponentiation.threshold 800 in
lemma jasper_pow (p : ¬JasperRare j y) :
    3^(shortcutOddCount (20*j) y+14) ≤ (2:ℕ)^(20*j) := by
  let t := 20*j
  let d := shortcutOddCount t y
  have b : 680*(d+14) ≤ 429*t := by unfold d t;unfold JasperRare at p;omega
  have r := Nat.pow_le_pow_left (show 3^429 ≤ (2:ℕ)^680 by decide +kernel) t
  rw [← pow_mul,← pow_mul,mul_comm 680] at r
  change 3^(d+14) ≤ (2:ℕ)^t
  by_contra! h
  have a := Nat.pow_lt_pow_left h (by decide : 680 ≠ 0)
  rw [← pow_mul,← pow_mul,mul_comm (d+14)] at a
  exact a.not_ge ((Nat.pow_le_pow_right (by decide) b).trans r)

lemma jasper_rare (p : JasperRun N n y z m) (l : 16 < N) (v : z ∉ onyxSources N n)
    (b : 0 < j) (c : 33*j ≤ n) (u : 2^(20*j) ≤ N) : JasperRare j y := by
  have r := jasper_late l p v
  obtain ⟨a,_,_,_,w⟩ := p
  by_contra h
  have g := jasper_pow h
  let d := shortcutOddCount (20*j) y
  have i : 20*j+d ≤ m := by unfold JasperRare at h;unfold d;omega
  have e := actual_time y (20*j)
  rw [odds_count] at e
  have f : 2*N ≤ T^[20*j] y := by rw [← e];exact w _ (by omega) i
  have q := (shortcut_affine_bounds y (20*j)).2
  rw [odds_count] at q
  have t : 3^d * 4 ≤ (2:ℕ)^(20*j) := by
    rw [pow_add] at g
    exact (Nat.mul_le_mul_left _ (by decide : (4:ℕ) ≤ 3^14)).trans g
  have s : 3^d*(y+2^(20*j)) < 2^(20*j)*N := by
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ t)
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  exact (q.trans_lt s).not_ge (Nat.mul_le_mul_left _ (by omega : N ≤ T^[20*j] y))

end CollatzConjecture.Ceiling.OrdinaryArrowSparsity

namespace CollatzConjecture.Ceiling.OrdinaryArrowSparsity
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock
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

variable {F₁ : ℕ → Prop}

def jasperSites (N j : ℕ) :=
  (range (2*N)).filter (fun x => 429*j < 34*(shortcutOddCount (20*j) x + 14))

def jasperCost (N j : ℕ) := (2*N / 2^(20*j)+1)*(1700*524272^j)

lemma jasper_period (j y : ℕ) : JasperRare j (y%2^(20*j)) ↔ JasperRare j y := by
  have v := shortcutOddCount_add_pow (20*j) (y%2^(20*j)) (y/2^(20*j))
  rw [Nat.mod_add_div] at v
  unfold JasperRare
  rw [v]

theorem jasper_card (N j : ℕ) : (jasperSites N j).card ≤ jasperCost N j := by
  let R := 2^(20*j)
  let A := (range R).filter (JasperRare j)
  let B := range (2*N/R+1)
  have f : A.card ≤ 1700*524272^j :=
    rare_twenty (filter_subset ..) fun _ v => (mem_filter.mp v).2
  have b : (jasperSites N j).card ≤ (B ×ˢ A).card := by
    refine card_le_card_of_injOn (fun i => (i/R,i%R)) ?_ ?_
    · intro i h
      obtain ⟨v,a⟩ := mem_filter.mp h
      have d : i/R ≤ 2*N/R := Nat.div_le_div_right (mem_range.mp v).le
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr d),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by unfold R;positivity)),
          (jasper_period ..).mpr a⟩⟩
    intro x _ y _ e
    have d : x/R = y/R := congrArg Prod.fst e
    have m : x%R = y%R := congrArg Prod.snd e
    calc
      x = x%R+R*(x/R) := (Nat.mod_add_div x R).symm
      _ = y := by rw [m,d,Nat.mod_add_div]
  rw [card_product,show B = range (2*N/R+1) by rfl,card_range] at b
  exact b.trans (Nat.mul_le_mul_left _ f)

end CollatzConjecture.Ceiling.OrdinaryArrowSparsity

namespace CollatzConjecture.Ceiling.OrdinaryArrowSparsity
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock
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

variable {F₁ : ℕ → Prop}

lemma jasper_stops (l : 16 < N) (b : 0 < j) (c : 33*j ≤ n) (u : 2^(20*j) ≤ N)
    (a : x ∈ Ico N (2*N)) (h : 2*N ≤ z) (v : RubyStop (onyxSources N n) x z) :
    ∃ i : ℕ, collatzStep^[i] x ∈ jasperSites N j ∧ Odd (collatzStep^[i] x) ∧
      RubyStop (onyxSources N n) (collatzStep^[i] x) z ∧
      ∀ k ≤ i, collatzStep^[k] x ∈ onyxSources N n := by
  obtain ⟨i,m,_,p,r⟩ := jasper_last (mem_Ico.mp a).2 h v
  have g := jasper_rare p l v.1 b c u
  have o := (jasper_exit p).2
  obtain ⟨e,_,w,t,_⟩ := p
  exact ⟨i,mem_filter.mpr ⟨mem_range.mpr e,g⟩,o,⟨v.1,m,w,t⟩,r⟩

theorem jasper_bins (l : 16 < N) (b : 0 < j) (c : 33*j ≤ n) (u : 2^(20*j) ≤ N) :
    (rubyBins N n).card ≤ jasperCost N j := by
  have q : rubyBins N n ⊆ (jasperSites N j).image (rubyEnd N n) := by
    intro z f
    obtain ⟨p,h,v⟩ := mem_filter.mp f
    obtain ⟨x,a,r⟩ := mem_image.mp p
    have d := (ruby_stop _ x z).mpr ⟨r,v⟩
    obtain ⟨i,e,_,t,_⟩ := jasper_stops l b c u a h d
    exact mem_image.mpr ⟨_,e,((ruby_stop ..).mp t).1⟩
  exact (card_le_card q).trans (card_image_le.trans (jasper_card ..))

end CollatzConjecture.Ceiling.OrdinaryArrowSparsity

namespace CollatzConjecture.Ceiling.OrdinaryArrowSparsity
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock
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

variable {F₁ : ℕ → Prop}

theorem jasper_budget (u : 2^(20*j) ≤ N) : jasperCost N j * 2^j ≤ 5100*N := by
  let R := 2^(20*j)
  have f : (524272:ℕ)^j * 2^j ≤ R := by
    rw [← mul_pow]
    unfold R
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) j
  have g : (2*N/R+1)*R ≤ 3*N := by
    have := Nat.div_mul_le_self (2*N) R
    rw [add_mul,one_mul]
    change R ≤ N at u
    omega
  calc
    _ = 1700*((2*N/R+1)*(524272^j*2^j)) := by unfold jasperCost R;ring
    _ ≤ 1700*((2*N/R+1)*R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ f)
    _ ≤ _ := by omega

theorem jasper_sparse (l : 16 < N) (b : 0 < j) (c : 33*j ≤ n) (u : 2^(20*j) ≤ N) :
    (rubyBins N n).card*2^j ≤ 5100*N :=
  (Nat.mul_le_mul_right _ (jasper_bins l b c u)).trans (jasper_budget u)

/-- A sparse list of sites independent of the depth n and the individual gap. -/
theorem jasper_list (u : 2^(20*j) ≤ N) :
    (jasperSites N j).card*2^j ≤ 5100*N :=
  (Nat.mul_le_mul_right _ (jasper_card N j)).trans (jasper_budget u)

end CollatzConjecture.Ceiling.OrdinaryArrowSparsity

namespace CollatzConjecture.Ceiling.OrdinaryArrowSparsity
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock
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

variable {F₁ : ℕ → Prop}

/-- The last low crossing is odd and hence cannot be skipped by
the shortcut clock. Every shortcut state up to it is an earlier
ordinary state. -/
lemma jasper_odd (o : Odd (collatzStep^[i] x)) :
    ∃ t ≤ i, T^[t] x = collatzStep^[i] x ∧
      ∀ j ≤ t, ∃ d ≤ i, T^[j] x = collatzStep^[d] x := by
  induction i using Nat.strong_induction_on generalizing x with
  | _ i ih =>
    by_cases v : i = 0
    · subst i
      exact ⟨0,le_rfl,rfl,fun _ h => ⟨0,le_rfl,by rw [Nat.eq_zero_of_le_zero h];rfl⟩⟩
    have a : 1 + x%2 ≤ i := by
      by_contra! h
      have u : i = 1 := by omega
      have f : Odd x := Nat.odd_iff.mpr (by omega)
      rw [u,Function.iterate_one,collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr f)] at o
      have := Nat.odd_iff.mp o
      have := Nat.odd_iff.mp f
      omega
    let r := i - (1 + x%2)
    have k : collatzStep^[1+x%2] x = T x := by
      simpa [NeighbourSlopeWalk.odds] using (actual_time x 1)
    have g : collatzStep^[r] (T x) = collatzStep^[i] x := by
      rw [← k,← Function.iterate_add_apply,Nat.sub_add_cancel a]
    obtain ⟨j,f,b,u⟩ := ih r (by unfold r; omega) (x:=T x) (g.symm ▸ o)
    refine ⟨j+1,by unfold r at f; omega,by rw [Function.iterate_succ_apply,b,g],?_⟩
    rintro (_|m) s
    · exact ⟨0,Nat.zero_le _,rfl⟩
    obtain ⟨t,h,v⟩ := u m (Nat.succ_le_succ_iff.mp s)
    refine ⟨t+(1+x%2),by unfold r at h;omega,?_⟩
    rw [Function.iterate_succ_apply T,v,Function.iterate_add_apply collatzStep t,k]

end CollatzConjecture.Ceiling.OrdinaryArrowSparsity

namespace CollatzConjecture.Ceiling.OrdinaryArrowSparsity
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock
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

variable {F₁ : ℕ → Prop}

/-- The gap and depth may depend on the start. Only an upper
time and a lower height on the path to the gap are prescribed. -/
def JasperEarly (N j L t x : ℕ) :=
  ∃ n ≥ 33*j, ∃ d ≤ t, 2*N ≤ collatzStep^[d] x ∧
    collatzStep^[d] x ∉ onyxSources N n ∧
    ∀ i < d, collatzStep^[i] x ∈ onyxSources N n ∧ L ≤ collatzStep^[i] x

noncomputable def jasperTraffic (N j L t : ℕ) :=
  (Ico N (2*N)).filter (JasperEarly N j L t)

lemma jasper_early (l : 16 < N) (b : 0 < j) (u : 2^(20*j) ≤ N)
    (p : x ∈ jasperTraffic N j L t) :
    ∃ i ≤ t, T^[i] x ∈ jasperSites N j ∧ ∀ k ≤ i, L ≤ T^[k] x := by
  obtain ⟨a,n,c,d,v,h,w,r⟩ := mem_filter.mp p
  have f : RubyStop (onyxSources N n) x (collatzStep^[d] x) :=
    ⟨w,d,rfl,fun _ e => (r _ e).1⟩
  obtain ⟨i,e,o,_,q⟩ := jasper_stops l b c u a h f
  have s : i < d := lt_of_not_ge (fun g => w (q d g))
  obtain ⟨k,y,m,z⟩ := jasper_odd o
  refine ⟨k,by omega,m.symm ▸ e,?_⟩
  intro r₁ r₂
  obtain ⟨i',g,j'⟩ := z r₁ r₂
  rw [j']
  exact (r _ (g.trans_lt s)).2

theorem jasper_traffic (l : 16 < N) (b : 0 < j) (u : 2^(20*j) ≤ N) (v : 2 ≤ L)
    (t : ℕ) :
    ((jasperTraffic N j L t).card:ℝ) ≤
      56*((t:ℝ)+1)^2*N*((jasperSites N j).card/(L:ℝ)) := by
  have g : jasperTraffic N j L t ⊆ Icc 1 (2*N) := by
    intro x h
    have := mem_Ico.mp (mem_filter.mp h).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  refine (crag_marks v (jasperSites N j) g (t:=t) (fun _ => jasper_early l b u)).trans_eq ?_
  push_cast
  ring

end CollatzConjecture.Ceiling.OrdinaryArrowSparsity

namespace CollatzConjecture.Ceiling.OrdinaryArrowSparsity
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock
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

variable {F₁ : ℕ → Prop}

/-- Trade recording depth for time and height. This counts every
original start, even if a different depth is used on each one. -/
theorem jasper_saving (l : 16 < N) (b : 0 < j) (u : 2^(20*j) ≤ N) (v : 2 ≤ L)
    (t : ℕ) (g : 2^a*(t+1)^2*N ≤ L*2^j) :
    (jasperTraffic N j L t).card*2^a ≤ 285600*N := by
  have q : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have f := jasper_traffic l b u v t
  rw [← mul_div_assoc,le_div_iff₀ q] at f
  have h : (jasperTraffic N j L t).card*L ≤ 56*(t+1)^2*N*(jasperSites N j).card :=
    by exact_mod_cast f
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < L)
  calc
    _ = ((jasperTraffic N j L t).card*L)*2^a := by ring
    _ ≤ (56*(t+1)^2*N*(jasperSites N j).card)*2^a := Nat.mul_le_mul_right _ h
    _ = 56*(2^a*(t+1)^2*N)*(jasperSites N j).card := by ring
    _ ≤ 56*(L*2^j)*(jasperSites N j).card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ g)
    _ = 56*L*((jasperSites N j).card*2^j) := by ring
    _ ≤ 56*L*(5100*N) := Nat.mul_le_mul_left _ (jasper_list u)
    _ = _ := by ring

end CollatzConjecture.Ceiling.OrdinaryArrowSparsity
