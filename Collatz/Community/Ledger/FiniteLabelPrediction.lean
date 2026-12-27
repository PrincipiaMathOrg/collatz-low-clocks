import Collatz.Community.Ledger.WeightedSquareRoot
import Collatz.Community.Ledger.FourthLevelFlux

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
# Predicting the central label from a fixed finite past

Continuing the project's affine obstruction and the localization
in n-8e7f51339d. Here we prove the finite combinatorial transfer and
its weighted endpoint. The analytic predictor is separate paper work.

* peach_periodic: any eventually periodic predicate invariant under
  doubling and under x -> 3x+1 at odd x is constant on positive x.
* mango_count: for any such invariant predicate and any d > 0,
  adjacent changes through N number at most C_d times the changes
  over lag d through C_d N. No periodicity hypothesis is used.
* papaw_uniform: suppose a rule can predict the next bit from k
  preceding bits, except at positions in B. Then adjacent changes
  through N number at most c_k (1 + #B through c_k N), with no
  dependence on the rule, B or N for a fixed invariant predicate.
* papaw_diverges and papaw_test: at each scale i allow a new rule
  of the same memory length and a new exceptional set. If either
  open step fails, the sum of errors through 2^i weighted by
  2^(-i)/sqrt(i+1) diverges for the predicate 'reaches 1'.

Uses the community proof of positive upper densities under failure,
and the weighted adjacent estimate after Anton Shakov. Obtaining
summable errors on the actual label remains open.
-/

namespace CollatzConjecture.Ceiling.FiniteLabelPrediction
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux WeightedSquareRoot CumulativeSquareRoot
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


/-- A period starting at N. We omit zero throughout. -/
def PeachPeriod (P : ℕ → Prop) (N d : ℕ) :=
  ∀ x : ℕ, 0 < x → N ≤ x → (P x ↔ P (x+d))

lemma peach_add (h : PeachPeriod P 0 d) (l : 0 < x) (t : ℕ) :
    P x ↔ P (x+t*d) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul,← add_assoc]
    exact ih.trans (h _ (by omega) (by omega))

lemma peach_all (v : ∀ x, 0 < x → (P x ↔ P (2*x)))
    (h : PeachPeriod P N d) : PeachPeriod P 0 d := by
  induction N with
  | zero => exact h
  | succ N ih =>
    apply ih
    intro x g r
    rw [v x g, v (x+d) (by omega), mul_add, two_mul d, ← add_assoc]
    exact (h _ (by omega) (by omega)).trans (h _ (by omega) (by omega))

lemma peach_affine (h : PeachPeriod P 0 d) (b : d % 2 = 1)
    (w : ∀ x, Odd x → (P x ↔ P (3*x+1))) (l : 0 < x) :
    P x ↔ P (3*x+1) := by
  rcases Nat.even_or_odd x with a | a
  · have g := Nat.even_iff.mp a
    refine (h x l (by omega)).trans ((w _ (Nat.odd_iff.mpr (by omega))).trans ?_)
    rw [show 3*(x+d)+1=3*x+1+3*d by omega]
    exact (peach_add h (by omega) 3).symm
  exact w _ a

end CollatzConjecture.Ceiling.FiniteLabelPrediction

namespace CollatzConjecture.Ceiling.FiniteLabelPrediction
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux WeightedSquareRoot CumulativeSquareRoot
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

lemma peach_step (v : ∀ x, 0 < x → (P x ↔ P (2*x)))
    (w : ∀ x, Odd x → (P x ↔ P (3*x+1)))
    (h : PeachPeriod P 0 d) (b : d % 2 = 1) (c : d % 3 ≠ 0)
    (l : 0 < x) : P x ↔ P (x+1) := by
  have f : ∀ x, 0 < x → (P x ↔ P (3*x+1)) :=
    fun _ e => peach_affine h b w e
  have z : ∃ t : ℕ, (x+t*d)%6 = 1 ∧ 6 < x+t*d := by
    have g : ∃ j : ℕ, (x+j*d)%3=1 := by
      by_cases a : x%3=1
      · exact ⟨0,by simpa⟩
      by_cases e : (x+d)%3=1
      · exact ⟨1,by simpa⟩
      exact ⟨2,by omega⟩
    obtain ⟨j,r⟩ := g
    by_cases a : (x+j*d)%2=1
    · refine ⟨j+6,?_⟩
      rw [add_mul]
      omega
    refine ⟨j+9,?_⟩
    rw [add_mul]
    omega
  obtain ⟨t,t₁,t₂⟩ := z
  let y := (x+t*d)/6
  have e : 0 < y := by unfold y;omega
  rw [peach_add h l t,peach_add h (show 0<x+1 by omega) t,
    show x+1+t*d=2*(3*y+1) by unfold y;omega,
    show x+t*d=3*(2*y)+1 by unfold y;omega]
  exact ((f _ (by omega)).symm.trans (v y e).symm).trans
    ((f y e).trans (v _ (by omega)))

end CollatzConjecture.Ceiling.FiniteLabelPrediction

namespace CollatzConjecture.Ceiling.FiniteLabelPrediction
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux WeightedSquareRoot CumulativeSquareRoot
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


/-- Any eventually periodic invariant predicate is constant on the
positive integers. The argument works without a density theorem. -/
theorem peach_periodic (v : ∀ x, 0 < x → (P x ↔ P (2*x)))
    (w : ∀ x, Odd x → (P x ↔ P (3*x+1)))
    (p : PeachPeriod P N d) (r : 0 < d) (l : 0 < x) :
    P 1 ↔ P x := by
  have E : ∃ t, 0 < t ∧ PeachPeriod P 0 t := ⟨d,r,peach_all v p⟩
  let m := Nat.find E
  obtain ⟨a,h⟩ : 0 < m ∧ PeachPeriod P 0 m := Nat.find_spec E
  have u : ∀ t, 0 < t → PeachPeriod P 0 t → m ≤ t :=
    fun _ e g => Nat.find_min' E ⟨e,g⟩
  have b : m%2 = 1 := by
    by_contra z
    have e : PeachPeriod P 0 (m/2) := by
      intro y g _
      rw [v y g,v (y+m/2) (by omega),show 2*(y+m/2) = 2*y+m by omega]
      exact h _ (by omega) (by omega)
    have := u _ (by omega) e
    omega
  have c : m%3 ≠ 0 := by
    intro z
    have f : ∀ x, 0 < x → (P x ↔ P (3*x+1)) :=
      fun _ e => peach_affine h b w e
    have e : PeachPeriod P 0 (m/3) := by
      intro y g _
      rw [f y g,f (y+m/3) (by omega),show 3*(y+m/3)+1 = 3*y+1+m by omega]
      exact h _ (by omega) (by omega)
    have := u _ (by omega) e
    omega
  induction x, l using Nat.le_induction with
  | base => exact Iff.rfl
  | succ x j ih => exact ih.trans (peach_step v w h b c j)

end CollatzConjecture.Ceiling.FiniteLabelPrediction

namespace CollatzConjecture.Ceiling.FiniteLabelPrediction
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux WeightedSquareRoot CumulativeSquareRoot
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


/-- Agreement on every length k window determines the next bit. -/
def PeachPredict (P : ℕ → Prop) (N k : ℕ) :=
  ∀ x y, N ≤ x → N ≤ y → (∀ j, j < k → (P (x+j) ↔ P (y+j))) →
    (P (x+k) ↔ P (y+k))

lemma peach_extend (h : PeachPredict P N k) (s : N ≤ x) (t : N ≤ y)
    (e : ∀ j, j < k → (P (x+j) ↔ P (y+j))) (n : ℕ) :
    P (x+n) ↔ P (y+n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n k with a | a
    · exact e n a
    rw [show x+n=x+(n-k)+k by omega,show y+n=y+(n-k)+k by omega]
    apply h _ _ (by omega) (by omega)
    intro j l
    rw [add_assoc,add_assoc]
    exact ih _ (by omega)

lemma peach_predict (h : PeachPredict P N k) :
    ∃ r d, 0 < d ∧ PeachPeriod P r d := by
  let f (i : ℕ) (j : Fin k) := decide (P (N+i+j.val))
  obtain ⟨i,j,e,o⟩ := Finite.exists_ne_map_eq_of_infinite f
  have g : ∃ t u, t < u ∧ f t = f u := by
    rcases lt_or_gt_of_ne e with l | l
    · exact ⟨i,j,l,o⟩
    exact ⟨j,i,l,o.symm⟩
  obtain ⟨a,b,l,u⟩ := g
  have v : ∀ j, j < k → (P (N+a+j) ↔ P (N+b+j)) := by
    intro j r
    have := congrFun u ⟨j,r⟩
    simpa [f] using this
  refine ⟨N+a,b-a,by omega,?_⟩
  intro x _ d
  have t := peach_extend h (by omega) (by omega) v (x-(N+a))
  rw [show N+a+(x-(N+a))=x by omega,show N+b+(x-(N+a))=x+(b-a) by omega] at t
  exact t

end CollatzConjecture.Ceiling.FiniteLabelPrediction

namespace CollatzConjecture.Ceiling.FiniteLabelPrediction
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux WeightedSquareRoot CumulativeSquareRoot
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


lemma peach_even (x : ℕ) : reachesTarget 1 x ↔ reachesTarget 1 (2*x) := by
  have v := shortcut_one (2*x) 1
  rw [Function.iterate_one,T_even] at v
  exact v.symm

lemma peach_odd (x : ℕ) (g : Odd x) :
    reachesTarget 1 x ↔ reachesTarget 1 (3*x+1) := by
  have h := shortcut_one x 1
  rw [Function.iterate_one] at h
  rw [← T_odd g]
  exact Iff.trans h (peach_even _)

/-- Uniform prediction from a single fixed finite past, at every
sufficiently late position, suffices for both open steps. -/
theorem peach_test :
    (∃ N k, PeachPredict (reachesTarget 1) N k) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  constructor
  · rintro ⟨N,k,h⟩ x l
    obtain ⟨r,d,t,g⟩ := peach_predict h
    exact (peach_periodic (fun x _ => peach_even x) peach_odd g t l).mp ⟨0,rfl⟩
  intro o
  exact ⟨1,0,fun _ _ g u _ => iff_of_true (o _ (by omega)) (o _ (by omega))⟩

/-- Under failure every tail has a common past of arbitrary length
with distinct next bits. The two positions can be chosen in either
order of bits. -/
theorem peach_branch
    (p : ¬ ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1)
    (N k : ℕ) :
    ∃ x y, N ≤ x ∧ N ≤ y ∧
      (∀ j, j < k → (reachesTarget 1 (x+j) ↔ reachesTarget 1 (y+j))) ∧
      reachesTarget 1 (x+k) ∧ ¬ reachesTarget 1 (y+k) := by
  have e : ¬ PeachPredict (reachesTarget 1) N k :=
    fun h => p (peach_test.mp ⟨_,_,h⟩)
  unfold PeachPredict at e
  push Not at e
  obtain ⟨x,y,a,b,h,g⟩ := e
  rcases g with t | t
  · exact ⟨x,y,a,b,h,t⟩
  exact ⟨y,x,b,a,fun _ l => (h _ l).symm,t.2,t.1⟩

end CollatzConjecture.Ceiling.FiniteLabelPrediction

namespace CollatzConjecture.Ceiling.FiniteLabelPrediction
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux WeightedSquareRoot CumulativeSquareRoot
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


/-- Count a predicate only on [1,N]. -/
noncomputable def mangoCount (P : ℕ → Prop) (N : ℕ) :=
  ((Icc 1 N).filter P).card

/-- Linear comparison of two counts at uniformly comparable cutoffs. -/
def MangoCover (P Q : ℕ → Prop) :=
  ∃ c : ℕ, 0 < c ∧ ∀ N, 0 < N → mangoCount P N ≤ c*mangoCount Q (c*N)

lemma mango_mono (P : ℕ → Prop) (h : M ≤ N) : mangoCount P M ≤ mangoCount P N := by
  apply card_le_card
  intro x e
  simp only [mem_filter,mem_Icc] at e ⊢
  exact ⟨⟨e.1.1,e.1.2.trans h⟩,e.2⟩

lemma mango_trans {J Q : ℕ → Prop} (p : MangoCover P Q) (q : MangoCover Q J) :
    MangoCover P J := by
  obtain ⟨a,g,f⟩ := p
  obtain ⟨b,h,u⟩ := q
  refine ⟨a*b,by positivity,fun N e => ?_⟩
  have t := (f N e).trans (Nat.mul_le_mul_left a (u (a*N) (by positivity)))
  rw [← mul_assoc,← mul_assoc b,mul_comm b a] at t
  exact t

lemma mango_smaller {Q J : ℕ → Prop} (v : ∀ x, 0 < x → P x → Q x)
    (u : MangoCover Q J) : MangoCover P J := by
  obtain ⟨a,g,f⟩ := u
  refine ⟨a,g,fun N e => le_trans ?_ (f N e)⟩
  apply card_le_card
  intro x h
  simp only [mem_filter,mem_Icc] at h ⊢
  exact ⟨h.1,v x h.1.1 h.2⟩

lemma mango_or {Q J : ℕ → Prop} (p : MangoCover P J) (q : MangoCover Q J) :
    MangoCover (fun x => P x ∨ Q x) J := by
  obtain ⟨a,g,f⟩ := p
  obtain ⟨b,h,u⟩ := q
  refine ⟨a+b,by omega,fun N e => ?_⟩
  have t : mangoCount (fun x => P x ∨ Q x) N ≤ mangoCount P N+mangoCount Q N := by
    unfold mangoCount
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro x h
    simp only [mem_union,mem_filter] at h ⊢
    tauto
  refine t.trans ?_
  rw [add_mul]
  exact Nat.add_le_add
    ((f N e).trans (Nat.mul_le_mul_left _ (mango_mono _ (Nat.mul_le_mul_right _ (by omega)))))
    ((u N e).trans (Nat.mul_le_mul_left _ (mango_mono _ (Nat.mul_le_mul_right _ (by omega)))))

end CollatzConjecture.Ceiling.FiniteLabelPrediction

namespace CollatzConjecture.Ceiling.FiniteLabelPrediction
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux WeightedSquareRoot CumulativeSquareRoot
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


/-- A witness y for which a*x and b*y are a bounded distance apart. -/
def MangoSpread (P : ℕ → Prop) (a b c x : ℕ) :=
  ∃ y, 0 < y ∧ P y ∧ a*x ≤ b*y+c ∧ b*y ≤ a*x+c

lemma mango_spread_bound {c : ℕ} (p : 0 < a) (q : 0 < b) (v : 0 < N) :
    mangoCount (MangoSpread P a b c) N ≤
      (a+2*c+1)*mangoCount P ((a+2*c+1)*N) := by
  let L := a+2*c+1
  let S := (Icc 1 (L*N)).filter P
  let V (y : ℕ) := Icc (b*y-c) (b*y+c)
  have w : ∀ y, (V y).card ≤ L := by
    intro y
    dsimp only [V]
    rw [Nat.card_Icc]
    unfold L
    omega
  have t : mangoCount (MangoSpread P a b c) N ≤ (S.biUnion V).card := by
    refine card_le_card_of_injOn (fun x => a*x) ?_ ?_
    · intro x r
      obtain ⟨⟨_,i⟩,y,l,e,h,g⟩ := show (1 ≤ x ∧ x ≤ N) ∧ MangoSpread P a b c x
        from by simpa only [mem_coe,mem_filter,mem_Icc] using r
      have j : y ≤ L*N := by
        have u := Nat.mul_le_mul_right y q
        have z := Nat.mul_le_mul_left a i
        have f := Nat.mul_le_mul_left c v
        rw [show L=a+2*c+1 from rfl,add_mul,add_mul,mul_assoc]
        omega
      exact mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_Icc.mpr ⟨l,j⟩,e⟩,
        mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr g,h⟩⟩
    exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left p e
  have u := (t.trans card_biUnion_le).trans (sum_le_sum (g:=fun _ => L) (fun y _ => w y))
  rw [sum_const,nsmul_eq_mul,mul_comm] at u
  exact u

lemma mango_spread {c : ℕ} (p : 0 < a) (q : 0 < b) :
    MangoCover (MangoSpread P a b c) P :=
  ⟨a+2*c+1,by omega,fun _ e => mango_spread_bound p q e⟩

end CollatzConjecture.Ceiling.FiniteLabelPrediction

namespace CollatzConjecture.Ceiling.FiniteLabelPrediction
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux WeightedSquareRoot CumulativeSquareRoot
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


def MangoDiff (P : ℕ → Prop) (d x : ℕ) := ¬ (P x ↔ P (x+d))
def MangoAffine (P : ℕ → Prop) (x : ℕ) := ¬ (P x ↔ P (3*x+1))

lemma mango_lift {c : ℕ} (u : a*x ≤ y+c) (w : y+t*d ≤ a*x+c) (l : 0 < y)
    (h : ¬ MangoSpread (MangoDiff P d) a 1 c x) : P y ↔ P (y+t*d) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul,← add_assoc] at w ⊢
    refine (ih (by omega)).trans ?_
    by_contra e
    exact h ⟨y+t*d,by omega,e,by omega,by omega⟩

lemma mango_even (v : ∀ x, 0 < x → (P x ↔ P (2*x))) (d : ℕ) :
    MangoCover (MangoDiff P d) (MangoDiff P (2*d)) := by
  apply mango_smaller _ (mango_spread (a:=2) (b:=1) (c:=0) (by decide) (by decide))
  intro x g r
  refine ⟨2*x,by omega,?_,by omega,by omega⟩
  intro o
  apply r
  rw [v _ g,v (x+d) (by omega),mul_add]
  exact o

lemma mango_affine (w : ∀ x, Odd x → (P x ↔ P (3*x+1))) (b : d%2=1) :
    MangoCover (MangoAffine P) (MangoDiff P d) := by
  refine mango_smaller ?_ (mango_or
    (mango_spread (a:=1) (b:=1) (c:=d) (by decide) (by decide))
    (mango_spread (a:=3) (b:=1) (c:=3*d+1) (by decide) (by decide)))
  intro x g r
  by_contra! h
  have t := mango_lift (y:=x) (t:=1) (by omega) (by omega) g h.1
  have u := mango_lift (y:=3*x+1) (t:=3) (by omega) (by omega) (by omega) h.2
  have e : x%2 ≠ 1 := fun v => r (w x (Nat.odd_iff.mpr v))
  rw [one_mul] at t
  rw [show 3*x+1+3*d = 3*(x+d)+1 by omega] at u
  exact r (t.trans ((w _ (Nat.odd_iff.mpr (by omega))).trans u.symm))

end CollatzConjecture.Ceiling.FiniteLabelPrediction

namespace CollatzConjecture.Ceiling.FiniteLabelPrediction
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux WeightedSquareRoot CumulativeSquareRoot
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


lemma mango_three (w : ∀ x, Odd x → (P x ↔ P (3*x+1))) (b : (3*d)%2=1) :
    MangoCover (MangoDiff P d) (MangoDiff P (3*d)) := by
  refine mango_smaller ?_ (mango_or
    (mango_trans (mango_spread (a:=1) (b:=1) (c:=d) (by decide) (by decide))
      (mango_affine w b))
    (mango_spread (a:=3) (b:=1) (c:=1) (by decide) (by decide)))
  intro x g r
  by_contra! h
  have a : ∀ y, x ≤ y → y ≤ x+d → (P y ↔ P (3*y+1)) := by
    intro y i j
    by_contra e
    exact h.1 ⟨y,by omega,e,by omega,by omega⟩
  apply r
  rw [a x (by omega) (by omega),a (x+d) (by omega) (by omega),
    show 3*(x+d)+1=3*x+1+3*d by omega]
  by_contra e
  exact h.2 ⟨3*x+1,by omega,e,by omega,by omega⟩

lemma mango_index (b : d%2=1) (c : d%3 ≠ 0) (l : 0 < x) :
    ∃ t y : ℕ, 0 < y ∧ t ≤ 11 ∧ x+t*d=6*y+1 := by
  have g : ∃ j : ℕ, j ≤ 2 ∧ (x+j*d)%3=1 := by
    by_cases a : x%3=1
    · exact ⟨0,by decide,by simpa⟩
    by_cases e : (x+d)%3=1
    · exact ⟨1,by decide,by simpa⟩
    exact ⟨2,by decide,by omega⟩
  obtain ⟨j,r,w⟩ := g
  by_cases a : (x+j*d)%2=1
  · refine ⟨j+6,(x+j*d+6*d)/6,?_⟩
    rw [add_mul]
    omega
  refine ⟨j+9,(x+j*d+9*d)/6,?_⟩
  rw [add_mul]
  omega

end CollatzConjecture.Ceiling.FiniteLabelPrediction

namespace CollatzConjecture.Ceiling.FiniteLabelPrediction
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux WeightedSquareRoot CumulativeSquareRoot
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


lemma mango_six (v : ∀ x, 0 < x → (P x ↔ P (2*x)))
    (w : ∀ x, Odd x → (P x ↔ P (3*x+1)))
    (b : d%2=1) (c : d%3 ≠ 0) :
    MangoCover (MangoDiff P 1) (MangoDiff P d) := by
  let L := 11*d+1
  refine mango_smaller ?_ (mango_or
    (mango_spread (a:=1) (b:=1) (c:=L) (by decide) (by decide))
    (mango_trans (mango_or
      (mango_spread (a:=1) (b:=3) (c:=L) (by decide) (by decide))
      (mango_spread (a:=1) (b:=6) (c:=L) (by decide) (by decide)))
      (mango_affine w b)))
  intro x g r
  by_contra e
  have t := not_or.mp e
  have u := not_or.mp t.2
  obtain ⟨j,y,p,h,f⟩ := mango_index b c g
  have i : j*d+1 ≤ L := Nat.add_le_add_right (Nat.mul_le_mul_right d h) 1
  have a : P y ↔ P (3*y+1) := by
    by_contra q
    exact u.2 ⟨y,p,q,by omega,by omega⟩
  have m : P (2*y) ↔ P (3*(2*y)+1) := by
    by_contra q
    exact u.1 ⟨2*y,by omega,q,by omega,by omega⟩
  have z := mango_lift (y:=x) (t:=j) (by omega) (by omega) g t.1
  have s := mango_lift (y:=x+1) (t:=j) (by omega) (by omega) (by omega) t.1
  rw [show x+j*d=3*(2*y)+1 by omega] at z
  rw [show x+1+j*d=2*(3*y+1) by omega] at s
  apply r
  rw [z,s,← m,← v _ p,← v _ (by omega)]
  exact a

end CollatzConjecture.Ceiling.FiniteLabelPrediction

namespace CollatzConjecture.Ceiling.FiniteLabelPrediction
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux WeightedSquareRoot CumulativeSquareRoot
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


/-- Prefix changes at shift one cost at most a constant times those
at any fixed positive shift, on a prefix longer by a constant factor. -/
theorem mango_count (v : ∀ x, 0 < x → (P x ↔ P (2*x)))
    (w : ∀ x, Odd x → (P x ↔ P (3*x+1))) (u : 0 < d) :
    MangoCover (MangoDiff P 1) (MangoDiff P d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases b : d%2=1
    · by_cases c : d%3=0
      · have j := ih (d/3) (by omega) (by omega)
        have h := mango_trans j (mango_three w (by omega))
        rwa [show 3*(d/3)=d by omega] at h
      exact mango_six v w b c
    have j := ih (d/2) (by omega) (by omega)
    have h := mango_trans j (mango_even v _)
    rwa [show 2*(d/2)=d by omega] at h

theorem mango_one (u : 0 < d) :
    ∃ c : ℕ, 0 < c ∧ ∀ N, 0 < N →
      mangoCount (MangoDiff (reachesTarget 1) 1) N ≤
        c*mangoCount (MangoDiff (reachesTarget 1) d) (c*N) :=
  mango_count (fun x _ => peach_even x) peach_odd u

end CollatzConjecture.Ceiling.FiniteLabelPrediction

namespace CollatzConjecture.Ceiling.FiniteLabelPrediction
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux WeightedSquareRoot CumulativeSquareRoot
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


/-- At positions outside B the preceding k bits determine the next bit. -/
def PapawRule (P B : ℕ → Prop) (k : ℕ) :=
  ∀ x y, ¬B (x+k) → ¬B (y+k) → (∀ j, j < k → (P (x+j) ↔ P (y+j))) →
    (P (x+k) ↔ P (y+k))

lemma papaw_extend {B : ℕ → Prop} (h : PapawRule P B k)
    (g : ∀ t, L ≤ t → t ≤ R → ¬B t) (u : L ≤ x) (v : L ≤ y)
    (e : ∀ j, j < k → (P (x+j) ↔ P (y+j))) (n : ℕ)
    (i : x+n ≤ R) (j : y+n ≤ R) : P (x+n) ↔ P (y+n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n k with a|a
    · exact e n a
    rw [show x+n=x+(n-k)+k by omega,show y+n=y+(n-k)+k by omega]
    apply h _ _ (g _ (by omega) (by omega)) (g _ (by omega) (by omega))
    intro z t
    rw [add_assoc,add_assoc]
    exact ih _ (by omega) (by omega) (by omega)

lemma papaw_repeat (P : ℕ → Prop) (L k : ℕ) :
    ∃ x y, L ≤ x ∧ x < y ∧ y ≤ L+2^k ∧
      ∀ j, j < k → (P (x+j) ↔ P (y+j)) := by
  let f (i : Fin (2^k+1)) (j : Fin k) := decide (P (L+i.val+j.val))
  obtain ⟨i,j,e,o⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp)
  have g : ∃ t u, t < u ∧ f t = f u := by
    rcases lt_or_gt_of_ne e with l | l
    · exact ⟨i,j,l,o⟩
    exact ⟨j,i,l,o.symm⟩
  obtain ⟨a,b,l,u⟩ := g
  refine ⟨L+a.val,L+b.val,by omega,by omega,by omega,?_⟩
  intro j t
  have := congrFun u ⟨j,t⟩
  simpa [f] using this

end CollatzConjecture.Ceiling.FiniteLabelPrediction

namespace CollatzConjecture.Ceiling.FiniteLabelPrediction
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux WeightedSquareRoot CumulativeSquareRoot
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


def papawPeriod (k : ℕ) := Nat.factorial (2^k)

lemma papaw_cycle {B : ℕ → Prop} (h : PapawRule P B k)
    (l : 2^k ≤ x) (g : ∀ t, x-2^k ≤ t → t ≤ x+papawPeriod k → ¬B t) :
    P x ↔ P (x+papawPeriod k) := by
  obtain ⟨i,j,a,b,c,e⟩ := papaw_repeat P (x-2^k) k
  let d := j-i
  have p : 0 < d := by unfold d;omega
  have q : d ≤ 2^k := by unfold d;omega
  have t : ∀ y, x ≤ y → y+d ≤ x+papawPeriod k → (P y ↔ P (y+d)) := by
    intro y u v
    have r : i+(y-i)=y := by omega
    have s : j+(y-i)=y+d := by unfold d;omega
    have z := papaw_extend h g a (by omega) e (y-i) (by omega) (by omega)
    rw [r,s] at z
    exact z
  have z : ∀ m : ℕ, d*m ≤ papawPeriod k → (P x ↔ P (x+d*m)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,← add_assoc]
      intro u
      exact (ih (by omega)).trans (t _ (by omega) (by omega))
  obtain ⟨r,o⟩ : d ∣ papawPeriod k := Nat.dvd_factorial p q
  have j := z r o.ge
  rwa [← o] at j

lemma papaw_cover {B : ℕ → Prop} (h : PapawRule P B k) (g : 0 < x)
    (r : MangoDiff P (papawPeriod k) x) :
    MangoSpread (fun t => t = 1 ∨ B t) 1 1 (2^k+papawPeriod k+1) x := by
  by_contra v
  have l : 2^k < x := by
    by_contra! e
    exact v ⟨1,by omega,Or.inl rfl,by omega,by omega⟩
  apply r
  apply papaw_cycle h l.le
  intro t i j e
  refine v ⟨t,by omega,Or.inr e,by omega,?_⟩
  rw [one_mul,one_mul]
  exact j.trans (Nat.add_le_add_left
    (le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) _)

end CollatzConjecture.Ceiling.FiniteLabelPrediction

namespace CollatzConjecture.Ceiling.FiniteLabelPrediction
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux WeightedSquareRoot CumulativeSquareRoot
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


def papawScale (k : ℕ) := 1+2*(2^k+papawPeriod k+1)+1

lemma papaw_extra_aux {B Q : ℕ → Prop} (N : ℕ) (u : ∀ t, Q t → t = 1 ∨ B t) :
    mangoCount Q N ≤ 1 + mangoCount B N := by
  have v : (Icc 1 N).filter Q ⊆ {1} ∪ (Icc 1 N).filter B := by
    intro x h
    simp only [mem_union,mem_singleton,mem_filter] at h ⊢
    exact (u _ h.2).imp_right fun r => ⟨h.1,r⟩
  have t := (card_le_card v).trans (card_union_le _ _)
  rw [card_singleton] at t
  exact t

lemma papaw_extra {B : ℕ → Prop} (N : ℕ) :
    mangoCount (fun t => t = 1 ∨ B t) N ≤ 1 + mangoCount B N :=
  papaw_extra_aux N (fun _ g => g)

lemma papaw_price {B : ℕ → Prop} (h : PapawRule P B k) (v : 0 < N) :
    mangoCount (MangoDiff P (papawPeriod k)) N ≤
      papawScale k*(1+mangoCount B (papawScale k*N)) := by
  have u := mango_spread_bound (P:=fun t => t = 1 ∨ B t) (b:=1)
    (a:=1) (c:=2^k+papawPeriod k+1) (by decide) (by decide) v
  refine le_trans ?_ (u.trans (Nat.mul_le_mul_left _ (papaw_extra _)))
  apply card_le_card
  intro x e
  simp only [mem_filter,mem_Icc] at e ⊢
  exact ⟨e.1,papaw_cover h e.1.1 e.2⟩

/-- The factor is uniform in the prediction rule, the set B of
exceptional positions and the cutoff. The rule may change each time. -/
theorem papaw_uniform (v : ∀ x, 0 < x → (P x ↔ P (2*x)))
    (w : ∀ x, Odd x → (P x ↔ P (3*x+1))) (k : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ (B : ℕ → Prop) (N : ℕ), 0 < N → PapawRule P B k →
      mangoCount (MangoDiff P 1) N ≤ c * (1+mangoCount B (c*N)) := by
  have d : 0 < papawPeriod k := Nat.factorial_pos _
  obtain ⟨a,p,t⟩ := mango_count v w d
  have q : 0 < papawScale k := Nat.succ_pos _
  refine ⟨a*papawScale k,by positivity,?_⟩
  intro B N e h
  have u := (t N e).trans (Nat.mul_le_mul_left a
    (papaw_price h (N:=a*N) (by positivity)))
  rw [← mul_assoc,← mul_assoc (papawScale k),mul_comm (papawScale k) a] at u
  exact u

theorem papaw_central (k : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ (B : ℕ → Prop) (N : ℕ), 0 < N →
      PapawRule (reachesTarget 1) B k →
      mangoCount (MangoDiff (reachesTarget 1) 1) N ≤ c * (1+mangoCount B (c*N)) :=
  papaw_uniform (fun x _ => peach_even x) peach_odd k

end CollatzConjecture.Ceiling.FiniteLabelPrediction

namespace CollatzConjecture.Ceiling.FiniteLabelPrediction
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux WeightedSquareRoot CumulativeSquareRoot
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal


lemma papaw_chive (N : ℕ) :
    adjCount reachesOneBool 0 N ≤ 1 + mangoCount (MangoDiff (reachesTarget 1) 1) N := by
  let V := (Icc 1 N).filter (MangoDiff (reachesTarget 1) 1)
  have f : (Ico 0 N).filter (fun x => reachesOneBool x ≠ reachesOneBool (x+1)) ⊆
      {0} ∪ V := by
    intro x h
    simp only [mem_filter,mem_Ico] at h
    rw [mem_union,mem_singleton]
    by_cases z : x=0
    · exact Or.inl z
    refine Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩)
    intro e
    have r : ReachesOne x ↔ ReachesOne (x+1) := e
    apply h.2
    change decide (ReachesOne x) = decide (ReachesOne (x+1))
    simp [r]
  have t := (card_le_card f).trans (card_union_le _ _)
  rw [card_singleton] at t
  exact t

theorem papaw_prefix (k : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ (B : ℕ → Prop) (i : ℕ), PapawRule (reachesTarget 1) B k →
      adjCount reachesOneBool 0 (2^i) ≤
        (c+1)*(1+mangoCount B (2^(i+c))) := by
  obtain ⟨c,p,v⟩ := papaw_central k
  refine ⟨c,p,fun B i h => ?_⟩
  have t : c*2^i ≤ 2^(i+c) := by
    rw [pow_add,mul_comm c]
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=c)).le
  have r := (v B (2^i) (by positivity) h).trans (Nat.mul_le_mul_left c
    (Nat.add_le_add_left (mango_mono B t) 1))
  have a := papaw_chive (2^i)
  rw [add_mul,one_mul]
  omega

noncomputable def papawPenalty (B : ℕ → ℕ → Prop) (i : ℕ) :=
  (1+(mangoCount (B i) (2^i):ℝ))/(2:ℝ)^i/Real.sqrt ((i:ℝ)+1)

end CollatzConjecture.Ceiling.FiniteLabelPrediction

namespace CollatzConjecture.Ceiling.FiniteLabelPrediction
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux WeightedSquareRoot CumulativeSquareRoot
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal


lemma papaw_root (i c : ℕ) :
    Real.sqrt ((i:ℝ)+c+1) ≤ (c+1)*Real.sqrt ((i:ℝ)+1) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have l : 1 ≤ (c:ℝ)+1 := by simp
  have t := mul_le_mul_of_nonneg_right (show (c:ℝ)+1 ≤ (c+1:ℝ)^2 by nlinarith)
    (show (0:ℝ) ≤ i+1 by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i)
    (Nat.cast_nonneg c : (0:ℝ) ≤ c)]

lemma papaw_rate {B : ℕ → ℕ → Prop} {c : ℕ}
    (h : adjCount reachesOneBool 0 (2^i) ≤
        (c+1)*(1+mangoCount (B (i+c)) (2^(i+c)))) :
    tulipWeight (chiveAdj reachesOneBool) i ≤
      ((c:ℝ)+1)^2*2^c * papawPenalty B (i+c) := by
  have t : (adjCount reachesOneBool 0 (2^i):ℝ) ≤
      (c+1:ℝ)*(1+(mangoCount (B (i+c)) (2^(i+c)):ℝ)) := by exact_mod_cast h
  have g : 0 < Real.sqrt ((i:ℝ)+1) := by positivity
  have z : 0 < Real.sqrt ((i:ℝ)+c+1) := by positivity
  have ch : chiveAdj reachesOneBool i = (adjCount reachesOneBool 0 (2^i):ℝ) / 2^i := rfl
  rw [tulipWeight,ch,papawPenalty,Nat.cast_add,pow_add (2:ℝ)]
  field_simp
  have v := mul_le_mul t (papaw_root i c) z.le (by positivity)
  linarith only [v]

end CollatzConjecture.Ceiling.FiniteLabelPrediction

namespace CollatzConjecture.Ceiling.FiniteLabelPrediction
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux WeightedSquareRoot CumulativeSquareRoot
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal


/-- Changing the predictor and its exceptional set completely at
each scale does not permit a summable weighted price under failure. -/
theorem papaw_diverges {B : ℕ → ℕ → Prop} (h : ∀ i, PapawRule (reachesTarget 1) (B i) k)
    (bad : ¬(NoNontrivialCycle ∧ NoDivergentOrbit)) :
    ¬Summable (papawPenalty B) := by
  intro v
  obtain ⟨p,q⟩ := reachesOneBool_both_pos_upper_density_of_not_collatz bad
  obtain ⟨c,_,g⟩ := papaw_prefix k
  have t := (summable_nat_add_iff c).mpr v
  apply tulip_diverges reachesOneBool_finDefect p q
  exact (t.mul_left (((c:ℝ)+1)^2*2^c)).of_nonneg_of_le
    (fun n => div_nonneg (chive_pos ..) (Real.sqrt_nonneg _))
    (fun i => papaw_rate (g _ i (h (i+c))))

theorem papaw_tiny :
    Summable (papawPenalty (fun _ x => x = 0)) := by
  have u := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply u.of_nonneg_of_le
  · intro i
    unfold papawPenalty
    positivity
  intro i
  have v : ∀ P : ℕ → Prop, (∀ x, P x → x = 0) → mangoCount P (2^i) = 0 := by
    intro P h
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun x u t => by
      have := h x t
      rw [mem_Icc] at u
      omega))
  have e := v (fun x => x=0) (fun _ t => t)
  have a : 1 ≤ Real.sqrt ((i:ℝ)+1) := by
    apply Real.one_le_sqrt.mpr
    simp
  rw [papawPenalty,e,Nat.cast_zero,add_zero,div_pow,one_pow]
  exact div_le_self (by positivity) a

/-- Even the memory length may be chosen, provided it is fixed
across scales. The constant 1 in the price pays for the initial window. -/
theorem papaw_test :
    (∃ (k : ℕ) (B : ℕ → ℕ → Prop), (∀ i, PapawRule (reachesTarget 1) (B i) k) ∧
      Summable (papawPenalty B)) ↔ NoNontrivialCycle ∧ NoDivergentOrbit := by
  constructor
  · rintro ⟨k,B,h,v⟩
    exact Classical.byContradiction fun p => papaw_diverges h p v
  intro g
  refine ⟨0,fun _ x => x=0,?_,papaw_tiny⟩
  intro i x y a b _
  exact iff_of_true (collatz_of_open_steps g.1 g.2 _ (by omega))
    (collatz_of_open_steps g.1 g.2 _ (by omega))

end CollatzConjecture.Ceiling.FiniteLabelPrediction
