import Collatz.Community.Ledger.OrdinaryArrowSparsity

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
# A single step from zero to almost total access at a moving height

Use the recorded ordinary arrows of OrdinaryArrowThreshold and
write H=2^(20j). The source of a recorded arrow may be reused.
BerylAvoid N n j x means that x has no path in this finite table
to any site below H. No termination hypothesis.

* beryl_full. If H*2^n <= N then all starts in [N,2N) avoid.
* beryl_mass. If n >= 33j and H*2^n >= 2N then the avoiding
  fraction is at most B/2^j for large j. No upper limit on N.
* beryl_jump. At N=2^h, h >= 53j-1, the jump from no access
  to access on at least 1-B/2^j of the starts occurs at the
  single depth h+1-20j.
* beryl_bound. An explicit finite estimate for shorter samples.
  An avoiding path hits a rare site at a new record minimum
  within a bounded time. Price those hits at their own scale.
* beryl_scale. Transfer the event for larger samples by reading
  one label at the first descent below 2^(80j).

Uses OrdinaryArrowSparsity, CommonOrbitTwentieth, the shortcut
affine identity, DiagonalVisibility and the first-exit foundation.
This leaves the return from a low point to a high gap open.
-/

namespace CollatzConjecture.Ceiling.MovingArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock OrdinaryArrowSparsity DiagonalVisibility PrefixLandingLaw ComponentContrast CommonOrbitPower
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

/-- The recorded component of x avoids the entire initial interval. -/
def BerylAvoid (N n j x : ℕ) :=
  ∀ y, RubyWalk (onyxSources N n) x y → cragH j ≤ y

lemma beryl_refl (S : Finset ℕ) (x : ℕ) : RubyWalk S x x :=
  ⟨0,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

lemma BerylAvoid.large (p : BerylAvoid N n j x) : cragH j ≤ x := p _ (beryl_refl ..)

lemma BerylAvoid.later (p : BerylAvoid N n j x) (q : RubyWalk (onyxSources N n) x y) :
    BerylAvoid N n j y := fun _ h => p _ (q.follow h)

lemma beryl_long (l : 16 < N) (a : x < 2*N) (b : 2*N ≤ z)
    (q : z ∉ onyxSources N n) (p : collatzStep^[d] x = z)
    (f : ∀ i < d, collatzStep^[i] x ∈ onyxSources N n) : n ≤ d+1 := by
  obtain ⟨i,m,_,r,h⟩ := jasper_last a b (show RubyStop (onyxSources N n) x z from
    ⟨q,d,p,f⟩)
  have e := jasper_late l r q
  by_contra! w
  have v : collatzStep^[d] x ∈ onyxSources N n := by
    rcases le_or_gt d i with t|t
    · exact h d t
    have u := r.2.2.2.1 (d-i) (by omega)
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel t.le] at u
    exact u
  exact q (p ▸ v)

lemma beryl_eight (b : 1 ≤ j) : 8 < cragH j := by
  have v := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ 20*j)
  exact lt_of_lt_of_le (by decide : 8 < 2^4) v

lemma beryl_free (l : 16 < N) (b : 1 ≤ j) (p : 2*N ≤ cragH j*2^n)
    (a : x < 2*N) (g : BerylAvoid N n j x) (i : ℕ) (u : i < n) :
    RubyWalk (onyxSources N n) x (collatzStep^[i] x) := by
  suffices ∀ d, d+1 < n → collatzStep^[d] x ∈ onyxSources N n from
    ⟨i,rfl,fun d w => this d (by omega)⟩
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro h
    have f (k : ℕ) (v : k < d) := ih k v (by omega)
    have r := g _ ⟨d,rfl,f⟩
    have t := beryl_eight b
    by_contra y
    have q : 2*N ≤ collatzStep^[d] x := by
      by_contra! e
      exact y ((onyx_sources ..).mpr (onyx_halves (by omega) (by omega) e
        (p.trans (Nat.mul_le_mul_right _ r))))
    exact h.not_ge (beryl_long l a q y rfl f)

end CollatzConjecture.Ceiling.MovingArrowThreshold

namespace CollatzConjecture.Ceiling.MovingArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock OrdinaryArrowSparsity DiagonalVisibility PrefixLandingLaw ComponentContrast CommonOrbitPower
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

structure BerylRecord (N n x i : ℕ) : Prop where
  walk : RubyWalk (onyxSources N n) x (T^[i] x)
  low : ∀ k ≤ i, T^[i] x ≤ T^[k] x

lemma BerylRecord.le (r : BerylRecord N n x i) : T^[i] x ≤ x := r.low 0 (Nat.zero_le _)

lemma beryl_time (f : ¬JasperRare j y) (u : t ≤ 20*j) :
    t+shortcutOddCount t y < 33*j := by
  have v := shortcutOddCount_iterate_add t (20*j-t) y
  rw [Nat.add_sub_of_le u] at v
  unfold JasperRare at f
  omega

lemma beryl_drop (g : cragH j ≤ y) (f : ¬JasperRare j y) :
    2*T^[20*j] y ≤ y := by
  let d := shortcutOddCount (20*j) y
  have a : 3^d*4 ≤ (2:ℕ)^(20*j) := by
    have q := jasper_pow f
    rw [pow_add] at q
    exact (Nat.mul_le_mul_left _ (by decide : (4:ℕ) ≤ 3^14)).trans q
  have v := (shortcut_affine_bounds y (20*j)).2
  rw [odds_count] at v
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^(20*j))
  calc
    _ = 2*(2^(20*j)*T^[20*j] y) := by ring
    _ ≤ 2*(3^d*(y+2^(20*j))) := Nat.mul_le_mul_left _ v
    _ ≤ 2*(3^d*(y+y)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left g _))
    _ = 3^d*4*y := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ a

lemma beryl_min (y t : ℕ) : ∃ k ≤ t, ∀ i ≤ t, T^[k] y ≤ T^[i] y := by
  obtain ⟨k,a,b⟩ := Finset.exists_min_image (range (t+1)) (fun k => T^[k] y)
    (show (range (t+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
  exact ⟨k,Nat.le_of_lt_succ (mem_range.mp a),fun _ h => b _ (mem_range.mpr (by omega))⟩

end CollatzConjecture.Ceiling.MovingArrowThreshold

namespace CollatzConjecture.Ceiling.MovingArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock OrdinaryArrowSparsity DiagonalVisibility PrefixLandingLaw ComponentContrast CommonOrbitPower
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma beryl_next (l : 16 < N) (b : 1 ≤ j) (p : 2*N ≤ cragH j*2^n)
    (q : 33*j ≤ n) (a : x < 2*N) (g : BerylAvoid N n j x) (r : BerylRecord N n x i)
    (f : ¬JasperRare j (T^[i] x)) :
    ∃ k ≤ i+20*j, BerylRecord N n x k ∧ 2*T^[k] x ≤ T^[i] x := by
  let y := T^[i] x
  have u := g.later r.walk
  have d := beryl_drop u.large f
  obtain ⟨k,v,w⟩ := beryl_min y (20*j)
  have c := beryl_free l b p (r.le.trans_lt a) u _ ((beryl_time f v).trans_le q)
  have e := actual_time y k
  rw [odds_count] at e
  have z : T^[i+k] x = T^[k] y := by rw [add_comm,Function.iterate_add_apply]
  refine ⟨i+k,by omega,⟨?_,?_⟩,?_⟩
  · rw [z,← e]
    exact r.walk.follow c
  · intro h t
    rw [z]
    rcases le_or_gt h i with s|s
    · exact (w 0 (Nat.zero_le _)).trans (r.low h s)
    have m : T^[h] x = T^[h-i] y := by
      unfold y
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel s.le]
    rw [m]
    exact w _ (by omega)
  rw [z]
  exact (Nat.mul_le_mul_left 2 (w _ le_rfl)).trans d

end CollatzConjecture.Ceiling.MovingArrowThreshold

namespace CollatzConjecture.Ceiling.MovingArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock OrdinaryArrowSparsity DiagonalVisibility PrefixLandingLaw ComponentContrast CommonOrbitPower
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma beryl_rare (l : 16 < N) (b : 1 ≤ j) (p : 2*N ≤ cragH j*2^n)
    (q : 33*j ≤ n) (a : x < 2*N) (g : BerylAvoid N n j x) (v : x < 2^h) :
    ∃ i ≤ 20*j*h, BerylRecord N n x i ∧ JasperRare j (T^[i] x) := by
  by_contra! y
  have f (m : ℕ) (u : m ≤ h) :
      ∃ i ≤ 20*j*m, BerylRecord N n x i ∧ 2^m*T^[i] x ≤ x := by
    induction m with
    | zero =>
      exact ⟨0,by simp,⟨beryl_refl ..,fun k t => by rw [Nat.eq_zero_of_le_zero t]⟩,by simp⟩
    | succ m ih =>
      obtain ⟨i,d,k,e⟩ := ih (by omega)
      have r : i ≤ 20*j*h := d.trans (Nat.mul_le_mul_left _ (by omega))
      obtain ⟨z,t,o,w⟩ := beryl_next l b p q a g k (y _ r k)
      refine ⟨z,?_,o,?_⟩
      · rw [Nat.mul_succ]
        omega
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ w).trans e
  obtain ⟨i,_,r,e⟩ := f h le_rfl
  have s := g _ r.walk
  have t := beryl_eight b
  exact v.not_ge ((Nat.le_mul_of_pos_right _ (by omega : 0 < T^[i] x)).trans e)

noncomputable def berylLayer (M j h t : ℕ) :=
  (Icc 1 M).filter (fun x => ∃ i ≤ t, T^[i] x ∈ jasperSites (2^h) j ∧
                               ∀ k ≤ i, 2^h ≤ T^[k] x)

end CollatzConjecture.Ceiling.MovingArrowThreshold

namespace CollatzConjecture.Ceiling.MovingArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock OrdinaryArrowSparsity DiagonalVisibility PrefixLandingLaw ComponentContrast CommonOrbitPower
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma beryl_sites (u : 20*j ≤ h) :
    ((jasperSites (2^h) j).card:ℝ)/(2^h:ℕ) ≤ 5100*cragRate j := by
  let M := (2:ℕ)^h
  let R := cragH j
  have g : R ≤ M := Nat.pow_le_pow_right (by decide : 0 < 2) u
  have e : (2*M/R+1)*R ≤ 3*M := by
    have := Nat.div_mul_le_self (2*M) R
    rw [add_mul,one_mul]
    omega
  have b : (jasperSites M j).card*R ≤ 5100*524272^j*M := by
    calc
      _ ≤ jasperCost M j*R := Nat.mul_le_mul_right _ (jasper_card ..)
      _ = 1700*524272^j*((2*M/R+1)*R) := by unfold jasperCost R cragH;ring
      _ ≤ 1700*524272^j*(3*M) := Nat.mul_le_mul_left _ e
      _ = _ := by ring
  have z : 0 < (R:ℝ) := by exact_mod_cast crag_pos j
  rw [cragRate_eq,← mul_div_assoc]
  change ((jasperSites M j).card:ℝ)/M ≤ 5100*524272^j/R
  exact (div_le_div_iff₀ (by unfold M;positivity) z).mpr (by exact_mod_cast b)

lemma beryl_price (b : 1 ≤ j) (u : 20*j ≤ h) (M t : ℕ) :
    ((berylLayer M j h t).card:ℝ) ≤
      142800*((t:ℝ)+1)^2*M*cragRate j := by
  have p := crag_marks (show 2 ≤ 2^h from Nat.le_self_pow (by omega) _)
    (jasperSites (2^h) j) (show berylLayer M j h t ⊆ Icc 1 M from filter_subset ..)
    (t:=t) (fun _ f => (mem_filter.mp f).2)
  exact (p.trans (mul_le_mul_of_nonneg_left (beryl_sites u) (by positivity))).trans_eq (by ring)

end CollatzConjecture.Ceiling.MovingArrowThreshold

namespace CollatzConjecture.Ceiling.MovingArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock OrdinaryArrowSparsity DiagonalVisibility PrefixLandingLaw ComponentContrast CommonOrbitPower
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma beryl_cover (l : 16 < N) (b : 1 ≤ j) (p : 2*N ≤ cragH j*2^n)
    (q : 33*j ≤ n) (a : M < 2*N) (w : M < 2^h) :
    population (BerylAvoid N n j) M ⊆
      (Ico (20*j) h).biUnion (fun k => berylLayer M j k (20*j*h)) := by
  intro x f
  obtain ⟨v,g⟩ := mem_filter.mp f
  have y := (mem_Icc.mp v).2
  obtain ⟨i,u,r,s⟩ := beryl_rare l b p q (y.trans_lt a) g (y.trans_lt w)
  let z := T^[i] x
  let k := Nat.log 2 z
  have d : 2^(20*j) ≤ z := g _ r.walk
  have e : 20*j ≤ k := by
    have := Nat.log_mono_right (b:=2) d
    rwa [Nat.log_pow (by decide : 1 < 2)] at this
  have h₁ : k < h := Nat.log_lt_of_lt_pow
    (lt_of_lt_of_le (by positivity) d).ne' (r.le.trans_lt (y.trans_lt w))
  refine mem_biUnion.mpr ⟨k,mem_Ico.mpr ⟨e,h₁⟩,mem_filter.mpr ⟨v,i,u,?_,?_⟩⟩
  · have c : z < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) z
    rw [pow_succ'] at c
    exact mem_filter.mpr ⟨mem_range.mpr c,s⟩
  intro t m
  have : z ≠ 0 := (lt_of_lt_of_le (by positivity) d).ne'
  exact (Nat.pow_log_le_self 2 this).trans (r.low t m)

theorem beryl_bound (l : 16 < N) (b : 1 ≤ j) (p : 2*N ≤ cragH j*2^n)
    (q : 33*j ≤ n) (a : M < 2*N) (w : M < 2^h) :
    ((population (BerylAvoid N n j) M).card:ℝ) ≤
      h*(142800*((20*(j:ℝ)*h)+1)^2*M*cragRate j) := by
  let t := 20*j*h
  have f := (card_le_card (beryl_cover l b p q a w)).trans card_biUnion_le
  have v : ((population (BerylAvoid N n j) M).card:ℝ) ≤
      ∑ k ∈ Ico (20*j) h, ((berylLayer M j k t).card:ℝ) := by exact_mod_cast f
  refine v.trans ?_
  have c := sum_le_sum (s:=Ico (20*j) h) (fun k h => beryl_price b (mem_Ico.mp h).1 M t)
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul] at c
  unfold t at c
  simp only [Nat.cast_mul,Nat.cast_ofNat] at c
  have := cragRate_pos j
  exact c.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) (by positivity))

end CollatzConjecture.Ceiling.MovingArrowThreshold

namespace CollatzConjecture.Ceiling.MovingArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock OrdinaryArrowSparsity DiagonalVisibility PrefixLandingLaw ComponentContrast CommonOrbitPower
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma beryl_local (l : 16 < N) (b : 1 ≤ j) (p : 2*N ≤ cragH j*2^n)
    (q : 33*j ≤ n) (a : M < 2*N) (w : M < 2^(81*j)) :
    ((population (BerylAvoid N n j) M).card:ℝ) ≤
      10^14*(j:ℝ)^5*cragRate j*M := by
  refine (beryl_bound l b p q a w).trans ?_
  push_cast
  have v : (1:ℝ) ≤ j := by exact_mod_cast b
  have h : 20*(j:ℝ)*(81*j)+1 ≤ 1621*(j:ℝ)^2 := by
    linarith only [one_le_pow₀ (n:=2) v]
  have e := cragRate_pos j
  calc
    _ ≤ 81*(j:ℝ)*(142800*(1621*(j:ℝ)^2)^2*M*cragRate j) := by
      gcongr
    _ = 30393397918800*(j:ℝ)^5*cragRate j*M := by ring
    _ ≤ _ := by gcongr;norm_num

def BerylPull (H : ℕ) (P : ℕ → Prop) (x : ℕ) :=
  ∀ i, T^[i] x < H → (∀ k < i, H ≤ T^[k] x) → P (T^[i] x)

lemma beryl_pull (u : x < H) : BerylPull H P x ↔ P x := by
  constructor
  · intro p
    exact p 0 u (fun _ h => (Nat.not_lt_zero _ h).elim)
  intro p i _ r
  by_cases f : i = 0
  · rwa [f,Function.iterate_zero_apply]
  exact (u.not_ge (r 0 (Nat.pos_of_ne_zero f))).elim

lemma beryl_stable (H : ℕ) (P : ℕ → Prop) : facetStable H (BerylPull H P) := by
  intro x a
  constructor
  · intro f i w v
    cases i with
    | zero => exact (w.not_ge a).elim
    | succ i =>
      exact f i w (fun k g => v (k+1) (Nat.succ_lt_succ g))
  intro f i w v
  refine f (i+1) w ?_
  rintro (_|k) h
  · exact a
  exact v k (Nat.succ_lt_succ_iff.mp h)

end CollatzConjecture.Ceiling.MovingArrowThreshold

namespace CollatzConjecture.Ceiling.MovingArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock OrdinaryArrowSparsity DiagonalVisibility PrefixLandingLaw ComponentContrast CommonOrbitPower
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma beryl_read (b : 1 ≤ j) (p : 2*N ≤ cragH j*2^n)
    (a : x ∈ Ico N (2*N)) (g : BerylAvoid N n j x) (v : OnyxRead N n z x) :
    BerylAvoid N n j z := by
  obtain ⟨i,rfl,h⟩ := v
  apply g.later
  refine ⟨i,rfl,?_⟩
  have t := beryl_eight b
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro u
    have r (k : ℕ) (f : k ≤ d) : cragH j ≤ collatzStep^[k] x :=
      g _ ⟨k,rfl,fun _ e => ih _ (e.trans_le f) ((e.trans_le f).trans u)⟩
    have s := r d le_rfl
    exact (onyx_sources ..).mpr (onyx_path a (Nat.lt_succ_self d) (h d u)
      (fun k f => by have := r k (Nat.le_of_lt_succ f);omega) (by omega)
      (p.trans (Nat.mul_le_mul_right _ s)))

lemma beryl_visible (g : TimedFall h L k x) (u : x < 2*N) (v : 2*(k+1) ≤ n)
    (r : ∀ i < t, 2^h ≤ T^[i] x) : OnyxRead N n (T^[t] x) x := by
  obtain ⟨d,_,e,b⟩ := g
  have s : t ≤ d := le_of_not_gt (fun z => e.not_ge (r d z))
  rcases le_or_gt t (k+1) with f|f
  · obtain ⟨i,a,w⟩ := visible_clock x t
    exact ⟨i,w,fun _ h => Or.inl (by omega)⟩
  obtain ⟨i,a,w⟩ := visible_clock x (k+1)
  have z : ∀ j ≥ k+1, j ≤ t → Inside (2*N-1) (T^[k+1] x) (T^[j] x) := by
    intro j y
    induction j, y using Nat.le_induction with
    | base =>
      have m := b (k+1) (by omega) (by omega)
      exact fun _ => Inside.refl (by omega)
    | succ j m ih =>
      intro h
      have q := ih (by omega)
      have s := b _ (show k < j+1 by omega) (by omega)
      rw [Function.iterate_succ_apply' T j] at s ⊢
      exact q.trans (inside_step_of_peak (inside_end q) (by omega))
  obtain ⟨m,h,l⟩ := z t f.le le_rfl
  refine ⟨m+i,by rwa [Function.iterate_add_apply,w],?_⟩
  intro j j'
  rcases lt_or_ge j i with y|y
  · exact Or.inl (by omega)
  have q := l (j-i) (by omega)
  rw [← w,← Function.iterate_add_apply,Nat.sub_add_cancel y] at q
  exact Or.inr (by omega)

end CollatzConjecture.Ceiling.MovingArrowThreshold

namespace CollatzConjecture.Ceiling.MovingArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock OrdinaryArrowSparsity DiagonalVisibility PrefixLandingLaw ComponentContrast CommonOrbitPower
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma beryl_upper (l : 16 < N) (b : 1 ≤ j) (p : 2*N ≤ cragH j*2^n)
    (q : 33*j ≤ n) (w : cragH (4*j) ≤ N) :
    cragBase (4*j) (BerylPull (cragH (4*j)) (BerylAvoid N n j)) ≤
      10^14*(j:ℝ)^5*cragRate j := by
  let U := cragH (4*j)
  let A := BerylAvoid N n j
  have g : 0 < U := crag_pos _
  have f : population (BerylPull U A) (U-1) ⊆ population A (U-1) := by
    intro x h
    obtain ⟨a,u⟩ := mem_filter.mp h
    have := (mem_Icc.mp a).2
    exact mem_filter.mpr ⟨a,(beryl_pull (by omega : x < U)).mp u⟩
  have e : U ≤ 2^(81*j) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 20*(4*j) ≤ 81*j)
  change U ≤ N at w
  have v := beryl_local l b p q (by omega : U-1 < 2*N) (by omega : U-1 < 2^(81*j))
  have a : ((population (BerylPull U A) (U-1)).card:ℝ) ≤
      (population (BerylAvoid N n j) (U-1)).card := by exact_mod_cast card_le_card f
  have r := cragRate_pos j
  rw [cragBase,div_le_iff₀ (by exact_mod_cast g)]
  exact a.trans (v.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (show U-1 ≤ U by omega)) (by positivity)))

lemma beryl_door (b : 1 ≤ j) (p : 2*N ≤ cragH j*2^n) (w : cragH (4*j) ≤ N)
    (L : ℕ) :
    onyxMean N (BerylAvoid N n j) ≤
      onyxMean N (BerylPull (cragH (4*j)) (BerylAvoid N n j)) +
      onyxMean N (fun x => ¬TimedFall (80*j) L (28*j) x) := by
  have r : 2*(28*j+1) ≤ n := by
    have d : 2^(20*(4*j)) ≤ (2:ℕ)^(20*j+n) := by
      rw [pow_add]
      exact w.trans ((show N ≤ 2*N by omega).trans p)
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp d
    omega
  refine onyx_combine ?_
  intro x a g
  apply or_iff_not_imp_right.mpr
  intro f i _ u
  rw [cragH,show 20*(4*j)=80*j by omega] at u
  exact beryl_read b p a g
    (beryl_visible (not_not.mp f) (mem_Ico.mp a).2 r u)

end CollatzConjecture.Ceiling.MovingArrowThreshold

namespace CollatzConjecture.Ceiling.MovingArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock OrdinaryArrowSparsity DiagonalVisibility PrefixLandingLaw ComponentContrast CommonOrbitPower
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma beryl_power (b : 1 ≤ j) :
    cragRate (4*j) ≤ (j:ℝ)^5*cragRate j := by
  have v : cragRate (4*j) ≤ cragRate j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact v.trans (le_mul_of_one_le_left (cragRate_pos j).le
    (one_le_pow₀ (by exact_mod_cast b)))

/-- The project comparison can be used at a four times larger
bit length with rare-event scale kept at the original depth. -/
lemma beryl_scale :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop,
      10^14*(j:ℝ)^5*cragRate j ≤ B/2^j ∧
      ∀ N ≥ cragH (4*j), ∀ P : ℕ → Prop, facetStable (cragH (4*j)) P →
        cragBase (4*j) P ≤ 10^14*(j:ℝ)^5*cragRate j →
        positiveStartsFraction P N ≤ B/2^j := by
  obtain ⟨a,g⟩ := crag_growth 5
  obtain ⟨D,E,_,v,w⟩ := crag_all a
  refine ⟨10^36+E,by positivity,?_⟩
  filter_upwards [g D,eventually_ge_atTop 1] with j f b
  obtain ⟨q,h,i,u,t⟩ := f
  have z : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have r := cragRate_pos j
  constructor
  · have c := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=5) z)
      (by positivity : 0 ≤ (j:ℝ)^5*cragRate j*2^j)
    rw [le_div_iff₀ (by positivity)]
    linarith only [c,v,t]
  intro N l P p k
  have o := w (4*q) (4*j) N (by omega) (by omega) (by omega) l P p
  have d : cragBase (4*j) P + cragRate (4*j) ≤
      (10^14+1)*(j:ℝ)^5*cragRate j := by linarith only [k,beryl_power b]
  have s := o.trans (add_le_add (mul_le_mul_of_nonneg_left d (by positivity)) le_rfl)
  have y : (2:ℝ)^j ≤ ((4*q:ℕ):ℝ)^a :=
    u.trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _)
  have d' : E / ((4*q:ℕ):ℝ)^a * 2^j ≤ E := by
    have x : 0 < ((4*q:ℕ):ℝ)^a := lt_of_lt_of_le (by positivity) y
    exact (mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ E/((4*q:ℕ):ℝ)^a)).trans_eq
      (div_mul_cancel₀ _ x.ne')
  rw [le_div_iff₀ (by positivity)]
  have m := mul_le_mul_of_nonneg_right s (show (0:ℝ) ≤ 2^j by positivity)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at m d'
  linarith only [m,d',t]

end CollatzConjecture.Ceiling.MovingArrowThreshold

namespace CollatzConjecture.Ceiling.MovingArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock OrdinaryArrowSparsity DiagonalVisibility PrefixLandingLaw ComponentContrast CommonOrbitPower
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma beryl_one (g : 0 < N) (P : ℕ → Prop) :
    onyxMean N P ≤ 2*positiveStartsFraction P (2*N) := by
  refine (onyx_population g P).trans_eq ?_
  rw [← population_rate,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

lemma beryl_clock (j : ℕ) :
    crestRatio^(28*j)*(2:ℝ)^j ≤ 1 := by
  rw [pow_mul,← mul_pow]
  exact pow_le_one₀ (by unfold crestRatio;positivity) (by norm_num [crestRatio])

lemma beryl_price_time :
    ∃ B : ℝ, 0 < B ∧ ∀ j N, 1 ≤ j → 1 ≤ N →
      onyxMean N (fun x => ¬TimedFall (80*j) (2*N) (28*j) x) ≤ B/2^j := by
  obtain ⟨C,c,w⟩ := timed_fall_power
  refine ⟨2*(480+32*C),by positivity,?_⟩
  intro j N b a
  let d := 5*(80*j/350)
  have f : (2:ℝ)^j ≤ 32*2^d := by
    have e : j ≤ 5+d := by unfold d;omega
    have q := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) e
    rw [pow_add] at q
    norm_num at q
    exact q
  have v := mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ C/2^d)
  rw [show C/(2:ℝ)^d*(32*2^d)=32*C by field_simp] at v
  have g : 480*crestRatio^(28*j)+C/2^d ≤ (480+32*C)/2^j := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [v,beryl_clock j]
  have z := w (80*j) (2*N) (28*j) (2*N) (by omega) Nat.lt_two_pow_self
  rw [Nat.cast_mul,Nat.cast_ofNat] at z
  refine (onyx_population a _).trans ((div_le_iff₀ (by positivity)).mpr (z.trans ?_))
  exact (mul_le_mul_of_nonneg_right g (show 0 ≤ 2*(N:ℝ) by positivity)).trans_eq (by ring)

end CollatzConjecture.Ceiling.MovingArrowThreshold

namespace CollatzConjecture.Ceiling.MovingArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock OrdinaryArrowSparsity DiagonalVisibility PrefixLandingLaw ComponentContrast CommonOrbitPower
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma beryl_pop (u : 0 < N) (P : ℕ → Prop) :
    onyxMean N P ≤ ((population P (2*N-1)).card:ℝ)/N := by
  rw [onyxMean]
  simp only [flag,sum_boole]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_card (show (Ico N (2*N)).filter P ⊆ population P (2*N-1) from by
    intro x h
    obtain ⟨a,b⟩ := mem_filter.mp h
    have := mem_Ico.mp a
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,b⟩)

/-- An unbounded sample ratio costs no loss in the exponent. -/
theorem beryl_mass :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ N n : ℕ, 16 < N →
      2*N ≤ cragH j*2^n → 33*j ≤ n →
      onyxMean N (BerylAvoid N n j) ≤ B/2^j := by
  obtain ⟨B,h,v⟩ := beryl_scale
  obtain ⟨C,c,r⟩ := beryl_price_time
  refine ⟨2*B+C,by positivity,?_⟩
  filter_upwards [v,eventually_ge_atTop 1] with j f b N n l p q
  have y : 0 < N := by omega
  rcases lt_or_ge N (cragH (4*j)) with a|a
  · have g : 2*N-1 < 2^(81*j) := by
      have m : 2*cragH (4*j) ≤ 2^(81*j) := by
        unfold cragH
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    have u := beryl_local l b p q (by omega : 2*N-1 < 2*N) g
    have e : ((2*N-1:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (show 2*N-1 ≤ 2*N by omega)
    have w := mul_le_mul f.1 e (by positivity) (by positivity)
    refine (beryl_pop y _).trans ((div_le_iff₀ (by positivity)).mpr (u.trans (w.trans ?_)))
    rw [add_div,add_mul]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  have g := f.2 (2*N) (by omega) _ (beryl_stable _ _) (beryl_upper l b p q a)
  have e := (beryl_one y _).trans (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2))
  refine (beryl_door b p a (2*N)).trans ?_
  rw [add_div,mul_div_assoc]
  exact add_le_add e (r j N b y)

end CollatzConjecture.Ceiling.MovingArrowThreshold

namespace CollatzConjecture.Ceiling.MovingArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock OrdinaryArrowSparsity DiagonalVisibility PrefixLandingLaw ComponentContrast CommonOrbitPower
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma beryl_half (x : ℕ) : x ≤ 2*collatzStep x := by
  rw [collatzStep]
  split
  · rename_i h
    have := Nat.even_iff.mp h
    omega
  omega

lemma beryl_zero (p : 2*cragH j*2^n ≤ 2*N) (a : x ∈ Ico N (2*N)) :
    BerylAvoid N n j x := by
  intro y f
  obtain ⟨i,rfl,q⟩ := f
  cases i with
  | zero =>
    have u : 2*cragH j ≤ 2*cragH j*2^n := Nat.le_mul_of_pos_right _ (by positivity)
    have := (mem_Ico.mp a).1
    change cragH j ≤ x
    omega
  | succ i =>
    have u := onyx_source ((onyx_sources ..).mp (q i (by omega)))
    have e := Nat.le_of_mul_le_mul_right (p.trans u) (by positivity)
    rw [Function.iterate_succ_apply']
    exact Nat.le_of_mul_le_mul_left (e.trans (beryl_half _)) (by decide : 0 < 2)

theorem beryl_full (p : 2*cragH j*2^n ≤ 2*N) (v : 0 < N) :
    onyxMean N (BerylAvoid N n j) = 1 := by
  have g : ∑ x ∈ Ico N (2*N), flag (BerylAvoid N n j x) =
      ∑ _x ∈ Ico N (2*N), (1:ℝ) :=
    sum_congr rfl fun _ a => flag_yes (beryl_zero p a)
  rw [onyxMean,g,sum_const,Nat.card_Ico,show 2*N-N=N by omega,nsmul_eq_mul,
    mul_one,div_self (by positivity)]

end CollatzConjecture.Ceiling.MovingArrowThreshold

namespace CollatzConjecture.Ceiling.MovingArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare ShortcutSparsity CommonOrbitTwentieth SquareRootClock OrdinaryArrowSparsity DiagonalVisibility PrefixLandingLaw ComponentContrast CommonOrbitPower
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

/-- One step from no access to almost complete access. Here the
target grows and the recording depth can be shorter than log₂ N. -/
theorem beryl_jump :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ h ≥ 53*j-1, ∀ n : ℕ,
      (n < h+1-20*j → onyxMean (2^h) (BerylAvoid (2^h) n j) = 1) ∧
      (h+1-20*j ≤ n → onyxMean (2^h) (BerylAvoid (2^h) n j) ≤ B/2^j) := by
  obtain ⟨B,h,v⟩ := beryl_mass
  refine ⟨B,h,?_⟩
  filter_upwards [v,eventually_ge_atTop 1] with j f b H g n
  constructor
  · intro y
    refine beryl_full ?_ (by positivity)
    unfold cragH
    rw [mul_assoc,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  intro y
  have t : 16 < 2^H := lt_of_lt_of_le (by decide : 16 < 2^5)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  refine f _ _ t ?_ (by omega)
  unfold cragH
  rw [← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

end CollatzConjecture.Ceiling.MovingArrowThreshold
