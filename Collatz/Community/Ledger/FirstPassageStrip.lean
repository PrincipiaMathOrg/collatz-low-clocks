import Collatz.Community.Ledger.FirstPassageParity
import Collatz.Community.Ledger.TritBandScreen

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
# One arithmetic origin per length and count, and a global stop test

The reductions in the general thread, message
eef3176e63cd4980976311b1e81ca120, following n-10c96616e8 and
Alfred Rossi's parity tests. In the formalization the backwards
choice can be made with natural numbers only.

* plisse_backward. Take any positive shortcut lap with least site
  m greater than two. Among all passing paths on the lap that end
  at m take a shortest one. The suffix dropping its first letter
  fails, which forces the start x into the strip. A passing prefix
  ends at a value at most m, hence at m, so it cannot be shorter.
* plisse_cycles. It is sufficient to check evenness only on the
  indicated origins and running minima. No quantitative reciprocal
  estimate is used in this implication.
* plisse_restart and plisse_divergence. On an escape the pure
  multiplier times the origin tends to infinity by positivity of
  kept. Every sufficiently late restart then fails forever.
  DamasseStop is equivalent to NoDivergentOrbit unconditionally.
* plisse_collatz combines the two outstanding tests. The proof
  does not invoke DamasseCap or DamasseReciprocal. The latter is
  only used for the converse about the cycle test in plisse_exact
  and plisse_both.

This proves reductions, not the two tested conditions.
-/

namespace CollatzConjecture.Ceiling.FirstPassageStrip
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen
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


/-- The arithmetic strip used to choose the origin of a possible
cyclic witness. The definition only uses the two integers t and j,
where j+1 is the actual odd count. -/
def plisseOrigin (t j : ℕ) := 2^(t+1) / 3^(j+1)

def PlisseStrip (t j x : ℕ) :=
  3^(j+1)*x ≤ 2^(t+1) ∧ 2^(t+1) < 3^j*(3*x+1)

lemma plisse_unique (g : PlisseStrip t j x) :
    plisseOrigin t j = x := by
  obtain ⟨a,b⟩ := g
  unfold plisseOrigin
  have p : 0 < 3^(j+1) := by positivity
  apply Nat.div_eq_of_lt_le
  · rw [mul_comm]
    exact a
  rw [mul_comm,pow_succ 3,mul_assoc]
  exact b.trans_le (Nat.mul_le_mul_left _ (by omega))

lemma plisse_strip (p : DamassePass (t+1) x) (q : ¬DamassePass t (T x)) :
    Odd x ∧ ∃ j, shortcutOddCount (t+1) x = j+1 ∧ PlisseStrip (t+1) j x := by
  have a : shortcutOddCount (t+1) x =
      (if Even x then 0 else 1) + shortcutOddCount t (T x) := by
    rw [add_comm t,damasse_add]
    simp [shortcutOddCount]
  unfold DamassePass at p q
  rw [a] at p
  by_cases e : Even x
  · rw [ite_eq_left e,zero_add,pow_succ] at p
    have u := Nat.mul_le_mul_left 2 (show 2^t * 2 < 3^shortcutOddCount t (T x)* T x by omega)
    rw [mul_left_comm _ (3^_),paduasoy_even e] at u
    omega
  refine ⟨Nat.not_even_iff_odd.mp e,shortcutOddCount t (T x),?_,?_,?_⟩
  · rw [a,ite_eq_right e,add_comm]
  · rw [ite_eq_right e,add_comm 1] at p
    rw [pow_succ 2 (t+1)]
    exact p
  have v := Nat.mul_lt_mul_of_pos_left (show 2^t * 2 < 3^shortcutOddCount t (T x)* T x by omega)
    (by decide : 0 < 2)
  rw [mul_left_comm _ (3^_),paduasoy_odd e] at v
  rw [pow_succ,pow_succ]
  omega

end CollatzConjecture.Ceiling.FirstPassageStrip

namespace CollatzConjecture.Ceiling.FirstPassageStrip
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen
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


lemma plisse_efficiency (q : DamassePass i x) (l : i ≤ t) :
    3^shortcutOddCount t x * x * T^[i] x ≤ 2^(t+1) * T^[t] x := by
  have g := damasse_lower (t-i) (T^[i] x)
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel l] at g
  have a : 3^shortcutOddCount i x * x ≤ 2^(i+1) := by
    rw [pow_succ]
    exact q
  have h := Nat.mul_le_mul a g
  rw [mul_mul_mul_comm,← mul_assoc (2^_),← pow_add,← pow_add,
    ← damasse_add,Nat.add_sub_of_le l,show i+1+(t-i)=t+1 by omega] at h
  rwa [mul_assoc (3^_)]

/-- At a strip origin whose last value is no larger than the
initial one, an earlier pass can occur only at a value no larger
than the last one. No height floor or product estimate. -/
theorem plisse_prefix (d : 0 < x) (v : PlisseStrip t j x) (e : shortcutOddCount t x = j+1)
    (b : T^[t] x ≤ x) (l : i ≤ t) (q : DamassePass i x) :
    T^[i] x ≤ T^[t] x := by
  have g := plisse_efficiency q l
  rw [e,pow_succ] at g
  by_contra! h
  have z : 0 < T^[t] x := shortcutIterate_pos d t
  have f := g.trans_lt (Nat.mul_lt_mul_of_pos_right v.2 z)
  have a := Nat.mul_le_mul_left (3^j*3*x) h
  have u := a.trans_lt f
  simp only [mul_assoc] at u
  have := Nat.lt_of_mul_lt_mul_left u
  nlinarith

end CollatzConjecture.Ceiling.FirstPassageStrip

namespace CollatzConjecture.Ceiling.FirstPassageStrip
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen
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


/-- Obtain a shortcut lap outside home from the ordinary
form of the cycle problem, allowing ordinary skipped peaks. -/
lemma plisse_foreign (g : ¬NoNontrivialCycle) :
    ∃ z, 0 < z ∧ DamasseLoop z ∧ ¬ReachesOne z := by
  unfold NoNontrivialCycle at g
  push Not at g
  obtain ⟨x,k,u,v,e,o,p,q⟩ := g
  have c : Cyclic x := ⟨k,v,e⟩
  obtain ⟨i,j,h⟩ := fjord_periodic c.bounded
  refine ⟨T^[i] x,shortcutIterate_pos u i,⟨j,h⟩,fun a => ?_⟩
  obtain ⟨l,b⟩ := (shortcut_one x i).mpr a
  have y : Function.IsPeriodicPt collatzStep k x := e
  have z : collatzStep^[k*l] x = x := y.mul_const l
  have r : l ≤ k*l := Nat.le_mul_of_pos_left l v
  have z₀ : collatzStep^[k*l] x = collatzStep^[k*l-l] 1 := by
    rw [← b,← Function.iterate_add_apply,Nat.sub_add_cancel r]
  rw [z] at z₀
  rcases iterate_one_mem (k*l-l) with w|w|w <;> omega

lemma plisse_minimum (g : ¬NoNontrivialCycle) :
    ∃ m, 2 < m ∧ DamasseLoop m ∧ ∀ i, m ≤ T^[i] m := by
  obtain ⟨z,l,⟨k,p⟩,h⟩ := plisse_foreign g
  let R := fun y : ℕ => ∃ i : ℕ, T^[i] z = y
  have v : ∃ y, R y := ⟨z,0,rfl⟩
  obtain ⟨i,e⟩ := Nat.find_spec v
  refine ⟨T^[i] z,?_,⟨k,p.apply_iterate i⟩,fun j => ?_⟩
  · have a : 0 < T^[i] z := shortcutIterate_pos l i
    by_contra! b
    apply h
    apply (shortcut_one z i).mpr
    rcases (show T^[i] z = 1 ∨ T^[i] z = 2 by omega) with f|f
    · exact ⟨0,f⟩
    rw [f];exact ⟨1,rfl⟩
  rw [← Function.iterate_add_apply]
  exact e.le.trans (Nat.find_min' v (show R _ from ⟨j+i,rfl⟩))

lemma plisse_odd (g : 2 < m) (l : ∀ i, m ≤ T^[i] m) : Odd m := by
  by_contra v
  have a := paduasoy_even (Nat.not_odd_iff_even.mp v)
  have b : m ≤ T m := l 1
  omega

end CollatzConjecture.Ceiling.FirstPassageStrip

namespace CollatzConjecture.Ceiling.FirstPassageStrip
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen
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


def PlisseTo (m t : ℕ) :=
  ∃ x, (∃ i : ℕ, T^[i] m = x) ∧ T^[t] x = m ∧ DamassePass t x

lemma plisse_to (u : 2 < m) (g : DamasseLoop m) : ∃ t, PlisseTo m t := by
  obtain ⟨k,p⟩ := g
  have v := damasse_lap (by omega : 0 < m) p
  obtain ⟨n,h⟩ := damasse_expand (by positivity) v m
  refine ⟨(k+1)*n,m,⟨0,rfl⟩,p.mul_const n,?_⟩
  rw [DamassePass,damasse_laps p,pow_mul,pow_mul]
  exact h.trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))

lemma plisse_shorter (e : T^[t+1] x = m) (a : T^[i] m = x)
    (g : ¬PlisseTo m t) : ¬DamassePass t (T x) := by
  intro p
  refine g ⟨T x,⟨i+1,by rw [Function.iterate_succ_apply',a]⟩,?_,p⟩
  rwa [Function.iterate_succ_apply] at e

/-- Among all passing paths on this lap which end at its least
site, choose one of shortest length. It passes for the first time
there and its start is forced by the length and odd count. -/
theorem plisse_backward (u : 2 < m) (g : DamasseLoop m) (l : ∀ i, m ≤ T^[i] m) :
    ∃ t j x, 0 < t ∧ m ≤ x ∧ Odd x ∧ (∃ i, T^[i] m = x) ∧
      T^[t] x = m ∧ shortcutOddCount t x = j+1 ∧ PlisseStrip t j x ∧
      DamasseFirst t x := by
  have b := plisse_to u g
  have v := Nat.find_spec b
  have k : ∀ s < Nat.find b, ¬PlisseTo m s := fun _ h => Nat.find_min b h
  generalize Nat.find b = t at v k
  obtain ⟨x,⟨i,f⟩,e,q⟩ := v
  have a : m ≤ x := (l i).trans_eq f
  cases t with
  | zero =>
    have := damasse_zero.mp q
    omega
  | succ t =>
    obtain ⟨o,j,r,s⟩ := plisse_strip q (plisse_shorter e f (k t (by omega)))
    refine ⟨t+1,j,x,by omega,a,o,⟨i,f⟩,e,r,s,q,?_⟩
    intro w h d
    have z := plisse_prefix (by omega : 0 < x) s r (e.le.trans a) h.le d
    have y : m ≤ T^[w] x := by
      rw [← f,← Function.iterate_add_apply]
      exact l _
    exact k w h ⟨x,⟨i,f⟩,le_antisymm (z.trans e.le) y,d⟩

end CollatzConjecture.Ceiling.FirstPassageStrip

namespace CollatzConjecture.Ceiling.FirstPassageStrip
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen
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


/-- Only one integer can be tested at each pair of indices.
Include the running-minimum and parity filters, all finite. -/
def PlisseTest : Prop :=
  ∀ t j : ℕ, let x := plisseOrigin t j
    0 < t → 2 < x → Odd x → shortcutOddCount t x = j+1 → PlisseStrip t j x →
    DamasseFirst t x → (∀ i ≤ t, T^[t] x ≤ T^[i] x) → Even (T^[t] x)

theorem plisse_filter (h : DamasseBit) : PlisseTest := by
  intro t j x _ l _ _ _ a _
  exact h x t (by omega) a

/-- Sufficient for the cycle goal with no height, cost or
reciprocal-sum hypothesis. -/
theorem plisse_cycles (h : PlisseTest) : NoNontrivialCycle := by
  by_contra v
  obtain ⟨m,u,g,l⟩ := plisse_minimum v
  obtain ⟨t,j,x,d,a,o,⟨k,w⟩,e,r,s,q⟩ := plisse_backward u g l
  have b := h t j
  dsimp only at b
  rw [plisse_unique s] at b
  have f : ∀ i ≤ t, T^[t] x ≤ T^[i] x := by
    intro i _
    rw [e,← w,← Function.iterate_add_apply]
    exact l _
  have z := b d (by omega) o r s q f
  rw [e] at z
  exact Nat.not_odd_iff_even.mpr z (plisse_odd u l)

theorem plisse_all_bits (h : DamasseBit) : NoNontrivialCycle :=
  plisse_cycles (plisse_filter h)

theorem plisse_exact (r : DamasseReciprocal) : PlisseTest ↔ NoNontrivialCycle :=
  ⟨plisse_cycles,fun h => plisse_filter ((damasse_open_steps r).1.mpr h)⟩

end CollatzConjecture.Ceiling.FirstPassageStrip

namespace CollatzConjecture.Ceiling.FirstPassageStrip
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen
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


/-- The arithmetic prediction after t shortcut steps. -/
noncomputable def plisseHeight (t x : ℕ) :=
  ((3:ℝ)^shortcutOddCount t x * x) / 2^t

lemma plisse_edge (x : ℕ) :
    factor x * (2*(T x:ℝ)) = 3^(shortcutOddCount 1 x)*(x:ℝ) := by
  rcases Nat.even_or_odd x with e|o
  · have g : 2 * (T x:ℝ) = x := by exact_mod_cast paduasoy_even e
    rw [factor,ite_eq_right (Nat.not_odd_iff_even.mpr e),g]
    simp [shortcutOddCount,e]
  have g : 2*(T x:ℝ) = 3*x+1 := by exact_mod_cast T_odd o
  rw [factor,ite_eq_left o,g,div_mul_cancel₀ _ (by positivity)]
  simp [shortcutOddCount,Nat.not_even_iff_odd.mpr o]

lemma plisse_kept (t x : ℕ) :
    kept x * (2^t*(T^[t] x:ℝ)) =
    (3^shortcutOddCount t x*(x:ℝ))*kept (T^[t] x) := by
  induction t generalizing x with
  | zero => simp [shortcutOddCount,mul_comm]
  | succ t ih =>
    rw [kept_step,pow_succ' (2:ℝ),Function.iterate_succ_apply,
      show shortcutOddCount (t+1) x = shortcutOddCount 1 x + shortcutOddCount t (T x) from by
        simpa [add_comm t 1] using damasse_add 1 t x,pow_add]
    calc
      _ = factor x * 2 * (kept (T x) * (2^t * (T^[t] (T x):ℝ))) := by ring
      _ = 3^shortcutOddCount t (T x) * (factor x*(2*(T x:ℝ))) * kept (T^[t] (T x)) := by
        rw [ih]
        ring
      _ = _ := by rw [plisse_edge];ring

lemma plisse_lower (t x : ℕ) :
    kept x * (T^[t] x:ℝ) ≤ plisseHeight t x := by
  rw [plisseHeight,le_div_iff₀ (by positivity),mul_assoc,mul_comm _ (2^t),plisse_kept]
  exact mul_le_of_le_one_right (by positivity) (kept_range _).2

end CollatzConjecture.Ceiling.FirstPassageStrip

namespace CollatzConjecture.Ceiling.FirstPassageStrip
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen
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


lemma plisse_pass (t x : ℕ) :
    DamassePass t x ↔ plisseHeight t x ≤ 2 := by
  rw [plisseHeight,div_le_iff₀ (by positivity),mul_comm 2]
  unfold DamassePass
  norm_cast

theorem plisse_grows (a : ¬Bounded x) :
    Tendsto (fun t => plisseHeight t x) atTop atTop := by
  have g : Tendsto (fun t => T^[t] x) atTop atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact (fjord_injective a).tendsto_cofinite
  have h : Tendsto (fun t => (T^[t] x:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp g
  exact tendsto_atTop_mono (fun t => plisse_lower t x) (h.const_mul_atTop (kept_pos a))

lemma plisse_suffix (p : DamassePass t (T^[i] x)) : DamassePass (i+t) x := by
  have e := Nat.mul_le_mul_left (3^shortcutOddCount t (T^[i] x)) (damasse_lower i x)
  rw [DamassePass,damasse_add,pow_add,pow_add,mul_comm (3^shortcutOddCount i x),
    mul_assoc,mul_assoc]
  rw [mul_left_comm _ (2^_)] at e
  exact e.trans (Nat.mul_le_mul_left _ p)

/-- Even without a numerical product bound, a single escaping
path forces every sufficiently late restart to fail forever. -/
theorem plisse_restart (a : ¬Bounded x) :
    ∀ᶠ i in atTop, ∀ t, ¬DamassePass t (T^[i] x) := by
  obtain ⟨N,g⟩ := eventually_atTop.mp ((plisse_grows a).eventually_gt_atTop 2)
  filter_upwards [eventually_ge_atTop N] with i l
  exact fun t q => (g (i+t) (by omega)).not_ge ((plisse_pass _ _).mp (plisse_suffix q))

theorem plisse_divergence : DamasseStop ↔ NoDivergentOrbit := by
  constructor
  · intro h x l
    change Bounded x
    by_contra v
    obtain ⟨i,u⟩ := (plisse_restart v).exists
    have d := lt_of_not_ge (mt damasse_zero.mpr (u 0))
    obtain ⟨t,q⟩ := h _ d.le
    exact u t q.1
  intro h x l
  exact damasse_hit (by omega) (h x (by omega))

end CollatzConjecture.Ceiling.FirstPassageStrip

namespace CollatzConjecture.Ceiling.FirstPassageStrip
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen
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


/-- The two remaining tests imply the community conjecture
without DamasseReciprocal. The strip input is required only on
the explicit origins and running minima in PlisseTest. -/
theorem plisse_collatz (s : DamasseStop) (b : PlisseTest) :
    ∀ x : ℕ, 0 < x → ReachesOne x :=
  collatz_of_open_steps (plisse_cycles b) (plisse_divergence.mp s)

theorem plisse_steps (s : DamasseStop) (b : DamasseBit) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  ⟨plisse_all_bits b,plisse_divergence.mp s⟩

/-- Only the reverse implication about the finite strip test
uses the paper calculation. -/
theorem plisse_both (r : DamasseReciprocal) :
    (DamasseStop ∧ PlisseTest) ↔ (NoNontrivialCycle ∧ NoDivergentOrbit) :=
  ⟨fun p => ⟨plisse_cycles p.2,plisse_divergence.mp p.1⟩,
    fun p => ⟨plisse_divergence.mpr p.2,(plisse_exact r).mpr p.1⟩⟩

end CollatzConjecture.Ceiling.FirstPassageStrip
