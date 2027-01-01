import Collatz.Community.Ledger.ShiftedParityCover
import Collatz.Community.Ledger.FirstPassageStrip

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
# Foreign cycles and the two signed-score criteria in the shifted array

The cycle part of n-cc9414d448 and a link back to the signed
agreement problem. Uses Alfred Rossi's observation about a suitable
terminal phase. In this proof, the minimum of a foreign lap and its
successor are both odd. Their common terminal after two steps supplies
the phase. The backwards choice works for every fixed terminal on a lap.

* maline_witness. A foreign lap forces a narrow-strip hit after
  n+32 shortcut steps, at an odd positive origin B=floor(2^n/3^j).
* maline_certify. Any match of the odd count at positive B with
  two final odd inputs puts the terminal on a foreign cycle.
* maline_exact and maline_narrow. Both the unrestricted and the
  narrower tests are equivalent to NoNontrivialCycle.
* maline_sign and maline_cover_sign. The full signed-score
  smallness criterion is exactly coverage plus exclusion, and
  the boundedness version is coverage alone. maline_gap and
  maline_missing give explicit positive signed lower bounds
  from either kind of obstruction.

These are unconditional equivalences. The two global tests remain open.
-/

namespace CollatzConjecture.Ceiling.ShiftedParityCycles
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip ShiftedParityCover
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


/-- The two last departures at a chosen phase on a foreign lap.
Starting at its minimum gives such a phase without a ratio bound. -/
lemma maline_minimum (u : 2 < m) (l : ∀ i, m ≤ T^[i] m) :
    Odd m ∧ Odd (T m) := by
  have a := plisse_odd u l
  refine ⟨a,?_⟩
  by_contra v
  have g := paduasoy_even (Nat.not_odd_iff_even.mp v)
  have f := paduasoy_odd (Nat.not_even_iff_odd.mpr a)
  have r : m ≤ T (T m) := l 2
  omega

lemma maline_cancel (a : Function.IsPeriodicPt T (k+1) x)
    (b : Function.IsPeriodicPt T (k+1) y) (e : T^[i] x = T^[i] y) :
    x = y := by
  have g := congrArg (T^[k*i]) e
  have p : T^[(k+1)*i] x = x := a.mul_const i
  have q : T^[(k+1)*i] y = y := b.mul_const i
  rwa [← Function.iterate_add_apply,← Function.iterate_add_apply,← Nat.succ_mul,p,q] at g

def MalinePair (n x : ℕ) :=
  Odd (T^[n+30] x) ∧ Odd (T^[n+31] x)

lemma maline_pair (g : DamasseLoop m) (l : Odd m ∧ Odd (T m))
    (p : T^[i] (T^[2] m) = x) (q : T^[n+32] x = T^[2] m) :
    MalinePair n x := by
  obtain ⟨k,a⟩ := g
  have b := ((a.apply_iterate 2).apply_iterate i).apply_iterate (n+30)
  rw [p] at b
  rw [show n+32 = 2+(n+30) by omega, Function.iterate_add_apply] at q
  have r := maline_cancel b a q
  unfold MalinePair
  rw [Function.iterate_succ_apply' T (n+30),r]
  exact l

end CollatzConjecture.Ceiling.ShiftedParityCycles

namespace CollatzConjecture.Ceiling.ShiftedParityCycles
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip ShiftedParityCover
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


/-- Backwards crossing at any fixed phase on the lap. -/
def MalineTo (y t : ℕ) :=
  ∃ x, (∃ i : ℕ, T^[i] y = x) ∧ T^[t] x = y ∧ TambourPass t x

lemma maline_to (l : 0 < y) (g : DamasseLoop y) : ∃ t, MalineTo y t := by
  obtain ⟨k,p⟩ := g
  have v := damasse_lap l p
  obtain ⟨n,h⟩ := damasse_expand (by positivity) v (y*2^32)
  refine ⟨(k+1)*n,y,⟨0,rfl⟩,p.mul_const n,?_⟩
  rwa [TambourPass,damasse_laps p,pow_mul,pow_mul,mul_assoc]

def MalineStrip (n j x : ℕ) :=
  3^(j+1)*x ≤ 2^n ∧ 2^n < 3^j*(3*x+1)

lemma maline_unique (g : MalineStrip n j x) :
    tambourBox n (j+1) = x := by
  obtain ⟨a,b⟩ := g
  apply Nat.div_eq_of_lt_le
  · rw [mul_comm]
    exact a
  rw [mul_comm,pow_succ 3,mul_assoc]
  exact b.trans_le (Nat.mul_le_mul_left _ (by omega))

lemma maline_strip (p : TambourPass (n+32) x) (q : ¬TambourPass (n+31) (T x)) :
    Odd x ∧ ∃ j, shortcutOddCount (n+32) x = j+1 ∧ MalineStrip n j x := by
  have a : shortcutOddCount (n+32) x =
      (if Even x then 0 else 1) + shortcutOddCount (n+31) (T x) := by
    rw [show n+32=1+(n+31) by omega,damasse_add]
    simp [shortcutOddCount]
  rw [TambourPass,a,pow_add 2,Nat.mul_le_mul_right_iff (by positivity)] at p
  have v : 2^n < 3^shortcutOddCount (n+31) (T x)*(2*T x) := by
    have e : 2^(n+31) < 3^shortcutOddCount (n+31) (T x)*(T x)*2^32 := lt_of_not_ge q
    apply Nat.lt_of_mul_lt_mul_right (a:=2^32)
    rw [← pow_add,show n+32=n+31+1 by omega,pow_succ]
    have w := Nat.mul_lt_mul_of_pos_right e (by decide : 0 < 2)
    exact w.trans_eq (by ring)
  by_cases e : Even x
  · rw [ite_eq_left e,zero_add] at p
    rw [paduasoy_even e] at v
    exact (p.not_gt v).elim
  rw [ite_eq_right e,add_comm 1] at p
  rw [paduasoy_odd e] at v
  refine ⟨Nat.not_even_iff_odd.mp e,shortcutOddCount (n+31) (T x),?_,p,v⟩
  rw [a,ite_eq_right e,add_comm]

end CollatzConjecture.Ceiling.ShiftedParityCycles

namespace CollatzConjecture.Ceiling.ShiftedParityCycles
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip ShiftedParityCover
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


theorem maline_backward (l : 0 < y) (g : DamasseLoop y) :
    ∃ n j x, 0 < x ∧ Odd x ∧ (∃ i : ℕ, T^[i] y = x) ∧ T^[n+32] x = y ∧
      shortcutOddCount (n+32) x = j+1 ∧ MalineStrip n j x := by
  have b := maline_to l g
  have v := Nat.find_spec b
  have k : ∀ s < Nat.find b, ¬MalineTo y s := fun _ h => Nat.find_min b h
  generalize Nat.find b = t at v k
  obtain ⟨x,⟨i,f⟩,e,q⟩ := v
  have a : 0 < x := (shortcutIterate_pos l i).trans_eq f
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (tambour_late a q)
  have w : ¬TambourPass (n+31) (T x) := by
    intro h
    refine k (n+31) (by omega) ⟨T x,⟨i+1,by rw [Function.iterate_succ_apply',f]⟩,?_,h⟩
    rwa [Function.iterate_succ_apply] at e
  obtain ⟨o,j,r,s⟩ := maline_strip q w
  exact ⟨n,j,x,a,o,⟨i,f⟩,e,r,s⟩

def MalineHit (n j : ℕ) :=
  let x := tambourBox n j
  0 < x ∧ shortcutOddCount (n+32) x = j ∧ MalinePair n x

def MalineNarrow (n j : ℕ) :=
  MalineHit n (j+1) ∧ Odd (tambourBox n (j+1)) ∧ MalineStrip n j (tambourBox n (j+1))

/-- The extra arithmetic conditions are needed only to make
the search smaller. No bound on reciprocal sums is used here. -/
theorem maline_witness (h : ¬NoNontrivialCycle) : ∃ n j, MalineNarrow n j := by
  obtain ⟨m,u,g,l⟩ := plisse_minimum h
  have a := maline_minimum u l
  have b : DamasseLoop (T^[2] m) := by
    obtain ⟨k,v⟩ := g
    exact ⟨k,v.apply_iterate 2⟩
  obtain ⟨n,j,x,p,o,⟨i,f⟩,e,r,s⟩ := maline_backward (shortcutIterate_pos (by omega) 2) b
  refine ⟨n,j,?_⟩
  unfold MalineNarrow MalineHit
  rw [maline_unique s]
  exact ⟨⟨p,r,maline_pair g a f e⟩,o,s⟩

end CollatzConjecture.Ceiling.ShiftedParityCycles

namespace CollatzConjecture.Ceiling.ShiftedParityCycles
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip ShiftedParityCover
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


lemma maline_large (a : MalinePair n x) : 2 < T^[n+32] x := by
  obtain ⟨p,q⟩ := a
  have b := paduasoy_odd (Nat.not_even_iff_odd.mpr p)
  have c := paduasoy_odd (Nat.not_even_iff_odd.mpr q)
  have u := p.pos
  have w := Nat.not_even_iff_odd.mpr q
  rw [Nat.even_iff,Function.iterate_succ_apply' T (n+30)] at w
  rw [Function.iterate_succ_apply' T (n+30)] at c
  rw [Function.iterate_succ_apply' T (n+31),Function.iterate_succ_apply' T (n+30)]
  omega

/-- An arithmetic hit already puts the terminal on a foreign
cycle. Only the two parity inputs on the final two steps are used. -/
theorem maline_certify (h : MalineHit n j) :
    DamasseLoop (T^[n+32] (tambourBox n j)) ∧ ¬ReachesOne (tambourBox n j) := by
  obtain ⟨p,e,a⟩ := h
  have g := tambour_periodic p ((tambour_box e).mpr le_rfl)
  exact ⟨g,fun w => (maline_large a).not_ge
    (damasse_home_small g ((shortcut_one _ (n+32)).mp w))⟩

lemma maline_good (b : NoNontrivialCycle) (l : 0 < x)
    (g : DamasseLoop (T^[t] x)) : ReachesOne x := by
  obtain ⟨k,w,e⟩ := damasse_cyclic g
  apply (shortcut_one _ t).mpr
  rcases b (T^[t] x) k (shortcutIterate_pos l t) w e with d|d|d
  · exact ⟨0,d⟩
  · rw [d];exact ⟨1,rfl⟩
  rw [d];exact ⟨2,rfl⟩

lemma maline_cycle (h : MalineHit n j) : ¬NoNontrivialCycle :=
  fun b => (maline_certify h).2 (maline_good b h.1 (maline_certify h).1)

theorem maline_exact : NoNontrivialCycle ↔ ∀ n j, ¬MalineHit n j := by
  refine ⟨fun h _ _ a => maline_cycle a h,fun a => ?_⟩
  by_contra v
  obtain ⟨n,j,b⟩ := maline_witness v
  exact a n (j+1) b.1

theorem maline_narrow : NoNontrivialCycle ↔ ∀ n j, ¬MalineNarrow n j := by
  refine ⟨fun h _ _ a => maline_cycle a.1 h,fun a => ?_⟩
  by_contra v
  obtain ⟨n,j,b⟩ := maline_witness v
  exact a n j b

end CollatzConjecture.Ceiling.ShiftedParityCycles

namespace CollatzConjecture.Ceiling.ShiftedParityCycles
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip ShiftedParityCover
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


/-- Both reductions from the same array of integer boxes. -/
theorem maline_full :
    (∀ x : ℕ, 0 < x → ReachesOne x) ↔
      (∀ x : ℕ, 0 < x → TambourCover x) ∧ (∀ n j, ¬MalineHit n j) := by
  constructor
  · intro h
    refine ⟨?_,fun n j e => (maline_certify e).2 (h _ e.1)⟩
    intro x l
    obtain ⟨H,f,_⟩ := (spandex_small.mp (spandex_complete.mpr h)) x l
    exact (tambour_cover l).mpr ⟨H,f⟩
  rintro ⟨v,u⟩
  exact collatz_of_open_steps (maline_exact.mpr u) (tambour_divergence.mp v)

theorem maline_sign :
    SpandexSmall true ↔
      (∀ x : ℕ, 0 < x → TambourCover x) ∧ (∀ n j, ¬MalineHit n j) :=
  spandex_complete.trans maline_full

theorem maline_cover_sign : SpandexSmall false ↔ ∀ x : ℕ, 0 < x → TambourCover x :=
  spandex_bounded.trans tambour_divergence.symm

/-- A single hit forces an explicit positive lower bound for
the signed score at every sufficiently large ordinary ceiling. -/
theorem maline_gap (h : MalineHit n j) (a : 9232 ≤ H)
    (b : 600*(tambourBox n j)^4 ≤ H) :
    1/(9*(tambourBox n j:ℝ)^2) ≤ spandexRaw true H :=
  spandex_witness a h.1 b (fun v => (maline_certify h).2 (v.2 rfl))

/-- The escape alternative contributes to both scores. -/
theorem maline_missing (full : Bool) (l : 0 < x) (q : ¬TambourCover x)
    (a : 9232 ≤ H) (b : 600*x^4 ≤ H) :
    1/(9*(x:ℝ)^2) ≤ spandexRaw full H :=
  spandex_witness a l b (fun v => q ((tambour_cover l).mpr ⟨H,v.1⟩))

end CollatzConjecture.Ceiling.ShiftedParityCycles
