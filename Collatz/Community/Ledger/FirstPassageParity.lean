import Collatz.Community.Ledger.TerminalParityCertificates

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
# A first passage and the next bit

The deduction in n-10c96616e8 from the finite-segment bound, building
on Alfred Rossi's two-bit test in the general thread, message
526c8f00e9e44208b461a7a865dd7858. The reciprocal estimate is an
EXPLICIT HYPOTHESIS here. The numerical mesh is not checked in Lean.

* DamassePass t x means 3^(shortcutOddCount t x) * x <= 2^t * 2.
  DamasseFirst includes failure at every earlier date.
* damasse_bound_pass, damasse_hit. Every bounded positive orbit has
  a first crossing. Neither direction of the open problem is assumed.
* damasse_cap. The paper's upper bound 207/100 on odd reciprocal sums
  over distinct departures before 1 implies the factor-two estimate.
  The latter is the weaker input used in the other implications.
* damasse_periodic. Any successful test implies shortcut periodicity
  at that date. damasse_five applies the five-log special case.
* damasse_home and damasse_foreign. For x >= 2 the bit at the first
  passage is even exactly in the home basin and the value there is 2.
  An odd bit gives a periodic vertex outside the basin.
* damasse_open_steps. Stopping at every start and evenness whenever
  the test first succeeds correspond to the two community goals.
  Both remain open.

Uses the Paduasoy finite product from TerminalParityCertificates
and the bounded-orbit lemmas of CommonRayCoefficient.
-/

namespace CollatzConjecture.Ceiling.FirstPassageParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates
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


/-- The arithmetic test does not use a logarithm or the value of
the terminal. Its second argument is the starting integer. -/
def DamassePass (t x : ℕ) := 3^shortcutOddCount t x * x ≤ 2^t * 2

def DamasseFirst (t x : ℕ) :=
  DamassePass t x ∧ ∀ i < t, ¬DamassePass i x

def DamasseFresh (t x : ℕ) :=
  ∀ i < t, ∀ j < i, T^[j] x ≠ T^[i] x

/-- Explicit hypothesis of this file. The paper calculation in
n-10c96616e8 bounds the reciprocal sum by 2.07 < 3*log 2.
Here we isolate exactly the integer inequality needed. -/
def DamasseCap : Prop :=
  ∀ (t x : ℕ), 0 < x → (∀ i < t, T^[i] x ≠ 1) → DamasseFresh t x →
    2^t * T^[t] x < 2 * (3^shortcutOddCount t x * x)

lemma damasse_add (t j x : ℕ) : shortcutOddCount (t+j) x =
    shortcutOddCount t x + shortcutOddCount j (T^[t] x) :=
  shortcutOddCount_add t j x

lemma damasse_next (t x : ℕ) : shortcutOddCount (t+1) x =
    shortcutOddCount t x + if Even (T^[t] x) then 0 else 1 := by
  rw [damasse_add]
  simp [shortcutOddCount]

lemma damasse_lower (t x : ℕ) :
    3^shortcutOddCount t x*x ≤ 2^t * T^[t] x := by
  induction t with
  | zero => simp [shortcutOddCount]
  | succ t ih =>
    rw [damasse_next,Function.iterate_succ_apply',pow_succ,pow_add,mul_assoc (2^t)]
    split
    next h =>
      rw [paduasoy_even h,pow_zero,mul_one]
      exact ih
    next h =>
      rw [paduasoy_odd h,pow_one]
      nlinarith only [ih,Nat.zero_le (2^t)]

lemma damasse_small (h : T^[t] x ≤ 2) : DamassePass t x :=
  (damasse_lower t x).trans (Nat.mul_le_mul_left _ h)

lemma damasse_zero : DamassePass 0 x ↔ x ≤ 2 := by
  simp [DamassePass,shortcutOddCount]

end CollatzConjecture.Ceiling.FirstPassageParity

namespace CollatzConjecture.Ceiling.FirstPassageParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates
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


lemma damasse_multiple (h : 3 ∣ T^[t] x) : 2^t * T^[t] x = x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    have e : Even (T^[t] x) := by
      by_contra v
      have u := paduasoy_odd v
      omega
    rw [pow_succ,mul_assoc,paduasoy_even e]
    apply ih
    have := paduasoy_even e
    omega

lemma damasse_three (q : DamassePass t x) : T^[t] x ≠ 3 := by
  intro v
  have e := damasse_multiple (t:=t) (x:=x) (by rw [v])
  rw [v] at e
  have u : x ≤ 2^t * 2 :=
    (Nat.le_mul_of_pos_left x (by positivity : 0 < 3^shortcutOddCount t x)).trans q
  have : 0 < 2^t := by positivity
  omega

lemma damasse_fresh (cap : DamasseCap) (p : 0 < x)
    (u : ∀ i < t, T^[i] x ≠ 1) (v : DamasseFresh t x) (q : DamassePass t x) :
    T^[t] x ≤ 2 := by
  have r := cap _ _ p u v
  have e : 2^t * T^[t] x < 2^t * 4 := by
    unfold DamassePass at q
    omega
  have l := Nat.lt_of_mul_lt_mul_left e
  have := damasse_three q
  omega

lemma damasse_prior (u : DamasseFirst t x) (v : i < t) : 2 < T^[i] x :=
  lt_of_not_ge (fun h => u.2 i v (damasse_small h))

lemma damasse_even_before (u : DamasseFirst (t+1) x) :
    Even (T^[t] x) := by
  have v := u.1
  have a := u.2 t (by omega)
  by_contra h
  unfold DamassePass at v a
  rw [damasse_next,ite_eq_right h,pow_succ,pow_succ] at v
  rw [mul_right_comm _ 3 x] at v
  omega

end CollatzConjecture.Ceiling.FirstPassageParity

namespace CollatzConjecture.Ceiling.FirstPassageParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates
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


lemma damasse_advance (r : T^[i] x = T^[j] x) (q : j ≤ t) :
    T^[t-j+i] x = T^[t] x := by
  rw [Function.iterate_add_apply,r,← Function.iterate_add_apply,Nat.sub_add_cancel q]

/-- At the first passage the terminal successor has occurred on
the prefix whenever any two departures coincide. -/
lemma damasse_prior_next (r : ¬DamasseFresh t x) :
    ∃ i ≤ t, T^[i] x = T^[t+1] x := by
  unfold DamasseFresh at r
  push Not at r
  obtain ⟨j,l,i,b,e⟩ := r
  exact ⟨t+1-j+i,by omega,damasse_advance e (by omega)⟩

lemma damasse_last (r : ¬DamasseFresh t x) :
    ∃ i ≤ t, T^[i] x = T^[t+1] x ∧ DamasseFresh (t-i) (T^[i] x) := by
  let R := fun i : ℕ => T^[i] x = T^[t+1] x
  obtain ⟨m,l,e⟩ := damasse_prior_next r
  let a := Nat.findGreatest R t
  have g : a ≤ t := Nat.findGreatest_le _
  have f : R a := Nat.findGreatest_spec l (show R m from e)
  refine ⟨a,g,f,?_⟩
  intro i v j u h
  rw [← Function.iterate_add_apply,← Function.iterate_add_apply] at h
  apply Nat.findGreatest_is_greatest (P:=R) (n:=t)
    (k:=t+1-(i+a)+(j+a)) (show a < _ by omega) (by omega)
  exact damasse_advance h (by omega)

lemma damasse_drop (p : DamasseFirst t x) (l : i < t) :
    3^shortcutOddCount (t-i) (T^[i] x) < 2^(t-i) := by
  have h := p.1
  have a := lt_of_not_ge (p.2 i l)
  have e : shortcutOddCount t x =
      shortcutOddCount i x + shortcutOddCount (t-i) (T^[i] x) := by
    simpa only [Nat.add_sub_of_le l.le] using damasse_add i (t-i) x
  change 2^i*2 < 3^shortcutOddCount i x*x at a
  unfold DamassePass at h
  have r : 2^t = 2^(t-i)*2^i := by rw [← pow_add,Nat.sub_add_cancel l.le]
  rw [e,pow_add,mul_comm (3^shortcutOddCount i x),mul_assoc,r,mul_assoc] at h
  by_contra! q
  exact h.not_gt (Nat.mul_lt_mul_of_le_of_lt q a (by positivity))

end CollatzConjecture.Ceiling.FirstPassageParity

namespace CollatzConjecture.Ceiling.FirstPassageParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates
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


lemma damasse_high (u : 2 ≤ x) (q : DamasseFirst t x) : 1 < T^[t] x := by
  cases t with
  | zero => exact u
  | succ t =>
    have h := paduasoy_even (damasse_even_before q)
    have v := damasse_prior q (Nat.lt_succ_self _)
    rw [Function.iterate_succ_apply']
    omega

/-- On every final subsegment of a first crossing which still has
distinct departures, the terminal is less than twice the initial
site of that subsegment. -/
theorem damasse_tail (cap : DamasseCap) (p : DamasseFirst t x)
    (l : i < t) (v : DamasseFresh (t-i) (T^[i] x)) :
    T^[t] x < 2 * T^[i] x := by
  have g : 0 < T^[i] x := lt_trans (by decide : 0 < 2) (damasse_prior p l)
  have f : ∀ j < t-i, T^[j] (T^[i] x) ≠ 1 := by
    intro j h
    rw [← Function.iterate_add_apply]
    have := damasse_prior p (show j+i < t by omega)
    omega
  have z := cap _ _ g f v
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel l.le] at z
  have b := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (T^[i] x) (damasse_drop p l).le)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(t-i))
  rw [mul_left_comm _ 2]
  exact z.trans_le b

lemma damasse_repeat (cap : DamasseCap) (u : 2 ≤ x) (q : DamasseFirst t x)
    (r : ¬DamasseFresh t x) : Odd (T^[t] x) := by
  obtain ⟨i,l,e,f⟩ := damasse_last r
  by_contra v
  have h := paduasoy_even (Nat.not_odd_iff_even.mp v)
  rw [Function.iterate_succ_apply'] at e
  rw [← e] at h
  have a : i < t := by
    by_contra! p
    have := damasse_high u q
    rw [le_antisymm l p] at h
    omega
  exact (damasse_tail cap q a f).ne h.symm

theorem damasse_even (cap : DamasseCap) (u : 2 ≤ x) (q : DamasseFirst t x) :
    Even (T^[t] x) ↔ T^[t] x = 2 := by
  refine ⟨fun h => ?_,fun e => by rw [e];decide⟩
  have g : DamasseFresh t x := by
    by_contra v
    exact Nat.not_odd_iff_even.mpr h (damasse_repeat cap u q v)
  have l := damasse_high u q
  have z := damasse_fresh cap (by omega : 0 < x)
    (fun i a => by have := damasse_prior q a;omega) g q.1
  omega

end CollatzConjecture.Ceiling.FirstPassageParity

namespace CollatzConjecture.Ceiling.FirstPassageParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates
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


def DamasseLoop (y : ℕ) := ∃ k, Function.IsPeriodicPt T (k+1) y

lemma damasse_move (a : DamasseLoop (T^[i] x)) (l : i ≤ t) :
    DamasseLoop (T^[t] x) := by
  obtain ⟨k,p⟩ := a
  have g := p.apply_iterate (t-i)
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel l] at g
  exact ⟨k,g⟩

lemma damasse_home_loop (l : 0 < y) (a : y ≤ 2) : DamasseLoop y := by
  rcases (show y = 1 ∨ y = 2 by omega) with rfl|rfl <;> exact ⟨1,rfl⟩

theorem damasse_periodic (cap : DamasseCap) (u : 0 < x) (q : DamassePass t x) :
    DamasseLoop (T^[t] x) := by
  by_cases a : ∀ i < t, T^[i] x ≠ 1
  · by_cases r : DamasseFresh t x
    · exact damasse_home_loop (shortcutIterate_pos u t) (damasse_fresh cap u a r q)
    unfold DamasseFresh at r
    push Not at r
    obtain ⟨j,l,i,b,e⟩ := r
    exact damasse_move (fjord_loop b e) (by omega)
  push Not at a
  obtain ⟨i,l,e⟩ := a
  exact damasse_move (i:=i) (by rw [e];exact ⟨1,rfl⟩) l.le

lemma damasse_cyclic (q : DamasseLoop y) : Cyclic y := by
  obtain ⟨k,e⟩ := q
  obtain ⟨m,h,d⟩ := shortcut_ordinary (T^[k] y)
  obtain ⟨i,l⟩ := fjord_step y k
  refine ⟨m+i,by rcases h with rfl|⟨rfl,_⟩ <;> omega,?_⟩
  rw [Function.iterate_add_apply,l,d,← Function.iterate_succ_apply' T k]
  exact e

lemma damasse_home_small (a : DamasseLoop y) (h : ReachesOne y) : y ≤ 2 := by
  obtain ⟨i,e⟩ := (reachesOne_iff_shortcut y).mp h
  obtain ⟨k,q⟩ := a
  have p : T^[(k+1)*i] y = y := q.mul_const i
  rw [Nat.add_mul,one_mul,Function.iterate_add_apply,show T^[i] y = 1 from e] at p
  have f (m : ℕ) : T^[m] 1 = 1 ∨ T^[m] 1 = 2 := by
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with g|g <;> rw [g] <;> decide
  have := f (k*i)
  omega

end CollatzConjecture.Ceiling.FirstPassageParity

namespace CollatzConjecture.Ceiling.FirstPassageParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates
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


lemma damasse_lap (p : 0 < y) (q : Function.IsPeriodicPt T (k+1) y) :
    3^shortcutOddCount (k+1) y < 2^(k+1) := by
  have v := damasse_lower (k+1) y
  rw [show T^[k+1] y = y from q] at v
  refine lt_of_le_of_ne (Nat.le_of_mul_le_mul_right v p) (fun e => ?_)
  have h : Even (2^(k+1) : ℕ) := Nat.even_pow.mpr ⟨by decide,by omega⟩
  rw [← e] at h
  exact Nat.not_odd_iff_even.mpr h ((show Odd (3:ℕ) by decide).pow)

lemma damasse_laps (q : Function.IsPeriodicPt T (k+1) y) (m : ℕ) :
    shortcutOddCount ((k+1)*m) y = shortcutOddCount (k+1) y * m := by
  induction m with
  | zero => simp [shortcutOddCount]
  | succ m ih =>
    rw [Nat.mul_succ,damasse_add,show T^[(k+1)*m] y = y from q.mul_const m,ih,Nat.mul_succ]

lemma damasse_expand (l : 0 < a) (v : a < b) (x : ℕ) :
    ∃ k : ℕ, a^k*x ≤ b^k := by
  have z : 1 < (b:ℝ) / a := by
    rw [one_lt_div (by positivity)]
    exact_mod_cast v
  obtain ⟨k,e⟩ := ((tendsto_pow_atTop_atTop_of_one_lt z).eventually
    (eventually_ge_atTop (x:ℝ))).exists
  rw [div_pow,le_div_iff₀ (by positivity),mul_comm] at e
  exact ⟨k,by exact_mod_cast e⟩

/-- This direction requires no bound on reciprocal sums. -/
theorem damasse_bound_pass (p : 0 < x) (h : Bounded x) :
    ∃ t, DamassePass t x := by
  obtain ⟨i,k,q⟩ := fjord_periodic h
  have e := damasse_lap (show 0 < T^[i] x from shortcutIterate_pos p i) q
  obtain ⟨m,r⟩ := damasse_expand (by positivity) e (3^shortcutOddCount i x*x)
  refine ⟨i+(k+1)*m,?_⟩
  rw [DamassePass,damasse_add,damasse_laps q,pow_add,pow_mul,pow_add,pow_mul,
    mul_comm (3^shortcutOddCount i x),mul_assoc]
  exact r.trans ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^i)).trans
    (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)))

end CollatzConjecture.Ceiling.FirstPassageParity

namespace CollatzConjecture.Ceiling.FirstPassageParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates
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


lemma damasse_hit (l : 0 < x) (g : Bounded x) :
    ∃ t, DamasseFirst t x := by
  have v := damasse_bound_pass l g
  exact ⟨Nat.find v,Nat.find_spec v,fun _ => Nat.find_min v⟩

theorem damasse_bounded (cap : DamasseCap) (l : 0 < x) :
    Bounded x ↔ ∃ t, DamasseFirst t x := by
  refine ⟨damasse_hit l,?_⟩
  rintro ⟨t,q⟩
  obtain ⟨_,u⟩ := damasse_periodic cap l q.1
  exact (fjord_bound (fjord_step ..)).mpr (fjord_recur u)

theorem damasse_escape (cap : DamasseCap) (l : 0 < x) :
    ¬Bounded x ↔ ∀ t, ¬DamassePass t x := by
  refine ⟨fun g t q => ?_, fun h v => ?_⟩
  · obtain ⟨_,u⟩ := damasse_periodic cap l q
    exact g ((fjord_bound (fjord_step ..)).mpr (fjord_recur u))
  obtain ⟨t,q⟩ := damasse_bound_pass l v
  exact h t q

/-- At the first passage the single next bit is zero exactly
on the home basin. Its date there is the first arrival at 2. -/
theorem damasse_home (cap : DamasseCap) (u : 2 ≤ x) (q : DamasseFirst t x) :
    ReachesOne x ↔ Even (T^[t] x) := by
  rw [damasse_even cap u q]
  constructor
  · intro h
    have e : ReachesOne (T^[t] x) := (shortcut_one x t).mp h
    have g := damasse_home_small (damasse_periodic cap (by omega) q.1) e
    have := damasse_high u q
    omega
  intro e
  apply (shortcut_one x t).mpr
  rw [e]
  exact ⟨1,rfl⟩

theorem damasse_foreign (cap : DamasseCap) (u : 2 ≤ x) (q : DamasseFirst t x)
    (b : Odd (T^[t] x)) :
    Cyclic (T^[t] x) ∧ ¬ReachesOne x :=
  ⟨damasse_cyclic (damasse_periodic cap (by omega) q.1),
    fun e => Nat.not_even_iff_odd.mpr b ((damasse_home cap u q).mp e)⟩

end CollatzConjecture.Ceiling.FirstPassageParity

namespace CollatzConjecture.Ceiling.FirstPassageParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates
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


def DamasseStop : Prop := ∀ x : ℕ, 2 ≤ x → ∃ t, DamasseFirst t x

def DamasseBit : Prop :=
  ∀ x t : ℕ, 2 ≤ x → DamasseFirst t x → Even (T^[t] x)

theorem damasse_divergence (cap : DamasseCap) :
    DamasseStop ↔ NoDivergentOrbit := by
  constructor
  · intro h x l
    by_cases v : 2 ≤ x
    · exact (damasse_bounded cap l).mpr (h x v)
    rw [show x = 1 by omega]
    exact (show Cyclic 1 from ⟨3,by decide,by decide⟩).bounded
  intro h x l
  exact damasse_hit (by omega) (h x (by omega))

theorem damasse_cycles (cap : DamasseCap) :
    DamasseBit ↔ NoNontrivialCycle := by
  constructor
  · intro h x k l v e
    by_cases u : 2 ≤ x
    · have r : Cyclic x := ⟨k,v,e⟩
      obtain ⟨t,p⟩ := damasse_hit l r.bounded
      obtain ⟨i,a⟩ := (damasse_home cap u p).mpr (h x t u p)
      have g : Function.IsPeriodicPt collatzStep k x := e
      have z : collatzStep^[k*i] x = x := g.mul_const i
      rw [show k*i = (k-1)*i+i by rw [← Nat.succ_mul,show (k-1).succ=k by omega],
        Function.iterate_add_apply,a] at z
      rw [← z]
      exact iterate_one_mem _
    exact Or.inl (by omega)
  intro h x t u p
  apply (damasse_home cap u p).mp
  obtain ⟨k,v,g⟩ := damasse_cyclic (damasse_periodic cap (by omega) p.1)
  apply (shortcut_one x t).mpr
  rcases h (T^[t] x) k (shortcutIterate_pos (by omega) t) v g with e|e|e
  · exact ⟨0,e⟩
  · rw [e];exact ⟨1,rfl⟩
  rw [e]
  exact ⟨2,rfl⟩

end CollatzConjecture.Ceiling.FirstPassageParity

namespace CollatzConjecture.Ceiling.FirstPassageParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates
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


/-- The arithmetic input. Quantify over subsets to use the
community's finite-set product identity directly. -/
def DamasseReciprocal : Prop :=
  ∀ (t x : ℕ), 0 < x → (∀ i < t, T^[i] x ≠ 1) → DamasseFresh t x →
    ∀ A : Finset ℕ, (∀ z ∈ A, Odd z ∧ ∃ i < t, T^[i] x = z) →
      (∑ z ∈ A, 1/(z:ℝ)) ≤ 207/100

lemma damasse_product (S : Finset ℕ) (l : ∀ z ∈ S, 0 < z) :
    (∏ z ∈ S, paduasoyF z) ≤ Real.exp ((∑ z ∈ S, 1/(z:ℝ))/3)^6 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have g : 0 < (a:ℝ) := by exact_mod_cast l a (mem_insert_self ..)
    have z : ((3*(a:ℝ)+1)/(3*a)) ≤ Real.exp (1/(a:ℝ)/3) := by
      convert Real.add_one_le_exp (1/(a:ℝ)/3) using 1
      field_simp
      ring
    rw [sum_insert ha,prod_insert ha,add_div,Real.exp_add,mul_pow,paduasoyF]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) z _)
      (ih (fun x e => l x (mem_insert_of_mem e))) (by
        apply prod_nonneg
        intro z _
        unfold paduasoyF
        positivity) (by positivity)

theorem damasse_cap (r : DamasseReciprocal) : DamasseCap := by
  intro t x l a v
  obtain ⟨S,_,u,e⟩ := paduasoy_path
    (x:=x) (t:=t) (fun i _ => shortcutIterate_pos l i) v
  have b := damasse_product S (fun z h => (u z h).1.pos)
  have f : Real.exp ((∑ z ∈ S, 1/(z:ℝ))/3) < 2 := by
    have q : (∑ z ∈ S, 1/(z:ℝ))/3 < Real.log 2 := by
      linarith only [Real.log_two_gt_d9,r t x l a v S u]
    exact (Real.exp_lt_exp.mpr q).trans_eq (Real.exp_log (by norm_num))
  have p := b.trans_lt (pow_lt_pow_left₀ f (Real.exp_pos _).le (by decide : 6 ≠ 0))
  have c := mul_lt_mul_of_pos_left p (by positivity : 0 < ((3:ℝ)^shortcutOddCount t x*x)^6)
  rw [← e,← mul_pow,pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 6 ≠ 0),
    mul_comm _ (2:ℝ)] at c
  exact_mod_cast c

end CollatzConjecture.Ceiling.FirstPassageParity

namespace CollatzConjecture.Ceiling.FirstPassageParity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates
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


/-- The arithmetic criterion for a *single* successful home event
does not require assuming that the test terminates. -/
theorem damasse_home_witness (cap : DamasseCap) (u : 2 ≤ x) :
    ReachesOne x ↔ ∃ t, DamasseFirst t x ∧ Even (T^[t] x) := by
  constructor
  · intro a
    have g : Bounded x := (fjord_bound (show reachesTarget 1 x from a)).mpr
      (show Cyclic 1 from ⟨3,by decide,by decide⟩).bounded
    obtain ⟨t,q⟩ := damasse_hit (by omega) g
    exact ⟨t,q,(damasse_home cap u q).mp a⟩
  rintro ⟨t,q,k⟩
  exact (damasse_home cap u q).mpr k

theorem damasse_open_steps (r : DamasseReciprocal) :
    (DamasseBit ↔ NoNontrivialCycle) ∧ (DamasseStop ↔ NoDivergentOrbit) :=
  ⟨damasse_cycles (damasse_cap r),damasse_divergence (damasse_cap r)⟩

theorem damasse_five (r : DamasseReciprocal) (l : 0 < x)
    (u : x < 2^(k+1)) (h : 3^shortcutOddCount (5*k) x ≤ 2^(4*k)) :
    DamasseLoop (T^[5*k] x) := by
  apply damasse_periodic (damasse_cap r) l
  unfold DamassePass
  refine (Nat.mul_le_mul h u.le).trans ?_
  rw [← pow_add,show 4*k+(k+1)=5*k+1 by omega,pow_succ]

end CollatzConjecture.Ceiling.FirstPassageParity
