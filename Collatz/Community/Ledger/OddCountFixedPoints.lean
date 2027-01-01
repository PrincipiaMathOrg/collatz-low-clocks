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
# The two guaranteed fixed-point families and a short test for cycles

Formalization of n-fbc99a5977 with a simpler maximum-phase
argument inspired by Alfred Rossi. The positive shortcut is T,
J is shortcutOddCount, and B = floor(2^(t+1)/3^j).

* balzarine_states. For every start x, the positive values of
  3^J (x+1) - 2^t T^[t] x are limited to 2^J and 2^(J-1).
  In the second case J is positive and J < t.
* balzarine_given. Put d = t-j+1, 1 <= j <= t. A fixed point
  J_t(B) = j ending at 2 occurs exactly if 3^j divides 2^d+1
  or 2^(d+1)+1. balzarine_small rules out a third possibility
  among all terminals at most 2.
* balzarine_cycles. Exhaustion by these families suffices for
  NoNontrivialCycle. balzarine_locus uses a maximal terminal
  to locate a witness in 4 <= j <= t <= 2*j, with nondecrease.
  Neither implication uses a numerical bound.
* balzarine_exact, balzarine_strip and balzarine_close. The
  converses for the pure count tests take DamasseCap as an
  explicit premise. The proof of the short interval uses the
  community theorem TaoDensity.order_two.

No claim of exclusion on the unbounded interval.
-/

namespace CollatzConjecture.Ceiling.OddCountFixedPoints
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip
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


/-- The nonpositive offset and the two possible positive offsets.
The last case remembers that an even step has occurred. -/
def BalzarineStates (t j x y : ℕ) :=
  3^j*(x+1) ≤ 2^t*y ∨
  3^j*(x+1) = 2^t*y + 2^j ∨
  ∃ k, j = k+1 ∧ k+1 < t ∧ 3^j*(x+1) = 2^t*y + 2^k

lemma balzarine_even (e : 2*z=y) (a : BalzarineStates t j x y) :
    BalzarineStates (t+1) j x z := by
  unfold BalzarineStates
  rw [pow_succ,mul_assoc,e]
  rcases a with h|h|⟨k,b,c,f⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr ⟨k,b,by omega,f⟩)

lemma balzarine_odd (e : 2*z=3*y+1) (l : j ≤ t) (a : BalzarineStates t j x y) :
    BalzarineStates (t+1) (j+1) x z := by
  have g : 2^(t+1)*z = 3*(2^t*y)+2^t := by
    rw [pow_succ,mul_assoc,e]
    ring
  unfold BalzarineStates
  rw [g,show 3^(j+1)*(x+1) = 3*(3^j*(x+1)) by ring]
  rcases a with h|h|⟨k,b,c,f⟩
  · exact Or.inl ((Nat.mul_le_mul_left 3 h).trans (Nat.le_add_right _ _))
  · by_cases s : t = j
    · subst t
      right
      left
      rw [pow_succ]
      omega
    by_cases v : t = j+1
    · subst t
      right
      right
      refine ⟨j,rfl,by omega,?_⟩
      rw [pow_succ] at h ⊢
      omega
    have r := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+2 ≤ t by omega)
    rw [pow_succ,pow_succ] at r
    exact Or.inl (by omega)
  have r := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+2 ≤ t by omega)
  rw [pow_succ,pow_succ] at r
  exact Or.inl (by omega)

theorem balzarine_states (t x : ℕ) :
    BalzarineStates t (shortcutOddCount t x) x (T^[t] x) := by
  induction t with
  | zero =>
    simp [BalzarineStates,shortcutOddCount]
  | succ t ih =>
    rw [damasse_next,Function.iterate_succ_apply']
    split
    next e =>
      rw [add_zero]
      exact balzarine_even (paduasoy_even e) ih
    next e =>
      exact balzarine_odd (paduasoy_odd e) (shortcutOddCount_le t x) ih

end CollatzConjecture.Ceiling.OddCountFixedPoints

namespace CollatzConjecture.Ceiling.OddCountFixedPoints
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip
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


/-- Odd counts at the fixed integer origins. -/
def balzarineB (t j : ℕ) := 2^(t+1) / 3^j

def BalzarineHit (t j : ℕ) :=
  shortcutOddCount t (balzarineB t j) = j

def BalzarineGiven (t j : ℕ) :=
  3^j ∣ 2^(t-j+1)+1 ∨ 3^j ∣ 2^(t-j+2)+1

lemma balzarine_deficit (l : j ≤ t)
    (a : 2^(t+1) < 3^j*(x+1)) (p : y ≤ 2) (s : BalzarineStates t j x y) :
    y = 2 ∧ ∃ k, (k = j ∨ j = k+1) ∧ 3^j*(x+1) = 2^(t+1)+2^k := by
  have b : 2^t*y ≤ 2^(t+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ p
  have z (k : ℕ) (u : k ≤ j) (e : 3^j*(x+1) = 2^t*y+2^k) : y = 2 := by
    by_contra v
    have d := Nat.mul_le_mul_left (2^t) (show y ≤ 1 by omega)
    have f := Nat.pow_le_pow_right (by decide : 0 < 2) (u.trans l)
    rw [pow_succ] at a
    omega
  rcases s with h|h|⟨k,c,_,h⟩
  · exact (a.not_ge (h.trans b)).elim
  · have g := z j le_rfl h
    exact ⟨g,j,Or.inl rfl,by rw [h,g,pow_succ]⟩
  have g := z k (by omega) h
  exact ⟨g,k,Or.inr c,by rw [h,g,pow_succ]⟩

lemma balzarine_div (a : k ≤ t) (e : 3^j*(x+1) = 2^(t+1)+2^k) :
    3^j ∣ 2^(t-k+1)+1 := by
  apply (Nat.Coprime.pow j k (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left
  rw [mul_add,mul_one,← pow_add,show k+(t-k+1)=t+1 by omega,← e]
  exact dvd_mul_right ..

theorem balzarine_small (h : BalzarineHit t j) (p : T^[t] (balzarineB t j) ≤ 2) :
    T^[t] (balzarineB t j) = 2 ∧ BalzarineGiven t j := by
  unfold BalzarineHit at h
  have l := shortcutOddCount_le t (balzarineB t j)
  have s := balzarine_states t (balzarineB t j)
  rw [h] at l s
  obtain ⟨b,k,e,g⟩ := balzarine_deficit l (Nat.lt_mul_div_succ _ (by positivity)) p s
  refine ⟨b,?_⟩
  rcases e with rfl|e
  · exact Or.inl (balzarine_div l g)
  right
  rw [show t-j+2 = t-k+1 by omega]
  exact balzarine_div (by omega) g

end CollatzConjecture.Ceiling.OddCountFixedPoints

namespace CollatzConjecture.Ceiling.OddCountFixedPoints
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip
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


lemma balzarine_ones (k : ℕ) {a x : ℕ} (e : x+1=2^k*a) :
    shortcutOddCount k x = k ∧ T^[k] x+1 = 3^k*a := by
  induction k generalizing x a with
  | zero => simp [shortcutOddCount] at e ⊢;exact e
  | succ k ih =>
    rw [pow_succ] at e
    have d : x+1 = 2*(2^k*a) := by rw [e];ring
    have h : ¬ Even x := by rw [Nat.even_iff];omega
    have p : T x+1 = 2^k*(3*a) := by
      have u := paduasoy_odd h
      rw [show 2^k*(3*a)=3*(2^k*a) by ring]
      omega
    obtain ⟨g,b⟩ := ih p
    rw [Function.iterate_succ_apply,show k+1=1+k by omega,damasse_add,Function.iterate_one,
      g,pow_add,pow_one,b]
    simp [shortcutOddCount,h]
    ring

lemma balzarine_zeros (k a : ℕ) :
    shortcutOddCount k (2^k*a) = 0 ∧ T^[k] (2^k*a) = a := by
  induction k with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    have h : Even (2^(k+1)*a) := by
      rw [pow_succ]
      exact ⟨2^k*a,by ring⟩
    have p : T (2^(k+1)*a) = 2^k*a := by
      apply Nat.mul_left_cancel (by decide : 0 < 2)
      rw [paduasoy_even h,pow_succ]
      ring
    rw [Function.iterate_succ_apply,add_comm k 1,damasse_add,Function.iterate_one]
    rw [add_comm 1 k,p]
    simp [shortcutOddCount,h,ih]

end CollatzConjecture.Ceiling.OddCountFixedPoints

namespace CollatzConjecture.Ceiling.OddCountFixedPoints
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip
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


lemma balzarine_floor (v : 0 < j) (b : k ≤ j) (c : k ≤ t)
    (e : 2^(t-k+1)+1 = 3^j * a) :
    balzarineB t j + 1 = 2^k*a := by
  have f : 3^j*(2^k*a) = 2^(t+1) + 2^k := by
    rw [mul_left_comm,← e,mul_add,mul_one,← pow_add,show k+(t-k+1)=t+1 by omega]
  have g : 2^k < 3^j :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) b).trans_lt
      (Nat.pow_lt_pow_left (by decide) (by omega))
  have p := Nat.mul_div_le (2^(t+1)) (3^j)
  have q := Nat.lt_mul_div_succ (2^(t+1)) (by positivity : 0 < 3^j)
  unfold balzarineB
  rw [mul_add,mul_one] at q
  have z : 2^k*a ≤ 2^(t+1) / 3^j+1 := by
    by_contra! h
    have d := Nat.mul_le_mul_left (3^j) (show 2^(t+1)/3^j+1+1 ≤ 2^k*a from h)
    rw [mul_add,mul_add,mul_one] at d
    omega
  have y : 2^(t+1) / 3^j < 2^k*a := by
    by_contra! h
    have d := Nat.mul_le_mul_left (3^j) h
    have r : 0 < 2^k := by positivity
    omega
  exact le_antisymm y z

lemma balzarine_first (v : 0 < j) (l : j ≤ t) (u : 3^j ∣ 2^(t-j+1)+1) :
    BalzarineHit t j ∧ T^[t] (balzarineB t j) = 2 := by
  obtain ⟨a,e⟩ := u
  obtain ⟨h,f⟩ := balzarine_ones j (balzarine_floor v le_rfl l e)
  rw [← e,pow_succ] at f
  have g : T^[j] (balzarineB t j) = 2^(t-j)*2 := by omega
  have p := damasse_add j (t-j) (balzarineB t j)
  rw [Nat.add_sub_of_le l,h,g,(balzarine_zeros ..).1,add_zero] at p
  refine ⟨p,?_⟩
  have w := (balzarine_zeros (t-j) 2).2
  rw [← g,← Function.iterate_add_apply,Nat.sub_add_cancel l] at w
  exact w

end CollatzConjecture.Ceiling.OddCountFixedPoints

namespace CollatzConjecture.Ceiling.OddCountFixedPoints
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip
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


lemma balzarine_two (e : 3*(y+1) = 2^(s+3)+1) :
    shortcutOddCount (s+2) y = 1 ∧ T^[s+2] y = 2 := by
  rw [pow_add] at e
  have a : Even y := by rw [Nat.even_iff];omega
  have b := paduasoy_even a
  have g : ¬ Even (T y) := by rw [Nat.even_iff];omega
  have u := paduasoy_odd g
  have f : T^[2] y = 2^s*2 := by change T (T y)=_;omega
  have h : shortcutOddCount 2 y = 1 := by
    simp [shortcutOddCount,a]
    exact Nat.not_even_iff_odd.mp g
  constructor
  · rw [add_comm,damasse_add,h,f,(balzarine_zeros ..).1]
  rw [Function.iterate_add_apply,f]
  exact (balzarine_zeros ..).2

lemma balzarine_second (v : 0 < j) (l : j ≤ t) (u : 3^j ∣ 2^(t-j+2)+1) :
    BalzarineHit t j ∧ T^[t] (balzarineB t j) = 2 := by
  obtain ⟨k,rfl⟩ : ∃ k, j=k+1 := ⟨j-1,by omega⟩
  have p : k+2 ≤ t := by
    by_contra! h
    rw [show t-(k+1)=0 by omega,pow_succ 3] at u
    have d : 3 ∣ 2^(0+2)+1 := dvd_trans (dvd_mul_left ..) u
    exact (by decide : ¬ (3:ℕ) ∣ 2^(0+2)+1) d
  obtain ⟨a,e⟩ := u
  rw [show t-(k+1)+2=t-k+1 by omega] at e
  obtain ⟨h,f⟩ := balzarine_ones k (balzarine_floor v (by omega) (by omega) e)
  have w : 3*(T^[k] (balzarineB t (k+1))+1) = 2^(t-k-2+3)+1 := by
    rw [f,show t-k-2+3=t-k+1 by omega,e,pow_succ]
    ring
  obtain ⟨c,d⟩ := balzarine_two w
  have q := damasse_add k (t-k-2+2) (balzarineB t (k+1))
  rw [show k+(t-k-2+2)=t by omega,h,c] at q
  rw [← Function.iterate_add_apply,show t-k-2+2+k=t by omega] at d
  exact ⟨q,d⟩

theorem balzarine_given (v : 0 < j) (l : j ≤ t) :
    BalzarineGiven t j ↔ BalzarineHit t j ∧ T^[t] (balzarineB t j) = 2 := by
  constructor
  · rintro (u|u)
    · exact balzarine_first v l u
    exact balzarine_second v l u
  exact fun h => (balzarine_small h.1 h.2.le).2

end CollatzConjecture.Ceiling.OddCountFixedPoints

namespace CollatzConjecture.Ceiling.OddCountFixedPoints
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip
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


def BalzarineOnly : Prop :=
  ∀ t j : ℕ, 0 < j → j ≤ t → BalzarineHit t j → BalzarineGiven t j

lemma balzarine_positive (l : 0 < j) (h : BalzarineHit t j) :
    0 < balzarineB t j := by
  have b (n : ℕ) : shortcutOddCount n 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [add_comm,damasse_add,Function.iterate_one,show T 0=0 by rfl,ih]
      rfl
  by_contra! p
  unfold BalzarineHit at h
  rw [Nat.eq_zero_of_le_zero p,b] at h
  omega

lemma balzarine_pass (h : BalzarineHit t j) :
    DamassePass t (balzarineB t j) := by
  unfold BalzarineHit at h
  rw [DamassePass,h,← pow_succ]
  exact Nat.mul_div_le ..

/-- Excluding any further fixed point suffices for the cycle
problem. This implication uses no numerical hypothesis. -/
theorem balzarine_cycles (h : BalzarineOnly) : NoNontrivialCycle := by
  by_contra v
  obtain ⟨m,u,g,l⟩ := plisse_minimum v
  obtain ⟨t,j,x,_,_,_,_,e,r,s,_⟩ := plisse_backward u g l
  have a : balzarineB t (j+1) = x := plisse_unique s
  have d : BalzarineHit t (j+1) := by rw [BalzarineHit,a,r]
  have z : j+1 ≤ t := r.symm.le.trans (shortcutOddCount_le t x)
  have f := ((balzarine_given (by omega) z).mp (h t (j+1) (by omega) z d)).2
  rw [a,e] at f
  omega

theorem balzarine_exact (c : DamasseCap) : BalzarineOnly ↔ NoNontrivialCycle := by
  refine ⟨balzarine_cycles,?_⟩
  intro b t j l _ h
  have p := balzarine_positive l h
  have g := damasse_periodic c p (balzarine_pass h)
  obtain ⟨k,v,e⟩ := damasse_cyclic g
  have w : ReachesOne (T^[t] (balzarineB t j)) := by
    rcases b (T^[t] (balzarineB t j)) k (shortcutIterate_pos p t) v e with f|f|f
    · exact ⟨0,f⟩
    · rw [f];exact ⟨1,rfl⟩
    rw [f];exact ⟨2,rfl⟩
  exact (balzarine_small h (damasse_home_small g w)).2

theorem balzarine_collatz (s : DamasseStop) (h : BalzarineOnly) :
    ∀ x : ℕ, 0 < x → ReachesOne x :=
  collatz_of_open_steps (balzarine_cycles h) (plisse_divergence.mp s)

end CollatzConjecture.Ceiling.OddCountFixedPoints

namespace CollatzConjecture.Ceiling.OddCountFixedPoints
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip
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


lemma balzarine_strip_large (w : PlisseStrip t j x)
    (h : shortcutOddCount t x = j+1) : 2 < T^[t] x := by
  by_contra! p
  have b := shortcutOddCount_le t x
  have a := balzarine_states t x
  rw [h] at b a
  obtain ⟨_,q⟩ := w
  have s : 2^(t+1) < 3^(j+1)*(x+1) := by
    refine q.trans_le ?_
    rw [pow_succ 3,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨_,k,f,e⟩ := balzarine_deficit b s p a
  have g : 2^k ≤ 3^j*2 := by
    have r := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ j+1 by omega)
    rw [pow_succ] at r
    exact r.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) j))
  rw [pow_succ 3] at e
  nlinarith only [e,q,g]

/-- The arithmetic strip alone detects all foreign cycles. -/
theorem balzarine_strip (c : DamasseCap) :
    NoNontrivialCycle ↔ ∀ t j : ℕ, PlisseStrip t j (plisseOrigin t j) →
      shortcutOddCount t (plisseOrigin t j) ≠ j+1 := by
  constructor
  · intro l t j a e
    have v := shortcutOddCount_le t (plisseOrigin t j)
    rw [e] at v
    have z := ((balzarine_given (by omega) v).mp
      ((balzarine_exact c).mpr l t (j+1) (by omega) v e)).2
    exact (balzarine_strip_large a e).ne z.symm
  intro b
  by_contra v
  obtain ⟨m,u,g,l⟩ := plisse_minimum v
  obtain ⟨t,j,x,_,_,_,_,_,r,s,_⟩ := plisse_backward u g l
  have e := b t j
  rw [plisse_unique s] at e
  exact e s r

end CollatzConjecture.Ceiling.OddCountFixedPoints

namespace CollatzConjecture.Ceiling.OddCountFixedPoints
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip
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


lemma balzarine_order (p : 0 < d) (q : 3^(k+1) ∣ 2^d+1) :
    3^k ≤ d := by
  have e : 2^(d+d)-1 = (2^d+1)*(2^d-1) := by
    have u : 1 ≤ 2^d := Nat.one_le_two_pow
    rw [pow_add]
    apply Nat.sub_eq_of_eq_add
    rw [Nat.mul_sub,Nat.mul_one]
    have w : 2^d+1 ≤ (2^d+1)*2^d := Nat.le_mul_of_pos_right _ u
    rw [add_mul,one_mul] at w ⊢
    omega
  have a := TaoDensity.order_two (l:=k) (show 0 < d+d by omega)
    (show 3^(k+1) ∣ 2^(d+d)-1 by rw [e];exact dvd_mul_of_dvd_left q _)
  omega

lemma balzarine_late (v : 0 < j) (h : BalzarineGiven t j) :
    3^(j-1) ≤ t-j+2 := by
  obtain ⟨k,rfl⟩ : ∃ k, j=k+1 := ⟨j-1,by omega⟩
  rw [Nat.add_sub_cancel]
  rcases h with a|a
  · exact (balzarine_order (by omega) a).trans (by omega)
  exact balzarine_order (by omega) a

lemma balzarine_fast (v : 4 ≤ j) : 3*j+2 < 3^(j-1) := by
  induction j,v using Nat.le_induction with
  | base => decide
  | succ j h ih =>
    rw [show j+1-1=j-1+1 by omega,pow_succ]
    omega

theorem balzarine_central (c : DamasseCap) (b : NoNontrivialCycle)
    (v : 4 ≤ j) (l : j ≤ t) (u : t ≤ 4*j) :
    ¬BalzarineHit t j := by
  intro h
  have w := balzarine_late (by omega) ((balzarine_exact c).mpr b t j (by omega) l h)
  have f := balzarine_fast v
  omega

end CollatzConjecture.Ceiling.OddCountFixedPoints

namespace CollatzConjecture.Ceiling.OddCountFixedPoints
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip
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


lemma balzarine_maximum (v : ¬NoNontrivialCycle) :
    ∃ m y, 5 ≤ m ∧ m ≤ y ∧ DamasseLoop y ∧ ∀ i, m ≤ T^[i] y ∧ T^[i] y ≤ y := by
  obtain ⟨m,u,g,l⟩ := plisse_minimum v
  have b : 5 ≤ m := by
    by_contra! p
    have e : m=3 ∨ m=4 := by omega
    rcases e with rfl|rfl
    · exact (show ¬ 3 ≤ T^[4] 3 by decide) (l 4)
    exact (show ¬ 4 ≤ T^[1] 4 by decide) (l 1)
  obtain ⟨H,d⟩ := (damasse_cyclic g).bounded
  have h (i : ℕ) : T^[i] m ≤ H := by
    obtain ⟨k,e⟩ := fjord_step m i
    exact e.symm.le.trans (d k)
  let R (y : ℕ) := ∃ i : ℕ, T^[i] m = y
  obtain ⟨a,e⟩ := Nat.findGreatest_spec (P:=R) (h 0) ⟨0,rfl⟩
  obtain ⟨k,w⟩ := g
  refine ⟨m,T^[a] m,b,l a,⟨k,w.apply_iterate a⟩,?_⟩
  intro i
  rw [← Function.iterate_add_apply]
  exact ⟨l _,(Nat.le_findGreatest (P:=R) (h (i+a)) ⟨i+a,rfl⟩).trans_eq e.symm⟩

/-- At the maximum every suffix ends at a value at least its start.
A crude factor of four per odd step suffices. -/
lemma balzarine_four (l : 0 < x) (t : ℕ) :
    2^t*T^[t] x ≤ 4^shortcutOddCount t x*x := by
  induction t with
  | zero => simp [shortcutOddCount]
  | succ t ih =>
    rw [damasse_next,Function.iterate_succ_apply',pow_succ 2,mul_assoc,pow_add 4]
    split
    next h =>
      rw [paduasoy_even h,pow_zero,mul_one]
      exact ih
    next h =>
      rw [paduasoy_odd h,pow_one]
      have r : 3*T^[t] x+1 ≤ 4*T^[t] x := by have : 0 < T^[t] x := shortcutIterate_pos l t;omega
      exact (Nat.mul_le_mul_left _ r).trans (by linarith only [ih])

end CollatzConjecture.Ceiling.OddCountFixedPoints

namespace CollatzConjecture.Ceiling.OddCountFixedPoints
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip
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


lemma balzarine_top_count (a : 5 ≤ x) (g : x ≤ T^[t] x)
    (h : shortcutOddCount t x = j) (p : DamassePass t x) :
    4 ≤ j ∧ j ≤ t ∧ t ≤ 2*j := by
  have b := shortcutOddCount_le t x
  have c := balzarine_four (by omega : 0 < x) t
  unfold DamassePass at p
  rw [h] at b c p
  have f : 2^t ≤ 4^j := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ g).trans c) (by omega : 0 < x)
  have w : 2^t ≤ 2^(2*j) := by rw [pow_mul];exact f
  have z : 3^j*5 ≤ 4^j*2 := (Nat.mul_le_mul_left _ a).trans
    (p.trans (Nat.mul_le_mul_right _ f))
  refine ⟨?_,b,le_of_not_gt (fun e => w.not_gt (Nat.pow_lt_pow_of_lt (by decide) e))⟩
  by_contra! r
  interval_cases j <;> norm_num at z

/-- At the maximum a foreign lap supplies an actual fixed point
in a small-index region with no home solution. No cost bound. -/
theorem balzarine_locus (v : ¬NoNontrivialCycle) :
    ∃ t j, 4 ≤ j ∧ j ≤ t ∧ t ≤ 2*j ∧ BalzarineHit t j ∧
      5 ≤ balzarineB t j ∧ balzarineB t j ≤ T^[t] (balzarineB t j) ∧
      DamasseLoop (balzarineB t j) := by
  obtain ⟨m,y,l,b,g,q⟩ := balzarine_maximum v
  have u := plisse_to (by omega : 2 < y) g
  have a := Nat.find_spec u
  have z : ∀ s < Nat.find u, ¬PlisseTo y s := fun _ h => Nat.find_min u h
  generalize Nat.find u = t at a z
  obtain ⟨x,⟨i,f⟩,e,p⟩ := a
  have w : 5 ≤ x := l.trans ((q i).1.trans_eq f)
  have d : x ≤ T^[t] x := by rw [e,← f];exact (q i).2
  cases t with
  | zero => have := damasse_zero.mp p;omega
  | succ t =>
    obtain ⟨_,j,r,s⟩ := plisse_strip p (plisse_shorter e f (z t (by omega)))
    obtain ⟨l₁,l₂,l₃⟩ := balzarine_top_count w d r p
    have o : balzarineB (t+1) (j+1) = x := plisse_unique s
    refine ⟨t+1,j+1,l₁,l₂,l₃,?_⟩
    rw [BalzarineHit,o]
    obtain ⟨k,h⟩ := g
    exact ⟨r,w,d,k,by rw [← f];exact h.apply_iterate i⟩

theorem balzarine_close (c : DamasseCap) :
    NoNontrivialCycle ↔ ∀ t j, 4 ≤ j → j ≤ t → t ≤ 2*j → ¬BalzarineHit t j := by
  refine ⟨fun b _ _ h l v => balzarine_central c b h l (by omega),fun h => ?_⟩
  by_contra v
  obtain ⟨t,j,a,b,d,e,_⟩ := balzarine_locus v
  exact h t j a b d e

end CollatzConjecture.Ceiling.OddCountFixedPoints
