import Collatz.Community.Ledger.HardStopAlignment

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
First terminals on the original callers 2v+1 and 12v+7.

This connects Anton's twice-bit evaluator (n-7a7c00f836) to the
first hard labels and synchronous clock comparison in
FirstHardTail and HardStopAlignment.

A terminal has no strict drop through twice its bit length.
Jumping to the first drop whenever that test fails skips no terminal.
The first terminal exists, is odd on a positive path, and is no
larger than the first hard value. The latter fact transfers the
power-20 tail and reciprocal summability.

Theorem warp_raw_rate bounds the number of v on
  2^(b+1) <= 3v+2 < 2^(b+2)
that fail warpRaw by O(2^b / sqrt(b+1)). On warpRaw the first
terminal dates are r+1, r+2 with equal terminal values, and the
odd counts at the COMMON date r+2 differ by exactly two.
An extra odd departure cancels the 1 versus 2 initial counts.

This is a frequency bound. The signed contribution of the
exceptional pairs to the mean is still needed.
-/

namespace CollatzConjecture.Ceiling.TerminalCallerAlignment
open Finset Filter Topology InvariantDensity TaoDensity HardStopAlignment FirstHardTail PairMergeRate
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

/-- Anton's original twice-bit-length strict-drop test. Allowing
the zeroth date has no effect. -/
def warpHorizon (x : ℕ) := 2*(Nat.log 2 x+1)
def warpTerminal (x : ℕ) := ∀ i ≤ warpHorizon x, x ≤ T^[i] x
def warpTermAt (x t : ℕ) :=
  warpTerminal (T^[t] x) ∧ ∀ i < t, ¬ warpTerminal (T^[i] x)

lemma warpHorizon_mono (p : x ≤ y) : warpHorizon x ≤ warpHorizon y := by
  have v := Nat.log_mono_right (b:=2) p
  unfold warpHorizon
  omega

lemma warpTerminal.hard (h : warpTerminal x) : warpHard x := by
  intro i e
  have p := Nat.le_log_of_pow_le (by decide : 1 < 2) e
  have q := h i (by unfold warpHorizon; omega)
  omega

lemma warpTerminal.odd (h : warpTerminal x) (p : 0 < x) : Odd x := by
  rcases Nat.even_or_odd x with g|g
  · have u := h 1 (by unfold warpHorizon; omega)
    obtain ⟨i,rfl⟩ := g
    rw [Function.iterate_one,← two_mul,T_even] at u
    omega
  · exact g

lemma warpTermAt.unique (h : warpTermAt x t) (k : warpTermAt x s) : t = s := by
  rcases lt_trichotomy t s with u|u|u
  · exact (k.2 _ u h.1).elim
  · exact u
  · exact (h.2 _ u k.1).elim

end CollatzConjecture.Ceiling.TerminalCallerAlignment

namespace CollatzConjecture.Ceiling.TerminalCallerAlignment
open Finset Filter Topology InvariantDensity TaoDensity HardStopAlignment FirstHardTail PairMergeRate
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

/-- A jump to the first strictly lower value has no hidden
terminal among the skipped dates. -/
lemma warp_no_skips (u : i ≤ warpHorizon x) (q : T^[i] x < x)
    (v : ∀ j < i, x ≤ T^[j] x) :
    ∀ j < i, ¬ warpTerminal (T^[j] x) := by
  intro j g a
  have b := v j g
  have d := warpHorizon_mono b
  have e := a (i-j) (by omega)
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel g.le] at e
  omega

lemma warpTermAt.extend (v : ∀ j < i, ¬warpTerminal (T^[j] x))
    (p : warpTermAt (T^[i] x) t) : warpTermAt x (t+i) := by
  refine ⟨by rw [Function.iterate_add_apply]; exact p.1,?_⟩
  intro j g
  by_cases a : j < i
  · exact v j a
  have e := p.2 (j-i) (by omega)
  rwa [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)] at e

lemma warp_jump (a : ¬warpTerminal x) :
    ∃ i ≤ warpHorizon x, T^[i] x < x ∧ ∀ j < i, ¬warpTerminal (T^[j] x) := by
  unfold warpTerminal at a
  push Not at a
  obtain ⟨t,u,v⟩ := a
  have b : ∃ i : ℕ, T^[i] x < x := ⟨t,v⟩
  have c := (Nat.find_min' b v).trans u
  exact ⟨Nat.find b,c,Nat.find_spec b,warp_no_skips c (Nat.find_spec b)
    (fun _ z => le_of_not_gt (Nat.find_min b z))⟩

end CollatzConjecture.Ceiling.TerminalCallerAlignment

namespace CollatzConjecture.Ceiling.TerminalCallerAlignment
open Finset Filter Topology InvariantDensity TaoDensity HardStopAlignment FirstHardTail PairMergeRate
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

/-- No Diophantine input for existence or the endpoint comparison. -/
theorem warp_terminal_exists (x : ℕ) :
    ∃ t ≤ x * warpHorizon x, warpTermAt x t ∧ T^[t] x ≤ x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h : warpTerminal x
    · exact ⟨0,Nat.zero_le _,⟨h,by simp⟩,le_rfl⟩
    obtain ⟨i,u,q,v⟩ := warp_jump h
    obtain ⟨t,a,b,d⟩ := ih _ q
    refine ⟨t+i,?_,warpTermAt.extend v b,?_⟩
    · have r := Nat.mul_le_mul_right (warpHorizon x) q
      rw [Nat.succ_mul] at r
      exact (Nat.add_le_add (a.trans (Nat.mul_le_mul_left _
        (warpHorizon_mono q.le))) u).trans r
    · rw [Function.iterate_add_apply]
      exact d.trans q.le

lemma warpTermAt.le (h : warpTermAt x t) : T^[t] x ≤ x := by
  obtain ⟨i,_,v,w⟩ := warp_terminal_exists x
  rwa [h.unique v]

theorem warp_restart (a : warpFirst x t) (b : warpTermAt (T^[t] x) s) :
    warpTermAt x (s+t) ∧ T^[s+t] x ≤ T^[t] x := by
  have v : ∀ i < t, ¬ warpTerminal (T^[i] x) := fun i u e => a.2 i u e.hard
  exact ⟨warpTermAt.extend v b, by rw [Function.iterate_add_apply]; exact b.le⟩

lemma warp_terminal_le (a : warpFirst x t) (b : warpTermAt x s) :
    t ≤ s ∧ T^[s] x ≤ T^[t] x := by
  obtain ⟨i,_,v,_⟩ := warp_terminal_exists (T^[t] x)
  obtain ⟨p,q⟩ := warp_restart a v
  rw [b.unique p]
  exact ⟨by omega,q⟩

end CollatzConjecture.Ceiling.TerminalCallerAlignment

namespace CollatzConjecture.Ceiling.TerminalCallerAlignment
open Finset Filter Topology InvariantDensity TaoDensity HardStopAlignment FirstHardTail PairMergeRate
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

def warpHighTerm (x : ℕ) :=
  0 < x ∧ ∃ t, warpTermAt x t ∧ (Nat.log 2 x+1)^20 ≤ T^[t] x

theorem warp_terminal_tail :
    ∃ B : ℝ, 0 < B ∧ ∀ (k N : ℕ) (S : Finset ℕ), S ⊆ Icc 1 N →
      (∀ x ∈ S, ∃ t, warpTermAt x t ∧ warpBlock k ≤ T^[t] x) →
      (S.card:ℝ) ≤ B*N*warpRate^k := by
  obtain ⟨B,h,b⟩ := warp_hard_tail
  refine ⟨B,h,?_⟩
  intro k N S u v
  apply b k N S u
  intro x e
  obtain ⟨s,w,p⟩ := v x e
  obtain ⟨t,_,a⟩ := warp_first_exists (Nat.lt_two_pow_self (n:=x))
  exact ⟨t,a,p.trans (warp_terminal_le a w).2⟩

theorem warp_terminal_summable :
    Summable (fun x : ℕ => if warpHighTerm x then 1/(x:ℝ) else 0) := by
  apply Summable.of_nonneg_of_le _ _ warp_high_summable
  · intro x
    exact ite_nonneg (by positivity) le_rfl
  intro x
  by_cases e : warpHighTerm x
  · obtain ⟨s,w,p⟩ := e.2
    obtain ⟨t,_,a⟩ := warp_first_exists (Nat.lt_two_pow_self (n:=x))
    have h : warpHigh x := ⟨e.1,t,a,p.trans (warp_terminal_le a w).2⟩
    rw [ite_eq_left e,ite_eq_left h]
  · rw [ite_eq_right e]
    exact ite_nonneg (by positivity) le_rfl

end CollatzConjecture.Ceiling.TerminalCallerAlignment

namespace CollatzConjecture.Ceiling.TerminalCallerAlignment
open Finset Filter Topology InvariantDensity TaoDensity HardStopAlignment FirstHardTail PairMergeRate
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

lemma warp_left_seed (v : ℕ) :
    T^[1] (2*v+1) = 3*v+2 ∧ shortcutOddCount 1 (2*v+1) = 1 := by
  have g : Odd (2*v+1) := ⟨v,rfl⟩
  have h := T_odd g
  rw [Function.iterate_one,shortcutOddCount_succ_last]
  simp only [Function.iterate_zero_apply,shortcutOddCount]
  omega

lemma warp_right_seed (v : ℕ) :
    T^[2] (12*v+7) = 9*(3*v+2)-1 ∧ shortcutOddCount 2 (12*v+7) = 2 := by
  have g : Odd (12*v+7) := ⟨6*v+3,by ring⟩
  have h : Odd (18*v+11) := ⟨9*v+5,by ring⟩
  have a := T_odd g
  have b := T_odd h
  have e : T (12*v+7) = 18*v+11 := by omega
  rw [Function.iterate_succ_apply,Function.iterate_one,e,
    shortcutOddCount_succ_last,shortcutOddCount_succ_last]
  simp only [Function.iterate_zero_apply,Function.iterate_one,shortcutOddCount]
  change _ ∧ 0+(12*v+7)%2+T (12*v+7)%2=2
  omega

lemma warp_T_pos (a : 0 < x) (t : ℕ) : 0 < T^[t] x := by
  induction t with
  | zero => exact a
  | succ t ih =>
    rw [Function.iterate_succ_apply',T]
    split
    · rename_i h
      obtain ⟨i,u⟩ := h
      omega
    · omega

def warpNoSkip (v : ℕ) :=
  (∀ i < 1, ¬ warpTerminal (T^[i] (2*v+1))) ∧
  (∀ i < 2, ¬ warpTerminal (T^[i] (12*v+7)))

end CollatzConjecture.Ceiling.TerminalCallerAlignment

namespace CollatzConjecture.Ceiling.TerminalCallerAlignment
open Finset Filter Topology InvariantDensity TaoDensity HardStopAlignment FirstHardTail PairMergeRate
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

lemma warpMatchedLater (a : T^[t] x = T^[t] y)
    (b : shortcutOddCount t x = shortcutOddCount t y + d) (i : ℕ) :
    T^[i+t] x = T^[i+t] y ∧
    shortcutOddCount (i+t) x = shortcutOddCount (i+t) y + d := by
  rw [Function.iterate_add_apply,Function.iterate_add_apply,a,Nat.add_comm i t,
    shortcutOddCount_add,shortcutOddCount_add,b]
  change _ ∧ _ + shortcutOddCount i (T^[t] x) = _ + shortcutOddCount i (T^[t] y) + d
  rw [a]
  exact ⟨rfl,by omega⟩

/-- Agreement of the full first-hard triples persists to the
first twice-bit terminals of the advanced arms. -/
theorem warp_term_triple (h : warpFirst x t) (k : warpFirst y s)
    (a : warpTriple d x t y s) :
    ∃ r, warpTermAt x r ∧ warpTermAt y r ∧ warpTriple d x r y r := by
  rcases a with ⟨e,rfl,b⟩
  obtain ⟨i,_,u,_⟩ := warp_terminal_exists (T^[t] x)
  have w : warpTermAt (T^[t] y) i := e ▸ u
  obtain ⟨g,f⟩ := warpMatchedLater e b i
  exact ⟨i+t,(warp_restart h u).1,(warp_restart k w).1,g,rfl,f⟩

lemma warp_caller_count (v n : ℕ) :
    shortcutOddCount (n+1) (2*v+1) = 1+shortcutOddCount n (3*v+2) ∧
    shortcutOddCount (n+2) (12*v+7) = 2+shortcutOddCount n (9*(3*v+2)-1) := by
  obtain ⟨p,q⟩ := warp_left_seed v
  obtain ⟨u,w⟩ := warp_right_seed v
  rw [Nat.add_comm n 1,Nat.add_comm n 2,shortcutOddCount_add,shortcutOddCount_add,
    q,w]
  change 1 + shortcutOddCount n (T^[1] (2*v+1)) = _ ∧
    2 + shortcutOddCount n (T^[2] (12*v+7)) = _
  rw [p,u]
  exact ⟨rfl,rfl⟩

end CollatzConjecture.Ceiling.TerminalCallerAlignment

namespace CollatzConjecture.Ceiling.TerminalCallerAlignment
open Finset Filter Topology InvariantDensity TaoDensity HardStopAlignment FirstHardTail PairMergeRate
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

/-- The extra odd departure cancels the 1 versus 2 initial counts.
At the common raw clock the difference is exactly two on a match. -/
theorem warp_raw_pair (g : warpNoSkip v)
    (h : warpFirst (3*v+2) t) (k : warpFirst (9*(3*v+2)-1) s)
    (a : warpTriple 2 (3*v+2) t (9*(3*v+2)-1) s) :
    ∃ r, warpTermAt (2*v+1) (r+1) ∧ warpTermAt (12*v+7) (r+2) ∧
      T^[r+1] (2*v+1) = T^[r+2] (12*v+7) ∧
      shortcutOddCount (r+2) (2*v+1) = shortcutOddCount (r+2) (12*v+7) + 2 := by
  obtain ⟨r,u,w,c,_,d⟩ := warp_term_triple h k a
  have p := (warp_left_seed v).1
  have q := (warp_right_seed v).1
  have m : warpTermAt (2*v+1) (r+1) :=
    warpTermAt.extend g.1 (by rwa [p])
  have n : warpTermAt (12*v+7) (r+2) :=
    warpTermAt.extend g.2 (by rwa [q])
  refine ⟨r,m,n,?_,?_⟩
  · rw [Function.iterate_add_apply,Function.iterate_add_apply,p,q,c]
  have z := Nat.odd_iff.mp (m.1.odd (warp_T_pos (by omega) _))
  obtain ⟨f,e⟩ := warp_caller_count v r
  rw [shortcutOddCount_succ_last (r+1) (2*v+1),f,d,e]
  change _ + T^[r+1] (2*v+1)%2 = _
  rw [z]
  omega

end CollatzConjecture.Ceiling.TerminalCallerAlignment

namespace CollatzConjecture.Ceiling.TerminalCallerAlignment
open Finset Filter Topology InvariantDensity TaoDensity HardStopAlignment FirstHardTail PairMergeRate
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

/-- Three possible skipped sites can be charged without multiplicity. -/
noncomputable def warpSkipped (v : ℕ) :=
  if warpTerminal (2*v+1) then 2*v+1 else
    if warpTerminal (12*v+7) then 12*v+7 else 18*v+11

lemma warp_skip_terminal (v : ℕ) (u : ¬warpNoSkip v) :
    warpTerminal (warpSkipped v) := by
  unfold warpSkipped
  split
  · assumption
  split
  · assumption
  rename_i a b
  by_contra z
  apply u
  constructor
  · intro i p
    have d : i = 0 := by omega
    rwa [d,Function.iterate_zero_apply]
  · intro i p
    rcases (by omega : i = 0 ∨ i = 1) with r|r
    · rwa [r,Function.iterate_zero_apply]
    have g := T_odd (show Odd (12*v+7) from ⟨6*v+3,by ring⟩)
    rw [r,Function.iterate_one,show T (12*v+7)=18*v+11 by omega]
    exact z

lemma warp_skip_inj (p : ∀ v ∈ S, 2^(b+1) ≤ 3*v+2 ∧ 3*v+2 < 2^(b+2)) :
    Set.InjOn warpSkipped (S:Set ℕ) := by
  intro i u j v
  obtain ⟨l,r⟩ := p i u
  obtain ⟨f,g⟩ := p j v
  rw [pow_succ 2 (b+1)] at r g
  unfold warpSkipped
  split_ifs <;> omega

end CollatzConjecture.Ceiling.TerminalCallerAlignment

namespace CollatzConjecture.Ceiling.TerminalCallerAlignment
open Finset Filter Topology InvariantDensity TaoDensity HardStopAlignment FirstHardTail PairMergeRate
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

lemma warp_skipped_range (p : ∀ v ∈ S, 2^(b+1) ≤ 3*v+2 ∧ 3*v+2 < 2^(b+2)) :
    S.image warpSkipped ⊆ Ico (2^b) (2^b*24) := by
  intro x w
  obtain ⟨v,u,rfl⟩ := mem_image.mp w
  obtain ⟨l,r⟩ := p _ u
  rw [pow_succ 2 (b+1)] at r
  rw [pow_succ] at l r
  apply mem_Ico.mpr
  unfold warpSkipped
  split_ifs <;> constructor <;> omega

lemma warp_skip_quick (q : ∀ v ∈ S, ¬ warpNoSkip v) (b : ℕ) :
    ∀ x ∈ S.image warpSkipped, warpQuick b x := by
  intro x w
  obtain ⟨v,u,rfl⟩ := mem_image.mp w
  exact ⟨0,Nat.zero_le _,(warp_skip_terminal v (q v u)).hard,by simp⟩

lemma warp_off_image (p : ∀ v ∈ S, 2^b ≤ 3*v+2 ∧ 3*v+2 < 2^(b+1))
    (q : ∀ v ∈ S, warpOff 2 (3*v+2) (9*(3*v+2)-1)) :
    S.card ≤ (warpOffSet b (range (2^b))).card := by
  let f := fun v : ℕ => 3*v+2-2^b
  have g : Set.InjOn f (S:Set ℕ) := by
    intro i u j v
    have := (p i u).1
    have := (p j v).1
    unfold f
    omega
  rw [← card_image_of_injOn g]
  apply card_le_card
  intro i h
  obtain ⟨v,u,rfl⟩ := mem_image.mp h
  obtain ⟨l,r⟩ := p v u
  rw [pow_succ] at r
  apply mem_filter.mpr
  unfold f
  rw [Nat.add_sub_of_le l]
  exact ⟨mem_range.mpr (by omega),q v u⟩

end CollatzConjecture.Ceiling.TerminalCallerAlignment

namespace CollatzConjecture.Ceiling.TerminalCallerAlignment
open Finset Filter Topology InvariantDensity TaoDensity HardStopAlignment FirstHardTail PairMergeRate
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

/- Skips satisfy a stronger exponential estimate directly from
warp_quick_rate. This version only pays for square-root scaling. -/
set_option maxRecDepth 4096 in
theorem warp_skipped_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ (b : ℕ) (S : Finset ℕ),
      (∀ v ∈ S, 2^(b+1) ≤ 3*v+2 ∧ 3*v+2 < 2^(b+2)) →
      (∀ v ∈ S, ¬ warpNoSkip v) →
      Real.sqrt ((b:ℝ)+1) * S.card ≤ B * (2:ℝ)^b := by
  obtain ⟨B,h,u⟩ := warp_quick_rate
  have y := sub_pos.mpr warpRate_small
  refine ⟨24*(10+B*(932*(1/(1-warpRate)))),by positivity,?_⟩
  intro b S p q
  let k := b / 932
  have a : 932*k ≤ b := by unfold k; omega
  have v := warp_sqrt_pay (b:=b) warpRate_pos.le warpRate_small
    (by unfold k; omega : b < 932*(k+1))
  have g : Real.sqrt ((b:ℝ)+1)*(9/10)^b ≤ 10 := by
    have z := Real.sq_sqrt (show 0 ≤ (b:ℝ)+1 by positivity)
    have e : Real.sqrt ((b:ℝ)+1) ≤ (b:ℝ)+1 := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) b]
    exact (mul_le_mul_of_nonneg_right e (by positivity)).trans
      ((warp_geom (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num) b).trans_eq (by norm_num))
  have w := u b k 24 (S.image warpSkipped) a (warp_skipped_range p) (warp_skip_quick q b)
  rw [card_image_of_injOn (warp_skip_inj p),Nat.cast_ofNat] at w
  refine (mul_le_mul_of_nonneg_left w (by positivity)).trans ?_
  calc
    _ = 24 * (Real.sqrt ((b:ℝ)+1)*(9/10)^b +
        B * (Real.sqrt ((b:ℝ)+1)*warpRate^k)) * (2:ℝ)^b := by ring
    _ ≤ _ := by gcongr

end CollatzConjecture.Ceiling.TerminalCallerAlignment

namespace CollatzConjecture.Ceiling.TerminalCallerAlignment
open Finset Filter Topology InvariantDensity TaoDensity HardStopAlignment FirstHardTail PairMergeRate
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

/-- Agreement at the original two stops, followed by one extra step
of the earlier arm for the count. -/
def warpRaw (v : ℕ) :=
  ∃ r, warpTermAt (2*v+1) (r+1) ∧ warpTermAt (12*v+7) (r+2) ∧
    T^[r+1] (2*v+1) = T^[r+2] (12*v+7) ∧
    shortcutOddCount (r+2) (2*v+1) = shortcutOddCount (r+2) (12*v+7) + 2

lemma warp_raw_off (h : warpNoSkip v) (q : ¬ warpRaw v) :
    warpOff 2 (3*v+2) (9*(3*v+2)-1) := by
  obtain ⟨t,_,a⟩ := warp_first_exists (Nat.lt_two_pow_self (n:=3*v+2))
  obtain ⟨s,_,e⟩ := warp_first_exists (Nat.lt_two_pow_self (n:=9*(3*v+2)-1))
  exact ⟨t,s,a,e,fun z => q (warp_raw_pair h a e z)⟩

/-- Only O(2^b / sqrt(b+1)) pairs on the entire octave can fail,
hence the same order of error on each fixed class of the index. -/
theorem warp_raw_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ (b : ℕ) (S : Finset ℕ),
      (∀ v ∈ S, 2^(b+1) ≤ 3*v+2 ∧ 3*v+2 < 2^(b+2)) →
      (∀ v ∈ S, ¬ warpRaw v) →
      Real.sqrt ((b:ℝ)+1) * S.card ≤ B * (2:ℝ)^b := by
  obtain ⟨B,h,u⟩ := warp_skipped_rate
  obtain ⟨C,c,d⟩ := warp_off_rate
  refine ⟨2*C+B,by positivity,?_⟩
  intro b S p q
  have a : (S.filter warpNoSkip).card ≤ (warpOffSet (b+1) (range (2^(b+1)))).card :=
    warp_off_image (fun _ z => p _ (mem_filter.mp z).1)
      (fun _ z => warp_raw_off (mem_filter.mp z).2 (q _ (mem_filter.mp z).1))
  have g : Real.sqrt ((b:ℝ)+1) * (S.filter warpNoSkip).card ≤ C * 2^(b+1) := by
    refine le_trans ?_ (d (b+1) _ (Finset.Subset.refl _))
    gcongr
    simp
  have f := u b (S.filter fun v => ¬warpNoSkip v)
    (fun _ z => p _ (mem_filter.mp z).1) (fun _ z => (mem_filter.mp z).2)
  rw [← card_filter_add_card_filter_not (s:=S) warpNoSkip,Nat.cast_add,mul_add]
  exact (add_le_add g f).trans_eq (by ring)

end CollatzConjecture.Ceiling.TerminalCallerAlignment
