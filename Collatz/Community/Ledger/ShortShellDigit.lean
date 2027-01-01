import Collatz.Community.Ledger.DistinctPathBudget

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
# A single ternary digit separates two consecutive dates on a short interval

For n-479f737154, n-5e34e40157, the all-date discussion with Matthew
Hart and the elapsed-age observation of Alfred Rossi. The input is
warpp_ratio on high segments of distinct shortcut departures.

For N <= x <= 9N/8 and dates r,r+1 keep r fixed in both tests.
Read endpoint z and age a since the chosen cut. Test z>2 and leading
ternary digit one of 4*2^r*z/(2^a*N), with a nonnegative digit exponent.

* shell_on and shell_off prove exact answers one and zero on high
  segments. shell_meet_low forces a low visit at an offset meeting.
* shellCut includes the step returning to the first repeated vertex.
  shell_stopped_high proves the pointwise stopped difference is 1 on
  every high prefix and shell_stopped_home makes it 0 at home.
* shell_delay and shell_window use a common finite low-range deadline
  L as parameter. Over any interval of reading dates the difference
  from the waiting indicator sums to at most 2(L+1) per start.

The law of first visits, total variation and recovery of the pair
energies are separate arguments. Neither open Collatz step is assumed.
-/

namespace CollatzConjecture.Ceiling.ShortShellDigit
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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


/-- A start in the short interval with distinct high departures up
to the observed (possibly repeated) endpoint. -/
def shellValid (N x t : ℕ) : Prop :=
  N ≤ x ∧ 8*x ≤ 9*N ∧ (∀ i ≤ t, 2^33 ≤ T^[i] x) ∧
    Set.InjOn (fun i => T^[i] x) (↑(range t) : Set ℕ)

/-- Endpoint z, observed a steps after stopping, with the original
sampling date r kept fixed. Positive powers suffice on high segments. -/
def shellDigit (N r : ℕ) (u : ℕ × ℕ) : Prop :=
  2 < u.1 ∧ ∃ j : ℕ, (2^u.2*N)*3^j ≤ 4*(2^r*u.1) ∧ 4*(2^r*u.1) < 2*((2^u.2*N)*3^j)

theorem shell_scale (h : shellValid N x t) :
    3^warppOdds x t * N ≤ 2^t*T^[t] x ∧
      2*(2^t*T^[t] x) < 3*(3^warppOdds x t * N) := by
  obtain ⟨a,b,c,u⟩ := h
  obtain ⟨p,q⟩ := warpp_ratio c u
  have v := Nat.mul_le_mul_left (3^warppOdds x t) b
  exact ⟨(Nat.mul_le_mul_left _ a).trans p,by linarith only [v,q]⟩

end CollatzConjecture.Ceiling.ShortShellDigit

namespace CollatzConjecture.Ceiling.ShortShellDigit
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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


/-- The first date selects the next power of three exactly. -/
theorem shell_on (h : shellValid N x t) (v : r=t+a) :
    shellDigit N r (T^[t] x,a) := by
  obtain ⟨p,q⟩ := shell_scale h
  have b : 2 < T^[t] x := lt_of_lt_of_le (by decide : 2 < 2^33) (h.2.2.1 t le_rfl)
  refine ⟨b,warppOdds x t+1,?_⟩
  simp only [v,pow_add,pow_one]
  have s := Nat.mul_le_mul_left (2^a) p
  have u := Nat.mul_lt_mul_of_pos_left q (by positivity : 0 < 2^a)
  constructor <;> linarith only [s,u]

/-- At the next date the same test sees a leading two. -/
theorem shell_off (h : shellValid N x t) (v : r+1=t+a) :
    ¬ shellDigit N r (T^[t] x,a) := by
  obtain ⟨p,q⟩ := shell_scale h
  intro u
  obtain ⟨j,l,w⟩ := u.2
  change 2^a*N*3^j ≤ 4*(2^r*T^[t] x) at l
  change 4*(2^r*T^[t] x) < 2*(2^a*N*3^j) at w
  have z : 2^r*2 = 2^t*2^a := by rw [← pow_succ,v,pow_add]
  have e := congrArg (fun y : ℕ => y*T^[t] x) z
  by_cases y : j ≤ warppOdds x t
  · have m := Nat.mul_le_mul_left (2^a*N) (Nat.pow_le_pow_right (by decide : 0 < 3) y)
    have s := Nat.mul_le_mul_left (2^a) p
    linarith only [e,m,s,w]
  · have m := Nat.mul_le_mul_left (2^a*N)
      (Nat.pow_le_pow_right (by decide : 0 < 3) (show warppOdds x t+1 ≤ j by omega))
    rw [pow_succ] at m
    have s := Nat.mul_lt_mul_of_pos_left q (by positivity : 0 < 2^a)
    linarith only [e,m,s,l]

end CollatzConjecture.Ceiling.ShortShellDigit

namespace CollatzConjecture.Ceiling.ShortShellDigit
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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


/-- Distinct high prefixes from the short interval cannot agree with
one step of offset, including at a possible first repeat. -/
theorem shell_separate (h : shellValid N x t) (v : shellValid N y (t+1)) :
    T^[t] x ≠ T^[t+1] y := by
  intro u
  have b := shell_on (r:=t) (a:=0) h rfl
  rw [u] at b
  exact shell_off (r:=t) (a:=0) v rfl b

/-- An offset meeting forces a low visit when both sets of departures
are injective. No upper bound on the date or on the endpoints. -/
theorem shell_meet_low (p : N ≤ x) (q : 8*x ≤ 9*N)
    (u : N ≤ y) (v : 8*y ≤ 9*N)
    (a : Set.InjOn (fun i => T^[i] x) (↑(range t) : Set ℕ))
    (b : Set.InjOn (fun i => T^[i] y) (↑(range (t+1)) : Set ℕ))
    (e : T^[t] x = T^[t+1] y) :
    (∃ i ≤ t, T^[i] x < 2^33) ∨ ∃ i ≤ t+1, T^[i] y < 2^33 := by
  by_contra! h
  exact shell_separate (N:=N) ⟨p,q,h.1,a⟩ ⟨u,v,h.2,b⟩ e

/-- The raw endpoint supports on a whole set of distinct high paths
are disjoint at two consecutive dates. -/
theorem shell_disjoint (p : ∀ x ∈ S, shellValid N x t)
    (q : ∀ y ∈ A, shellValid N y (t+1)) :
    Disjoint (S.image (fun x => T^[t] x)) (A.image (fun y => T^[t+1] y)) := by
  rw [disjoint_left]
  intro z a b
  obtain ⟨x,h,rfl⟩ := mem_image.mp a
  obtain ⟨y,u,v⟩ := mem_image.mp b
  exact shell_separate (p x h) (q y u) v.symm

end CollatzConjecture.Ceiling.ShortShellDigit

namespace CollatzConjecture.Ceiling.ShortShellDigit
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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


/-- Either endpoint observation, before collapsing the two home sites.
Its second component is the time left after the chosen cut. -/
def shellObservation (x s t : ℕ) := (T^[t] x,s-t)

noncomputable def shellFlag (N r : ℕ) (u : ℕ × ℕ) : ℝ :=
  if shellDigit N r u then 1 else 0

noncomputable def shellDifference (N r x t k : ℕ) :=
  shellFlag N r (shellObservation x r t) -
    shellFlag N r (shellObservation x (r+1) k)

theorem shell_unit (v : t ≤ r) (w : k ≤ r+1)
    (h : shellValid N x t) (u : shellValid N x k) :
    shellDifference N r x t k = 1 := by
  have p : shellDigit N r (shellObservation x r t) := shell_on (r:=r) (a:=r-t) h (by omega)
  have q : ¬shellDigit N r (shellObservation x (r+1) k) := shell_off (r:=r) (a:=r+1-k) u (by omega)
  simp only [shellDifference,shellFlag,ite_eq_left p,ite_eq_right q,sub_zero]

theorem shell_home (h : T^[t] x ≤ 2) (u : T^[k] x ≤ 2) :
    shellDifference N r x t k = 0 := by
  have p : ¬shellDigit N r (shellObservation x r t) := fun c => not_lt_of_ge h c.1
  have q : ¬shellDigit N r (shellObservation x (r+1) k) := fun c => not_lt_of_ge u c.1
  simp only [shellDifference,shellFlag,ite_eq_right p,ite_eq_right q,sub_self]

theorem shell_bounded (N r x t k : ℕ) : |shellDifference N r x t k| ≤ 1 := by
  unfold shellDifference shellFlag
  split_ifs <;> norm_num

lemma shell_exact_count (g f : ℕ → ℕ) (v : ∀ x ∈ S, g x ≤ r) (w : ∀ x ∈ S, f x ≤ r+1)
    (p : ∀ x ∈ S, shellValid N x (g x)) (q : ∀ x ∈ S, shellValid N x (f x)) :
    ∑ x ∈ S, shellDifference N r x (g x) (f x) = (#S:ℝ) := by
  rw [sum_congr rfl (fun x hx => shell_unit (v x hx) (w x hx) (p x hx) (q x hx))]
  simp

end CollatzConjecture.Ceiling.ShortShellDigit

namespace CollatzConjecture.Ceiling.ShortShellDigit
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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


/-- Distinct departing sites, with the endpoint deliberately excluded. -/
def shellFresh (x t : ℕ) :=
  Set.InjOn (fun i => T^[i] x) (↑(range t) : Set ℕ)

/-- Largest admissible cut. If it is earlier than the deadline, it
includes the step returning to the first repeated label. -/
noncomputable def shellCut (x s : ℕ) := Nat.findGreatest (shellFresh x) s

noncomputable def shellStopped (N r x : ℕ) :=
  shellDifference N r x (shellCut x r) (shellCut x (r+1))

noncomputable def shellRaw (N r x : ℕ) := shellDifference N r x r (r+1)

lemma shell_cut_le (x s : ℕ) : shellCut x s ≤ s :=
  Nat.findGreatest_le s

lemma shell_cut_fresh (x s : ℕ) : shellFresh x (shellCut x s) :=
  Nat.findGreatest_spec (Nat.zero_le s) (show shellFresh x 0 by simp [shellFresh])

lemma shell_cut_exact (h : shellFresh x s) : shellCut x s = s :=
  le_antisymm (shell_cut_le _ _) (Nat.le_findGreatest le_rfl h)

lemma shell_first_return (v : shellCut x s < s) :
    ∃ i < shellCut x s, T^[i] x = T^[shellCut x s] x := by
  by_contra! h
  have fail : ¬shellFresh x (shellCut x s+1) :=
    Nat.findGreatest_is_greatest (Nat.lt_succ_self _) v
  apply fail
  intro i hi j hj e
  have u := mem_range.mp hi
  have w := mem_range.mp hj
  change T^[i] x = T^[j] x at e
  by_cases a : i < shellCut x s
  · by_cases b : j < shellCut x s
    · exact shell_cut_fresh x s (mem_range.mpr a) (mem_range.mpr b) e
    · rw [show j = shellCut x s by omega] at e
      exact False.elim (h i a e)
  · by_cases b : j < shellCut x s
    · rw [show i = shellCut x s by omega] at e
      exact False.elim (h j b e.symm)
    · omega

end CollatzConjecture.Ceiling.ShortShellDigit

namespace CollatzConjecture.Ceiling.ShortShellDigit
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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


lemma shell_future (v : T^[i] x ≤ 2) (u : i ≤ j) : T^[j] x ≤ 2 := by
  induction j, u using Nat.le_induction with
  | base => exact v
  | succ k _ ih =>
    rw [Function.iterate_succ_apply', T]
    simp only [Nat.even_iff]
    split <;> omega

lemma shell_return_later (v : i < t) (e : T^[i] x = T^[t] x) (q : ℕ) :
    T^[q*(t-i)+i] x = T^[i] x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q+1)*(t-i)+i = (t-i)+(q*(t-i)+i) by ring, Function.iterate_add_apply,ih,
        ← Function.iterate_add_apply,Nat.sub_add_cancel v.le,e]

lemma shell_cut_home (h : T^[s] x ≤ 2) : T^[shellCut x s] x ≤ 2 := by
  rcases (shell_cut_le x s).eq_or_lt with a|a
  · rw [a]
    exact h
  obtain ⟨i,u,v⟩ := shell_first_return a
  have p : s ≤ s*(shellCut x s-i)+i :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_right _ _)
  rw [← v,← shell_return_later u v s]
  exact shell_future h p

theorem shell_stopped_home (h : T^[r] x ≤ 2) : shellStopped N r x = 0 :=
  shell_home (shell_cut_home h) (shell_cut_home (shell_future h (Nat.le_succ r)))

theorem shell_stopped_high (a : N ≤ x) (b : 8*x ≤ 9*N)
    (h : ∀ i ≤ r+1, 2^33 ≤ T^[i] x) : shellStopped N r x = 1 :=
  shell_unit (shell_cut_le _ _) (shell_cut_le _ _)
    ⟨a,b,fun _ v => h _ (le_trans v ((shell_cut_le _ _).trans (Nat.le_succ r))),shell_cut_fresh _ _⟩
    ⟨a,b,fun _ v => h _ (v.trans (shell_cut_le _ _)),shell_cut_fresh _ _⟩

end CollatzConjecture.Ceiling.ShortShellDigit

namespace CollatzConjecture.Ceiling.ShortShellDigit
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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


noncomputable def shellWait (x s : ℕ) : ℝ := if 2 < T^[s] x then 1 else 0

lemma shell_late_high (v : ∀ y < 2^33, T^[L] y ≤ 2)
    (w : 2 < T^[r+(L+1)] x) : ∀ i ≤ r+1, 2^33 ≤ T^[i] x := by
  intro i h
  by_contra! p
  have t := v _ p
  rw [← Function.iterate_add_apply] at t
  exact not_lt_of_ge (shell_future t (by omega : L+i ≤ r+(L+1))) w

/-- Two-sided comparison at one date. L is any common verified deadline
for the finite low range. -/
theorem shell_delay (v : ∀ y < 2^33, T^[L] y ≤ 2) (a : N ≤ x) (b : 8*x ≤ 9*N) (r : ℕ) :
    0 ≤ shellWait x r - shellStopped N r x ∧
    shellWait x r - shellStopped N r x ≤ 2*(shellWait x r-shellWait x (r+(L+1))) := by
  unfold shellWait
  by_cases u : 2 < T^[r] x
  · rw [ite_eq_left u]
    by_cases w : 2 < T^[r+(L+1)] x
    · rw [ite_eq_left w,shell_stopped_high a b (shell_late_high v w)]
      norm_num
    · rw [ite_eq_right w]
      have q : |shellStopped N r x| ≤ 1 := shell_bounded _ _ _ _ _
      constructor <;> linarith only [(abs_le.mp q).1,(abs_le.mp q).2]
  · have c : T^[r+(L+1)] x ≤ 2 := shell_future (le_of_not_gt u) (by omega)
    rw [ite_eq_right u,ite_eq_right (not_lt_of_ge c),shell_stopped_home (le_of_not_gt u)]
    norm_num

end CollatzConjecture.Ceiling.ShortShellDigit

namespace CollatzConjecture.Ceiling.ShortShellDigit
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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


lemma shell_cancel_sum (f : ℕ → ℝ) (p : ∀ i, 0 ≤ f i) (q : ∀ i, f i ≤ 1) (n k : ℕ) :
    ∑ i ∈ range n, (f i-f (i+k)) ≤ (k:ℝ) := by
  have v := sum_range_add f n k
  rw [add_comm n k,sum_range_add] at v
  have h : ∑ i ∈ range k, f i ≤ k := by
    simpa using sum_le_sum (s:=range k) (fun i _ => q i)
  have e : 0 ≤ ∑ i ∈ range k, f (n+i) := sum_nonneg fun _ _ => p _
  rw [sum_sub_distrib]
  have w : ∑ i ∈ range n, f (i+k) = ∑ i ∈ range n, f (k+i) :=
    sum_congr rfl fun i _ => by rw [add_comm i]
  rw [w]
  linarith only [e,h,v]

/-- Every sample, every starting date and every length. Summed error
per start is bounded independently of the length of the reading window. -/
theorem shell_window (v : ∀ y < 2^33, T^[L] y ≤ 2) (a : N ≤ x) (b : 8*x ≤ 9*N) (r n : ℕ) :
    0 ≤ ∑ i ∈ range n, (shellWait x (r+i) - shellStopped N (r+i) x) ∧
    ∑ i ∈ range n, (shellWait x (r+i) - shellStopped N (r+i) x) ≤ 2*((L:ℝ)+1) := by
  refine ⟨sum_nonneg fun i _ => (shell_delay v a b _).1,?_⟩
  apply (sum_le_sum (fun i _ => (shell_delay v a b (r+i)).2)).trans
  rw [← mul_sum]
  have u := shell_cancel_sum (fun i => shellWait x (r+i))
    (fun i => by unfold shellWait; split <;> norm_num)
    (fun i => by unfold shellWait; split <;> norm_num) n (L+1)
  push_cast at u
  simp only [← add_assoc] at u
  exact mul_le_mul_of_nonneg_left u (by norm_num)

end CollatzConjecture.Ceiling.ShortShellDigit
