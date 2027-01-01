import Collatz.Community.Ledger.TerminalCallerAlignment
import Collatz.Community.Ledger.FirstHardClocks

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
Finite certification for the two oriented signs of n-d34d8855bb.

The two original callers are X=2v+1 and Y=12v+7. Let t,s be their
first twice-bit terminal dates, R=max(t,s), D=s-t-1, and
U=2+J_R(Y)-J_R(X). For D nonzero put m=|D|, k=sgn(D)*U. Order
the two arms according to D, taking Y first if the raw dates tie.

On a positive k, let W be the terminal of the later arm. For any
H at least 2^33, compare W with 2^(k-1)*H.
* If W is no larger, the earlier arm has either dipped below H
  by R or repeated a departure before R (warp_sign_cycle).
* If in addition 8*k>m, a dip is certain (warp_sign_hit).
* If instead it remains high through R while 8*k>m, W exceeds
  2^floor(m/8)*H (warp_sign_height). A quantitative price follows
  by the first-terminal tail (warp_wrong_rate).

We use the distinct-path ratio through the first terminal and
bound the correction on each additional high step by 25/24.
There are at most 8*k such steps for the second sign. The calculation
uses natural numbers throughout until the final counting estimate.

These are sufficient conditions on individual pairs. The rare-pair
law and the open signed upper in the Findings are separate.
-/

namespace CollatzConjecture.Ceiling.TerminalSignSafeguard
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment FirstHardClocks DistinctPathBudget FirstHardTail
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

/-- No repeat before a first terminal. The test only needs to depend
on the state. -/
lemma warp_preterminal_distinct (h : warpTermAt x t) :
    Set.InjOn (fun i => T^[i] x) (↑(range t) : Set ℕ) := by
  have g : ∀ i j : ℕ, i < j → j ≤ t → T^[i] x ≠ T^[j] x := by
    intro i j p v e
    have d := congrArg (T^[t-j]) e
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,
      Nat.sub_add_cancel v] at d
    exact h.2 (t-j+i) (by omega) (by rw [d]; exact h.1)
  intro i p j q a
  have u := mem_range.mp p
  have v := mem_range.mp q
  exact le_antisymm (le_of_not_gt fun l => g j i l u.le a.symm)
    (le_of_not_gt fun l => g i j l v.le a)

lemma warp_hi_step (h : 8 ≤ x) :
    24*(2*T x) ≤ 25*(3^(x%2)*x) := by
  rcases Nat.even_or_odd x with g|g
  · rw [Nat.even_iff.mp g,pow_zero]
    obtain ⟨i,rfl⟩ := g
    rw [← two_mul,T_even]
    omega
  · rw [Nat.odd_iff.mp g,pow_one,T_odd g]
    omega

lemma warp_lo_step (x : ℕ) : 3^(x%2)*x ≤ 2*T x := by
  rcases Nat.even_or_odd x with g|g
  · rw [Nat.even_iff.mp g,pow_zero]
    obtain ⟨i,rfl⟩ := g
    rw [← two_mul,T_even]
    omega
  · rw [Nat.odd_iff.mp g,pow_one,T_odd g]
    omega

end CollatzConjecture.Ceiling.TerminalSignSafeguard

namespace CollatzConjecture.Ceiling.TerminalSignSafeguard
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment FirstHardClocks DistinctPathBudget FirstHardTail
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

lemma warp_lo_segment (x n : ℕ) :
    3^shortcutOddCount n x*x ≤ 2^n*T^[n] x := by
  induction n with
  | zero => simp [shortcutOddCount]
  | succ n ih =>
    rw [shortcutOddCount_succ_last,Function.iterate_succ_apply']
    change 3^(shortcutOddCount n x + T^[n] x % 2)*x ≤ _
    rw [pow_add,pow_succ]
    calc
      _ = 3^(T^[n] x%2)*(3^shortcutOddCount n x*x) := by ring
      _ ≤ 3^(T^[n] x%2)*(2^n*T^[n] x) := Nat.mul_le_mul_left _ ih
      _ = 2^n*(3^(T^[n] x%2)*T^[n] x) := by ring
      _ ≤ 2^n*(2*T (T^[n] x)) := Nat.mul_le_mul_left _ (warp_lo_step _)
      _ = _ := by ring

lemma warp_hi_segment (h : ∀ i < n, 8 ≤ T^[i] x) :
    24^n*(2^n*T^[n] x) ≤ 25^n*(3^shortcutOddCount n x*x) := by
  induction n with
  | zero => simp [shortcutOddCount]
  | succ n ih =>
    rw [shortcutOddCount_succ_last,Function.iterate_succ_apply']
    change _ ≤ 25^(n+1)*(3^(shortcutOddCount n x + T^[n] x % 2)*x)
    rw [pow_add 3,pow_succ,pow_succ,pow_succ]
    calc
      _ = 24^n*2^n*(24*(2*T (T^[n] x))) := by ring
      _ ≤ 24^n*2^n*(25*(3^(T^[n] x%2)*T^[n] x)) :=
          Nat.mul_le_mul_left _ (warp_hi_step (h n (by omega)))
      _ = 25*3^(T^[n] x%2)*(24^n*(2^n*T^[n] x)) := by ring
      _ ≤ 25*3^(T^[n] x%2)*(25^n*(3^shortcutOddCount n x*x)) :=
          Nat.mul_le_mul_left _ (ih fun i u => h i (by omega))
      _ = _ := by ring

end CollatzConjecture.Ceiling.TerminalSignSafeguard

namespace CollatzConjecture.Ceiling.TerminalSignSafeguard
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment FirstHardClocks DistinctPathBudget FirstHardTail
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

lemma warp_eight (q : n ≤ 8*k) : 2^k*25^n ≤ 3^k*24^n := by
  let d := 8*k-n
  have g : n+d = 8*k := by unfold d; omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 24^d by positivity)
  calc
    _ ≤ 2^k*25^n*25^d := by gcongr; norm_num
    _ = (2*25^8)^k := by rw [mul_pow,← pow_mul, mul_assoc,← pow_add,g]
    _ ≤ (3*24^8)^k := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [mul_pow,← pow_mul, mul_assoc,← pow_add,g]

lemma warp_hi_eight (h : ∀ i < n, 8 ≤ T^[i] x) (q : n ≤ 8*k) :
    2^k*(2^n*T^[n] x) ≤ 3^k*(3^shortcutOddCount n x*x) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 24^n by positivity)
  calc
    _ = 2^k*(24^n*(2^n*T^[n] x)) := by ring
    _ ≤ 2^k*(25^n*(3^shortcutOddCount n x*x)) :=
        Nat.mul_le_mul_left _ (warp_hi_segment h)
    _ = 2^k*25^n*(3^shortcutOddCount n x*x) := by ring
    _ ≤ 3^k*24^n*(3^shortcutOddCount n x*x) := Nat.mul_le_mul_right _ (warp_eight q)
    _ = _ := by ring

end CollatzConjecture.Ceiling.TerminalSignSafeguard

namespace CollatzConjecture.Ceiling.TerminalSignSafeguard
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment FirstHardClocks DistinctPathBudget FirstHardTail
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

/-- Allow a factor 3/2 for each unit of the signed count gap. -/
def warpInflate (x R k : ℕ) :=
  3*(2^R*T^[R] x)*2^k < 4*(3^shortcutOddCount R x*x)*3^k

lemma warp_till_later (a : warpTermAt x t) (h : ∀ i ≤ R, 2^33 ≤ T^[i] x)
    (u : t ≤ R) (q : R-t ≤ 8*k) : warpInflate x R k := by
  let n := R-t
  have d : t+n = R := Nat.add_sub_of_le u
  have e := (warpp_ratio (fun i z => h i (z.trans u)) (warp_preterminal_distinct a)).2
  rw [warp_tally] at e
  have g : ∀ i < n, 8 ≤ T^[i] (T^[t] x) := by
    intro i p
    have := h (i+t) (by omega)
    rw [Function.iterate_add_apply] at this
    omega
  have l := warp_hi_eight g q
  unfold warpInflate
  rw [← d,pow_add,shortcutOddCount_add,pow_add]
  rw [Nat.add_comm t n,Function.iterate_add_apply]
  change _ < 4*((3^shortcutOddCount t x * 3^shortcutOddCount n (T^[t] x))*x)*3^k
  calc
    _ = 3*2^t*(2^k*(2^n*T^[n] (T^[t] x))) := by ring
    _ ≤ 3*2^t*(3^k*(3^shortcutOddCount n (T^[t] x)*T^[t] x)) :=
        Nat.mul_le_mul_left _ l
    _ = 3^k*3^shortcutOddCount n (T^[t] x)*(3*(2^t*T^[t] x)) := by ring
    _ < 3^k*3^shortcutOddCount n (T^[t] x)*(4*(3^shortcutOddCount t x*x)) :=
        Nat.mul_lt_mul_of_pos_left e (by positivity)
    _ = _ := by ring

lemma warp_all_distinct (h : ∀ i ≤ R, 2^33 ≤ T^[i] x)
    (a : Set.InjOn (fun i => T^[i] x) (↑(range R) : Set ℕ)) (k : ℕ) :
    warpInflate x R k := by
  have e := (warpp_ratio h a).2
  rw [warp_tally] at e
  exact (Nat.mul_lt_mul_of_pos_right e (show 0 < 2^k by positivity)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _))

end CollatzConjecture.Ceiling.TerminalSignSafeguard

namespace CollatzConjecture.Ceiling.TerminalSignSafeguard
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment FirstHardClocks DistinctPathBudget FirstHardTail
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

/-- Let x be the earlier arm and y the other arm. The orientation is
encoded by offsets a,b. The conclusion compares the two endpoints. -/
lemma warp_both (h : warpInflate x R k)
    (d : k + shortcutOddCount R x + b = shortcutOddCount R y + a)
    (u : 4*x*3^a ≤ 6*y*3^b) :
    2^k*T^[R] x < 2*T^[R] y := by
  apply Nat.lt_of_mul_lt_mul_left (a:=3*2^R*3^b)
  calc
    _ = 3*(2^R*T^[R] x)*2^k*3^b := by ring
    _ < 4*(3^shortcutOddCount R x*x)*3^k*3^b :=
        Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = 4*x*3^(k+shortcutOddCount R x+b) := by rw [pow_add,pow_add]; ring
    _ = 3^shortcutOddCount R y*(4*x*3^a) := by rw [d,pow_add]; ring
    _ ≤ 3^shortcutOddCount R y*(6*y*3^b) := Nat.mul_le_mul_left _ u
    _ = 6*3^b*(3^shortcutOddCount R y*y) := by ring
    _ ≤ 6*3^b*(2^R*T^[R] y) := Nat.mul_le_mul_left _ (warp_lo_segment _ _)
    _ = _ := by ring

end CollatzConjecture.Ceiling.TerminalSignSafeguard

namespace CollatzConjecture.Ceiling.TerminalSignSafeguard
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment FirstHardClocks DistinctPathBudget FirstHardTail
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

/-- The two original arms, ordered by corrected time. Dates are
t,R, the earlier arm is x, and m is the absolute corrected gap.
We record a positive oriented U value k. In the case of equal raw
dates the second arm in the original order is x. -/
def warpSignPair (v x y t R m k : ℕ) :=
  0 < m ∧ 0 < k ∧ warpTermAt x t ∧ warpTermAt y R ∧
  ((x = 2*v+1 ∧ y = 12*v+7 ∧ R = t+m+1 ∧
      k+shortcutOddCount R x = shortcutOddCount R y+2) ∨
   (x = 12*v+7 ∧ y = 2*v+1 ∧ R+1 = t+m ∧
      k+shortcutOddCount R x+2 = shortcutOddCount R y))

lemma warpSignPair.dates (g : warpSignPair v x y t R m k) : t ≤ R ∧ R-t ≤ m+1 := by
  obtain ⟨p,_,_,_,h|h⟩ := g <;> obtain ⟨_,_,u,_⟩ := h <;> omega

lemma warpSignPair.pay (g : warpSignPair v x y t R m k) (p : warpInflate x R k) :
    2^k*T^[R] x < 2*T^[R] y := by
  obtain ⟨_,_,_,_,h|h⟩ := g
  · obtain ⟨rfl,rfl,_,a⟩ := h
    exact warp_both (a:=2) (b:=0) p a (by norm_num; omega)
  · obtain ⟨rfl,rfl,_,a⟩ := h
    exact warp_both (a:=0) (b:=2) p a (by norm_num; omega)

lemma warpSignPair.cost (g : warpSignPair v x y t R m k) (p : warpInflate x R k)
    (l : H ≤ T^[R] x) : 2^(k-1)*H < T^[R] y := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2)
  calc
    _ = 2^k*H := by rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel g.2.1]
    _ ≤ 2^k*T^[R] x := Nat.mul_le_mul_left _ l
    _ < _ := g.pay p

end CollatzConjecture.Ceiling.TerminalSignSafeguard

namespace CollatzConjecture.Ceiling.TerminalSignSafeguard
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment FirstHardClocks DistinctPathBudget FirstHardTail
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

/-- A positive match on the V test costs a large terminal on
the opposite arm unless the leader dipped below H by date R. -/
theorem warp_sign_height (g : warpSignPair v x y t R m k)
    (u : m < 8*k) (d : 2^33 ≤ H) (p : ∀ i ≤ R, H ≤ T^[i] x) :
    2^(m/8)*H ≤ 2^(k-1)*H ∧ 2^(k-1)*H < T^[R] y := by
  refine ⟨Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  have a : ∀ i ≤ R, 2^33 ≤ T^[i] x := fun i h => d.trans (p _ h)
  obtain ⟨r,l⟩ := g.dates
  exact g.cost (warp_till_later g.2.2.1 a r (by omega)) (p R le_rfl)

/-- A finite certificate using the terminal on the opposite arm. -/
theorem warp_sign_hit (g : warpSignPair v x y t R m k) (u : m < 8*k)
    (d : 2^33 ≤ H) (w : T^[R] y ≤ 2^(k-1)*H) :
    ∃ i ≤ R, T^[i] x < H := by
  by_contra! p
  exact (warp_sign_height g u d p).2.not_ge w

/-- With just the oriented U match one gets a visit or a repeated
departure by R, even when the V comparison fails. -/
theorem warp_sign_cycle (g : warpSignPair v x y t R m k)
    (d : 2^33 ≤ H) (w : T^[R] y ≤ 2^(k-1)*H) :
    (∃ i ≤ R, T^[i] x < H) ∨ ∃ i j : ℕ, i < j ∧ j < R ∧ T^[i] x = T^[j] x := by
  by_contra! p
  obtain ⟨p,a⟩ := p
  have h : Set.InjOn (fun i => T^[i] x) (↑(range R) : Set ℕ) := by
    intro i u j r e
    exact le_antisymm (le_of_not_gt fun l => a j i l (mem_range.mp u) e.symm)
      (le_of_not_gt fun l => a i j l (mem_range.mp r) e)
  exact (g.cost (warp_all_distinct (fun i l => d.trans (p i l)) h k)
    (p R le_rfl)).not_ge w

end CollatzConjecture.Ceiling.TerminalSignSafeguard

namespace CollatzConjecture.Ceiling.TerminalSignSafeguard
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment FirstHardClocks DistinctPathBudget FirstHardTail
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

/-- High opposite terminal on one of the affine starts. -/
def warpHotTerm (a y : ℕ) :=
  ∃ R, warpTermAt y R ∧ warpBlock a ≤ T^[R] y

/-- Either V agrees with the order and the earlier arm stays high,
or U agrees and the arm also has no repeat. -/
def warpWrong (a v : ℕ) :=
  ∃ x y t R m k, warpSignPair v x y t R m k ∧ 233*a ≤ 33+(k-1) ∧
    (∀ i ≤ R, 2^33 ≤ T^[i] x) ∧
    (m < 8*k ∨ Set.InjOn (fun i => T^[i] x) (↑(range R) : Set ℕ))

lemma warp_wrong_hot (h : warpWrong a v) :
    warpHotTerm a (2*v+1) ∨ warpHotTerm a (12*v+7) := by
  obtain ⟨x,y,t,R,m,k,g,c,p,d⟩ := h
  have u : 2^(k-1)*2^33 < T^[R] y := by
    rcases d with d|d
    · exact (warp_sign_height g d le_rfl p).2
    exact g.cost (warp_all_distinct p d k) (p R le_rfl)
  have f : warpHotTerm a y := by
    refine ⟨R,g.2.2.2.1,le_trans ?_ u.le⟩
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rcases g.2.2.2.2 with l|l
  · exact Or.inr (l.2.1 ▸ f)
  · exact Or.inl (l.2.1 ▸ f)

end CollatzConjecture.Ceiling.TerminalSignSafeguard

namespace CollatzConjecture.Ceiling.TerminalSignSafeguard
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment FirstHardClocks DistinctPathBudget FirstHardTail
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

lemma warp_hot_image {f : ℕ → ℕ} (h : S ⊆ range N)
    (u : ∀ i < N, 1 ≤ f i ∧ f i ≤ 12*N) :
    (S.filter fun v => warpHotTerm a (f v)).image f ⊆ Icc 1 (12*N) := by
  intro x p
  obtain ⟨v,q,rfl⟩ := mem_image.mp p
  exact mem_Icc.mpr (u v (mem_range.mp (h (mem_filter.mp q).1)))

lemma warp_hot_labels (a : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :
    ∀ x ∈ (S.filter fun v => warpHotTerm a (f v)).image f, warpHotTerm a x := by
  intro x p
  obtain ⟨v,q,rfl⟩ := mem_image.mp p
  exact (mem_filter.mp q).2

lemma warp_wrong_union (h : ∀ v ∈ S, warpWrong a v) :
    S.card ≤ (S.filter fun v => warpHotTerm a (2*v+1)).card +
      (S.filter fun v => warpHotTerm a (12*v+7)).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x p
  rcases warp_wrong_hot (h _ p) with z|z
  · exact mem_union_left _ (mem_filter.mpr ⟨p,z⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨p,z⟩)

end CollatzConjecture.Ceiling.TerminalSignSafeguard

namespace CollatzConjecture.Ceiling.TerminalSignSafeguard
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment FirstHardClocks DistinctPathBudget FirstHardTail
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

set_option maxRecDepth 4096 in
/-- Exponential price for a false positive of large magnitude.
For V this also applies when the absolute corrected time gap is
at least 1864*a, since m < 8*k then forces k-1 ≥ 233*a. -/
theorem warp_wrong_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ (a N : ℕ) (S : Finset ℕ), S ⊆ range N →
      (∀ v ∈ S, warpWrong a v) → (S.card:ℝ) ≤ B*N*warpRate^a := by
  obtain ⟨B,h,b⟩ := warp_terminal_tail
  refine ⟨24*B,by positivity,?_⟩
  intro a N S p q
  have g : ∀ f : ℕ → ℕ, Function.Injective f →
      (∀ i < N, 1 ≤ f i ∧ f i ≤ 12*N) →
      ((S.filter fun v => warpHotTerm a (f v)).card:ℝ) ≤ B*(12*N)*warpRate^a := by
    intro f i z
    have e := b a (12*N) _ (warp_hot_image (a:=a) p z) (warp_hot_labels a f S)
    rwa [card_image_of_injective _ i,Nat.cast_mul,Nat.cast_ofNat] at e
  have l := g (fun v => 2*v+1) (by intro i j w; dsimp at w; omega)
    (by intro i w; omega)
  have r := g (fun v => 12*v+7) (by intro i j w; dsimp at w; omega)
    (by intro i w; omega)
  have e := (Nat.cast_le (α:=ℝ)).mpr (warp_wrong_union q)
  rw [Nat.cast_add] at e
  exact e.trans ((add_le_add l r).trans_eq (by ring))

end CollatzConjecture.Ceiling.TerminalSignSafeguard
