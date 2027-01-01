import Collatz.Community.Ledger.PackedSurvivalBound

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
# Less than one quarter in natural logs on every high distinct shortcut segment

For n-a502b5c98a and the signed test n-b1a892af3f with Alfred Rossi,
Matthew Hart and Sven Ullrich. The floor is 2^33, matching the community
verification. All statements are local to high segments.

* warpp_alive compares a failed reciprocal window to PackedSurvivalBound.
  warpp_checked verifies the odd updates on a geometric grid by reduction.
* warpp_price prices the four high bits and excludes one residue modulo
  three. Any finite set of distinct failed unit windows costs at most
  248482/1000000. There is no height cutoff.
* warpp_spend accounts for paying blocks, single steps, possible odd
  multiples of three and windows crossing the right boundary.
* warpp_reciprocals proves the sum of 1/(3y) over odd inputs is strictly
  below 248483/1000000. warpp_quarter gives the log correction bound.
* warpp_ratio gives the integer-only consequence for the odd count J,
  length n and endpoint z, namely 3^J*x <= 2^n*z and
  3*(2^n*z) < 4*(3^J*x). The endpoint itself may repeat an input.

This verifies a slightly weaker numerical constant than 0.245220 in the
paper calculation, still sufficient for the quarter threshold. It imposes
neither open conclusion on paths above the verified range.
-/

namespace CollatzConjecture.Ceiling.DistinctPathBudget
open Finset Filter Topology InvariantDensity TaoDensity PackedSurvivalBound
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


/-- Arguments of the rational geometric grid. -/
def warppNum : ℕ := 25123201
def warppDen : ℕ := 25000000
def warppFloor : ℕ := 2^33
noncomputable def warppBase : ℝ := (warppNum:ℝ)/warppDen
noncomputable def warppSlope : ℝ := (3*warppFloor+1)/(2*(warppFloor:ℝ))

lemma warpp_gt : 1 < warppBase := by
  norm_num [warppBase,warppNum,warppDen]

lemma warpp_slope_pos : 0 < warppSlope := by
  norm_num [warppSlope,warppFloor]

lemma warpp_even : warppBase^141 ≤ 2 := by
  have v : warppNum^141 ≤ 2*warppDen^141 := by decide +kernel
  have d : 0 < warppDen := by decide
  rw [warppBase,div_pow,div_le_iff₀ (by positivity)]
  exact_mod_cast v

/-- At each left endpoint t, the odd update can raise by j indices. -/
def warppTest (t j : ℕ) : Bool :=
  decide ((6*warppNum^t+warppDen^t)*(3*warppFloor+1)*warppDen^j ≤
          12*warppFloor*warppNum^t*warppNum^j)

def warppTests (j : ℕ) : List ℕ → Bool
  | [] => warppTest 0 j
  | t::ts => warppTest t j && warppTests (j+1) ts

theorem warpp_checked : warppTests 83 loompCuts = true := by decide +kernel

lemma warpp_test (w : warppTest t j = true) :
    (warppBase^t+1/6)*warppSlope ≤ warppBase^(t+j) := by
  have v : ((6*(warppNum:ℝ)^t+warppDen^t)*(3*warppFloor+1)*warppDen^j ≤
          12*warppFloor*warppNum^t*warppNum^j) := by
    exact_mod_cast of_decide_eq_true w
  have d : 0 < warppDen := by decide
  have p : 0 < warppFloor := by decide
  rw [pow_add,warppBase,warppSlope,div_pow,div_pow]
  field_simp
  linarith only [v]

end CollatzConjecture.Ceiling.DistinctPathBudget

namespace CollatzConjecture.Ceiling.DistinctPathBudget
open Finset Filter Topology InvariantDensity TaoDensity PackedSurvivalBound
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


lemma warpp_extend (h : t ≤ k) (v : warppTest t j = true) :
    (warppBase^k+1/6)*warppSlope ≤ warppBase^(k+j) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  have hp := one_le_pow₀ (n:=i) warpp_gt.le
  calc
    _ ≤ (warppBase^t+1/6)*warppSlope * warppBase^i := by
      rw [pow_add,mul_right_comm _ warppSlope]
      apply mul_le_mul_of_nonneg_right _ warpp_slope_pos.le
      linarith only [hp]
    _ ≤ warppBase^(t+j) * warppBase^i :=
      mul_le_mul_of_nonneg_right (warpp_test v) (by linarith only [hp])
    _ = _ := by rw [← pow_add, add_right_comm]

lemma warpp_by_cut (k j : ℕ) (ts : List ℕ) (h : warppTests j ts = true) :
    (warppBase^k+1/6)*warppSlope ≤ warppBase^(loompRaise k j ts) := by
  induction ts generalizing j with
  | nil => exact warpp_extend (Nat.zero_le k) h
  | cons t ts ih =>
    rw [warppTests,Bool.and_eq_true] at h
    rw [loompRaise]
    split
    · exact ih _ h.2
    · exact warpp_extend (by omega : t ≤ k) h.1

theorem warpp_odd (k : ℕ) :
    (warppBase^k+1/6)*warppSlope ≤ warppBase^(loompOdd k) :=
  warpp_by_cut k 83 loompCuts warpp_checked

lemma warpp_half (k : ℕ) :
    warppBase^k/2 ≤ warppBase^(k-141) := by
  have g : 0 < warppBase := lt_trans zero_lt_one warpp_gt
  rw [div_le_iff₀ (by norm_num)]
  calc
    _ ≤ warppBase^(k-141+141) := pow_le_pow_right₀ warpp_gt.le (by omega)
    _ ≤ _ := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left warpp_even (by positivity)

end CollatzConjecture.Ceiling.DistinctPathBudget

namespace CollatzConjecture.Ceiling.DistinctPathBudget
open Finset Filter Topology InvariantDensity TaoDensity PackedSurvivalBound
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


noncomputable def warppRec (x : ℕ) : ℝ := 1 / (x:ℝ)
noncomputable def warppDue (x : ℕ) := if x%2 = 0 then 0 else warppRec x / 6
noncomputable def warppSum (x n : ℕ) := ∑ i ∈ range n, warppDue (T^[i] x)
noncomputable def warppTab (x d : ℕ) :=
  (warppRec x + warppSum x d) * (T^[d] x:ℝ)

lemma warpp_rec_nn (x : ℕ) : 0 ≤ warppRec x := by unfold warppRec; positivity
lemma warpp_due_nn (x : ℕ) : 0 ≤ warppDue x := by
  unfold warppDue warppRec
  split <;> positivity

lemma warpp_sum_nn (x d : ℕ) : 0 ≤ warppSum x d :=
  sum_nonneg fun _ _ => warpp_due_nn _

lemma warpp_sum_add (x n m : ℕ) :
    warppSum x (n+m) = warppSum x n + warppSum (T^[n] x) m := by
  unfold warppSum
  rw [sum_range_add]
  congr 1
  exact sum_congr rfl fun i _ => by rw [add_comm n, Function.iterate_add_apply]

lemma warpp_odd_ratio (h : warppFloor ≤ y) (a : y%2 ≠ 0) :
    (T y:ℝ) ≤ warppSlope*y := by
  have e : 2 * (T y:ℝ) = 3*y+1 := by
    exact_mod_cast T_odd (n:=y) (Nat.odd_iff.mpr (by omega))
  have p : 0 < warppFloor := by decide
  have w : (warppFloor:ℝ) ≤ y := by exact_mod_cast h
  unfold warppSlope
  field_simp
  nlinarith only [w,congrArg (fun z : ℝ => z*warppFloor) e]

lemma warpp_even_ratio (a : y%2 = 0) : (T y:ℝ) = (y:ℝ)/2 := by
  rw [eq_div_iff (by norm_num)]
  exact_mod_cast (show T y * 2 = y by rw [T,ite_eq_left (Nat.even_iff.mpr a)]; omega)

end CollatzConjecture.Ceiling.DistinctPathBudget

namespace CollatzConjecture.Ceiling.DistinctPathBudget
open Finset Filter Topology InvariantDensity TaoDensity PackedSurvivalBound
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


lemma warpp_step (h : warppFloor ≤ y) (a : y%2 ≠ 0) (v : 0 ≤ X) :
    (X + warppDue y) * (T y:ℝ) ≤ (X*y + 1/6)*warppSlope := by
  have p : 0 < warppFloor := by decide
  have py : 0 < (y:ℝ) := by exact_mod_cast (lt_of_lt_of_le p h)
  calc
    _ ≤ (X + warppDue y) * (warppSlope*y) :=
      mul_le_mul_of_nonneg_left (warpp_odd_ratio h a) (add_nonneg v (warpp_due_nn y))
    _ = _ := by
      rw [warppDue,ite_eq_right a,warppRec]
      field_simp

lemma warpp_dominates (h : ∀ i < d, warppFloor ≤ T^[i] x) :
    warppTab x d ≤ warppBase^(loompLevel x d) := by
  induction d with
  | zero =>
    simp only [warppTab,warppSum,sum_range_zero,add_zero,Function.iterate_zero_apply,
      loompLevel,pow_zero,warppRec]
    by_cases v : x = 0
    · simp [v]
    · rw [div_mul_cancel₀ _ (by exact_mod_cast v)]
  | succ d ih =>
    specialize ih fun i a => h i (by omega)
    rw [loompLevel,warppTab,Function.iterate_succ_apply',warppSum,sum_range_succ,
      ← add_assoc]
    by_cases a : T^[d] x%2 = 0
    · rw [ite_eq_left a, warppDue, ite_eq_left a,add_zero,warpp_even_ratio a,
        ← mul_div_assoc]
      exact (div_le_div_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 2)).trans (warpp_half _)
    · rw [ite_eq_right a]
      exact (warpp_step (h d (by omega)) a (add_nonneg (warpp_rec_nn x)
        (warpp_sum_nn x d))).trans
        ((mul_le_mul_of_nonneg_right (add_le_add_left ih _) warpp_slope_pos.le).trans (warpp_odd _))

end CollatzConjecture.Ceiling.DistinctPathBudget

namespace CollatzConjecture.Ceiling.DistinctPathBudget
open Finset Filter Topology InvariantDensity TaoDensity PackedSurvivalBound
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


/-- The window rule fails only if no partial sum can be paid by
the increase of the current reciprocal. -/
def warppMiss (x d : ℕ) : Prop :=
  ∀ i, 0 < i → i ≤ d → warppRec (T^[i] x) < warppRec x + warppSum x i

theorem warpp_alive (h : ∀ i ≤ d, warppFloor ≤ T^[i] x) (q : warppMiss x d) :
    loompAlive x d := by
  induction d with
  | zero => exact True.intro
  | succ d ih =>
    rw [loompAlive]
    refine ⟨ih (fun i a => h i (by omega)) (fun i a b => q i a (by omega)),?_⟩
    have v := warpp_dominates (d:=d+1) (x:=x) (fun i a => h i a.le)
    have p : 0 < (T^[d+1] x:ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < warppFloor) (h (d+1) le_rfl)
    have w := q (d+1) (by omega) le_rfl
    rw [warppRec,div_lt_iff₀ p] at w
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e, pow_zero] at v
    exact (not_lt_of_ge v) w

theorem warpp_cover (h : ∀ i ≤ d, warppFloor ≤ T^[i] x) (q : warppMiss x d) :
    x % 2^d ∈ loompSet d := loomp_residue x d (warpp_alive h q)

end CollatzConjecture.Ceiling.DistinctPathBudget

namespace CollatzConjecture.Ceiling.DistinctPathBudget
open Finset Filter Topology InvariantDensity TaoDensity PackedSurvivalBound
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


/-- Round each one of the sixteen candidate reciprocal prices up
individually, eliminating the forbidden class before summing. -/
def warppTicks (a b k : ℕ) :=
  if (a+b*(k%3))%3 = 0 then 0 else 1000000/k + 1

theorem warpp_tick_check : ∀ a b : Fin 3, 0 < b.val →
    ∑ k ∈ Ico 16 32, warppTicks a.val b.val k ≤ 494000 := by decide +kernel

lemma warpp_trit (d : ℕ) : 0 < 2^d % 3 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ,Nat.mul_mod]
    have := Nat.mod_lt (2^d) (by decide : 0 < 3)
    norm_num
    omega

lemma warpp_ticks (d r : ℕ) :
    ∑ k ∈ Ico 16 32, (warppTicks (r%3) (2^d%3) k:ℝ) ≤ 494000 := by
  exact_mod_cast warpp_tick_check ⟨r%3, Nat.mod_lt _ (by decide)⟩
    ⟨2^d%3, Nat.mod_lt _ (by decide)⟩ (warpp_trit d)

lemma warpp_tick_price (h : 0 < k) : (1000000:ℝ) ≤ ((1000000/k+1:ℕ):ℝ)*k := by
  have v := Nat.div_add_mod 1000000 k
  have w := Nat.mod_lt 1000000 h
  have e : 1000000 ≤ (1000000/k+1)*k := by rw [add_mul,one_mul,mul_comm (1000000/k)]; omega
  exact_mod_cast e

end CollatzConjecture.Ceiling.DistinctPathBudget

namespace CollatzConjecture.Ceiling.DistinctPathBudget
open Finset Filter Topology InvariantDensity TaoDensity PackedSurvivalBound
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


/-- Charge a zero price to odd multiples of three here. They are
handled separately in the path estimate. -/
noncomputable def warppPrice (x : ℕ) := if x%3 = 0 then (0:ℝ) else warppRec x

lemma warpp_price_nn (x : ℕ) : 0 ≤ warppPrice x := by
  unfold warppPrice
  split
  · exact le_rfl
  · exact warpp_rec_nn _

lemma warpp_one (d r : ℕ) (u : k ∈ Ico 16 32) :
    warppPrice (r + 2^d*k) ≤ (warppTicks (r%3) (2^d%3) k:ℝ) / (1000000 * 2^d) := by
  have v : (r+2^d*k)%3 = (r%3+(2^d%3)*(k%3))%3 := by
    rw [Nat.add_mod,Nat.mul_mod]
    omega
  rw [warppPrice,warppTicks,v]
  split
  · simp
  · have h : 0 < k := lt_of_lt_of_le (by decide : 0 < 16) (mem_Ico.mp u).1
    have e : (0:ℝ) < k := by exact_mod_cast h
    rw [warppRec]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have a := warpp_tick_price h
    push_cast at a
    nlinarith only [mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (2:ℝ)^d),
      show (0:ℝ) ≤ (((1000000/k:ℕ):ℝ)+1)*r by positivity]

lemma warpp_octave (d r : ℕ) :
    ∑ k ∈ Ico 16 32, warppPrice (r+2^d*k) ≤ (494:ℝ)/1000/2^d := by
  apply (sum_le_sum (fun k h => warpp_one d r h)).trans
  rw [← sum_div]
  exact (div_le_div_of_nonneg_right (warpp_ticks d r) (by positivity)).trans_eq (by ring)

end CollatzConjecture.Ceiling.DistinctPathBudget

namespace CollatzConjecture.Ceiling.DistinctPathBudget
open Finset Filter Topology InvariantDensity TaoDensity PackedSurvivalBound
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


def warppDepth (x : ℕ) := Nat.log 2 x - 4

lemma warpp_size (h : warppFloor ≤ x) :
    29 ≤ warppDepth x ∧ 16 * 2^warppDepth x ≤ x ∧ x < 32 * 2^warppDepth x := by
  have v : 33 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) h
  have p : 0 < warppFloor := by decide
  have a : 4 + warppDepth x = Nat.log 2 x := by unfold warppDepth; omega
  have b : 5 + warppDepth x = (Nat.log 2 x).succ := by omega
  refine ⟨by omega,?_,?_⟩
  · rw [show (16:ℕ) = 2^4 by rfl,← pow_add,a]
    exact Nat.pow_log_le_self _ (by omega)
  · rw [show (32:ℕ) = 2^5 by rfl,← pow_add,b]
    exact Nat.lt_pow_succ_log_self (by decide) _

noncomputable def warppBox (d : ℕ) :=
  (loompSet d ×ˢ Ico 16 32).image (fun z => z.1 + 2^d*z.2)

def warppBad (x : ℕ) : Prop :=
  (∀ i ≤ warppDepth x, warppFloor ≤ T^[i] x) ∧ warppMiss x (warppDepth x)

lemma warpp_in_box (w : warppBad x) :
    29 ≤ warppDepth x ∧ x ∈ warppBox (warppDepth x) := by
  obtain ⟨u,v,b⟩ := warpp_size (x:=x) (w.1 0 (Nat.zero_le _))
  have p : 0 < 2 ^ warppDepth x := by positivity
  refine ⟨u,mem_image.mpr ⟨(x%2^warppDepth x,x/2^warppDepth x),?_,Nat.mod_add_div _ _⟩⟩
  exact mem_product.mpr ⟨warpp_cover w.1 w.2,
    mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le p).mpr v, (Nat.div_lt_iff_lt_mul p).mpr b⟩⟩

end CollatzConjecture.Ceiling.DistinctPathBudget

namespace CollatzConjecture.Ceiling.DistinctPathBudget
open Finset Filter Topology InvariantDensity TaoDensity PackedSurvivalBound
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


lemma warpp_box_price (d : ℕ) :
    ∑ y ∈ warppBox d, warppPrice y ≤ 494/1000 * loompWeight d := by
  unfold warppBox
  apply (sum_image_le_of_nonneg (fun x _ => warpp_price_nn x)).trans
  rw [sum_product]
  apply (sum_le_sum (fun x _ => warpp_octave d x)).trans_eq
  rw [sum_const,nsmul_eq_mul,loompWeight]
  ring

lemma warpp_fiber (h : ∀ x ∈ S, warppBad x) (d : ℕ) :
    ∑ x ∈ S with warppDepth x = d, warppPrice x ≤ 494/1000 * loompActive d := by
  rw [loompActive]
  by_cases e : 29 ≤ d
  · rw [ite_eq_left e]
    apply le_trans _ (warpp_box_price d)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => warpp_price_nn _)
    intro x hx
    obtain ⟨m,rfl⟩ := mem_filter.mp hx
    exact (warpp_in_box (h x m)).2
  · have m : S.filter (fun x => warppDepth x = d) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x u
      obtain ⟨v,q⟩ := mem_filter.mp u
      exact e (q ▸ (warpp_in_box (h x v)).1)
    rw [m,sum_empty,ite_eq_right e,mul_zero]

/-- Every distinct set of full failed windows, no height cap and
no presupposition about the behavior after the window. -/
theorem warpp_price (S : Finset ℕ) (h : ∀ x ∈ S, warppBad x) :
    ∑ x ∈ S, warppPrice x ≤ (248482:ℝ) / 1000000 := by
  have b : ∀ x ∈ S, warppDepth x ∈ range (S.sup warppDepth + 1) :=
    fun x hx => mem_range.mpr (Nat.lt_succ_of_le (le_sup hx))
  rw [← sum_fiberwise_of_maps_to b]
  apply (sum_le_sum (fun d _ => warpp_fiber h d)).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (loomp_survival _) (by norm_num : (0:ℝ) ≤ 494/1000)).trans_eq
    (by norm_num)

end CollatzConjecture.Ceiling.DistinctPathBudget

namespace CollatzConjecture.Ceiling.DistinctPathBudget
open Finset Filter Topology InvariantDensity TaoDensity PackedSurvivalBound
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


/-- Three sources of exceptional charges. Full failed windows on units,
a possible first odd multiple of three, and unfinished final windows. -/
noncomputable def warppUnit (x : ℕ) := if warppBad x then warppPrice x else 0
noncomputable def warppThird (x : ℕ) :=
  if x%2 ≠ 0 ∧ x%3 = 0 then warppRec warppFloor else 0
noncomputable def warppShort (q : ℕ) :=
  if q < 33 then warppRec warppFloor else (1:ℝ) / 2^q
noncomputable def warppToll (x : ℕ) := warppUnit x + warppThird x

lemma warpp_unit_nn (x : ℕ) : 0 ≤ warppUnit x := by
  unfold warppUnit
  split
  · exact warpp_price_nn x
  · exact le_rfl

lemma warpp_third_nn (x : ℕ) : 0 ≤ warppThird x := by
  unfold warppThird
  split
  · exact warpp_rec_nn _
  · exact le_rfl

lemma warpp_short_nn (q : ℕ) : 0 ≤ warppShort q := by
  unfold warppShort warppRec
  split <;> positivity

lemma warpp_toll_nn (x : ℕ) : 0 ≤ warppToll x :=
  add_nonneg (warpp_unit_nn x) (warpp_third_nn x)

lemma warpp_unit_cost (S : Finset ℕ) :
    ∑ y ∈ S, warppUnit y ≤ (248482:ℝ) / 1000000 := by
  unfold warppUnit
  rw [← sum_filter]
  exact warpp_price _ (fun x hx => (mem_filter.mp hx).2)

lemma warpp_keeps_unit (x : ℕ) (h : x%2 ≠ 0 ∨ x%3 ≠ 0) : T x%3 ≠ 0 := by
  rw [T]
  simp only [Nat.even_iff]
  split <;> omega

end CollatzConjecture.Ceiling.DistinctPathBudget

namespace CollatzConjecture.Ceiling.DistinctPathBudget
open Finset Filter Topology InvariantDensity TaoDensity PackedSurvivalBound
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


lemma warpp_third_cost (x n : ℕ) :
    ∑ i ∈ range n, warppThird (T^[i] x) ≤
      if x%3 = 0 then warppRec warppFloor else 0 := by
  induction n generalizing x with
  | zero =>
    rw [sum_range_zero]
    split
    · exact warpp_rec_nn _
    · exact le_rfl
  | succ n ih =>
    rw [sum_range_succ', Function.iterate_zero_apply]
    simp only [Function.iterate_succ_apply]
    specialize ih (T x)
    rw [warppThird]
    by_cases v : x%3 = 0
    · rw [ite_eq_left v]
      by_cases w : x%2 ≠ 0
      · rw [ite_eq_right (warpp_keeps_unit x (Or.inl w))] at ih
        rw [ite_eq_left ⟨w,v⟩]
        linarith
      · rw [ite_eq_right (fun h => w h.1),add_zero]
        split at ih
        · exact ih
        · exact ih.trans (warpp_rec_nn _)
    · rw [ite_eq_right (warpp_keeps_unit x (Or.inr v))] at ih
      rw [ite_eq_right v,ite_eq_right (fun h => v h.2),add_zero]
      exact ih

lemma warpp_halves (n : ℕ) :
    ∑ i ∈ range n, warppShort (33+i) + 2/(2:ℝ)^(33+n) =
      2 * warppRec warppFloor := by
  induction n with
  | zero => norm_num [warppFloor,warppRec]
  | succ n ih =>
    rw [sum_range_succ,← add_assoc 33,pow_succ]
    have w : warppShort (33+n) = 1/(2:ℝ)^(33+n) := by
      rw [warppShort,ite_eq_right (by omega)]
    rw [w,← ih]
    ring

lemma warpp_short_cost (n : ℕ) : ∑ i ∈ range n, warppShort i ≤ 35 * warppRec warppFloor := by
  have v : ∑ i ∈ range n, warppShort i ≤ ∑ i ∈ range (33+n), warppShort i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => warpp_short_nn i
  rw [sum_range_add] at v
  have w : ∑ i ∈ range 33, warppShort i = 33 * warppRec warppFloor := by
    calc
      _ = ∑ _i ∈ range 33, warppRec warppFloor := by
        exact sum_congr rfl fun i hi => by rw [warppShort,ite_eq_left (mem_range.mp hi)]
      _ = _ := by simp
  rw [w] at v
  linarith only [v,warpp_halves n,show 0 ≤ 2/(2:ℝ)^(33+n) by positivity]

end CollatzConjecture.Ceiling.DistinctPathBudget

namespace CollatzConjecture.Ceiling.DistinctPathBudget
open Finset Filter Topology InvariantDensity TaoDensity PackedSurvivalBound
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


lemma warpp_rec_bound (h : warppFloor ≤ x) : warppRec x ≤ warppRec warppFloor := by
  have p : 0 < warppFloor := by decide
  unfold warppRec
  gcongr

lemma warpp_odd_cost (h : warppFloor ≤ x) (w : x%2 ≠ 0) :
    2 * warppDue x + 2 * warppRec x ≤
      2 * warppRec (T x) + (1 + warppRec warppFloor)*warppRec x := by
  have p : 0 < (x:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < warppFloor) h
  have a : (T x:ℝ) = (3*x+1)/2 := by
    rw [eq_div_iff (by norm_num),mul_comm]
    exact_mod_cast T_odd (n:=x) (Nat.odd_iff.mpr (by omega))
  calc
    _ ≤ 2 * warppRec (T x) + (1 + warppRec x)*warppRec x := by
      rw [warppDue,ite_eq_right w]
      unfold warppRec
      rw [a]
      field_simp
      linarith
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (warpp_rec_bound h)) (warpp_rec_nn _))

lemma warpp_short_bound (h : warppFloor ≤ x) (u : q < warppDepth x) :
    warppRec x ≤ warppShort q := by
  rw [warppShort]
  split
  · exact warpp_rec_bound h
  · have a : 2^q ≤ x :=
      (Nat.pow_le_pow_right (by decide) u.le).trans (by have := (warpp_size h).2.1; omega)
    rw [warppRec]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast a)

lemma warpp_unpaid (h : warppFloor ≤ x) (a : x%2 ≠ 0)
    (w : warppDepth x ≤ q+1 → warppBad x) :
    warppRec x ≤ warppToll x + warppShort q := by
  by_cases v : warppDepth x ≤ q+1
  · apply le_add_of_le_of_nonneg _ (warpp_short_nn _)
    by_cases c : x%3 = 0
    · exact (warpp_rec_bound h).trans (le_add_of_nonneg_of_le (warpp_unit_nn _)
        (by rw [warppThird,ite_eq_left ⟨a,c⟩]))
    · exact le_add_of_le_of_nonneg (by rw [warppUnit,ite_eq_left (w v),warppPrice,ite_eq_right c])
        (warpp_third_nn _)
  · exact le_add_of_nonneg_of_le (warpp_toll_nn _) (warpp_short_bound h (by omega))

end CollatzConjecture.Ceiling.DistinctPathBudget

namespace CollatzConjecture.Ceiling.DistinctPathBudget
open Finset Filter Topology InvariantDensity TaoDensity PackedSurvivalBound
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


noncomputable def warppAllowance (x n : ℕ) :=
  (1 + warppRec warppFloor) *
    ((∑ i ∈ range n, warppToll (T^[i] x)) + ∑ i ∈ range n, warppShort i)

lemma warpp_skip (x k q : ℕ) :
    warppAllowance (T^[k] x) q ≤ warppAllowance x (k+q) := by
  unfold warppAllowance
  apply mul_le_mul_of_nonneg_left _ (add_nonneg zero_le_one (warpp_rec_nn _))
  apply add_le_add
  · rw [sum_range_add]
    apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => warpp_toll_nn _)
    apply le_of_eq
    exact sum_congr rfl fun i _ => by rw [add_comm k,Function.iterate_add_apply]
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => warpp_short_nn _

lemma warpp_take (x q : ℕ) :
    warppAllowance x (q+1) =
      warppAllowance (T x) q + (1+warppRec warppFloor)*(warppToll x+warppShort q) := by
  unfold warppAllowance
  rw [sum_range_succ', Function.iterate_zero_apply, sum_range_succ]
  simp only [Function.iterate_succ_apply]
  ring

lemma warpp_single_cost (h : warppFloor ≤ x) (w : warppDepth x ≤ q+1 → warppBad x) :
    2 * warppDue x + 2 * warppRec x + warppAllowance (T x) q ≤
      2 * warppRec (T x) + warppAllowance x (q+1) := by
  rw [warpp_take]
  by_cases a : x%2 = 0
  · have u : warppRec x ≤ warppRec (T x) := by
      have p : 0 < (x:ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by decide : 0 < warppFloor) h
      rw [warppRec,warppRec, warpp_even_ratio a]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [warppDue,ite_eq_left a]
    linarith only [u,mul_nonneg (add_nonneg zero_le_one (warpp_rec_nn warppFloor))
      (add_nonneg (warpp_toll_nn x) (warpp_short_nn q))]
  · have c := mul_le_mul_of_nonneg_left (warpp_unpaid h a w)
      (add_nonneg zero_le_one (warpp_rec_nn warppFloor))
    linarith only [c,warpp_odd_cost h a]

end CollatzConjecture.Ceiling.DistinctPathBudget

namespace CollatzConjecture.Ceiling.DistinctPathBudget
open Finset Filter Topology InvariantDensity TaoDensity PackedSurvivalBound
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


/-- Spend only a one-step charge when no prefix pays. The potential at
a completed block cancels the initial potential of the next one. -/
theorem warpp_spend (n x : ℕ) (h : ∀ i ≤ n, warppFloor ≤ T^[i] x) :
    2 * warppSum x n + 2 * warppRec x ≤ 2 * warppRec (T^[n] x) + warppAllowance x n := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    cases n with
    | zero => simp [warppSum,warppAllowance]
    | succ q =>
      by_cases good : ∃ k, 0 < k ∧ k ≤ q+1 ∧ warppRec x + warppSum x k ≤ warppRec (T^[k] x)
      · obtain ⟨k,u,v,w⟩ := good
        obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le v
        have g : ∀ i ≤ m, warppFloor ≤ T^[i] (T^[k] x) := by
          intro i a
          rw [← Function.iterate_add_apply]
          exact h _ (by omega)
        have b := ih m (by omega) _ g
        rw [← Function.iterate_add_apply,add_comm m k] at b
        rw [e,warpp_sum_add]
        linarith only [w,b,warpp_skip x k m]
      · have g : ∀ i ≤ q, warppFloor ≤ T^[i] (T x) := fun i a => by
          rw [← Function.iterate_succ_apply]
          exact h _ (by omega)
        have w : warppDepth x ≤ q+1 → warppBad x := by
          intro u
          exact ⟨fun i a => h i (by omega), fun i a b =>
            lt_of_not_ge (fun z => good ⟨i,a,by omega,z⟩)⟩
        have a := warpp_single_cost (x:=x) (h 0 (Nat.zero_le _)) w
        have b := ih q (by omega) _ g
        have c : warppSum x (q+1) = warppDue x + warppSum (T x) q := by
          rw [add_comm,warpp_sum_add]
          simp [warppSum]
        rw [c,Function.iterate_succ_apply]
        linarith only [a,b]

end CollatzConjecture.Ceiling.DistinctPathBudget

namespace CollatzConjecture.Ceiling.DistinctPathBudget
open Finset Filter Topology InvariantDensity TaoDensity PackedSurvivalBound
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


lemma warpp_alloc_bound (z : Set.InjOn (fun i => T^[i] x) (↑(range n) : Set ℕ)) :
    warppAllowance x n ≤ (1 + warppRec warppFloor) *
       (248482/1000000 + 36 * warppRec warppFloor) := by
  have v := warpp_unit_cost ((range n).image (fun i => T^[i] x))
  rw [sum_image z] at v
  have w : ∑ i ∈ range n, warppThird (T^[i] x) ≤ warppRec warppFloor := by
    refine le_trans (warpp_third_cost x n) ?_
    split
    · exact le_rfl
    · exact warpp_rec_nn _
  rw [warppAllowance]
  apply mul_le_mul_of_nonneg_left _ (add_nonneg zero_le_one (warpp_rec_nn _))
  simp only [warppToll,sum_add_distrib]
  linarith only [v,w,warpp_short_cost n]

/-- Every distinct segment staying at or above 2^33, including its
endpoint. The endpoint itself may repeat an earlier input. -/
theorem warpp_reciprocals
    (h : ∀ i ≤ n, 2^33 ≤ T^[i] x)
    (z : Set.InjOn (fun i => T^[i] x) (↑(range n) : Set ℕ)) :
    (∑ i ∈ range n, if T^[i] x%2 = 1 then 1/(3*(T^[i] x:ℝ)) else 0)
      < 248483/1000000 := by
  have e : (∑ i ∈ range n, if T^[i] x%2 = 1 then 1/(3*(T^[i] x:ℝ)) else 0) =
      2 * warppSum x n := by
    rw [warppSum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [warppDue,warppRec]
    split_ifs <;> first | omega | ring
  rw [e]
  have p := warpp_spend n x h
  have u := warpp_alloc_bound z
  have a := warpp_rec_bound (x:=T^[n] x) (h n le_rfl)
  have c : 2 * warppRec warppFloor + (1 + warppRec warppFloor) *
      (248482/1000000 + 36 * warppRec warppFloor) < 248483/1000000 := by
    norm_num [warppRec,warppFloor]
  linarith only [p,u,a,c,warpp_rec_nn x]

end CollatzConjecture.Ceiling.DistinctPathBudget

namespace CollatzConjecture.Ceiling.DistinctPathBudget
open Finset Filter Topology InvariantDensity TaoDensity PackedSurvivalBound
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


/-- The quarter bound on the actual odd log corrections. -/
theorem warpp_quarter
    (h : ∀ i ≤ n, 2^33 ≤ T^[i] x)
    (z : Set.InjOn (fun i => T^[i] x) (↑(range n) : Set ℕ)) :
    (∑ i ∈ range n, if T^[i] x%2 = 1 then
       Real.log (1 + 1/(3*(T^[i] x:ℝ))) else 0) < 1/4 := by
  apply lt_of_le_of_lt _ ((warpp_reciprocals h z).trans (by norm_num : (248483:ℝ)/1000000 < 1/4))
  refine sum_le_sum fun i _ => ?_
  split
  · have t := Real.log_le_sub_one_of_pos
      (show 0 < 1 + 1/(3*(T^[i] x:ℝ)) by positivity)
    linarith only [t]
  · exact le_rfl

end CollatzConjecture.Ceiling.DistinctPathBudget

namespace CollatzConjecture.Ceiling.DistinctPathBudget
open Finset Filter Topology InvariantDensity TaoDensity PackedSurvivalBound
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


def warppOdds (x n : ℕ) := #((range n).filter (fun i => T^[i] x%2 = 1))
noncomputable def warppLog (x : ℕ) :=
  if x%2 = 1 then Real.log (1 + 1/(3*(x:ℝ))) else 0
noncomputable def warppInflation (x n : ℕ) :=
  Real.exp (∑ i ∈ range n, warppLog (T^[i] x))

lemma warpp_local (a : 0 < x) :
    2 * (T x:ℝ) = 3^(if x%2 = 1 then 1 else 0 : ℕ) * x * Real.exp (warppLog x) := by
  have p : (0:ℝ) < x := by exact_mod_cast a
  rw [warppLog]
  by_cases u : x%2 = 1
  · have h : 2 * (T x:ℝ) = 3*x+1 := by exact_mod_cast T_odd (n:=x) (Nat.odd_iff.mpr u)
    rw [h,ite_eq_left u,ite_eq_left u,pow_one,Real.exp_log (by positivity)]
    field_simp
  · rw [ite_eq_right u,ite_eq_right u,pow_zero,Real.exp_zero,warpp_even_ratio (by omega)]
    ring

lemma warpp_end (h : ∀ i < n, 0 < T^[i] x) :
    (2:ℝ)^n * T^[n] x = 3^warppOdds x n * x * warppInflation x n := by
  unfold warppOdds warppInflation
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih fun i a => h i (by omega)
    rw [pow_succ, Function.iterate_succ_apply',mul_assoc,warpp_local (h n (by omega)),
        card_filter,sum_range_succ,sum_range_succ,Real.exp_add,pow_add]
    rw [card_filter] at ih
    linear_combination
      3^(if T^[n] x%2 = 1 then 1 else 0 : ℕ) * Real.exp (warppLog (T^[n] x)) * ih

end CollatzConjecture.Ceiling.DistinctPathBudget

namespace CollatzConjecture.Ceiling.DistinctPathBudget
open Finset Filter Topology InvariantDensity TaoDensity PackedSurvivalBound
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


lemma warpp_inflation
    (h : ∀ i ≤ n, 2^33 ≤ T^[i] x)
    (z : Set.InjOn (fun i => T^[i] x) (↑(range n) : Set ℕ)) :
    1 ≤ warppInflation x n ∧ warppInflation x n < 4/3 := by
  unfold warppInflation
  constructor
  · rw [Real.one_le_exp_iff]
    refine sum_nonneg fun i _ => ?_
    unfold warppLog
    split
    · exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    · exact le_rfl
  · have e : (1:ℝ)/4 ≤ Real.log (4/3) := by
      convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4/3) using 1
      norm_num
    have v := Real.exp_lt_exp.mpr ((warpp_quarter h z).trans_le e)
    rw [Real.exp_log (by norm_num : (0:ℝ) < 4/3)] at v
    exact v

/-- An arithmetic consequence for the starting and ending sites and
the two step counts. The right endpoint may equal the starting site. -/
theorem warpp_ratio
    (h : ∀ i ≤ n, 2^33 ≤ T^[i] x)
    (z : Set.InjOn (fun i => T^[i] x) (↑(range n) : Set ℕ)) :
    3^warppOdds x n * x ≤ 2^n * T^[n] x ∧
    3 * (2^n * T^[n] x) < 4 * (3^warppOdds x n * x) := by
  have a : ∀ i ≤ n, 0 < T^[i] x := fun i u =>
    lt_of_lt_of_le (by decide : 0 < 2^33) (h i u)
  have p : 0 < (x:ℝ) := by
    exact_mod_cast (show 0 < x from a 0 (Nat.zero_le _))
  have b : 0 < (3:ℝ)^warppOdds x n * x := by positivity
  have e := warpp_end (x:=x) (n:=n) fun i v => a i v.le
  obtain ⟨u,v⟩ := warpp_inflation h z
  have w : (3:ℝ)^warppOdds x n * x ≤ 2^n * T^[n] x ∧
      3 * ((2:ℝ)^n * T^[n] x) < 4 * ((3:ℝ)^warppOdds x n * x) := by
    rw [e]
    constructor
    · exact le_mul_of_one_le_right b.le u
    · linarith only [mul_lt_mul_of_pos_left v b]
  exact_mod_cast w

end CollatzConjecture.Ceiling.DistinctPathBudget
