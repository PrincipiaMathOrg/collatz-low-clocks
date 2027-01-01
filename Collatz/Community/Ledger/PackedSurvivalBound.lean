import Collatz.Community.Ledger.PairMergeRate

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
# An integer certificate for the survival sum of the reciprocal walk

For n-a502b5c98a and n-b1a892af3f with Alfred Rossi, Matthew Hart
and Sven Ullrich. This uses a different upper grid to keep the arithmetic
within kernel reduction. The levels represent powers of 25123201/25000000.
Subtract 141 on even inputs, raise by 83 to 114 on odd inputs according
to loompCuts. Discard paths once they reach zero after the first step.

* loomp_branch counts exactly the surviving shortcut residue words.
* loomp_tail bounds every finite remaining horizon by a linear potential.
* loomp_next and loomp_decode pack the population by level in radix
  2^158 and recover the count and first moment in radix 2^158-1.
* loomp_certificate evaluates 140 iterations by kernel reduction.
* loomp_survival proves the sum of the survival probabilities from
  depth 29 on is at most 503/1000, uniformly in the last depth.

This is the counting input. The comparison with a reciprocal inequality
on a distinct segment and the payment of log corrections are separate.
-/

namespace CollatzConjecture.Ceiling.PackedSurvivalBound
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


/-- The extra high bit supplies one child of each parity. -/
lemma loomp_affine (d x : ℕ) :
    ∃ v : ℕ, v%2 = 1 ∧ ∀ t : ℕ, T^[d] (x+2^d*t) = T^[d] x + v*t := by
  induction d with
  | zero => exact ⟨1,rfl,fun t => by simp⟩
  | succ d ih =>
    obtain ⟨v,hv,ht⟩ := ih
    by_cases h : T^[d] x % 2 = 0
    · refine ⟨v,hv,fun t => ?_⟩
      rw [pow_succ, mul_assoc, Function.iterate_succ_apply', ht,
          Function.iterate_succ_apply', show v*(2*t) = 2*(v*t) by ring]
      simp only [T, Nat.even_iff]
      split_ifs <;> omega
    · refine ⟨3*v,by omega,fun t => ?_⟩
      rw [pow_succ, mul_assoc, Function.iterate_succ_apply', ht,
          Function.iterate_succ_apply', show v*(2*t) = 2*(v*t) by ring, mul_assoc]
      simp only [T, Nat.even_iff]
      split_ifs <;> omega

/-- Each cut t adds another increment exactly on indices less than t
among those meeting all earlier cuts. -/
def loompRaise (k j : ℕ) : List ℕ → ℕ
  | [] => k+j
  | t::ts => if k < t then loompRaise k (j+1) ts else k+j

def loompCuts : List ℕ :=
  [850,631,528,459,408,367,333,303,277,254,233,214,197,181,166,152,
   138,126,114,103,92,82,72,63,54,45,37,29,21,14,6]

def loompOdd (k : ℕ) := loompRaise k 83 loompCuts

lemma loomp_limit (k j : ℕ) (ts : List ℕ) :
    k+j ≤ loompRaise k j ts ∧ loompRaise k j ts ≤ k+j+ts.length := by
  induction ts generalizing j with
  | nil => simp [loompRaise]
  | cons t ts ih =>
    have := ih (j+1)
    rw [loompRaise, List.length_cons]
    split <;> omega

lemma loomp_bounds (k : ℕ) : 0 < loompOdd k ∧ loompOdd k ≤ k+114 := by
  have h := loomp_limit k 83 loompCuts
  rw [show loompCuts.length = 31 by rfl] at h
  unfold loompOdd
  omega

end CollatzConjecture.Ceiling.PackedSurvivalBound

namespace CollatzConjecture.Ceiling.PackedSurvivalBound
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


/-- Index of the rounded walk. Once a path returns to zero we ignore it. -/
def loompLevel (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => if T^[d] x%2 = 0 then loompLevel x d-141 else loompOdd (loompLevel x d)

def loompAlive (x : ℕ) : ℕ → Prop
  | 0 => True
  | d+1 => loompAlive x d ∧ 0 < loompLevel x (d+1)

noncomputable def loompSet (d : ℕ) := (range (2^d)).filter (fun x => loompAlive x d)

lemma loomp_set_card (d : ℕ) : #(loompSet d) ≤ 2^d := by
  unfold loompSet
  exact (card_filter_le _ _).trans (card_range _).le

lemma loomp_level_bound (x d : ℕ) : loompLevel x d ≤ 114*d := by
  induction d with
  | zero => simp [loompLevel]
  | succ d ih =>
    have := (loomp_bounds (loompLevel x d)).2
    rw [loompLevel]
    split <;> omega

lemma loomp_lift (x d t : ℕ) :
    loompLevel (x+2^d*t) d = loompLevel x d ∧
    (loompAlive (x+2^d*t) d ↔ loompAlive x d) := by
  induction d generalizing t with
  | zero => exact ⟨rfl,Iff.rfl⟩
  | succ d ih =>
    obtain ⟨v,_,e⟩ := loomp_affine d x
    obtain ⟨u,w⟩ := ih (2*t)
    rw [pow_succ,mul_assoc]
    have h : loompLevel (x+2^d*(2*t)) (d+1) = loompLevel x (d+1) := by
      simp only [loompLevel, u, e, show v*(2*t) = 2*(v*t) by ring, Nat.add_mul_mod_self_left]
    exact ⟨h,by simp only [loompAlive,w,h]⟩

lemma loomp_residue (x d : ℕ) (h : loompAlive x d) :
    x % 2^d ∈ loompSet d := by
  have v := (loomp_lift (x%2^d) d (x/2^d)).2
  rw [Nat.mod_add_div] at v
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x (by positivity)),v.mp h⟩

end CollatzConjecture.Ceiling.PackedSurvivalBound

namespace CollatzConjecture.Ceiling.PackedSurvivalBound
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


/-- The survivor update is exactly binary branching, with the down
branch removed at levels through 141. -/
lemma loomp_branch (d : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ loompSet (d+1), f (loompLevel x (d+1)) =
    ∑ x ∈ loompSet d,
      ((if 141 < loompLevel x d then f (loompLevel x d-141) else 0) +
        f (loompOdd (loompLevel x d))) := by
  unfold loompSet
  rw [sum_filter,sum_filter, pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨v,hv,ht⟩ := loomp_affine d x
  specialize ht 1
  obtain ⟨u,w⟩ := loomp_lift x d 1
  simp only [mul_one] at ht u w
  rw [add_comm (2^d) x]
  have h := (loomp_bounds (loompLevel x d)).1
  by_cases a : T^[d] x%2 = 0
  · have c : ¬ (T^[d] x + v)%2 = 0 := by omega
    simp only [loompAlive,loompLevel,ht,u,w,a,ite_true,c,ite_false,tsub_pos_iff_lt,
      h,and_true]
    by_cases q : loompAlive x d <;> simp [q]
  · have c : (T^[d] x + v)%2 = 0 := by omega
    simp only [loompAlive,loompLevel,ht,u,w,a,ite_false,c,ite_true,tsub_pos_iff_lt,
      h,and_true]
    by_cases q : loompAlive x d <;> simp [q,add_comm]

end CollatzConjecture.Ceiling.PackedSurvivalBound

namespace CollatzConjecture.Ceiling.PackedSurvivalBound
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


noncomputable def loompCost (d : ℕ) := ∑ x ∈ loompSet d, (loompLevel x d + 141)
noncomputable def loompWeight (d : ℕ) : ℝ := (#(loompSet d):ℝ)/2^d

/-- Two children together lose at least 27 units of potential. This
also holds if the down step reaches the killing boundary. -/
lemma loomp_drift (d : ℕ) :
    loompCost (d+1) + 27 * #(loompSet d) ≤ 2 * loompCost d := by
  have e : 27 * #(loompSet d) = ∑ _x ∈ loompSet d, 27 := by simp [mul_comm]
  unfold loompCost
  rw [loomp_branch d (fun k => k+141), e, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h := (loomp_bounds (loompLevel x d)).2
  split <;> omega

lemma loomp_drift_real (d : ℕ) :
    27 * loompWeight d + 2 * loompCost (d+1) / 2^(d+1) ≤
    2 * loompCost d / (2:ℝ)^d := by
  have h : (loompCost (d+1):ℝ) + 27 * #(loompSet d) ≤ 2 * loompCost d := by
    exact_mod_cast loomp_drift d
  unfold loompWeight
  rw [pow_succ]
  field_simp
  linarith

/-- Any finite remaining horizon, hence no extrapolation of a numerical
survival curve is needed. -/
theorem loomp_tail (n m : ℕ) :
    27 * ∑ i ∈ range m, loompWeight (n+i) +
        2 * loompCost (n+m) / 2^(n+m) ≤ 2 * loompCost n / (2:ℝ)^n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,← add_assoc n]
    linarith [loomp_drift_real (n+m)]

end CollatzConjecture.Ceiling.PackedSurvivalBound

namespace CollatzConjecture.Ceiling.PackedSurvivalBound
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


/-- Low places cannot carry across the cut, even with repeated indices. -/
lemma loomp_low (g : ℕ → ℕ) (h : #S < b) (t : ℕ) :
    ∑ x ∈ S with g x < t, b^(g x) < b^t := by
  have hb : 0 < b := by omega
  cases t with
  | zero => simp
  | succ t =>
    calc
      _ ≤ ∑ _x ∈ S with g _x < t+1, b^t := by
        exact sum_le_sum fun x hx =>
          Nat.pow_le_pow_right hb (Nat.le_of_lt_succ (mem_filter.mp hx).2)
      _ = #(S.filter (fun x => g x < t+1)) * b^t := by simp
      _ < b^(t+1) := by
        rw [pow_succ']
        exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (card_filter_le _ _) h) (by positivity)

/-- Splitting a packed population is the same as splitting its index set. -/
lemma loomp_split (g : ℕ → ℕ) (S : Finset ℕ) (b t : ℕ) :
    ∑ x ∈ S, b^(g x) =
    (∑ x ∈ S with g x < t, b^(g x)) +
     b^t * ∑ x ∈ S with ¬ g x < t, b^(g x-t) := by
  rw [← sum_filter_add_sum_filter_not S (fun x => g x < t), mul_sum]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  rw [← pow_add, Nat.add_sub_of_le (le_of_not_gt (mem_filter.mp hx).2)]

lemma loomp_mod (g : ℕ → ℕ) (h : #S < b) (t : ℕ) :
    (∑ x ∈ S, b^(g x)) % b^t = ∑ x ∈ S with g x < t, b^(g x) := by
  rw [loomp_split g S b t,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (loomp_low g h t)]

lemma loomp_div (g : ℕ → ℕ) (h : #S < b) (t : ℕ) :
    (∑ x ∈ S, b^(g x)) / b^t = ∑ x ∈ S with ¬ g x < t, b^(g x-t) := by
  have hb : 0 < b := by omega
  rw [loomp_split g S b t,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (loomp_low g h t),zero_add]

end CollatzConjecture.Ceiling.PackedSurvivalBound

namespace CollatzConjecture.Ceiling.PackedSurvivalBound
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


/-- Group the odd children by the increment. -/
def loompPackOdd (b p j : ℕ) : List ℕ → ℕ
  | [] => p*b^j
  | t::ts => (p-p%b^t)*b^j + loompPackOdd b (p%b^t) (j+1) ts

lemma loomp_odd_eq (g : ℕ → ℕ) (h : #S < b) (j : ℕ) (ts : List ℕ) :
    loompPackOdd b (∑ x ∈ S, b^(g x)) j ts =
    ∑ x ∈ S, b ^ (loompRaise (g x) j ts) := by
  induction ts generalizing S j with
  | nil => simp only [loompPackOdd,loompRaise,pow_add,sum_mul]
  | cons t ts ih =>
    rw [loompPackOdd,loomp_mod g h t]
    have e : (∑ x ∈ S, b^(g x)) - (∑ x ∈ S with g x < t, b^(g x)) =
        ∑ x ∈ S with ¬ g x < t, b^(g x) := by
      rw [← sum_filter_add_sum_filter_not S (fun x => g x < t) (fun x => b^(g x)),
        Nat.add_sub_cancel_left]
    rw [e, ih (lt_of_le_of_lt (card_filter_le _ _) h),sum_mul,add_comm]
    conv_rhs => rw [← sum_filter_add_sum_filter_not S (fun x => g x < t)]
    congr 1
    · exact sum_congr rfl fun x hx => by rw [loompRaise,ite_eq_left (mem_filter.mp hx).2]
    · exact sum_congr rfl fun x hx => by rw [loompRaise,ite_eq_right (mem_filter.mp hx).2,pow_add]

lemma loomp_even_eq (g : ℕ → ℕ) (h : #S < b) :
    (∑ x ∈ S, b^(g x)) / b^142 * b =
    ∑ x ∈ S, if 141 < g x then b^(g x-141) else 0 := by
  rw [loomp_div g h 142, sum_mul, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : 141 < g x
  · rw [ite_eq_left (by omega),ite_eq_left hx,← pow_succ, show g x-142+1 = g x-141 by omega]
  · rw [ite_eq_right (by omega),ite_eq_right hx]

end CollatzConjecture.Ceiling.PackedSurvivalBound

namespace CollatzConjecture.Ceiling.PackedSurvivalBound
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


lemma loomp_first_order (a n : ℕ) :
    (1+a)^n ≡ 1+a*n [MOD a*a] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [pow_succ]
    apply (ih.mul (Nat.ModEq.refl (1+a))).trans
    rw [show (1+a*n)*(1+a) = 1+a*(n+1)+a*a*n by ring]
    exact Nat.add_mul_mod_self_left _ _ _

/-- Population and first moment are the first two places in radix b-1. -/
lemma loomp_moment (g : ℕ → ℕ) (h : #S < a) (e : ∑ x ∈ S, g x < a) :
    (∑ x ∈ S, (1+a)^(g x)) % a = #S ∧
    (∑ x ∈ S, (1+a)^(g x)) / a % a = ∑ x ∈ S, g x := by
  have ha : 0 < a := by omega
  have u : (∑ x ∈ S, (1+a)^(g x)) ≡
      ∑ x ∈ S, (1 + a * g x) [MOD a*a] :=
    Nat.ModEq.sum fun x _ => loomp_first_order a (g x)
  rw [sum_add_distrib,← mul_sum,show (∑ _x ∈ S, (1:ℕ)) = #S by simp] at u
  constructor
  · have w := u.of_dvd (dvd_mul_right a a)
    unfold Nat.ModEq at w
    rw [w, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  · unfold Nat.ModEq at u
    rw [← Nat.mod_mul_right_div_self,u,Nat.mod_mul_right_div_self,
      Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt h, zero_add,Nat.mod_eq_of_lt e]

end CollatzConjecture.Ceiling.PackedSurvivalBound

namespace CollatzConjecture.Ceiling.PackedSurvivalBound
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


def loompRadix : ℕ := 2^158
noncomputable def loompPop (d : ℕ) :=
  ∑ x ∈ loompSet d, loompRadix^(loompLevel x d)
def loompEvolve (p : ℕ) :=
  p/loompRadix^142 * loompRadix + loompPackOdd loompRadix p 83 loompCuts

lemma loomp_first : loompPop 0 = 1 := by
  simp [loompPop,loompSet,loompAlive,loompLevel]

lemma loomp_small (h : d ≤ 140) : #(loompSet d) < loompRadix-1 := by
  exact lt_of_le_of_lt ((loomp_set_card d).trans (Nat.pow_le_pow_right (by decide) h))
    (by decide +kernel)

lemma loomp_next (h : d ≤ 140) :
    loompEvolve (loompPop d) = loompPop (d+1) := by
  have t : #(loompSet d) < loompRadix := by
    have := loomp_small h
    omega
  unfold loompPop loompEvolve
  rw [loomp_odd_eq _ t, loomp_even_eq _ t, ← sum_add_distrib,
      loomp_branch d (fun k => loompRadix^k)]
  rfl

lemma loomp_decode (h : d ≤ 140) :
    loompPop d % (loompRadix-1) = #(loompSet d) ∧
    loompPop d / (loompRadix-1) % (loompRadix-1) + 141 * #(loompSet d) = loompCost d := by
  have e : ∑ x ∈ loompSet d, loompLevel x d < loompRadix-1 := by
    calc
      _ ≤ ∑ _x ∈ loompSet d, 114 * 140 := by
        exact sum_le_sum fun x _ => (loomp_level_bound x d).trans (by omega)
      _ = #(loompSet d) * (114 * 140) := by simp
      _ ≤ 2^140 * (114 * 140) := Nat.mul_le_mul_right _
        ((loomp_set_card d).trans (Nat.pow_le_pow_right (by decide) h))
      _ < _ := by decide +kernel
  obtain ⟨p,q⟩ := loomp_moment _ (loomp_small h) e
  rw [show 1+(loompRadix-1) = loompRadix by decide +kernel] at p q
  exact ⟨p,by unfold loompCost loompPop; rw [q,sum_add_distrib]; simp [mul_comm]⟩

end CollatzConjecture.Ceiling.PackedSurvivalBound

namespace CollatzConjecture.Ceiling.PackedSurvivalBound
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


/-- Scaled by 27 and by 2^140. The terminal includes the population
at depth 140 as well as a bound for the tail starting there. -/
def loompGather : ℕ → ℕ → ℕ
  | 0,p => 27*(p%(loompRadix-1)) +
      2*(p/(loompRadix-1)%(loompRadix-1) + 141*(p%(loompRadix-1)))
  | n+1,p => (if n+1 ≤ 111 then 2^(n+1)*27*(p%(loompRadix-1)) else 0) +
      loompGather n (loompEvolve p)

noncomputable def loompActive (d : ℕ) :=
  if 29 ≤ d then loompWeight d else 0

lemma loomp_first_term (h : d+(n+1) = 140) :
    (↑(if n+1 ≤ 111 then 2^(n+1)*27*(loompPop d%(loompRadix-1)) else 0):ℝ) /
      2^140 = 27 * loompActive d := by
  rw [(loomp_decode (d:=d) (by omega)).1, loompActive]
  by_cases a : n+1 ≤ 111
  · rw [ite_eq_left a,ite_eq_left (by omega),loompWeight]
    push_cast
    rw [← h,pow_add _ d (n+1)]
    field_simp
  · rw [ite_eq_right a,ite_eq_right (by omega)]
    simp

lemma loomp_read (n d : ℕ) (h : d+n = 140) :
    27 * ∑ i ∈ range n, loompActive (d+i) +
        2 * loompCost 140 / 2^140 ≤ (loompGather n (loompPop d):ℝ) / 2^140 := by
  induction n generalizing d with
  | zero =>
    rw [add_zero] at h
    subst d
    obtain ⟨p,q⟩ := loomp_decode (d:=140) le_rfl
    rw [loompGather,p,q,sum_range_zero,mul_zero,zero_add]
    push_cast
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  | succ n ih =>
    rw [loompGather,loomp_next (by omega),Nat.cast_add, add_div, loomp_first_term h,
        sum_range_succ',add_zero]
    have w : ∑ i ∈ range n, loompActive (d+(i+1)) =
        ∑ i ∈ range n, loompActive (d+1+i) :=
      sum_congr rfl fun i _ => congrArg loompActive (by omega)
    rw [w]
    linarith only [ih (d+1) (by omega)]

end CollatzConjecture.Ceiling.PackedSurvivalBound

namespace CollatzConjecture.Ceiling.PackedSurvivalBound
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


lemma loomp_active_nn (i : ℕ) : 0 ≤ loompActive i := by
  unfold loompActive loompWeight
  split <;> positivity

theorem loomp_horizon (n : ℕ) :
    27 * ∑ i ∈ range n, loompActive i ≤ (loompGather 140 1:ℝ) / 2^140 := by
  have h := loomp_read 140 0 rfl
  simp only [zero_add,loomp_first] at h
  have p := loomp_tail 140 n
  have q : ∑ i ∈ range n, loompActive (140+i) =
      ∑ i ∈ range n, loompWeight (140+i) := by
    exact sum_congr rfl fun i _ => by rw [loompActive,ite_eq_left (by omega)]
  have e : ∑ i ∈ range n, loompActive i ≤ ∑ i ∈ range (140+n), loompActive i := by
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => loomp_active_nn i
  rw [sum_range_add,q] at e
  have t : 0 ≤ 2 * loompCost (140+n) / (2:ℝ)^(140+n) := by positivity
  linarith only [h,p,e,t]

end CollatzConjecture.Ceiling.PackedSurvivalBound

namespace CollatzConjecture.Ceiling.PackedSurvivalBound
open Finset Filter Topology InvariantDensity TaoDensity PairMergeRate PairChainDescent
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


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem loomp_certificate :
    loompGather 140 1 = 18906161677793681407710622487423237351185732 := by
  decide +kernel

/-- All surviving words from date 29 on, counted with their dyadic
probabilities. The proof holds uniformly in the last date. -/
theorem loomp_survival (n : ℕ) :
    ∑ i ∈ range n, loompActive i ≤ (503:ℝ) / 1000 := by
  have h := loomp_horizon n
  rw [loomp_certificate] at h
  norm_num at h
  linarith only [h]

end CollatzConjecture.Ceiling.PackedSurvivalBound
