import Collatz.Community.Ledger.TiltedRecordUpper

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
First hard stops and the twentieth power of bit length.

The stopping rule, first minimum and previous-parent observation are
Anton Shakov's (n-980b285a20), here formalized independently from his
public post. The power 20 argument is n-b2c3b6c04a with changes to
use the project's TiltedRecordUpper.coutil_visit theorem directly.
The large numerical prefactor in the paper estimate is not asserted.

* warp_first_exists gives a hard stop by the square of the bit length.
  warpFirst.drop gives the short strict drop from every noninitial
  stop, by cancelling the previous halving.
* warpFirst.lift locates a tilted record no smaller than the stop. Its
  next n steps have tilted multiplier at most four whenever 2^n is
  at most the value at that record, even across the stopping date.
* warp_hard_tail bounds the fraction of all original callers. The
  geometric estimate uses 147 odd steps per 233 bits, with slack two.
* warp_high_summable sums 1/x on positive x whose first hard stop
  is at least (Nat.log 2 x + 1)^20. All constants for the strict
  geometric test are rational. No first-stop mass or paper bound is
  assumed.

This keeps every caller of a shared record and allows fixed dropping
terminals of positive weight. No conclusion about subsequent visits
to 1, nontrivial cycles or divergence is drawn.
-/

namespace CollatzConjecture.Ceiling.FirstHardTail
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper FourthLevelFlux
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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


/-- Anton's hard value, using the shortcut step. -/
def warpHard (z : ℕ) := ∀ n : ℕ, 2^n ≤ z → z ≤ 2*T^[n] z

def warpFirst (x t : ℕ) :=
  warpHard (T^[t] x) ∧ ∀ i < t, ¬ warpHard (T^[i] x)

/-- A minimum through the stopping date cannot occur earlier. -/
lemma warpFirst.minimum (v : warpFirst x t) {i : ℕ} (a : i ≤ t)
    (b : ∀ j ≤ t, T^[i] x ≤ T^[j] x) : i = t := by
  by_contra e
  apply v.2 i (by omega)
  intro n d
  rw [← Function.iterate_add_apply]
  rcases le_total (n+i) t with m | m
  · have := b (n+i) m
    omega
  let r := n+i-t
  have g : 2^r ≤ T^[t] x :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold r; omega : r ≤ n)).trans
      (d.trans (b _ le_rfl))
  have p := v.1 r g
  rw [← Function.iterate_add_apply,show r+t=n+i by unfold r; omega] at p
  exact (b _ le_rfl).trans p

end CollatzConjecture.Ceiling.FirstHardTail

namespace CollatzConjecture.Ceiling.FirstHardTail
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper FourthLevelFlux
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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


lemma warpFirst.le (v : warpFirst x t) (u : i ≤ t) : T^[t] x ≤ T^[i] x := by
  obtain ⟨j,a,b⟩ := exists_min_image (range (t+1)) (fun k => T^[k] x)
    (nonempty_range_iff.mpr (by omega))
  have p := v.minimum (Nat.le_of_lt_succ (mem_range.mp a)) (fun k h =>
    b k (mem_range.mpr (Nat.lt_succ_of_le h)))
  simpa only [p] using b i (mem_range.mpr (Nat.lt_succ_of_le u))

lemma warpFirst.before (v : warpFirst x t) (u : i < t) : T^[t] x < T^[i] x := by
  rcases (v.le u.le).eq_or_lt with p|p
  · have a := v.minimum u.le fun j b => p.ge.trans (v.le b)
    omega
  · exact p

lemma warpFirst.parent (v : warpFirst x (t+1)) :
    T^[t] x = 2*T^[t+1] x := by
  have b := v.before (Nat.lt_succ_self t)
  rw [Function.iterate_succ_apply'] at b ⊢
  rcases Nat.even_or_odd (T^[t] x) with g|g
  · obtain ⟨a,u⟩ := g
    rw [u, ← two_mul, T_even]
  have p := T_odd g
  omega

end CollatzConjecture.Ceiling.FirstHardTail

namespace CollatzConjecture.Ceiling.FirstHardTail
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper FourthLevelFlux
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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


/-- The immediate predecessor was nonhard. Cancelling its initial halving
    forces a strict drop from the receiving terminal. -/
theorem warpFirst.drop (v : warpFirst x (t+1)) :
    ∃ i : ℕ, 2^i ≤ T^[t+1] x ∧ T^[i] (T^[t+1] x) < T^[t+1] x := by
  have b := v.2 t (Nat.lt_succ_self t)
  unfold warpHard at b
  push Not at b
  obtain ⟨i,p,q⟩ := b
  cases i with
  | zero => simp only [Function.iterate_zero_apply] at q; omega
  | succ i =>
    rw [pow_succ,v.parent] at p
    have d : T^[i+1] (T^[t] x) = T^[i] (T^[t+1] x) := by
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply']
    rw [d,v.parent] at q
    exact ⟨i,by omega,by omega⟩

end CollatzConjecture.Ceiling.FirstHardTail

namespace CollatzConjecture.Ceiling.FirstHardTail
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper FourthLevelFlux
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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


lemma warp_hard_deadline (u : x < 2^k) :
    ∃ t ≤ k^2, warpHard (T^[t] x) := by
  induction k generalizing x with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    rw [Function.iterate_zero_apply]
    intro n _
    norm_num at u
    omega
  | succ k ih =>
    by_cases h : warpHard x
    · exact ⟨0, Nat.zero_le _,h⟩
    unfold warpHard at h
    push Not at h
    obtain ⟨i,p,q⟩ := h
    have d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (p.trans_lt u)
    obtain ⟨j,b,v⟩ := ih (x:=T^[i] x) (by rw [pow_succ] at u; omega)
    rw [← Function.iterate_add_apply] at v
    exact ⟨j+i, by rw [add_sq]; omega, v⟩

theorem warp_first_exists (u : x < 2^k) : ∃ t ≤ k^2, warpFirst x t := by
  obtain ⟨t,c,d⟩ := warp_hard_deadline u
  have a : ∃ i : ℕ, warpHard (T^[i] x) := ⟨t,d⟩
  exact ⟨Nat.find a, (Nat.find_min' a d).trans c, Nat.find_spec a,
    fun _ e => Nat.find_min a e⟩

end CollatzConjecture.Ceiling.FirstHardTail

namespace CollatzConjecture.Ceiling.FirstHardTail
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper FourthLevelFlux
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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


noncomputable def warpWeight (C : ℝ) (x n : ℕ) :=
  C^n * coutilR n (shortcutOddCount n x)

lemma warpWeight_pos (a : 0 < C) (x n : ℕ) : 0 < warpWeight C x n :=
  mul_pos (pow_pos a _) (coutil_pos ..)

lemma warpWeight_add (C : ℝ) (x i n : ℕ) :
    warpWeight C x (i+n) = warpWeight C x i * warpWeight C (T^[i] x) n := by
  unfold warpWeight
  rw [pow_add, shortcutOddCount_add, coutil_add]
  exact mul_mul_mul_comm _ _ _ _

lemma warpWeight_path (c : 0 < C)
    (a : ∀ i ≤ t, warpWeight C x i ≤ warpWeight C x t) : CoutilPath C t x := by
  intro i h
  have b := a i h
  unfold warpWeight at b
  apply le_of_mul_le_mul_left _ (pow_pos c i)
  rwa [← mul_assoc,← pow_add,Nat.add_sub_of_le h]

lemma warp_peak_exists (c : 0 < C) (x t : ℕ) :
    ∃ i ≤ t, CoutilPath C i x ∧ ∀ j ≤ t-i, warpWeight C (T^[i] x) j ≤ 1 := by
  obtain ⟨i,u,v⟩ := exists_max_image (range (t+1)) (warpWeight C x)
    (nonempty_range_iff.mpr (by omega))
  have a : i ≤ t := Nat.le_of_lt_succ (mem_range.mp u)
  refine ⟨i,a,warpWeight_path c (fun j b => v j (mem_range.mpr (by omega))),?_⟩
  intro j b
  have g := v (i+j) (mem_range.mpr (by omega))
  rw [warpWeight_add] at g
  apply le_of_mul_le_mul_left _ (warpWeight_pos c x i)
  rwa [mul_one]

end CollatzConjecture.Ceiling.FirstHardTail

namespace CollatzConjecture.Ceiling.FirstHardTail
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper FourthLevelFlux
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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


lemma warpHard.four (w : warpHard z) (u : 2^n ≤ z) :
    coutilR n (shortcutOddCount n z) ≤ 4 := by
  have v := w n u
  have b := (shortcut_affine_bounds z n).2
  rw [odds_count] at b
  have p : 0 < z := (by positivity : 0 < 2^n).trans_le u
  have e : 2^n ≤ 4*3^shortcutOddCount n z := by
    apply Nat.le_of_mul_le_mul_right _ p
    calc
      _ ≤ 2^n*(2*T^[n] z) := Nat.mul_le_mul_left _ v
      _ = 2*(2^n*T^[n] z) := by ring
      _ ≤ 2*(3^shortcutOddCount n z*(z+2^n)) := Nat.mul_le_mul_left _ b
      _ ≤ 2*(3^shortcutOddCount n z*(z+z)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  rw [coutilR,div_le_iff₀ (by positivity)]
  exact_mod_cast e

lemma warpHard.bridge (w : warpHard (T^[l] y)) (c : 0 < C) (d : C ≤ 1)
    (u : ∀ j ≤ l, warpWeight C y j ≤ 1) (v : 2^n ≤ y) :
    warpWeight C y n ≤ 4 := by
  rcases le_total n l with h|h
  · exact (u n h).trans (by norm_num)
  have f : 2^(n-l) ≤ T^[l] y := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^l by positivity)
    rw [← pow_add,Nat.add_sub_of_le h]
    exact v.trans (lower_clock y l)
  have j : warpWeight C (T^[l] y) (n-l) ≤ 4 :=
    (mul_le_of_le_one_left (coutil_pos ..).le (pow_le_one₀ c.le d)).trans (w.four f)
  conv_lhs => rw [← Nat.add_sub_of_le h,warpWeight_add]
  exact (mul_le_of_le_one_left (warpWeight_pos c _ _).le (u _ le_rfl)).trans j

end CollatzConjecture.Ceiling.FirstHardTail

namespace CollatzConjecture.Ceiling.FirstHardTail
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper FourthLevelFlux
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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


/-- Each first hard stop has an earlier (possibly equal) record of at
    least the same size, with a large odd count at every binary scale. -/
theorem warpFirst.lift (v : warpFirst x t) (c : 0 < C) (d : C ≤ 1) :
    ∃ y : ℕ, T^[t] x ≤ y ∧ CoutilVisit C y x ∧
      ∀ n : ℕ, 2^n ≤ y → warpWeight C y n ≤ 4 := by
  obtain ⟨i,a,b,h⟩ := warp_peak_exists c x t
  refine ⟨T^[i] x, v.le a, ⟨i,rfl,b⟩,?_⟩
  have u : warpHard (T^[t-i] (T^[i] x)) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel a]
    exact v.1
  exact fun _ e => u.bridge c d h e

end CollatzConjecture.Ceiling.FirstHardTail

namespace CollatzConjecture.Ceiling.FirstHardTail
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper FourthLevelFlux
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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


noncomputable def warpSlow : ℝ := 99999/100000

noncomputable def warpRate : ℝ := (27/20)^233 / (17/10)^147

lemma warpSlow_ok : CoutilSlope warpSlow := by
  constructor <;> norm_num [warpSlow]

lemma warpSlow_pow : (3:ℝ)^147 ≤ (2*warpSlow)^233 := by
  norm_num [warpSlow]

lemma warpRate_pos : 0 < warpRate := by
  unfold warpRate
  positivity

lemma warpRate_power : (2:ℝ)^233 * warpRate^20 < 1 := by
  have n : (2:ℕ)^233 * (27^233 * 10^147)^20 < (20^233 * 17^147)^20 :=
    by decide +kernel
  have u : warpRate = ((27:ℝ)^233 * 10^147)/(20^233 * 17^147) := by
    rw [warpRate, div_pow, div_pow, div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
  rw [u,div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
  norm_cast

end CollatzConjecture.Ceiling.FirstHardTail

namespace CollatzConjecture.Ceiling.FirstHardTail
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper FourthLevelFlux
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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
lemma warpRate_small : warpRate < 1 := by
  by_contra! h
  exact (not_le_of_gt warpRate_power) (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ h))

lemma warp_many_odds (h : warpWeight warpSlow y (233*m) ≤ 4) :
    147*m ≤ shortcutOddCount (233*m) y + 2 := by
  have e : (3:ℝ)^(147*m) ≤ 3^(shortcutOddCount (233*m) y + 2) := by
    refine le_trans (b:=((2*warpSlow)^233)^m) ?_ ?_
    · rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) warpSlow_pow m
    rw [← pow_mul, mul_pow, pow_add]
    rw [warpWeight,coutilR,← mul_div_assoc,div_le_iff₀ (by positivity)] at h
    linarith only [h,show (0:ℝ) ≤ 3^shortcutOddCount (233*m) y by positivity]
  exact (pow_le_pow_iff_right₀ (show (1:ℝ)<3 by norm_num)).mp e

end CollatzConjecture.Ceiling.FirstHardTail

namespace CollatzConjecture.Ceiling.FirstHardTail
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper FourthLevelFlux
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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


def warpBlock (m : ℕ) := 2^(233*m)

noncomputable def warpSites (m : ℕ) :=
  (Ico (warpBlock m) (warpBlock (m+1))).filter fun y =>
    147*m ≤ shortcutOddCount (233*m) y + 2

lemma warpBlock_succ (m : ℕ) : warpBlock (m+1) = warpBlock m * 2^233 := by
  rw [warpBlock,warpBlock,Nat.mul_succ,pow_add]

lemma warpBlock_pos (m : ℕ) : 0 < warpBlock m := by
  unfold warpBlock
  positivity

lemma warpBlock_le (m : ℕ) : (2:ℕ)^m ≤ warpBlock m :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m ≤ 233*m)

lemma warpSites_mgf (m : ℕ) :
    ((warpSites m).card:ℝ)*(17/10)^(147*m) ≤
      (2:ℝ)^233 * (27/10)^(233*m) * (17/10)^2 := by
  have b : warpSites m ⊆ range (2^(233*m)*2^233) := by
    intro y e
    have d := (mem_Ico.mp (mem_filter.mp e).1).2
    rw [warpBlock_succ] at d
    exact mem_range.mpr d
  have v (y : ℕ) (u : y ∈ warpSites m) :
      (17/10:ℝ)^(147*m) ≤ (17/10:ℝ)^shortcutOddCount (233*m) y * (17/10)^2 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (mem_filter.mp u).2
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum v).trans ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg b (fun _ _ _ => by positivity)).trans ?_
  rw [sum_shortcutOddCount_pow_dyadic,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    show (1:ℝ)+17/10=27/10 by norm_num]

end CollatzConjecture.Ceiling.FirstHardTail

namespace CollatzConjecture.Ceiling.FirstHardTail
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper FourthLevelFlux
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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


noncomputable def warpLoss : ℝ := (2:ℝ)^233 * (17/10)^2

lemma warpLoss_pos : 0 < warpLoss := by
  unfold warpLoss
  positivity

lemma warpRate_scale (m : ℕ) :
    (warpBlock m:ℝ) * warpRate^m * (17/10)^(147*m) = (27/10)^(233*m) := by
  rw [warpBlock,Nat.cast_pow,Nat.cast_ofNat,warpRate,div_pow,← pow_mul,
    ← pow_mul, mul_div_assoc', div_mul_cancel₀ _ (by positivity),← mul_pow]
  norm_num

lemma warpSites_card (m : ℕ) : ((warpSites m).card:ℝ) ≤
    warpLoss * ((warpBlock m:ℝ)*warpRate^m) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (17/10:ℝ)^(147*m))
  rw [mul_assoc,warpRate_scale,warpLoss,mul_right_comm]
  exact warpSites_mgf m

end CollatzConjecture.Ceiling.FirstHardTail

namespace CollatzConjecture.Ceiling.FirstHardTail
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper FourthLevelFlux
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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


noncomputable def warpCallers (N y : ℕ) :=
  (Icc 1 N).filter (CoutilVisit warpSlow y)

noncomputable def warpGroup (N m : ℕ) :=
  (warpSites m).biUnion (warpCallers N)

lemma warpCallers_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ N y : ℕ, 0 < y →
      ((warpCallers N y).card:ℝ)*y ≤ B*N := by
  obtain ⟨B,h,b⟩ := coutil_visit warpSlow_ok
  exact ⟨B,h, fun N y a => b N y a _ (filter_subset ..) (fun _ q => (mem_filter.mp q).2)⟩

lemma warpGroup_card (a : 0 < B)
    (b : ∀ N y : ℕ, 0 < y → ((warpCallers N y).card:ℝ)*y ≤ B*N) (N m : ℕ) :
    ((warpGroup N m).card:ℝ) ≤ warpLoss*B*N*warpRate^m := by
  have p := warpBlock_pos m
  have g : (0:ℝ) < warpBlock m := by exact_mod_cast p
  have f (y : ℕ) (u : y ∈ warpSites m) :
      ((warpCallers N y).card:ℝ)*(warpBlock m:ℝ) ≤ B*N := by
    have d := (mem_Ico.mp (mem_filter.mp u).1).1
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr d)
      (Nat.cast_nonneg _)).trans (b N y (p.trans_le d))
  apply le_of_mul_le_mul_right _ g
  refine le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (card_biUnion_le (s:=warpSites m) (t:=warpCallers N))) g.le) ?_
  rw [Nat.cast_sum,sum_mul]
  refine (sum_le_sum f).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (warpSites_card m) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.FirstHardTail

namespace CollatzConjecture.Ceiling.FirstHardTail
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper FourthLevelFlux
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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


lemma warpBlock_index (p : warpBlock k ≤ y) :
    ∃ i : ℕ, warpBlock (k+i) ≤ y ∧ y < warpBlock (k+i+1) := by
  have b : ∃ i : ℕ, y < warpBlock (k+i+1) := by
    refine ⟨y, ?_⟩
    exact (lt_trans (by omega : y < k+y+1) Nat.lt_two_pow_self).trans_le (warpBlock_le _)
  let i := Nat.find b
  refine ⟨i,?_,Nat.find_spec b⟩
  rcases Nat.eq_zero_or_pos i with u|u
  · simpa only [u,Nat.add_zero] using p
  have q : ¬ y < warpBlock (k+(i-1)+1) := Nat.find_min b (m:=i-1)
    (show i-1 < i by omega)
  rw [show k+(i-1)+1=k+i by omega] at q
  exact le_of_not_gt q

lemma warpFirst.cover (h : warpFirst x t) (u : x ∈ Icc 1 N) (b : warpBlock k ≤ T^[t] x) :
    ∃ i : ℕ, x ∈ warpGroup N (k+i) := by
  obtain ⟨y,c,e,f⟩ := h.lift warpSlow_ok.pos warpSlow_ok.short.le
  obtain ⟨i,a,d⟩ := warpBlock_index (b.trans c)
  refine ⟨i,mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_Ico.mpr ⟨a,d⟩,?_⟩,mem_filter.mpr ⟨u,e⟩⟩⟩
  exact warp_many_odds (f _ a)

end CollatzConjecture.Ceiling.FirstHardTail

namespace CollatzConjecture.Ceiling.FirstHardTail
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper FourthLevelFlux
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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
lemma warpRate_sum (v : 0 ≤ X) (k L : ℕ) :
    (∑ i ∈ range L, X * warpRate^(k+i)) ≤ X * warpRate^k * (1/(1-warpRate)) := by
  have p := warpRate_pos
  simp_rw [pow_add,← mul_assoc,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have f := sub_pos.mpr warpRate_small
  rw [le_div_iff₀ f,show 1-warpRate= -(warpRate-1) by ring,mul_neg,geom_sum_mul]
  linarith only [pow_pos p L]

set_option maxRecDepth 4096 in
/-- Every finite collection of original callers is counted, with no bound
    on the first arrival time and no restriction on sharing the same stop. -/
theorem warp_hard_tail :
    ∃ B : ℝ, 0 < B ∧ ∀ (k N : ℕ) (S : Finset ℕ), S ⊆ Icc 1 N →
      (∀ x ∈ S, ∃ t, warpFirst x t ∧ warpBlock k ≤ T^[t] x) →
      (S.card:ℝ) ≤ B*N*warpRate^k := by
  obtain ⟨B,h,b⟩ := warpCallers_bound
  have p := warpLoss_pos
  have y := sub_pos.mpr warpRate_small
  refine ⟨warpLoss*B*(1/(1-warpRate)),by positivity,?_⟩
  intro k N S u v
  have f : ∀ᶠ L in atTop, ∀ x ∈ S, ∃ i < L, x ∈ warpGroup N (k+i) := by
    refine (eventually_all_finset S).mpr ?_
    intro x a
    obtain ⟨t,q,r⟩ := v x a
    obtain ⟨i,d⟩ := q.cover (u a) r
    filter_upwards [eventually_gt_atTop i] with L l
    exact ⟨i,l,d⟩
  obtain ⟨L,g⟩ := f.exists
  · have c : S ⊆ (range L).biUnion (fun i => warpGroup N (k+i)) := by
      intro x a
      obtain ⟨i,d,e⟩ := g x a
      exact mem_biUnion.mpr ⟨i,mem_range.mpr d,e⟩
    refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr
      ((card_le_card c).trans card_biUnion_le)) ?_
    rw [Nat.cast_sum]
    refine le_trans (sum_le_sum (fun i _ => warpGroup_card h b N (k+i))) ?_
    exact (warpRate_sum (by positivity) k L).trans (le_of_eq (by ring))

end CollatzConjecture.Ceiling.FirstHardTail

namespace CollatzConjecture.Ceiling.FirstHardTail
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper FourthLevelFlux
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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


/-- Threshold in bit length. The endpoint is allowed to be shared. -/
def warpHigh (x : ℕ) :=
  0 < x ∧ ∃ t, warpFirst x t ∧ (Nat.log 2 x+1)^20 ≤ T^[t] x

def WarpDensity (P : ℕ → Prop) (B : ℝ) :=
  ∀ (m N : ℕ) (S : Finset ℕ), S ⊆ Icc 1 N →
    (∀ x ∈ S, P x ∧ warpBlock m ≤ Nat.log 2 x+1) →
    (S.card:ℝ) ≤ B*N*(warpRate^20)^m

lemma warpBlock_exp (m : ℕ) : warpBlock (20*m) = (warpBlock m)^20 := by
  rw [warpBlock,warpBlock,← pow_mul,show 233*(20*m)=233*m*20 by ring]

set_option maxRecDepth 4096 in
theorem warp_high_density : ∃ B, 0 < B ∧ WarpDensity warpHigh B := by
  obtain ⟨B,h,b⟩ := warp_hard_tail
  refine ⟨B,h,?_⟩
  intro m N S u v
  rw [← pow_mul]
  apply b _ _ _ u
  intro x a
  obtain ⟨⟨_,t,d,e⟩,f⟩ := v x a
  exact ⟨t,d,(warpBlock_exp m).le.trans ((Nat.pow_le_pow_left f _).trans e)⟩

lemma warpBlock_group (n : ℕ) :
    warpBlock (Nat.log (2^233) (n+1)) ≤ n+1 ∧
    n+1 < warpBlock (Nat.log (2^233) (n+1)+1) := by
  simp only [warpBlock,pow_mul]
  exact ⟨Nat.pow_log_le_self _ (by omega),Nat.lt_pow_succ_log_self (by decide) _⟩

end CollatzConjecture.Ceiling.FirstHardTail

namespace CollatzConjecture.Ceiling.FirstHardTail
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper FourthLevelFlux
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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
lemma WarpDensity.price (b : WarpDensity P B) (h : warpBlock m ≤ n+1)
    (s : ∀ x ∈ S, P x ∧ 0 < x ∧ Nat.log 2 x = n) :
    ∑ x ∈ S, 1/(x:ℝ) ≤ 2*B*(warpRate^20)^m := by
  have p (x : ℕ) (u : x ∈ S) : 2^n ≤ x ∧ x ≤ 2^(n+1) := by
    obtain ⟨_,v,q⟩ := s x u
    rw [← q]
    exact ⟨Nat.pow_log_le_self _ v.ne', (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le⟩
  have d := b m (2^(n+1)) S
    (fun x u => mem_Icc.mpr ⟨(s x u).2.1,(p x u).2⟩)
    (fun x u => ⟨(s x u).1,by rw [(s x u).2.2]; exact h⟩)
  have f (x : ℕ) (u : x ∈ S) : 1/(x:ℝ) ≤ 1/(2:ℝ)^n :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (p x u).1)
  refine (sum_le_sum f).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc, mul_one,div_le_iff₀ (by positivity)]
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ (2:ℝ) n] at d
  exact d.trans (le_of_eq (by ring))

end CollatzConjecture.Ceiling.FirstHardTail

namespace CollatzConjecture.Ceiling.FirstHardTail
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper FourthLevelFlux
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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


noncomputable def warpCost : ℝ := (2:ℝ)^233 * warpRate^20

set_option maxRecDepth 4096 in
lemma WarpDensity.band (b : WarpDensity P B) (a : 0 < B)
    (s : ∀ x ∈ S, P x ∧ 0 < x ∧
      Nat.log (2^233) (Nat.log 2 x+1) = m) :
    ∑ x ∈ S, 1/(x:ℝ) ≤ (2:ℝ)^233*(2*B)*warpCost^m := by
  have g (x : ℕ) (u : x ∈ S) :
      warpBlock m ≤ Nat.log 2 x+1 ∧ Nat.log 2 x+1 < warpBlock (m+1) := by
    simpa only [(s x u).2.2] using warpBlock_group (Nat.log 2 x)
  let A := S.image (Nat.log 2)
  have f : A ⊆ range (warpBlock (m+1)) := by
    intro n e
    obtain ⟨x,u,rfl⟩ := mem_image.mp e
    exact mem_range.mpr (lt_trans (Nat.lt_succ_self _) (g x u).2)
  have p := warpRate_pos
  rw [← sum_fiberwise_of_maps_to (t:=A) (g:=Nat.log 2)
    (fun x u => mem_image_of_mem _ u)]
  refine le_trans (sum_le_card_nsmul A _ (2*B*(warpRate^20)^m) ?_) ?_
  · intro n u
    obtain ⟨x,v,rfl⟩ := mem_image.mp u
    refine b.price (g x v).1 ?_
    intro z h
    obtain ⟨i,j⟩ := mem_filter.mp h
    exact ⟨(s z i).1,(s z i).2.1,j⟩
  · rw [nsmul_eq_mul]
    have w : (A.card:ℝ) ≤ warpBlock (m+1) :=
      Nat.cast_le.mpr ((card_le_card f).trans_eq (card_range _))
    refine le_trans (mul_le_mul_of_nonneg_right w (by positivity)) ?_
    rw [warpBlock,warpCost,Nat.cast_pow,Nat.cast_ofNat,Nat.mul_succ,
      pow_add (2:ℝ) (233*m), pow_mul (2:ℝ) 233, mul_pow]
    exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.FirstHardTail

namespace CollatzConjecture.Ceiling.FirstHardTail
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper FourthLevelFlux
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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
lemma WarpDensity.summable (b : WarpDensity P B) (a : 0 < B)
    (p : ∀ x : ℕ, P x → 0 < x) :
    Summable (fun x : ℕ => if P x then 1/(x:ℝ) else 0) := by
  have v := warpRate_pos
  have w : 0 ≤ warpCost := by unfold warpCost; positivity
  have z : warpCost < 1 := warpRate_power
  let f := fun m : ℕ => (2:ℝ)^233*(2*B)*warpCost^m
  have h : Summable f :=
    (summable_geometric_of_lt_one w z).mul_left _
  apply summable_of_sum_le (c:=∑' m, f m)
  · intro x
    exact ite_nonneg (by positivity) le_rfl
  intro S
  let J := fun x => Nat.log (2^233) (Nat.log 2 x+1)
  let A := (S.filter P).image J
  rw [← sum_filter,← sum_fiberwise_of_maps_to (t:=A) (g:=J)
    (fun x u => mem_image_of_mem _ u)]
  refine le_trans ?_ (h.sum_le_tsum A (fun m _ => by unfold f; positivity))
  refine sum_le_sum fun m _ => b.band a ?_
  intro x u
  obtain ⟨i,j⟩ := mem_filter.mp u
  have d := (mem_filter.mp i).2
  exact ⟨d,p x d,j⟩

/-- On all positive starts, those whose first hard value reaches
    the twentieth power of their bit length have finite reciprocal sum. -/
theorem warp_high_summable :
    Summable (fun x : ℕ => if warpHigh x then 1/(x:ℝ) else 0) := by
  obtain ⟨B,h,b⟩ := warp_high_density
  exact b.summable h (fun _ q => q.1)

end CollatzConjecture.Ceiling.FirstHardTail
