import Collatz.Community.Ledger.DescentSquareTail
import Collatz.Ledger.SignedShortcutClock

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
# Bounded change of clock at the first locally retained site

The deterministic part of n-42a6b1e1af. Use the local comparison of
Matthew Hart and Plasma AI, the community shortcut odd count and its
full dyadic moment. A shortcut launch is in the lower half of ceiling
H. For b = floor(log_3(H/2))+1, late means that more than b odd inputs
precede or produce the first exit, or that there is no exit.

* early_square_layer bounds the scaled inverse-square sum by 64 at
  each clock value through b. Even launches and previously exited paths
  are allowed in this upper estimate.
* chino_cover uses the first tilted minimum through the exit. It
  supplies an early terminal site even if the global first retained
  site comes after the exit. The probe fits before any exit that
  still requires more than b odd inputs.
* first_exit_restart_loss and first_exit_restart control the excess
  from restarting the clock. Each launch keeps its own weight. The
  remaining sum over locally retained sites is not bounded here.

This proof only uses the estimate that the last shortcut endpoint
is at most H. With final input u at most H/2, the sharper upper is
3H/4 + 1/2 as pointed out by DreamingOfClouds.
-/

namespace CollatzConjecture.Ceiling.FirstExitRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

variable {W₀ : ℕ → ℕ → Prop}

/-- Extract a single coefficient from the project's full dyadic moment. -/
theorem chino_card (t j m : ℕ) :
    ((range (2^t*m)).filter (fun x => shortcutOddCount t x = j)).card =
    m*t.choose j := by
  have p := congrArg (Polynomial.lcoeff ℕ j)
    (sum_shortcutOddCount_pow_dyadic (Polynomial.X : Polynomial ℕ) t m)
  rw [map_nsmul] at p
  simp only [Polynomial.lcoeff_apply,Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow,
    Polynomial.coeff_one_add_X_pow,Nat.cast_id,smul_eq_mul] at p
  simpa only [eq_comm (a:=j),← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using p

noncomputable def chinoWeight (t j : ℕ) : ℝ := (t.choose j:ℝ)*3^j/4^t

lemma chino_rec (t j : ℕ) :
    chinoWeight (t+1) (j+1) = 3/4*chinoWeight t j + 1/4*chinoWeight t (j+1) := by
  unfold chinoWeight
  rw [Nat.choose_succ_succ,pow_succ,pow_succ,Nat.cast_add]
  ring

end CollatzConjecture.Ceiling.FirstExitRestartLoss

namespace CollatzConjecture.Ceiling.FirstExitRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

variable {W₀ : ℕ → ℕ → Prop}

/-- The factor 4/3 includes even launches and possible trailing zeroes.
No disjointness among the time slices is needed. -/
theorem chino_renewal (n j : ℕ) :
    ∑ t ∈ range n, chinoWeight t j ≤ 4/3 := by
  induction n generalizing j with
  | zero => rw [range_zero,sum_empty]; norm_num
  | succ n ih =>
    rw [sum_range_succ']
    cases j with
    | zero =>
      have e (i : ℕ) : chinoWeight (i+1) 0 = 1/4 * chinoWeight i 0 := by
        simp [chinoWeight,pow_succ]
      have z : chinoWeight 0 0 = 1 := by norm_num [chinoWeight]
      simp_rw [z,e,← mul_sum]
      linarith [ih 0]
    | succ j =>
      have z : chinoWeight 0 (j+1) = 0 := by simp [chinoWeight]
      simp_rw [z,add_zero,chino_rec,sum_add_distrib,← mul_sum]
      linarith [ih j,ih (j+1)]

end CollatzConjecture.Ceiling.FirstExitRestartLoss

namespace CollatzConjecture.Ceiling.FirstExitRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

variable {W₀ : ℕ → ℕ → Prop}

/-- Moving all the halvings before the odd steps gives an upper bound
for the affine correction. Keep this in natural numbers. -/
theorem chino_affine (t x : ℕ) :
    2^t * (shortcutStep^[t] x + 1) ≤
      3^shortcutOddCount t x * (x + 2^(t-shortcutOddCount t x)) := by
  induction t with
  | zero => simp [shortcutOddCount]
  | succ t ih =>
    let j := shortcutOddCount t x
    let y := shortcutStep^[t] x
    have d : j ≤ t := shortcutOddCount_le t x
    have e : shortcutOddCount (t+1) x = j + (if Even y then 0 else 1) := by
      rw [shortcutOddCount_add]
      simp [shortcutOddCount,j,y]
    change 2^t * (y+1) ≤ 3^j * (x + 2^(t-j)) at ih
    rw [e,Function.iterate_succ_apply']
    by_cases h : Even y
    · rw [ite_eq_left h,add_zero,show t+1-j=(t-j)+1 by omega,pow_succ,pow_succ]
      have m : 2^t ≤ 3^j * 2^(t-j) := calc
        _ = 2^j * 2^(t-j) := by rw [← pow_add,Nat.add_sub_of_le d]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) j)
      have v : 2*(shortcutStep y+1) = y+2 := by
        rw [shortcutStep,ite_eq_left h]
        rw [Nat.even_iff] at h
        omega
      change 2^t*2*(shortcutStep y+1) ≤ _
      rw [mul_assoc,v]
      linarith only [ih,m]
    rw [ite_eq_right h,Nat.add_sub_add_right,pow_succ,pow_succ]
    have v : 2*(shortcutStep y+1) = 3*(y+1) := by
      rw [shortcutStep,ite_eq_right h]
      rw [Nat.even_iff] at h
      omega
    change 2^t*2*(shortcutStep y+1) ≤ _
    rw [mul_assoc,v]
    linarith only [ih]

end CollatzConjecture.Ceiling.FirstExitRestartLoss

namespace CollatzConjecture.Ceiling.FirstExitRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

variable {W₀ : ℕ → ℕ → Prop}

lemma chino_small (h : 12 ≤ H) (l : 2*3^j ≤ 3*H) : 4*3^j ≤ H*2^j := by
  by_cases d : j < 3
  · interval_cases j <;> norm_num <;> omega
  have v : 8 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ j by omega)
  exact (show 4*3^j ≤ H*8 by omega).trans (Nat.mul_le_mul_left H v)

/-- Overcount by requiring a visit to the slab only at the given date.
This is enough to bound any subset of first exits. -/
def ChinoVisit (H t j x : ℕ) : Prop :=
  shortcutOddCount t x = j ∧ H < 2*shortcutStep^[t] x ∧ shortcutStep^[t] x ≤ H

lemma chino_window (h : 12 ≤ H) (l : 2*3^j ≤ 3*H) (v : ChinoVisit H t j x) :
    H*2^t ≤ 4*3^j*x ∧ x < 2^t*(H/3^j+1) := by
  obtain ⟨e,a,b⟩ := v
  constructor
  · have c := chino_affine t x
    rw [e] at c
    have d := shortcutOddCount_le t x
    rw [e] at d
    have z := Nat.mul_le_mul_right (2^(t-j)) (chino_small h l)
    rw [mul_assoc H,← pow_add,Nat.add_sub_of_le d] at z
    have r := Nat.mul_le_mul_left (2^t) a.le
    linarith only [c,z,r,Nat.zero_le (2^t)]
  have z := shortcutSlope_mul_le_shortcutIterate t x
  rw [shortcutSlope_eq_three_pow,e] at z
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (3^j))
  refine lt_of_le_of_lt (z.trans (Nat.mul_le_mul_left _ b)) ?_
  have p := Nat.mod_lt H (by positivity : 0 < 3^j)
  have f : H < 3^j*(H/3^j+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_add_div H (3^j)
    omega
  exact (Nat.mul_lt_mul_of_pos_left f (by positivity : 0 < 2^t)).trans_eq (by ring)

end CollatzConjecture.Ceiling.FirstExitRestartLoss

namespace CollatzConjecture.Ceiling.FirstExitRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

variable {W₀ : ℕ → ℕ → Prop}

lemma chino_item (h : 12 ≤ H) (l : 2*3^j ≤ 3*H) (v : ChinoVisit H t j x) :
    (1:ℝ)/(x:ℝ)^2 ≤ (4*3^j)^2/((H:ℝ)^2*4^t) := by
  have g : (H:ℝ)*2^t ≤ 4*3^j*x := by exact_mod_cast (chino_window h l v).1
  have a : 0 < (H:ℝ) := by exact_mod_cast (by omega : 0 < H)
  have z : 0 < x := by
    by_contra! e
    rw [show x=0 by omega,Nat.cast_zero,mul_zero] at g
    exact (by positivity : 0 < (H:ℝ)*2^t).not_ge g
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,show (4:ℝ)^t=(2^t)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num,
    ← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) g _

lemma chino_blocks (h : 12 ≤ H) (l : 2*3^j ≤ 3*H)
    (v : ∀ x ∈ S, ChinoVisit H t j x) :
    (S.card:ℝ)*3^j ≤ 3*H*t.choose j := by
  have z : S ⊆ (range (2^t*(H/3^j+1))).filter (fun x => shortcutOddCount t x = j) := by
    intro x e
    exact mem_filter.mpr ⟨mem_range.mpr (chino_window h l (v x e)).2,(v x e).1⟩
  have f := card_le_card z
  rw [chino_card] at f
  have g : (H/3^j+1)*3^j ≤ 3*H := by
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self H (3^j)
    omega
  have e : S.card*3^j ≤ 3*H*t.choose j := calc
    _ ≤ _ := Nat.mul_le_mul_right _ f
    _ = (H/3^j+1)*3^j*t.choose j := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ g
  exact_mod_cast e

end CollatzConjecture.Ceiling.FirstExitRestartLoss

namespace CollatzConjecture.Ceiling.FirstExitRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

variable {W₀ : ℕ → ℕ → Prop}

lemma chino_cost (h : 12 ≤ H) (l : 2*3^j ≤ 3*H)
    (v : ∀ x ∈ S, ChinoVisit H t j x) :
    baftMass S ≤ 48 / (H:ℝ) * chinoWeight t j := by
  have a : 0 < (H:ℝ) := by exact_mod_cast (by omega : 0 < H)
  unfold baftMass
  refine le_trans (sum_le_sum (fun x e => chino_item h l (v x e))) ?_
  rw [sum_const,nsmul_eq_mul,chinoWeight]
  calc
    _ = ((S.card:ℝ)*3^j) * (16*3^j/((H:ℝ)^2*4^t)) := by ring
    _ ≤ (3*(H:ℝ)*t.choose j) * (16*3^j/((H:ℝ)^2*4^t)) :=
      mul_le_mul_of_nonneg_right (chino_blocks h l v) (by positivity)
    _ = _ := by field_simp; ring

/-- All visits, with no restriction on the time, the parity of the
starting integer or whether the orbit had previously left the box. -/
theorem early_square_layer (h : 12 ≤ H) (l : 2*3^j ≤ 3*H)
    (v : ∀ x ∈ S, ∃ t, ChinoVisit H t j x) :
    H * baftMass S ≤ 64 := by
  choose! T p using v
  let n := S.sup T + 1
  have a : 0 < (H:ℝ) := by exact_mod_cast (by omega : 0 < H)
  have f : baftMass S ≤ ∑ t ∈ range n, 48/(H:ℝ) * chinoWeight t j := by
    refine baft_cover S (range n) (fun t x => ChinoVisit H t j x) _ ?_ ?_
    · intro x e
      exact ⟨T x,mem_range.mpr (Nat.lt_succ_of_le (le_sup e)),p x e⟩
    intro t _
    exact chino_cost h l (fun _ z => (mem_filter.mp z).2)
  rw [← mul_sum] at f
  refine le_trans (mul_le_mul_of_nonneg_left (f.trans (mul_le_mul_of_nonneg_left
    (chino_renewal n j) (by positivity))) a.le) ?_
  exact le_of_eq (by field_simp; ring)

end CollatzConjecture.Ceiling.FirstExitRestartLoss

namespace CollatzConjecture.Ceiling.FirstExitRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

variable {W₀ : ℕ → ℕ → Prop}

/-- First shortcut endpoint beyond the half ceiling. For a launch in
the lower half, twice this endpoint is the first ordinary exit. -/
structure ChinoExit (H t x : ℕ) : Prop where
  high : H < 2*T^[t] x
  before : ∀ i < t, 2*T^[i] x ≤ H

lemma ChinoExit.unique (a : ChinoExit H t x) (g : ChinoExit H s x) : t = s := by
  rcases lt_trichotomy t s with h|h|h
  · exact False.elim (a.high.not_ge (g.before _ h))
  · exact h
  exact False.elim (g.high.not_ge (a.before _ h))

lemma ChinoExit.top (h : 2 ≤ H) (a : ChinoExit H t x) (w : 2*x ≤ H) :
    T^[t] x ≤ H := by
  cases t with
  | zero => change x ≤ H; omega
  | succ t =>
    have e := a.before t (by omega)
    rw [Function.iterate_succ_apply']
    change shortcutStep (T^[t] x) ≤ H
    rw [shortcutStep]
    split <;> omega

lemma ChinoExit.shift (a : ChinoExit H t x) (e : s ≤ t) :
    ChinoExit H (t-s) (T^[s] x) := by
  constructor
  · rw [← Function.iterate_add_apply,Nat.sub_add_cancel e]
    exact a.high
  intro i l
  rw [← Function.iterate_add_apply]
  exact a.before _ (by omega)

noncomputable def chinoClock (H x : ℕ) :=
  if h : ∃ t, ChinoExit H t x then shortcutOddCount (Nat.find h) x else 0

lemma ChinoExit.clock (a : ChinoExit H t x) : chinoClock H x = shortcutOddCount t x := by
  have e : ∃ t, ChinoExit H t x := ⟨_,a⟩
  rw [chinoClock,dite_eq_left e,a.unique (Nat.find_spec e) |>.symm]

lemma chino_split (e : s ≤ t) (x : ℕ) :
    shortcutOddCount t x ≤ shortcutOddCount (t-s) (T^[s] x) + s := by
  have v := shortcutOddCount_add s (t-s) x
  rw [Nat.add_sub_of_le e] at v
  change shortcutOddCount t x = shortcutOddCount s x + shortcutOddCount (t-s) (T^[s] x) at v
  have := shortcutOddCount_le s x
  omega

end CollatzConjecture.Ceiling.FirstExitRestartLoss

namespace CollatzConjecture.Ceiling.FirstExitRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

variable {W₀ : ℕ → ℕ → Prop}

/-- Take the earliest minimum of the path translated to a common date.
It has a strict comparison on its left and a weak one on its right.
Rationality and absence of ties are not needed. -/
lemma chino_bottom (c : 0 < C) (x t : ℕ) :
    ∃ s ≤ t, (∀ i < s, (T^[s] x : ℝ) < C^(s-i)*T^[i] x) ∧
      ∀ i ≤ t-s, C^i*T^[s] x ≤ (T^[i] (T^[s] x) : ℝ) := by
  let v (s : ℕ) := C^(t-s)*(T^[s] x:ℝ)
  obtain ⟨u,e,g⟩ := exists_min_image (range (t+1)) v
    ⟨0,mem_range.mpr (by omega)⟩
  have p : ∃ s, s ≤ t ∧ v s = v u := ⟨u,Nat.le_of_lt_succ (mem_range.mp e),rfl⟩
  let s := Nat.find p
  have a : s ≤ t ∧ v s = v u := Nat.find_spec p
  have h := a.1
  refine ⟨s,h,?_,?_⟩
  · intro i l
    have q : v s < v i := by
      refine lt_of_le_of_ne (a.2.le.trans (g i (mem_range.mpr (by omega)))) ?_
      intro r
      exact Nat.find_min p l ⟨by omega,r.symm.trans a.2⟩
    unfold v at q
    rw [show t-i=t-s+(s-i) by omega,pow_add,mul_assoc] at q
    exact lt_of_mul_lt_mul_left q (by positivity)
  intro i l
  have q : v s ≤ v (i+s) := a.2.le.trans (g _ (mem_range.mpr (by omega)))
  unfold v at q
  rw [show t-s=t-(i+s)+i by omega,pow_add,mul_assoc] at q
  rw [← Function.iterate_add_apply]
  exact le_of_mul_le_mul_left q (by positivity)

end CollatzConjecture.Ceiling.FirstExitRestartLoss

namespace CollatzConjecture.Ceiling.FirstExitRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

variable {W₀ : ℕ → ℕ → Prop}

/-- The arithmetic reason for the cutoff. If more than b odd steps
remain, the entire local probe finishes before the first exit. -/
lemma chino_probe (h : H < 3^(b+1)) (l : 0 < x)
    (a : T^[t] x ≤ H) (p : b < shortcutOddCount t x) :
    Nat.log 2 x < t := by
  by_contra! e
  have v := (Nat.pow_le_pow_right (by decide : 0 < 2) e).trans
    (Nat.pow_log_le_self _ l.ne')
  have z := shortcutSlope_mul_le_shortcutIterate t x
  rw [shortcutSlope_eq_three_pow] at z
  have f : 3^(b+1)*2^t ≤ H*2^t := calc
    _ ≤ 3^shortcutOddCount t x * x :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) p) v
    _ ≤ _ := z.trans ((Nat.mul_le_mul_left _ a).trans_eq (Nat.mul_comm ..))
  exact (Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < 2^t)).not_ge f

/-- The launch still has more than b odd steps left when it first
reaches a site that passes the local probe. -/
def ChinoPaid (C : ℝ) (b t x : ℕ) :=
  ∃ q ≤ t, ∃ y, CamletFirst C (fun _ => True) camletLog q x y ∧
    b < shortcutOddCount (t-q) y

lemma chino_cover (c : 0 < C) (d : C < 1) (h : H < 3^(b+1))
    (l : 0 < x) (a : T^[t] x ≤ H) (p : ¬ChinoPaid C b t x) :
    ∃ s ≤ t, LocalDescent C s x (T^[s] x) ∧ shortcutOddCount (t-s) (T^[s] x) ≤ b := by
  obtain ⟨q,y,v⟩ := camlet_first c d (fun _ => True) camletLog x
  rcases le_or_gt q t with e|e
  · have w : LocalDescent C q x y := (nainsook_first c d
      (fun _ _ _ => trivial) v.stop).mp v
    refine ⟨q,e,?_⟩
    rw [v.endpt]
    exact ⟨w,le_of_not_gt fun r => p ⟨q,e,y,v,r⟩⟩
  obtain ⟨s,u,g,r⟩ := chino_bottom c x t
  refine ⟨s,u,nainsook_shorten rfl g (fun i z => v.before i (by omega)),?_⟩
  by_contra! w
  have e₁ : T^[t-s] (T^[s] x) ≤ H := by
    rwa [← Function.iterate_add_apply,Nat.sub_add_cancel u]
  have k := chino_probe h (shortcutIterate_pos l s) e₁ w
  apply v.before s (by omega)
  rintro ⟨i,_,z,f,_⟩
  exact f.not_ge (r i (le_trans z k.le))

end CollatzConjecture.Ceiling.FirstExitRestartLoss

namespace CollatzConjecture.Ceiling.FirstExitRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

variable {W₀ : ℕ → ℕ → Prop}

noncomputable def chinoTargets (H : ℕ) :=
  (Icc 1 H).filter fun y => ∃ t, ChinoExit H t y ∧ T^[t] y ≤ H

lemma chino_targets (h : 12 ≤ H) (l : 2*3^b ≤ 3*H) (d : i ≤ b) :
    H * baftMass ((chinoTargets H).filter fun y => chinoClock H y = i) ≤ 64 := by
  refine early_square_layer (j:=i) h
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3) d)).trans l) ?_
  intro y f
  obtain ⟨e,g⟩ := mem_filter.mp f
  obtain ⟨t,a,v⟩ := (mem_filter.mp e).2
  exact ⟨t,a.clock.symm.trans g,a.high,v⟩

lemma chino_target (c : 0 < C) (d : C < 1) (h : H < 3^(b+1))
    (l : 0 < x) (m : 2*x ≤ H) (v : ChinoExit H t x) (p : ¬ChinoPaid C b t x) :
    ∃ y ∈ chinoTargets H, chinoClock H y ≤ b ∧
      ∃ s, LocalDescent C s x y ∧ chinoClock H x ≤ chinoClock H y + s := by
  have a := v.top (by omega) m
  obtain ⟨s,u,g,r⟩ := chino_cover c d h l a p
  have e := v.shift u
  have k : T^[s] x ≤ x := LocalDescent.floor c d g (Nat.zero_le _)
  have f : T^[s] x ∈ chinoTargets H := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨shortcutIterate_pos l _,by omega⟩,_,e,?_⟩
    rwa [← Function.iterate_add_apply,Nat.sub_add_cancel u]
  refine ⟨_,f,?_⟩
  rw [e.clock,v.clock]
  exact ⟨r,s,g,chino_split u x⟩

end CollatzConjecture.Ceiling.FirstExitRestartLoss

namespace CollatzConjecture.Ceiling.FirstExitRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

variable {W₀ : ℕ → ℕ → Prop}

/-- Includes infinite paths staying in the lower half. Any separate
mark, for example missing 1, can be imposed on the input sample. -/
def ChinoLate (H b x : ℕ) :=
  ∀ t, ChinoExit H t x → b < shortcutOddCount t x

/-- The first retained site, including the path to it, is in the box
and is still late when the clock is started anew at that site. -/
def ChinoKept (C : ℝ) (H b x : ℕ) :=
  ∃ q y, CamletFirst C (fun _ => True) camletLog q x y ∧
    (∀ i ≤ q, 2*T^[i] x ≤ H) ∧ ChinoLate H b y

lemma chino_kept_late (a : ChinoKept C H b x) : ChinoLate H b x := by
  obtain ⟨q,y,g,f,r⟩ := a
  intro t v
  have e : q ≤ t := le_of_not_gt fun p => v.high.not_ge (f _ p.le)
  have w := v.shift e
  rw [g.endpt] at w
  have k := shortcutOddCount_add q (t-q) x
  rw [Nat.add_sub_of_le e] at k
  rw [k]
  have z : shortcutStep^[q] x = y := g.endpt
  rw [z]
  exact (r _ w).trans_le (Nat.le_add_left _ _)

lemma chino_paid_kept (v : ChinoExit H t x) (p : ChinoPaid C b t x) :
    ChinoKept C H b x := by
  obtain ⟨q,e,y,g,r⟩ := p
  have z : q < t := by have := shortcutOddCount_le (t-q) y; omega
  refine ⟨q,y,g,fun i a => v.before _ (a.trans_lt z),?_⟩
  have f := v.shift e
  rw [g.endpt] at f
  intro i h
  rwa [h.unique f]

/-- Every path that never exits is assigned. -/
lemma chino_unpaid_exit (c : 0 < C) (d : C < 1) (p : ¬ChinoKept C H b x) :
    ∃ t, ChinoExit H t x := by
  by_contra v
  have h : ∀ i, 2*T^[i] x ≤ H := by
    intro i
    by_contra! r
    have e : ∃ t, H < 2*T^[t] x := ⟨i,r⟩
    exact v ⟨_,Nat.find_spec e,fun _ l => le_of_not_gt (Nat.find_min e l)⟩
  obtain ⟨q,y,g⟩ := camlet_first c d (fun _ => True) camletLog x
  apply p
  refine ⟨q,y,g,fun i _ => h i,?_⟩
  intro t a
  have u := h (t+q)
  rw [Function.iterate_add_apply,g.endpt] at u
  exact False.elim (a.high.not_ge u)

end CollatzConjecture.Ceiling.FirstExitRestartLoss

namespace CollatzConjecture.Ceiling.FirstExitRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

variable {W₀ : ℕ → ℕ → Prop}

def chinoCut (H : ℕ) := Nat.log 3 (H/2) + 1

lemma chino_cut (h : 12 ≤ H) : H < 3^(chinoCut H + 1) ∧ 2*3^chinoCut H ≤ 3*H := by
  have p := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (H/2)
  have f := Nat.pow_log_le_self 3 (by omega : H/2 ≠ 0)
  unfold chinoCut
  rw [pow_succ,pow_succ]
  omega

/-- Uniform loss for a sample at least k extra odd steps beyond the
critical clock. The same constant works for every finite sample,
including any restrictions on parity, labels or the visit to 1. -/
theorem first_exit_restart_loss (c : 0 < C) (d : C < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (H k : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) (W : ℝ),
      12 ≤ H → 0 ≤ W → (∀ x ∈ S, f x ≤ W) →
      (∀ x ∈ S, 0 < x ∧ 2*x ≤ H ∧ ChinoLate H (chinoCut H + k) x ∧
        ¬ChinoKept C H (chinoCut H) x) →
      H * (∑ x ∈ S, f x / (x:ℝ)^2) ≤ D*W*C^k := by
  obtain ⟨D,g,o⟩ := descent_square_tail c d
  refine ⟨D*64,by positivity,?_⟩
  intro H k S f W h a r u
  obtain ⟨p,v⟩ := chino_cut h
  refine le_trans (o H (chinoCut H) k S (chinoTargets H) (chinoClock H) f 64 W
    (by omega) (by norm_num) a (fun _ z => (mem_Icc.mp (mem_filter.mp z).1).1)
    (fun _ e => chino_targets h v e) r ?_) (le_of_eq (by ring))
  intro x e
  obtain ⟨l,m,b,t⟩ := u x e
  obtain ⟨i,z⟩ := chino_unpaid_exit c d t
  exact ⟨(b i z).le.trans_eq z.clock.symm,chino_target c d p l m z fun w =>
    t (chino_paid_kept z w)⟩

end CollatzConjecture.Ceiling.FirstExitRestartLoss

namespace CollatzConjecture.Ceiling.FirstExitRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail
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

variable {W₀ : ℕ → ℕ → Prop}

noncomputable def chinoBill (H : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) (P : ℕ → Prop) :=
  H * ∑ x ∈ S.filter P, f x / (x:ℝ)^2

/-- Keep each launch's original cost when restarting. This is the
bounded difference at k = 0, with no asymptotic or probability input. -/
theorem first_exit_restart (c : 0 < C) (d : C < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (H : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) (W : ℝ),
      12 ≤ H → 0 ≤ W → (∀ x ∈ S, 0 ≤ f x ∧ f x ≤ W) →
      (∀ x ∈ S, 0 < x ∧ 2*x ≤ H) →
      chinoBill H S f (ChinoLate H (chinoCut H)) -
        chinoBill H S f (ChinoKept C H (chinoCut H)) ∈ Set.Icc 0 (D*W) := by
  obtain ⟨D,g,o⟩ := first_exit_restart_loss c d
  refine ⟨D,g,?_⟩
  intro H S f W h a r u
  let L := S.filter (ChinoLate H (chinoCut H))
  let K := ChinoKept C H (chinoCut H)
  have e : L.filter K = S.filter K := by
    ext x
    simp only [L,mem_filter]
    exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,chino_kept_late z.2⟩,z.2⟩⟩
  change H * (∑ x ∈ L, f x / (x:ℝ)^2) - H * (∑ x ∈ S.filter K, f x / (x:ℝ)^2) ∈ _
  rw [← e,← sum_filter_add_sum_filter_not L K,mul_add,add_sub_cancel_left]
  apply Set.mem_Icc.mpr
  constructor
  · apply mul_nonneg (Nat.cast_nonneg _)
    apply sum_nonneg
    intro x z
    exact div_nonneg (r x (mem_filter.mp (mem_filter.mp z).1).1).1 (sq_nonneg _)
  have m := o H 0 (L.filter fun x => ¬ K x) f W h a
    (fun x z => (r x (mem_filter.mp (mem_filter.mp z).1).1).2) (by
      intro x z
      obtain ⟨v,p⟩ := mem_filter.mp z
      obtain ⟨t,q⟩ := mem_filter.mp v
      exact ⟨(u x t).1,(u x t).2,q,p⟩)
  simpa only [pow_zero,mul_one] using m

end CollatzConjecture.Ceiling.FirstExitRestartLoss
