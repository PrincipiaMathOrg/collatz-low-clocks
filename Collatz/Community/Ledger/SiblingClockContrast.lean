import Collatz.Community.Ledger.RareOctaveFlux
import Collatz.Community.Ledger.CommonSetClockLaw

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
# First parity versus the ordinary landing clock

For the sibling question of DreamingOfClouds and the record estimate
in n-09f5ee3c96. Uses the trit estimate of RareOctaveFlux based on
Eric Hou's progression method and the common-set ordinary clock.

Let N=2^k. For n in [N,2N) record the site and absolute date
of first ordinary odd landing <= R, or one symbol for a miss,
from each of 2n and 2n+1. Write D for the mean of even minus odd
and P for the probability mean on the whole octave [2N,4N).
For every natural a and k sufficiently large, R+1 <= 2^(3 floor(k/12)),
and every real test f with |f| <= X, X positive, boucle_landing gives

  k (D f)^2 <= 6 P(f^2) + C_a X^2/k^a.

This requires no limit or mean assumption on f. The record may be
inspected before choosing f. The site agrees with firstOddLanding.
The more general boucle_record applies to bounded tests g(s,x)
satisfying g(s,x)=g(s+1+x%2,T x) at x>=H. It uses r+1 letters and
gives constant 4 with a separately controlled error.

No assertion on the law after the landing or on the two open steps.
-/

namespace CollatzConjecture.Ceiling.SiblingClockContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicLevels HarmonicResidues HarmonicParity RareOctaveFlux CommonSetClockLaw
open Frontier hiding flag path_limit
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

/-- Fair count average. A recursive definition keeps the proof
independent of a closed form for the binomial probabilities. -/
noncomputable def boucleMean : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | r+1, f => (boucleMean r f + boucleMean r (fun j => f (j+1)))/2

lemma boucle_const (r : ℕ) (u : ℝ) : boucleMean r (fun _ => u) = u := by
  induction r with
  | zero => rfl
  | succ r ih => rw [boucleMean,ih];ring

lemma boucle_mono (r : ℕ) (h : ∀ i, f i ≤ F i) : boucleMean r f ≤ boucleMean r F := by
  induction r generalizing f F with
  | zero => exact h _
  | succ r ih =>
    rw [boucleMean,boucleMean]
    exact div_le_div_of_nonneg_right
      (add_le_add (ih h) (ih (f:=fun i => f (i+1)) (F:=fun i => F (i+1)) (fun _ => h _)))
      (by norm_num)

lemma boucle_add (r : ℕ) (f F : ℕ → ℝ) :
    boucleMean r (fun i => f i + F i) = boucleMean r f + boucleMean r F := by
  induction r generalizing f F with
  | zero => rfl
  | succ r ih =>
    rw [boucleMean,boucleMean,boucleMean,ih,ih (fun i => f (i+1)) (fun i => F (i+1))]
    ring

lemma boucle_sub (r : ℕ) (f F : ℕ → ℝ) :
    boucleMean r (fun i => f i - F i) = boucleMean r f - boucleMean r F := by
  induction r generalizing f F with
  | zero => rfl
  | succ r ih =>
    rw [boucleMean,boucleMean,boucleMean,ih,ih (fun i => f (i+1)) (fun i => F (i+1))]
    ring

lemma boucle_scale (r : ℕ) (u : ℝ) (f : ℕ → ℝ) :
    boucleMean r (fun i => u*f i) = u*boucleMean r f := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [boucleMean,boucleMean,ih,ih (fun i => f (i+1))]
    ring

end CollatzConjecture.Ceiling.SiblingClockContrast

namespace CollatzConjecture.Ceiling.SiblingClockContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicLevels HarmonicResidues HarmonicParity RareOctaveFlux CommonSetClockLaw
open Frontier hiding flag path_limit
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

noncomputable def boucleScore (r i : ℕ) := (r:ℝ)-2*i

lemma boucle_split (r : ℕ) (f : ℕ → ℝ) :
    boucleMean (r+1) (fun i => boucleScore (r+1) i * f i) =
    (boucleMean r (fun i => boucleScore r i*f i)+boucleMean r f +
     (boucleMean r (fun i => boucleScore r i*f (i+1))-boucleMean r (fun i => f (i+1))))/2 := by
  rw [boucleMean,← boucle_add r (fun i => boucleScore r i*f i) f,← boucle_sub]
  apply congrArg (fun z : ℝ => z/2)
  apply congrArg₂ (· + ·)
  all_goals
    apply congrArg (boucleMean r)
    funext i
    unfold boucleScore
    push_cast
    ring

/-- Pair of conditional first-letter averages as a signed count law. -/
theorem boucle_diff (r : ℕ) (f : ℕ → ℝ) :
    boucleMean (r+1) (fun i => boucleScore (r+1) i * f i) =
      ((r:ℝ)+1)/2*(boucleMean r f - boucleMean r (fun i => f (i+1))) := by
  induction r generalizing f with
  | zero =>
    rw [boucle_split]
    norm_num [boucleMean,boucleScore]
    ring
  | succ r ih =>
    rw [boucle_split,ih,ih (fun i => f (i+1))]
    simp only [boucleMean,Nat.cast_succ]
    ring

lemma boucle_var (r : ℕ) :
    boucleMean (r+1) (fun i => boucleScore (r+1) i ^ 2) = (r:ℝ)+1 := by
  have v := boucle_diff r (boucleScore (r+1))
  have p : (fun i => boucleScore (r+1) i - boucleScore (r+1) (i+1)) =
      (fun _ => (2:ℝ)) := by ext i;unfold boucleScore;push_cast;ring
  simp only [sq]
  rw [v,← boucle_sub,p,boucle_const]
  ring

end CollatzConjecture.Ceiling.SiblingClockContrast

namespace CollatzConjecture.Ceiling.SiblingClockContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicLevels HarmonicResidues HarmonicParity RareOctaveFlux CommonSetClockLaw
open Frontier hiding flag path_limit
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

/-- The factor 4 comes from subtracting two conditional laws. -/
theorem boucle_square (r : ℕ) (f : ℕ → ℝ) :
    ((r:ℝ)+1)*(boucleMean r f - boucleMean r (fun i => f (i+1)))^2 ≤
      4*boucleMean (r+1) (fun i => f i^2) := by
  let Q := boucleMean r f - boucleMean r (fun i => f (i+1))
  have g : ∀ i, (0:ℝ) ≤
      (4*(f i^2) - 4*Q*(boucleScore (r+1) i*f i)) +
        Q^2 * (boucleScore (r+1) i ^ 2) := by
    intro i
    linarith only [sq_nonneg (2*f i - Q*boucleScore (r+1) i)]
  have w := boucle_mono (r+1) (f:=fun _ => 0)
    (F:=fun i => (4*(f i^2) - 4*Q*(boucleScore (r+1) i*f i)) +
        Q^2 * (boucleScore (r+1) i ^ 2)) g
  rw [boucle_const,boucle_add,boucle_sub,boucle_scale,boucle_scale,boucle_scale,
    boucle_var,boucle_diff] at w
  unfold Q at w
  linarith only [w]

lemma boucle_bounded (r : ℕ) (h : ∀ i, |f i| ≤ 1) : |boucleMean r f| ≤ 1 := by
  rw [abs_le]
  constructor
  · simpa only [boucle_const] using
      boucle_mono r (f:=fun _ => -1) (F:=f) (fun i => (abs_le.mp (h i)).1)
  simpa only [boucle_const] using
    boucle_mono r (f:=f) (F:=fun _ => 1) (fun i => (abs_le.mp (h i)).2)

end CollatzConjecture.Ceiling.SiblingClockContrast

namespace CollatzConjecture.Ceiling.SiblingClockContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicLevels HarmonicResidues HarmonicParity RareOctaveFlux CommonSetClockLaw
open Frontier hiding flag path_limit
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

structure BoucleClock (H : ℕ) (g : ℕ → ℕ → ℝ) : Prop where
  bounded : ∀ s x, |g s x| ≤ 1
  step : ∀ s x, H ≤ x → g s x = g (s+1+x%2) (T x)

lemma BoucleClock.sq (h : BoucleClock H g) :
    BoucleClock H (fun s x => (g s x)^2) := by
  constructor
  · intro s x
    rw [abs_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h.bounded s x) 2
  exact fun s x v => congrArg (· ^ 2) (h.step s x v)

lemma BoucleClock.read (h : BoucleClock H g) (s : ℕ) (v : 2^t*H ≤ x) :
    g s x = g (s+t+shortcutOddCount t x) (T^[t] x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have u := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_succ t))).trans v
    have a := Nat.le_of_mul_le_mul_left (u.trans (lower_clock x t)) (by positivity)
    rw [ih u,h.step _ _ a,shortcutOddCount_succ_last,Function.iterate_succ_apply']
    congr 1
    change _ = _ + (_ + T^[t] x % 2)
    omega

noncomputable def boucleAv (g : ℕ → ℕ → ℝ) (N s : ℕ) :=
  (∑ x ∈ Ico N (2*N), g s x)/(N:ℝ)

noncomputable def bouclePair (g : ℕ → ℕ → ℝ) (N s : ℕ) :=
  (∑ x ∈ Ico N (2*N), (g s (2*x)-g s (2*x+1)))/(N:ℝ)

lemma boucle_av (h : BoucleClock H g) (N s : ℕ) :
    |boucleAv g N s| ≤ 1 := by
  rw [boucleAv,abs_div,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (g:=fun _ => (1:ℝ)) (fun _ _ => h.bounded s _)).trans_eq (by simp [two_mul]))

end CollatzConjecture.Ceiling.SiblingClockContrast

namespace CollatzConjecture.Ceiling.SiblingClockContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicLevels HarmonicResidues HarmonicParity RareOctaveFlux CommonSetClockLaw
open Frontier hiding flag path_limit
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

lemma boucle_group (f : ℕ → ℝ) (N : ℕ) :
    (∑ x ∈ Ico N (2*N), f (3*x+2)) -
    (∑ x ∈ Ico (3*N) (2*(3*N)), f x)/3 =
    ∑ x ∈ Ico (3*N) (2*(3*N)), elmMask 3 2 x*f x := by
  rw [show 2*(3*N)=3*(2*N) by ring,
    sum_Ico_eq_sub _ (show N ≤ 2*N by omega),
    sum_Ico_eq_sub _ (show 3*N ≤ 3*(2*N) by omega),
    sum_Ico_eq_sub _ (show 3*N ≤ 3*(2*N) by omega),
    elm_group (by decide : 2<3),elm_group (by decide : 2<3)]
  push_cast
  ring

lemma boucle_erase (h : HeadlandRule a D C)
    (u : 0 < t) (v : D ≤ t) (l : 16^t ≤ N) (z : 2^t*H ≤ N)
    (b : BoucleClock H g) (s : ℕ) :
    |(∑ x ∈ Ico N (2*N), g s (3*x+2))/(N:ℝ)-boucleAv g (3*N) s| ≤
      3*elmRate a C t := by
  let G := fun j y => g (s+t+j) y
  let F := elmRead t G
  have j : ∀ M ≥ N, (3:ℝ)*|pondMask 1 2 F M| ≤ elmRate a C t * M := by
    intro M w
    simpa only [pow_one] using h _ 1 2 M u (by simpa using v) (by decide) (l.trans w) F
      (fun _ => b.bounded _ _) ⟨G,fun _ _ => b.bounded _ _,rfl⟩
  have e : ∑ x ∈ Ico (3*N) (2*(3*N)), elmMask 3 2 x*g s x =
      pondMask 1 2 F (2*(3*N)) - pondMask 1 2 F (3*N) := by
    rw [pondMask,pondMask,← sum_Ico_eq_sub _ (by omega),pow_one]
    exact sum_congr rfl fun x m => congrArg (elmMask 3 2 x * ·)
      (b.read s (z.trans (le_trans (by omega : N ≤ 3*N) (mem_Ico.mp m).1)))
  have d : 0 < N := lt_of_lt_of_le (by positivity) l
  have j₁ := j (3*N) (by omega)
  have j₂ := j (2*(3*N)) (by omega)
  push_cast at j₁ j₂
  rw [boucleAv,Nat.cast_mul,Nat.cast_ofNat,← div_div,← sub_div,boucle_group,e,
    abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)),div_le_iff₀ (by positivity : 0 < (N:ℝ))]
  refine (abs_sub ..).trans ?_
  linarith only [j₁,j₂]

end CollatzConjecture.Ceiling.SiblingClockContrast

namespace CollatzConjecture.Ceiling.SiblingClockContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicLevels HarmonicResidues HarmonicParity RareOctaveFlux CommonSetClockLaw
open Frontier hiding flag path_limit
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
lemma boucle_even_odd (f : ℕ → ℝ) (N : ℕ) :
    (∑ x ∈ Ico (2*N) (2*(2*N)), f x) =
    (∑ x ∈ Ico N (2*N), f (2*x)) + (∑ x ∈ Ico N (2*N), f (2*x+1)) := by
  rw [sum_Ico_eq_sub _ (show 2*N ≤ 2*(2*N) by omega),
    ← sum_grid f 2 (2*N), ← sum_grid f 2 N,
    sum_Ico_eq_sub _ (show N ≤ 2*N by omega),
    sum_Ico_eq_sub _ (show N ≤ 2*N by omega)]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
  ring

lemma boucle_step (b : BoucleClock H g) (s : ℕ) (u : H ≤ N) :
    boucleAv g (2*N) s =
      (boucleAv g N (s+1) + (∑ x ∈ Ico N (2*N), g (s+2) (3*x+2))/(N:ℝ))/2 ∧
    bouclePair g N s =
      boucleAv g N (s+1) - (∑ x ∈ Ico N (2*N), g (s+2) (3*x+2))/(N:ℝ) := by
  have v : (∑ x ∈ Ico N (2*N),g s (2*x)) = ∑ x ∈ Ico N (2*N),g (s+1) x := by
    refine sum_congr rfl fun x m => ?_
    have d := (mem_Ico.mp m).1
    rw [b.step s (2*x) (by omega),T_even,show 2*x%2=0 by omega,Nat.add_zero]
  have w : (∑ x ∈ Ico N (2*N),g s (2*x+1)) = ∑ x ∈ Ico N (2*N),g (s+2) (3*x+2) := by
    refine sum_congr rfl fun x m => ?_
    have d := (mem_Ico.mp m).1
    have e := T_odd (show Odd (2*x+1) from ⟨x,rfl⟩)
    rw [b.step s (2*x+1) (by omega),show T (2*x+1)=3*x+2 by omega,
      show (2*x+1)%2=1 by omega]
  rw [boucleAv,boucle_even_odd,boucleAv,bouclePair,sum_sub_distrib,v,w,Nat.cast_mul,
    Nat.cast_ofNat,← div_div,add_div,sub_div]
  exact ⟨by ring,rfl⟩

end CollatzConjecture.Ceiling.SiblingClockContrast

namespace CollatzConjecture.Ceiling.SiblingClockContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicLevels HarmonicResidues HarmonicParity RareOctaveFlux CommonSetClockLaw
open Frontier hiding flag path_limit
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
noncomputable def boucleEnd (g : ℕ → ℕ → ℝ) (L s j : ℕ) :=
  boucleAv g (3^j * L) (s+j)

lemma boucle_end_succ (g : ℕ → ℕ → ℝ) (L s j : ℕ) :
    boucleEnd g (3*L) (s+1) j = boucleEnd g L s (j+1) := by
  rw [boucleEnd,boucleEnd,pow_succ,Nat.mul_assoc,show s+1+j=s+(j+1) by omega]

lemma boucle_replay (h : HeadlandRule a D C) (u : 0 < t) (v : D ≤ t)
    (l : 16^t ≤ L) (z : 2^t*H ≤ L) (b : BoucleClock H g) (r s : ℕ) :
    |boucleAv g (2^r*L) s - boucleMean r (boucleEnd g L (s+r))| ≤
      r*(3*elmRate a C t) := by
  induction r generalizing L s with
  | zero => simp [boucleMean,boucleEnd]
  | succ r ih =>
    have w : L ≤ 2^r*L := Nat.le_mul_of_pos_left L (by positivity)
    have y : H ≤ 2^r*L := (Nat.le_mul_of_pos_left H (by positivity)).trans (z.trans w)
    have d := boucle_erase h u v (l.trans w) (z.trans w) b (s+2)
    have p := ih l z (s+1)
    have q := ih (l.trans (by omega : L ≤ 3*L)) (z.trans (by omega)) (s+2)
    rw [show 2^r*(3*L) = 3*(2^r*L) by ring,show s+2+r=s+(r+1)+1 by omega,
      show boucleEnd g (3*L) (s+(r+1)+1)=
        (fun i => boucleEnd g L (s+(r+1)) (i+1)) from funext (boucle_end_succ g L _)] at q
    rw [show s+1+r = s+(r+1) by omega] at p
    have e : 0 ≤ 3*elmRate a C t := (abs_nonneg _).trans d
    rw [pow_succ',Nat.mul_assoc,(boucle_step b s y).1,boucleMean,Nat.cast_succ,abs_le]
    constructor <;> linarith only [(abs_le.mp d).1,(abs_le.mp d).2,(abs_le.mp p).1,
      (abs_le.mp p).2,(abs_le.mp q).1,(abs_le.mp q).2,e]

end CollatzConjecture.Ceiling.SiblingClockContrast

namespace CollatzConjecture.Ceiling.SiblingClockContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicLevels HarmonicResidues HarmonicParity RareOctaveFlux CommonSetClockLaw
open Frontier hiding flag path_limit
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
lemma boucle_gap (h : HeadlandRule a D C) (u : 0 < t) (v : D ≤ t)
    (l : 16^t ≤ L) (z : 2^t*H ≤ L) (b : BoucleClock H g) (r s : ℕ) :
    let F := boucleEnd g L (s+(r+1))
    |bouclePair g (2^r*L) s -
      (boucleMean r F - boucleMean r (fun i => F (i+1)))| ≤
      (2*(r:ℝ)+1)*(3*elmRate a C t) := by
  dsimp only
  have w : L ≤ 2^r*L := Nat.le_mul_of_pos_left L (by positivity)
  have y : H ≤ 2^r*L := (Nat.le_mul_of_pos_left H (by positivity)).trans (z.trans w)
  have d := boucle_erase h u v (l.trans w) (z.trans w) b (s+2)
  have p := boucle_replay h u v l z b r (s+1)
  have q := boucle_replay h u v (l.trans (by omega : L ≤ 3*L)) (z.trans (by omega)) b r (s+2)
  rw [show 2^r*(3*L) = 3*(2^r*L) by ring,show s+2+r=s+(r+1)+1 by omega,
    show boucleEnd g (3*L) (s+(r+1)+1)=
      (fun i => boucleEnd g L (s+(r+1)) (i+1)) from funext (boucle_end_succ g L _)] at q
  rw [show s+1+r = s+(r+1) by omega] at p
  rw [(boucle_step b s y).2,abs_le]
  constructor <;> linarith only [(abs_le.mp d).1,(abs_le.mp d).2,(abs_le.mp p).1,
    (abs_le.mp p).2,(abs_le.mp q).1,(abs_le.mp q).2]

lemma boucle_pair_le (b : BoucleClock H g) (N s : ℕ) :
    |bouclePair g N s| ≤ 2 := by
  rw [bouclePair,abs_div,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  rcases N.eq_zero_or_pos with e|e
  · simp [e]
  rw [div_le_iff₀ (by positivity : 0 < (N:ℝ))]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (g:=fun _ => (2:ℝ)) (fun x _ => ?_)).trans_eq (by simp [two_mul,mul_two]))
  apply (abs_sub ..).trans
  linarith only [b.bounded s (2*x),b.bounded s (2*x+1)]

end CollatzConjecture.Ceiling.SiblingClockContrast

namespace CollatzConjecture.Ceiling.SiblingClockContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicLevels HarmonicResidues HarmonicParity RareOctaveFlux CommonSetClockLaw
open Frontier hiding flag path_limit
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
lemma boucle_jensen (g : ℕ → ℕ → ℝ) (N s : ℕ) :
    (boucleAv g N s)^2 ≤ boucleAv (fun s i => g s i ^ 2) N s := by
  have v : (∑ i ∈ Ico N (2*N),g s i)^2 ≤ (N:ℝ)*(∑ i ∈ Ico N (2*N),g s i^2) := by
    simpa [two_mul] using sum_mul_sq_le_sq_mul_sq (Ico N (2*N)) (fun _ => (1:ℝ)) (g s)
  rcases N.eq_zero_or_pos with e|e
  · simp [e,boucleAv]
  rw [boucleAv,boucleAv,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_right v (Nat.cast_nonneg N) using 1
  ring

lemma boucle_perturb (p : |X| ≤ 2) (q : |Y| ≤ 2) (h : |X-Y| ≤ ε) :
    X^2 ≤ Y^2+4*ε := by
  have d : |X+Y| ≤ 4 := (abs_add_le ..).trans (by linarith)
  have f := mul_le_mul d h (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at f
  linarith only [(le_abs_self _).trans f]

lemma boucle_jensen_end (b : BoucleClock H g) (L s r : ℕ) :
    let F := boucleEnd g L s
    let d := boucleMean r F - boucleMean r (fun i => F (i+1))
    |d| ≤ 2 ∧ ((r:ℝ)+1)*d^2 ≤
      4*boucleMean (r+1) (boucleEnd (fun s i => g s i^2) L s) := by
  dsimp only
  constructor
  · refine (abs_sub ..).trans ?_
    have f : ∀ i, |boucleEnd g L s i| ≤ 1 := fun i => boucle_av b _ _
    have u := boucle_bounded r f
    have v := boucle_bounded r (f:=fun i => boucleEnd g L s (i+1)) (fun i => f _)
    linarith
  exact (boucle_square r _).trans (mul_le_mul_of_nonneg_left
    (boucle_mono _ (fun i => boucle_jensen g _ _)) (by norm_num))

end CollatzConjecture.Ceiling.SiblingClockContrast

namespace CollatzConjecture.Ceiling.SiblingClockContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicLevels HarmonicResidues HarmonicParity RareOctaveFlux CommonSetClockLaw
open Frontier hiding flag path_limit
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
/-- Squared contrast with explicit error at the available ternary scale t. -/
theorem boucle_contrast (h : HeadlandRule a D C) (u : 0 < t) (v : D ≤ t)
    (l : 16^t ≤ L) (z : 2^t*H ≤ L) (b : BoucleClock H g) (r s : ℕ) :
    ((r:ℝ)+1)*(bouclePair g (2^r*L) s)^2 ≤
      4*boucleAv (fun s i => g s i^2) (2^(r+1)*L) s +
      24*((r:ℝ)+1)^2*elmRate a C t := by
  obtain ⟨d,w⟩ := boucle_jensen_end b L (s+(r+1)) r
  have p := boucle_perturb (boucle_pair_le b _ _) d (boucle_gap h u v l z b r s)
  have f := mul_le_mul_of_nonneg_left p (show 0 ≤ (r:ℝ)+1 by positivity)
  have e := (abs_le.mp (boucle_replay h u v l z b.sq (r+1) s)).1
  rw [Nat.cast_succ] at e
  linarith only [w,f,e]

lemma boucle_rate (hc : 0 < C) (u : 0 < t) (hr : r+1 ≤ 10*t)
    (f : (1/2:ℝ)^t ≤ B/(t:ℝ)^(a+2)) :
    24*((r:ℝ)+1)^2*elmRate (a+2) C t ≤ 2400*(C+15*B)/(t:ℝ)^a := by
  have v : (r:ℝ)+1 ≤ 10*t := by exact_mod_cast hr
  have c := pow_le_pow_left₀ (by positivity) v 2
  have d : elmRate (a+2) C t ≤ (C+15*B)/(t:ℝ)^(a+2) := by
    rw [elmRate,add_div,mul_div_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left f (by norm_num))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left c (by norm_num)) d
    (by unfold elmRate; positivity) (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp
  ring

end CollatzConjecture.Ceiling.SiblingClockContrast

namespace CollatzConjecture.Ceiling.SiblingClockContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicLevels HarmonicResidues HarmonicParity RareOctaveFlux CommonSetClockLaw
open Frontier hiding flag path_limit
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
/-- A signed parity contrast tested against an arbitrary bounded record
of the future, including the elapsed ordinary time. The constants are
uniform over records and do not require a mean hypothesis. -/
theorem boucle_record (a : ℕ) :
    ∃ (D : ℕ) (B : ℝ), 2 ≤ D ∧ 0 < B ∧
    ∀ (t L H r s : ℕ), D ≤ t → 16^t ≤ L → 2^t*H ≤ L → r+1 ≤ 10*t →
    ∀ g, BoucleClock H g →
    ((r:ℝ)+1)*(bouclePair g (2^r*L) s)^2 ≤
      4*boucleAv (fun s i => g s i^2) (2^(r+1)*L) s + B/(t:ℝ)^a := by
  obtain ⟨D,C,d,c,h⟩ := headland_rule (a+2)
  obtain ⟨B,hb,f⟩ := headland_exp (a+2) (z:=1/2) (by norm_num) (by norm_num)
  refine ⟨D,2400*(C+15*B),d,by positivity,?_⟩
  intro t L H r s v l z hr g b
  have u : 0 < t := by omega
  exact (boucle_contrast h u v l z b r s).trans
    (add_le_add le_rfl (boucle_rate c u hr (f _ u)))

end CollatzConjecture.Ceiling.SiblingClockContrast

namespace CollatzConjecture.Ceiling.SiblingClockContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicLevels HarmonicResidues HarmonicParity RareOctaveFlux CommonSetClockLaw
open Frontier hiding flag path_limit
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
/-- Record the first odd-set visit with its absolute ordinary date.
A failure to visit the set is one extra possible outcome. -/
noncomputable def boucleStop (S : Finset ℕ) (s x : ℕ) : Option (ℕ × ℕ) :=
  if AshReach S x then some (collatzStep^[noonDate S x] x,s+noonDate S x) else none

lemma boucle_stop_move (a : AshSet S) (p : x ∉ S) (s : ℕ) :
    boucleStop S s x = boucleStop S (s+1+x%2) (T x) := by
  by_cases q : AshReach S x
  · have w := (ash_reach_step p).mpr q
    rw [boucleStop,boucleStop,ite_eq_left q,ite_eq_left w,noon_move a p q,
      Function.iterate_add_apply,noon_step,show s+(noonDate S (T x)+(1+x%2)) =
        s+1+x%2+noonDate S (T x) by omega]
  simp [boucleStop,ash_reach_step p,q]

lemma boucle_stop (a : AshSet S) (d : ∀ i ∈ S, i < H)
    (w : Option (ℕ × ℕ) → ℝ) (e : ∀ p, |w p| ≤ 1) :
    BoucleClock H (fun s x => w (boucleStop S s x)) := by
  refine ⟨fun _ _ => e _,?_⟩
  intro s x l
  exact congrArg w (boucle_stop_move a (fun h => (d _ h).not_ge l) s)

def boucleLow (R : ℕ) := (range (R+1)).filter Odd

lemma boucle_low_mem : x ∈ boucleLow R ↔ x ≤ R ∧ Odd x := by
  simp [boucleLow]

lemma boucle_low_odd (R : ℕ) : AshSet (boucleLow R) :=
  fun _ m => (boucle_low_mem.mp m).2

lemma boucle_low_site (R x s : ℕ) :
    (boucleStop (boucleLow R) s x).map Prod.fst = firstOddLanding R x := by
  rw [boucleStop,firstOddLanding]
  by_cases h : ∃ i, collatzStep^[i] x ≤ R ∧ Odd (collatzStep^[i] x)
  · obtain ⟨p,q⟩ := noon_first (boucle_low_odd R) (boucle_low_mem.mpr (Nat.find_spec h))
    have v := Nat.find_min' h (boucle_low_mem.mp (noon_lands (boucle_low_odd R) p))
    rw [ite_eq_left p,dite_eq_left h,le_antisymm q v]
    rfl
  have p : ¬ AshReach (boucleLow R) x := fun v =>
    h ⟨_,boucle_low_mem.mp (noon_lands (boucle_low_odd R) v)⟩
  rw [ite_eq_right p,dite_eq_right h]
  rfl

end CollatzConjecture.Ceiling.SiblingClockContrast

namespace CollatzConjecture.Ceiling.SiblingClockContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicLevels HarmonicResidues HarmonicParity RareOctaveFlux CommonSetClockLaw
open Frontier hiding flag path_limit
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
lemma boucle_dilate (d : 0 < k) (v : k ≤ 14*t) (b : 0 < B) (a : ℕ) :
    B/(t:ℝ)^a ≤ (B*14^a)/(k:ℝ)^a := by
  have u : 0 < t := by omega
  have w : (k:ℝ) ≤ 14*t := by exact_mod_cast v
  have e := pow_le_pow_left₀ (by positivity) w a
  rw [mul_pow] at e
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left e b.le

/-- The factor 6 retains at least two thirds of the letters. -/
theorem boucle_dyadic (a : ℕ) :
    ∃ (K : ℕ) (C : ℝ), 0 < K ∧ 0 < C ∧
    ∀ k ≥ K, ∀ H ≤ 2^(3*(k/12)), ∀ g, BoucleClock H g →
    (k:ℝ)*(bouclePair g (2^k) 0)^2 ≤
      6*boucleAv (fun s i => g s i^2) (2^(k+1)) 0 + C/(k:ℝ)^a := by
  obtain ⟨D,B,_,b,f⟩ := boucle_record a
  refine ⟨12*(D+6),3/2*(B*14^a),by omega,by positivity,?_⟩
  intro k d H h g e
  let t := k/12
  let r := k-4*t
  have u : 6 ≤ t := by unfold t; omega
  have y : D ≤ t := by unfold t; omega
  have w : r+1 ≤ 10*t := by unfold r t; omega
  have l : 16^t = 2^(4*t) := by rw [pow_mul]; rfl
  have z : 2^t*H ≤ 2^(4*t) := by
    refine (Nat.mul_le_mul_left _ h).trans_eq ?_
    rw [← pow_add,show t+3*(k/12) = 4*t by unfold t;omega]
  have p := f _ _ _ _ 0 y l.le z w _ e
  rw [← pow_add,← pow_add,show r+4*t=k by unfold r t;omega,
    show r+1+4*t=k+1 by unfold r t;omega] at p
  have d₁ : 2*(k:ℝ) ≤ 3*((r:ℝ)+1) := by
    exact_mod_cast (show 2*k ≤ 3*(r+1) by unfold r t;omega)
  have d₂ := boucle_dilate (by omega : 0<k) (show k ≤ 14*t by unfold t;omega)
    b a
  rw [mul_div_assoc (3/2:ℝ)]
  linarith only [mul_le_mul_of_nonneg_right d₁ (sq_nonneg (bouclePair g (2^k) 0)),p,d₂]

end CollatzConjecture.Ceiling.SiblingClockContrast

namespace CollatzConjecture.Ceiling.SiblingClockContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors HarmonicLevels HarmonicResidues HarmonicParity RareOctaveFlux CommonSetClockLaw
open Frontier hiding flag path_limit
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
lemma boucle_scale_pair (g : ℕ → ℕ → ℝ) (N s : ℕ) (X : ℝ) :
    bouclePair (fun i j => g i j / X) N s = bouclePair g N s / X := by
  simp only [bouclePair,← sub_div,← sum_div]
  exact div_right_comm ..

lemma boucle_scale_sq (g : ℕ → ℕ → ℝ) (N s : ℕ) (X : ℝ) :
    boucleAv (fun i j => (g i j / X)^2) N s =
      boucleAv (fun i j => (g i j)^2) N s / X^2 := by
  simp only [boucleAv,div_pow,← sum_div]
  exact div_right_comm ..

/-- Compare the two laws of the landing site and date, retaining misses.
The unsigned second moment is taken on the full octave of starts.
The estimate holds after seeing the table and choosing the test. -/
theorem boucle_landing (a : ℕ) :
    ∃ (K : ℕ) (C : ℝ), 0 < K ∧ 0 < C ∧
    ∀ k ≥ K, ∀ R, R+1 ≤ 2^(3*(k/12)) →
    ∀ X : ℝ, 0 < X → ∀ w : Option (ℕ × ℕ) → ℝ, (∀ p, |w p| ≤ X) →
    let g := fun s x => w (boucleStop (boucleLow R) s x)
    (k:ℝ)*(bouclePair g (2^k) 0)^2 ≤
      6*boucleAv (fun s i => g s i^2) (2^(k+1)) 0 + C/(k:ℝ)^a * X^2 := by
  obtain ⟨K,C,d,c,f⟩ := boucle_dyadic a
  refine ⟨K,C,d,c,?_⟩
  intro k r R h X e w v g
  have b : BoucleClock (R+1) (fun s x => g s x / X) :=
    boucle_stop (boucle_low_odd R) (fun i p => Nat.lt_succ_iff.mpr (boucle_low_mem.mp p).1)
      (fun p => w p / X) (fun p => by
        rw [abs_div,abs_of_pos e]
        exact div_le_one_of_le₀ (v p) e.le)
  have z := f k r _ h _ b
  rw [boucle_scale_pair,boucle_scale_sq,div_pow,← mul_div_assoc,← mul_div_assoc] at z
  rw [add_comm _ (C/(k:ℝ)^a),← sub_le_iff_le_add,← sub_div,div_le_iff₀ (by positivity)] at z
  linarith only [z]

end CollatzConjecture.Ceiling.SiblingClockContrast
