import Collatz.Community.Ledger.FirstPassageParity
import Collatz.Community.Ledger.ShortcutImageBound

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
# A uniform correction on every simple path and a shifted parity cover

The escape half and the quantitative bridge of n-cc9414d448.
This develops the count test after Alfred Rossi's parity criteria.
The arguments use the ledger's flannel_card and paduasoy_path.

* tambour_count. After discarding the last n dates on a simple
  path, the n-step images of departures below 2^n are distinct
  members of the unrestricted image of a complete dyadic period.
* tambour_reciprocal. Every finite set of odd departures on such
  a path has sum of reciprocals below 66. The finite proof uses
  max(0, 1/z - 1/2^n), oddness up to n = 80 and an explicit
  telescoping upper bound thereafter.
* tambour_correction and tambour_periodic. The multiplicative
  correction is below 2^32 before a repeat. Any date with pure
  prediction at most 2^(-32) puts the terminal on a lap.
  These conclusions do not need a numerical check of any orbit.
* tambour_cover. For B = floor(2^n/3^j), use (B/2,B] and require
  count j after n+32 shortcut steps. These sets cover exactly the
  positive integers with bounded orbit. The covering problem for
  all positive integers is open.
-/

namespace CollatzConjecture.Ceiling.ShiftedParityCover
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity ShortcutImageBound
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


/-- The dyadic charge counts only odd departures in the set. -/
def tambourCut (S : Finset ℕ) (n : ℕ) := S.filter fun z => z < 2^n

lemma tambour_odd (u : ∀ z ∈ S, Odd z) (n : ℕ) :
    (tambourCut S (n+1)).card ≤ 2^n := by
  rw [← card_range (2^n)]
  apply card_le_card_of_injOn (fun z => z/2)
  · intro z g
    have q := (mem_filter.mp g).2
    rw [pow_succ] at q
    exact mem_range.mpr (by change z/2 < _;omega)
  intro z a y b e
  have v := Nat.not_even_iff_odd.mpr (u z (mem_filter.mp a).1)
  have w := Nat.not_even_iff_odd.mpr (u y (mem_filter.mp b).1)
  rw [Nat.even_iff] at v w
  dsimp at e
  omega

lemma tambour_image (n : ℕ) : ((flannelImage n).card:ℝ) ≤
    13/5 * (2*(49/50))^n := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  have a : Real.sqrt 3 ≤ 26/15 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  refine (flannel_card n).trans ?_
  rw [pow_mul,mul_pow,← pow_mul (2*(49/50):ℝ),mul_comm n 3,pow_mul]
  exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity)
    (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]) n)
    (by positivity) (by positivity)

end CollatzConjecture.Ceiling.ShiftedParityCover

namespace CollatzConjecture.Ceiling.ShiftedParityCover
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity ShortcutImageBound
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


/-- Distinct actual images, after omitting at most n final dates. -/
theorem tambour_count (v : DamasseFresh t x)
    (u : ∀ z ∈ S, Odd z ∧ ∃ i < t, T^[i] x = z) (n : ℕ) :
    (tambourCut S n).card ≤ n+(flannelImage n).card := by
  let A := (Ico (t-n) t).image fun i => T^[i] x
  have a : A.card ≤ n := by
    refine card_image_le.trans ?_
    rw [Nat.card_Ico]
    omega
  have steps (z : ℕ) (g : z ∈ tambourCut S n \ A) :
      ∃ i, n+i < t ∧ T^[i] x = z := by
    obtain ⟨l,r⟩ := mem_sdiff.mp g
    obtain ⟨i,p,e⟩ := (u _ (mem_filter.mp l).1).2
    refine ⟨i,?_,e⟩
    by_contra! h
    exact r (mem_image.mpr ⟨i,mem_Ico.mpr ⟨by omega,p⟩,e⟩)
  have f : (tambourCut S n \ A).card ≤ (flannelImage n).card := by
    apply card_le_card_of_injOn (T^[n])
    · intro z g
      obtain ⟨l,r⟩ := mem_filter.mp (mem_sdiff.mp g).1
      exact mem_image.mpr ⟨z,mem_Icc.mpr ⟨(u _ l).1.pos,r.le⟩,rfl⟩
    intro z b y c h
    obtain ⟨i,p,e⟩ := steps z b
    obtain ⟨j,q,g⟩ := steps y c
    rw [← e,← g,← Function.iterate_add_apply,← Function.iterate_add_apply] at h
    rcases lt_trichotomy i j with l|l|l
    · exact (v (n+j) q (n+i) (by omega) h).elim
    · rw [← e,← g,l]
    exact (v (n+i) p (n+j) (by omega) h.symm).elim
  have w : tambourCut S n ⊆ A ∪ (tambourCut S n \ A) := by
    intro z p
    by_cases q : z ∈ A
    · exact mem_union_left _ q
    exact mem_union_right _ (mem_sdiff.mpr ⟨p,q⟩)
  exact (card_le_card w).trans ((card_union_le ..).trans (Nat.add_le_add a f))

end CollatzConjecture.Ceiling.ShiftedParityCover

namespace CollatzConjecture.Ceiling.ShiftedParityCover
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity ShortcutImageBound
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


/-- Continuous truncation at a moving dyadic height. -/
noncomputable def tambourWeight (n z : ℕ) : ℝ :=
  max 0 (1/(z:ℝ) - 1/2^n)

noncomputable def tambourSum (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ z ∈ S, tambourWeight n z

lemma tambour_start (v : 0 < z) : tambourWeight 0 z = 0 := by
  unfold tambourWeight
  rw [pow_zero,div_one]
  exact max_eq_left (sub_nonpos.mpr (one_div_le_one_div_of_le (by norm_num)
    (show (1:ℝ) ≤ z by exact_mod_cast v) |>.trans_eq (by norm_num)))

lemma tambour_step (n z : ℕ) : tambourWeight (n+1) z ≤ tambourWeight n z +
    if z < 2^(n+1) then 1/(2:ℝ)^(n+1) else 0 := by
  unfold tambourWeight
  split
  next =>
    have e : (1:ℝ)/2^n = 2*(1/2^(n+1)) := by rw [pow_succ];ring
    apply max_le
    · exact add_nonneg (le_max_left ..) (by positivity)
    rw [e]
    linarith only [le_max_right (0:ℝ) (1/(z:ℝ)-2*(1/2^(n+1)))]
  next h =>
    have p : (2:ℝ)^(n+1) ≤ z := by exact_mod_cast le_of_not_gt h
    rw [max_eq_left (sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity) p)),add_zero]
    exact le_max_left ..

theorem tambour_increment (S : Finset ℕ) (n : ℕ) :
    tambourSum S (n+1) ≤ tambourSum S n + ((tambourCut S (n+1)).card:ℝ)/2^(n+1) := by
  unfold tambourSum
  refine (sum_le_sum (s:=S) (fun z _ => tambour_step n z)).trans_eq ?_
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,tambourCut,mul_one_div]

end CollatzConjecture.Ceiling.ShiftedParityCover

namespace CollatzConjecture.Ceiling.ShiftedParityCover
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity ShortcutImageBound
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


lemma tambour_low (u : ∀ z ∈ S, Odd z) (n : ℕ) :
    tambourSum S n ≤ n/2 := by
  induction n with
  | zero =>
    have v : tambourSum S 0 = 0 := sum_eq_zero fun z h => tambour_start (u _ h).pos
    rw [v]
    norm_num
  | succ n ih =>
    have a : ((tambourCut S (n+1)).card:ℝ) ≤ 2^n := by exact_mod_cast tambour_odd u n
    have b : ((tambourCut S (n+1)).card:ℝ)/2^(n+1) ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),pow_succ]
      linarith
    refine (tambour_increment S n).trans ((add_le_add ih b).trans_eq ?_)
    push_cast
    ring

noncomputable def tambourTail (n : ℕ) : ℝ :=
  (n+2:ℝ)/2^n+130*(49/50)^(n+1)

lemma tambour_diff (n : ℕ) :
    tambourTail n = tambourTail (n+1) + ((n+1:ℝ)+13/5*(2*(49/50))^(n+1))/2^(n+1) := by
  unfold tambourTail
  push_cast
  rw [mul_pow,add_div _ (13/5*_),mul_div_assoc,show (2:ℝ)^(n+1)*(49/50)^(n+1) / 2^(n+1) =
    (49/50)^(n+1) from mul_div_cancel_left₀ _ (by positivity)]
  rw [pow_succ (2:ℝ),pow_succ (49/50:ℝ) (n+1)]
  ring

lemma tambour_high (v : DamasseFresh t x)
    (u : ∀ z ∈ S, Odd z ∧ ∃ i < t, T^[i] x = z) (n : ℕ) :
    tambourSum S (n+1) + tambourTail (n+1) ≤ tambourSum S n + tambourTail n := by
  have b := tambour_count v u (n+1)
  have e : ((tambourCut S (n+1)).card:ℝ) ≤ n+1+((flannelImage (n+1)).card:ℝ) := by
    exact_mod_cast b
  have a := div_le_div_of_nonneg_right
    (e.trans (add_le_add_right (tambour_image (n+1)) _))
    (show (0:ℝ) ≤ 2^(n+1) by positivity)
  rw [tambour_diff n]
  linarith only [a,tambour_increment S n]

end CollatzConjecture.Ceiling.ShiftedParityCover

namespace CollatzConjecture.Ceiling.ShiftedParityCover
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity ShortcutImageBound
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


lemma tambour_close (S : Finset ℕ) (g : S.card < n) :
    (∑ z ∈ S, 1/(z:ℝ)) ≤ tambourSum S n + 1/2 := by
  have p : (S.card:ℝ)/2^n ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    have w := Nat.pow_le_pow_right (by decide : 0 < 2) (show S.card+1 ≤ n by omega)
    rw [pow_succ] at w
    exact_mod_cast (Nat.mul_le_mul_right 2 (Nat.lt_two_pow_self (n:=S.card)).le).trans w
  have h (z : ℕ) : 1/(z:ℝ) ≤ tambourWeight n z + 1/2^n := by
    exact sub_le_iff_le_add.mp (le_max_right ..)
  refine (sum_le_sum (s:=S) (fun z _ => h z)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one_div]
  exact add_le_add le_rfl p

set_option maxRecDepth 4096 in
lemma tambour_numeric : tambourTail 80 < 51/2 := by norm_num [tambourTail]

set_option maxRecDepth 4096 in
/-- Uniform charge on any subset of the odd values on any
injective segment, including a possible visit to 1. -/
theorem tambour_reciprocal (v : DamasseFresh t x)
    (u : ∀ z ∈ S, Odd z ∧ ∃ i < t, T^[i] x = z) :
    (∑ z ∈ S, 1/(z:ℝ)) < 66 := by
  have b (n : ℕ) : tambourSum S (80+n)+tambourTail (80+n) ≤
      tambourSum S 80 + tambourTail 80 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (tambour_high v u (80+n)).trans ih
  have a : tambourTail 80 < 51/2 := tambour_numeric
  have q : tambourSum S 80 ≤ 40 := by
    exact (tambour_low (fun z h => (u z h).1) 80).trans_eq (by norm_num)
  have f : 0 ≤ tambourTail (80+S.card) := by unfold tambourTail;positivity
  have w := tambour_close S (n:=80+S.card) (by omega)
  linarith only [w,b S.card,f,a,q]

end CollatzConjecture.Ceiling.ShiftedParityCover

namespace CollatzConjecture.Ceiling.ShiftedParityCover
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity ShortcutImageBound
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


/-- Fully quantitative correction using only the image estimate. -/
theorem tambour_correction (l : 0 < x) (v : DamasseFresh t x) :
    2^t * T^[t] x < (3^shortcutOddCount t x * x)*2^32 := by
  obtain ⟨S,_,u,e⟩ := paduasoy_path
    (x:=x) (t:=t) (fun i _ => shortcutIterate_pos l i) v
  have b := damasse_product S (fun z h => (u z h).1.pos)
  have f : Real.exp ((∑ z ∈ S, 1/(z:ℝ))/3) < 2^32 := by
    rw [← Real.lt_log_iff_exp_lt (by positivity),Real.log_pow]
    push_cast
    linarith only [Real.log_two_gt_d9,tambour_reciprocal v u]
  have p := b.trans_lt (pow_lt_pow_left₀ f (Real.exp_pos _).le (by decide : 6 ≠ 0))
  have c := mul_lt_mul_of_pos_left p (by positivity : 0 < ((3:ℝ)^shortcutOddCount t x*x)^6)
  rw [← e,← mul_pow,pow_lt_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : 6 ≠ 0)] at c
  exact_mod_cast c

def TambourPass (t x : ℕ) := (3^shortcutOddCount t x*x)*2^32 ≤ 2^t

lemma tambour_late (l : 0 < x) (p : TambourPass t x) : 32 ≤ t := by
  have b : 2^32 ≤ 2^t := (Nat.le_mul_of_pos_left _
    (show 0 < 3^shortcutOddCount t x*x by positivity)).trans p
  exact le_of_not_gt fun h => b.not_gt (Nat.pow_lt_pow_of_lt (by decide) h)

/-- Every passing date certifies a periodic terminal.
There is no reciprocal-sum hypothesis. -/
theorem tambour_periodic (l : 0 < x) (p : TambourPass t x) :
    DamasseLoop (T^[t] x) := by
  have a : ¬DamasseFresh t x := by
    intro v
    exact (Nat.le_mul_of_pos_right _ (shortcutIterate_pos l t)).not_gt
      ((tambour_correction l v).trans_le p)
  unfold DamasseFresh at a
  push Not at a
  obtain ⟨j,g,i,h,e⟩ := a
  exact damasse_move (fjord_loop h e) (h.trans g).le

end CollatzConjecture.Ceiling.ShiftedParityCover

namespace CollatzConjecture.Ceiling.ShiftedParityCover
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity ShortcutImageBound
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


theorem tambour_bounded (l : 0 < x) :
    Bounded x ↔ ∃ t, TambourPass t x := by
  constructor
  · intro h
    obtain ⟨i,k,q⟩ := fjord_periodic h
    have e := damasse_lap (show 0 < T^[i] x from shortcutIterate_pos l i) q
    obtain ⟨m,r⟩ := damasse_expand (by positivity) e (3^shortcutOddCount i x*(x*2^32))
    refine ⟨i+(k+1)*m,?_⟩
    rw [TambourPass,damasse_add,damasse_laps q,pow_add,pow_mul,pow_add,pow_mul,
      mul_comm (3^shortcutOddCount i x),mul_assoc,mul_assoc]
    exact r.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^i))
  rintro ⟨t,p⟩
  obtain ⟨_,u⟩ := tambour_periodic l p
  exact (fjord_bound (fjord_step ..)).mpr (fjord_recur u)

lemma tambour_short (l : 0 < x) (h : Bounded x) :
    ∃ t, TambourPass t x ∧ 2^t < 3^shortcutOddCount t x * (2*x) * 2^32 := by
  have v := (tambour_bounded l).mp h
  have a := Nat.find_spec v
  have b : ∀ i < Nat.find v, ¬TambourPass i x := fun _ => Nat.find_min v
  generalize Nat.find v = t at a b
  refine ⟨t,a,?_⟩
  cases t with
  | zero => have := tambour_late l a;omega
  | succ t =>
    have w : 2^t < 3^shortcutOddCount t x*x*2^32 := lt_of_not_ge (b t (by omega))
    have p : 3^shortcutOddCount t x ≤ 3^shortcutOddCount (t+1) x := by
      rw [damasse_next]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ]
    have f := Nat.mul_lt_mul_of_pos_right w (by decide : 0 < 2)
    refine f.trans_le ?_
    rw [show 3^shortcutOddCount t x*x*2^32*2 =
      3^shortcutOddCount t x*(2*x)*2^32 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ p)

end CollatzConjecture.Ceiling.ShiftedParityCover

namespace CollatzConjecture.Ceiling.ShiftedParityCover
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity ShortcutImageBound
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


def tambourBox (n j : ℕ) := 2^n / 3^j

def TambourCover (x : ℕ) :=
  ∃ n j : ℕ, x ≤ tambourBox n j ∧ tambourBox n j < 2*x ∧ shortcutOddCount (n+32) x = j

lemma tambour_box (h : shortcutOddCount (n+32) x = j) :
    TambourPass (n+32) x ↔ x ≤ tambourBox n j := by
  rw [TambourPass,h,pow_add 2,Nat.mul_le_mul_right_iff (by positivity),
    tambourBox,Nat.le_div_iff_mul_le (by positivity),mul_comm (3^j)]

/-- The selected intervals with their exact count constraints
cover precisely the bounded members of the positive integers. -/
theorem tambour_cover (l : 0 < x) : TambourCover x ↔ Bounded x := by
  constructor
  · rintro ⟨n,j,p,_,e⟩
    exact (tambour_bounded l).mpr ⟨n+32,(tambour_box e).mpr p⟩
  intro h
  obtain ⟨t,a,b⟩ := tambour_short l h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (tambour_late l a)
  refine ⟨n,shortcutOddCount (n+32) x,(tambour_box rfl).mp a,?_,rfl⟩
  rw [tambourBox,Nat.div_lt_iff_lt_mul (by positivity),mul_comm (2*x)]
  rw [pow_add 2] at b
  exact Nat.lt_of_mul_lt_mul_right b

theorem tambour_divergence :
    (∀ x : ℕ, 0 < x → TambourCover x) ↔ NoDivergentOrbit :=
  ⟨fun h x l => (tambour_cover l).mp (h x l),
    fun h x l => (tambour_cover l).mpr (h x l)⟩

end CollatzConjecture.Ceiling.ShiftedParityCover
