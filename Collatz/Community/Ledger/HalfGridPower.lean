import Collatz.Community.Ledger.JointOffsetEnergy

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
# Half of the frequency columns on every binary word

Take the project's shortcut map and pathWeight P along n = 4k steps.
Use Q = 16^k, q = (3/4)^k. For each 0 <= x < Q shift x to
Y = x + q (x/P - x). For positive x, x/P = x + B/3^J in the
affine word Q T^n x = 3^J x + B.

pluotGrid sums the squared norms of the first Q/2 powers of
exp(2 pi i Y / Q), with each geometric sum divided by Q. It
has no condition on the itinerary or the target of an input.

* nectarine_box and nectarine_gap. The points remain inside the
  grid, with room for a common summable majorant at both ends.
* pluot_fourier. The grid power tends to 3/8 + E / pi^2, for E
  the reciprocal-square sum over positive odd starts missing 1.
  The origin contributes 1/4 and the reflected end contributes 1/8.
* pluot_same. After subtracting 3/8 and multiplying by pi^2, the
  difference from the moving gap-list energy tends to zero.
* pluot_agreement. A cofinal upper at 3/8 is equivalent to zero
  agreement obstruction for any CommonLaw. The upper remains open.

Uses the community shortcut, visit labels and path product.
Thanks to Fugue for checking the two ends in #general (6708ead7).
The general slope test in n-8e7f51339d is separate paper work.
-/

namespace CollatzConjecture.Ceiling.HalfGridPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare JointOffsetEnergy CommonOrbitPower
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


/-- x/P_n(x) = x + B/3^J. This version uses only factors from the
positive shortcut walk. A full grid fits without wraparound. -/
noncomputable def nectarineLift (n x : ℕ) := (x:ℝ) / pathWeight x n

lemma nectarine_up (n x : ℕ) : (x:ℝ) ≤ nectarineLift n x := by
  apply (le_div_iff₀ (path_range x n).1).mpr
  exact mul_le_of_le_one_right (Nat.cast_nonneg x) (path_range x n).2

lemma nectarine_even (n x : ℕ) :
    nectarineLift (n+1) (2*x) = 2*nectarineLift n x := by
  unfold nectarineLift
  rw [pathWeight,T_even,even_factor,one_mul,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]

lemma nectarine_odd (n : ℕ) (g : Odd x) :
    nectarineLift (n+1) x = 2/3*nectarineLift n (T x) := by
  have t := (path_range (T x) n).1
  have r : 0 < (x:ℝ) := by exact_mod_cast g.pos
  have a : 2*(T x:ℝ) = 3*x+1 := by exact_mod_cast T_odd g
  unfold nectarineLift
  rw [pathWeight,factor,ite_eq_left g]
  field_simp
  nlinarith

lemma nectarine_box (u : x < 2^n*m) :
    nectarineLift n x < 2^n*(m:ℝ) := by
  induction n generalizing x m with
  | zero =>
    simp only [pow_zero,one_mul] at u
    simpa [nectarineLift,pathWeight] using u
  | succ n ih =>
    rw [pow_succ,mul_right_comm] at u
    rw [pow_succ]
    rcases Nat.even_or_odd x with ⟨y,e⟩|o
    · rw [show x=2*y by omega,nectarine_even]
      linarith [ih (x:=y) (m:=m) (by omega)]
    have b : T x < 2^n*(3*m) := by
      rw [mul_left_comm]
      have := T_odd o
      omega
    rw [nectarine_odd n o]
    have z := ih b
    push_cast at z
    linarith

end CollatzConjecture.Ceiling.HalfGridPower

namespace CollatzConjecture.Ceiling.HalfGridPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare JointOffsetEnergy CommonOrbitPower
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


def nectarineQ (k : ℕ) := 16^k
noncomputable def nectarineRate (k : ℕ) := (3/4:ℝ)^k
noncomputable def nectarineY (k x : ℕ) :=
  x + nectarineRate k * (nectarineLift (4*k) x - x)

lemma nectarine_pos (k : ℕ) : 0 < (nectarineQ k:ℝ) := by
  unfold nectarineQ
  positivity

lemma nectarine_q (k : ℕ) : (nectarineQ k:ℝ) = 2^(4*k) := by
  rw [nectarineQ,pow_mul]
  push_cast
  norm_num

lemma nectarine_small (h : 0 < k) : nectarineRate k ≤ 3/4 := by
  simpa [nectarineRate] using
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) (show 1 ≤ k from h))

lemma nectarine_left (k x : ℕ) : (x:ℝ) ≤ nectarineY k x := by
  unfold nectarineY nectarineRate
  exact le_add_of_nonneg_right
    (mul_nonneg (by positivity) (sub_nonneg.mpr (nectarine_up ..)))

lemma nectarine_right (a : x < nectarineQ k) :
    nectarineY k x ≤ x + nectarineRate k * ((nectarineQ k:ℝ)-x) := by
  have b : x < 2^(4*k)*1 := by
    rw [pow_mul,mul_one,show (2:ℕ)^4 = 16 by decide]
    exact a
  have t := nectarine_box b
  rw [Nat.cast_one,mul_one,← nectarine_q] at t
  unfold nectarineY
  unfold nectarineRate
  gcongr

lemma nectarine_gap (h : 0 < k) (a : x < nectarineQ k) :
    ((nectarineQ k:ℝ)-x)/4 ≤ (nectarineQ k:ℝ)-nectarineY k x := by
  have e := (show (x:ℝ) < nectarineQ k by exact_mod_cast a)
  linarith [nectarine_right a,mul_le_mul_of_nonneg_right (nectarine_small h)
    (sub_nonneg.mpr e.le)]

lemma nectarine_q_top : Tendsto (fun k => (nectarineQ k:ℝ)) atTop atTop := by
  simpa [nectarineQ] using
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<16))

lemma nectarine_rate_zero : Tendsto nectarineRate atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)

end CollatzConjecture.Ceiling.HalfGridPower

namespace CollatzConjecture.Ceiling.HalfGridPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare JointOffsetEnergy CommonOrbitPower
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


lemma nectarine_safe (l : 0 < x) (g : ¬reachesTarget 1 x) : 7 ≤ x := by
  by_contra! h
  have v : ∃ t, T^[t] x = 1 := by
    interval_cases x
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨4,rfl⟩
    exact ⟨6,rfl⟩
  exact g ((reachesOne_iff_shortcut x).mpr v)

lemma nectarine_good (l : 0 < x) (g : ¬reachesTarget 1 x) :
    21/22 ≤ factor x := by
  have p : 7 ≤ (x:ℝ) := by exact_mod_cast nectarine_safe l g
  rw [factor]
  split
  · exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  norm_num

lemma nectarine_lower (l : 0 < x) (g : ¬reachesTarget 1 x) (n : ℕ) :
    (21/22:ℝ)^n ≤ pathWeight x n := by
  induction n generalizing x with
  | zero => simp [pathWeight]
  | succ n ih =>
    rw [pathWeight,pow_succ']
    have u : 0 < T x := shortcut_positive l 1
    have e : ¬reachesTarget 1 (T x) := fun j => g ((shortcut_one x 1).mpr j)
    exact mul_le_mul (nectarine_good l g) (ih u e) (by positivity) (factor_pos _).le

lemma nectarine_miss (l : 0 < x) (g : ¬reachesTarget 1 x) :
    Tendsto (fun k => nectarineY k x) atTop (𝓝 (x:ℝ)) := by
  have a := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ (3/4)/(21/22)^4) (by norm_num)).mul_const (x:ℝ)
  rw [zero_mul] at a
  have t := a.const_add (x:ℝ)
  rw [add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun k => nectarine_left k x) (fun k => ?_)
  rw [div_pow,← pow_mul,nectarineY,nectarineRate]
  have e : nectarineLift (4*k) x ≤ (x:ℝ)/(21/22)^(4*k) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg x) (by positivity) (nectarine_lower l g _)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  gcongr
  exact (sub_le_self _ (Nat.cast_nonneg x)).trans e

end CollatzConjecture.Ceiling.HalfGridPower

namespace CollatzConjecture.Ceiling.HalfGridPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare JointOffsetEnergy CommonOrbitPower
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


lemma nectarine_loop (m : ℕ) : pathWeight 1 (2*m) = (3/4:ℝ)^m := by
  induction m with
  | zero => simp [pathWeight]
  | succ m ih =>
    rw [Nat.mul_succ,pathWeight,pathWeight,show T 1 = 2 from rfl,show T 2 = 1 from rfl,
      ih,pow_succ']
    norm_num [factor]

lemma nectarine_after (e : T^[t] x = 1) (u : t ≤ k) :
    pathWeight x (4*k) ≤ (3/4:ℝ)^(k+(k-t)) := by
  refine (path_anti x (show t+2*(k+(k-t)) ≤ 4*k by omega)).trans ?_
  rw [path_later,e,nectarine_loop]
  exact mul_le_of_le_one_left (by positivity) (path_range x t).2

lemma nectarine_large (l : 0 < x) (e : T^[t] x = 1) (u : t ≤ k) (v : 0 < k) :
    (4/3:ℝ)^(k-t) ≤ nectarineY k x := by
  have p := (path_range x (4*k)).1
  have c := nectarine_after e u
  have g : 1 ≤ (x:ℝ) := by exact_mod_cast l
  calc
    (4/3:ℝ)^(k-t) = nectarineRate k / (3/4:ℝ)^(k+(k-t)) := by
      rw [nectarineRate,pow_add,show (4/3:ℝ) = (3/4)⁻¹ by norm_num,inv_pow]
      field_simp
    _ ≤ nectarineRate k * ((x:ℝ)/pathWeight x (4*k)) := by
      rw [← mul_div_assoc]
      have r : 0 ≤ nectarineRate k := by unfold nectarineRate;positivity
      exact (div_le_div_of_nonneg_left r p c).trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right r g) p.le)
    _ ≤ nectarineY k x := by
      rw [nectarineY,nectarineLift]
      have r := nectarine_small v
      nlinarith [mul_nonneg (sub_nonneg.mpr (show nectarineRate k ≤ 1 by linarith))
        (Nat.cast_nonneg x : (0:ℝ) ≤ x)]

lemma nectarine_hit (l : 0 < x) (g : reachesTarget 1 x) :
    Tendsto (fun k => nectarineY k x) atTop atTop := by
  obtain ⟨t,e⟩ := (reachesOne_iff_shortcut x).mp g
  apply tendsto_atTop.2
  intro b
  obtain ⟨m,h⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4/3)).eventually
      (eventually_ge_atTop b))
  filter_upwards [eventually_ge_atTop (t+m+1)] with k u
  exact (h (k-t) (by omega)).trans (nectarine_large l e (by omega) (by omega))

end CollatzConjecture.Ceiling.HalfGridPower

namespace CollatzConjecture.Ceiling.HalfGridPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare JointOffsetEnergy CommonOrbitPower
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


noncomputable def nectarineZ (k b : ℕ) :=
  (nectarineQ k:ℝ) - nectarineY k (nectarineQ k-b)

lemma nectarine_late (x : ℕ) : ∀ᶠ k in atTop, 2*x < nectarineQ k := by
  filter_upwards [nectarine_q_top.eventually (eventually_gt_atTop ((2*x:ℕ):ℝ))]
    with k h
  exact_mod_cast h

lemma nectarine_edges (l : 0 < b) (h : b ≤ nectarineQ k) :
    (b:ℝ)-nectarineRate k*b ≤ nectarineZ k b ∧ nectarineZ k b ≤ b := by
  have t := nectarine_left k (nectarineQ k-b)
  have g := nectarine_right (k:=k) (x:=nectarineQ k-b) (by omega)
  rw [Nat.cast_sub h] at t g
  rw [nectarineZ]
  constructor <;> linarith

lemma nectarine_back (l : 0 < b) :
    Tendsto (fun k => nectarineZ k b) atTop (𝓝 (b:ℝ)) := by
  have e := (nectarine_rate_zero.mul_const (b:ℝ)).const_sub (b:ℝ)
  rw [zero_mul,sub_zero] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' e tendsto_const_nhds ?_ ?_
  · filter_upwards [nectarine_late b] with k h
    exact (nectarine_edges l (by omega)).1
  filter_upwards [nectarine_late b] with k h
  exact (nectarine_edges l (by omega)).2

lemma nectarine_left_big (l : 0 < x) (g : reachesTarget 1 x) :
    Tendsto (fun k => min (nectarineY k x) ((nectarineQ k:ℝ)-nectarineY k x))
      atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_gt_atTop 0, nectarine_late x,
    (nectarine_hit l g).eventually (eventually_ge_atTop b),
    nectarine_q_top.eventually (eventually_ge_atTop (4*b+x))] with k h r a e
  exact le_min a (le_trans (by linarith) (nectarine_gap (x:=x) h (by omega)))

end CollatzConjecture.Ceiling.HalfGridPower

namespace CollatzConjecture.Ceiling.HalfGridPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare JointOffsetEnergy CommonOrbitPower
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


/-- The nonzero half-band summand, with phase distance y measured
in grid units. Either endpoint can be used on an even grid. -/
noncomputable def pluotTerm (k : ℕ) (y : ℝ) :=
  (Real.sin (Real.pi*y/2) /
    ((nectarineQ k:ℝ)*Real.sin (Real.pi*y/(nectarineQ k:ℝ))))^2

noncomputable def pluotAt (y : ℝ) :=
  (Real.sin (Real.pi*y/2)/(Real.pi*y))^2

lemma pluot_sinc (X Q : ℝ) (p : 0 < Q) :
    Q*Real.sin (Real.pi*X/Q) = Real.pi*X*Real.sinc (Real.pi*X/Q) := by
  by_cases a : X = 0
  · simp [a]
  rw [Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero Real.pi_ne_zero a) p.ne')]
  have r := Real.pi_ne_zero
  field_simp

lemma pluot_limit (p : 0 < X) (v : Tendsto f atTop (𝓝 X)) :
    Tendsto (fun k => pluotTerm k (f k)) atTop (𝓝 (pluotAt X)) := by
  have a := v.const_mul Real.pi
  have b := Real.continuous_sinc.continuousAt.tendsto.comp
    (a.div_atTop nectarine_q_top)
  rw [Real.sinc_zero] at b
  have d := a.mul b
  rw [mul_one] at d
  have r := Real.continuous_sin.continuousAt.tendsto.comp (a.div_const 2)
  refine ((r.div d (by positivity)).pow 2).congr fun k => ?_
  rw [pluotTerm,pluot_sinc _ _ (nectarine_pos _)]
  rfl

end CollatzConjecture.Ceiling.HalfGridPower

namespace CollatzConjecture.Ceiling.HalfGridPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare JointOffsetEnergy CommonOrbitPower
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


lemma pluot_sine (l : 0 ≤ X) (p : 0 < Y) (e : 2*X ≤ Y) :
    2*X ≤ Y*Real.sin (Real.pi*X/Y) := by
  have g : Real.pi*X/Y ≤ Real.pi/2 := by
    apply (div_le_iff₀ p).mpr
    nlinarith [Real.pi_pos]
  have v := Real.mul_le_sin (by positivity) g
  have a := Real.pi_ne_zero
  have b := mul_le_mul_of_nonneg_left v p.le
  rwa [show Y*(2/Real.pi*(Real.pi*X/Y)) = 2*X by field_simp] at b

lemma pluot_den (l : 0 < X) (h : X < Y) :
    2*min X (Y-X) ≤ Y*Real.sin (Real.pi*X/Y) := by
  have a := l.trans h
  rcases le_total X (Y-X) with t|t
  · rw [min_eq_left t]
    exact pluot_sine l.le a (by linarith)
  rw [min_eq_right t]
  have z := pluot_sine (sub_nonneg.mpr h.le) a (show 2*(Y-X) ≤ Y by linarith)
  rwa [show Real.pi*(Y-X)/Y = Real.pi - Real.pi*X/Y by field_simp,
    Real.sin_pi_sub] at z

lemma pluot_bound (k : ℕ) (p : 0 < X)
    (e : X ≤ 2*min Y ((nectarineQ k:ℝ)-Y)) :
    pluotTerm k Y ≤ 1/X^2 := by
  have a : 0 < Y := by linarith [min_le_left Y ((nectarineQ k:ℝ)-Y)]
  have b : Y < nectarineQ k := by linarith [min_le_right Y ((nectarineQ k:ℝ)-Y)]
  have t := e.trans (pluot_den a b)
  rw [pluotTerm,div_pow]
  apply div_le_div₀ zero_le_one _ (sq_pos_of_pos p) (by gcongr)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)

lemma pluot_drop (l : 0 < x) (g : reachesTarget 1 x) :
    Tendsto (fun k => pluotTerm k (nectarineY k x)) atTop (𝓝 0) := by
  have v := nectarine_left_big l g
  have t := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp v)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall (fun k => sq_nonneg _)) ?_
  filter_upwards [v.eventually (eventually_gt_atTop 0)] with k a
  exact pluot_bound k a (by linarith)

end CollatzConjecture.Ceiling.HalfGridPower

namespace CollatzConjecture.Ceiling.HalfGridPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare JointOffsetEnergy CommonOrbitPower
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


/-- The two sums use opposite ends of one complete grid. The midpoint
goes to the left sum. Reflection preserves the squared sine quotient. -/
noncomputable def pluotLeft (k x : ℕ) :=
  if 0 < x ∧ 2*x ≤ nectarineQ k then pluotTerm k (nectarineY k x) else 0
noncomputable def pluotRight (k b : ℕ) :=
  if 0 < b ∧ 2*b < nectarineQ k then pluotTerm k (nectarineZ k b) else 0

lemma pluot_price (l : 0 < x) (h : x/2 ≤ 2*min X ((nectarineQ k:ℝ)-X)) :
    pluotTerm k X ≤ 4*(1/(x:ℝ)^2) := by
  have t := pluot_bound k (show (0:ℝ)<x/2 by positivity) h
  convert t using 1
  ring

lemma pluot_left_bound (h : 0 < k) (x : ℕ) :
    ‖pluotLeft k x‖ ≤ 4*(1/(x:ℝ)^2) := by
  rw [pluotLeft]
  split
  next v =>
    have t : 2*(x:ℝ) ≤ nectarineQ k := by exact_mod_cast v.2
    have r := nectarine_gap (x:=x) h (by omega)
    rw [Real.norm_of_nonneg (show 0 ≤ pluotTerm k (nectarineY k x) from sq_nonneg _)]
    apply pluot_price v.1
    have p := nectarine_left k x
    rcases min_choice (nectarineY k x) ((nectarineQ k:ℝ)-nectarineY k x)
      with e | e <;> rw [e] <;> linarith
  rw [norm_zero]
  positivity

lemma pluot_right_bound (h : 0 < k) (b : ℕ) :
    ‖pluotRight k b‖ ≤ 4*(1/(b:ℝ)^2) := by
  rw [pluotRight]
  split
  next v =>
    have t : 2*(b:ℝ) < nectarineQ k := by exact_mod_cast v.2
    obtain ⟨p,q⟩ := nectarine_edges (k:=k) v.1 (by omega)
    have r := mul_le_mul_of_nonneg_right (nectarine_small h) (Nat.cast_nonneg b)
    rw [Real.norm_of_nonneg (show 0 ≤ pluotTerm k (nectarineZ k b) from sq_nonneg _)]
    apply pluot_price v.1
    rcases min_choice (nectarineZ k b) ((nectarineQ k:ℝ)-nectarineZ k b)
      with e | e <;> rw [e] <;> linarith
  rw [norm_zero]
  positivity

end CollatzConjecture.Ceiling.HalfGridPower

namespace CollatzConjecture.Ceiling.HalfGridPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare JointOffsetEnergy CommonOrbitPower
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


lemma pluot_odd (g : Odd x) : pluotAt x = (1/Real.pi^2)*(1/(x:ℝ)^2) := by
  obtain ⟨m,e⟩ := g
  rw [pluotAt,e]
  push_cast
  rw [show Real.pi*(2*(m:ℝ)+1)/2=Real.pi/2+(m:ℝ)*Real.pi by ring,
    Real.sin_add_nat_mul_pi,Real.sin_pi_div_two,mul_one,div_pow,mul_pow,← pow_mul,
    mul_comm m 2,pow_mul]
  norm_num
  ring

lemma pluot_even (g : Even x) : pluotAt x = 0 := by
  obtain ⟨m,e⟩ := g
  rw [pluotAt,e,Nat.cast_add,
    show Real.pi*((m:ℝ)+m)/2=(m:ℝ)*Real.pi by ring,Real.sin_nat_mul_pi]
  simp

lemma pluot_left (x : ℕ) :
    Tendsto (fun k => pluotLeft k x) atTop (𝓝 ((1/Real.pi^2)*kumquatAll x)) := by
  by_cases l : 0 < x
  · have t : Tendsto (fun k => pluotTerm k (nectarineY k x)) atTop
        (𝓝 ((1/Real.pi^2)*kumquatAll x)) := by
      by_cases g : reachesTarget 1 x
      · rw [kumquatAll,ite_eq_right (fun v => v.2 g),mul_zero]
        exact pluot_drop l g
      have e := pluot_limit (by exact_mod_cast l : (0:ℝ)<x) (nectarine_miss l g)
      rcases Nat.even_or_odd x with a | a
      · rw [pluot_even a] at e
        rw [kumquatAll,ite_eq_right (fun v => Nat.not_odd_iff_even.mpr a v.1),mul_zero]
        exact e
      rw [pluot_odd a] at e
      rw [kumquatAll,ite_eq_left (show KumquatBad x from ⟨a,g⟩)]
      exact e
    refine t.congr' ?_
    filter_upwards [nectarine_late x] with k r
    rw [pluotLeft,ite_eq_left (And.intro l r.le)]
  simp [pluotLeft,l,kumquatAll,KumquatBad,show ¬Odd x from fun g => l g.pos]

lemma pluot_right (x : ℕ) :
    Tendsto (fun k => pluotRight k x) atTop (𝓝 (pluotAt x)) := by
  by_cases l : 0 < x
  · refine (pluot_limit (by exact_mod_cast l : (0:ℝ)<x) (nectarine_back l)).congr' ?_
    filter_upwards [nectarine_late x] with k r
    rw [pluotRight,ite_eq_left (And.intro l r)]
  simp [pluotRight,show x=0 by omega,pluotAt]

end CollatzConjecture.Ceiling.HalfGridPower

namespace CollatzConjecture.Ceiling.HalfGridPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare JointOffsetEnergy CommonOrbitPower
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


lemma pluot_basel : (∑' x : ℕ, pluotAt x) = 1/8 := by
  let g (x : ℕ) := (1:ℝ)/(x:ℝ)^2
  have v : HasSum g (Real.pi^2/6) := hasSum_zeta_two
  have e : HasSum (fun x => g (2*x)) ((1/4)*(Real.pi^2/6)) := by
    refine (v.mul_left (1/4)).congr_fun fun x => ?_
    unfold g
    push_cast
    ring
  have h : Summable (fun x => g (2*x+1)) :=
    v.summable.comp_injective (fun i j (t : 2*i+1=2*j+1) => by omega)
  have a : (∑' x, g (2*x+1)) = Real.pi^2/8 := by
    have r := (e.even_add_odd (f:=g) h.hasSum).unique v
    linarith
  have b : HasSum (fun x : ℕ => pluotAt ((2*x+1:ℕ):ℝ))
      ((1/Real.pi^2)*(∑' x, g (2*x+1))) := by
    refine (h.hasSum.mul_left (1/Real.pi^2)).congr_fun fun x => ?_
    exact pluot_odd (show Odd (2*x+1) from ⟨x,rfl⟩)
  have c : HasSum (fun x : ℕ => pluotAt ((2*x:ℕ):ℝ)) 0 := by
    refine (hasSum_zero (β:=ℕ) (α:=ℝ)).congr_fun fun x => ?_
    exact pluot_even (even_two_mul x)
  rw [(c.even_add_odd (f:=fun x : ℕ => pluotAt x) b).tsum_eq,zero_add,a]
  have z := Real.pi_ne_zero
  field_simp

end CollatzConjecture.Ceiling.HalfGridPower

namespace CollatzConjecture.Ceiling.HalfGridPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare JointOffsetEnergy CommonOrbitPower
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


/-- Half of the frequencies on the complete shifted grid with origin
separated, and the midpoint on the positive side. -/
noncomputable def pluotPower (k : ℕ) :=
  1/4 + (∑ x ∈ range (nectarineQ k), pluotLeft k x) +
    ∑ b ∈ range (nectarineQ k), pluotRight k b

lemma pluot_full (k : ℕ) :
    pluotPower k = 1/4 + (∑' x, pluotLeft k x) + ∑' b, pluotRight k b := by
  have a : ∀ x ∉ range (nectarineQ k), pluotLeft k x = 0 := by
    intro x e
    rw [mem_range] at e
    rw [pluotLeft,ite_eq_right (by omega)]
  have b : ∀ x ∉ range (nectarineQ k), pluotRight k x = 0 := by
    intro x e
    rw [mem_range] at e
    rw [pluotRight,ite_eq_right (by omega)]
  rw [pluotPower,tsum_eq_sum a,tsum_eq_sum b]

/-- Every word occurs. The two sides of the grid have different
limits. The excess over 3/8 is the joint offset energy divided by pi². -/
theorem pluot_power :
    Tendsto pluotPower atTop (𝓝 (3/8 + (∑' x, kumquatAll x)/Real.pi^2)) := by
  have u := hasSum_zeta_two.summable.mul_left 4
  have e := tendsto_tsum_of_dominated_convergence u pluot_left
    ((eventually_gt_atTop 0).mono fun _ h => pluot_left_bound h)
  have f := tendsto_tsum_of_dominated_convergence u pluot_right
    ((eventually_gt_atTop 0).mono fun _ h => pluot_right_bound h)
  rw [tsum_mul_left] at e
  rw [pluot_basel] at f
  have t := (e.const_add (1/4)).add f
  rw [show (1:ℝ)/4 + 1/Real.pi^2*(∑' x, kumquatAll x) + 1/8 =
    3/8 + (∑' x, kumquatAll x)/Real.pi^2 by ring] at t
  exact t.congr fun k => (pluot_full k).symm

theorem pluot_test :
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, pluotPower k < 3/8+ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  rw [← kumquat_zero]
  constructor
  · intro h
    by_contra v
    have e : 0 < (∑' x, kumquatAll x)/Real.pi^2 :=
      div_pos (lt_of_le_of_ne (tsum_nonneg (fun x => (kumquat_nn x).1)) (Ne.symm v))
        (by positivity)
    obtain ⟨N,t⟩ := eventually_atTop.1
      (pluot_power.eventually (lt_mem_nhds (show (3:ℝ)/8+
        (∑' x, kumquatAll x)/Real.pi^2/2 < 3/8+(∑' x, kumquatAll x)/Real.pi^2 by linarith)))
    obtain ⟨k,g,b⟩ := h _ (half_pos e) N
    exact (t k g).not_ge b.le
  intro v ε l N
  have t := pluot_power
  rw [v,zero_div,add_zero] at t
  exact ((eventually_ge_atTop N).and (t.eventually
    (gt_mem_nhds (show (3:ℝ)/8 < 3/8+ε by linarith)))).exists

end CollatzConjecture.Ceiling.HalfGridPower

namespace CollatzConjecture.Ceiling.HalfGridPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare JointOffsetEnergy CommonOrbitPower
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


lemma pluot_half (h : 0 < k) : 2*(nectarineQ k/2) = nectarineQ k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [nectarineQ,pow_succ]
  omega

lemma pluot_reflect (h : 0 < k) (X : ℝ) :
    pluotTerm k ((nectarineQ k:ℝ)-X) = pluotTerm k X := by
  let m := nectarineQ k / 2
  have a : 2*(m:ℝ) = nectarineQ k := by exact_mod_cast pluot_half h
  have p := nectarine_pos k
  unfold pluotTerm
  rw [show Real.pi*((nectarineQ k:ℝ)-X)/2 = (m:ℝ)*Real.pi - Real.pi*X/2 by
      rw [← a];ring,
    show Real.pi*((nectarineQ k:ℝ)-X)/(nectarineQ k:ℝ) =
      Real.pi - Real.pi*X/(nectarineQ k:ℝ) by field_simp,
    Real.sin_pi_sub,Real.sin_nat_mul_pi_sub,div_pow,div_pow,neg_sq,mul_pow,← pow_mul,
    mul_comm m 2,pow_mul]
  norm_num

lemma pluot_flip (h : 0 < k) :
    (∑ b ∈ range (nectarineQ k), pluotRight k b) =
    ∑ x ∈ (range (nectarineQ k)).filter (fun x => nectarineQ k < 2*x),
      pluotTerm k (nectarineY k x) := by
  simp only [pluotRight,← sum_filter]
  refine sum_bij' (fun b _ => nectarineQ k-b) (fun x _ => nectarineQ k-x)
    ?_ ?_ ?_ ?_ ?_
  · intro b e
    simp only [mem_filter,mem_range] at e ⊢
    omega
  · intro x e
    simp only [mem_filter,mem_range] at e ⊢
    omega
  · intro b e
    simp only [mem_filter,mem_range] at e
    omega
  · intro x e
    simp only [mem_filter,mem_range] at e
    omega
  intro b _
  exact pluot_reflect h _

lemma pluot_grid (h : 0 < k) :
    pluotPower k = 1/4 + ∑ x ∈ range (nectarineQ k),
      pluotTerm k (nectarineY k x) := by
  rw [pluotPower,pluot_flip h,add_assoc]
  congr 1
  rw [sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [pluotLeft]
  by_cases a : x = 0
  · simp [a,pluotTerm,nectarineY,nectarineLift]
  have z : 0 < x := by omega
  by_cases t : 2*x ≤ nectarineQ k
  · rw [ite_eq_left ⟨z,t⟩,ite_eq_right (not_lt.mpr t),add_zero]
  rw [ite_eq_right (by omega),ite_eq_left (by omega),zero_add]

end CollatzConjecture.Ceiling.HalfGridPower

namespace CollatzConjecture.Ceiling.HalfGridPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare JointOffsetEnergy CommonOrbitPower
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


noncomputable def pluotPhase (k : ℕ) (X : ℝ) :=
  Complex.exp (Complex.I * ((2*Real.pi*X/(nectarineQ k:ℝ):ℝ):ℂ))

noncomputable def pluotColumn (k : ℕ) (X : ℝ) :=
  (‖∑ j ∈ range (nectarineQ k/2), (pluotPhase k X)^j‖ / (nectarineQ k:ℝ))^2

lemma pluot_phase (k : ℕ) (X : ℝ) : ‖pluotPhase k X - 1‖^2 =
    4*Real.sin (Real.pi*X/(nectarineQ k:ℝ))^2 := by
  rw [pluotPhase,Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*Real.pi*X/(nectarineQ k:ℝ)/2=Real.pi*X/(nectarineQ k:ℝ) by ring,
    Real.norm_eq_abs,sq_abs]
  ring

lemma pluot_many (h : 0 < k) (X : ℝ) :
    ‖pluotPhase k X^(nectarineQ k/2)-1‖^2 = 4*Real.sin (Real.pi*X/2)^2 := by
  have t : 2*((nectarineQ k/2:ℕ):ℝ)=(nectarineQ k:ℝ) := by exact_mod_cast pluot_half h
  have w : ((nectarineQ k/2:ℕ):ℝ)*(2*Real.pi*X/(nectarineQ k:ℝ)) = Real.pi*X := by
    have z := nectarine_pos k
    field_simp
    rw [← t]
    ring
  have a : ((nectarineQ k/2:ℕ):ℂ)*(Complex.I*((2*Real.pi*X/(nectarineQ k:ℝ):ℝ):ℂ))
      = Complex.I*((Real.pi*X:ℝ):ℂ) := by
    conv => rhs; rw [← w]
    push_cast
    ring
  rw [pluotPhase,← Complex.exp_nat_mul,a,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,sq_abs]
  ring

lemma pluot_column (h : 0 < k) (l : 0 < X) (r : X < nectarineQ k) :
    pluotColumn k X = pluotTerm k X := by
  have g : 0 < Real.pi*X/(nectarineQ k:ℝ) := by have := nectarine_pos k;positivity
  have e : Real.pi*X/(nectarineQ k:ℝ) < Real.pi :=
    (div_lt_iff₀ (nectarine_pos _)).mpr (by gcongr)
  have z := Real.sin_pos_of_pos_of_lt_pi g e
  have v := congrArg (fun w : ℂ => ‖w‖^2) (geom_sum_mul (pluotPhase k X) (nectarineQ k/2))
  rw [norm_mul,mul_pow,pluot_phase,pluot_many h] at v
  rw [pluotColumn,pluotTerm,div_pow,div_pow,mul_pow]
  have p := nectarine_pos k
  field_simp
  linarith

end CollatzConjecture.Ceiling.HalfGridPower

namespace CollatzConjecture.Ceiling.HalfGridPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare JointOffsetEnergy CommonOrbitPower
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


lemma pluot_origin (h : 0 < k) : pluotColumn k (nectarineY k 0) = 1/4 := by
  have t : 2*((nectarineQ k/2:ℕ):ℝ) = (nectarineQ k:ℝ) := by exact_mod_cast pluot_half h
  have p := nectarine_pos k
  have e : (((nectarineQ k/2:ℕ):ℝ)/(nectarineQ k:ℝ)) = 1/2 :=
    (div_eq_div_iff p.ne' (by norm_num)).mpr (by linarith)
  simp [pluotColumn,pluotPhase,nectarineY,nectarineLift,e]
  norm_num

/-- Literal geometric sums, with no membership test at either end. -/
noncomputable def pluotGrid (k : ℕ) :=
  ∑ x ∈ range (nectarineQ k), pluotColumn k (nectarineY k x)

lemma pluot_unfold (h : 0 < k) : pluotGrid k = pluotPower k := by
  rw [pluot_grid h,pluotGrid]
  have z : 0 ∈ range (nectarineQ k) := mem_range.mpr (by unfold nectarineQ;positivity)
  have e : (1:ℝ)/4 = ∑ x ∈ range (nectarineQ k), if x = 0 then (1:ℝ)/4 else 0 := by
    simp [z]
  rw [e,← sum_add_distrib]
  refine sum_congr rfl fun x u => ?_
  by_cases a : x = 0
  · rw [a,pluot_origin h,ite_eq_left rfl]
    simp [pluotTerm,nectarineY,nectarineLift]
  rw [ite_eq_right a,zero_add]
  have p := mem_range.mp u
  have v : (x:ℝ) < nectarineQ k := by exact_mod_cast p
  apply pluot_column h
  · exact lt_of_lt_of_le (by exact_mod_cast Nat.pos_of_ne_zero a : (0:ℝ) < x)
      (nectarine_left k x)
  linarith [nectarine_gap h p]

theorem pluot_fourier :
    Tendsto pluotGrid atTop (𝓝 (3/8+(∑' x, kumquatAll x)/Real.pi^2)) := by
  refine pluot_power.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k h
  exact (pluot_unfold h).symm

end CollatzConjecture.Ceiling.HalfGridPower

namespace CollatzConjecture.Ceiling.HalfGridPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare JointOffsetEnergy CommonOrbitPower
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


/-- The gap-list square and the geometric sum on all binary words
have the same limiting excess, including the normalization. -/
theorem pluot_same :
    Tendsto (fun k => Real.pi^2*(pluotGrid k-3/8)-kiwiEnergy k (1-kumquatMove k))
      atTop (𝓝 0) := by
  have t := ((pluot_fourier.sub_const (3/8)).const_mul (Real.pi^2)).sub kumquat_move_limit
  have z := Real.pi_ne_zero
  rwa [add_sub_cancel_left,mul_div_cancel₀ _ (pow_ne_zero 2 z),sub_self] at t

/-- A cofinal upper bound at half of the frequencies is equivalent
to vanishing of the agreement obstruction, for every common law. -/
theorem pluot_agreement {μ : (Set ℕ → Prop) → ℝ} (g : CommonLaw μ) :
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, pluotGrid k < 3/8+ε) ↔
      obstruction μ = 0 := by
  rw [obstruction_zero_iff g,← pluot_test]
  constructor
  · intro a ε h N
    obtain ⟨k,v,t⟩ := a ε h (N+1)
    rw [pluot_unfold (by omega : 0 < k)] at t
    exact ⟨k,by omega,t⟩
  intro a ε h N
  obtain ⟨k,v,t⟩ := a ε h (N+1)
  exact ⟨k,by omega,by rw [pluot_unfold (by omega : 0 < k)];exact t⟩

end CollatzConjecture.Ceiling.HalfGridPower
