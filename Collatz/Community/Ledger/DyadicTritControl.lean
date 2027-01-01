import Collatz.Community.Ledger.RecordHeightStrips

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
Dyadic error summation for the record bound.

Continues RecordHeightStrips, for n-36c1d0078a and n-2988dae386.
The inputs here are the second-moment recursion for a single trit
and the local clock, width and digit estimates. No aggregate strip
bound or summability of the error is assumed.

* WarpEnergy.decay and WarpEnergy.root start at the trivial bounds
  for k=11,12,13, take outward rational bounds along three residue
  classes and prove rates at all dyadic scales k >= 30.
* WarpWindow.apply charges the central cells by their number and
  the remaining cells by their mass. WarpSiteBounds.total sums the
  resulting positive imbalances on every finite time triangle. The
  geometric majorant telescopes exactly at each doubling.
* warp_records_of_digit gives the strict factor 2^34 for the whole
  finite record count with separately chosen targets.

This checks the numerical implication in the paper estimate.
It does not derive the probabilistic inputs or assert descent.
-/

namespace CollatzConjecture.Ceiling.DyadicTritControl
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice RecordHeightStrips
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


/-- Recursion for the conditional second moment of one trit at length 2^k.
    Entries 11 through 13 are the only starting values used. -/
structure WarpEnergy (w : ℕ → ℝ) : Prop where
  start : ∀ i : ℕ, 11 ≤ i → i ≤ 13 → w i ≤ 1
  next : ∀ n : ℕ, w (n+14) ≤
    72*((n:ℝ)+16)*w (n+11)/2^(n+14) + 1/(2:ℝ)^(2^(n+2) : ℕ)

lemma WarpEnergy.round (h : WarpEnergy w) (b : w (n+11) ≤ X)
    (u : e ≤ 2^(n+2))
    (v : 72*((n:ℝ)+16)*X/2^(n+14) + 1/(2:ℝ)^e ≤ Y) : w (n+14) ≤ Y := by
  apply (h.next n).trans
  refine le_trans (add_le_add ?_ ?_) v
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)
  · exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) u)

end CollatzConjecture.Ceiling.DyadicTritControl

namespace CollatzConjecture.Ceiling.DyadicTritControl
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice RecordHeightStrips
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


lemma WarpEnergy.base30 (h : WarpEnergy w) : w 30 ≤ 1 / 2^70 := by
  have t12 : w 12 ≤ 1 := h.start _ (by decide) (by decide)
  have t15 : w 15 ≤ 1353 / 2^15 :=
    h.round (n:=1) (e:=8) t12 (by norm_num) (by norm_num)
  have t18 : w 18 ≤ 1903 / 2^23 :=
    h.round (n:=4) (e:=64) t15 (by norm_num) (by norm_num)
  have t21 : w 21 ≤ 1539 / 2^33 :=
    h.round (n:=7) (e:=200) t18 (by norm_num) (by norm_num)
  have t24 : w 24 ≤ 1407 / 2^46 :=
    h.round (n:=10) (e:=200) t21 (by norm_num) (by norm_num)
  have t27 : w 27 ≤ 1435 / 2^62 :=
    h.round (n:=13) (e:=200) t24 (by norm_num) (by norm_num)
  exact h.round (n:=16) (e:=200) t27 (by norm_num) (by norm_num)

end CollatzConjecture.Ceiling.DyadicTritControl

namespace CollatzConjecture.Ceiling.DyadicTritControl
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice RecordHeightStrips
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


lemma WarpEnergy.base31 (h : WarpEnergy w) : w 31 ≤ 1 / 2^76 := by
  have t13 : w 13 ≤ 1 := h.start _ (by decide) (by decide)
  have t16 : w 16 ≤ 649 / 2^15 :=
    h.round (n:=2) (e:=16) t13 (by norm_num) (by norm_num)
  have t19 : w 19 ≤ 1917 / 2^25 :=
    h.round (n:=5) (e:=128) t16 (by norm_num) (by norm_num)
  have t22 : w 22 ≤ 809 / 2^35 :=
    h.round (n:=8) (e:=200) t19 (by norm_num) (by norm_num)
  have t25 : w 25 ≤ 3 / 2^41 :=
    h.round (n:=11) (e:=200) t22 (by norm_num) (by norm_num)
  have t28 : w 28 ≤ 1621 / 2^67 :=
    h.round (n:=14) (e:=200) t25 (by norm_num) (by norm_num)
  exact h.round (n:=17) (e:=200) t28 (by norm_num) (by norm_num)

end CollatzConjecture.Ceiling.DyadicTritControl

namespace CollatzConjecture.Ceiling.DyadicTritControl
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice RecordHeightStrips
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


lemma WarpEnergy.base32 (h : WarpEnergy w) : w 32 ≤ 1 / 2^82 := by
  have t11 : w 11 ≤ 1 := h.start _ (by decide) (by decide)
  have t14 : w 14 ≤ 1089 / 2^13 :=
    h.round (n:=0) (e:=4) t11 (by norm_num) (by norm_num)
  have t17 : w 17 ≤ 1455 / 2^20 :=
    h.round (n:=3) (e:=32) t14 (by norm_num) (by norm_num)
  have t20 : w 20 ≤ 563 / 2^28 :=
    h.round (n:=6) (e:=200) t17 (by norm_num) (by norm_num)
  have t23 : w 23 ≤ 495 / 2^40 :=
    h.round (n:=9) (e:=200) t20 (by norm_num) (by norm_num)
  have t26 : w 26 ≤ 975 / 2^56 :=
    h.round (n:=12) (e:=200) t23 (by norm_num) (by norm_num)
  have t29 : w 29 ≤ 1063 / 2^74 :=
    h.round (n:=15) (e:=200) t26 (by norm_num) (by norm_num)
  exact h.round (n:=18) (e:=200) t29 (by norm_num) (by norm_num)

end CollatzConjecture.Ceiling.DyadicTritControl

namespace CollatzConjecture.Ceiling.DyadicTritControl
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice RecordHeightStrips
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


lemma warp_digit_coeff (n : ℕ) :
    72*((n:ℝ)+35)*2^19 ≤ (2:ℝ)^(n+33) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n.succ+33 = n+33+1 by omega, pow_succ (2:ℝ) (n+33), Nat.cast_succ]
    have hn : (0:ℝ) ≤ n := by positivity
    linarith

lemma warp_digit_tail (n : ℕ) : 89+6*n ≤ 2^(n+21) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n.succ+21 = n+21+1 by omega, pow_succ]
    omega

end CollatzConjecture.Ceiling.DyadicTritControl

namespace CollatzConjecture.Ceiling.DyadicTritControl
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice RecordHeightStrips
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


lemma warp_digit_step (n : ℕ) {X Y : ℝ} (p : 0 < X) (q : 0 < Y)
    (a : 72*((n:ℝ)+35)*2^19 ≤ Y) :
    72*((n:ℝ)+19+16)*(1/X)/Y + 1/(X*2^19) ≤ 1/(X*2^18) := by
  field_simp
  linarith only [a]

lemma WarpEnergy.advance (h : WarpEnergy w)
    (i₀ : w (n+30) ≤ 1/(2:ℝ)^(70+6*n)) :
    w (n+3+30) ≤ 1/(2:ℝ)^(70+6*(n+3)) := by
  refine h.round (n:=n+19) i₀ (warp_digit_tail n) ?_
  rw [show 89+6*n = 70+6*n+19 by omega,
    show 70+6*(n+3) = 70+6*n+18 by omega, pow_add _ (70+6*n) 19,
    pow_add _ (70+6*n) 18, Nat.cast_add, Nat.cast_ofNat]
  exact warp_digit_step n (by positivity) (by positivity) (warp_digit_coeff n)

end CollatzConjecture.Ceiling.DyadicTritControl

namespace CollatzConjecture.Ceiling.DyadicTritControl
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice RecordHeightStrips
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


theorem WarpEnergy.decay (h : WarpEnergy w) (n : ℕ) :
    w (n+30) ≤ 1/(2:ℝ)^(70+6*n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact h.base30
    | 1 => exact h.base31
    | 2 => exact h.base32
    | t+3 => exact h.advance (ih t (by omega))

theorem WarpEnergy.root (h : WarpEnergy w) (n : ℕ) :
    Real.sqrt (w (n+30)) ≤ 1/((2:ℝ)^35*8^n) := by
  refine (Real.sqrt_le_iff).mpr ⟨by positivity,le_trans (h.decay n) ?_⟩
  rw [div_pow, one_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]
  rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul, show 3*(n*2) = 6*n by omega]

end CollatzConjecture.Ceiling.DyadicTritControl

namespace CollatzConjecture.Ceiling.DyadicTritControl
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice RecordHeightStrips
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


/-- The imbalance cannot exceed the mass in the cell. -/
lemma warpExcess_le (C : ℝ) (F : ℕ → ℕ → ℕ) (t j : ℕ) :
    warpExcess C t j (F t j) ≤ warpMass C F t j := by
  refine max_le (warpMass_nonneg ..) ?_
  let D := coutilCell C t j (F t j)
  have v : ((coutilTwo D).card:ℝ) ≤ D.card := by
    exact_mod_cast card_le_card (filter_subset _ D)
  change (3*((coutilTwo D).card:ℝ)-D.card)/(2*coutilR t j) ≤ (D.card:ℝ) / coutilR t j
  have p := coutil_pos t j
  field_simp
  linarith only [v]

/-- Price per strip at log multiplier in [2^(31+n),2^(32+n)). -/
noncomputable def warpDigitPrice (n : ℕ) : ℝ :=
  94000000*(36/25)^n * (55/((2:ℝ)^35*8^n)) + 1/(2^22 * 3^n)

lemma warpDigitPrice_pos (n : ℕ) : 0 ≤ warpDigitPrice n := by
  unfold warpDigitPrice
  positivity

end CollatzConjecture.Ceiling.DyadicTritControl

namespace CollatzConjecture.Ceiling.DyadicTritControl
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice RecordHeightStrips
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


noncomputable def warpDigitBudget (n : ℕ) : ℝ :=
  (323125000*25/16)*(9/25)^n + 1536*(2/3)^n

lemma warpDigitBudget_pos (n : ℕ) : 0 ≤ warpDigitBudget n := by
  unfold warpDigitBudget
  positivity

lemma warpDigitBudget_pay (n : ℕ) :
    (2:ℝ)^(n+31) * warpDigitPrice n =
      warpDigitBudget n - warpDigitBudget (n+1) := by
  unfold warpDigitBudget warpDigitPrice
  rw [pow_add (2:ℝ) n 31,pow_succ ((9:ℝ)/25),pow_succ ((2:ℝ)/3),
    show (36:ℝ)/25 = 4*(9/25) by norm_num, mul_pow (4:ℝ) (9/25),
    show (8:ℝ) = 2*4 by norm_num, mul_pow (2:ℝ) 4, div_pow (2:ℝ) 3]
  field_simp
  ring

lemma warpDigitBudget_zero : warpDigitBudget 0 ≤ 510000000 := by
  norm_num [warpDigitBudget]

end CollatzConjecture.Ceiling.DyadicTritControl

namespace CollatzConjecture.Ceiling.DyadicTritControl
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice RecordHeightStrips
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


/-- A list of central clock cells. All omitted cells are charged by their
    normalized mass, not by their number. -/
def WarpWindow (M₀ : ℕ → ℕ → ℝ) (N l n : ℕ) : Prop :=
  ∃ A : Finset (ℕ × ℕ),
    warpStrip warpTheta (fun t j => if (t,j) ∈ A then 1 else 0) N l ≤
      94000000*(36/25)^n ∧
    warpStrip warpTheta (fun t j => if (t,j) ∈ A then 0 else M₀ t j) N l ≤
      1/(2^22 * 3^n)

lemma WarpWindow.apply {M₀ V₀ : ℕ → ℕ → ℝ} (a : WarpWindow M₀ N l n)
    (b : ∀ t j, V₀ t j ≤ M₀ t j) (c : 0 ≤ X)
    (f : ∀ t j, warpIndex warpTheta t j = l → V₀ t j ≤ X) :
    warpStrip warpTheta V₀ N l ≤
      94000000*(36/25)^n*X + 1/(2^22 * 3^n) := by
  obtain ⟨A,u,v⟩ := a
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right u c) v)
  unfold warpStrip warpSum
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases y : warpIndex warpTheta t j = l
  · by_cases z : (t,j) ∈ A
    · simpa only [y,z,ite_true,one_mul,add_zero] using f t j y
    · simpa only [y,z,ite_true,ite_false,zero_mul,zero_add] using b t j
  simp only [y,ite_false,zero_mul,add_zero,le_refl]

end CollatzConjecture.Ceiling.DyadicTritControl

namespace CollatzConjecture.Ceiling.DyadicTritControl
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice RecordHeightStrips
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


lemma warp_digit_shell (n : ℕ) (h : ∀ l ∈ Ico (2^(n+31)) (2^(n+32)),
    w l ≤ warpDigitPrice n) :
    ∑ l ∈ Ico (2^(n+31)) (2^(n+32)), w l ≤
      warpDigitBudget n - warpDigitBudget (n+1) := by
  refine le_trans (sum_le_card_nsmul _ _ _ h) ?_
  have f : 2^(n+32)-2^(n+31) = (2:ℕ)^(n+31) := by
    rw [show n+32 = n+31+1 by omega, pow_succ]
    omega
  rw [nsmul_eq_mul,Nat.card_Ico,f,Nat.cast_pow,Nat.cast_ofNat,warpDigitBudget_pay]

lemma warp_digit_accumulate (h : ∀ n : ℕ, ∀ l ∈ Ico (2^(n+31)) (2^(n+32)),
    w l ≤ warpDigitPrice n) (k : ℕ) :
    ∑ l ∈ Ico (2^31) (2^(k+31)), w l ≤ warpDigitBudget 0 - warpDigitBudget k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have u : (2:ℕ)^31 ≤ 2^(n+31) := pow_le_pow_right₀ (by norm_num) (by omega)
    have v : (2:ℕ)^(n+31) ≤ 2^(n+32) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show n.succ+31 = n+32 by omega, ← sum_Ico_consecutive w u v]
    linarith only [ih,warp_digit_shell n (h n)]

end CollatzConjecture.Ceiling.DyadicTritControl

namespace CollatzConjecture.Ceiling.DyadicTritControl
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice RecordHeightStrips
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


lemma warp_high_index (a : (2:ℝ)^31 ≤ warpLevel warpTheta t j)
    (b : t ∈ range N) : warpIndex warpTheta t j ∈ Ico (2^31) (2^(N+31)) := by
  have v : 0 ≤ warpLevel warpTheta t j := le_trans (by positivity) a
  refine mem_Ico.mpr ⟨Nat.le_floor (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact a), (Nat.floor_lt v).mpr ?_⟩
  have z : 0 ≤ warpTheta := le_trans (by norm_num) warpTheta_lower
  have c : t < 2^(N+31) := lt_trans (mem_range.mp b)
    (lt_trans (by omega : N < N+31) Nat.lt_two_pow_self)
  exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg z (Nat.cast_nonneg j)))
    (Nat.cast_lt.mpr c)

lemma warp_digit_over {V₀ : ℕ → ℕ → ℝ} (p : ∀ t j, 0 ≤ V₀ t j) (N : ℕ) :
    (∑ t ∈ range N, ∑ j ∈ range (t+1),
      if 2^31 ≤ warpLevel warpTheta t j then V₀ t j else 0) ≤
    ∑ l ∈ Ico (2^31) (2^(N+31)), warpStrip warpTheta V₀ N l := by
  unfold warpStrip warpSum
  rw [sum_comm]
  refine sum_le_sum fun t ht => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  have e (l : ℕ) (_ : l ∈ Ico ((2:ℕ)^31) (2^(N+31))) :
      0 ≤ if warpIndex warpTheta t j = l then V₀ t j else 0 :=
    ite_nonneg (p t j) le_rfl
  split
  · rename_i h
    simpa only [ite_true] using single_le_sum e (warp_high_index h ht)
  · exact sum_nonneg e

end CollatzConjecture.Ceiling.DyadicTritControl

namespace CollatzConjecture.Ceiling.DyadicTritControl
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice RecordHeightStrips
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


variable {G₁ : ℕ → ℕ → ℕ}

lemma WarpWindow.low (h : WarpWindow (warpMass C G₁) N l 0)
    (wide : ∀ t j, warpMass C G₁ t j ≤ 36) :
    warpStrip warpTheta (warpMass C G₁) N l ≤ 3400000000 := by
  refine le_trans (h.apply (V₀:=warpMass C G₁) (X:=36) (fun _ _ => le_rfl)
    (by norm_num) (fun t j _ => wide t j)) ?_
  norm_num

lemma WarpWindow.high (h : WarpWindow (warpMass C G₁) N l n)
    (energy : WarpEnergy w) (one : ∀ t j, warpIndex warpTheta t j = l →
      warpExcess C t j (G₁ t j) ≤ 54 * Real.sqrt (w (n+30)) + 1/((2:ℝ)^35*8^n)) :
    warpStrip warpTheta (fun t j => warpExcess C t j (G₁ t j)) N l ≤ warpDigitPrice n := by
  unfold warpDigitPrice
  refine h.apply (fun t j => warpExcess_le C G₁ t j) (by positivity) ?_
  intro t j e
  have v := mul_le_mul_of_nonneg_left (energy.root n) (by norm_num : (0:ℝ) ≤ 54)
  have b := one t j e
  rw [← show (54:ℝ)+1 = 55 by norm_num, add_div,← mul_one (54:ℝ),mul_div_assoc]
  exact b.trans (add_le_add_left v _)

end CollatzConjecture.Ceiling.DyadicTritControl

namespace CollatzConjecture.Ceiling.DyadicTritControl
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice RecordHeightStrips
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


/-- Local estimates on a finite record problem. The central cells are allowed
    to depend on the target choices. The two inequalities for a window use
    the same list within that window. -/
structure WarpSiteBounds (C : ℝ) (N : ℕ) (G₁ : ℕ → ℕ → ℕ) (w : ℕ → ℝ) : Prop where
  width : ∀ t j, warpMass C G₁ t j ≤ 36
  clock : ∀ n : ℕ, ∀ l ∈ range (2^(n+32)), WarpWindow (warpMass C G₁) N l n
  digit : ∀ n t j : ℕ, warpIndex warpTheta t j ∈ Ico (2^(n+31)) (2^(n+32)) →
    warpExcess C t j (G₁ t j) ≤ 54 * Real.sqrt (w (n+30)) + 1/((2:ℝ)^35*8^n)

variable {G₁ : ℕ → ℕ → ℕ}

theorem WarpSiteBounds.total (h : WarpSiteBounds C N G₁ w) (a : WarpEnergy w) :
    (∑ t ∈ range N, ∑ j ∈ range (t+1),
      if 2^31 ≤ warpLevel warpTheta t j then warpExcess C t j (G₁ t j) else 0) ≤
      510000000 := by
  let V₀ := fun t j => warpExcess C t j (G₁ t j)
  let W₀ := warpStrip warpTheta V₀ N
  have b (n : ℕ) (l : ℕ) (e : l ∈ Ico (2^(n+31)) (2^(n+32))) :
      W₀ l ≤ warpDigitPrice n := by
    have d := h.clock n l (mem_range.mpr (mem_Ico.mp e).2)
    exact d.high a fun t j q => h.digit n t j (by rw [q]; exact e)
  refine (warp_digit_over (V₀:=V₀) (fun _ _ => warpExcess_nonneg ..) N).trans ?_
  exact (warp_digit_accumulate b N).trans
    ((sub_le_self _ (warpDigitBudget_pos N)).trans warpDigitBudget_zero)

end CollatzConjecture.Ceiling.DyadicTritControl

namespace CollatzConjecture.Ceiling.DyadicTritControl
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice RecordHeightStrips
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


/-- The factor 2^34 from the energy recursion, clock windows and
    one-trit inequality. All numerical summations are internal. -/
theorem warp_records_of_digit (h : 0 < U₀) (a : 0 ≤ C) (b : C ≤ 1) (s : S.Nonempty)
    (e : WarpEnergy w)
    (bounds : ∀ F : ℕ → ℕ → ℕ, (∀ t j, F t j ∈ S) → WarpSiteBounds C N F w)
    (F : ℕ → ℕ → ℕ) (u : ∀ t j, F t j ∈ S) :
    warpCount C F U₀ N < 2^34*U₀ := by
  refine warp_records h a b s ?_ ?_ F u
  · intro G₁ v l p
    have d := bounds G₁ v
    exact (d.clock 0 l p).low d.width
  · exact fun G₁ v => (bounds G₁ v).total e

end CollatzConjecture.Ceiling.DyadicTritControl
