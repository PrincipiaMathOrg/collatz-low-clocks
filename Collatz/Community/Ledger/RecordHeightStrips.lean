import Collatz.Community.Ledger.TaperedRecordPrice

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
Charging tapered record cells to height strips.

Continues TaperedRecordPrice, for n-2988dae386, using the record cells
of TiltedRecordUpper and the two inverse branches in Plasma AI L16028.
Here all finite arithmetic of the gradual cutoff is proved from two
inputs. The level is t - j log_2(3), with no rounding of the drift.

* warp_collect and warpIndex_bounds group any nonnegative charge by
  the integer part of the logarithm of the multiplier.
* warp_small_ceiling and warp_rest bound the whole bill and the
  uncovered part using geometric sums.
* warpTax_point and warp_tax_ceiling charge two additional units to
  the two strips touching the start of the ramp. No expansion of the
  whole strip list is needed.
* warp_records gives the strict 2^34 bound for a finite set of
  targets chosen separately for every date and odd count. It needs
  only the small-strip totals and the aggregate positive excess of
  the second residue in the upper range. These estimates are uniform
  over choices and need not be witnessed by the same targets.

The two inputs are from paper arguments in n-36c1d0078a and
n-2988dae386. The result is a conditional finite estimate and does
not assert either open Collatz step.
-/

namespace CollatzConjecture.Ceiling.RecordHeightStrips
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice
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


/-- Index of the unit strip.  The estimates use the nonnegative part. -/
noncomputable def warpIndex (θ : ℝ) (t j : ℕ) := ⌊warpLevel θ t j⌋₊

noncomputable def warpStrip (θ : ℝ) (M₀ : ℕ → ℕ → ℝ) (N l : ℕ) :=
  warpSum N (fun t j => if warpIndex θ t j = l then M₀ t j else 0)

variable {M₀ V₀ : ℕ → ℕ → ℝ}

lemma warp_collect (m : ∀ t j, 0 ≤ M₀ t j) (q : ∀ l ∈ range L, 0 ≤ w l)
    (h : ∀ t j, 0 < V₀ t j → warpIndex θ t j < L ∧
      V₀ t j ≤ w (warpIndex θ t j) * M₀ t j)
    (e : ∀ l ∈ range L, warpStrip θ M₀ N l ≤ B) :
    warpSum N V₀ ≤ (∑ l ∈ range L, w l)*B := by
  let G := fun t j l => w l * (if warpIndex θ t j = l then M₀ t j else 0)
  have f (t j : ℕ) : V₀ t j ≤ ∑ l ∈ range L, G t j l := by
    have a (l : ℕ) (u : l ∈ range L) : 0 ≤ G t j l :=
      mul_nonneg (q l u) (ite_nonneg (m _ _) le_rfl)
    by_cases b : 0 < V₀ t j
    · obtain ⟨i,c⟩ := h t j b
      refine le_trans ?_ (single_le_sum a (mem_range.mpr i))
      simpa only [G,ite_true] using c
    · exact (le_of_not_gt b).trans (sum_nonneg a)
  have v := sum_le_sum (s:=range N) fun t _ => sum_le_sum (s:=range (t+1)) fun j _ => f t j
  refine le_trans v ?_
  have exchange (t : ℕ) := sum_comm (s:=range (t+1)) (t:=range L) (f:=G t)
  simp_rw [exchange]
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun l hl => ?_
  have a := mul_le_mul_of_nonneg_left (e l hl) (q l hl)
  simpa only [G,warpStrip,warpSum, mul_sum] using a

end CollatzConjecture.Ceiling.RecordHeightStrips

namespace CollatzConjecture.Ceiling.RecordHeightStrips
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice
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


/-- The actual logarithmic step size. -/
noncomputable def warpTheta : ℝ := Real.logb 2 3

lemma warpTheta_pow : (2:ℝ)^warpTheta = 3 :=
  Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

lemma warpTheta_lower : (198:ℝ)/125 ≤ warpTheta := by
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < 125 by norm_num)).mp
  apply (Real.rpow_le_rpow_left_iff (show (1:ℝ) < 2 by norm_num)).mp
  rw [show (198:ℝ)/125*125 = ((198:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    show (125:ℝ)=((125:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast (by norm_num),warpTheta_pow]
  norm_num

lemma warpTheta_upper : warpTheta ≤ 2 := by
  apply (Real.rpow_le_rpow_left_iff (show (1:ℝ) < 2 by norm_num)).mp
  rw [warpTheta_pow]
  norm_num

lemma warpLevel_pow (t j : ℕ) :
    (2:ℝ)^(warpLevel warpTheta t j) = coutilR t j := by
  unfold warpLevel coutilR
  rw [Real.rpow_sub (by norm_num), Real.rpow_natCast,
    Real.rpow_mul_natCast (by norm_num), warpTheta_pow]

end CollatzConjecture.Ceiling.RecordHeightStrips

namespace CollatzConjecture.Ceiling.RecordHeightStrips
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice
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


lemma warpIndex_bounds (a : R = warpIndex warpTheta t j)
    (u : 0 ≤ warpLevel warpTheta t j) :
    (2:ℝ)^R ≤ coutilR t j ∧ coutilR t j < (2:ℝ)^(R+1) := by
  subst R
  rw [← warpLevel_pow, ← Real.rpow_natCast, ← Real.rpow_natCast]
  rw [Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2),
    Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2), Nat.cast_add, Nat.cast_one]
  exact ⟨Nat.floor_le u, Nat.lt_floor_add_one _⟩

lemma warpMass_level {g₀ : ℕ → ℕ → ℕ} (a : 0 ≤ C) (b : C ≤ 1)
    (v : 0 < warpMass C g₀ t j) : 0 ≤ warpLevel warpTheta t j := by
  have p := coutil_pos t j
  have f : (0:ℝ) < (coutilCell C t j (g₀ t j)).card := by
    have d := (lt_div_iff₀ p).mp v
    simpa only [zero_mul] using d
  obtain ⟨x,h⟩ := card_pos.mp (Nat.cast_pos.mp f)
  obtain ⟨_,i,k⟩ := coutil_cell.mp h
  have q := k.large
  rw [i] at q
  have r : 1 ≤ coutilR t j :=
    q.trans (mul_le_of_le_one_left p.le (pow_le_one₀ a b))
  apply (Real.rpow_le_rpow_left_iff (show (1:ℝ) < 2 by norm_num)).mp
  rwa [Real.rpow_zero, warpLevel_pow]

end CollatzConjecture.Ceiling.RecordHeightStrips

namespace CollatzConjecture.Ceiling.RecordHeightStrips
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice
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


lemma warp_geometric (L : ℕ) (h : 0 < U₀) :
    (∑ l ∈ range L, (2:ℝ)^(l+1)/U₀) ≤ 2*(2:ℝ)^L/U₀ := by
  have a := geom_sum_mul (2:ℝ) L
  norm_num at a
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ h.le
  simp only [pow_succ', ← mul_sum, a]
  linarith

lemma warpDue_nonneg (h : 0 < U₀) (t j : ℕ) : 0 ≤ warpDue U₀ t j := by
  unfold warpDue
  split
  · exact div_nonneg (coutil_pos ..).le h.le
  · exact le_rfl

lemma warpDue_under (v : 0 < warpDue U₀ t j) :
    coutilR t j ≤ U₀ ∧ warpDue U₀ t j = coutilR t j / U₀ := by
  unfold warpDue at v ⊢
  split
  · exact ⟨by assumption,rfl⟩
  · rename_i e
    rw [ite_eq_right e] at v
    exact (lt_irrefl _ v).elim

variable {g₀ : ℕ → ℕ → ℕ}

lemma warpDue_allowed (h : 0 < U₀) (a : 0 ≤ C) (b : C ≤ 1)
    (v : 0 < warpDue U₀ t j * warpMass C g₀ t j) :
    0 ≤ warpLevel warpTheta t j ∧ coutilR t j ≤ U₀ ∧
    warpDue U₀ t j * warpMass C g₀ t j ≤ (2:ℝ)^(warpIndex warpTheta t j+1) / U₀ *
      warpMass C g₀ t j := by
  have m := warpMass_nonneg C g₀ t j
  have q := warpMass_level a b (pos_of_mul_pos_right v (warpDue_nonneg h t j))
  obtain ⟨u,e⟩ := warpDue_under (pos_of_mul_pos_left v m)
  refine ⟨q,u,?_⟩
  rw [e]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (warpIndex_bounds rfl q).2.le h.le) m

end CollatzConjecture.Ceiling.RecordHeightStrips

namespace CollatzConjecture.Ceiling.RecordHeightStrips
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice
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


variable {g₀ : ℕ → ℕ → ℕ}

lemma warp_small_fit (h : 0 < U₀) (a : 0 ≤ C) (b : C ≤ 1) (u : U₀ < (2:ℝ)^L)
    (v : 0 < warpDue U₀ t j * warpMass C g₀ t j) :
    warpIndex warpTheta t j < L ∧
    warpDue U₀ t j * warpMass C g₀ t j ≤
      (2:ℝ)^(warpIndex warpTheta t j+1) / U₀ * warpMass C g₀ t j := by
  obtain ⟨q,e,f⟩ := warpDue_allowed h a b v
  refine ⟨?_,f⟩
  have q₀ := (warpIndex_bounds rfl q).1
  by_contra! p
  have z : (2:ℝ)^L ≤ 2^warpIndex warpTheta t j :=
    pow_le_pow_right₀ (by norm_num) p
  exact (not_le_of_gt u) (z.trans (q₀.trans e))

lemma warp_small_geom (h : 0 < U₀) (a : 0 ≤ C) (b : C ≤ 1)
    (u : U₀ < (2:ℝ)^L) (s : (2:ℝ)^L ≤ 2*U₀)
    (v : ∀ l ∈ range L, warpStrip warpTheta (warpMass C g₀) N l ≤ 3400000000) :
    warpCount C g₀ U₀ N < 2^34*U₀ := by
  rw [← div_lt_iff₀ h, warpCount_normalize _ _ h]
  have z := warp_collect (warpMass_nonneg C g₀) (w:=fun l => (2:ℝ)^(l+1)/U₀)
    (fun l _ => by positivity) (V₀:=fun t j => warpDue U₀ t j * warpMass C g₀ t j)
    (fun _ _ => warp_small_fit h a b u) v
  have q : 2*(2:ℝ)^L/U₀ ≤ 4 := (div_le_iff₀ h).mpr (by linarith)
  refine lt_of_le_of_lt (z.trans (mul_le_mul_of_nonneg_right
    ((warp_geometric L h).trans q) (by norm_num))) ?_
  norm_num

end CollatzConjecture.Ceiling.RecordHeightStrips

namespace CollatzConjecture.Ceiling.RecordHeightStrips
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice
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


lemma warp_pick (h : 1 ≤ U₀) (d : U₀ < (2:ℝ)^L) :
    ∃ k ≤ L, U₀ < (2:ℝ)^k ∧ (2:ℝ)^k ≤ 2*U₀ := by
  induction L with
  | zero => rw [pow_zero] at d; exact (not_lt_of_ge h d).elim
  | succ L ih =>
    by_cases v : U₀ < (2:ℝ)^L
    · obtain ⟨k,w,p,q⟩ := ih v
      exact ⟨k,Nat.le_succ_of_le w,p,q⟩
    refine ⟨L+1,le_rfl,d,?_⟩
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (le_of_not_gt v) (by norm_num)

variable {g₀ : ℕ → ℕ → ℕ}

theorem warp_small_ceiling (h : 0 < U₀) (a : 0 ≤ C) (b : C ≤ 1) (u : U₀ < (2:ℝ)^L)
    (v : ∀ l ∈ range L, warpStrip warpTheta (warpMass C g₀) N l ≤ 3400000000) :
    warpCount C g₀ U₀ N < 2^34*U₀ := by
  by_cases f : 1 ≤ U₀
  · obtain ⟨k,q,r,s⟩ := warp_pick f u
    exact warp_small_geom h a b r s (fun l i => v l (mem_range.mpr
      (lt_of_lt_of_le (mem_range.mp i) q)))
  rw [← div_lt_iff₀ h, warpCount_normalize _ _ h]
  refine lt_of_le_of_lt (b:=0) ?_ (by norm_num)
  exact sum_nonpos fun t _ => sum_nonpos fun j _ => le_of_not_gt fun p =>
    (Nat.not_lt_zero _ (warp_small_fit h a b
      (show U₀ < (2:ℝ)^0 by simpa using lt_of_not_ge f) p).1)

end CollatzConjecture.Ceiling.RecordHeightStrips

namespace CollatzConjecture.Ceiling.RecordHeightStrips
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice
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


variable {g₀ : ℕ → ℕ → ℕ}

lemma warp_rest_fit (h : 0 < U₀) (a : 0 ≤ C) (b : C ≤ 1) (c : α < (L:ℝ))
    (v : 0 < (1-warpRamp α L (warpLevel warpTheta t j))*warpDue U₀ t j*warpMass C g₀ t j) :
    warpIndex warpTheta t j < L ∧
    (1-warpRamp α L (warpLevel warpTheta t j))*warpDue U₀ t j*warpMass C g₀ t j ≤
      (2:ℝ)^(warpIndex warpTheta t j+1) / U₀ * warpMass C g₀ t j := by
  rw [mul_assoc] at v ⊢
  have n := mul_nonneg (warpDue_nonneg h t j) (warpMass_nonneg C g₀ t j)
  have f := pos_of_mul_pos_right v (sub_nonneg.mpr (warpRamp_range ..).2)
  obtain ⟨q,_,e⟩ := warpDue_allowed h a b f
  refine ⟨(Nat.floor_lt q).mpr ?_, (mul_le_of_le_one_left n ?_).trans e⟩
  · have w := pos_of_mul_pos_left v n
    by_contra! p
    rw [warpRamp_high c p] at w
    linarith
  exact sub_le_self _ (warpRamp_range ..).1

lemma warp_rest (h : 0 < U₀) (a : 0 ≤ C) (b : C ≤ 1) (c : α < (L:ℝ))
    (u : (2:ℝ)^(L+2) ≤ U₀)
    (v : ∀ l ∈ range L, warpStrip warpTheta (warpMass C g₀) N l ≤ 3400000000) :
    warpSum N (fun t j => (1-warpRamp α L (warpLevel warpTheta t j))*
      warpDue U₀ t j*warpMass C g₀ t j) ≤ 3400000000/2 := by
  have z := warp_collect (warpMass_nonneg C g₀) (w:=fun l => (2:ℝ)^(l+1)/U₀)
    (fun l _ => by positivity) (V₀:=fun t j =>
      (1-warpRamp α L (warpLevel warpTheta t j))*warpDue U₀ t j * warpMass C g₀ t j)
    (fun _ _ => warp_rest_fit h a b c) v
  have q : 2*(2:ℝ)^L/U₀ ≤ 1/2 := by
    rw [pow_add] at u
    rw [div_le_iff₀ h]
    linarith
  refine (z.trans (mul_le_mul_of_nonneg_right
    ((warp_geometric L h).trans q) (by norm_num))).trans ?_
  norm_num

end CollatzConjecture.Ceiling.RecordHeightStrips

namespace CollatzConjecture.Ceiling.RecordHeightStrips
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice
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


/-- The extra units at a-1 and a are for the two strips touching the start. -/
noncomputable def warpTax (a L l : ℕ) : ℝ :=
  ((if a-1 ≤ l then 208/1000 else 0) +
    (if l = a-1 then 1 else 0) + (if l = a then 1 else 0)) / ((L:ℝ)-a)

lemma warpTax_nonneg (u : a < L) (l : ℕ) : 0 ≤ warpTax a L l := by
  unfold warpTax
  apply div_nonneg
  · split_ifs <;> norm_num
  exact sub_nonneg.mpr (by exact_mod_cast u.le)

lemma warpTax_sum (p : 0 < a) (u : a < L) :
    (∑ l ∈ range L, warpTax a L l) =
    (((L:ℝ)-a+1)*(208/1000)+2)/(L-a:ℝ) := by
  have v : (range L).filter (fun l => a-1 ≤ l) = Ico (a-1) L := by
    ext l
    simp [and_comm]
  have e : (∑ l ∈ range L, if a-1 ≤ l then (208:ℝ)/1000 else 0) =
      ((L:ℝ)-a+1)*(208/1000) := by
    rw [← sum_filter, v, sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega : a-1 ≤ L), Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one]
    ring
  have w : a-1 ∈ range L := mem_range.mpr (by omega)
  unfold warpTax
  rw [← sum_div, sum_add_distrib, sum_add_distrib, e]
  simp only [sum_ite_eq',w,mem_range.mpr u,ite_true]
  ring

end CollatzConjecture.Ceiling.RecordHeightStrips

namespace CollatzConjecture.Ceiling.RecordHeightStrips
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice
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


lemma warpTax_point (p : 0 < a) (u : a+1 ≤ L) (x : 0 ≤ X)
    (v : 0 < warpSlope a L warpTheta X) :
    ⌊X⌋₊ < L ∧ warpSlope a L warpTheta X ≤ warpTax a L ⌊X⌋₊ := by
  have a₀ : (a:ℝ)+1 ≤ L := by exact_mod_cast u
  have c : 0 < (L:ℝ)-a := by linarith
  have z : (a:ℝ)-1 ≤ X := by
    by_contra! h
    rw [warpSlope,ite_eq_left h] at v
    exact (lt_irrefl _ v).elim
  have e : a-1 ≤ ⌊X⌋₊ := by
    apply (Nat.le_floor_iff x).2
    rwa [Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one]
  rw [warpSlope,ite_eq_right (not_lt.mpr z)] at v ⊢
  unfold warpTax
  rw [ite_eq_left e]
  by_cases h : X < (a:ℝ)+1
  · have g : ⌊X⌋₊ < a+1 := (Nat.floor_lt x).2 (by simpa using h)
    refine ⟨lt_of_lt_of_le g u,?_⟩
    rw [ite_eq_left h]
    apply div_le_div_of_nonneg_right _ c.le
    rcases (show ⌊X⌋₊ = a-1 ∨ ⌊X⌋₊ = a by omega) with f|f
    · rw [ite_eq_left f]
      split <;> norm_num
    · rw [ite_eq_left f]
      split <;> norm_num
  rw [ite_eq_right h] at v ⊢
  split at v
  · rename_i h₀
    refine ⟨(Nat.floor_lt x).2 h₀,?_⟩
    rw [ite_eq_left h₀]
    apply div_le_div_of_nonneg_right _ c.le
    split_ifs <;> linarith only [warpTheta_lower]
  exact (lt_irrefl _ v).elim

end CollatzConjecture.Ceiling.RecordHeightStrips

namespace CollatzConjecture.Ceiling.RecordHeightStrips
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice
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


variable {g₀ : ℕ → ℕ → ℕ}

lemma warp_tax_ceiling (c : 0 ≤ C) (d : C ≤ 1) (p : 0 < a) (u : a+1 ≤ L)
    (v : ∀ l ∈ range L, warpStrip warpTheta (warpMass C g₀) N l ≤ 3400000000) :
    warpSum N (fun t j => warpSlope a L warpTheta (warpLevel warpTheta t j)*
      warpMass C g₀ t j) ≤ (((L:ℝ)-a+1)*(208/1000)+2)/(L-a:ℝ) * 3400000000 := by
  rw [← warpTax_sum p (by omega : a < L)]
  refine warp_collect (warpMass_nonneg C g₀)
    (w:=warpTax a L) (fun l _ => warpTax_nonneg (by omega) l) ?_ v
  intro t j g
  have r : 0 < warpSlope a L warpTheta (warpLevel warpTheta t j) :=
    pos_of_mul_pos_left g (warpMass_nonneg C g₀ t j)
  have f := warpMass_level c d (pos_of_mul_pos_right g r.le)
  obtain ⟨e,q⟩ := warpTax_point p u f r
  exact ⟨e,mul_le_mul_of_nonneg_right q (warpMass_nonneg ..)⟩

end CollatzConjecture.Ceiling.RecordHeightStrips

namespace CollatzConjecture.Ceiling.RecordHeightStrips
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice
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


variable {g₀ : ℕ → ℕ → ℕ} {E₀ : ℕ → ℕ → ℝ}

/-- The two aggregate hypotheses are a strip bound up to the stated width
    and a bound on the error above half that width. -/
lemma warpSelection_with_cut (v : WarpSelection C g₀ E₀) (h : 0 < U₀)
    (a : 0 ≤ C) (b : C ≤ 1) (m : ∀ t j, 0 ≤ E₀ t j)
    (strips : ∀ l ∈ range (2^32), warpStrip warpTheta (warpMass C g₀) N l ≤ 3400000000)
    (err : (∑ t ∈ range N, ∑ j ∈ range (t+1),
      if 2^31 ≤ warpLevel warpTheta t j then E₀ t j else 0) ≤ 510000000) :
    ∀ s r : ℕ, s+2 ≤ 2^32 → 0 < r → r+1 ≤ s →
      (r:ℝ) = 2^31 → (s:ℝ) = 2^32-8 → warpCount C g₀ U₀ N < 2^34*U₀ := by
  intro s r v₁ v₂ v₃ rs ss
  have cover (k : ℕ) (u : k ≤ 2^32) (l : ℕ) (x : l ∈ range k) :=
    strips l (mem_range.mpr (lt_of_lt_of_le (mem_range.mp x) u))
  by_cases f : U₀ < (2:ℝ)^(s+2)
  · exact warp_small_ceiling (L:=s+2) (g₀:=g₀) (N:=N) h a b f (cover _ v₁)
  have sw := cover s (by omega)
  have price := warp_tax_ceiling a b v₂ v₃ sw
  have small := warp_rest h a b (show (r:ℝ) < s by exact_mod_cast (show r < s by omega))
    (not_lt.mp f) sw
  rw [rs,ss] at price small
  refine v.payoff h m (by linarith only [warpTheta_lower]) warpTheta_upper
    small (price.trans ?_) err (by linarith only [warpTheta_lower])
  norm_num

theorem WarpSelection.strips (v : WarpSelection C g₀ E₀) (h : 0 < U₀)
    (a : 0 ≤ C) (b : C ≤ 1) (m : ∀ t j, 0 ≤ E₀ t j)
    (strips : ∀ l ∈ range (2^32), warpStrip warpTheta (warpMass C g₀) N l ≤ 3400000000)
    (err : (∑ t ∈ range N, ∑ j ∈ range (t+1),
      if 2^31 ≤ warpLevel warpTheta t j then E₀ t j else 0) ≤ 510000000) :
    warpCount C g₀ U₀ N < 2^34*U₀ := by
  apply warpSelection_with_cut v h a b m strips err (2^32-8) (2^31) <;> norm_num

end CollatzConjecture.Ceiling.RecordHeightStrips

namespace CollatzConjecture.Ceiling.RecordHeightStrips
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper TaperedRecordPrice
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


/-- Only over-representation of residue 2 can increase the upper bound. -/
noncomputable def warpExcess (C : ℝ) (t j y : ℕ) : ℝ :=
  let D := coutilCell C t j y
  max 0 ((3*((coutilTwo D).card:ℝ)-D.card)/(2*coutilR t j))

lemma warpExcess_nonneg (C : ℝ) (t j y : ℕ) : 0 ≤ warpExcess C t j y :=
  le_max_left ..

lemma warpExcess_bound (C : ℝ) (t j y : ℕ) :
    let D := coutilCell C t j y
    3*((coutilTwo D).card:ℝ) ≤ D.card + 2*coutilR t j*warpExcess C t j y := by
  intro D
  have v : (3*((coutilTwo D).card:ℝ)-D.card)/(2*coutilR t j) ≤ warpExcess C t j y :=
    le_max_right ..
  have r := (div_le_iff₀ (mul_pos (by norm_num) (coutil_pos t j))).mp v
  linarith only [r]

/-- Every cell may pick its own target.  Both hypotheses involve just
the displayed finite horizon, and either may charge a different list of maximizers. -/
theorem warp_records (h : 0 < U₀) (a : 0 ≤ C) (b : C ≤ 1) (s : S.Nonempty)
    (low : ∀ F : ℕ → ℕ → ℕ, (∀ t j, F t j ∈ S) →
      ∀ l ∈ range (2^32), warpStrip warpTheta (warpMass C F) N l ≤ 3400000000)
    (high : ∀ F : ℕ → ℕ → ℕ, (∀ t j, F t j ∈ S) →
      (∑ t ∈ range N, ∑ j ∈ range (t+1),
        if 2^31 ≤ warpLevel warpTheta t j then warpExcess C t j (F t j) else 0) ≤ 510000000)
    (F : ℕ → ℕ → ℕ) (u : ∀ t j, F t j ∈ S) :
    warpCount C F U₀ N < 2^34*U₀ := by
  obtain ⟨G,memG,best,_⟩ := warp_choose C s
  let next := fun t j => G (t+1) (j+1)
  have f : WarpSelection C G (fun t j => warpExcess C t j (next t j)) :=
    ⟨fun t j => best t j _ (memG _ _),fun t j => best t j _ (memG _ _),
      fun t j => warpExcess_bound C t j _⟩
  refine lt_of_le_of_lt (warpCount_mono (g₀:=F) (g₁:=G)
    (fun t j => best t j _ (u _ _)) U₀ N) ?_
  exact WarpSelection.strips f h a b (fun t j => warpExcess_nonneg C t j _)
    (low G memG) (high next (fun t j => memG _ _))

end CollatzConjecture.Ceiling.RecordHeightStrips
