import Collatz.Community.Ledger.TritRowTransport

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
# Bounds on all later trit tables and the rate on any interval

Let W_k(y)=h_k(y)/y on positive odd integers. All suprema below can
be taken by choosing an arbitrary later depth separately at each y.

* ebb_raw. For every k the sum over old odd rows y<3^k of
  max(W_k(y)-W_{k+f(y)}(y),0) is at most one absolute constant E.
  No restriction on the function f : Nat -> Nat.
* ebb_over, ebb_trace. This also compares with the limiting integer
  trace with coefficient one, even for an arbitrary test in [0,1].
* ebb_peaks, ebb_square. The peak sum can drop at most E and the
  capped square at most 2E over any interval of depths.
* ebb_rate. The increase of the signed table after taking the
  positive part per row, plus an initial-source remainder, bounds
  the limiting slope times the interval length.
* ebb_trend_rate, ebb_pair. For some c>0 and B>=0 and all k,m,
  P(k+m)-P(k)+B >= m c lambda e, where P is the nonnegative peak
  sum, lambda=log(4/3)/2 and e is the natural escape density.
  The square of the left side also bounds (m c lambda)^2 times
  the limiting probability of infinitely many common states.

No small universal numerical constants or upper growth bound are
claimed. The cycle question is separate. Uses the odd renewal
identity, the uniform sparse-set deficit, and the community trit
law and common-set limit.
-/

namespace CollatzConjecture.Ceiling.TritTableDrawdown
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare SparseTritDeficit TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-!
## A common supply window for many later clocks
-/
noncomputable def ebbSeed (k x y : ℕ) :=
  if oddStem x = y then pulseSeed k x else 0

noncomputable def ebbCarry (k x y : ℕ) :=
  if Odd x ∧ oddAdvance x = y then factor x * pulse k x else 0

lemma ebb_row (o : Odd y) (k : ℕ) :
    pulse (k+1) y = ∑ x ∈ range (3^k), (ebbSeed k x y + ebbCarry k x y) := by
  rw [pulse_mark o,← pulse_transport,odd_renewal,oddReading,← sum_add_distrib]
  refine sum_congr rfl fun x u => ?_
  have z : markOdd y (oddStem x) * newTrit 0 x = ebbSeed k x y := by
    by_cases h : oddStem x = y
    · simp [markOdd,ebbSeed,flag,seed_period,h,mem_range.mp u]
    simp [markOdd,ebbSeed,flag,h]
  rw [z]
  by_cases a : Odd x
  · by_cases b : oddAdvance x = y
    · simp [nextReading,markOdd,ebbCarry,a,b,flag]
    simp [nextReading,markOdd,ebbCarry,a,b,flag]
  simp [a,ebbCarry]

lemma ebb_wide (o : Odd y) (v : k ≤ M) :
    pulse (k+1) y = ∑ x ∈ range (3^M), (ebbSeed k x y + ebbCarry k x y) := by
  rw [ebb_row o]
  apply sum_subset (range_mono (Nat.pow_le_pow_right (by decide) v))
  intro x _ a
  have g : ¬x < 3^k := mt mem_range.mpr a
  simp [ebbSeed,seed_period,ebbCarry,pulse_boundary (le_of_not_gt g),g]

noncomputable def ebbLoss (k : ℕ) (f : ℕ → ℕ) (y : ℕ) :=
  if Odd y then max (pulse k y - pulse (k+f y) y) 0 else 0

noncomputable def ebbInitial (k x : ℕ) :=
  if k < kk x then max (-newTrit 0 x) 0 else 0

lemma ebb_loss_nn (k : ℕ) (f : ℕ → ℕ) (y : ℕ) : 0 ≤ ebbLoss k f y := by
  unfold ebbLoss
  split
  · exact le_max_right ..
  exact le_rfl

lemma ebb_initial_nn (k x : ℕ) : 0 ≤ ebbInitial k x := by
  unfold ebbInitial
  split
  · exact le_max_right ..
  exact le_rfl

lemma ebb_source (k x y t : ℕ) :
    ebbSeed k x y - ebbSeed (k+t) x y ≤
      if oddStem x = y then ebbInitial k x else 0 := by
  by_cases e : oddStem x = y
  · simp only [ebbSeed,ite_eq_left e,pulseSeed,ebbInitial]
    by_cases q : kk x ≤ k
    · rw [ite_eq_left q,ite_eq_left (le_trans q (Nat.le_add_right k t)),sub_self,ite_eq_right q.not_gt]
    rw [ite_eq_right q,ite_eq_left (not_le.mp q)]
    split
    · rw [zero_sub];exact le_max_left ..
    rw [sub_self]
    exact le_max_right ..
  simp [ebbSeed,e]

end CollatzConjecture.Ceiling.TritTableDrawdown

namespace CollatzConjecture.Ceiling.TritTableDrawdown
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare SparseTritDeficit TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {f : ℕ → ℕ}

lemma ebb_branch (k x y : ℕ) (f : ℕ → ℕ) :
    ebbCarry k x y - ebbCarry (k + f y) x y ≤
      if oddAdvance x = y then ebbLoss k (f ∘ oddAdvance) x else 0 := by
  by_cases b : oddAdvance x = y
  · by_cases o : Odd x
    · simp only [ebbCarry,b,o,true_and,ite_true,ebbLoss,Function.comp_apply,← mul_sub]
      exact gale_mul ⟨(factor_pos _).le,factor_le _⟩ _
    simp [b,o,ebbCarry,ebbLoss]
  simp [b,ebbCarry]

noncomputable def ebbBill (k : ℕ) (f : ℕ → ℕ) (x y : ℕ) :=
  (if oddStem x = y then ebbInitial k x else 0) +
  (if oddAdvance x = y then ebbLoss k (f ∘ oddAdvance) x else 0)

lemma ebb_bill_nn (k : ℕ) (f : ℕ → ℕ) (x y : ℕ) :
    0 ≤ ebbBill k f x y := by
  unfold ebbBill
  split_ifs <;> first | exact add_nonneg (ebb_initial_nn ..) (ebb_loss_nn ..) |
    exact add_nonneg (ebb_initial_nn ..) le_rfl | exact add_nonneg le_rfl (ebb_loss_nn ..) |
    exact add_nonneg le_rfl le_rfl

lemma ebb_bill_row (v : k + f y ≤ M) :
    ebbLoss (k+1) f y ≤ ∑ x ∈ range (3^M), ebbBill k f x y := by
  have g : 0 ≤ ∑ x ∈ range (3^M), ebbBill k f x y := sum_nonneg fun _ _ => ebb_bill_nn ..
  rw [ebbLoss]
  split
  · rename_i o
    refine max_le ?_ g
    rw [show k+1+f y=k+f y+1 by omega,ebb_wide o (by omega : k ≤ M),ebb_wide o v,← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [add_sub_add_comm]
    exact add_le_add (ebb_source k x y (f y)) (ebb_branch k x y f)
  exact g

lemma ebb_one (S : Finset ℕ) (x : ℕ) (g : 0 ≤ C) :
    (∑ y ∈ S, if x = y then C else 0) ≤ C := by
  rw [sum_ite_eq]
  split
  · exact le_rfl
  exact g

lemma ebb_bill_column (k : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) :
    (∑ y ∈ S, ebbBill k f x y) ≤ ebbInitial k x + ebbLoss k (f ∘ oddAdvance) x := by
  unfold ebbBill
  rw [sum_add_distrib]
  exact add_le_add (ebb_one _ _ (ebb_initial_nn ..)) (ebb_one _ _ (ebb_loss_nn ..))

theorem ebb_inherit (v : ∀ y ∈ S, k+f y ≤ M) :
    (∑ y ∈ S, ebbLoss (k+1) f y) ≤
      (∑ x ∈ range (3^M), ebbInitial k x) +
        ∑ x ∈ range (3^M), ebbLoss k (f ∘ oddAdvance) x := by
  refine le_trans (sum_le_sum (fun y e => ebb_bill_row (v y e))) ?_
  rw [sum_comm,← sum_add_distrib]
  exact sum_le_sum fun x _ => ebb_bill_column ..

end CollatzConjecture.Ceiling.TritTableDrawdown

namespace CollatzConjecture.Ceiling.TritTableDrawdown
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare SparseTritDeficit TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- The undistributed negative source can still arrive at most
max(0, length(x)-k) more times in a comparison of any two depths. -/
noncomputable def ebbReserve (k x : ℕ) :=
  ((kk x - k : ℕ):ℝ) * max (-newTrit 0 x) 0

lemma ebb_reserve_nn (k x : ℕ) : 0 ≤ ebbReserve k x :=
  mul_nonneg (Nat.cast_nonneg _) (le_max_right ..)

lemma ebb_price (k x : ℕ) : ebbInitial k x + ebbReserve (k+1) x = ebbReserve k x := by
  by_cases a : k < kk x
  · rw [ebbInitial,ite_eq_left a,ebbReserve,ebbReserve,
      show kk x-k = (kk x-(k+1))+1 by omega,Nat.cast_add,Nat.cast_one]
    ring
  simp [ebbInitial,ebbReserve,a,Nat.sub_eq_zero_of_le (not_lt.mp a),
    Nat.sub_eq_zero_of_le (by omega : kk x ≤ k+1)]

lemma ebb_reserve_bound (k x : ℕ) : ebbReserve k x ≤ reefCost x := by
  rw [ebbReserve,reefCost]
  have g : (1:ℝ) ≤ kk x := by exact_mod_cast (show 1 ≤ kk x by unfold kk;omega)
  have f : (((kk x-k:ℕ)):ℝ) ≤ kk x := by exact_mod_cast Nat.sub_le (kk x) k
  have v : max (-newTrit 0 x) 0 ≤ ‖newTrit 0 x‖ :=
    max_le (neg_le_abs _) (norm_nonneg _)
  exact mul_le_mul (by nlinarith) v (le_max_right ..) (by positivity)

lemma ebb_reserve_sum (k : ℕ) : Summable (ebbReserve k) := by
  obtain ⟨C,p⟩ : ∃ C, DepthBound C := h_osc
  exact Summable.of_nonneg_of_le (ebb_reserve_nn k) (ebb_reserve_bound k)
    (reef_cost_sum (reef_adjacent p))

lemma ebb_initial_sum (k : ℕ) : Summable (ebbInitial k) := by
  apply Summable.of_nonneg_of_le (ebb_initial_nn k) _ (ebb_reserve_sum k)
  exact fun x => (le_add_of_nonneg_right (ebb_reserve_nn (k+1) x)).trans_eq (ebb_price k x)

lemma ebb_reserve_pay (k : ℕ) (S : Finset ℕ) :
    (∑ x ∈ S, ebbInitial k x) + (∑' x, ebbReserve (k+1) x) ≤ ∑' x, ebbReserve k x := by
  refine le_trans (add_le_add ((ebb_initial_sum k).sum_le_tsum S
    (fun _ _ => ebb_initial_nn ..)) le_rfl) (le_of_eq ?_)
  rw [← (ebb_initial_sum k).tsum_add (ebb_reserve_sum (k+1))]
  exact tsum_congr fun x => ebb_price k x

lemma ebb_start (f : ℕ → ℕ) (y : ℕ) : ebbLoss 0 f y ≤ reefEnvelope y := by
  obtain ⟨C,p⟩ : ∃ C, DepthBound C := h_osc
  have a := reef_env_nn y
  rw [ebbLoss,pulse_out (Nat.zero_le _),zero_add]
  split
  · apply max_le _ a
    rcases le_total (f y) (kk y) with q|q
    · rwa [pulse_out q,sub_self]
    obtain ⟨n,h⟩ := Nat.exists_eq_add_of_le q
    rw [pulse_inside q,zero_sub,neg_sub,h]
    exact reef_all p n y
  exact a

end CollatzConjecture.Ceiling.TritTableDrawdown

namespace CollatzConjecture.Ceiling.TritTableDrawdown
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare SparseTritDeficit TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def ebbCap : ℝ := (∑' x, reefEnvelope x) + (∑' x, ebbReserve 0 x)

lemma ebb_cap_nn : 0 ≤ ebbCap :=
  add_nonneg (tsum_nonneg reef_env_nn) (tsum_nonneg (ebb_reserve_nn _))

/-- The later depth can be chosen independently at each row.
There is one absolute bound for all choices and all starting depths. -/
theorem ebb_uniform (k : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :
    (∑ y ∈ S, ebbLoss k f y) + (∑' x, ebbReserve k x) ≤ ebbCap := by
  induction k generalizing f S with
  | zero =>
    obtain ⟨C,p⟩ : ∃ C, DepthBound C := h_osc
    exact add_le_add ((sum_le_sum fun y _ => ebb_start f y).trans
      ((reef_env_sum p).sum_le_tsum S (fun _ _ => reef_env_nn _))) le_rfl
  | succ k ih =>
    let M := k + S.sup f
    have v (y : ℕ) (h : y ∈ S) : k+f y ≤ M := Nat.add_le_add_left (le_sup h) k
    have a := ebb_inherit v
    have b := ebb_reserve_pay k (range (3^M))
    have c := ih (f ∘ oddAdvance) (range (3^M))
    linarith

lemma ebb_finite (k : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :
    (∑ y ∈ S, ebbLoss k f y) ≤ ebbCap :=
  (le_add_of_nonneg_right (tsum_nonneg (ebb_reserve_nn _))).trans (ebb_uniform k f S)

noncomputable def ebbRaw (k : ℕ) (f : ℕ → ℕ) (y : ℕ) :=
  if Odd y then max ((h k y - h (k+f y) y)/(y:ℝ)) 0 else 0

lemma ebb_old (h₁ : y < 3^k) (f : ℕ → ℕ) : ebbRaw k f y = ebbLoss k f y := by
  by_cases o : Odd y
  · have u : 0 < k := Nat.pos_of_ne_zero (fun e => by
      subst k
      exact (Nat.not_lt.mpr o.pos) (show y < 1 from h₁))
    have q := (fits_trits u).mpr h₁
    rw [ebbRaw,ebbLoss,pulse_inside q,pulse_inside (le_trans q (Nat.le_add_right k (f y))),
      sub_sub_sub_cancel_right,hRow,hRow,sub_div]
  simp [ebbRaw,ebbLoss,o]

/-- At every table, the total possible subsequent decrease over old
odd rows costs at most one absolute constant, even at separate dates. -/
theorem ebb_raw (k : ℕ) (f : ℕ → ℕ) :
    (∑ y ∈ range (3^k), ebbRaw k f y) ≤ ebbCap := by
  exact (sum_congr rfl fun _ q => ebb_old (mem_range.mp q) f).trans_le (ebb_finite ..)

end CollatzConjecture.Ceiling.TritTableDrawdown

namespace CollatzConjecture.Ceiling.TritTableDrawdown
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare SparseTritDeficit TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def ebbOver (k y : ℕ) :=
  if Odd y then max (hRow k y - rootValue y) 0 else 0

lemma ebb_raw_formula (k : ℕ) (f : ℕ → ℕ) (y : ℕ) :
    ebbRaw k f y = if Odd y then max (hRow k y - hRow (k+f y) y) 0 else 0 := by
  rw [ebbRaw,hRow,hRow,sub_div]

lemma ebb_over_limit (k y : ℕ) :
    Tendsto (fun m => ebbRaw k (fun _ => m) y) atTop (𝓝 (ebbOver k y)) := by
  simp_rw [ebb_raw_formula]
  by_cases a : Odd y
  · have h : Tendsto (fun n => hRow n y) atTop (𝓝 (rootValue y)) := by
      have g := (positive_integer_trace y a.pos).div_const (y:ℝ)
      rwa [mul_div_cancel_right₀ _ (by exact_mod_cast a.pos.ne')] at g
    simp only [ebbOver,ite_eq_left a]
    have d := h.comp (tendsto_add_atTop_nat k)
    simp only [Function.comp_def,Nat.add_comm _ k] at d
    exact (tendsto_const_nhds.sub d).max tendsto_const_nhds
  simp [a,ebbOver]

/-- On the full old table the comparison with the limiting trace
has coefficient one and one absolute additive error. -/
theorem ebb_over (k : ℕ) : (∑ y ∈ range (3^k), ebbOver k y) ≤ ebbCap := by
  have t : Tendsto (fun m => ∑ y ∈ range (3^k), ebbRaw k (fun _ => m) y) atTop
      (𝓝 (∑ y ∈ range (3^k), ebbOver k y)) :=
    tendsto_finsetSum _ (fun y _ => ebb_over_limit k y)
  exact le_of_tendsto' t fun _ => ebb_raw ..

theorem ebb_trace (k : ℕ) (v : ∀ y, F y ∈ Set.Icc (0:ℝ) 1) :
    (∑ y ∈ range (3^k), if Odd y then F y * hRow k y else 0) ≤
    (∑ y ∈ range (3^k), if Odd y then F y * rootValue y else 0) + ebbCap := by
  rw [← sub_le_iff_le_add',← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) (ebb_over k)
  intro y _
  by_cases o : Odd y
  · rw [ebbOver,ite_eq_left o,ite_eq_left o,ite_eq_left o,← mul_sub]
    exact gale_mul (v y) _
  simp [o,ebbOver]

end CollatzConjecture.Ceiling.TritTableDrawdown

namespace CollatzConjecture.Ceiling.TritTableDrawdown
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare SparseTritDeficit TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {φ : ℕ → ℝ → ℝ}

/-- The profile may vary with the integer. There is no requirement
on the ratio of the two trit depths. -/
theorem ebb_profiles (h : ∀ y, Monotone (φ y)) (l : ∀ y, FoilBound C (φ y))
    (p : ∀ y a, 0 ≤ a → 0 ≤ φ y a) (v : k ≤ m) :
    (∑ y ∈ range (3^k), if Odd y then φ y (hRow k y) else 0) ≤
    (∑ y ∈ range (3^m), if Odd y then φ y (hRow m y) else 0) + C * ebbCap := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le v
  have g : 0 ≤ C := (l 0).1
  refine le_trans (b:=(∑ y ∈ range (3^k), if Odd y then φ y (hRow (k+r) y) else 0) +
    C * (∑ y ∈ range (3^k), ebbRaw k (fun _ => r) y)) ?_
    (add_le_add (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.pow_le_pow_right (by decide : 0 < 3) v))
      (fun z _ _ => by split; exact p _ _ (h_row_nn ..);exact le_rfl))
      (mul_le_mul_of_nonneg_left (ebb_raw ..) g))
  rw [← sub_le_iff_le_add',← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [ebb_raw_formula]
  by_cases o : Odd y
  · simp only [ite_eq_left o]
    rcases le_total (hRow k y) (hRow (k+r) y) with q|q
    · exact (sub_nonpos.mpr (h y q)).trans (mul_nonneg g (le_max_right ..))
    rw [max_eq_left (sub_nonneg.mpr q)]
    have f := (l y).2 (hRow k y) (hRow (k+r) y)
    rw [abs_of_nonneg (sub_nonneg.mpr q)] at f
    exact (le_abs_self _).trans f
  simp [o]

theorem ebb_square (v : k ≤ m) :
    squareTotal k ≤ squareTotal m + 2 * ebbCap := by
  have r (_ : ℕ) : Monotone (fun a => stopOne a ^ 2) :=
    fun a b g => pow_le_pow_left₀ (stop_one_range a).1 (sub_nonneg.mp (foil_lip_one g).1) _
  have s := ebb_profiles (φ:=fun _ a => stopOne a ^ 2) r (fun _ => foil_square_bound)
    (fun _ _ _ => sq_nonneg _) v
  simpa only [squareTotal,stopOne,max_eq_right (h_row_nn ..)] using s

lemma ebb_cut_bound (a : ℝ) : FoilBound 1 (fun t => max (t-a) 0) := by
  refine ⟨by norm_num,fun u v => ?_⟩
  rw [one_mul]
  rcases le_total u v with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (max_le_max (sub_le_sub h le_rfl) le_rfl)),
      abs_of_nonpos (sub_nonpos.mpr h)]
    rcases le_total a v with e|e
    · rw [max_eq_left (sub_nonneg.mpr e)]
      linarith [le_max_left (u-a) 0]
    rw [max_eq_right (sub_nonpos.mpr e)]
    linarith [le_max_right (u-a) 0]
  rw [abs_of_nonneg (sub_nonneg.mpr (max_le_max (sub_le_sub h le_rfl) le_rfl)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  rcases le_total a u with e|e
  · rw [max_eq_left (sub_nonneg.mpr e)]
    linarith [le_max_left (v-a) 0]
  rw [max_eq_right (sub_nonpos.mpr e)]
  linarith [le_max_right (v-a) 0]

theorem ebb_peaks (v : k ≤ m) : peakTotal k ≤ peakTotal m + ebbCap := by
  have s := ebb_profiles (φ:=fun y t => max (t-swellCut y) 0)
    (fun _ _ _ h => max_le_max (sub_le_sub h le_rfl) le_rfl)
    (fun _ => ebb_cut_bound _) (fun _ _ _ => le_max_right ..) v
  rw [peak_as_sum,peak_as_sum]
  simpa only [one_mul,swellSum] using s

end CollatzConjecture.Ceiling.TritTableDrawdown

namespace CollatzConjecture.Ceiling.TritTableDrawdown
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare SparseTritDeficit TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-!
## A quantitative bound on the limiting rate from any two depths

The intermediate test after transport is still between zero and one.
The source tail in the two-depth estimate telescopes exactly.
-/

noncomputable def ebbSpan (k m : ℕ) (g : ℕ → ℝ) :=
  oddReading (k+m) g - oddReading k g

noncomputable def ebbRemainder (k m : ℕ) :=
  ∑ i ∈ range m, galeTail 1 (k+i)

lemma ebb_remainder_nn (k m : ℕ) : 0 ≤ ebbRemainder k m :=
  sum_nonneg fun _ _ => gale_tail_nonneg ..

lemma ebb_remainder_eq (k m : ℕ) :
    ebbRemainder k m - ebbRemainder (k+1) m = galeTail 1 k - galeTail 1 (k+m) := by
  have t := sum_range_sub (fun i => galeTail 1 (k+i)) m
  rw [ebbRemainder,ebbRemainder]
  have s (i : ℕ) : k+(i+1)=k+1+i := by omega
  rw [sum_sub_distrib,Nat.add_zero] at t
  have v : (∑ i ∈ range m, galeTail 1 (k+(i+1))) =
      ∑ i ∈ range m, galeTail 1 (k+1+i) := sum_congr rfl fun i _ => by rw [s i]
  rw [v] at t
  linarith

lemma ebb_xfer (k m : ℕ) (v : ∀ y, F y ∈ Set.Icc (0:ℝ) 1) :
    ebbSpan (k+1) m F + ebbRemainder (k+1) m ≤
      ebbSpan k m (nextReading F) + ebbRemainder k m := by
  let S := fun x => F (oddStem x) * newTrit 0 x
  have p := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_add_right k m)
  have e : (∑ x ∈ Ico (3^k) (3^(k+m)), S x) ≤
      ∑ x ∈ Ico (3^k) (3^(k+m)), galeSource 1 x := by
    refine sum_le_sum fun x _ => ?_
    rw [galeSource,one_mul]
    exact gale_mul (v _) _
  rw [sum_Ico_eq_sub _ p,sum_Ico_eq_sub _ p] at e
  have t := ebb_remainder_eq k m
  rw [galeTail,galeTail] at t
  rw [ebbSpan,ebbSpan,show k+1+m=k+m+1 by omega,odd_renewal (k+m),odd_renewal k F]
  unfold S at e
  linarith

lemma ebb_shift (k m t : ℕ) (v : ∀ y, F y ∈ Set.Icc (0:ℝ) 1) :
    ∃ G : ℕ → ℝ, (∀ y, G y ∈ Set.Icc (0:ℝ) 1) ∧
      ebbSpan (k+t) m F + ebbRemainder (k+t) m ≤
        ebbSpan k m G + ebbRemainder k m := by
  induction t generalizing F with
  | zero => exact ⟨F,v,le_rfl⟩
  | succ t ih =>
    obtain ⟨G,g,h⟩ := ih (gale_next v)
    rw [← Nat.add_assoc]
    exact ⟨G,g,(ebb_xfer (k+t) m v).trans h⟩

lemma ebb_slope (m : ℕ) :
    Tendsto (fun k => ebbSpan k m (fun _ => 1)) atTop (𝓝 (m*netLimit)) := by
  induction m with
  | zero => simp [ebbSpan]
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    refine (ih.add (swell_increment.comp (tendsto_add_atTop_nat m))).congr fun k => ?_
    simp only [Function.comp_apply,ebbSpan,swellSigned,← Nat.add_assoc]
    ring

end CollatzConjecture.Ceiling.TritTableDrawdown

namespace CollatzConjecture.Ceiling.TritTableDrawdown
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare SparseTritDeficit TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def ebbRise (k m : ℕ) :=
  ∑ y ∈ range (3^(k+m)), if Odd y then max (pulse (k+m) y - pulse k y) 0 else 0

lemma ebb_span_sum (k m : ℕ) (g : ℕ → ℝ) :
    ebbSpan k m g =
      ∑ y ∈ range (3^(k+m)), if Odd y then g y*(pulse (k+m) y - pulse k y) else 0 := by
  have r : (∑ y ∈ range (3^(k+m)), if Odd y then g y*pulse k y else 0) = oddReading k g :=
    finite_defect (fun y e => by simp [pulse_boundary e])
      (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_add_right k m))
  rw [ebbSpan,← r,oddReading,← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by by_cases a : Odd y <;> simp [a,mul_sub]

lemma ebb_rise_test (k m : ℕ) (v : ∀ y, F y ∈ Set.Icc (0:ℝ) 1) :
    ebbSpan k m F ≤ ebbRise k m := by
  rw [ebb_span_sum,ebbRise]
  refine sum_le_sum fun y _ => ?_
  split
  · exact gale_mul (v _) _
  exact le_rfl

theorem ebb_rise_bound (k m : ℕ) :
    ebbRise k m ≤ swellSigned (k+m) - swellSigned k + ebbCap := by
  have e : swellSigned (k+m)-swellSigned k = ebbSpan k m (fun _ => 1) := rfl
  rw [e,ebb_span_sum,← sub_le_iff_le_add',ebbRise,← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) (ebb_finite k (fun _ => m) (range (3^(k+m))))
  intro y _
  rw [ebbLoss]
  by_cases o : Odd y
  · simp only [ite_eq_left o,one_mul]
    rcases le_total (pulse (k+m) y) (pulse k y) with l|l
    · rw [max_eq_right (sub_nonpos.mpr l),max_eq_left (sub_nonneg.mpr l)]
      linarith
    rw [max_eq_left (sub_nonneg.mpr l),max_eq_right (sub_nonpos.mpr l),sub_self]
  simp [o]

/-- Every pair of depths gives an upper bound on the signed limiting rate.
The first term needs just the two centered tables. The second is a tail
of the positive initial sources, counted at most m times. -/
theorem ebb_rate (k m : ℕ) :
    m * netLimit ≤ ebbRise k m + ebbRemainder k m := by
  refine le_of_tendsto' ((ebb_slope m).comp (tendsto_add_atTop_nat k)) fun t => ?_
  obtain ⟨G,v,h⟩ := ebb_shift k m t (F:=fun _ => 1) (fun _ => by simp)
  simp only [Function.comp_apply,Nat.add_comm t k]
  exact (le_add_of_nonneg_right (ebb_remainder_nn ..)).trans
    (h.trans (add_le_add (ebb_rise_test k m v) le_rfl))

end CollatzConjecture.Ceiling.TritTableDrawdown

namespace CollatzConjecture.Ceiling.TritTableDrawdown
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare SparseTritDeficit TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def ebbForward (k x : ℕ) := if 3^k ≤ x then galeSource 1 x else 0

lemma ebb_forward_nn (k x : ℕ) : 0 ≤ ebbForward k x := by
  unfold ebbForward
  split
  · exact le_max_right ..
  exact le_rfl

lemma ebb_forward_sum (k : ℕ) : Summable (ebbForward k) := by
  refine Summable.of_nonneg_of_le (ebb_forward_nn k) (fun x => ?_) (gale_summable 1)
  unfold ebbForward
  split
  · exact le_rfl
  exact le_max_right ..

lemma ebb_forward_tail (k : ℕ) : galeTail 1 k = ∑' x, ebbForward k x := by
  have v := ((gale_summable 1).tsum_sub (ebb_forward_sum k))
  rw [tsum_eq_sum (s:=range (3^k)) (fun x e => by
    rw [ebbForward,ite_eq_left (le_of_not_gt (mt mem_range.mpr e)),sub_self])] at v
  have z : (∑ x ∈ range (3^k), (galeSource 1 x - ebbForward k x)) =
      ∑ x ∈ range (3^k), galeSource 1 x := by
    refine sum_congr rfl fun x u => ?_
    rw [ebbForward,ite_eq_right (mem_range.mp u).not_ge,sub_zero]
  rw [z] at v
  unfold galeTail
  linarith

lemma ebb_price_row (k m x : ℕ) :
    (∑ i ∈ range m, ebbForward (k+i) x) ≤ reefCost x := by
  unfold ebbForward
  rw [← sum_filter]
  refine le_trans (b:=∑ _i ∈ range (kk x), galeSource 1 x)
    (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => le_max_right ..)) ?_
  · intro i v
    have d := (mem_filter.mp v).2
    apply mem_range.mpr
    by_contra! h
    exact d.not_gt ((level_top x).trans_le (Nat.pow_le_pow_right (by decide)
      (by omega : kk x ≤ k+i)))
  rw [sum_const,card_range,nsmul_eq_mul,galeSource,one_mul,reefCost]
  have g : (1:ℝ) ≤ kk x := by exact_mod_cast (show 1 ≤ kk x by unfold kk;omega)
  exact mul_le_mul (by nlinarith) (max_le (le_abs_self _) (norm_nonneg _))
    (le_max_right ..) (by positivity)

lemma ebb_price_bound (k m : ℕ) : ebbRemainder k m ≤ ∑' x, reefCost x := by
  have v (i : ℕ) (_ : i ∈ range m) : Summable (fun x => ebbForward (k+i) x) :=
    ebb_forward_sum _
  obtain ⟨C,p⟩ : ∃ C, DepthBound C := h_osc
  simp_rw [ebbRemainder,ebb_forward_tail]
  rw [← Summable.tsum_finsetSum v]
  exact (summable_sum v).tsum_le_tsum (ebb_price_row k m) (reef_cost_sum (reef_adjacent p))

theorem ebb_signed (k m : ℕ) : m * netLimit ≤
    swellSigned (k+m) - swellSigned k + (ebbCap + ∑' x, reefCost x) := by
  rw [← add_assoc]
  exact (ebb_rate k m).trans (add_le_add (ebb_rise_bound ..) (ebb_price_bound ..))

end CollatzConjecture.Ceiling.TritTableDrawdown

namespace CollatzConjecture.Ceiling.TritTableDrawdown
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare SparseTritDeficit TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- Over every interval, the peak sum earns at least the limiting
linear rate minus one absolute constant, independent of both endpoints. -/
theorem ebb_trend :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k m : ℕ,
      m * netLimit ≤ peakTotal (k+m) - peakTotal k + B := by
  obtain ⟨C,p⟩ := Metric.isBounded_range_iff.mp
    (swell_correction swell_admissible).cauchySeq.isBounded_range
  let B := ebbCap + (∑' x, reefCost x) + C
  have b : 0 ≤ C := (dist_nonneg.trans (p 0 0))
  refine ⟨B,add_nonneg (add_nonneg ebb_cap_nn (tsum_nonneg reef_cost_nn)) b,fun k m => ?_⟩
  have h := p k (k+m)
  rw [Real.dist_eq] at h
  have q := (le_abs_self _).trans h
  rw [peak_as_sum,peak_as_sum]
  unfold B
  linarith [ebb_signed k m]

theorem ebb_trend_rate :
    ∃ c B : ℝ, 0 < c ∧ 0 ≤ B ∧ ∀ k m : ℕ,
      m * (c*(scale*escapeRate)) ≤ peakTotal (k+m) - peakTotal k + B := by
  obtain ⟨c,l,h,_⟩ := net_rate
  obtain ⟨B,a,e⟩ := ebb_trend
  exact ⟨c,B,l,a,fun k m =>
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (e k m)⟩

/-- It suffices to find arbitrarily long windows with arbitrarily
small upper slope. The starting depth can depend on the length. -/
def EbbSmall :=
  ∀ c : ℝ, 0 < c → ∀ M : ℕ, ∃ k m : ℕ, M ≤ m ∧
    peakTotal (k+m) ≤ peakTotal k + m*c

theorem ebb_windows : EbbSmall ↔ NoDivergentOrbit := by
  constructor
  · intro test x _
    by_contra v
    have e := net_pos v
    obtain ⟨B,_,h⟩ := ebb_trend
    obtain ⟨M,a⟩ := exists_nat_gt (B / (netLimit/2))
    obtain ⟨k,m,g,b⟩ := test (netLimit/2) (half_pos e) M
    have u : (M:ℝ) ≤ m := by exact_mod_cast g
    have t := (div_lt_iff₀ (half_pos e)).mp (a.trans_le u)
    linarith [h k m]
  intro q c l M
  have t := peak_average
  rw [net_zero q] at t
  obtain ⟨m,h,a,b⟩ := ((eventually_ge_atTop M).and ((eventually_gt_atTop 0).and
    (t.eventually (gt_mem_nhds l)))).exists
  refine ⟨0,m,h,?_⟩
  have r : 0 ≤ peakTotal 0 := by
    unfold peakTotal
    apply sum_nonneg
    intro y _
    split
    · exact div_nonneg (le_max_right ..) (Nat.cast_nonneg _)
    exact le_rfl
  change (m:ℝ)⁻¹ * peakTotal m < c at b
  rw [inv_mul_lt_iff₀ (by exact_mod_cast a : (0:ℝ) < m)] at b
  rw [zero_add]
  exact b.le.trans (le_add_of_nonneg_left r)

end CollatzConjecture.Ceiling.TritTableDrawdown

namespace CollatzConjecture.Ceiling.TritTableDrawdown
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare SparseTritDeficit TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {μ : (Set ℕ → Prop) → ℝ}

lemma ebb_rectangle (g : CommonLaw μ) : μ Set.Infinite ≤ escapeRate^2 := by
  refine le_of_tendsto_of_tendsto' (g.at_event Set.Infinite) (escape_law.pow 2) fun N => ?_
  rw [observation,sq,← pairFraction_rect]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  refine sum_le_sum fun i _ => ?_
  exact positiveStartsFraction_mono (fun _ q => both_escape q) N

/-- An upper bound for the infinite common set from any two depths.
It concerns the escape term, independently of the cycle term. -/
theorem ebb_pair :
    ∃ c B : ℝ, 0 < c ∧ 0 ≤ B ∧ ∀ μ, CommonLaw μ → ∀ k m : ℕ,
      (m * (c*scale))^2 * μ Set.Infinite ≤ (peakTotal (k+m) - peakTotal k + B)^2 := by
  obtain ⟨c,B,l,b,q⟩ := ebb_trend_rate
  refine ⟨c,B,l,b,fun μ g k m => ?_⟩
  have h : m*(c*scale)*escapeRate ≤ peakTotal (k+m) - peakTotal k + B := by
    simpa only [mul_assoc] using q k m
  have v := scale_pos
  have r := escapeRate_nonneg
  exact (mul_le_mul_of_nonneg_left (ebb_rectangle g) (sq_nonneg _)).trans
    ((mul_pow _ _ 2).ge.trans (pow_le_pow_left₀ (by positivity) h _))

theorem ebb_two :
    ∃ c : ℝ, 0 < c ∧ ∀ μ, CommonLaw μ → ∀ k m : ℕ,
      (m * (c*scale))^2 * μ Set.Infinite ≤ (ebbRise k m + ebbRemainder k m)^2 := by
  obtain ⟨c,l,q,_⟩ := net_rate
  refine ⟨c,l,fun μ g k m => ?_⟩
  have h : m*(c*scale)*escapeRate ≤ ebbRise k m + ebbRemainder k m := by
    rw [mul_assoc,mul_assoc]
    exact (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg _)).trans (ebb_rate k m)
  have v := scale_pos
  have r := escapeRate_nonneg
  exact (mul_le_mul_of_nonneg_left (ebb_rectangle g) (sq_nonneg _)).trans
    ((mul_pow _ _ 2).ge.trans (pow_le_pow_left₀ (by positivity) h _))

end CollatzConjecture.Ceiling.TritTableDrawdown
