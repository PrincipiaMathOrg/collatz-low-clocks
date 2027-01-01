import Collatz.Community.Ledger.ParityDriftWindow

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
# Common dates for all lower cutoffs in the parity test

For Anton Shakov n-fe070cfb23 and Jack Richardson n-a380d79ad8.
Uses HarmonicParity, ParityDriftWindow and the project's invariant
density theorem by jtsonis based on work of Lech Mazur.

Let P_n be the reciprocal parity sum at shortcut date n through
2^n, and Q(n,s) the same sum stopping at x^2 * 3^s <= 4^s.

* parity_transfer. Q(r+s,s) = P_(r+s) - P_r + O(sqrt(s+1)).
  The error bound is independent of r. A quadratic estimate
  controls the accumulation of the one-step error on long tails.
* parity_late_cap. Uniformly for n>=s as s grows, |Q(n,s)|/s
  is bounded by (log(4/3)/2) times the miss density plus o(1).
* parity_common_dates. If the miss density is positive, take any
  c strictly between zero and 9/35 times that coefficient.
  A positive lower density of dates n has Q(n,s)>c*s for
  ALL s from a fixed threshold through n, simultaneously.
* parity_arbitrary_cut. At each date choose s<=n even after
  seeing the signs. For every choice with s tending to infinity
  the resulting limsup <= 0 test is equivalent to Collatz.
* parity_cut_choice. The upper estimate only needs a favorable
  cutoff at most dates in arbitrarily long samples.

No assertion of the open upper estimates on actual late dates.
-/

namespace CollatzConjecture.Ceiling.ParityCommonDates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity ParityDriftWindow
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

variable {X Y Z R₁ R₂ : ℝ}

lemma creek_join (r : ℕ) (u : L ≤ M) (v : M ≤ N) :
    brookBand r L N = brookBand r L M + brookBand r M N := by
  unfold brookBand
  rw [sum_Ico_eq_sub _ (u.trans v),sum_Ico_eq_sub _ u,sum_Ico_eq_sub _ v]
  ring

lemma creek_add (r : ℕ) (u : L ≤ M) (v : M ≤ N) :
    brookError r L N = brookError r L M + brookError r M N := by
  have a : brookHalf L ≤ brookHalf M := by unfold brookHalf;omega
  have b : brookHalf M ≤ brookHalf N := by unfold brookHalf;omega
  unfold brookError
  rw [creek_join _ u v,creek_join _ a b,
    creek_join _ (Nat.mul_le_mul_left 3 a) (Nat.mul_le_mul_left 3 b)]
  ring

lemma creek_reserve (p : 0 ≤ C) (a : (1:ℝ)/2 ≤ Y) (b : Y ≤ X) :
    C/X^2 + 4*C/(X+Y) ≤ 4*C/X := by
  have h : 0 < Y := by linarith
  have l := h.trans_le b
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left (show X+Y ≤ 4*X*Y by
    nlinarith only [b,mul_le_mul_of_nonneg_left a l.le]) p]

def CreekRule (C : ℝ) :=
  ∀ r L N : ℕ, 2 ≤ L → L ≤ N → |brookError r L N| ≤ C/Real.log L

theorem creek_rule : ∃ C : ℝ, 0 ≤ C ∧ CreekRule C := by
  obtain ⟨C,p,h⟩ := brook_rule
  refine ⟨4*C,by positivity,?_⟩
  intro r L N u v
  suffices q : ∀ t L : ℕ, 2 ≤ L → L ≤ N → N-L ≤ t →
      |brookError r L N| ≤ 4*C/Real.log L by exact q _ _ u v le_rfl
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro L u v z
    have d : Real.log 2 ≤ Real.log L :=
      Real.log_le_log (by norm_num) (by exact_mod_cast u)
    have o : 0 < Real.log L := (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le d
    have b₀ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have b := creek_reserve p (by linarith only [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2) d
    have a (M : ℕ) (m : L ≤ M) (j : M ≤ 2*L) :
        |brookError r L M| ≤ C/(Real.log L)^2 :=
      (le_div_iff₀ (by positivity)).mpr ((mul_comm ..).trans_le (h r L M (by omega) m j))
    rcases le_total N (2*L) with e|e
    · exact (a N v e).trans ((le_add_of_nonneg_right (by positivity : 0 ≤ 4*C/(Real.log L+Real.log 2))).trans b)
    have l := ih (N-2*L) (by omega) (2*L) (by omega) e le_rfl
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity),add_comm (Real.log 2)] at l
    rw [creek_add _ (by omega : L ≤ 2*L) e]
    exact (abs_add_le ..).trans ((add_le_add (a _ (by omega) le_rfl) l).trans b)

end CollatzConjecture.Ceiling.ParityCommonDates

namespace CollatzConjecture.Ceiling.ParityCommonDates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity ParityDriftWindow
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

variable {X Y Z R₁ R₂ : ℝ}

lemma creek_sum (r : ℕ) (_u : 0 < L) :
    |brookBand r 1 L| ≤ 1 + Real.log L := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun i : ℕ => (i:ℝ)⁻¹) fun i m => ?_).trans ?_
  · have l : 0 < i := (mem_Ico.mp m).1
    rw [abs_div,abs_of_pos (by positivity : 0 < (i:ℝ)),← one_div]
    exact div_le_div_of_nonneg_right (pond_bit_bound ..) (by positivity)
  have f := harmonic_le_one_add_log L
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at f
  apply le_trans _ f
  exact sum_le_sum_of_subset_of_nonneg (fun _ m =>
    mem_Icc.mpr ⟨(mem_Ico.mp m).1,(mem_Ico.mp m).2.le⟩) (fun _ _ _ => by positivity)

lemma creek_bits (r s x : ℕ) :
    |pondChange (r+s) x - pondChange r x| ≤ s := by
  unfold pondChange
  rw [sum_range_add,add_sub_cancel_left]
  exact track_bounded _ _ fun _ => pond_bit_bound ..

lemma creek_supply (r s : ℕ) : |pondSignal (r+s) - pondSignal r| ≤ s * ∑' x, ‖supply x‖ := by
  have a := (pond_summable (r+s)).sub (pond_summable r)
  rw [pondSignal,pondSignal,← (pond_summable _).tsum_sub (pond_summable _),← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm a.norm).trans ?_
  rw [← tsum_mul_left]
  refine a.norm.tsum_le_tsum (fun x => ?_) (supply_summable.norm.mul_left (s:ℝ))
  rw [← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (creek_bits ..) (norm_nonneg _)

def CreekSlope (C : ℝ) :=
  ∀ r s : ℕ, |pondP (r+s)-pondP r| ≤ C*((s:ℝ)+1)

theorem creek_slope : ∃ C : ℝ, 0 ≤ C ∧ CreekSlope C := by
  obtain ⟨c,p,h⟩ := pond_signal
  let A := ∑' x, ‖supply x‖
  have b : 0 ≤ A := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨2*c+A,by positivity,fun r s => ?_⟩
  have d : |pondSignal (r+s) - pondSignal r| ≤ s*A := creek_supply r s
  have u := abs_le.mp (h r)
  have v := abs_le.mp (h (r+s))
  rw [abs_le] at d ⊢
  constructor <;> linarith only [u.1,u.2,v.1,v.2,d.1,d.2,b,
    mul_nonneg p (Nat.cast_nonneg (α:=ℝ) s)]

lemma creek_low (g : CreekSlope C) (r s : ℕ) (u : 0 < L) (v : L ≤ N) (w : 2^(r+s) < N) :
    |brookBand (r+s) L N - pondP r| ≤ 4 + Real.log L + C*((s:ℝ)+1) := by
  have a := pond_long w
  rw [brook_range _ u v,abs_le] at a
  have b := abs_le.mp (g r s)
  have d := abs_le.mp (creek_sum (r+s) u)
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,d.1,d.2]

end CollatzConjecture.Ceiling.ParityCommonDates

namespace CollatzConjecture.Ceiling.ParityCommonDates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity ParityDriftWindow
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

variable {X Y Z R₁ R₂ : ℝ}

noncomputable def creekSize (s L : ℕ) :=
  Real.sqrt (brookLag s L ^ 2 + 8*((s:ℝ)+1))

lemma creek_size (s L : ℕ) :
    1 ≤ creekSize s L ∧ |brookLag s L| ≤ creekSize s L ∧
    creekSize s L ^ 2 = brookLag s L ^ 2 + 8*((s:ℝ)+1) := by
  refine ⟨?_,?_,Real.sq_sqrt (by positivity)⟩
  · exact (Real.le_sqrt (by norm_num) (by positivity)).mpr
      (by linarith only [sq_nonneg (brookLag s L),Nat.cast_nonneg (α:=ℝ) s])
  exact (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    (by rw [sq_abs];exact le_add_of_nonneg_right (by positivity))

lemma creek_scale : 1/8 ≤ scale := by
  have v := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (4/3)⁻¹)
  rw [Real.log_inv] at v
  unfold scale
  norm_num at v
  linarith

lemma creek_low_size (p : 0 ≤ c) (k : 5+17*c ≤ C) (u : 0 < L)
    (l : Real.log L ≤ scale*s/2 ∨ s=0) :
    4 + Real.log L + c*((s:ℝ)+1) ≤ C*creekSize s L := by
  obtain ⟨a,b,_⟩ := creek_size s L
  rw [brookLag,abs_le] at b
  have q : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast u)
  have f := mul_le_mul_of_nonneg_right creek_scale (Nat.cast_nonneg (α:=ℝ) s)
  have x : Real.log L ≤ creekSize s L ∧ (s:ℝ) ≤ 16*creekSize s L := by
    rcases l with h|h
    · constructor <;> linarith only [b.1,h,q,f]
    subst s
    rw [Nat.cast_zero,mul_zero,sub_zero] at b
    simpa using And.intro b.2 (show (0:ℝ) ≤ 16*creekSize 0 L by linarith)
  have y : (s:ℝ)+1 ≤ 17*creekSize s L := by linarith only [a,x.2]
  linarith only [a,x.1,mul_le_mul_of_nonneg_left y p,
    mul_le_mul_of_nonneg_right k (zero_le_one.trans a)]

lemma creek_high_size (u : 0 < s) (l : scale*s/2 < Real.log L) :
    creekSize s L ≤ 65*Real.log L := by
  have q := mul_le_mul_of_nonneg_right creek_scale (Nat.cast_nonneg (α:=ℝ) s)
  have v : (1:ℝ) ≤ s := by exact_mod_cast u
  have a : (s:ℝ) ≤ 16*Real.log L := by linarith
  have b : |brookLag s L| ≤ Real.log L := by
    rw [brookLag,abs_le]
    constructor <;> linarith
  obtain ⟨_,_,h⟩ := creek_size s L
  have r : 0 ≤ Real.log L := by linarith
  have y := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at y
  have d := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) s) a 2
  have t : creekSize s L ^ 2 ≤ (65*Real.log L)^2 := by
    nlinarith only [h,y,d,v,sq_nonneg (Real.log L)]
  nlinarith only [t,r]

end CollatzConjecture.Ceiling.ParityCommonDates

namespace CollatzConjecture.Ceiling.ParityCommonDates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity ParityDriftWindow
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

variable {X Y Z R₁ R₂ : ℝ}

lemma creek_round (s : ℕ) (u : 0 < L) :
    (Real.log (2*(brookHalf L:ℝ)) - scale*s)^2 ≤ brookLag s L ^ 2 + 3 := by
  let d := Real.log (2*(brookHalf L:ℝ)) - Real.log L
  have a : (L:ℝ) ≤ 2*brookHalf L := by
    exact_mod_cast (show L ≤ 2*brookHalf L by unfold brookHalf;omega)
  have b : 2*(brookHalf L:ℝ) ≤ L+1 := by
    exact_mod_cast (show 2*brookHalf L ≤ L+1 by unfold brookHalf;omega)
  have p : 0 < 2*(brookHalf L:ℝ) := lt_of_lt_of_le (by positivity) a
  have e : 0 ≤ d := sub_nonneg.mpr (Real.log_le_log (by positivity) a)
  have f : (L:ℝ)*d ≤ 1 := by
    have j := Real.log_le_sub_one_of_pos (div_pos p (by positivity : 0 < (L:ℝ)))
    rw [Real.log_div p.ne' (by positivity)] at j
    unfold d
    have y := mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℝ) L)
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ (by positivity : (L:ℝ) ≠ 0)] at y
    linarith only [b,y]
  have z : d ≤ 1 := (le_mul_of_one_le_left e (show (1:ℝ) ≤ L by exact_mod_cast u)).trans f
  have m : brookLag s L ≤ (L:ℝ) :=
    (sub_le_self _ (mul_nonneg scale_pos.le (Nat.cast_nonneg _))).trans
      ((Real.log_le_sub_one_of_pos (by positivity : 0 < (L:ℝ))).trans (by linarith))
  have g : Real.log (2*(brookHalf L:ℝ)) - scale*s = brookLag s L + d := by
    unfold brookLag d
    ring
  rw [g]
  nlinarith only [mul_le_mul_of_nonneg_right m e,f,mul_le_of_le_one_left e z,z]

/-- The gap left by the two square roots absorbs the full
one-step error on every long tail. -/
lemma creek_slack (s : ℕ) (u : 0 < L) :
    1 ≤ creekSize (s+1) L *
      (creekSize (s+1) L - (creekSize s (brookHalf L) + creekSize s (3*brookHalf L))/2) := by
  have i : 0 < brookHalf L := by unfold brookHalf;omega
  let X := Real.log (2*(brookHalf L:ℝ)) - scale*(↑(s+1):ℝ)
  let Y := Real.log 3/2
  have a : brookLag s (brookHalf L) = X-Y := by
    unfold X Y brookLag
    rw [Real.log_mul (by norm_num) (by positivity),brook_scale]
    push_cast
    ring
  have b : brookLag s (3*brookHalf L) = X+Y := by
    unfold X Y brookLag
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity),brook_scale]
    ring
  have g : X^2 ≤ brookLag (s+1) L ^ 2+3 := creek_round _ u
  have j : Y^2 ≤ 1 := by simpa using pow_le_pow_left₀ brook_three.1 brook_three.2 2
  let P := creekSize s (brookHalf L)
  let Q := creekSize s (3*brookHalf L)
  let R := creekSize (s+1) L
  have f : P^2 = (X-Y)^2 + 8*((s:ℝ)+1) := by rw [← a];exact (creek_size ..).2.2
  have t : Q^2 = (X+Y)^2 + 8*((s:ℝ)+1) := by rw [← b];exact (creek_size ..).2.2
  have h : R^2 = brookLag (s+1) L ^ 2 + 8*((s:ℝ)+1+1) := by
    simpa only [Nat.cast_add_one] using (creek_size (s+1) L).2.2
  change 1 ≤ R*(R-(P+Q)/2)
  linarith only [f,t,g,j,h,sq_nonneg (P-Q),sq_nonneg (R-(P+Q)/2)]

end CollatzConjecture.Ceiling.ParityCommonDates

namespace CollatzConjecture.Ceiling.ParityCommonDates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity ParityDriftWindow
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

variable {X Y Z R₁ R₂ : ℝ}

def CreekPath (C : ℝ) (s : ℕ) :=
  ∀ r L N : ℕ, 0 < L → L ≤ N → 2^(r+s) < N →
    |brookBand (r+s) L N - pondP r| ≤ C*creekSize s L

lemma creek_remainder (h : 0 ≤ c) (k : 65*c ≤ C) (u : 0 < L)
    (l : scale*(↑(s+1):ℝ)/2 < Real.log L) :
    c/Real.log L + (C*creekSize s (brookHalf L) + C*creekSize s (3*brookHalf L))/2 ≤
      C*creekSize (s+1) L := by
  let R := creekSize (s+1) L
  let Q := (creekSize s (brookHalf L) + creekSize s (3*brookHalf L))/2
  have v : 0 < R := zero_lt_one.trans_le (creek_size (s+1) L).1
  have w : 0 < Real.log L :=
    lt_trans (div_pos (mul_pos scale_pos (by positivity)) (by norm_num)) l
  have f : c*R ≤ C*Real.log L := by
    have d : R ≤ 65*Real.log L := creek_high_size (Nat.succ_pos _) l
    linarith only [mul_le_mul_of_nonneg_left d h,mul_le_mul_of_nonneg_right k w.le]
  have z : 1 ≤ R*(R-Q) := creek_slack s u
  have a : c/Real.log L ≤ C/R := (div_le_div_iff₀ w v).mpr f
  have b : C/R ≤ C*(R-Q) := (div_le_iff₀ v).mpr
    (by linarith only [mul_le_mul_of_nonneg_left z (by linarith : 0 ≤ C)])
  have e := a.trans b
  unfold R Q at e
  linarith only [e]

lemma creek_high (p : 0 ≤ c) (k : 65*c ≤ C) (w : CreekRule c) (g : CreekPath C s)
    (r : ℕ) (u : 0 < L) (v : L ≤ N) (t : 2^(r+(s+1)) < N)
    (l : scale*(↑(s+1):ℝ)/2 < Real.log L) :
    |brookBand (r+(s+1)) L N - pondP r| ≤ C*creekSize (s+1) L := by
  have d : 2 ≤ L := by
    by_contra! h
    have e : L=1 := by omega
    rw [e,Nat.cast_one,Real.log_one] at l
    exact l.not_ge (div_nonneg (mul_nonneg scale_pos.le (Nat.cast_nonneg _)) (by norm_num))
  have i : 0 < brookHalf L := by unfold brookHalf;omega
  have j : brookHalf L ≤ brookHalf N := by unfold brookHalf;omega
  have a : 2^(r+s) < brookHalf N := by
    rw [← Nat.add_assoc,pow_succ] at t
    unfold brookHalf
    omega
  have f := abs_le.mp (g _ _ _ i j a)
  have h := abs_le.mp (g r _ _ (by omega : 0 < 3*brookHalf L)
    (Nat.mul_le_mul_left 3 j) (by omega))
  have m := abs_le.mp (w (r+s) L N d v)
  unfold brookError at m
  rw [← Nat.add_assoc]
  refine le_trans ?_ (creek_remainder p k u l)
  rw [abs_le]
  constructor <;> linarith only [m.1,m.2,f.1,f.2,h.1,h.2]

theorem creek_path : ∃ C : ℝ, 0 < C ∧ ∀ s, CreekPath C s := by
  obtain ⟨c,p,w⟩ := creek_rule
  obtain ⟨d,q,g⟩ := creek_slope
  let C := max (5+17*d) (65*c)
  have b : 5+17*d ≤ C := le_max_left ..
  have k : 65*c ≤ C := le_max_right ..
  have low (s r L N : ℕ) (u : 0 < L) (v : L ≤ N) (t : 2^(r+s) < N)
      (z : Real.log L ≤ scale*s/2 ∨ s=0) :
      |brookBand (r+s) L N - pondP r| ≤ C*creekSize s L :=
    (creek_low g r s u v t).trans (creek_low_size q b u z)
  refine ⟨C,by linarith,?_⟩
  intro s
  induction s with
  | zero => exact fun _ _ _ u v t => low _ _ _ _ u v t (.inr rfl)
  | succ s ih =>
    intro r L N u v t
    rcases le_or_gt (Real.log L) (scale*(↑(s+1):ℝ)/2) with a|a
    · exact low _ _ _ _ u v t (.inl a)
    exact creek_high p k w ih r u v t a

end CollatzConjecture.Ceiling.ParityCommonDates

namespace CollatzConjecture.Ceiling.ParityCommonDates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity ParityDriftWindow
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

variable {X Y Z R₁ R₂ : ℝ}

lemma creek_below (u : 0 < x) (v : x < brookHeight s) :
    Real.log x ≤ scale*s := by
  have a := (brook_cut s x).mp v
  have b := Real.log_le_log (by positivity : 0 < (x:ℝ)^2*3^s)
    (show (x:ℝ)^2*3^s ≤ 4^s by exact_mod_cast a)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at b
  push_cast at b
  rw [scale,Real.log_div (by norm_num) (by norm_num)]
  linarith only [b]

lemma creek_height (s : ℕ) :
    0 ≤ brookLag s (brookHeight s) ∧ brookLag s (brookHeight s) ≤ 1 := by
  have y : 1 < brookHeight s := (brook_cut s 1).mpr
    (by simpa using Nat.pow_le_pow_left (by decide : 3 ≤ 4) s)
  let x := brookHeight s - 1
  have u : 0 < x := by unfold x;omega
  have v : x < brookHeight s := by unfold x;omega
  have t := Real.log_le_log (by positivity : 0 < (brookHeight s:ℝ))
    (show (brookHeight s:ℝ) ≤ 2*x by exact_mod_cast (show brookHeight s ≤ 2*x by unfold x;omega))
  rw [Real.log_mul (by norm_num) (by positivity)] at t
  exact ⟨sub_nonneg.mpr (brook_above s),by
    unfold brookLag
    linarith only [creek_below u v,t,Real.log_two_lt_d9]⟩

lemma creek_at_scale (s : ℕ) :
    creekSize s (brookHeight s) ≤ 3*brookRoot s := by
  obtain ⟨u,v⟩ := creek_height s
  have w := pow_le_pow_left₀ u v 2
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by
    nlinarith only [w,(brook_root s).2.1,Nat.cast_nonneg (α:=ℝ) s]⟩

end CollatzConjecture.Ceiling.ParityCommonDates

namespace CollatzConjecture.Ceiling.ParityCommonDates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity ParityDriftWindow
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

variable {X Y Z R₁ R₂ : ℝ}

/-- The reading date n and the cutoff index s can be chosen separately. -/
noncomputable def creekP (n s : ℕ) := brookBand n 1 (brookHeight s)

noncomputable def creekScore (n s : ℕ) := creekP n s/(s:ℝ)

/-- The absolute error depends only on the cutoff index. -/
theorem parity_transfer :
    ∃ C : ℝ, 0 < C ∧ ∀ r s : ℕ,
      |creekP (r+s) s - (pondP (r+s)-pondP r)| ≤ C*brookRoot s := by
  obtain ⟨C,p,g⟩ := creek_path
  refine ⟨3+3*C,by positivity,fun r s => ?_⟩
  let L := brookHeight s
  let N := 2^(r+s)+L
  have u : 0 < L := brook_positive _
  have v : L ≤ N := Nat.le_add_left _ _
  have w : 2^(r+s) < N := by unfold N;omega
  have a := pond_long w
  rw [brook_range _ u v,abs_le] at a
  have b := abs_le.mp ((g s r L N u v w).trans (mul_le_mul_of_nonneg_left (creek_at_scale s) p.le))
  have z : (1:ℝ) ≤ brookRoot s := by exact_mod_cast (brook_root s).1
  change |brookBand (r+s) 1 L - (pondP (r+s)-pondP r)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,z]

lemma creek_close (e : 0 < ε) :
    ∀ᶠ s in atTop, ∀ r : ℕ,
      |creekScore (r+s) s - (pondP (r+s)-pondP r)/s| < ε := by
  obtain ⟨C,p,h⟩ := parity_transfer
  filter_upwards [brook_small p.le e,eventually_gt_atTop 0] with s l u r
  rw [creekScore,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (s:ℝ))]
  exact (div_lt_iff₀ (by positivity)).mpr ((h r s).trans_lt l)

lemma creek_signal_close (e : 0 < ε) :
    ∀ᶠ s in atTop, ∀ r : ℕ,
      |creekScore (r+s) s - (pondSignal (r+s)-pondSignal r)/s| < ε := by
  obtain ⟨C,p,h⟩ := pond_signal
  have t : Tendsto (fun s : ℕ => 2*C/(s:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [creek_close (half_pos e),t.eventually (gt_mem_nhds (half_pos e))] with s a b r
  have l := abs_le.mp (h r)
  have u := abs_le.mp (h (r+s))
  have d : |(pondP (r+s)-pondP r)/s - (pondSignal (r+s)-pondSignal r)/s| < ε/2 := by
    rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg s : (0:ℝ) ≤ s)]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) b
    rw [abs_le]
    constructor <;> linarith only [l.1,l.2,u.1,u.2]
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (a r) d).trans_eq (add_halves ε))

end CollatzConjecture.Ceiling.ParityCommonDates

namespace CollatzConjecture.Ceiling.ParityCommonDates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity ParityDriftWindow
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

variable {X Y Z R₁ R₂ : ℝ}

variable {U V : ℕ → ℕ} {ρ : ℝ}

noncomputable def creekRate (r s x : ℕ) :=
  if x=0 then (0:ℝ) else (pondChange (r+s) x - pondChange r x)/(s:ℝ)

lemma creek_bound (r s x : ℕ) : |creekRate r s x| ≤ 1 := by
  by_cases z : x=0
  · simp [creekRate,z]
  by_cases w : s=0
  · simp [creekRate,w]
  rw [creekRate,ite_eq_right z,abs_div,abs_of_nonneg (Nat.cast_nonneg s : (0:ℝ) ≤ s),
    div_le_one (by positivity)]
  exact creek_bits ..

lemma creek_delta (r s x : ℕ) :
    |creekRate r s (T x) - creekRate r s x| ≤ 2/(s:ℝ) := by
  by_cases z : x=0
  · rw [z,show T 0=0 by decide,sub_self,abs_zero]
    positivity
  have v : T x ≠ 0 := (shortcutStep_pos (Nat.pos_of_ne_zero z)).ne'
  have e : pondChange (r+s) (T x) - pondChange r (T x) -
      (pondChange (r+s) x - pondChange r x) = pondBit (r+s) x - pondBit r x := by
    linarith only [pond_delta (r+s) x,pond_delta r x]
  rw [creekRate,creekRate,ite_eq_right z,ite_eq_right v,← sub_div,abs_div,e,
    abs_of_nonneg (Nat.cast_nonneg s : (0:ℝ) ≤ s)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    ((add_le_add (pond_bit_bound ..) (pond_bit_bound ..)).trans (by norm_num))) (by positivity)

lemma creek_signal (r s : ℕ) : (∑' x, creekRate r s x * supply x) =
    (pondSignal (r+s) - pondSignal r)/(s:ℝ) := by
  rw [pondSignal,pondSignal,← (pond_summable _).tsum_sub (pond_summable _),← tsum_div_const]
  refine tsum_congr fun x => ?_
  by_cases z : x=0
  · simp [z,supply,InvariantDensity.D,TaoDensity.H]
  rw [creekRate,ite_eq_right z,div_mul_eq_mul_div,sub_mul]

def CreekLimit (U V : ℕ → ℕ) (f : ℕ → ℝ) :=
  ∀ x, Tendsto (fun n => creekRate (U n) (V n) x) atTop (𝓝 (f x))

lemma creek_subsequence (U V : ℕ → ℕ) :
    ∃ f φ, StrictMono φ ∧ CreekLimit (U ∘ φ) (V ∘ φ) f := by
  let G (n x : ℕ) : Set.Icc (-1:ℝ) 1 :=
    ⟨creekRate (U n) (V n) x,abs_le.mp (creek_bound ..)⟩
  obtain ⟨f,φ,g,t⟩ := CompactSpace.tendsto_subseq G
  exact ⟨fun x => f x,φ,g,fun x => (continuous_subtype_val.tendsto _).comp
    (tendsto_pi_nhds.mp t x)⟩

lemma CreekLimit.invariant (l : CreekLimit U V f) (u : Tendsto V atTop atTop) :
    ∀ x, f (T x) = f x := by
  intro x
  have a : Tendsto (fun n => (2:ℝ)/(V n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp u)
  have t := le_of_tendsto_of_tendsto' (((l (T x)).sub (l x)).abs) a
    (fun n => creek_delta (U n) (V n) x)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp t)

lemma CreekLimit.paid (l : CreekLimit U V f) (u : Tendsto V atTop atTop)
    (q : ReachesOne x) : f x = 0 := by
  by_cases z : x=0
  · exact tendsto_nhds_unique (l x) (by simp [creekRate,z])
  obtain ⟨i,g⟩ := (reachesOne_iff_shortcut x).mp q
  have t : Tendsto (fun n => (2*((i:ℝ)+1))/(V n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp u)
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto' (l x).abs t (fun n => ?_)
  rw [creekRate,ite_eq_right z,abs_div,abs_of_nonneg (Nat.cast_nonneg (V n) : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    ((add_le_add (pond_home g _) (pond_home g _)).trans_eq (two_mul _).symm)) (by positivity)

lemma CreekLimit.cap (l : CreekLimit U V f) (u : Tendsto V atTop atTop) (x : ℕ) :
    |f x| ≤ flag (¬ReachesOne x) := by
  by_cases v : ReachesOne x
  · rw [l.paid u v,abs_zero]
    exact (flag_bounds _).1
  rw [flag_yes v]
  exact le_of_tendsto' (l x).abs fun _ => creek_bound ..

end CollatzConjecture.Ceiling.ParityCommonDates

namespace CollatzConjecture.Ceiling.ParityCommonDates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity ParityDriftWindow
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

variable {X Y Z R₁ R₂ : ℝ}

variable {U V : ℕ → ℕ} {ρ : ℝ}

lemma creek_nonneg (p : Tendsto basinOneFraction atTop (𝓝 ρ))
    (h : ∀ x, f (T x) = f x) (g : ∀ x, f x ≤ flag (¬ReachesOne x)) :
    Summable (fun x => max (f x) 0 * supply x) ∧
    0 ≤ ∑' x, max (f x) 0 * supply x ∧
    ∑' x, max (f x) 0 * supply x ≤ scale*(1-ρ) := by
  let a (x : ℕ) := max (f x) 0
  have b (x : ℕ) : 0 ≤ a x := le_max_right ..
  have z (x : ℕ) : a x ≤ flag (¬ReachesOne x) := max_le (g x) (flag_bounds _).1
  have c (x : ℕ) : a x ≤ 1 := (z x).trans (flag_bounds _).2
  have t (x : ℕ) : a (T x) = a x := by unfold a;rw [h]
  have d (x : ℕ) : a (2*x) = a x := (t (2*x)).symm.trans (by rw [T_even])
  obtain ⟨r,m⟩ := eventual_mean b c d 0 (fun x _ => t x)
  have e := flux_law b c d (R:=0) (fun x _ => t x) m
  rw [range_zero,sum_empty,sub_zero] at e
  have l : 0 ≤ r := ge_of_tendsto' m fun n =>
    div_nonneg (sum_nonneg fun _ _ => b _) (by positivity)
  have u : r ≤ 1-ρ := by
    refine le_of_tendsto_of_tendsto' m (pond_cash p) (fun n => ?_)
    rw [Av,Av]
    exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => z x) (by positivity)
  refine ⟨label_summable b c,?_⟩
  change 0 ≤ ∑' x, a x * supply x ∧ ∑' x, a x * supply x ≤ scale*(1-ρ)
  rw [e]
  exact ⟨mul_nonneg scale_pos.le l,mul_le_mul_of_nonneg_left u scale_pos.le⟩

lemma CreekLimit.value (l : CreekLimit U V f) (u : Tendsto V atTop atTop)
    (p : Tendsto basinOneFraction atTop (𝓝 ρ)) :
    |∑' x, f x * supply x| ≤ scale*(1-ρ) := by
  have b := l.invariant u
  obtain ⟨s,a,d⟩ := creek_nonneg p b fun x => (le_abs_self _).trans (l.cap u x)
  obtain ⟨t,c,e⟩ := creek_nonneg p (f:=fun x => -f x)
    (fun x => by rw [b]) (fun x => (neg_le_abs _).trans (l.cap u x))
  have g : (∑' x, f x * supply x) =
      (∑' x, max (f x) 0 * supply x) - ∑' x, max (-f x) 0 * supply x := by
    rw [← s.tsum_sub t]
    refine tsum_congr fun x => ?_
    have h : max (f x) 0 - max (-f x) 0 = f x := by
      rcases le_total 0 (f x) with j|j
      · rw [max_eq_left j,max_eq_right (neg_nonpos.mpr j),sub_zero]
      rw [max_eq_right j,max_eq_left (neg_nonneg.mpr j),zero_sub,neg_neg]
    rw [← sub_mul,h]
  rw [g,abs_le]
  exact ⟨by linarith only [a,e],by linarith only [c,d]⟩

lemma CreekLimit.signal (l : CreekLimit U V f) :
    Tendsto (fun n => (pondSignal (U n + V n) - pondSignal (U n))/V n)
      atTop (𝓝 (∑' x, f x * supply x)) := by
  have a : Tendsto (fun n => ∑' x, creekRate (U n) (V n) x * supply x) atTop
      (𝓝 (∑' x, f x * supply x)) := by
    refine tendsto_tsum_of_dominated_convergence supply_summable.norm
      (fun x => (l x).mul_const _) (Eventually.of_forall fun n x => ?_)
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (creek_bound ..)
  simp_rw [creek_signal] at a
  exact a

end CollatzConjecture.Ceiling.ParityCommonDates

namespace CollatzConjecture.Ceiling.ParityCommonDates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity ParityDriftWindow
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

variable {X Y Z R₁ R₂ : ℝ}

variable {U V : ℕ → ℕ} {ρ : ℝ}

lemma creek_uniform_signal (p : Tendsto basinOneFraction atTop (𝓝 ρ)) (h : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ r : ℕ,
      |(pondSignal (r+s)-pondSignal r)/s| < scale*(1-ρ)+ε := by
  by_contra v
  rw [eventually_atTop] at v
  push Not at v
  choose q m r w using v
  have e : Tendsto q atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    filter_upwards [eventually_ge_atTop A] with i u
    exact u.trans (m i)
  obtain ⟨f,φ,g,l⟩ := creek_subsequence r q
  have u := e.comp g.tendsto_atTop
  have b := l.value u p
  obtain ⟨i,t⟩ := (l.signal.abs.eventually
    (gt_mem_nhds (b.trans_lt (lt_add_of_pos_right _ h)))).exists
  exact t.not_ge (w (φ i))

/-- A uniform two-sided cap by the true miss density, allowing an
unbounded lag between the cutoff and the reading date. -/
theorem parity_late_cap (p : Tendsto basinOneFraction atTop (𝓝 ρ)) (h : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ n ≥ s, |creekScore n s| < scale*(1-ρ)+ε := by
  filter_upwards [creek_uniform_signal p (half_pos h),creek_signal_close (half_pos h)] with s a b n v
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le v
  rw [Nat.add_comm]
  have z := abs_lt.mp (a r)
  have f := abs_lt.mp (b r)
  rw [abs_lt]
  constructor <;> linarith only [z.1,z.2,f.1,f.2]

theorem parity_late_cancellation (p : ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1)
    (h : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ n ≥ s, |creekScore n s| < ε := by
  obtain ⟨ρ,q,_⟩ := harmonic_law ash_one
  rw [ash_home] at q
  simpa only [(pond_laws q).2.mpr p,sub_self,mul_zero,zero_add] using parity_late_cap q h

end CollatzConjecture.Ceiling.ParityCommonDates

namespace CollatzConjecture.Ceiling.ParityCommonDates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity ParityDriftWindow
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

variable {X Y Z R₁ R₂ : ℝ}

/-- A record of the parity sum after subtracting the specified slope. -/
def CreekRecord (δ : ℝ) (n : ℕ) :=
  ∀ i ≤ n, δ*((n:ℝ)-i) ≤ pondP n - pondP i

noncomputable def creekCount (P : ℕ → Prop) (n : ℕ) :=
  ∑ i ∈ range n, flag (P (i+1))

lemma creek_count {P Q : ℕ → Prop} (h : ∀ i, P i → Q i) (n : ℕ) :
    creekCount P n ≤ creekCount Q n := by
  refine sum_le_sum fun i _ => ?_
  by_cases a : P (i+1)
  · rw [flag_yes a,flag_yes (h _ a)]
  rw [flag_no a]
  exact (flag_bounds _).1

lemma creek_card (P : ℕ → Prop) (n : ℕ) :
    creekCount P n = ((Icc 1 n).filter P).card := by
  have t : Icc 1 n = Ico 1 (n+1) := by ext;simp
  rw [creekCount,t,← sum_boole,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  exact sum_congr rfl fun i _ => by rw [Nat.add_comm];rfl

lemma creek_running (h : CreekSlope C) (p : 0 ≤ C) (a : 0 ≤ c) (n : ℕ) :
    pondP n ≤ pondP 0 + c*n + 2*C*creekCount (CreekRecord c) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases v : CreekRecord c n
    · cases n with
      | zero => simp [creekCount]
      | succ n =>
        have t := ih n (Nat.lt_succ_self _)
        have u := (abs_le.mp (h n 1)).2
        rw [creekCount,sum_range_succ,flag_yes v,Nat.cast_add_one]
        rw [creekCount] at t
        rw [Nat.cast_one] at u
        linarith only [t,u,a]
    unfold CreekRecord at v
    push Not at v
    obtain ⟨i,u,l⟩ := v
    have d : i < n := lt_of_le_of_ne u (by rintro rfl;simp at l)
    have k : creekCount (CreekRecord c) i ≤ creekCount (CreekRecord c) n :=
      sum_le_sum_of_subset_of_nonneg (range_mono u) fun _ _ _ => (flag_bounds _).1
    linarith only [l,ih i d,mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 2*C)]

lemma creek_frequent (a : 0 < c) (b : c < η)
    (w : ∀ᶠ n in atTop, η*n ≤ pondP n) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, d*n ≤ creekCount (CreekRecord c) n := by
  obtain ⟨C,p,h⟩ := creek_slope
  have q : 0 < 2*(2*C+1) := by positivity
  have e := sub_pos.mpr b
  refine ⟨(η-c)/(2*(2*C+1)),by positivity,?_⟩
  have u := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (2*pondP 0/(η-c)))
  filter_upwards [u,w] with n l g
  have v := (div_le_iff₀ e).mp l
  have z : 0 ≤ creekCount (CreekRecord c) n := sum_nonneg fun _ _ => (flag_bounds _).1
  rw [div_mul_eq_mul_div,div_le_iff₀ q]
  linarith only [v,g,z,creek_running h p a.le n]

end CollatzConjecture.Ceiling.ParityCommonDates

namespace CollatzConjecture.Ceiling.ParityCommonDates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity ParityDriftWindow
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

variable {X Y Z R₁ R₂ : ℝ}

variable {U V : ℕ → ℕ} {ρ : ℝ}

/-- Simultaneous across all the indicated integer cutoffs at date n. -/
def CreekAbove (c : ℝ) (M n : ℕ) :=
  ∀ s ≥ M, s ≤ n → c < creekScore n s

lemma creek_record_test (a : c < η) :
    ∃ M, ∀ n : ℕ, CreekRecord η n → CreekAbove c M n := by
  obtain ⟨M,h⟩ := eventually_atTop.mp
    ((creek_close (sub_pos.mpr a)).and (eventually_gt_atTop 0))
  refine ⟨M,fun n v s u t => ?_⟩
  let r := n-s
  have e : r+s = n := Nat.sub_add_cancel t
  obtain ⟨g,b⟩ := h s u
  have z := g r
  rw [e,abs_lt] at z
  have f := v r (by omega)
  have w : (r:ℝ)+s = n := by exact_mod_cast e
  have d : η ≤ (pondP n - pondP r)/s := (le_div_iff₀ (by positivity)).mpr
    (by linarith only [f,congrArg (fun x => η*x) w])
  linarith only [z.1,d]

lemma creek_abundance (p : Tendsto basinOneFraction atTop (𝓝 ρ))
    (h : 0 < c) (a : c < 9/35*scale*(1-ρ)) :
    ∃ M : ℕ, ∃ d : ℝ, 0 < d ∧
      ∀ᶠ n : ℕ in atTop, d*n ≤ creekCount (CreekAbove c M) n := by
  let l := 9/35*scale*(1-ρ)
  let t := (l-c)/3
  have u : 0 < t := div_pos (sub_pos.mpr a) (by norm_num)
  have b : c+t < l-t := by unfold t;unfold l at *;linarith
  have w : ∀ᶠ n in atTop, (l-t)*n ≤ pondP n := by
    filter_upwards [pond_band p u,eventually_gt_atTop 0] with n v e
    exact ((lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp v.1).le
  obtain ⟨d,q,g⟩ := creek_frequent (add_pos h u) b w
  obtain ⟨M,z⟩ := creek_record_test (lt_add_of_pos_right c u)
  exact ⟨M,d,q,g.mono fun n e => e.trans (creek_count z n)⟩

/-- Positive lower density of dates which work simultaneously for
every cutoff between the fixed lower index and the reading date. -/
theorem parity_common_dates (p : Tendsto basinOneFraction atTop (𝓝 ρ))
    (h : 0 < c) (a : c < 9/35*scale*(1-ρ)) :
    ∃ M : ℕ, ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      d*n ≤ ((Icc 1 n).filter (CreekAbove c M)).card := by
  simpa only [creek_card] using creek_abundance p h a

lemma creek_exists (g : ∀ᶠ n : ℕ in atTop, c*n ≤ creekCount P n) (h : 0 < c)
    (A : ℕ) : ∃ n ≥ A, P n := by
  have u := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (A/c))
  obtain ⟨n,l,t⟩ := (u.and g).exists
  have v : (A:ℝ) < creekCount P n :=
    (by linarith only [(div_lt_iff₀ h).mp l,t])
  by_contra! e
  have q : (Icc 1 n).filter P ⊆ range A := by
    intro i m
    exact mem_range.mpr (lt_of_not_ge (fun z => e i z (mem_filter.mp m).2))
  rw [creek_card] at v
  exact v.not_ge (by exact_mod_cast (card_le_card q).trans_eq (card_range _))

theorem parity_late_alternative :
    (∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, ∀ n ≥ s, |creekScore n s| < ε) ∨
    ¬(∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ∧
      ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∃ d : ℝ, 0 < d ∧
        ∀ᶠ n : ℕ in atTop, d*n ≤ creekCount (CreekAbove c M) n := by
  obtain ⟨ρ,p,_⟩ := harmonic_law ash_one
  rw [ash_home] at p
  obtain ⟨a,b⟩ := pond_laws p
  rcases a.eq_or_lt with l|l
  · have u := b.mp l
    exact .inl ⟨u,fun _ e => parity_late_cancellation u e⟩
  have g : 0 < 9/35*scale*(1-ρ) := mul_pos
    (mul_pos (by norm_num) scale_pos) (sub_pos.mpr l)
  exact .inr ⟨mt b.mpr l.ne,_,half_pos g,creek_abundance p (half_pos g) (half_lt_self g)⟩

end CollatzConjecture.Ceiling.ParityCommonDates

namespace CollatzConjecture.Ceiling.ParityCommonDates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity ParityDriftWindow
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

variable {X Y Z R₁ R₂ : ℝ}

variable {U V : ℕ → ℕ} {ρ : ℝ}

/-- Any choice, even after seeing the signs at that date.
The cutoff index may diverge as slowly as desired. -/
theorem parity_arbitrary_cut (t : Tendsto U atTop atTop) (u : ∀ᶠ n in atTop, U n ≤ n) :
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, creekScore n (U n) < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ∧
    (Tendsto (fun n => creekScore n (U n)) atTop (𝓝 0) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) := by
  have a : Tendsto (fun n => creekScore n (U n)) atTop (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, creekScore n (U n) < ε :=
    fun p _ e => p.eventually (gt_mem_nhds e)
  rcases parity_late_alternative with ⟨p,h⟩|⟨p,c,e,M,d,k,g⟩
  · have l : Tendsto (fun n => creekScore n (U n)) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε b => ?_
      filter_upwards [t.eventually (h ε b),u] with n v w
      rw [Real.dist_eq,sub_zero]
      exact v n w
    exact ⟨iff_of_true (a l) p,iff_of_true l p⟩
  have z : ¬(∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, creekScore n (U n) < ε) := by
    intro w
    obtain ⟨A,b⟩ := eventually_atTop.mp
      (((w c e).and u).and (t.eventually (eventually_ge_atTop M)))
    obtain ⟨n,l,v⟩ := creek_exists g k A
    obtain ⟨⟨o,j⟩,i⟩ := b n l
    exact o.not_ge (v _ i j).le
  exact ⟨iff_of_false z p,iff_of_false (mt a z) p⟩

/-- At each late date allow one favorable cutoff. For each requested
tolerance and fixed starting index it is enough to succeed outside a
set having arbitrarily small proportion in arbitrarily long samples. -/
theorem parity_cut_choice :
    ((∀ ε : ℝ, 0 < ε → ∀ M A : ℕ, ∃ n ≥ A,
      creekCount (CreekAbove ε M) n < ε*n) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) := by
  rcases parity_late_alternative with ⟨p,h⟩|⟨p,c,e,M,d,k,g⟩
  · refine iff_of_true ?_ p
    intro ε l M A
    obtain ⟨S,b⟩ := eventually_atTop.mp (h ε l)
    let L := max M S
    obtain ⟨n,f,t⟩ := ((eventually_ge_atTop A).and
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (L/ε)))).exists
    have q : (Icc 1 n).filter (CreekAbove ε M) ⊆ range L := by
      intro i m
      refine mem_range.mpr (lt_of_not_ge fun r => ?_)
      have a := (mem_filter.mp m).2 L (le_max_left ..) r
      exact a.not_ge ((le_abs_self _).trans (b L (le_max_right ..) i r).le)
    refine ⟨n,f,?_⟩
    rw [creek_card]
    exact lt_of_le_of_lt (by exact_mod_cast (card_le_card q).trans_eq (card_range _))
      (by linarith only [(div_lt_iff₀ l).mp t] : (L:ℝ) < ε*n)
  refine iff_of_false ?_ p
  intro w
  obtain ⟨A,b⟩ := eventually_atTop.mp g
  obtain ⟨n,v,t⟩ := w _ (lt_min e k) M A
  have l : creekCount (CreekAbove c M) n ≤ creekCount (CreekAbove (min c d) M) n :=
    creek_count (fun i f s u z => lt_of_le_of_lt (min_le_left ..) (f s u z)) _
  exact t.not_ge ((mul_le_mul_of_nonneg_right (min_le_right c d)
    (Nat.cast_nonneg n)).trans ((b n v).trans l))

end CollatzConjecture.Ceiling.ParityCommonDates
