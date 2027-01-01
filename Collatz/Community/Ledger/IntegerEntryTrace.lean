import Collatz.Community.Ledger.IntegerTritTrace
import Collatz.Community.Ledger.MovingLandingLaw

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
# Positive, countable trace law for shortcut visits and first entries

In the notation of IntegerTritTrace and MovingLanding (the definitions
of entry and EntryLaw are those of MovingLandingLaw.lean):

* finite_visit_trace: a label invariant above a fixed bound and requiring
  a finite visit has density times scale equal to its trace loss minus
  a finite boundary correction, whenever the ordinary density exists.
* arrival_trace: for a shortcut target y which never visits itself again,
  the result is rootValue y PLUS the trace loss on sources x whose image
  reaches y. In particular rootValue y is at most scale times the density.
* entry_read: a bounded test on first entry, zero on misses, is read
  by the same law. It only uses the entry probabilities of MovingLanding.
* entry_hit_lower: the mean product from the entry label to y gives
  a lower bound for rootValue y after subtracting the loss tail above K.
  This tail tends to zero independently of the choice of y ≤ K.

No assertion of summability for the undiscounted harmonic potential.
-/

namespace CollatzConjecture.Ceiling.IntegerEntryTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace
open MovingLanding (total total_norm entry entry_le entry_above immediate entryCell EntryLaw)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Extend the flux law to a finite set of exceptional even arrows

A finite change of the label repairs every failure of doubling.
The correction is exact by finite transport. This allows targets
on the shortcut graph that are themselves even.
-/

variable {P Q : ℕ → Prop} {d : ℝ}

lemma same_density_outside (q : ∀ x > R, P x ↔ Q x)
    (u : Tendsto (positiveStartsFraction P) atTop (𝓝 d)) :
    Tendsto (positiveStartsFraction Q) atTop (𝓝 d) := by
  have g : Tendsto (fun n : ℕ => (total R P - total R Q)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t := u.sub g
  rw [sub_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop R] with n a
  rw [← total_norm,← total_norm,← sub_div]
  unfold total
  have split : Icc 1 n = Icc 1 R ∪ Ioc R n := by
    ext x
    simp only [mem_Icc,mem_union,mem_Ioc]
    omega
  have dis : Disjoint (Icc 1 R) (Ioc R n) :=
    disjoint_left.mpr fun _ l h => (mem_Ioc.mp h).1.not_ge (mem_Icc.mp l).2
  have e : ∑ i ∈ Ioc R n, MovingLanding.flag (P i) = ∑ i ∈ Ioc R n, MovingLanding.flag (Q i) := by
    refine sum_congr rfl fun i m => ?_
    rw [q i (mem_Ioc.mp m).1]
  rw [split,sum_union dis,sum_union dis,e]
  ring

lemma repair_doubling (r : ∀ x > R, P (T x) ↔ P x) :
    ∃ Q : ℕ → Prop, (∀ x > R, P x ↔ Q x) ∧ (∀ x, Q (2*x) ↔ Q x) := by
  have e (x : ℕ) (u : R < 2*x) : P (2*x) ↔ P x := by
    simpa only [T_even] using (r (2*x) u).symm
  refine ⟨fun x => P (2^R*x),?_,?_⟩
  · intro x l
    suffices ∀ i : ℕ, P x ↔ P (2^i*x) from this _
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have s : x ≤ 2^i*x := Nat.le_mul_of_pos_left _ (by positivity)
      rw [pow_succ',mul_assoc,e _ (by omega)]
      exact ih
  intro x
  by_cases a : x = 0
  · simp [a]
  have b : R < 2^R := Nat.lt_pow_self (by decide)
  have c : 2^R ≤ 2^R*x := Nat.le_mul_of_pos_right _ (by omega)
  change P (2^R*(2*x)) ↔ P (2^R*x)
  rw [mul_left_comm,e (2^R*x) (by omega)]

noncomputable def fluxToll (P : ℕ → Prop) (x : ℕ) :=
  (flag (P (T x))-flag (P x))*TaoDensity.H x

noncomputable def signedBill (P : ℕ → Prop) := ∑' x, flag (P x)*supply x

lemma finite_repair (q : ∀ x ≥ R, P x ↔ Q x) :
    signedBill P - signedBill Q =
      (∑ x ∈ range (2*R), fluxToll P x) - ∑ x ∈ range (2*R), fluxToll Q x := by
  let f := fun x => flag (P x)-flag (Q x)
  have g : ∀ x ≥ R, f x = 0 := by
    intro x h
    simp [f,q x h]
  have u (A : ℕ → Prop) : Summable (fun x => flag (A x)*supply x) :=
    label_summable (fun _ => (flag_bounds _).1) (fun _ => (flag_bounds _).2)
  have a : signedBill P - signedBill Q = ∑' x, f x*supply x := by
    unfold signedBill
    rw [← (u P).tsum_sub (u Q)]
    exact tsum_congr fun x => (sub_mul ..).symm
  rw [a,tsum_eq_sum (s:=range R)
    (fun x m => by rw [g x (le_of_not_gt fun l => m (mem_range.mpr l)),zero_mul]),
    finite_transport g (le_refl _),← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold f fluxToll
  ring

end CollatzConjecture.Ceiling.IntegerEntryTrace

namespace CollatzConjecture.Ceiling.IntegerEntryTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace
open MovingLanding (total total_norm entry entry_le entry_above immediate entryCell EntryLaw)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {P : ℕ → Prop} {d : ℝ}

theorem eventual_flux (r : ∀ x > R, P (T x) ↔ P x)
    (u : Tendsto (positiveStartsFraction P) atTop (𝓝 d)) :
    signedBill P - ∑ x ∈ range (2*(R+1)), fluxToll P x = scale*d := by
  obtain ⟨Q,g,e⟩ := repair_doubling r
  have t : ∀ x > 2*R, Q (T x) ↔ Q x := by
    intro x h
    have q : R < T x := by
      have l := lower_clock x 1
      simp only [pow_one,Function.iterate_one] at l
      omega
    rw [← g _ q,← g x (by omega),r x (by omega)]
  have sum : ∑ x ∈ range (2*(R+1)), fluxToll Q x =
      ∑ i ∈ range (2*R), correction (fun x => flag (Q x)) i := by
    rw [sum_two_mul]
    have s (i : ℕ) : fluxToll Q (2*i)+fluxToll Q (2*i+1) =
        correction (fun x => flag (Q x)) i := by
      rw [fluxToll,fluxToll,T_even,e,sub_self,zero_mul,zero_add,correction,diff3,
        show T (2*i+1)=3*i+2 by have := T_odd (odd_two_mul_add_one i);omega]
    simp_rw [s]
    have z (i : ℕ) (h : R ≤ i) :
        correction (fun x => flag (Q x)) i = 0 := by
      rw [correction,diff3,← t (2*i+1) (by omega),
        show T (2*i+1)=3*i+2 by have := T_odd (odd_two_mul_add_one i);omega,
        sub_self,zero_mul]
    exact (finite_defect z (by omega : R ≤ R+1)).trans
      (finite_defect z (by omega : R ≤ 2*R)).symm
  have v := label_formula e t (same_density_outside g u)
  have f := finite_repair (R:=R+1) (fun x a => g x a)
  change signedBill Q - _ = _ at v
  linarith only [v,f,sum]

theorem single_flux (r : ∀ x ≠ y, P (T x) ↔ P x) (q : P y) (t : ¬P (T y))
    (u : Tendsto (positiveStartsFraction P) atTop (𝓝 d)) :
    TaoDensity.H y + signedBill P = scale*d := by
  have h := eventual_flux (R:=y) (fun x a => r x a.ne') u
  rw [sum_eq_single_of_mem y (mem_range.mpr (by omega)),fluxToll,flag_yes q,flag_no t] at h
  · linarith
  intro x _ a
  rw [fluxToll,r x a,sub_self,zero_mul]

end CollatzConjecture.Ceiling.IntegerEntryTrace

namespace CollatzConjecture.Ceiling.IntegerEntryTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace
open MovingLanding (total total_norm entry entry_le entry_above immediate entryCell EntryLaw)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Read any union of components

All calculations of the signed loss also hold separately on a
union of components. Only the shortcut invariance of the label
is required here.
-/

noncomputable def portion (P : ℕ → Prop) (f : ℕ → ℝ) :=
  ∑' x, flag (P x)*f x

variable {P : ℕ → Prop} {U : ℕ → ℕ} {f g : ℕ → ℝ}

lemma portion_add (P : ℕ → Prop) (a : Summable f) (b : Summable g) :
    portion P (fun x => f x + g x) = portion P f + portion P g := by
  simp only [portion,mul_add]
  exact (masked_sum a P).tsum_add (masked_sum b P)

lemma portion_sub (P : ℕ → Prop) (a : Summable f) (b : Summable g) :
    portion P (fun x => f x - g x) = portion P f - portion P g := by
  simp only [portion,mul_sub]
  exact (masked_sum a P).tsum_sub (masked_sum b P)

end CollatzConjecture.Ceiling.IntegerEntryTrace

namespace CollatzConjecture.Ceiling.IntegerEntryTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace
open MovingLanding (total total_norm entry entry_le entry_above immediate entryCell EntryLaw)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Change the trit precision without changing a boundary flux

The difference of two shifted tables is absolutely summable.
The original harmonic weights need not be summable.
-/

lemma shift_in (n y : ℕ) :
    pushAt T factor (shiftedH n) (2*y+1) y = shiftedH n y + newTrit n y := by
  by_cases a : High y
  · rw [incoming_high a n (by omega),newTrit,onHalf,onHalf,ite_eq_left a,ite_eq_left a]
    abel
  rw [newTrit_off a,add_zero,incoming_shifted _ (by omega)]
  rcases Nat.eq_zero_or_pos y with rfl|u
  · simp [shiftedH]
  rw [lower_step u a]
  rfl

lemma low_shift_offset (n y : ℕ) (g : ¬High y) :
    shiftedH (n+1) y - shiftedH n y =
      pushed T (fun x => factor x * newTrit n x) y := by
  rw [← incoming_low g (n+1) (show 2*y < 2*y+1 by omega),
    ← incoming_low g n (show 2*y < 2*y+1 by omega),
    pushed_eq (fun _ q => shortcut_parent q),pushAt,pushAt,pushAt,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : T x=y <;> simp [pieceTo,e,newTrit,mul_sub]

theorem shift_offset_sum (n : ℕ) :
    Summable (fun y => shiftedH (n+1) y - shiftedH n y) := by
  have b : Summable (fun x => factor x * newTrit n x) := by
    refine Summable.of_norm_bounded (trit_summable n).norm fun x => ?_
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (factor_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (factor_le _)
  have e : (fun y => shiftedH (n+1) y-shiftedH n y) =
      fun y => newTrit n y +
        flag (¬High y)*pushed T (fun x => factor x*newTrit n x) y := by
    funext y
    by_cases q : High y
    · simp [newTrit,onHalf,q,flag]
    rw [low_shift_offset _ _ q,flag_yes q,one_mul,newTrit_off q,zero_add]
  rw [e]
  exact (trit_summable n).add (masked_sum (pushed_series T b) _)

noncomputable def shiftOffset (n y : ℕ) := shiftedH n y-TaoDensity.H y

theorem shift_absolute (n : ℕ) : Summable (shiftOffset n) := by
  induction n with
  | zero => exact summable_zero.congr fun y => (sub_self (TaoDensity.H y)).symm
  | succ n ih =>
    refine ((shift_offset_sum n).add ih).congr fun y => ?_
    simp only [shiftOffset,sub_add_sub_cancel]

lemma shift_balance (n y : ℕ) :
    newTrit n y + pushed T (paid (shiftedH n)) y =
      supply y + (pushed T (shiftOffset n) y - shiftOffset n y) := by
  have e : pushed T (paid (shiftedH n)) y =
      (∑ x ∈ range (2*y+1), flag (T x = y)*shiftedH n x) -
        pushAt T factor (shiftedH n) (2*y+1) y := by
    rw [pushed_full,pushAt,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases q : T x = y
    · rw [pieceTo,ite_eq_left q,flag_yes q,one_mul,one_mul,paid,sub_mul,one_mul]
    rw [pieceTo,ite_eq_right q,flag_no q,zero_mul,zero_mul,sub_zero]
  rw [e,shift_in,pushed_full]
  simp only [shiftOffset,mul_sub,sum_sub_distrib,in_sum y (show 2*y < 2*y+1 by omega)]
  ring

end CollatzConjecture.Ceiling.IntegerEntryTrace

namespace CollatzConjecture.Ceiling.IntegerEntryTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace
open MovingLanding (total total_norm entry entry_le entry_above immediate entryCell EntryLaw)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A fixed event with finitely many exceptional edges

The physical density equals a moving supply plus a charge on just
those edges. The formula is exact at every extra trit depth.
-/

variable {P : ℕ → Prop} {d : ℝ}

lemma portion_preimage {U : ℕ → ℕ} {f : ℕ → ℝ} (P : ℕ → Prop) (q : Summable f) :
    portion P (pushed U f) = portion (fun x => P (U x)) f := by
  unfold portion
  rw [← pushed_total U (masked_sum q _)]
  refine tsum_congr fun y => ?_
  rw [pushed,pushed,← tsum_mul_left]
  refine tsum_congr fun x => ?_
  by_cases e : U x = y
  · subst y
    rw [delivered,delivered,ite_eq_left rfl,ite_eq_left rfl]
  rw [delivered,delivered,ite_eq_right e,ite_eq_right e,mul_zero]

noncomputable def edgeToll (R : ℕ) (P : ℕ → Prop) (f : ℕ → ℝ) :=
  ∑ x ∈ range (2*(R+1)), (flag (P (T x))-flag (P x))*f x

lemma toll_summable {f : ℕ → ℝ} (g : ∀ x > R, P (T x) ↔ P x) (q : Summable f) :
    portion (fun x => P (T x)) f - portion P f = edgeToll R P f := by
  rw [portion,portion,← (masked_sum q _).tsum_sub (masked_sum q _),
    tsum_eq_sum (s:=range (2*(R+1)))]
  · exact sum_congr rfl fun x _ => (sub_mul ..).symm
  intro x v
  have t := not_lt.mp (mt mem_range.mpr v)
  rw [g x (by omega),sub_self]

lemma toll_offset (R n : ℕ) (P : ℕ → Prop) :
    edgeToll R P (shiftOffset n) = edgeToll R P (shiftedH n) - edgeToll R P TaoDensity.H := by
  simp only [edgeToll,shiftOffset,mul_sub,sum_sub_distrib]

lemma shift_paid_bound (n x : ℕ) : paid (shiftedH n) x ≤ paid rootEnvelope x :=
  mul_le_mul_of_nonneg_left (bounds_shifted n x) (sub_nonneg.mpr (factor_le _))

lemma shift_paid_sum (n : ℕ) : Summable (paid (shiftedH n)) :=
  Summable.of_nonneg_of_le (paid_nonneg (shift_nonneg n)) (shift_paid_bound n) envelope_summable

theorem shift_read (g : ∀ x > R, P (T x) ↔ P x)
    (u : Tendsto (positiveStartsFraction P) atTop (𝓝 d)) (n : ℕ) :
    portion P (newTrit n) + portion (fun x => P (T x)) (paid (shiftedH n)) -
      edgeToll R P (shiftedH n) = scale*d := by
  have e : portion P supply - edgeToll R P TaoDensity.H = scale*d := eventual_flux g u
  have a := congrArg (portion P) (funext (shift_balance n))
  rw [portion_add P (trit_summable n) (pushed_series T (shift_paid_sum n)),
    portion_preimage P (shift_paid_sum n),
    portion_add P supply_summable ((pushed_series T (shift_absolute n)).sub (shift_absolute n)),
    portion_sub P (pushed_series T (shift_absolute n)) (shift_absolute n),
    portion_preimage P (shift_absolute n),toll_summable g (shift_absolute n),
    toll_offset] at a
  linarith only [a,e]

end CollatzConjecture.Ceiling.IntegerEntryTrace

namespace CollatzConjecture.Ceiling.IntegerEntryTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace
open MovingLanding (total total_norm entry entry_le entry_above immediate entryCell EntryLaw)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def stride (x : ℕ) := if High (T x) then 1 else 2

def duration (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => stride x + duration (turn x) n

end CollatzConjecture.Ceiling.IntegerEntryTrace

namespace CollatzConjecture.Ceiling.IntegerEntryTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace
open MovingLanding (total total_norm entry entry_le entry_above immediate entryCell EntryLaw)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

theorem steps_at_return (x n : ℕ) : T^[duration x n] x = turn^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have t : T^[stride x] x = turn x := by
      by_cases a : High (T x)
      · rw [stride,ite_eq_left a,turn,ite_eq_left a,Function.iterate_one]
      rw [stride,ite_eq_right a,turn,ite_eq_right a]
      rfl
    rw [duration,add_comm,Function.iterate_add_apply,t,ih,Function.iterate_succ_apply]

end CollatzConjecture.Ceiling.IntegerEntryTrace

namespace CollatzConjecture.Ceiling.IntegerEntryTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace
open MovingLanding (total total_norm entry entry_le entry_above immediate entryCell EntryLaw)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def FiniteT (x : ℕ) := ∃ B, ∀ n : ℕ, T^[n] x ≤ B

lemma unbounded_inj (p : ¬FiniteT x) : Function.Injective (fun n : ℕ => T^[n] x) := by
  have g (i j : ℕ) (l : i < j) (e : T^[i] x = T^[j] x) : False := by
    refine p ⟨(range j).sup (fun n => T^[n] x), ?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases a : n < j
      · exact le_sup (f:=fun n => T^[n] x) (mem_range.mpr a)
      have s : T^[n-j+i] x = T^[n] x := by
        rw [Function.iterate_add_apply,e,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]
      rw [← s]
      exact ih _ (by omega)
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · exact (g i j l e).elim
  · exact l
  exact (g j i l e.symm).elim

end CollatzConjecture.Ceiling.IntegerEntryTrace

namespace CollatzConjecture.Ceiling.IntegerEntryTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace
open MovingLanding (total total_norm entry entry_le entry_above immediate entryCell EntryLaw)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

theorem discount_zero (l : 0 < x) (q : FiniteT x) :
    Tendsto (discount x) atTop (𝓝 0) := by
  let d := ⨅ t, discount x t
  have a : BddBelow (Set.range (discount x)) :=
    ⟨0,fun _ ⟨n,h⟩ => h ▸ (discount_pos x n).le⟩
  have t : Tendsto (discount x) atTop (𝓝 d) := tendsto_atTop_ciInf (discount_anti x) a
  have h : 0 ≤ d := ge_of_tendsto' t fun _ => (discount_pos ..).le
  suffices d = 0 by rwa [← this]
  by_contra v
  have p := h.lt_of_ne (Ne.symm v)
  obtain ⟨B,r⟩ := q
  have g : ∀ᶠ n in atTop, ∀ y ∈ range (B+1), turn^[n] x = y → 1 ≤ turnFactor y := by
    refine (eventually_all_finset _).mpr fun y _ => ?_
    rcases lt_or_ge (turnFactor y) 1 with b|b
    · have e := (t.const_mul (turnFactor y)).eventually_lt (t.comp (tendsto_add_atTop_nat 1))
        (mul_lt_of_lt_one_left p b)
      filter_upwards [e] with n z f
      change turnFactor y * discount x n < discount x (n+1) at z
      rw [discount_last,f] at z
      exact (lt_irrefl _ z).elim
    exact Eventually.of_forall fun _ _ => b
  obtain ⟨M,u⟩ := eventually_atTop.mp g
  have k (i : ℕ) : turn^[M+i] x + i ≤ turn^[M] x := by
    induction i with
    | zero => simp
    | succ i ih =>
      have y : turn^[M+i] x ∈ range (B+1) := by
        rw [← steps_at_return]
        exact mem_range.mpr (Nat.lt_succ_of_le (r _))
      have c := lower_of_one (turn_iterate_pos l _) (u (M+i) (by omega) _ y rfl)
      change turn^[M+i+1] x + (i+1) ≤ _
      rw [Function.iterate_succ_apply']
      omega
  have := k (turn^[M] x+1)
  omega

end CollatzConjecture.Ceiling.IntegerEntryTrace

namespace CollatzConjecture.Ceiling.IntegerEntryTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace
open MovingLanding (total total_norm entry entry_le entry_above immediate entryCell EntryLaw)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A label which requires some visit below a fixed ceiling

On an escaping trajectory such a label eventually disappears.
On a bounded positive trajectory the accumulated discount tends
to zero. These are separate reasons to lose the moving term.
-/

def NeedsVisit (K : ℕ) (P : ℕ → Prop) :=
  ∀ x, P x → ∃ t, T^[t] x ≤ K

variable {P : ℕ → Prop}

lemma duration_ge (x n : ℕ) : n ≤ duration x n := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [duration,stride]
    have := ih (turn x)
    split <;> omega

lemma beyond_band (p : ¬FiniteT x) (K : ℕ) :
    ∀ᶠ n in atTop, ∀ t : ℕ, K < T^[t] (turn^[n] x) := by
  have a : Tendsto (fun n => T^[n] x) atTop atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact (unbounded_inj p).tendsto_cofinite
  obtain ⟨B,h⟩ := eventually_atTop.mp (a.eventually (eventually_gt_atTop K))
  filter_upwards [eventually_ge_atTop B] with n v
  intro t
  rw [← steps_at_return,← Function.iterate_add_apply]
  exact h _ (v.trans ((duration_ge x n).trans (Nat.le_add_left _ _)))

lemma moving_vanish (g : NeedsVisit K P) (x : ℕ) :
    Tendsto (fun n => flag (P (turn^[n] x))*(discount x n * newTrit 0 x))
      atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos x with rfl|u
  · have h : ¬High 0 := fun q => (Nat.lt_irrefl 0) (high_pos q)
    simp [newTrit_off h]
  by_cases b : FiniteT x
  · have v := ((discount_zero u b).mul_const (newTrit 0 x)).norm
    rw [zero_mul,norm_zero] at v
    refine squeeze_zero_norm (fun n => ?_) v
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (flag_bounds _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (flag_bounds _).2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [beyond_band b K] with n h
  have r : ¬P (turn^[n] x) := by
    intro w
    obtain ⟨t,a⟩ := g _ w
    exact (h t).not_ge a
  rw [flag_no r,zero_mul]

lemma vanishing_portion (g : NeedsVisit K P) :
    Tendsto (fun n => portion P (newTrit n)) atTop (𝓝 0) := by
  have e (k : ℕ) : portion P (newTrit k) =
      portion (fun x => P (turn^[k] x)) (fun x => discount x k * newTrit 0 x) := by
    have q := trit_transport 0 k
    rw [zero_add] at q
    rw [q,portion_preimage P (trit_discount_sum 0 k)]
  simp_rw [e,portion]
  rw [show (0:ℝ) = ∑' _ : ℕ, (0:ℝ) by simp]
  apply tendsto_tsum_of_dominated_convergence newTrit_first.norm
  · exact moving_vanish g
  refine Eventually.of_forall fun n x => ?_
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (flag_bounds _).1]
  apply (mul_le_of_le_one_left (norm_nonneg _) (flag_bounds _).2).trans
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (discount_pos ..)]
  exact mul_le_of_le_one_left (norm_nonneg _) (discount_le ..)

end CollatzConjecture.Ceiling.IntegerEntryTrace

namespace CollatzConjecture.Ceiling.IntegerEntryTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace
open MovingLanding (total total_norm entry entry_le entry_above immediate entryCell EntryLaw)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def Arrive (y x : ℕ) := ∃ i : ℕ, T^[i] x = y

lemma arrive_zero (y : ℕ) : Arrive y y := ⟨0,rfl⟩

lemma arrive_pre (r : Arrive y (T x)) : Arrive y x := by
  obtain ⟨i,q⟩ := r
  exact ⟨i+1,by rwa [Function.iterate_succ_apply]⟩

lemma arrive_step (q : x ≠ y) : Arrive y (T x) ↔ Arrive y x := by
  refine ⟨arrive_pre,?_⟩
  rintro ⟨_|i,r⟩
  · exact (q r).elim
  exact ⟨i,by rwa [Function.iterate_succ_apply] at r⟩

end CollatzConjecture.Ceiling.IntegerEntryTrace

namespace CollatzConjecture.Ceiling.IntegerEntryTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace
open MovingLanding (total total_norm entry entry_le entry_above immediate entryCell EntryLaw)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A positive formula at every nonperiodic target

The density of all first visits is precisely the trace at the
target plus the upstream loss, divided by the normalization.
-/

variable {P : ℕ → Prop} {d : ℝ}

lemma shift_paid_limit (P : ℕ → Prop) :
    Tendsto (fun n => portion P (paid (shiftedH n))) atTop (𝓝 (portion P traceCost)) := by
  rw [cost_eq]
  unfold portion
  apply tendsto_tsum_of_dominated_convergence envelope_summable
  · intro x
    exact ((root_limit x).const_mul (1-factor x)).const_mul _
  refine Eventually.of_forall fun n x => ?_
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (flag_bounds _).1,Real.norm_eq_abs,
    abs_of_nonneg (paid_nonneg (shift_nonneg n) x)]
  exact (mul_le_of_le_one_left (paid_nonneg (shift_nonneg n) x)
    (flag_bounds _).2).trans (shift_paid_bound n x)

lemma edgeToll_limit (P : ℕ → Prop) (R : ℕ) :
    Tendsto (fun n => edgeToll R P (shiftedH n)) atTop (𝓝 (edgeToll R P rootValue)) := by
  unfold edgeToll
  exact tendsto_finsetSum _ fun x _ => (root_limit x).const_mul _

theorem finite_visit_trace (q : NeedsVisit K P) (g : ∀ x > R, P (T x) ↔ P x)
    (u : Tendsto (positiveStartsFraction P) atTop (𝓝 d)) :
    portion (fun x => P (T x)) traceCost - edgeToll R P rootValue = scale*d := by
  have t := ((vanishing_portion q).add (shift_paid_limit (fun x => P (T x)))).sub
    (edgeToll_limit P R)
  rw [zero_add] at t
  exact tendsto_nhds_unique (t.congr (shift_read g u)) tendsto_const_nhds

lemma needs_anchor (y : ℕ) : NeedsVisit y (Arrive y) := by
  rintro x ⟨i,e⟩
  exact ⟨i,e.le⟩

lemma anchor_toll (v : ¬Arrive y (T y)) :
    edgeToll y (Arrive y) rootValue = -rootValue y := by
  rw [edgeToll,sum_eq_single_of_mem y (mem_range.mpr (by omega))]
  · rw [flag_no v,flag_yes (arrive_zero y)]
    ring
  intro x _ a
  rw [arrive_step a,sub_self,zero_mul]

theorem arrival_trace (p : Tendsto (positiveStartsFraction (Arrive y)) atTop (𝓝 d)) (v : ¬Arrive y (T y)) :
    rootValue y + portion (fun x => Arrive y (T x)) traceCost = scale*d := by
  have h := finite_visit_trace (needs_anchor y)
    (R:=y) (fun _ q => arrive_step q.ne') p
  rwa [anchor_toll v,sub_neg_eq_add,add_comm] at h

theorem sharp_lift (p : Tendsto (positiveStartsFraction (Arrive y)) atTop (𝓝 d)) (v : ¬Arrive y (T y)) :
    rootValue y ≤ scale*d := by
  rw [← arrival_trace p v]
  exact le_add_of_nonneg_right (tsum_nonneg fun x =>
    mul_nonneg (flag_bounds _).1 (cost_nonneg x))

end CollatzConjecture.Ceiling.IntegerEntryTrace

namespace CollatzConjecture.Ceiling.IntegerEntryTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace
open MovingLanding (total total_norm entry entry_le entry_above immediate entryCell EntryLaw)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A bounded test at a finite entry

Evaluate an arbitrary nonnegative function at the first shortcut
entry. A zero value at the miss symbol removes all paths that
never enter. The formula below uses only a summable lost weight
and the actual low edges.
-/

variable {π : ℕ → ℕ → ℝ} {g : ℕ → ℝ}

lemma needs_entry (q : 0 < y) (K : ℕ) :
    NeedsVisit K (fun x => entry K x = y) := by
  intro x h
  by_contra t
  rw [entry,dite_eq_right t] at h
  exact q.ne h

lemma entry_charge (p : EntryLaw π) (K : ℕ) (h : 0 < y) :
    portion (fun x => entry K (T x) = y) traceCost -
      edgeToll K (fun x => entry K x = y) rootValue = scale*π K y :=
  by
  have t := p K y
  unfold entryCell at t
  exact finite_visit_trace (R:=K) (d:=π K y) (P:=fun x => entry K x = y)
    (needs_entry h K) (fun _ q => by rw [entry_above q]) t

lemma entry_expand (g : ℕ → ℝ) (K x : ℕ) :
    ∑ y ∈ range (K+1), g y * flag (entry K x = y) = g (entry K x) := by
  rw [sum_eq_single_of_mem (entry K x) (mem_range.mpr (Nat.lt_succ_of_le (entry_le ..))),
    flag_yes rfl,mul_one]
  exact fun _ _ e => by rw [flag_no e.symm,mul_zero]

noncomputable def sampleTrace (K : ℕ) (g : ℕ → ℝ) :=
  ∑' x, g (entry K (T x))*traceCost x

noncomputable def traceEdge (K : ℕ) (g : ℕ → ℝ) (x : ℕ) :=
  (g (entry K (T x))-g (entry K x))*rootValue x

lemma sample_expand (g : ℕ → ℝ) (K : ℕ) :
    (∑ y ∈ range (K+1),
      g y * portion (fun x => entry K (T x) = y) traceCost) = sampleTrace K g := by
  simp only [portion,← tsum_mul_left]
  rw [← Summable.tsum_finsetSum]
  · refine tsum_congr fun x => ?_
    simp only [← mul_assoc,← sum_mul,entry_expand]
  intro y _
  exact (masked_sum trace_cost_sum _).mul_left _

lemma edge_expand (g : ℕ → ℝ) (K : ℕ) :
    (∑ y ∈ range (K+1), g y * edgeToll K (fun x => entry K x = y) rootValue) =
      ∑ x ∈ range (K+1), traceEdge K g x := by
  simp only [edgeToll,mul_sum]
  rw [sum_comm]
  have e (x : ℕ) :
      ∑ y ∈ range (K+1),
        g y * ((flag (entry K (T x) = y)-flag (entry K x = y))*rootValue x) =
        traceEdge K g x := by
    simp only [← mul_assoc,← sum_mul,mul_sub,sum_sub_distrib,entry_expand,traceEdge]
  simp_rw [e]
  symm
  refine sum_subset (range_mono (by omega)) fun x _ w => ?_
  have z := not_lt.mp (mt mem_range.mpr w)
  rw [traceEdge,entry_above (by omega : K < x),sub_self,zero_mul]

theorem entry_read (p : EntryLaw π) (K : ℕ) (a : g 0 = 0) :
    scale * (∑ y ∈ range (K+1), g y * π K y) =
      sampleTrace K g - ∑ x ∈ range (K+1), traceEdge K g x := by
  rw [← sample_expand,← edge_expand,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rcases Nat.eq_zero_or_pos y with rfl|u
  · simp [a]
  rw [← mul_sub,entry_charge p K u,mul_left_comm]

end CollatzConjecture.Ceiling.IntegerEntryTrace

namespace CollatzConjecture.Ceiling.IntegerEntryTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace
open MovingLanding (total total_norm entry entry_le entry_above immediate entryCell EntryLaw)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A product along a real first visit

At an odd source beta is 3x/(3x+1). The product stops just
before the first visit to y and is zero if there is no visit.
-/

noncomputable def pathWeight (x : ℕ) : ℕ → ℝ
  | 0 => 1
  | t+1 => factor x * pathWeight (T x) t

lemma path_range (x t : ℕ) : 0 < pathWeight x t ∧ pathWeight x t ≤ 1 := by
  induction t generalizing x with
  | zero => simp [pathWeight]
  | succ t ih =>
    rw [pathWeight]
    exact ⟨mul_pos (factor_pos _) (ih _).1,
      (mul_le_of_le_one_left (ih _).1.le (factor_le _)).trans (ih _).2⟩

noncomputable def firstWeight (y x : ℕ) :=
  if h : Arrive y x then pathWeight x (Nat.find h) else 0

lemma first_range (y x : ℕ) : 0 ≤ firstWeight y x ∧ firstWeight y x ≤ 1 := by
  unfold firstWeight
  split
  · exact ⟨(path_range ..).1.le,(path_range ..).2⟩
  norm_num

lemma at_anchor (y : ℕ) : firstWeight y y = 1 := by
  have t := arrive_zero y
  have z : Nat.find t = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' t rfl)
  rw [firstWeight,dite_eq_left t,z,pathWeight]

lemma first_at_zero (p : 0 < y) : firstWeight y 0 = 0 := by
  have g : ¬Arrive y 0 := by
    rintro ⟨t,h⟩
    have e : T^[t] 0 = 0 := Function.iterate_fixed (show T 0=0 from rfl) t
    omega
  rw [firstWeight,dite_eq_right g]

lemma next_time (q : x ≠ y) (u : Arrive y x) (v : Arrive y (T x)) :
    Nat.find u = Nat.find v + 1 := by
  apply le_antisymm (Nat.find_min' u (by rw [Function.iterate_succ_apply];exact Nat.find_spec v))
  have p := Nat.find_spec u
  cases t : Nat.find u with
  | zero =>
    rw [t] at p
    exact (q p).elim
  | succ i =>
    rw [t,Function.iterate_succ_apply] at p
    exact Nat.succ_le_succ (Nat.find_min' v p)

theorem hit_weight_step (q : x ≠ y) :
    firstWeight y x = factor x * firstWeight y (T x) := by
  by_cases a : Arrive y x
  · have u := (arrive_step q).mpr a
    rw [firstWeight,firstWeight,dite_eq_left a,dite_eq_left u,next_time q a u,pathWeight]
  have u := mt (arrive_step q).mp a
  rw [firstWeight,firstWeight,dite_eq_right a,dite_eq_right u,mul_zero]

lemma step_lower (y x : ℕ) :
    factor x * firstWeight y (T x) ≤ firstWeight y x := by
  by_cases g : x=y
  · subst x
    rw [at_anchor]
    exact (mul_le_of_le_one_left (first_range ..).1 (factor_le _)).trans (first_range ..).2
  exact (hit_weight_step g).ge

lemma high_lower (u : y ≤ K) (x : ℕ) :
    firstWeight y x ≤ firstWeight y (entry K x) := by
  by_cases g : ∃ t, T^[t] x ≤ K
  · have r (t : ℕ) (l : t ≤ Nat.find g) :
        firstWeight y x ≤ firstWeight y (T^[t] x) := by
      induction t with
      | zero => exact le_rfl
      | succ t ih =>
        have a : T^[t] x ≠ y := fun e => Nat.find_min g l (e.le.trans u)
        refine (ih (by omega)).trans ?_
        rw [hit_weight_step a,Function.iterate_succ_apply']
        exact mul_le_of_le_one_left (first_range ..).1 (factor_le _)
    rw [entry,dite_eq_left g]
    exact r _ le_rfl
  have a : ¬Arrive y x := by
    rintro ⟨i,e⟩
    exact g ⟨i,e.le.trans u⟩
  rw [firstWeight,dite_eq_right a]
  exact (first_range ..).1

end CollatzConjecture.Ceiling.IntegerEntryTrace

namespace CollatzConjecture.Ceiling.IntegerEntryTrace
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace
open MovingLanding (total total_norm entry entry_le entry_above immediate entryCell EntryLaw)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A lower estimate for a single integer trace

The first product on the entry label has forgotten any discounts
before reaching that label.  Its overestimate costs at most the
entire loss above the cutoff, a summable tail independent of y.
-/

variable {π : ℕ → ℕ → ℝ}

noncomputable def highLoss (K : ℕ) :=
  (∑' x, traceCost x) - ∑ x ∈ range (K+1), traceCost x

lemma highLoss_limit : Tendsto highLoss atTop (𝓝 0) := by
  have t := (trace_cost_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_sub
    (∑' x, traceCost x)
  rw [sub_self] at t
  exact t

lemma trace_part (y K : ℕ) :
    sampleTrace K (firstWeight y) ≤ highLoss K +
      ∑ x ∈ range (K+1), firstWeight y (entry K (T x))*traceCost x := by
  let f (x : ℕ) := firstWeight y (entry K (T x))*traceCost x
  have h (x : ℕ) : 0 ≤ f x := mul_nonneg (first_range ..).1 (cost_nonneg _)
  have g (x : ℕ) : f x ≤ traceCost x :=
    mul_le_of_le_one_left (cost_nonneg _) (first_range ..).2
  have a := Summable.of_nonneg_of_le h g trace_cost_sum
  have d := (trace_cost_sum.sub a).sum_le_tsum (range (K+1)) (fun x _ => sub_nonneg.mpr (g x))
  rw [sum_sub_distrib,trace_cost_sum.tsum_sub a] at d
  change (∑' x, f x) ≤ highLoss K + ∑ x ∈ range (K+1), f x
  unfold highLoss
  linarith

lemma one_hit (t : y ≤ K) (l : x ≤ K) :
    firstWeight y (entry K (T x))*traceCost x - traceEdge K (firstWeight y) x ≤
      flag (x=y)*rootValue y := by
  rw [traceEdge,immediate l,cost_eq,paid]
  by_cases q : x = y
  · subst x
    rw [at_anchor,flag_yes rfl,one_mul]
    linarith only [mul_nonneg (mul_nonneg (first_range y (entry K (T y))).1
      (factor_pos y).le) (root_nonneg y)]
  rw [flag_no q,zero_mul,hit_weight_step q]
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (high_lower t (T x)) (factor_pos x).le) (root_nonneg x)]

theorem entry_hit_lower (p : EntryLaw π) (o : 0 < y) (t : y ≤ K) :
    scale * (∑ z ∈ range (K+1), firstWeight y z * π K z) ≤ rootValue y + highLoss K := by
  have z : (∑ x ∈ range (K+1), flag (x=y)*rootValue y) = rootValue y := by
    rw [sum_eq_single_of_mem y (mem_range.mpr (Nat.lt_succ_of_le t)),flag_yes rfl,one_mul]
    exact fun _ _ g => by rw [flag_no g,zero_mul]
  have e := sum_le_sum (s:=range (K+1)) fun _ h => one_hit t (Nat.le_of_lt_succ (mem_range.mp h))
  rw [sum_sub_distrib,z] at e
  rw [entry_read p K (first_at_zero o)]
  linarith only [trace_part y K,e]

end CollatzConjecture.Ceiling.IntegerEntryTrace
