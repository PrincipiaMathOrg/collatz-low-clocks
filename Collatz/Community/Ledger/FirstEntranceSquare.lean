import Collatz.Community.Ledger.UniformPassagePower
import Collatz.Community.Ledger.RayAccounting
import Collatz.Community.Ledger.SquareRootClock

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
# First entrance by a deadline, with a square bound on the landing counts

For Anton Shakov n-4f04f92c49 and the original octave in n-a9bd8a5d1a.
Use Eric Hou's first-record estimate (n-470c81cb72, PassageCount),
the project trit law of jtsonis, the lower estimate of Mazur as used
in UniformPassagePower (n-ce97bb2e24), and the integer recurrence.

H is any positive threshold with 2^(h-1) <= H <= 2^h, h >= 151.
The first entrance is STRICTLY below H. All steps are shortcuts.
Use any n with 175*n+1 <= h.

* local_sample. For any event P respecting the step at x >= H, let b
  count its marked integers y with H <= 2*y and y < H. Uniformly
  over ALL samples of positive integers through N, the fraction with
  2*x >= H and P x is O(2^(2*n)*b/H + 2^(-5*n)). Take a marked
  first entrance, a missing entrance, or any invariant event. There
  is no dependence on the length or height of the path above H.

* first_entrance_square. Take ANY subset of [N,2*N), H <= 2*N, all
  reaching below H by date t. Let w_y count these original inputs
  whose first entrance is y. Then

    H * sum w_y^2 <= C * N^2 * (1 + (t+1)^2 * 2^(-5*n)).

  In particular this is O(N^2/H) for the sum whenever
  t+1 <= O(H^(1/70)). The result is for the original interval
  denominator N, not the smaller N/sqrt(k) from the selected rows.
  The signed score estimate and both open steps remain open.

* first_entrance_selected. If additionally i <= n and the sample
  size is at most N * 2^(-5*i), replace 1 in the parentheses
  by 2^(-3*i). The scale is sharp for ColumnPrice by itself
  (sample_sharp, an abstract array without a trajectory claim).

Proof. Unroll the recursion for h_(j+1) until j odd steps have
been taken, keeping one trit. Use a different sampling window for
each j in [m,2m), with left endpoint 2^(h+14m)*3^j. At each date
s <= 14m the preimage count is through 2^(h+14m+s+1), independent
of j. For each preimage only its actual odd count can be j.
Thus averaging over j removes the cost of summing over s. A
short record calculation suffices in these windows. Apply the
community trit estimate with m=2^n, then half_maximal. The
large-column bound thick_sum and the record width give the square.
-/

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Sums indexed by *actual* elapsed time and odd count

We trace the recursion back to its last trit. Each row has a fixed
common cutoff M on the initial odd unit. It may be enlarged freely.
-/

def Travels (t j y x : ℕ) := T^[t] x = y ∧ odds t x = j

noncomputable def piece (t j y x : ℕ) : ℝ :=
  if Travels t j y x then 2*((3:ℝ)^j/2^t) else 0

noncomputable def traceRow (M t j y : ℕ) := ∑ x ∈ active M, piece t j y x

lemma piece_nonneg (t j y x : ℕ) : 0 ≤ piece t j y x := by
  unfold piece
  split <;> positivity

lemma trace_nonneg (M t j y : ℕ) : 0 ≤ traceRow M t j y :=
  sum_nonneg fun _ _ => piece_nonneg ..

lemma travel_last (t j y x : ℕ) :
    Travels (t+1) (j+1) y x ↔
      Travels t (j+1) (2*y) x ∨ y%3=2 ∧ Travels t j (inputAt y) x := by
  unfold Travels
  rw [Function.iterate_succ_apply',to_gate,odds]
  change ((T^[t] x = 2*y ∨ y%3=2 ∧ T^[t] x=(2*y-1)/3) ∧
    odds t x + T^[t] x%2 = j+1) ↔ _
  unfold inputAt
  omega

lemma piece_last (t j y x : ℕ) :
    piece (t+1) (j+1) y x =
    1/2*piece t (j+1) (2*y) x + if y%3=2 then 3/2*piece t j (inputAt y) x else 0 := by
  unfold piece
  rw [travel_last]
  by_cases a : Travels t (j+1) (2*y) x
  · have g : ¬ Travels t j (inputAt y) x := fun b =>
      Nat.succ_ne_self j (a.2.symm.trans b.2)
    simp only [a,g,true_or,ite_true,ite_false,mul_zero,ite_self,add_zero]
    rw [pow_succ (2:ℝ) t]
    ring
  by_cases r : y%3=2
  · rw [ite_eq_right a,ite_eq_left r]
    by_cases v : Travels t j (inputAt y) x
    · rw [ite_eq_left (Or.inr ⟨r,v⟩),ite_eq_left v,pow_succ,pow_succ]
      ring
    simp [a,v]
  simp [a,r]

lemma trace_last (M t j y : ℕ) :
    traceRow M (t+1) (j+1) y =
    1/2*traceRow M t (j+1) (2*y) +
      if y%3=2 then 3/2*traceRow M t j (inputAt y) else 0 := by
  simp only [traceRow,piece_last,sum_add_distrib,← mul_sum]
  by_cases g : y%3=2 <;> simp only [g,ite_true,ite_false,sum_const_zero,← mul_sum]

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

noncomputable def throughTime (M t j y : ℕ) :=
  ∑ s ∈ range (t+1), traceRow M s j y

noncomputable def rem (t j : ℕ) := 2 * (6:ℝ)^j * (3/4:ℝ)^t

lemma rem_nonneg (t j : ℕ) : 0 ≤ rem t j := by unfold rem;positivity

lemma rem_step (t j : ℕ) : rem (t+1) (j+1) = 1/2*rem t (j+1) + 3/2*rem t j := by
  simp only [rem,pow_succ]
  ring

lemma rem_small (j : ℕ) : rem (7*j) j ≤ 2 := by
  have p := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 6*(3/4:ℝ)^7)
    (by norm_num : (6:ℝ)*(3/4:ℝ)^7 ≤ 1) (n:=j)
  rw [rem,pow_mul,mul_assoc,← mul_pow]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ) ≤ 2)

lemma start_trace (o : Odd y) (l : y ≤ M) :
    h 1 y ≤ throughTime M t 0 y := by
  by_cases a : 3 ∣ y
  · rw [show h 1 y = 0 from h_three 0 _ a]
    exact sum_nonneg (fun _ _ => trace_nonneg ..)
  have f : y ∈ active M := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le l),Nat.odd_iff.mp o,a⟩
  have s : piece 0 0 y y = 2 := by simp [piece,Travels,odds]
  have z : h 1 y ≤ piece 0 0 y y := by simpa [s] using RayAccounting.peak 1 y
  exact z.trans ((single_le_sum (f:=piece 0 0 y) (fun _ _ => piece_nonneg ..) f).trans
    (single_le_sum (f:=fun i => traceRow M i 0 y) (fun _ _ => trace_nonneg ..)
      (mem_range.mpr (by omega : 0 < t+1))))

lemma through_step (M t j y : ℕ) :
    1/2*throughTime M t (j+1) (2*y) +
      (if y%3=2 then 3/2*throughTime M t j (inputAt y) else 0)
    ≤ throughTime M (t+1) (j+1) y := by
  have l := sum_range_succ' (fun s => traceRow M s (j+1) y) (t+1)
  unfold throughTime
  rw [l]
  refine le_add_of_le_of_nonneg ?_ (trace_nonneg ..)
  by_cases c : y%3=2 <;> simp only [trace_last,c,ite_true,ite_false,sum_add_distrib,
    ← mul_sum,sum_const_zero] <;> exact le_rfl

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-- Pointwise estimate before optimizing the time. The count used in
traceRow stops one trit early. Except at that last step the integer
target can have either parity. -/
theorem h_by_time (t j y : ℕ) (o : j = 0 → Odd y)
    (l : 2^t*y ≤ M) :
    h (j+1) y ≤ throughTime M t j y + rem t j := by
  induction t generalizing j y with
  | zero =>
    have g : h (j+1) y ≤ rem 0 j := by
      refine (RayAccounting.peak _ _).trans ?_
      rw [rem,pow_zero,mul_one,pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
        (by norm_num : (2:ℝ) ≤ 6) j) (by norm_num)
    exact le_add_of_nonneg_of_le (sum_nonneg fun _ _ => trace_nonneg ..) g
  | succ t ih =>
    cases j with
    | zero =>
      have q := (Nat.le_mul_of_pos_left y (by positivity : 0 < (2:ℕ)^(t+1))).trans l
      exact le_add_of_le_of_nonneg (start_trace (o rfl) q) (rem_nonneg ..)
    | succ j =>
      rw [pow_succ,mul_assoc] at l
      have a := ih (j+1) (2*y) (fun h => by omega) l
      have v := through_step M t j y
      rw [trit_step,rem_step]
      by_cases c : y%3=2
      · have r := (input_relation c).2
        have z : inputAt y ≤ 2*y := by unfold inputAt;omega
        have b := ih j (inputAt y) (fun _ => r) ((Nat.mul_le_mul_left _ z).trans l)
        rw [ite_eq_left c] at v ⊢
        linarith
      rw [ite_eq_right c] at v ⊢
      linarith [rem_nonneg t j]

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

/-- The ceiling H can be at either end of the displayed dyadic interval.
The passage is strictly below H, including an entrance at date zero. -/
structure ScaledRule (h H : ℕ) (P : ℕ → Prop) : Prop where
  lower : 2^(h-1) ≤ H
  upper : H ≤ 2^h
  step : AboveRule H P

lemma ScaledRule.pos (a : ScaledRule h H P) : 0 < H :=
  lt_of_lt_of_le (by positivity) a.lower

lemma ScaledRule.high (a : ScaledRule h H P) : AboveRule (2^h) P :=
  fun x q => a.step x (a.upper.trans q)

noncomputable def lowerBill (h H : ℕ) (P : ℕ → Prop) : ℝ :=
  2*((lowerMarks H P).card:ℝ)/H + 310/2^(6*((h-1)/150))

lemma lowerBill_nn (h H : ℕ) (P : ℕ → Prop) : 0 ≤ lowerBill h H P := by
  unfold lowerBill
  positivity

lemma scaled_lower_fee (a : ScaledRule h H P) :
    targetFee (lowerMarks H P) ≤ 2*((lowerMarks H P).card:ℝ)/H := by
  have e : lowerTargets H (lowerMarks H P) = lowerMarks H P :=
    filter_true_of_mem (fun y p => (mem_filter.mp p).2.1)
  have f := lower_price _ a.pos (lowerMarks H P)
  rwa [e] at f

lemma ScaledRule.record (a : ScaledRule h H P) (u : 2^h ≤ x) (q : P x)
    (w : ∃ t ≤ L, T^[t] x < 2^(h-1)) :
    ∃ t ≤ L, ∃ y ∈ lowerMarks H P, RecordAt t x y := by
  obtain ⟨i,p,e⟩ := w
  have g : H ≤ x := a.upper.trans u
  obtain ⟨t,c,y,o,_⟩ := drops_first g ⟨i,p,e.trans_le a.lower⟩
  exact ⟨t,c,y,mem_filter.mpr ⟨mem_range.mpr o.2.1,o.half g,
    (PassageCount.DropsBelow.label a.step o).mpr q⟩,o.record⟩

theorem scaled_marks (r : 151 ≤ h) (g : 2^h ≤ N) (v : 2*N ≤ 2^L)
    (a : ScaledRule h H P) :
    ((upperMarks N P).card:ℝ) ≤ 6*(150*L+1)^2*N*lowerBill h H P := by
  let A := lowerMarks H P ∪ slowBand (h-1) L
  have b : ∀ y ∈ A, 0 < y := by
    intro y q
    rcases mem_union.mp q with e|e
    · have l : H ≤ 2*y := (mem_filter.mp e).2.1
      have := a.pos
      omega
    exact slow_positive e
  have p : ∀ x ∈ upperMarks N P, ∃ t ≤ 150*L, ∃ y ∈ A, RecordAt t x y := by
    intro x e
    obtain ⟨f,w⟩ := mem_filter.mp e
    obtain ⟨i,j⟩ := mem_Ico.mp f
    have q := g.trans i
    obtain ⟨t,c,y,d|⟨d,z⟩⟩ := short_or_slow (by omega : 150 ≤ h-1)
      (a.lower.trans (a.upper.trans q)) (j.trans_le v)
    · obtain ⟨u,l,z,k,b⟩ := a.record q w (L:=150*L) ⟨t,c,by rw [d.1];exact d.2.1⟩
      exact ⟨u,l,z,mem_union_left _ k,b⟩
    exact ⟨t,c,y,mem_union_right _ z,d⟩
  have f := records_charge (filter_subset ..) b p
  push_cast at f
  exact f.trans (mul_le_mul_of_nonneg_left ((target_union _ _).trans
    (add_le_add (scaled_lower_fee a) (slow_total _ _))) (by positivity))

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

/-!
## A short passage when the source is nearby

For only a small number of extra bits there is no need to pay
for the entire clock starting at the original bit length.
-/

theorem direct_marks (a : ScaledRule h H P) (r : 7 ≤ h-1)
    (l : h ≤ j) (g : j+1 ≤ (h-1)+n) (d : 150*n ≤ j) :
    ((upperMarks (2^j) P).card:ℝ) ≤
      6*(150*n+1)^2*2^j*(2*((lowerMarks H P).card:ℝ)/H) +
      (2:ℝ)^j*(2/2^(6*n)) := by
  let A := upperMarks (2^j) P
  let B := lowerMarks H P
  let good := fun x => shortcutOddCount (150*n) x ≤ 93*n
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) l
  have hi := a.pos
  have b : ∀ y ∈ B, 0 < y := by
    intro y e
    have q : H ≤ 2*y := (mem_filter.mp e).2.1
    omega
  have z : ∀ x ∈ A.filter good, ∃ t ≤ 150*n, ∃ y ∈ B, RecordAt t x y := by
    intro x e
    obtain ⟨f,w⟩ := mem_filter.mp e
    obtain ⟨v,q⟩ := mem_filter.mp f
    obtain ⟨i,u⟩ := mem_Ico.mp v
    rw [← pow_succ'] at u
    exact a.record (p.trans i) q (good_crossing u g r w)
  have u := records_charge ((filter_subset good A).trans (filter_subset ..)) b z
  have v := scaled_lower_fee a
  have e : (2:ℕ)^(150*n)*2^(j+1-150*n) = 2^(j+1) := by
    rw [← pow_add,show 150*n+(j+1-150*n)=j+1 by omega]
  have f : (A.filter fun x => ¬ good x) ⊆ range (2^(150*n)*2^(j+1-150*n)) := by
    rw [e,pow_succ']
    exact fun _ q => mem_range.mpr (mem_Ico.mp (mem_filter.mp (mem_filter.mp q).1).1).2
  have t := rare_150 f (fun _ q => Nat.lt_of_not_ge (mem_filter.mp q).2)
  have w : (2:ℝ)^(150*n)*↑((2:ℕ)^(j+1-150*n)) = 2^(j+1) := by exact_mod_cast e
  rw [w,pow_succ] at t
  change (A.card:ℝ) ≤ _
  rw [← card_filter_add_card_filter_not (s:=A) good,Nat.cast_add]
  push_cast at u
  refine add_le_add (u.trans (mul_le_mul_of_nonneg_left v (by positivity))) ?_
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact t

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

noncomputable def localCharge (h H m : ℕ) (P : ℕ → Prop) :=
  lowerBill h H P + 2/2^(96*m)

noncomputable def localRate (h H m : ℕ) (P : ℕ → Prop) :=
  6*(400000*m:ℝ)^2*localCharge h H m P

lemma localCharge_nn (h H m : ℕ) (P : ℕ → Prop) : 0 ≤ localCharge h H m P :=
  add_nonneg (lowerBill_nn h H P) (by positivity)

lemma localRate_nn (h H m : ℕ) (P : ℕ → Prop) : 0 ≤ localRate h H m P :=
  mul_nonneg (by positivity) (localCharge_nn ..)

lemma local_octave (a : ScaledRule h H P) (r : 151 ≤ h) (p : 1 ≤ m)
    (l : h ≤ j) (g : j+1 ≤ h+15*m) :
    ((upperMarks (2^j) P).card:ℝ) ≤ (2:ℝ)^j*localRate h H m P := by
  have v : (1:ℝ) ≤ m := by exact_mod_cast p
  have f : (1:ℝ) ≤ 6*(400000*m:ℝ)^2 := by nlinarith
  unfold localRate localCharge
  rw [← mul_assoc,mul_comm ((2:ℝ)^j)]
  rcases le_total (150*(16*m)) j with e|e
  · have u := direct_marks a (by omega) l (by omega : j+1 ≤ h-1+16*m) e
    rw [show 6*(16*m)=96*m by omega] at u
    push_cast at u
    rw [mul_add]
    refine u.trans (add_le_add ?_ ?_)
    · refine mul_le_mul ?_ (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
      gcongr
      linarith
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) f
  have q : 150*(j+1:ℝ)+1 ≤ 400000*m := by
    have z : (j:ℝ) ≤ 150*(16*m:ℝ) := by exact_mod_cast e
    linarith
  have u := scaled_marks r (Nat.pow_le_pow_right (by decide : 0 < 2) l)
    (L:=j+1) (by rw [pow_succ']) a
  push_cast at u
  refine u.trans (mul_le_mul ?_ (le_add_of_nonneg_right (by positivity)) (lowerBill_nn ..)
    (by positivity))
  gcongr

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

noncomputable def localRows (h j : ℕ) (P : ℕ → Prop) :=
  (Ico (2^h) (2^j)).filter P

theorem local_initial (a : ScaledRule h H P) (r : 151 ≤ h) (p : 1 ≤ m)
    (l : h ≤ j) (g : j ≤ h+15*m) :
    ((localRows h j P).card:ℝ) ≤ (2:ℝ)^j*localRate h H m P := by
  induction j,l using Nat.le_induction with
  | base =>
    simpa [localRows] using mul_nonneg (by positivity : 0 ≤ (2:ℝ)^h) (localRate_nn h H m P)
  | succ j l ih =>
    have t : localRows h (j+1) P ⊆ localRows h j P ∪ upperMarks (2^j) P := by
      intro x f
      obtain ⟨e,w⟩ := mem_filter.mp f
      obtain ⟨i,u⟩ := mem_Ico.mp e
      rw [pow_succ'] at u
      rcases lt_or_ge x (2^j) with k|k
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨i,k⟩,w⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨k,u⟩,w⟩)
    have z := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card t).trans (card_union_le ..))
    rw [Nat.cast_add] at z
    refine z.trans ((add_le_add (ih (by omega)) (local_octave a r p l g)).trans_eq ?_)
    rw [pow_succ']
    ring

/-- The window has both a binary factor (reserve against a short return)
and a ternary one (to cancel the column weight). -/
def localHeight (h m : ℕ) := 2^(h+7*m)*3^m

lemma local_width (h : ℕ) (p : 1 ≤ m) :
    2*localHeight h m ≤ 2^(h+10*m) := by
  have g : (3:ℕ)^m ≤ 2^(2*m) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ g)).trans ?_
  rw [← pow_add,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

/-!
## Unrolling to one trit on a high interval

Every predecessor charged in this calculation already has the desired
label, including when the label is a first-entrance event.
-/

lemma late_ancestor (a : AboveRule H P) (u : 2^t*H ≤ T^[t] x)
    (w : P (T^[t] x)) : H ≤ x ∧ P x := by
  induction t with
  | zero => simpa using And.intro u w
  | succ t ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc] at u
    rw [Function.iterate_succ_apply'] at w
    have q := Nat.le_of_mul_le_mul_left (u.trans (T_double _)) (by decide : 0 < 2)
    exact ih q ((a _ ((Nat.le_mul_of_pos_left H (by positivity)).trans q)).mp w)

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

lemma window_compare {W : ℕ} (p : 1 ≤ m) (c : DepthBound C) (v : 3^m ≤ W)
    (u : S ⊆ Ico W (2*W)) :
    ∑ x ∈ S, TaoDensity.H x ≤
      (∑ x ∈ S, TaoDensity.h m x)/W + 39*C/(m:ℝ)^6 := by
  let j := Nat.log 3 W
  have q : 0 < W := lt_of_lt_of_le (by positivity) v
  have t : 3^j ≤ W := Nat.pow_log_le_self _ (by omega)
  have f : W < 3^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have g : 2*W ≤ 3^(j+3) := by
    rw [show j+3=j+1+2 by omega,pow_add _ (j+1)]
    omega
  have b : m ≤ j := Nat.le_log_of_pow_le (by decide) v
  have l := window_oscillation c (by omega : 1 ≤ m) b (S:=S) (fun x e =>
    ⟨t.trans (mem_Ico.mp (u e)).1,(mem_Ico.mp (u e)).2.trans_le g⟩)
  have w : ∑ x ∈ S, TaoDensity.H x ≤
      ∑ x ∈ S, (TaoDensity.h m x + |TaoDensity.h (kk x) x - TaoDensity.h m x|)/W := by
    refine sum_le_sum fun x e => ?_
    have a : (W:ℝ) ≤ x := by exact_mod_cast (mem_Ico.mp (u e)).1
    exact (div_le_div_of_nonneg_left (h_nonneg _ _) (by positivity) a).trans
      (div_le_div_of_nonneg_right (by linarith only [le_abs_self (TaoDensity.h (kk x) x - TaoDensity.h m x)]) (by positivity))
  rw [← sum_div,sum_add_distrib,add_div] at w
  have z' := c.1
  refine w.trans (add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr ?_))
  rw [mul_comm _ (W:ℝ)]
  exact l.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast t) (by positivity))

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

lemma history_height (q : 1 ≤ h) (m : ℕ) :
    2*3^(5*m) ≤ localHeight h m := by
  unfold localHeight
  rw [show 5*m=4*m+m by omega,pow_add _ (4*m),← mul_assoc,pow_add _ h]
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ ?_)
  · exact Nat.le_self_pow (by omega) _
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

noncomputable def targetFraction (H : ℕ) (P : ℕ → Prop) : ℝ :=
  ((lowerMarks H P).card:ℝ)/H

lemma targetFraction_nn (H : ℕ) (P : ℕ → Prop) : 0 ≤ targetFraction H P := by
  unfold targetFraction;positivity

lemma local_rest (c : DepthBound C) (n : ℕ) :
    (39*C/((2:ℝ)^n+1)^6 + boundaryError C (5*2^n))*2^(5*n) ≤ 41*C+2 := by
  have t : n < (2:ℕ)^n := Nat.lt_pow_self (by decide)
  have e := boundary_scale (C:=C) ⟨c.1,fun k p => c.2 k _ p (Nat.le_succ _)⟩ (n:=n) (L:=5*2^n) (by omega) (by omega)
  have v := c.1
  have q : 39*C/((2:ℝ)^n+1)^6 * 2^(5*n) ≤ 39*C := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm 5 n,pow_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) 5).trans
      (pow_le_pow_right₀ (by linarith [show 0 ≤ (2:ℝ)^n by positivity]) (by decide))
  linarith only [q,e]

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

/-!
## Change the window with the number of unrolled trits

At fixed time and input the odd count is unique. Arranging the left
endpoint as Z · 3^j makes the charge independent of j, including its
source cutoff. This removes one factor of the depth.
-/

def bandHeight (h m j : ℕ) := 2^(h+7*m)*3^j

lemma band_between (h : ℕ) (u : j ≤ m) :
    2^h ≤ bandHeight h m j ∧ bandHeight h m j ≤ localHeight h m := by
  exact ⟨(Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : h ≤ h+7*m)).trans
    (Nat.le_mul_of_pos_right _ (by positivity)),
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) u)⟩

lemma band_label (a : ScaledRule h H P) (l : t ≤ 7*m)
    (q : y ∈ upperMarks (bandHeight h m j) P) (v : Travels t j y x) :
    x ∈ localRows h (h+7*m+t+1) P := by
  obtain ⟨e,w⟩ := mem_filter.mp q
  obtain ⟨i,u⟩ := mem_Ico.mp e
  have z : 2^t*2^h ≤ T^[t] x := by
    rw [v.1,← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega : t+h ≤ h+7*m)).trans
      ((Nat.le_mul_of_pos_right _ (by positivity : 0 < (3:ℕ)^j)).trans i)
  have f := late_ancestor a.high z (by rwa [v.1])
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨f.1,?_⟩,f.2⟩
  have r : 3^odds t x * x ≤ 2^t * T^[t] x := by
    rw [odds_count,← shortcutSlope_eq_three_pow]
    exact shortcutSlope_mul_le_shortcutIterate _ _
  rw [v.1,v.2] at r
  apply Nat.lt_of_mul_lt_mul_left _ (a:=3^j)
  refine (r.trans_lt (Nat.mul_lt_mul_of_pos_left u (by positivity : 0 < (2:ℕ)^t))).trans_eq ?_
  unfold bandHeight
  rw [pow_succ,pow_add _ (h+7*m)]
  ring

lemma band_local (a : ScaledRule h H P) (r : 151 ≤ h) (p : 1 ≤ m) (q : j ≤ m) :
    ((upperMarks (bandHeight h m j) P).card:ℝ) ≤
      4*bandHeight h m j*localRate h H m P := by
  let W := bandHeight h m j
  let k := Nat.log 2 (2*W)
  have f : 0 < W := by unfold W bandHeight;positivity
  have e : 2^h ≤ W := (band_between h q).1
  have g : h ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have u : 2^k ≤ 2*W := Nat.pow_log_le_self _ (by omega)
  have b : k ≤ h+10*m := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (u.trans ((Nat.mul_le_mul_left 2 (band_between h q).2).trans (local_width _ p)))
  have t : 2*W < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have s : upperMarks W P ⊆ localRows h (k+1) P := by
    intro x v
    obtain ⟨l,d⟩ := mem_filter.mp v
    obtain ⟨w,o⟩ := mem_Ico.mp l
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨e.trans w,o.trans t⟩,d⟩
  have z : (2:ℝ)^(k+1) ≤ 4*W := by
    exact_mod_cast (show 2^(k+1) ≤ 4*W by rw [pow_succ];omega)
  exact ((Nat.cast_le.mpr (card_le_card s)).trans (local_initial a r p (by omega)
    (by omega))).trans (mul_le_mul_of_nonneg_right z (localRate_nn ..))

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

noncomputable def bandStep (h m t x : ℕ) (P : ℕ → Prop) (j : ℕ) :=
  ∑ y ∈ upperMarks (bandHeight h m j) P, piece t j y x/(bandHeight h m j:ℝ)

lemma band_zero (e : odds t x ≠ j) :
    bandStep h m t x P j = 0 := by
  refine sum_eq_zero fun y _ => ?_
  rw [piece,ite_eq_right (fun v => e v.2),zero_div]

lemma band_one (a : ScaledRule h H P) (l : t ≤ 7*m) (x j : ℕ) :
    bandStep h m t x P j ≤
      if x ∈ localRows h (h+7*m+t+1) P then 2/(2:ℝ)^(h+7*m+t) else 0 := by
  let S := upperMarks (bandHeight h m j) P
  by_cases v : ∃ y ∈ S, Travels t j y x
  · obtain ⟨y,q,u⟩ := v
    unfold bandStep
    rw [sum_eq_single_of_mem y q,ite_eq_left (band_label a l q u),piece,ite_eq_left u]
    · unfold bandHeight
      apply le_of_eq
      push_cast
      rw [pow_add _ (h+7*m)]
      field_simp
    intro z _ k
    rw [piece,ite_eq_right (fun v => k (v.1.symm.trans u.1)),zero_div]
  have z : bandStep h m t x P j = 0 := by
    refine sum_eq_zero fun y q => ?_
    rw [piece,ite_eq_right (fun u => v ⟨y,q,u⟩),zero_div]
  rw [z]
  split <;> positivity

lemma band_one_sum (a : ScaledRule h H P) (l : t ≤ 7*m) (x : ℕ) (S : Finset ℕ) :
    ∑ j ∈ S, bandStep h m t x P j ≤
      if x ∈ localRows h (h+7*m+t+1) P then 2/(2:ℝ)^(h+7*m+t) else 0 := by
  by_cases e : odds t x ∈ S
  · rw [sum_eq_single_of_mem _ e (fun j _ q => band_zero (Ne.symm q))]
    exact band_one a l _ _
  rw [sum_eq_zero (fun j q => band_zero (fun z => e (z.symm ▸ q)))]
  split <;> positivity

theorem band_time (a : ScaledRule h H P) (r : 151 ≤ h) (p : 1 ≤ m)
    (l : t ≤ 7*m) (M : ℕ) (S : Finset ℕ) :
    ∑ j ∈ S, ∑ y ∈ upperMarks (bandHeight h m j) P,
      traceRow M t j y/(bandHeight h m j:ℝ) ≤ 4*localRate h H m P := by
  let A := localRows h (h+7*m+t+1) P
  have v (j) : (∑ y ∈ upperMarks (bandHeight h m j) P,
        traceRow M t j y/(bandHeight h m j:ℝ)) =
      ∑ x ∈ active M, bandStep h m t x P j := by
    simp only [traceRow,sum_div]
    exact sum_comm
  simp_rw [v]
  rw [sum_comm]
  refine (sum_le_sum (fun x (_ : x ∈ active M) => band_one_sum a l x S)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have f : (active M).filter (· ∈ A) ⊆ A := fun _ q => (mem_filter.mp q).2
  have e := (Nat.cast_le.mpr (card_le_card f)).trans (local_initial a r p (by omega) (by omega))
  refine (mul_le_mul_of_nonneg_right e (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp
  ring

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

noncomputable def bandTimeSum (h m M : ℕ) (P : ℕ → Prop) (j : ℕ) :=
  ∑ y ∈ upperMarks (bandHeight h m j) P,
    throughTime M (7*m) j y/(bandHeight h m j:ℝ)

theorem band_average (a : ScaledRule h H P) (r : 151 ≤ h) (p : 1 ≤ m)
    (M : ℕ) (S : Finset ℕ) :
    ∑ j ∈ S, bandTimeSum h m M P j ≤ ((7*m:ℝ)+1)*(4*localRate h H m P) := by
  have v (j) : bandTimeSum h m M P j =
      ∑ t ∈ range (7*m+1), ∑ y ∈ upperMarks (bandHeight h m j) P,
        traceRow M t j y/(bandHeight h m j:ℝ) := by
    unfold bandTimeSum throughTime
    simp_rw [sum_div]
    exact sum_comm
  simp_rw [v]
  rw [sum_comm]
  refine (sum_le_sum (fun t l => band_time a r p (Nat.le_of_lt_succ (mem_range.mp l)) M S)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  rfl

theorem band_depth (a : ScaledRule h H P) (r : 151 ≤ h) (p : 1 ≤ m) (M : ℕ) :
    ∃ j, m ≤ j ∧ j ≤ 2*m ∧ bandTimeSum h (2*m) M P j ≤ 60*localRate h H (2*m) P := by
  let S := Ico m (2*m)
  have f : S.card = m := by rw [show S=Ico m (2*m) from rfl,Nat.card_Ico];omega
  have v : S.Nonempty := card_pos.mp (by omega)
  by_contra! e
  have q : ∑ _j ∈ S, 60*localRate h H (2*m) P < ∑ j ∈ S, bandTimeSum h (2*m) M P j :=
    sum_lt_sum_of_nonempty v fun j l => e _ (mem_Ico.mp l).1 (mem_Ico.mp l).2.le
  rw [sum_const,f,nsmul_eq_mul] at q
  have w := q.trans_le (band_average a r (by omega : 1 ≤ 2*m) M S)
  have g : (1:ℝ) ≤ m := by exact_mod_cast p
  push_cast at w
  linarith only [w,mul_le_mul_of_nonneg_right g (localRate_nn h H (2*m) P)]

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

lemma rem_higher (u : j ≤ m) : rem (7*m) j ≤ 2 := by
  refine le_trans ?_ (rem_small j)
  rw [rem,rem]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (by omega)) (by positivity)

lemma band_compare_depth (a : ScaledRule h H P) (r : 151 ≤ h) (p : 1 ≤ j) (q : j ≤ m)
    (v : 2^(7*m)*(2*localHeight h m) ≤ M) :
    (∑ y ∈ upperMarks (bandHeight h m j) P, TaoDensity.h (j+1) y)/(bandHeight h m j:ℝ) ≤
      bandTimeSum h m M P j + 8*localRate h H m P := by
  let W := bandHeight h m j
  let A := upperMarks W P
  have f : ∀ y ∈ A, TaoDensity.h (j+1) y ≤ throughTime M (7*m) j y + 2 := by
    intro y l
    have e : y ≤ 2*localHeight h m :=
      (mem_Ico.mp (mem_filter.mp l).1).2.le.trans (Nat.mul_le_mul_left _ (band_between h q).2)
    exact (h_by_time (7*m) j y (fun _ => by omega) ((Nat.mul_le_mul_left _ e).trans v)).trans
      (add_le_add le_rfl (rem_higher q))
  have g : 0 < W := by unfold W bandHeight;positivity
  refine (div_le_div_of_nonneg_right (sum_le_sum f) (by positivity : 0 ≤ (W:ℝ))).trans ?_
  rw [sum_add_distrib,add_div,sum_div,sum_const,nsmul_eq_mul]
  refine add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr ?_)
  exact (mul_le_mul_of_nonneg_right (band_local a r (by omega) q) (by norm_num :
    (0:ℝ) ≤ 2)).trans_eq (by unfold W;ring)

theorem band_window (a : ScaledRule h H P) (r : 151 ≤ h) (p : 1 ≤ m) :
    ∃ j, m ≤ j ∧ j ≤ 2*m ∧
      (∑ y ∈ upperMarks (bandHeight h (2*m) j) P, TaoDensity.h (j+1) y)/
        (bandHeight h (2*m) j:ℝ) ≤ 68*localRate h H (2*m) P := by
  obtain ⟨j,l,q,e⟩ := band_depth a r p (2^(7*(2*m))*(2*localHeight h (2*m)))
  refine ⟨j,l,q,(band_compare_depth a r (p.trans l) q le_rfl).trans ?_⟩
  linarith only [e]

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

lemma law_band_floor (p : 1 ≤ h) (e : m ≤ j) :
    2*3^(5*m) ≤ bandHeight h (2*m) j := by
  refine (history_height p m).trans ?_
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.pow_le_pow_right (by decide) e)

theorem band_density (a : ScaledRule h H P) (r : 151 ≤ h) (p : 1 ≤ m)
    (u : Tendsto (positiveStartsFraction P) atTop (𝓝 d)) (c : DepthBound C) :
    scale*d ≤ 68*localRate h H (2*m) P + 39*C/((m:ℝ)+1)^6 + boundaryError C (5*m) := by
  obtain ⟨j,l,q,e⟩ := band_window a r p
  have g := law_band_floor (by omega : 1 ≤ h) l
  have b : 3^(j+1) ≤ bandHeight h (2*m) j :=
    (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : j+1 ≤ 5*m)).trans (by omega)
  have f := marks_domination (HighComponentPower.AboveRule.stronger a.high (band_between h q).1) u ⟨c.1,fun k p => c.2 k _ p (Nat.le_succ _)⟩ (by omega : 1 ≤ 5*m) g
  refine f.trans (add_le_add
    ((window_compare (S:=upperMarks _ P) (by omega : 1 ≤ j+1) c b (filter_subset ..)).trans
      (add_le_add e ?_)) le_rfl)
  have v := c.1
  rw [Nat.cast_succ]
  gcongr

lemma band_charge (g : 175*n+1 ≤ h) :
    localCharge h H (2*2^n) P * 2^(7*n) ≤
      2*(((lowerMarks H P).card:ℝ)/H) * 2^(7*n) + 10000 := by
  have v : (2:ℝ)^(7*n) ≤ 32*2^(6*((h-1)/150)) := by
    rw [show (32:ℝ) = 2^5 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have f : (310:ℝ)/2^(6*((h-1)/150))*2^(7*n) ≤ 310*32 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [v]
  have t : n < (2:ℕ)^n := Nat.lt_pow_self (by decide)
  have w : (2:ℝ)/2^(96*(2*2^n))*2^(7*n) ≤ 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
  rw [localCharge,lowerBill,← mul_div_assoc]
  linarith only [f,w]

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

/-- The factor on the size of the endpoint set grows by four per unit
and the additive error falls by a factor thirty-two. -/
theorem band_dyadic_law (a : ScaledRule h H P) (r : 151 ≤ h) (g : 175*n+1 ≤ h)
    (u : Tendsto (positiveStartsFraction P) atTop (𝓝 d)) (c : DepthBound C) :
    scale*d*2^(5*n) ≤
      10^20*(targetFraction H P*2^(7*n)+1) + 41*C+2 := by
  have v := band_density a r (by positivity : 0 < (2:ℕ)^n) u c
  push_cast at v
  rw [add_assoc] at v
  have q := mul_le_mul_of_nonneg_right v (show (0:ℝ) ≤ 2^(5*n) by positivity)
  rw [add_mul] at q
  refine q.trans ((add_le_add ?_ (local_rest c n)).trans_eq (by ring :
    10^20*(targetFraction H P*2^(7*n)+1)+(41*C+2) =
      10^20*(targetFraction H P*2^(7*n)+1)+41*C+2))
  have p := mul_le_mul_of_nonneg_left (band_charge (H:=H) (P:=P) g)
    (show (0:ℝ) ≤ 68*6*400000^2*4 by norm_num)
  have f : 0 ≤ targetFraction H P*2^(7*n) :=
    mul_nonneg (targetFraction_nn ..) (by positivity)
  unfold targetFraction at f ⊢
  unfold localRate
  push_cast
  rw [mul_comm 5 n,pow_mul (2:ℝ) n 5]
  rw [mul_comm 7 n,pow_mul (2:ℝ) n 7] at p f ⊢
  linarith only [p,f]

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

noncomputable def targetPrice (H n : ℕ) (P : ℕ → Prop) : ℝ :=
  targetFraction H P*2^(7*n)+1

lemma targetPrice_one (H n : ℕ) (P : ℕ → Prop) : 1 ≤ targetPrice H n P :=
  le_add_of_nonneg_left (mul_nonneg (targetFraction_nn ..) (by positivity))

lemma target_density (a : ScaledRule h H P) (r : 151 ≤ h) (g : 175*n+1 ≤ h)
    (u : Tendsto (positiveStartsFraction P) atTop (𝓝 d)) (c : DepthBound C) :
    d*2^(5*n) ≤ ((10^20+41*C+2)/scale)*targetPrice H n P := by
  rw [div_mul_eq_mul_div,le_div_iff₀ scale_pos]
  have z := c.1
  have v := le_mul_of_one_le_right (by positivity : 0 ≤ 41*C+2) (targetPrice_one H n P)
  unfold targetPrice at *
  linarith only [v,band_dyadic_law a r g u c]

lemma target_bottom (H n : ℕ) (P : ℕ → Prop) :
    (4*((lowerMarks H P).card:ℝ)/H)*2^(5*n) ≤ 4*targetPrice H n P := by
  have v : targetFraction H P*2^(5*n) ≤ targetPrice H n P :=
    le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (by omega)) (targetFraction_nn ..)) zero_le_one
  rw [targetFraction,div_mul_eq_mul_div] at v
  rw [div_mul_eq_mul_div,mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left v (by norm_num)

/-- A bound uniform over starting samples. The endpoint set, the starting
sample and the number of unrolled trits may be chosen simultaneously. -/
theorem local_sample :
    ∃ B : ℝ, 0 < B ∧ ∀ h H n : ℕ, 151 ≤ h → 175*n+1 ≤ h →
      ∀ P, ScaledRule h H P → ∀ N,
        ((population (HalfAbove H P) N).card:ℝ)*2^(5*n) ≤
          B*targetPrice H n P*N := by
  obtain ⟨A,t,g⟩ := half_maximal
  obtain ⟨ledgerC,c⟩ : ∃ C, DepthBound C := h_osc
  have f := c.1
  have p := scale_pos
  refine ⟨A*((10^20+41*ledgerC+2)/scale)+4,by positivity,fun h H n q e P a N => ?_⟩
  obtain ⟨D,u⟩ := UniformPassagePower.AboveRule.limit a.step
  have v := g _ a.pos P a.step D u N
  refine (mul_le_mul_of_nonneg_right v (by positivity)).trans ?_
  rw [mul_right_comm,add_mul,mul_assoc A]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [add_mul _ (4:ℝ),mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (target_density a q e u c) t.le)
    (target_bottom ..)

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

/-!
## A second moment from the small-set price

Here F is the count in each column, rescaled to have size about one.
No independence or asymptotic approximation is needed.
-/

def ColumnPrice (S : Finset ℕ) (F : ℕ → ℝ) (B X : ℝ) (n : ℕ) :=
  ∀ i ≤ n, ∀ A ⊆ S, (∑ y ∈ A, F y)*2^(5*i) ≤ B*(A.card*2^(7*i)+X)

noncomputable def thick (S : Finset ℕ) (F : ℕ → ℝ) (B : ℝ) (i : ℕ) :=
  S.filter (fun y => 2*B*2^(2*i) < F y)

theorem thick_sum (u : ColumnPrice S F B X n) (e : i ≤ n) :
    (∑ y ∈ thick S F B i, F y)*2^(5*i) ≤ 2*B*X := by
  let A := thick S F B i
  have v := u i e A (filter_subset ..)
  have f : ∑ _y ∈ A, 2*B*(2:ℝ)^(2*i) ≤ ∑ y ∈ A, F y :=
    sum_le_sum (fun y p => (mem_filter.mp p).2.le)
  rw [sum_const,nsmul_eq_mul] at f
  have g := mul_le_mul_of_nonneg_right f (show (0:ℝ) ≤ 2^(5*i) by positivity)
  rw [mul_assoc,mul_assoc _ ((2:ℝ)^(2*i)),← pow_add,show 2*i+5*i=7*i by omega] at g
  unfold A at *
  linarith only [v,g]

lemma thick_area (u : ColumnPrice S F B X n) (w : 0 ≤ B) (e : i ≤ n) :
    2*B*2^(2*(i+1))*(∑ y ∈ thick S F B i, F y) ≤
      16*B^2*X*(1/8:ℝ)^i := by
  have a := mul_le_mul_of_nonneg_left (thick_sum u e)
    (show (0:ℝ) ≤ 8*B*(1/8:ℝ)^i by positivity)
  rw [show 5*i=3*i+2*i by omega,pow_add _ (3*i),pow_mul _ 3] at a
  have b : (1/8:ℝ)^i * ((2:ℝ)^3)^i = 1 := by rw [← mul_pow];norm_num
  have g := congrArg (fun z : ℝ =>
    8*B*z*(2:ℝ)^(2*i)*(∑ y ∈ thick S F B i, F y)) b
  rw [mul_add,pow_add]
  linarith only [a,g]

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

noncomputable def lightSquare (S : Finset ℕ) (F : ℕ → ℝ) (B : ℝ) (i : ℕ) :=
  ∑ y ∈ S, if F y ≤ 2*B*2^(2*i) then F y^2 else 0

lemma light_base (f : ∀ y ∈ S, 0 ≤ F y) (t : ∑ y ∈ S, F y ≤ X) (p : 0 ≤ B) :
    lightSquare S F B 0 ≤ 2*B*X := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 2*B))
  rw [mul_sum]
  refine sum_le_sum fun y e => ?_
  simp only [mul_zero,pow_zero,mul_one]
  split
  · rw [sq]
    exact mul_le_mul_of_nonneg_right ‹_› (f y e)
  exact mul_nonneg (by positivity) (f y e)

lemma light_more (f : ∀ y ∈ S, 0 ≤ F y) (i : ℕ) (p : 0 ≤ B) :
    lightSquare S F B (i+1) ≤ lightSquare S F B i +
      2*B*2^(2*(i+1))*(∑ y ∈ thick S F B i, F y) := by
  rw [lightSquare,lightSquare,thick,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y e => ?_
  have g := f _ e
  by_cases a : F y ≤ 2*B*2^(2*i)
  · rw [ite_eq_left a,ite_eq_right (not_lt.mpr a),mul_zero,add_zero]
    split <;> first | exact le_rfl | positivity
  rw [ite_eq_right a,ite_eq_left (lt_of_not_ge a),zero_add]
  split
  · rw [sq]
    exact mul_le_mul_of_nonneg_right ‹_› g
  positivity

theorem light_bound (u : ColumnPrice S F B X n) (p : 0 ≤ B) (v : 0 ≤ X)
    (f : ∀ y ∈ S, 0 ≤ F y) (t : ∑ y ∈ S, F y ≤ X) (e : i ≤ n) :
    lightSquare S F B i + 44*B^2*X*(1/8:ℝ)^i ≤ (2*B+44*B^2)*X := by
  induction i with
  | zero =>
    rw [pow_zero]
    linarith only [light_base f t p]
  | succ i ih =>
    have h := ih (by omega)
    rw [pow_succ (1/8:ℝ) i]
    linarith only [h,light_more f i p,thick_area u p (by omega : i ≤ n),
      (by positivity : 0 ≤ B^2*X*(1/8:ℝ)^i)]

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

theorem price_square (u : ColumnPrice S F B X n) (p : 0 ≤ B) (v : 0 ≤ X)
    (f : ∀ y ∈ S, 0 ≤ F y) (t : ∑ y ∈ S, F y ≤ X) (w : 0 ≤ D)
    (g : ∀ y ∈ S, F y ≤ D) :
    ∑ y ∈ S, F y^2 ≤
      ((2*B+44*B^2) + 2*B*D/2^(5*n))*X := by
  have a : ∑ y ∈ S, F y^2 ≤
      lightSquare S F B n + D*(∑ y ∈ thick S F B n, F y) := by
    rw [lightSquare,thick,sum_filter,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun y e => ?_
    by_cases q : F y ≤ 2*B*2^(2*n)
    · rw [ite_eq_left q,ite_eq_right (not_lt.mpr q),mul_zero,add_zero]
    rw [ite_eq_right q,ite_eq_left (lt_of_not_ge q),zero_add,sq]
    exact mul_le_mul_of_nonneg_right (g y e) (f y e)
  rw [add_mul _ _ X]
  refine a.trans (add_le_add ((le_add_of_nonneg_right
    (by positivity)).trans (light_bound u p v f t le_rfl)) ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (thick_sum u le_rfl) w]

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

/-- Any selected starts from one octave, with positive upper inclusion
and a first entrance by date t on every selected row. -/
def EntryTable (H N t : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) :=
  0 < H ∧ H ≤ 2*N ∧ S ⊆ Ico N (2*N) ∧ ∀ x ∈ S, ∃ i ≤ t, DropsBelow (H) i x (f x)

noncomputable def entryCount (S : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) : ℝ :=
  ((S.filter (fun x => f x = y)).card:ℝ)

lemma EntryTable.select (r : EntryTable H N t S f) (A : Finset ℕ) :
    (S.filter fun x => f x ∈ A) ⊆
      population (HalfAbove (H) (SelectedBelow (H) A)) (2*N) := by
  intro x e
  obtain ⟨z,l⟩ := mem_filter.mp e
  obtain ⟨u,v⟩ := mem_Ico.mp (r.2.2.1 z)
  have w := r.2.1
  obtain ⟨i,_,p⟩ := r.2.2.2 x z
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,
    (UniformPassagePower.DropsBelow.carries p le_rfl (selected_rule _ _)).mp ((selected_immediate p.2.1).mpr l)⟩

lemma entryCount_sum (S A : Finset ℕ) (f : ℕ → ℕ) :
    ∑ y ∈ A, entryCount S f y = ((S.filter (fun x => f x ∈ A)).card:ℝ) := by
  unfold entryCount
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]

lemma EntryTable.total (r : EntryTable H N t S f) :
    ∑ y ∈ range (H), entryCount S f y ≤ N := by
  rw [entryCount_sum]
  exact_mod_cast (card_le_card ((filter_subset _ S).trans r.2.2.1)).trans
    (by rw [Nat.card_Ico];omega : (Ico N (2*N)).card ≤ N)

lemma EntryTable.peak (r : EntryTable H N t S f) (y : ℕ) :
    entryCount S f y * H ≤ 12*(t+1)^2*N := by
  let Z := S.filter fun x => f x = y
  have l : ∀ x ∈ Z, ∃ i ≤ t, DropsBelow (H) i x y := by
    intro x e
    obtain ⟨v,q⟩ := mem_filter.mp e
    rw [← q]
    exact r.2.2.2 _ v
  rcases Z.eq_empty_or_nonempty with z|z
  · change (Z.card:ℝ)*H ≤ _
    rw [z,card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨x,e⟩ := z
  obtain ⟨i,_,a⟩ := l x e
  have q : H ≤ 2*y := by
    rcases le_total (H) x with g|g
    · exact a.half g
    have := (mem_Ico.mp (r.2.2.1 (mem_filter.mp e).1)).1
    have b := r.2.1
    cases i
    · have : x = y := a.1
      omega
    exact a.half (a.2.2 0 (by omega))
  have p := r.1
  have v := records_charge ((filter_subset _ S).trans r.2.2.1)
    (B:={y}) (D:=t) (fun u m => by rw [mem_singleton.mp m];omega)
    (S:=Z) (fun u m => by
      obtain ⟨k,g,o⟩ := l u m
      exact ⟨k,g,y,mem_singleton_self _,o.record⟩)
  have w : 0 < y := by omega
  rw [targetFee,sum_singleton,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at v
  have b : (H:ℝ) ≤ 2*y := by exact_mod_cast q
  change (Z.card:ℝ)*H ≤ _
  linarith only [v,mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (Z.card:ℝ))]

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

/-- Counts of original inputs, scaled so that a typical entry column
has size of order one. -/
noncomputable def entryWeight (H N : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) : ℝ :=
  (H:ℝ)*entryCount S f y/N

lemma entryWeight_nn (H N : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) :
    0 ≤ entryWeight H N S f y := by unfold entryWeight entryCount;positivity

lemma entryWeight_sum (H N : ℕ) (S A : Finset ℕ) (f : ℕ → ℕ) :
    ∑ y ∈ A, entryWeight H N S f y = (H:ℝ)*(∑ y ∈ A, entryCount S f y)/N := by
  rw [mul_sum,sum_div]
  rfl

lemma EntryTable.total_weight (r : EntryTable H N t S f) :
    ∑ y ∈ range (H), entryWeight H N S f y ≤ (H:ℝ) := by
  have q : 0 < N := by have := r.1;have := r.2.1;omega
  rw [entryWeight_sum,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left r.total (by positivity)

lemma EntryTable.peak_weight (r : EntryTable H N t S f) (y : ℕ) :
    entryWeight H N S f y ≤ 12*(t+1:ℝ)^2 := by
  have q : 0 < N := by have := r.1;have := r.2.1;omega
  rw [entryWeight,div_le_iff₀ (by positivity),mul_comm]
  exact r.peak _

lemma targetPrice_count (n : ℕ) (p : 0 < H) (A : Finset ℕ) :
    targetPrice H n (SelectedBelow (H) A)*H ≤ A.card*(2:ℝ)^(7*n)+H := by
  have e : lowerMarks (H) (SelectedBelow (H) A) ⊆ A := by
    intro x g
    obtain ⟨l,_,v⟩ := mem_filter.mp g
    exact (selected_immediate (mem_range.mp l)).mp v
  rw [targetPrice,targetFraction,add_mul,one_mul,mul_right_comm,div_mul_cancel₀ _ (by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card e))
    (by positivity)) le_rfl

theorem entry_price :
    ∃ B : ℝ, 0 < B ∧ ∀ h H n N t : ℕ, 151 ≤ h → 175*n+1 ≤ h → 2^(h-1) ≤ H → H ≤ 2^h →
      ∀ S f, EntryTable H N t S f →
        ColumnPrice (range (H)) (entryWeight H N S f) B (H) n := by
  obtain ⟨B,p,b⟩ := local_sample
  refine ⟨2*B,by positivity,fun h H n N t q u lo hi S f r i l A _ => ?_⟩
  have g : 0 < N := by have := r.1;have := r.2.1;omega
  have v := b h H i q (by omega) _ ⟨lo,hi,selected_rule _ A⟩ (2*N)
  rw [Nat.cast_mul,Nat.cast_ofNat] at v
  have w := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (r.select A)))
    (by positivity)).trans v
  have e := mul_le_mul_of_nonneg_left w (show (0:ℝ) ≤ (H:ℝ) by positivity)
  have z := mul_le_mul_of_nonneg_left (targetPrice_count i r.1 A)
    (show (0:ℝ) ≤ 2*B*N by positivity)
  rw [entryWeight_sum,entryCount_sum,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [e,z]

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

lemma weight_back (q : 0 < N) (p : 0 < H) (A S : Finset ℕ) (f : ℕ → ℕ)
    (l : ∑ y ∈ A, entryWeight H N S f y^2 ≤ D*H) :
    (H:ℝ)*(∑ y ∈ A, entryCount S f y^2) ≤ D*N^2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (H:ℝ) by positivity)
  have e : (∑ y ∈ A, entryWeight H N S f y^2)*N^2 =
      (H:ℝ)*(H*(∑ y ∈ A, entryCount S f y^2)) := by
    rw [sum_mul,mul_sum,mul_sum]
    exact sum_congr rfl fun y _ => by
      unfold entryWeight
      rw [div_pow,div_mul_cancel₀ _ (by positivity)]
      ring
  rw [← e]
  exact (mul_le_mul_of_nonneg_right l (by positivity)).trans_eq (by ring)

/-- A second moment for actual first crossings. For any table of rows
with (t+1)^2 ≤ 2^(5 floor((h-1)/175)), the right hand side is O(N^2).
One may make arbitrary selections even after computing the full table. -/
theorem first_entrance_square :
    ∃ B : ℝ, 0 < B ∧ ∀ h H n N t : ℕ, 151 ≤ h → 175*n+1 ≤ h → 2^(h-1) ≤ H → H ≤ 2^h →
      ∀ S f, EntryTable H N t S f →
        (H:ℝ)*(∑ y ∈ range (H), entryCount S f y^2) ≤
          B*(1+(t+1:ℝ)^2/2^(5*n))*N^2 := by
  obtain ⟨B,p,b⟩ := entry_price
  refine ⟨26*B+44*B^2,by positivity,fun h H n N t q u lo hi S f r => ?_⟩
  have g : 0 < N := by have := r.1;have := r.2.1;omega
  have e := price_square (b h H n N t q u lo hi _ _ r) p.le (by positivity)
    (fun _ _ => entryWeight_nn ..) r.total_weight (by positivity)
    (fun y _ => r.peak_weight y)
  refine (weight_back g r.1 _ S f e).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_div_assoc,mul_div_assoc]
  have v := div_nonneg (sq_nonneg ((t:ℝ)+1)) (show (0:ℝ) ≤ 2^(5*n) by positivity)
  linarith only [mul_nonneg p.le v,
    mul_nonneg (sq_nonneg B) v,p]

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

/-- Start summing the layers at an arbitrary cutoff. At low sample
density this is much less expensive than carrying all the layers. -/
theorem layers_from (u : ColumnPrice S F B X n) (p : 0 ≤ B) (v : 0 ≤ X)
    (f : ∀ y ∈ S, 0 ≤ F y) (a : i ≤ j) (b : j ≤ n) :
    lightSquare S F B j + 20*B^2*X*(1/8:ℝ)^j ≤
      lightSquare S F B i + 20*B^2*X*(1/8:ℝ)^i := by
  induction j, a using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have h := ih (by omega)
    rw [pow_succ (1/8:ℝ) j]
    linarith only [h,light_more f j p,thick_area u p (by omega : j ≤ n),
      (by positivity : 0 ≤ B^2*X*(1/8:ℝ)^j)]

lemma cut_light (f : ∀ y ∈ S, 0 ≤ F y) (p : 0 ≤ B) (i : ℕ) :
    lightSquare S F B i ≤ 2*B*2^(2*i)*(∑ y ∈ S, F y) := by
  rw [mul_sum]
  refine sum_le_sum fun y e => ?_
  split
  · rw [sq]
    exact mul_le_mul_of_nonneg_right ‹_› (f y e)
  exact mul_nonneg (by positivity) (f y e)

theorem sparse_light (u : ColumnPrice S F B X n) (p : 0 ≤ B) (v : 0 ≤ X)
    (f : ∀ y ∈ S, 0 ≤ F y) (e : i ≤ n) (a : (∑ y ∈ S, F y)*2^(5*i) ≤ X) :
    lightSquare S F B n ≤ (2*B+20*B^2)*(1/8:ℝ)^i*X := by
  have g : (1/8:ℝ)^i*2^(5*i) = 2^(2*i) := by
    rw [pow_mul _ 5,← mul_pow,pow_mul _ 2]
    norm_num
  have l := mul_le_mul_of_nonneg_left a
    (by positivity : 0 ≤ 2*B*(1/8:ℝ)^i)
  have w := congrArg (fun z : ℝ => 2*B*z*(∑ y ∈ S, F y)) g
  linarith only [l,w,cut_light f p i,layers_from u p v f e le_rfl,
    (by positivity : 0 ≤ B^2*X*(1/8:ℝ)^n)]

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

theorem price_from (u : ColumnPrice S F B X n) (p : 0 ≤ B) (v : 0 ≤ X)
    (f : ∀ y ∈ S, 0 ≤ F y) (e : i ≤ n) (h : (∑ y ∈ S, F y)*2^(5*i) ≤ X)
    (w : 0 ≤ D) (g : ∀ y ∈ S, F y ≤ D) :
    ∑ y ∈ S, F y^2 ≤
      ((2*B+20*B^2)*(1/8:ℝ)^i + 2*B*D/2^(5*n))*X := by
  have a : ∑ y ∈ S, F y^2 ≤
      lightSquare S F B n + D*(∑ y ∈ thick S F B n, F y) := by
    rw [lightSquare,thick,sum_filter,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun y e => ?_
    by_cases q : F y ≤ 2*B*2^(2*n)
    · rw [ite_eq_left q,ite_eq_right (not_lt.mpr q),mul_zero,add_zero]
    rw [ite_eq_right q,ite_eq_left (lt_of_not_ge q),zero_add,sq]
    exact mul_le_mul_of_nonneg_right (g y e) (f y e)
  rw [add_mul _ _ X]
  refine a.trans (add_le_add (sparse_light u p v f e h) ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (thick_sum u le_rfl) w]

lemma weight_budget (q : 0 < N) (A : Finset ℕ) (f : ℕ → ℕ)
    (e : (S.card:ℝ)*2^(5*i) ≤ N) (H : ℕ) :
    (∑ y ∈ A, entryWeight H N S f y)*2^(5*i) ≤ H := by
  have v := Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card (filter_subset (fun x => f x ∈ A) S))
  rw [entryWeight_sum,entryCount_sum,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right v (by positivity)).trans e) (by positivity)

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

/-- A selection of density at most 2^(-5i) contributes at most
a constant times 2^(-3i) to the normalized square, plus the same
residual as in the full octave bound. No measurability on low bits. -/
theorem first_entrance_selected :
    ∃ B : ℝ, 0 < B ∧ ∀ h H n N t i : ℕ, 151 ≤ h → 175*n+1 ≤ h → 2^(h-1) ≤ H →
      H ≤ 2^h → i ≤ n → ∀ S f, EntryTable H N t S f → (S.card:ℝ)*2^(5*i) ≤ N →
        (H:ℝ)*(∑ y ∈ range H, entryCount S f y^2) ≤
          B*((1/8:ℝ)^i+(t+1:ℝ)^2/2^(5*n))*N^2 := by
  obtain ⟨B,p,b⟩ := entry_price
  refine ⟨24*B+20*B^2,by positivity,fun h H n N t i q u lo hi a S f r w => ?_⟩
  have g : 0 < N := by have := r.1;have := r.2.1;omega
  have e := price_from (b h H n N t q u lo hi _ _ r) p.le (by positivity)
    (fun _ _ => entryWeight_nn ..) a (weight_budget g _ _ w H) (by positivity)
    (fun y _ => r.peak_weight y)
  refine (weight_back g r.1 _ S f e).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_div_assoc,mul_div_assoc]
  have v := div_nonneg (sq_nonneg ((t:ℝ)+1)) (show (0:ℝ) ≤ 2^(5*n) by positivity)
  linarith only [mul_nonneg (sq_nonneg B) v,
    (by positivity : 0 ≤ B*(1/8:ℝ)^i)]

end CollatzConjecture.Ceiling.FirstEntranceSquare

namespace CollatzConjecture.Ceiling.FirstEntranceSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower
open RayAccounting (peak active)
open SquareRootClock (DepthBound window_oscillation)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

/-!
## A limitation of the small-set inequality considered by itself

Take H = R * 2^(7i). There are R nonempty columns, of weight
2^(2i). This is an abstract array. No trajectory realization is
asserted. It meets every level of ColumnPrice, with B = 1.
-/

noncomputable def sampleColumn (R i y : ℕ) : ℝ :=
  if y < R then 2^(2*i) else 0

lemma column_sum (R i : ℕ) (A : Finset ℕ) :
    ∑ y ∈ A, sampleColumn R i y =
      ((A.filter (· < R)).card:ℝ)*2^(2*i) := by
  rw [← nsmul_eq_mul,← sum_const,sum_filter]
  rfl

lemma sample_price (R i H n : ℕ) (l : R*2^(7*i) ≤ H) :
    ColumnPrice (range H) (sampleColumn R i) 1 H n := by
  intro j _ A _
  rw [column_sum,one_mul,mul_assoc,← pow_add]
  rcases le_total i j with u|u
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact mul_le_mul (Nat.cast_le.mpr (card_le_card (filter_subset _ A)))
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
  have f : (A.filter (· < R)) ⊆ range R :=
    fun _ e => mem_range.mpr (mem_filter.mp e).2
  have g : (A.filter (· < R)).card ≤ R := (card_le_card f).trans_eq (card_range _)
  apply le_add_of_nonneg_of_le (by positivity)
  refine le_trans (mul_le_mul (Nat.cast_le.mpr g)
      (pow_le_pow_right₀ (by norm_num) (show 2*i+5*j ≤ 7*i by omega))
      (by positivity) (by positivity)) ?_
  exact_mod_cast l

theorem sample_sharp (R i H : ℕ) (l : R*2^(7*i) = H) :
    (∀ n, ColumnPrice (range H) (sampleColumn R i) 1 H n) ∧
    (∑ y ∈ range H, sampleColumn R i y)*2^(5*i) = H ∧
    (∑ y ∈ range H, sampleColumn R i y^2)*2^(3*i) = H := by
  have r : R ≤ H := (Nat.le_mul_of_pos_right _ (by positivity)).trans_eq l
  have u : (range H).filter (· < R) = range R := by
    ext x
    simp only [mem_filter,mem_range]
    omega
  have v : ∑ y ∈ range H, sampleColumn R i y^2 =
      ∑ y ∈ (range H).filter (· < R), ((2:ℝ)^(2*i))^2 := by
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    unfold sampleColumn
    split <;> simp
  refine ⟨fun n => sample_price _ _ _ n l.le,?_,?_⟩
  · rw [column_sum,u,card_range,mul_assoc,← pow_add,show 2*i+5*i=7*i by omega]
    exact_mod_cast l
  rw [v,u,sum_const,nsmul_eq_mul,card_range,← pow_mul,mul_assoc,← pow_add,
    show 2*i*2+3*i=7*i by omega]
  exact_mod_cast l

end CollatzConjecture.Ceiling.FirstEntranceSquare
