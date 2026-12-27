import Collatz.Community.Ledger.InvariantDensity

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
# Fine-scale Syracuse mixing with loss of one power

Combines the quotient argument of TritCollision (n-a7c0584c19) with
the project's port of Lech Mazur's formalization of Tao's method.
No additional analytic input. Adaptations of the Section6 split
and of jtsonis's h_osc are used below.

* trit_lift_mixing gives syracFineScaleMixingAt 6408 with an
  explicit, very large constant. h_lift_osc and transfer_lift
  give the corresponding h and bounded-test statements.
* one_power_loss takes primitive decay of order B+1 to fine
  mixing of order B for any positive natural B.
* spectral_to_trits gives the pre-asymptotic bound for n >= 100,
  m <= n, 9*n <= 10*m, at the available primitive exponent A,
      2*n*C*(20/n)^A + 4*exp(-n/12800).

Keep the first k=floor(17*n/20) geometric gaps. Split by
their sum l, discarding only an exponentially rare deviation.
At fixed l, the cleared offsets of the heads in any one residue
are distinct integers in the same class mod 3^n. Their quotients
are distinct. Thus the number of ordered pairs in that cell
is at most the sum of one plus twice the quotient over the cell.
After rescaling, the full charge across the different l is at
most 1+2k/3 by the first moment of the real offset. This replaces
the need to keep every head within one period. Apply the existing
tail DFT bound, Cauchy in l and geometric steps
in resolution. The result gives no useful small numerical constant.
It does not give a law conditional on a prescribed initial residue.
-/

namespace CollatzConjecture.Ceiling.TritMixingLift
open Finset Filter Topology InvariantDensity TaoDensity
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ} {w h : List ℕ+}

variable {S : Finset (List ℕ+)}

/-- The probability and the unscaled offset of a head, in reverse order. -/
noncomputable def headProb (w : List ℕ+) : ℝ := 1 / 2 ^ taoTupleWeight w

noncomputable def headValue (w : List ℕ+) : ℝ := (taoOffsetList w.reverse : ℝ)

theorem headValue_mul (hw : taoTupleWeight w = l) :
    (taoCor63ClearedOffsetSum l w : ℝ) = 2 ^ l * headValue w := by
  have hv := congrArg (fun x : ℚ => (x : ℝ))
    (taoCor63ClearedOffsetSum_eq_pow_mul_offset_reverse hw)
  simpa [headValue] using hv

theorem headValue_nonneg (w : List ℕ+) : 0 ≤ headValue w := by
  have hh : (2 : ℝ) ^ taoTupleWeight w * headValue w ≥ 0 := by
    rw [← headValue_mul rfl]
    positivity
  exact nonneg_of_mul_nonneg_right hh (by positivity)

theorem headProb_pos (w : List ℕ+) : 0 < headProb w := by
  unfold headProb
  positivity

theorem headProb_cons (a : ℕ+) (w : List ℕ+) :
    headProb (a :: w) = (1 / 2 : ℝ) ^ (a : ℕ) * headProb w := by
  simp [headProb, pow_add, one_div, mul_comm]

theorem headValue_cons (a : ℕ+) (w : List ℕ+) :
    headValue (a :: w) = (1 / 2 : ℝ) ^ (a : ℕ) * (1 + 3 * headValue w) := by
  unfold headValue
  rw [taoOffsetList_reverse_cons, one_div_two_pow_eq_inv_pow]
  push_cast
  ring

/-- All words of length k with every letter at most b. -/
def letterBox (b : ℕ) : ℕ → Finset (List ℕ+)
  | 0 => {[]}
  | k + 1 => (range b).biUnion fun i =>
      (letterBox b k).image (List.cons (⟨i + 1, by omega⟩ : ℕ+))

theorem mem_letterBox (hw : taoTupleWeight w ≤ b) :
    w ∈ letterBox b w.length := by
  induction w with
  | nil => simp [letterBox]
  | cons a w ih =>
    rw [taoTupleWeight_cons] at hw
    have ha : 1 ≤ (a : ℕ) := a.2
    rw [List.length_cons, letterBox]
    refine mem_biUnion.mpr ⟨(a : ℕ) - 1, mem_range.mpr (by omega), mem_image.mpr
      ⟨w, ih (by omega), ?_⟩⟩
    congr 1
    exact Subtype.ext (Nat.sub_add_cancel ha)

theorem letterBox_sum (b k : ℕ) (f : List ℕ+ → ℝ) :
    ∑ w ∈ letterBox b (k + 1), f w =
      ∑ i ∈ range b, ∑ w ∈ letterBox b k,
        f ((⟨i + 1, by omega⟩ : ℕ+) :: w) := by
  rw [letterBox, sum_biUnion]
  · refine sum_congr rfl fun i _ => sum_image ?_
    intro u _ v _ h
    exact (List.cons.inj h).2
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro w h₁ h₂
    obtain ⟨_, _, rfl⟩ := mem_image.mp h₁
    obtain ⟨_, _, he⟩ := mem_image.mp h₂
    have := congrArg Subtype.val (List.cons.inj he).1
    simp at this
    exact hij this.symm

end CollatzConjecture.Ceiling.TritMixingLift

namespace CollatzConjecture.Ceiling.TritMixingLift
open Finset Filter Topology InvariantDensity TaoDensity
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ} {w h : List ℕ+}

variable {S : Finset (List ℕ+)}

theorem letterPower (b : ℕ) {c : ℝ} (hc : 0 ≤ c) (h : c < 1) :
    (∑ i ∈ range b, c ^ (i + 1)) ≤ c / (1 - c) := by
  rw [le_div_iff₀ (by linarith : 0 < 1 - c)]
  have he : (∑ i ∈ range b, c ^ (i + 1)) * (1 - c) = c - c ^ (b + 1) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [sum_range_succ, add_mul, ih, pow_succ _ (b + 1)]
      ring
  exact he.le.trans (sub_le_self _ (pow_nonneg hc _))

theorem letter_mass (k b : ℕ) :
    ∑ w ∈ letterBox b k, headProb w ≤ 1 := by
  induction k with
  | zero => simp [letterBox, headProb]
  | succ k ih =>
    rw [letterBox_sum]
    refine le_trans (b := ∑ i ∈ range b, (1 / 2 : ℝ) ^ (i + 1)) ?_ ?_
    · apply sum_le_sum
      intro i _
      have hb := mul_le_of_le_one_right (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (i + 1)) ih
      rw [mul_sum] at hb
      refine le_trans (le_of_eq ?_) hb
      apply sum_congr rfl
      intro w _
      exact headProb_cons ⟨i + 1, by omega⟩ w
    · exact (letterPower b (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).trans (by norm_num)

theorem letter_moment (k b : ℕ) :
    ∑ w ∈ letterBox b k, headProb w * headValue w ≤ (k : ℝ) / 3 := by
  induction k with
  | zero => simp [letterBox, headValue, taoOffsetList]
  | succ k ih =>
    rw [letterBox_sum]
    refine le_trans (b := ∑ i ∈ range b, (1 / 4 : ℝ) ^ (i + 1) * (1 + k)) ?_ ?_
    · apply sum_le_sum
      intro i _
      calc
        _ = ∑ w ∈ letterBox b k, (1 / 4 : ℝ) ^ (i + 1) *
            (headProb w + 3 * (headProb w * headValue w)) := by
          apply sum_congr rfl
          intro w _
          let a : ℕ+ := ⟨i + 1, by omega⟩
          refine (congrArg₂ (· * ·) (headProb_cons a w) (headValue_cons a w)).trans ?_
          change ((1 / 2 : ℝ) ^ (i + 1) * headProb w) * ((1 / 2 : ℝ) ^ (i + 1) * (1 + 3 * headValue w)) = _
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
          ring
        _ ≤ _ := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [letter_mass k b]
    · rw [← sum_mul]
      have h := letterPower b (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
      refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1 + (k : ℝ))).trans ?_
      push_cast
      exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.TritMixingLift

namespace CollatzConjecture.Ceiling.TritMixingLift
open Finset Filter Topology InvariantDensity TaoDensity
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ} {w h : List ℕ+}

variable {S : Finset (List ℕ+)}

/-- Distinct integer labels in one class pay the full number of ordered pairs. -/
theorem list_rank {α : Type*} (S : Finset α) (f : α → ℕ)
    (hf : Set.InjOn f (↑S : Set α)) :
    S.card ^ 2 ≤ ∑ u ∈ S, (1 + 2 * f u) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨x, hx, hmx⟩ := S.exists_max_image f h
    have hg : (S.erase x).card ≤ f x := by
      have hh : S.image f ⊆ range (f x + 1) := by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
        exact mem_range.mpr (Nat.lt_succ_of_le (hmx v hv))
      have hb := card_le_card hh
      rw [card_range, card_image_of_injOn hf] at hb
      rw [card_erase_of_mem hx]
      omega
    have h' := ih _ (erase_ssubset hx) (hf.mono (by intro u hu; exact mem_of_mem_erase hu))
    rw [← sum_erase_add _ _ hx, ← card_erase_add_one hx]
    nlinarith

theorem quotient_inj {y : ZMod (3 ^ n)}
    (hs : ∀ w ∈ S, w.length = k ∧ taoTupleWeight w = l ∧
        taoCor63SourceOffsetZMod n l w = y) :
    Set.InjOn (fun w => taoCor63ClearedOffsetSum l w / 3 ^ n) (↑S : Set (List ℕ+)) := by
  intro u hu v hv he
  obtain ⟨hu₁, hu₂, eu⟩ := hs u hu
  obtain ⟨hv₁, hv₂, ev⟩ := hs v hv
  have hr := taoCor63NatModEq_of_clearedOffsetZMod_eq
    (taoCor63ClearedOffsetZMod_eq_of_sourceOffsetZMod_eq (eu.trans ev.symm))
  apply taoCor63Star_eq_of_clearedOffset_eq (hu₁.trans hv₁.symm)
    (taoCor63ClearedOffsetSum_eq_pow_mul_offset_reverse hu₂)
    (taoCor63ClearedOffsetSum_eq_pow_mul_offset_reverse hv₂)
  change taoCor63ClearedOffsetSum l u % 3 ^ n = taoCor63ClearedOffsetSum l v % 3 ^ n at hr
  simpa only [Nat.mod_add_div] using
    congrArg₂ (· + ·) hr (congrArg (fun x : ℕ => 3 ^ n * x) he)

end CollatzConjecture.Ceiling.TritMixingLift

namespace CollatzConjecture.Ceiling.TritMixingLift
open Finset Filter Topology InvariantDensity TaoDensity
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ} {w h : List ℕ+}

variable {S : Finset (List ℕ+)}

noncomputable def liftCost (w : List ℕ+) : ℝ :=
  headProb w * (1 + 2 * headValue w)

theorem liftCost_nonneg (w : List ℕ+) : 0 ≤ liftCost w :=
  mul_nonneg (headProb_pos _).le (by linarith [headValue_nonneg w])

theorem letter_charge (k b : ℕ) :
    ∑ w ∈ letterBox b k, liftCost w ≤ 1 + 2 * (k : ℝ) / 3 := by
  simp only [liftCost, mul_add, mul_one, mul_left_comm (headProb _) 2, sum_add_distrib, ← mul_sum]
  linarith [letter_mass k b, letter_moment k b]

theorem paid_rank (hw : taoTupleWeight w = l) (hb : 3 ^ n ≤ 2 ^ l) :
    ((1 + 2 * (taoCor63ClearedOffsetSum l w / 3 ^ n) : ℕ) : ℝ) *
      ((3 : ℝ) ^ n * (1 / 2 ^ l) ^ 2) ≤ liftCost w := by
  let q := taoCor63ClearedOffsetSum l w / 3 ^ n
  have hq : (q : ℝ) * (3 : ℝ) ^ n ≤ 2 ^ l * headValue w := by
    rw [← headValue_mul hw]
    exact_mod_cast Nat.div_mul_le_self (taoCor63ClearedOffsetSum l w) (3 ^ n)
  have he : (3 : ℝ) ^ n ≤ 2 ^ l := by exact_mod_cast hb
  unfold liftCost headProb
  rw [hw]
  change ((1 + 2 * q : ℕ) : ℝ) * _ ≤ _
  push_cast
  field_simp
  nlinarith

theorem fiber_charge {y : ZMod (3 ^ n)}
    (hs : ∀ w ∈ S, w.length = k ∧ taoTupleWeight w = l ∧
        taoCor63SourceOffsetZMod n l w = y) (hb : 3 ^ n ≤ 2 ^ l) :
    (3 : ℝ) ^ n * ((S.card : ℝ) * (1 / 2 ^ l)) ^ 2 ≤ ∑ w ∈ S, liftCost w := by
  let f := fun w => taoCor63ClearedOffsetSum l w / 3 ^ n
  have hr : (S.card : ℝ) ^ 2 ≤ ∑ w ∈ S, ((1 + 2 * f w : ℕ) : ℝ) := by
    exact_mod_cast list_rank S f (quotient_inj hs)
  rw [mul_pow, mul_left_comm]
  refine (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (3 : ℝ) ^ n * (1 / 2 ^ l) ^ 2)).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun w hw => paid_rank (hs w hw).2.1 hb

end CollatzConjecture.Ceiling.TritMixingLift

namespace CollatzConjecture.Ceiling.TritMixingLift
open Finset Filter Topology InvariantDensity TaoDensity
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ} {w h : List ℕ+}

variable {S : Finset (List ℕ+)}

def liftGate (k l : ℕ) (w : List ℕ+) : Prop :=
  w.length = k ∧ taoTupleWeight w = l

noncomputable def liftRow (k b l : ℕ) : Finset (List ℕ+) :=
  (letterBox b k).filter (liftGate k l)

theorem mem_liftRow (hl : l ≤ b) : w ∈ liftRow k b l ↔ liftGate k l w := by
  rw [liftRow, mem_filter]
  exact and_iff_right_of_imp fun h => h.1 ▸ mem_letterBox (h.2.le.trans hl)

noncomputable def liftHead (n k l : ℕ) : ZMod (3 ^ n) → ℝ :=
  taoGatedSubmass (geom2PNatListPMF k) (liftGate k l) (taoCor63SourceOffsetZMod n l)

theorem lift_card (hl : l ≤ b) (y : ZMod (3 ^ n)) :
    liftHead n k l y =
      (((liftRow k b l).filter (fun w => taoCor63SourceOffsetZMod n l w = y)).card : ℝ) *
      (1 / 2 ^ l) := by
  let S := (liftRow k b l).filter fun w => taoCor63SourceOffsetZMod n l w = y
  let g := taoGatedOptionKey (liftGate k l) (taoCor63SourceOffsetZMod n l)
  have he (w : List ℕ+) : some y = g w ↔ w ∈ S := by
    rw [eq_comm, taoGatedOptionKey_eq_some_iff, mem_filter, mem_liftRow hl]
  unfold liftHead taoGatedSubmass taoGatedOptionPMF
  rw [PMF.map_apply]
  rw [tsum_eq_sum (s := S) (fun w hw => ?_), ENNReal.toReal_sum]
  · have hh (w : List ℕ+) (hw : w ∈ S) :
        (@ite _ (some y = g w) (Classical.propDecidable _) (geom2PNatListPMF k w) 0).toReal = (1 / 2 ^ l : ℝ) := by
      have hw₁ := (mem_liftRow hl).mp (mem_filter.mp hw).1
      rw [ite_eq_left ((he w).mpr hw), ← hw₁.1, geom2PNatListPMF_apply_length_toReal_eq_weight,
        hw₁.2, one_div_two_pow_eq_inv_pow]
    rw [sum_congr rfl hh, sum_const, nsmul_eq_mul]
  · intro w hw
    rw [ite_eq_left ((he w).mpr hw)]
    exact PMF.apply_ne_top _ _
  · rw [ite_eq_right (mt (he w).mp hw)]

end CollatzConjecture.Ceiling.TritMixingLift

namespace CollatzConjecture.Ceiling.TritMixingLift
open Finset Filter Topology InvariantDensity TaoDensity
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ} {w h : List ℕ+}

variable {S : Finset (List ℕ+)}

noncomputable def liftBudget (k b l : ℕ) : ℝ := ∑ w ∈ liftRow k b l, liftCost w

theorem liftBudget_nonneg (k b l : ℕ) : 0 ≤ liftBudget k b l :=
  sum_nonneg fun w _ => liftCost_nonneg w

theorem liftBudget_sum (k b : ℕ) (I : Finset ℕ) :
    ∑ l ∈ I, liftBudget k b l ≤ 1 + 2 * (k : ℝ) / 3 := by
  let S := (letterBox b k).filter (fun w => taoTupleWeight w ∈ I)
  calc
    _ ≤ ∑ l ∈ I, ∑ w ∈ S with taoTupleWeight w = l, liftCost w := by
      refine sum_le_sum fun l hl => sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => liftCost_nonneg u)
      intro w hw
      obtain ⟨hb, hk, he⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb, he.symm ▸ hl⟩, he⟩
    _ = ∑ w ∈ S, liftCost w := sum_fiberwise_of_maps_to
      (fun w h => (mem_filter.mp h).2) _
    _ ≤ ∑ w ∈ letterBox b k, liftCost w := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun u _ _ => liftCost_nonneg u)
    _ ≤ _ := letter_charge k b

theorem liftHead_square (k : ℕ) (hl : l ≤ b) (hb : 3 ^ n ≤ 2 ^ l) :
    (3 : ℝ) ^ n * ∑ y, (liftHead n k l y)^2 ≤ liftBudget k b l := by
  rw [mul_sum]
  unfold liftBudget
  rw [← sum_fiberwise_of_maps_to (s := liftRow k b l) (t := univ)
    (g := taoCor63SourceOffsetZMod n l) (fun _ _ => mem_univ _) liftCost]
  refine sum_le_sum fun y _ => ?_
  rw [lift_card hl]
  refine fiber_charge (k := k) (y := y) ?_ hb
  intro w hw
  obtain ⟨hs, he⟩ := mem_filter.mp hw
  obtain ⟨h₁, h₂⟩ := (mem_liftRow hl).mp hs
  exact ⟨h₁,h₂,he⟩

end CollatzConjecture.Ceiling.TritMixingLift

namespace CollatzConjecture.Ceiling.TritMixingLift
open Finset Filter Topology InvariantDensity TaoDensity
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ} {w h : List ℕ+}

variable {S : Finset (List ℕ+)}

noncomputable def liftSlice (n k l : ℕ) : ZMod (3 ^ n) → ℝ :=
  taoGatedSubmass (geom2PNatListPMF n) (fun w => liftGate k l (w.take k))
    (taoSection7OffsetZMod n)

/-- Split at a deterministic head length, retaining the exact head weight. -/
theorem lift_kernel (T k l : ℕ) (u : List ℕ+) :
    (geom2PNatListPMF T).map (fun v =>
      taoGatedOptionKey (liftGate k l) (fun w => taoSection7OffsetZMod (T+k) (w ++ v)) u) =
    taoOptionHeadTailKernel (taoSection6AmbientTailPMF k T l)
      (taoGatedOptionKey (liftGate k l) (taoCor63SourceOffsetZMod (T+k) l) u) := by
  by_cases hu : liftGate k l u
  · have hh (v : List ℕ+) : taoSection7OffsetZMod (T+k) (u ++ v) =
        taoCor63SourceOffsetZMod (T+k) l u +
          taoSection6AmbientTailEmbed k T l (taoSection7OffsetZMod T v) := by
      rw [taoSection6OffsetZMod_append_eq_head_add_ambientTail k T l u v hu.1 hu.2,
        taoSection7OffsetPrefix_eq_taoCor63SourceOffsetZMod (T+k) k l u hu.1 hu.2]
    simp only [taoGatedOptionKey, ite_eq_left hu, hh]
    dsimp only [taoOptionHeadTailKernel]
    unfold taoSection6AmbientTailPMF
    rw [syracPMF_eq_geom2PNatListPMF_map_taoSection7OffsetZMod, PMF.map_comp, PMF.map_comp]
    rfl
  · simp only [taoGatedOptionKey, ite_eq_right hu]
    exact PMF.map_const _ none

theorem lift_convolution (T k l : ℕ) :
    liftSlice (T+k) k l = taoZModRawConvolution (liftHead (T+k) k l)
      (fun z => (taoSection6AmbientTailPMF k T l z).toReal) := by
  let f := fun p : List ℕ+ × List ℕ+ =>
    taoGatedOptionKey (liftGate k l) (fun w => taoSection7OffsetZMod (T+k) (w ++ p.2)) p.1
  let g := fun w : List ℕ+ => (w.take k, w.drop k)
  have he : taoGatedOptionKey (fun w : List ℕ+ => liftGate k l (w.take k))
      (taoSection7OffsetZMod (T+k)) = f ∘ g := by
    funext w
    simp [taoGatedOptionKey, f, g]
  have hs : (geom2PNatListPMF (T+k)).map g =
      (geom2PNatListPMF k).bind fun u =>
        (geom2PNatListPMF T).map fun v => (u,v) := by
    rw [Nat.add_comm T k]
    exact geom2PNatListPMF_map_take_drop_eq k T
  have hc : (geom2PNatListPMF (T+k)).map (f ∘ g) =
      taoOptionHeadTailPMF
        (taoGatedOptionPMF (geom2PNatListPMF k) (liftGate k l)
          (taoCor63SourceOffsetZMod (T+k) l)) (taoSection6AmbientTailPMF k T l) := by
    rw [← PMF.map_comp, hs, PMF.map_bind]
    unfold taoOptionHeadTailPMF taoGatedOptionPMF
    rw [PMF.bind_map]
    congr 1
    funext u
    rw [PMF.map_comp]
    exact lift_kernel T k l u
  funext z
  unfold liftSlice taoGatedSubmass taoGatedOptionPMF
  rw [he, hc, taoOptionHeadTailPMF_apply_some_toReal_eq_rawConvolution]
  rfl

end CollatzConjecture.Ceiling.TritMixingLift

namespace CollatzConjecture.Ceiling.TritMixingLift
open Finset Filter Topology InvariantDensity TaoDensity
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ} {w h : List ℕ+}

variable {S : Finset (List ℕ+)}

/-- Retain the Fourier estimate separately so it can also be used with
future bounds on a modified tail. -/
theorem lift_scaled_square {τ : ZMod (3 ^ n) → ℝ} {D : ℝ} (k : ℕ)
    (hmn : m ≤ n) (hl : l ≤ b) (hb : 3 ^ n ≤ 2 ^ l) (hd : 0 ≤ D)
    (hf : ∀ ξ : ZMod (3 ^ n), ¬zmodThreePowMultiple n (n-m) ξ →
      ‖ZMod.dft (fun x => ((τ x : ℝ) : ℂ)) ξ‖ ≤ D) :
    taoZModPowOscillation m n (taoZModRawConvolution (liftHead n k l) τ) ^ 2 ≤
      D ^ 2 * liftBudget k b l := by
  refine (taoZModPowOscillation_rawConvolution_sq_le hmn (liftHead n k l) τ hd hf).trans ?_
  rw [mul_assoc, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (liftHead_square k hl hb) (sq_nonneg _)

theorem lift_slice_sq (hd : syracPMFPrimitivePolynomialDecayAt B C) (hC : 0 ≤ C)
    (hmn : m ≤ n) (hm : 9 * n ≤ 10 * m) (hk : k ≤ m)
    (hk' : 20 * (k - 1) ≤ 17 * n) (hk₀ : 0 < k) (hl : l ≤ b) (hb : 3 ^ n ≤ 2 ^ l) :
    (taoZModPowOscillation m n (liftSlice n k l)) ^ 2 ≤
      (taoSection6TailDecayDelta C B n) ^ 2 * liftBudget k b l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
  obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le' (hk.trans hmn)
  rw [lift_convolution]
  refine lift_scaled_square _ hmn hl hb (taoSection6TailDecayDelta_nonneg hC _ _) ?_
  intro ξ hξ
  exact hd.dft_taoSection6AmbientTailPMF_le hC hk hm hk' ξ hξ

end CollatzConjecture.Ceiling.TritMixingLift

namespace CollatzConjecture.Ceiling.TritMixingLift
open Finset Filter Topology InvariantDensity TaoDensity
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ} {w h : List ℕ+}

variable {S : Finset (List ℕ+)}

def liftLengths (n : ℕ) := (range (2 * n)).filter fun l => 3 ^ n ≤ 2 ^ l

def liftInside (n k : ℕ) (w : List ℕ+) := ∃ l ∈ liftLengths n, liftGate k l w

theorem liftInside_of_center (hn : 100 ≤ n) (hk : k = 17 * n / 20) (hw : w.length = k)
    (hc : |taoGeom2CenteredListWeight w| ≤ (n : ℝ) / 20) : liftInside n k w := by
  have ha : 84 * n ≤ 100 * k := by omega
  have hb : 20 * k ≤ 17 * n := by omega
  have ha' : 84 * (n : ℝ) ≤ 100 * k := by exact_mod_cast ha
  have hb' : 20 * (k : ℝ) ≤ 17 * n := by exact_mod_cast hb
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [taoGeom2CenteredListWeight, hw, abs_le] at hc
  refine ⟨taoTupleWeight w, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, hw, rfl⟩
  · exact_mod_cast (show (taoTupleWeight w : ℝ) < 2 * n by linarith)
  · have hh : 8 * n ≤ 5 * taoTupleWeight w := by
      exact_mod_cast (show 8 * (n : ℝ) ≤ 5 * taoTupleWeight w by linarith)
    apply le_of_pow_le_pow_left₀ (n := 5) (by omega) (by norm_num)
    rw [← pow_mul, mul_comm n, pow_mul, ← pow_mul (2 : ℕ), mul_comm (taoTupleWeight w)]
    calc
      _ ≤ ((2 : ℕ) ^ 8) ^ n := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) hh

theorem lift_outside (hn : 100 ≤ n) (hk : k = 17 * n / 20) :
    ((geom2PNatListPMF k).toOuterMeasure {w | ¬liftInside n k w}).toReal ≤
      2 * Real.exp (-(n : ℝ) / 12800) := by
  let p := geom2PNatListPMF k
  let E := {w : List ℕ+ | (n : ℝ) / 20 < |taoGeom2CenteredListWeight w|}
  let W := {w : List ℕ+ | w.length ≠ k}
  have hh : p.toOuterMeasure {w | ¬liftInside n k w} ≤ p.toOuterMeasure E := by
    refine le_trans (b := p.toOuterMeasure (W ∪ E)) (p.toOuterMeasure.mono ?_) ?_
    · intro w hw
      by_cases hw' : w.length = k
      · exact Or.inr (lt_of_not_ge fun h => hw (liftInside_of_center hn hk hw' h))
      · exact Or.inl hw'
    · refine (MeasureTheory.measure_union_le _ _).trans ?_
      rw [show p.toOuterMeasure W = 0 from geom2PNatListPMF_wrongLength_outerMeasure_zero k,
        zero_add]
  have hfin : p.toOuterMeasure E ≠ ⊤ := by
    have hu := (p.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
    exact ne_of_lt ((p.toOuterMeasure.mono (Set.subset_univ E)).trans_lt
      (hu.trans_lt ENNReal.one_lt_top))
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  refine (ENNReal.toReal_mono hfin hh).trans
    ((geom2PNatListPMF_centeredWeight_absTail_le_min (show 0 < k by omega)
      (show 0 < (n : ℝ) / 20 by positivity)).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp, neg_div, neg_le_neg_iff]
  apply le_min
  · have he : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
    rw [le_div_iff₀ (by positivity : 0 < 32 * (k : ℝ))]
    nlinarith
  · linarith

end CollatzConjecture.Ceiling.TritMixingLift

namespace CollatzConjecture.Ceiling.TritMixingLift
open Finset Filter Topology InvariantDensity TaoDensity
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ} {w h : List ℕ+}

variable {S : Finset (List ℕ+)}

theorem lift_sum_oscillation (hd : syracPMFPrimitivePolynomialDecayAt B C) (hC : 0 ≤ C)
    (hn : 100 ≤ n) (hmn : m ≤ n) (hm : 9 * n ≤ 10 * m) (hk : k = 17 * n / 20) :
    ∑ l ∈ liftLengths n, taoZModPowOscillation m n (liftSlice n k l) ≤
      2 * n * taoSection6TailDecayDelta C B n := by
  let δ := taoSection6TailDecayDelta C B n
  let f := fun l => taoZModPowOscillation m n (liftSlice n k l)
  have he : ∑ l ∈ liftLengths n, (f l) ^ 2 ≤ δ ^ 2 * (2 * n) := by
    calc
      _ ≤ ∑ l ∈ liftLengths n, δ ^ 2 * liftBudget k (2 * n) l := by
        refine sum_le_sum fun l hl => lift_slice_sq hd hC hmn hm (by omega)
          (by omega) (by omega) (mem_range.mp (mem_filter.mp hl).1).le (mem_filter.mp hl).2
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        refine (liftBudget_sum _ _ _).trans ?_
        have h₁ : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
        have h₂ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        linarith
  have hc : ((liftLengths n).card : ℝ) ≤ 2 * n := by
    exact_mod_cast (show (liftLengths n).card ≤ 2 * n from
      (card_filter_le _ _).trans (card_range _).le)
  have hg : (∑ l ∈ liftLengths n, f l) ^ 2 ≤
      ((liftLengths n).card : ℝ) * ∑ l ∈ liftLengths n, (f l)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (liftLengths n) (fun _ => (1 : ℝ)) f
  have hδ : 0 ≤ δ := taoSection6TailDecayDelta_nonneg hC _ _
  apply le_of_sq_le_sq _ (by change 0 ≤ 2 * (n : ℝ) * δ; positivity)
  exact hg.trans ((mul_le_mul hc he (by positivity) (by positivity)).trans (by
    change 2 * (n : ℝ) * (δ ^ 2 * (2 * (n : ℝ))) ≤ (2 * (n : ℝ) * δ)^2
    exact le_of_eq (by ring)))

end CollatzConjecture.Ceiling.TritMixingLift

namespace CollatzConjecture.Ceiling.TritMixingLift
open Finset Filter Topology InvariantDensity TaoDensity
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ} {w h : List ℕ+}

variable {S : Finset (List ℕ+)}

set_option maxHeartbeats 65000 in
theorem lift_union_oscillation (m n k : ℕ) :
    taoZModPowOscillation m n
      (taoGatedSubmass (geom2PNatListPMF n) (fun w => liftInside n k (w.take k))
        (taoSection7OffsetZMod n)) ≤
      ∑ l ∈ liftLengths n, taoZModPowOscillation m n (liftSlice n k l) := by
  have he : taoGatedSubmass (geom2PNatListPMF n) (fun w => liftInside n k (w.take k))
        (taoSection7OffsetZMod n) = fun y => ∑ l ∈ liftLengths n, liftSlice n k l y := by
    funext y
    refine taoGatedSubmass_finset_union_eq_sum (geom2PNatListPMF n) (liftLengths n)
      (fun l w => liftGate k l (w.take k)) (taoSection7OffsetZMod n) ?_ y
    intro i _ j _ hij w hw hw'
    exact hij (hw.2.symm.trans hw'.2)
  rw [he]
  have hr (y : ZMod (3 ^ n)) :=
    sum_coe_sort (liftLengths n) (fun l => liftSlice n k l y)
  rw [← funext hr, ← sum_coe_sort (liftLengths n)
    (fun l => taoZModPowOscillation m n (liftSlice n k l))]
  exact taoZModPowOscillation_sum_le_sum m n
    (fun l : ↥(liftLengths n) => liftSlice n k l.1)

set_option maxHeartbeats 65000 in
theorem lift_all_slices (hn : 100 ≤ n) (hmn : m ≤ n) (hk : k = 17 * n / 20) :
    syracFineScaleOscillation m n ≤
      (∑ l ∈ liftLengths n, taoZModPowOscillation m n (liftSlice n k l)) +
        4 * Real.exp (-(n : ℝ) / 12800) := by
  unfold syracFineScaleOscillation syracPMFMassVector
  rw [syracPMF_eq_geom2PNatListPMF_map_taoSection7OffsetZMod]
  refine (taoZModPowOscillation_map_le_gated_add_two_rejected (geom2PNatListPMF n)
    (fun w => liftInside n k (w.take k)) hmn (taoSection7OffsetZMod n)).trans ?_
  refine add_le_add (lift_union_oscillation m n k) ?_
  rw [taoGatedRejectedMass_eq_toOuterMeasure]
  have hv := lift_outside hn hk
  rw [← geom2PNatListPMF_map_take_eq_of_le (show k ≤ n by omega),
    PMF.toOuterMeasure_map_apply] at hv
  change ((geom2PNatListPMF n).toOuterMeasure {w | ¬liftInside n k (w.take k)}).toReal ≤ _ at hv
  exact (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2)).trans (by
    exact le_of_eq (by ring))

end CollatzConjecture.Ceiling.TritMixingLift

namespace CollatzConjecture.Ceiling.TritMixingLift
open Finset Filter Topology InvariantDensity TaoDensity
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ} {w h : List ℕ+}

variable {S : Finset (List ℕ+)}

theorem power_hop (hB : 0 < B) (hC : 0 ≤ C) (hm : 0 < m)
    (hj : 11 * m ≤ 10 * j) :
    C / (j : ℝ)^B + 10 * C / (j : ℝ)^B ≤ 10 * C / (m : ℝ)^B := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hj' : 11 * (m : ℝ) ≤ 10 * j := by exact_mod_cast hj
  have hj₀ : (0 : ℝ) < j := by linarith
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
  have he : 11 * (m : ℝ)^(b+1) ≤ 10 * (j : ℝ)^(b+1) := by
    rw [pow_succ', pow_succ' _ b, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul hj' (pow_le_pow_left₀ hm'.le (by linarith) _) (by positivity) (by positivity)
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  change (C + 10 * C) * (m : ℝ)^(b+1) ≤ 10 * C * (j : ℝ)^(b+1)
  linarith only [mul_le_mul_of_nonneg_right he hC]

/-- Geometric steps avoid the loss from adding n consecutive errors. -/
theorem geometric_mixing (hB : 0 < B) (hC : 0 ≤ C)
    (hd : ∀ n m : ℕ, 100 ≤ n → m ≤ n → 9 * n ≤ 10 * m →
      syracFineScaleOscillation m n ≤ C / (n : ℝ)^B) :
    syracFineScaleMixingAt B (max (10 * C) (2 * (100 : ℝ)^B)) := by
  rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num]
  apply syracFineScaleMixingAt_of_large_and_global
  intro n m hm hmn
  generalize he : n - m = r
  induction r using Nat.strong_induction_on generalizing m with
  | ind r ih =>
    by_cases hh : 9 * n ≤ 10 * m
    · refine (hd n m (by omega) hmn hh).trans ?_
      have hl : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      exact div_le_div₀ (by positivity) (by linarith) (by positivity)
        (pow_le_pow_left₀ hl.le (by exact_mod_cast hmn) _)
    · let j := (11 * m + 9) / 10
      have h₁ : m < j := by dsimp [j]; omega
      have h₂ : j ≤ n := by dsimp [j]; omega
      have h₃ : 11 * m ≤ 10 * j := by dsimp [j]; omega
      have h₄ : 9 * j ≤ 10 * m := by dsimp [j]; omega
      refine (syracFineScaleOscillation_le_add h₁.le h₂).trans ?_
      refine le_trans (add_le_add (hd j m (by omega) h₁.le h₄)
        (ih (n-j) (by omega) j (by omega : 100 ≤ j) h₂ rfl)) ?_
      exact power_hop hB hC (by omega) h₃

end CollatzConjecture.Ceiling.TritMixingLift

namespace CollatzConjecture.Ceiling.TritMixingLift
open Finset Filter Topology InvariantDensity TaoDensity
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ} {w h : List ℕ+}

variable {S : Finset (List ℕ+)}

theorem spectral_to_trits (hd : syracPMFPrimitivePolynomialDecayAt B C) (hC : 0 ≤ C)
    (hn : 100 ≤ n) (hmn : m ≤ n) (hm : 9 * n ≤ 10 * m) :
    syracFineScaleOscillation m n ≤
      2 * n * (C * 20 ^ B / (n : ℝ)^B) + 4 * Real.exp (-(n : ℝ) / 12800) :=
  (lift_all_slices hn hmn rfl).trans
    (add_le_add_left (lift_sum_oscillation hd hC hn hmn hm rfl) _)

noncomputable def liftCoefficient (B : ℕ) (C : ℝ) :=
  2 * (C * 20^(B+1)) + 4 * (B.factorial : ℝ) * 12800 ^ B

theorem lift_exponential (B n : ℕ) (hn : 0 < n) :
    Real.exp (-(n : ℝ) / 12800) ≤ (B.factorial : ℝ) * 12800 ^ B / (n : ℝ)^B := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he := Real.pow_div_factorial_le_exp ((n : ℝ) / 12800) (by positivity) B
  rw [neg_div, Real.exp_neg, ← one_div]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) he).trans ?_
  rw [div_pow]
  exact le_of_eq (by field_simp)

theorem one_power_loss (hd : syracPMFPrimitivePolynomialDecayAt (B+1) C)
    (hC : 0 ≤ C) (hB : 0 < B) :
    syracFineScaleMixingAt B (max (10 * liftCoefficient B C) (2 * 100 ^ B)) := by
  refine geometric_mixing hB (by unfold liftCoefficient; positivity) ?_
  intro n m hn hmn hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine (spectral_to_trits hd hC hn hmn hm).trans ?_
  unfold liftCoefficient
  rw [add_div, mul_assoc (4 : ℝ), mul_div_assoc 4]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (lift_exponential _ _ (by omega)) (by norm_num))
  rw [pow_succ (n : ℝ)]
  exact le_of_eq (by field_simp)

noncomputable def tritLiftConstant :=
  max (10 * liftCoefficient 6408 (explicitRenewalPrimitiveCoefficient : ℝ))
    (2 * 100 ^ 6408)

theorem trit_lift_mixing : syracFineScaleMixingAt 6408 tritLiftConstant :=
  one_power_loss (B := 6408) explicitRenewal_numericalPrimitiveDecay
    (Nat.cast_nonneg _) (by norm_num)

end CollatzConjecture.Ceiling.TritMixingLift

namespace CollatzConjecture.Ceiling.TritMixingLift
open Finset Filter Topology InvariantDensity TaoDensity
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

open TaoDensity

/-- The project interface from TaoNaturalDensity, with an arbitrary exponent. -/
theorem h_from_mixing (hd : syracFineScaleMixingAt B C) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ y ∈ range (3^n), |h n y - h m y| ≤ (3:ℝ)^n * (C / (m:ℝ)^B) := by
  refine le_trans (b := (3 : ℝ)^n * syracFineScaleOscillation m n) ?_
    (mul_le_mul_of_nonneg_left (hd n m hm hmn) (by positivity))
  unfold syracFineScaleOscillation taoZModPowOscillation
  rw [← sum_range_zmod n, mul_sum]
  refine le_of_eq (sum_congr rfl fun y _ => ?_)
  rw [zmodPowFiberSum_syracPMFMassVector_eq_projection hmn, taoZModThreeProjection_natCast]
  unfold h zmodPowFiberAverageScale
  rw [← abs_of_pos (show (0:ℝ) < 3^n by positivity), ← abs_mul,
    abs_of_pos (show (0:ℝ) < 3^n by positivity)]
  congr 1
  push_cast
  field_simp

theorem h_lift_osc (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ y ∈ range (3^n), |h n y - h m y| ≤ (3:ℝ)^n * (tritLiftConstant / (m:ℝ)^6408) :=
  h_from_mixing trit_lift_mixing hm hmn

theorem transfer_lift (hm : 1 ≤ m) (hmn : m ≤ n)
    (c : ZMod (3 ^ n) → ℝ) (A : ℝ) (hc : ∀ X, |c X| ≤ A) :
    |∑ X, c X * syracPMFMassVector n X
      - ∑ X, c X * (zmodPowFiberAverageScale m n *
          syracPMFMassVector m (taoZModThreeProjection hmn X))|
    ≤ A * (tritLiftConstant / (m : ℝ) ^ 6408) :=
  (TaoTransfer.syrac_fineScale_transfer hmn c A hc).trans
    (mul_le_mul_of_nonneg_left (trit_lift_mixing n m hm hmn) ((abs_nonneg _).trans (hc 0)))

end CollatzConjecture.Ceiling.TritMixingLift
