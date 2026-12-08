import Collatz.Community.Ledger.BranchEditTransport
import Collatz.Community.Ledger.PhysicalFirstHitTransfer
import Collatz.Ledger.CycleComparison
import Collatz.Ledger.FourfoldClockWitness

/-! A pointwise forward full-word edit obstruction with actual paths, automatic
heights, and a uniform near-cost consumer. No additional analytic hypothesis. -/


/-!
Concrete ordinary edit scripts on full natural-number words.  The adapter
groups adjacent keeps into common runs and preserves every unit edit, its
direction, both complete word lengths, and its original cost.
-/

namespace CollatzConjecture.ForwardWordScripts

open FullAlignmentDepth

/-- A complete ordinary unit-cost edit alignment.  Symbols have no size bound,
and either word may have an unmatched suffix of arbitrary length. -/
inductive EditScript : List ℕ → List ℕ → Type where
  | done : EditScript [] []
  | keep (a : ℕ) {w v : List ℕ} (tail : EditScript w v) :
      EditScript (a :: w) (a :: v)
  | substitute (a b : ℕ) {w v : List ℕ} (tail : EditScript w v) :
      EditScript (a :: w) (b :: v)
  | delete (a : ℕ) {w v : List ℕ} (tail : EditScript w v) :
      EditScript (a :: w) v
  | insert (b : ℕ) {w v : List ℕ} (tail : EditScript w v) :
      EditScript w (b :: v)

/-- Keeps are free; substitutions, deletions, and insertions each cost one. -/
def EditScript.cost {w v : List ℕ} : EditScript w v → ℕ
  | .done => 0
  | .keep _ tail => tail.cost
  | .substitute _ _ tail => tail.cost + 1
  | .delete _ tail => tail.cost + 1
  | .insert _ tail => tail.cost + 1

/-- Extend the first common run by one symbol. -/
def prependCommon : FullAlignmentDepth.Alignment → FullAlignmentDepth.Alignment
  | .terminal m => .terminal (m + 1)
  | .next m e a => .next (m + 1) e a

@[simp] theorem prependCommon_left (a : FullAlignmentDepth.Alignment) :
    (prependCommon a).left = a.left + 1 := by
  cases a with
  | terminal m => rfl
  | next m e a => simp only [prependCommon, FullAlignmentDepth.Alignment.left]; omega

@[simp] theorem prependCommon_right (a : FullAlignmentDepth.Alignment) :
    (prependCommon a).right = a.right + 1 := by
  cases a with
  | terminal m => rfl
  | next m e a => simp only [prependCommon, FullAlignmentDepth.Alignment.right]; omega

@[simp] theorem prependCommon_cost (a : FullAlignmentDepth.Alignment) :
    (prependCommon a).cost = a.cost := by
  cases a <;> rfl

/-- Convert every concrete script to its grouped full alignment.  An edit is
retained even when it is adjacent to another edit or lies after one word ends. -/
def EditScript.toShape {w v : List ℕ} : EditScript w v → FullAlignmentDepth.Alignment
  | .done => .terminal 0
  | .keep _ tail => prependCommon tail.toShape
  | .substitute _ _ tail => .next 0 .substitute tail.toShape
  | .delete _ tail => .next 0 .deleteLeft tail.toShape
  | .insert _ tail => .next 0 .insertRight tail.toShape

@[simp] theorem EditScript.toShape_left {w v : List ℕ} (s : EditScript w v) :
    s.toShape.left = w.length := by
  induction s <;>
    simp_all [EditScript.toShape, FullAlignmentDepth.Alignment.left, Move.left, Nat.add_comm]

@[simp] theorem EditScript.toShape_right {w v : List ℕ} (s : EditScript w v) :
    s.toShape.right = v.length := by
  induction s <;>
    simp_all [EditScript.toShape, FullAlignmentDepth.Alignment.right, Move.right, Nat.add_comm]

@[simp] theorem EditScript.toShape_cost {w v : List ℕ} (s : EditScript w v) :
    s.toShape.cost = s.cost := by
  induction s <;>
    simp_all [EditScript.toShape, FullAlignmentDepth.Alignment.cost, EditScript.cost]

/-- Actual equal forward subwords at every common run of the alignment.
The indices count symbols already consumed in the original full words. -/
def ForwardWordRuns (w v : List ℕ) : ℕ → ℕ → FullAlignmentDepth.Alignment → Prop
  | i, j, .terminal m =>
      i + m ≤ w.length ∧ j + m ≤ v.length ∧
        (w.drop i).take m = (v.drop j).take m
  | i, j, .next m e a =>
      (i + m ≤ w.length ∧ j + m ≤ v.length ∧
        (w.drop i).take m = (v.drop j).take m) ∧
      ForwardWordRuns w v (i + m + e.left) (j + m + e.right) a

/-- A relative version used only to prove the indexed-list adapter.  Its
extra edit bounds ensure that advancing the consumed indices never truncates
a missing symbol. -/
private def RelativeWordRuns : List ℕ → List ℕ → FullAlignmentDepth.Alignment → Prop
  | w, v, .terminal m =>
      m ≤ w.length ∧ m ≤ v.length ∧ w.take m = v.take m
  | w, v, .next m e a =>
      (m + e.left ≤ w.length ∧ m + e.right ≤ v.length ∧
        w.take m = v.take m) ∧
      RelativeWordRuns (w.drop (m + e.left)) (v.drop (m + e.right)) a

private theorem RelativeWordRuns.prepend {w v : List ℕ} {a : FullAlignmentDepth.Alignment}
    (h : RelativeWordRuns w v a) (c : ℕ) :
    RelativeWordRuns (c :: w) (c :: v) (prependCommon a) := by
  cases a with
  | terminal m =>
    simpa [RelativeWordRuns, prependCommon] using h
  | next m e a =>
    simpa [RelativeWordRuns, prependCommon, Nat.add_right_comm m 1] using h

private theorem EditScript.toShape_relative {w v : List ℕ} (s : EditScript w v) :
    RelativeWordRuns w v s.toShape := by
  induction s with
  | done => simp [EditScript.toShape, RelativeWordRuns]
  | keep c tail ih => exact RelativeWordRuns.prepend ih c
  | substitute c d tail ih =>
    simpa [EditScript.toShape, RelativeWordRuns, Move.left, Move.right] using ih
  | delete c tail ih =>
    simpa [EditScript.toShape, RelativeWordRuns, Move.left, Move.right] using ih
  | insert d tail ih =>
    simpa [EditScript.toShape, RelativeWordRuns, Move.left, Move.right] using ih

private theorem RelativeWordRuns.toForward {w v : List ℕ} (a : FullAlignmentDepth.Alignment)
    (i j : ℕ) (hi : i ≤ w.length) (hj : j ≤ v.length)
    (h : RelativeWordRuns (w.drop i) (v.drop j) a) :
    ForwardWordRuns w v i j a := by
  induction a generalizing i j with
  | terminal m =>
    obtain ⟨hmw, hmv, heq⟩ := h
    simp only [List.length_drop] at hmw hmv
    exact ⟨by omega, by omega, heq⟩
  | next m e a ih =>
    obtain ⟨⟨hmw, hmv, heq⟩, ht⟩ := h
    simp only [List.length_drop] at hmw hmv
    have hi' : i + m + e.left ≤ w.length := by omega
    have hj' : j + m + e.right ≤ v.length := by omega
    refine ⟨⟨by omega, by omega, heq⟩, ih _ _ hi' hj' ?_⟩
    simpa only [List.drop_drop, Nat.add_assoc] using ht

/-- Every full ordinary edit script supplies actual common-word certificates
at all paired consumed depths, including unequal depths and trailing edits. -/
theorem EditScript.toShape_runs {w v : List ℕ} (s : EditScript w v) :
    ForwardWordRuns w v 0 0 s.toShape := by
  exact RelativeWordRuns.toForward s.toShape 0 0 (by omega) (by omega)
    (by simpa using s.toShape_relative)

end CollatzConjecture.ForwardWordScripts


namespace CollatzConjecture.ForwardWordPhases

open Function FirstHitOddWords

set_option maxHeartbeats 2000000

def divisionStep (x a : ℕ) : ℕ := (3 * x + 1) / 2 ^ a

/-- Chronological odd phases; indices past the word remain at the endpoint. -/
def phase (w : List ℕ) (b i : ℕ) : ℕ := (w.take i).foldl divisionStep b

theorem phase_zero (w : List ℕ) (b : ℕ) : phase w b 0 = b := by simp [phase]

theorem phase_cons_succ (a : ℕ) (w : List ℕ) (b i : ℕ) :
    phase (a :: w) b (i + 1) = phase w (divisionStep b a) i := by simp [phase]

theorem divisionStep_eq {a x y : ℕ} (hs : 2 ^ a * y = 3 * x + 1) :
    divisionStep x a = y := by
  unfold divisionStep
  rw [← hs]
  exact Nat.mul_div_cancel_left y (by positivity)

theorem phase_add (w : List ℕ) (b i m : ℕ) :
    phase (w.drop i) (phase w b i) m = phase w b (i + m) := by
  simp only [phase, List.take_add, List.foldl_append]

theorem affineWord_take_drop {w : List ℕ} {b z : ℕ}
    (hw : AffineWord w b z) (i : ℕ) :
    AffineWord (w.take i) b (phase w b i) ∧
      AffineWord (w.drop i) (phase w b i) z := by
  induction hw generalizing i with
  | nil x => simp only [List.take_nil, List.drop_nil, phase, List.foldl_nil]; exact ⟨.nil x, .nil x⟩
  | @cons a w x y z hs ht ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, List.drop_zero, phase_zero]
      exact ⟨.nil x, .cons hs ht⟩
    | succ i =>
      obtain ⟨hp, hq⟩ := ih i
      have hphase : phase (a :: w) x (i + 1) = phase w y i := by
        rw [phase_cons_succ, divisionStep_eq hs]
      simpa only [List.take_succ_cons, List.drop_succ_cons, hphase] using
        And.intro (AffineWord.cons hs hp) hq

theorem prefix_affineWord {w : List ℕ} {b z : ℕ}
    (hw : AffineWord w b z) (i : ℕ) : AffineWord (w.take i) b (phase w b i) :=
  (affineWord_take_drop hw i).1

theorem suffix_affineWord {w : List ℕ} {b z : ℕ}
    (hw : AffineWord w b z) (i : ℕ) : AffineWord (w.drop i) (phase w b i) z :=
  (affineWord_take_drop hw i).2

theorem phase_length {w : List ℕ} {b z : ℕ} (hw : AffineWord w b z) :
    phase w b w.length = z := by
  have h := suffix_affineWord hw w.length
  simp only [List.drop_length] at h
  cases h
  rfl

theorem subword_affineWord {w : List ℕ} {b z : ℕ}
    (hw : AffineWord w b z) (i m : ℕ) :
    AffineWord ((w.drop i).take m) (phase w b i) (phase w b (i + m)) := by
  simpa only [phase_add] using prefix_affineWord (suffix_affineWord hw i) m

theorem phase_odd {w : List ℕ} {b z : ℕ} (hw : FirstHitWord z b w) (i : ℕ) :
    Odd (phase w b i) :=
  positive_affineWord_source_odd (suffix_affineWord hw.2.2.2.1 i)
    (fun a ha => hw.2.2.1 a (List.mem_of_mem_drop ha)) hw.2.1

theorem phase_pos {w : List ℕ} {b z : ℕ} (hw : FirstHitWord z b w) (i : ℕ) :
    0 < phase w b i := (phase_odd hw i).pos

theorem length_le_sum_of_positive {w : List ℕ} (hpos : ∀ a ∈ w, 0 < a) :
    w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := hpos a (by simp)
    have ht := ih (fun c hc => hpos c (by simp [hc]))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- The physical height bound follows from the actual affine prefix. -/
theorem phase_le {w : List ℕ} {b z : ℕ} (hw : FirstHitWord z b w) (i : ℕ) :
    phase w b i ≤ 2 ^ i * b := by
  have hpos : ∀ a ∈ w.take i, 0 < a :=
    fun a ha => hw.2.2.1 a (List.mem_of_mem_take ha)
  have hlen := length_le_sum_of_positive hpos
  have hbound := affineWord_mul_bound (prefix_affineWord hw.2.2.2.1 i) hw.1.pos
  have htwo : 2 ^ (w.take i).length * phase w b i ≤ 4 ^ (w.take i).length * b :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hlen)).trans hbound
  have hfour : (4 : ℕ) ^ (w.take i).length =
      2 ^ (w.take i).length * 2 ^ (w.take i).length := by rw [← mul_pow]; rfl
  rw [hfour, Nat.mul_assoc] at htwo
  have hh : phase w b i ≤ 2 ^ (w.take i).length * b :=
    Nat.le_of_mul_le_mul_left htwo (by positivity)
  apply hh.trans
  apply Nat.mul_le_mul_right b
  apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
  simp only [List.length_take]
  exact Nat.min_le_left _ _

/-- A common positive forward word forces a power-of-two difference at its start. -/
theorem common_run_start_difference_dvd {r : List ℕ} {x y x' y' : ℕ}
    (hpos : ∀ a ∈ r, 0 < a) (hr : AffineWord r x y) (hr' : AffineWord r x' y') :
    (2 : ℤ) ^ r.length ∣ (x : ℤ) - x' :=
  (pow_dvd_pow (2 : ℤ) (length_le_sum_of_positive hpos)).trans
    (affineWord_start_difference_dvd hr hr')

theorem common_subword_start_difference_dvd {z b u : ℕ} {w v : List ℕ} {i j m : ℕ}
    (hw : FirstHitWord z b w) (hv : FirstHitWord z u v)
    (hi : i + m ≤ w.length) (_hj : j + m ≤ v.length)
    (heq : (w.drop i).take m = (v.drop j).take m) :
    (2 : ℤ) ^ m ∣ (phase w b i : ℤ) - phase v u j := by
  have hlen : ((w.drop i).take m).length = m := by
    simp only [List.length_take, List.length_drop]
    omega
  have hpos : ∀ a ∈ (w.drop i).take m, 0 < a :=
    fun a ha => hw.2.2.1 a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
  have hside : AffineWord ((w.drop i).take m) (phase v u j) (phase v u (j + m)) := by
    rw [heq]
    exact subword_affineWord hv.2.2.2.1 j m
  simpa only [hlen] using common_run_start_difference_dvd hpos
    (subword_affineWord hw.2.2.2.1 i m) hside

theorem suffix_firstHitWord {z b : ℕ} {w : List ℕ}
    (hw : FirstHitWord z b w) (i : ℕ) : FirstHitWord z (phase w b i) (w.drop i) := by
  have hpos : ∀ a ∈ w.take i, 0 < a :=
    fun a ha => hw.2.2.1 a (List.mem_of_mem_take ha)
  have hpre : shortcutStep^[(w.take i).sum] b = phase w b i :=
    InitialSiblingMerger.shortcut_of_affineWord (prefix_affineWord hw.2.2.2.1 i) hpos
  refine ⟨phase_odd hw i, hw.2.1, ?_, suffix_affineWord hw.2.2.2.1 i, ?_⟩
  · exact fun a ha => hw.2.2.1 a (List.mem_of_mem_drop ha)
  · intro j hj hhit
    have hshort : j + (w.take i).sum < w.sum := by
      have hs := List.sum_take_add_sum_drop w i
      omega
    apply hw.2.2.2.2 (j + (w.take i).sum) hshort
    rw [iterate_add_apply, hpre]
    exact hhit

/-- Incompatible final odd gaps force the two actual first-hit paths to be
disjoint at every phase pair except their common final endpoint. -/
theorem no_earlier_cross_contact {z b u : ℕ} {w v p q : List ℕ} {a i j : ℕ}
    (hw : FirstHitWord z b w) (hv : FirstHitWord z u v)
    (hwlast : w = p ++ [1]) (hvlast : v = q ++ [a]) (ha : 3 ≤ a)
    (hi : i ≤ w.length) (hj : j ≤ v.length)
    (hbefore : i < w.length ∨ j < v.length) : phase w b i ≠ phase v u j := by
  intro hphase
  have hside : FirstHitWord z (phase w b i) (v.drop j) := by
    rw [hphase]
    exact suffix_firstHitWord hv j
  have heq := (suffix_firstHitWord hw i).word_unique hside
  have hlen := congrArg List.length heq
  simp only [List.length_drop] at hlen
  have hi' : i < w.length := by omega
  have hj' : j < v.length := by omega
  have hip : i ≤ p.length := by
    simpa only [hwlast, List.length_append, List.length_singleton, Nat.lt_succ_iff] using hi'
  have hjq : j ≤ q.length := by
    simpa only [hvlast, List.length_append, List.length_singleton, Nat.lt_succ_iff] using hj'
  have hlast := congrArg List.getLast? heq
  rw [hwlast, hvlast, List.drop_append_of_le_length hip,
    List.drop_append_of_le_length hjq] at hlast
  simp at hlast
  omega

theorem affineWord_append {p q : List ℕ} {b x z : ℕ}
    (hp : AffineWord p b x) (hq : AffineWord q x z) : AffineWord (p ++ q) b z := by
  induction hp with
  | nil => exact hq
  | cons hs _ ih => exact .cons hs (ih hq)

/-- A side word ending in exponent at least three really visits `4*z` exactly
two shortcut steps before its final target. -/
theorem side_visits_fourfold {z u : ℕ} {v q : List ℕ} {a : ℕ}
    (hv : FirstHitWord z u v) (hvlast : v = q ++ [a]) (ha : 3 ≤ a) :
    shortcutStep^[v.sum - 2] u = 4 * z := by
  have hprefix : AffineWord q u (phase v u q.length) := by
    have hh := prefix_affineWord hv.2.2.2.1 q.length
    simpa only [hvlast, List.take_append_length] using hh
  have htail : AffineWord [a] (phase v u q.length) z := by
    have hh := suffix_affineWord hv.2.2.2.1 q.length
    simpa only [hvlast, List.drop_append_length] using hh
  have hstep : 2 ^ a * z = 3 * phase v u q.length + 1 := by
    cases htail with
    | cons hs ht => cases ht; exact hs
  have hstep' : 2 ^ (a - 2) * (4 * z) = 3 * phase v u q.length + 1 := by
    calc
      _ = 2 ^ a * z := by
        have hp : (2 : ℕ) ^ a = 2 ^ (a - 2) * 4 := by
          calc
            _ = 2 ^ ((a - 2) + 2) := congrArg (fun t : ℕ => 2 ^ t) (by omega)
            _ = _ := by rw [pow_add]; norm_num
        rw [hp]
        ring
      _ = _ := hstep
  have hword : AffineWord (q ++ [a - 2]) u (4 * z) :=
    affineWord_append hprefix (.cons hstep' (.nil _))
  have hpos : ∀ c ∈ q ++ [a - 2], 0 < c := by
    intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact hv.2.2.1 c (by rw [hvlast]; exact List.mem_append_left _ hc)
    · omega
  have hh := InitialSiblingMerger.shortcut_of_affineWord hword hpos
  have hclock : (q ++ [a - 2]).sum = v.sum - 2 := by
    simp only [hvlast, List.sum_append, List.sum_singleton]
    omega
  simpa only [hclock] using hh

#print axioms phase_le
#print axioms common_subword_start_difference_dvd
#print axioms no_earlier_cross_contact
#print axioms side_visits_fourfold

end CollatzConjecture.ForwardWordPhases


namespace CollatzConjecture.ForwardEditBudget

open FirstHitOddWords ForwardWordPhases ForwardWordScripts
open FullAlignmentDepth

/-- A nonzero dyadic difference must fit inside the actual positive-height envelope. -/
theorem run_length_le {x y m R B : ℕ}
    (hx : x ≤ 2 ^ (R + B)) (hy : y ≤ 2 ^ (R + B)) (hne : x ≠ y)
    (hdiv : (2 : ℤ) ^ m ∣ (x : ℤ) - (y : ℤ)) : m ≤ R + B := by
  obtain ⟨q, hq⟩ := hdiv
  have hq0 : q ≠ 0 := by
    intro he
    rw [he, mul_zero] at hq
    exact hne (by exact_mod_cast (sub_eq_zero.mp hq))
  have hq1 : (1 : ℤ) ≤ |q| := by have := abs_pos.mpr hq0; omega
  have hpow : (2 : ℤ) ^ m ≤ |(x : ℤ) - (y : ℤ)| := by
    rw [hq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ m)]
    simpa using mul_le_mul_of_nonneg_left hq1 (by positivity : (0 : ℤ) ≤ 2 ^ m)
  have hx' : (x : ℤ) ≤ (2 : ℤ) ^ (R + B) := by exact_mod_cast hx
  have hy' : (y : ℤ) ≤ (2 : ℤ) ^ (R + B) := by exact_mod_cast hy
  have habs : |(x : ℤ) - (y : ℤ)| ≤ (2 : ℤ) ^ (R + B) := abs_le.mpr (by omega)
  have hh : (2 : ℕ) ^ m ≤ 2 ^ (R + B) := by exact_mod_cast hpow.trans habs
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hh

/-- Every positive matched run is bounded using its actual dyadic start
difference; a zero run remains valid at the common final endpoint. -/
theorem actual_head_bound
    {z b u B a i j m : ℕ} {w v p q : List ℕ}
    (hw : FirstHitWord z b w) (hv : FirstHitWord z u v)
    (hwlast : w = p ++ [1]) (hvlast : v = q ++ [a]) (ha : 3 ≤ a)
    (hb : b ≤ 2 ^ B) (hu : u ≤ 2 ^ B)
    (hi : i + m ≤ w.length) (hj : j + m ≤ v.length)
    (heq : (w.drop i).take m = (v.drop j).take m) : m ≤ max i j + B := by
  by_cases hm : m = 0
  · subst m
    omega
  have hne := no_earlier_cross_contact (i := i) (j := j) hw hv hwlast hvlast ha
    (by omega) (by omega) (Or.inl (by omega))
  have hdiv := common_subword_start_difference_dvd (i := i) (j := j) (m := m)
    hw hv hi hj heq
  apply run_length_le (R := max i j) (B := B) ?_ ?_ hne hdiv
  · calc
      phase w b i ≤ 2 ^ i * b := phase_le hw i
      _ ≤ 2 ^ i * 2 ^ B := Nat.mul_le_mul_left _ hb
      _ = 2 ^ (i + B) := by rw [pow_add]
      _ ≤ 2 ^ (max i j + B) := Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_right (le_max_left i j) B)
  · calc
      phase v u j ≤ 2 ^ j * u := phase_le hv j
      _ ≤ 2 ^ j * 2 ^ B := Nat.mul_le_mul_left _ hu
      _ = 2 ^ (j + B) := by rw [pow_add]
      _ ≤ 2 ^ (max i j + B) := Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_right (le_max_right i j) B)

/-- All run bounds are derived from actual first-hit words and the concrete
common chunks; no height, divisibility, or noncontact hypothesis is supplied. -/
theorem runBound_of_actual_runs
    {z b u B a : ℕ} {w v p q : List ℕ}
    (hw : FirstHitWord z b w) (hv : FirstHitWord z u v)
    (hwlast : w = p ++ [1]) (hvlast : v = q ++ [a]) (ha : 3 ≤ a)
    (hb : b ≤ 2 ^ B) (hu : u ≤ 2 ^ B)
    (shape : FullAlignmentDepth.Alignment) (i j : ℕ)
    (hruns : ForwardWordRuns w v i j shape) :
    RunBound 2 ((B : ℝ) + 1) i j shape := by
  induction shape generalizing i j with
  | terminal m =>
    obtain ⟨hi, hj, heq⟩ := hruns
    have hh := actual_head_bound hw hv hwlast hvlast ha hb hu hi hj heq
    have hhR : (m : ℝ) ≤ (max i j : ℕ) + (B : ℝ) := by exact_mod_cast hh
    rw [Nat.cast_max] at hhR
    simp only [RunBound]
    norm_num
    linarith
  | next m e shape ih =>
    obtain ⟨⟨hi, hj, heq⟩, ht⟩ := hruns
    have hh := actual_head_bound hw hv hwlast hvlast ha hb hu hi hj heq
    have hhR : (m : ℝ) ≤ (max i j : ℕ) + (B : ℝ) := by exact_mod_cast hh
    rw [Nat.cast_max] at hhR
    refine ⟨?_, ih _ _ ht⟩
    norm_num
    linarith

/-- A full ordinary edit script has a pointwise depth budget. Unit edits may
occur anywhere and all division exponents remain unrestricted. -/
theorem script_depth_budget
    {z b u B a K : ℕ} {w v p q : List ℕ}
    (hw : FirstHitWord z b w) (hv : FirstHitWord z u v)
    (hwlast : w = p ++ [1]) (hvlast : v = q ++ [a]) (ha : 3 ≤ a)
    (hb : b ≤ 2 ^ B) (hu : u ≤ 2 ^ B)
    (script : EditScript w v) (hK : script.cost ≤ K) :
    w.length + (B + 1) ≤ (B + 1) * 2 ^ (K + 1) ∧
      v.length + (B + 1) ≤ (B + 1) * 2 ^ (K + 1) := by
  have hr := runBound_of_actual_runs hw hv hwlast hvlast ha hb hu
    script.toShape 0 0 script.toShape_runs
  have hf := FullAlignmentDepth.finish_le_geometric script.toShape 0 0
    (show (1 : ℝ) ≤ 2 by norm_num)
    (show (1 : ℝ) ≤ (B : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) B]) hr
  have hcost : script.toShape.cost ≤ K := by simpa using hK
  have hg := FullAlignmentDepth.geometric_mono
    (show (0 : ℝ) ≤ 2 by norm_num)
    (show (0 : ℝ) ≤ (B : ℝ) + 1 by positivity)
    (Nat.add_le_add_right hcost 1)
  have hmax : (max w.length v.length : ℝ) ≤
      FullAlignmentDepth.geometric 2 ((B : ℝ) + 1) (K + 1) := by
    have hf' : (max w.length v.length : ℝ) ≤
        FullAlignmentDepth.geometric 2 ((B : ℝ) + 1) (script.toShape.cost + 1) := by
      simpa [FullAlignmentDepth.Alignment.finish] using hf
    exact hf'.trans hg
  rw [FullAlignmentDepth.geometric_closed (by norm_num : (1 : ℝ) < 2)] at hmax
  norm_num only [sub_self, Nat.cast_ofNat, sub_zero, div_one] at hmax
  have hsum : (max w.length v.length : ℝ) + ((B : ℝ) + 1) ≤
      ((B : ℝ) + 1) * (2 : ℝ) ^ (K + 1) := by nlinarith only [hmax]
  have hsumN : max w.length v.length + (B + 1) ≤ (B + 1) * 2 ^ (K + 1) := by
    exact_mod_cast hsum
  exact ⟨(Nat.add_le_add_right (le_max_left _ _) _).trans hsumN,
    (Nat.add_le_add_right (le_max_right _ _) _).trans hsumN⟩

/-- Equivalent depth bounds in the requested factored form. -/
theorem script_depth_bound
    {z b u B a K : ℕ} {w v p q : List ℕ}
    (hw : FirstHitWord z b w) (hv : FirstHitWord z u v)
    (hwlast : w = p ++ [1]) (hvlast : v = q ++ [a]) (ha : 3 ≤ a)
    (hb : b ≤ 2 ^ B) (hu : u ≤ 2 ^ B)
    (script : EditScript w v) (hK : script.cost ≤ K) :
    w.length ≤ (B + 1) * (2 ^ (K + 1) - 1) ∧
      v.length ≤ (B + 1) * (2 ^ (K + 1) - 1) := by
  obtain ⟨hwB, hvB⟩ := script_depth_budget hw hv hwlast hvlast ha hb hu script hK
  have hp : 0 < (2 : ℕ) ^ (K + 1) := by positivity
  have he : (B + 1) * 2 ^ (K + 1) =
      (B + 1) * (2 ^ (K + 1) - 1) + (B + 1) := by
    have hs : 2 ^ (K + 1) = (2 ^ (K + 1) - 1) + 1 := by omega
    conv_lhs => rw [hs]
    ring
  rw [he] at hwB hvB
  exact ⟨by omega, by omega⟩

/-- A high common endpoint forces a large edit budget relative to both origins.
Endpoint growth is derived from the actual old first-hit word. -/
theorem height_edit_budget
    {z b u B a K H : ℕ} {w v p q : List ℕ}
    (hw : FirstHitWord z b w) (hv : FirstHitWord z u v)
    (hwlast : w = p ++ [1]) (hvlast : v = q ++ [a]) (ha : 3 ≤ a)
    (hb : b ≤ 2 ^ B) (hu : u ≤ 2 ^ B)
    (script : EditScript w v) (hK : script.cost ≤ K) (hz : 2 ^ H ≤ z) :
    H + 1 ≤ (B + 1) * 2 ^ (K + 1) := by
  have hdepth := (script_depth_budget hw hv hwlast hvlast ha hb hu script hK).1
  have hzle : z ≤ 2 ^ w.length * b := by
    simpa only [phase_length hw.2.2.2.1] using phase_le hw w.length
  have hpower : 2 ^ H ≤ (2 : ℕ) ^ (w.length + B) := by
    calc
      _ ≤ z := hz
      _ ≤ 2 ^ w.length * b := hzle
      _ ≤ 2 ^ w.length * 2 ^ B := Nat.mul_le_mul_left _ hb
      _ = _ := by rw [pow_add]
  have hH : H ≤ w.length + B :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpower
  omega

#print axioms run_length_le
#print axioms actual_head_bound
#print axioms runBound_of_actual_runs
#print axioms script_depth_budget
#print axioms script_depth_bound
#print axioms height_edit_budget

end CollatzConjecture.ForwardEditBudget


/-!
# An explicit threshold for sparse edits between two small sources

This arithmetic module consumes the separately proved forward-alignment
height budget. It assumes no Collatz or analytic estimate.
-/

namespace CollatzConjecture.SparseEditThreshold

def sourceExponent (B0 H : ℕ) : ℕ :=
  B0 + 4 * (Nat.log2 H / 4 + 1)

def horizonThreshold (B0 K0 : ℕ) : ℕ :=
  2 ^ (4 * (B0 + K0 + 8))

theorem logarithmic_window {H : ℕ} (hH : 0 < H) :
    2 ^ (4 * (Nat.log2 H / 4)) ≤ H ∧
      H < 2 ^ (4 * (Nat.log2 H / 4 + 1)) := by
  constructor
  · exact (Nat.le_log2 hH.ne').mp (by omega)
  · exact (Nat.log2_lt hH.ne').mp (by omega)

/-- The same dyadic exponent bounds the fixed anchor and every linearly
bounded visitor, with no estimate on the word's depth. -/
theorem source_bounds {b C u B0 H : ℕ} (hH : 0 < H)
    (hb : b ≤ 2 ^ B0) (hC : C ≤ 2 ^ B0) (hu : u ≤ C * H) :
    b ≤ 2 ^ sourceExponent B0 H ∧ u ≤ 2 ^ sourceExponent B0 H := by
  have hwindow := (logarithmic_window hH).2.le
  constructor
  · exact hb.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (by unfold sourceExponent; omega))
  · calc
      u ≤ C * H := hu
      _ ≤ 2 ^ B0 * 2 ^ (4 * (Nat.log2 H / 4 + 1)) := Nat.mul_le_mul hC hwindow
      _ = _ := by rw [← pow_add]; rfl

theorem five_mul_le_two_pow_twice {k : ℕ} (hk : 2 ≤ k) :
    5 * k ≤ (2 : ℕ) ^ (2 * k) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction r with
  | zero => norm_num
  | succ r ih =>
    have he : 2 * (2 + (r + 1)) = 2 * (2 + r) + 2 := by omega
    rw [he, pow_add]
    norm_num
    omega

/-- At the explicit threshold, a logarithmic-quarter edit budget is too
small to satisfy the actual forward-alignment height inequality. -/
theorem sparse_budget_lt {B0 K0 H K : ℕ}
    (hH : horizonThreshold B0 K0 ≤ H)
    (hK : K ≤ K0 + Nat.log2 H / 4) :
    (sourceExponent B0 H + 1) * 2 ^ (K + 1) < H + 1 := by
  have hHpos : 0 < H := lt_of_lt_of_le (by unfold horizonThreshold; positivity) hH
  have hlog : 4 * (B0 + K0 + 8) ≤ Nat.log2 H :=
    (Nat.le_log2 hHpos.ne').mpr hH
  let k := Nat.log2 H / 4
  have hk : B0 + K0 + 8 ≤ k := by dsimp [k]; omega
  have hk2 : 2 ≤ k := by omega
  have hfactor : sourceExponent B0 H + 1 ≤ 5 * k := by
    dsimp [sourceExponent, k]
    dsimp [k] at hk
    omega
  have hfactorpow : sourceExponent B0 H + 1 ≤ 2 ^ (2 * k) :=
    hfactor.trans (five_mul_le_two_pow_twice hk2)
  have hcost : K + 1 ≤ 2 * k - 2 := by dsimp [k] at *; omega
  have hcostpow : (2 : ℕ) ^ (K + 1) ≤ 2 ^ (2 * k - 2) :=
    Nat.pow_le_pow_right (by decide) hcost
  have hwindow : (2 : ℕ) ^ (4 * k) ≤ H := (logarithmic_window hHpos).1
  calc
    (sourceExponent B0 H + 1) * 2 ^ (K + 1) ≤
        2 ^ (2 * k) * 2 ^ (2 * k - 2) := Nat.mul_le_mul hfactorpow hcostpow
    _ = 2 ^ (4 * k - 2) := by rw [← pow_add]; congr 1; omega
    _ < 2 ^ (4 * k) := Nat.pow_lt_pow_right (by decide) (by omega)
    _ ≤ H := hwindow
    _ < H + 1 := Nat.lt_succ_self H

theorem no_sparse_budget {B0 K0 H K : ℕ}
    (hH : horizonThreshold B0 K0 ≤ H)
    (hK : K ≤ K0 + Nat.log2 H / 4)
    (hbudget : H + 1 ≤ (sourceExponent B0 H + 1) * 2 ^ (K + 1)) : False :=
  (not_lt_of_ge hbudget) (sparse_budget_lt hH hK)

/-- A source-independent existential form of the explicit arithmetic threshold. -/
theorem exists_uniform_threshold (b C K0 : ℕ) :
    ∃ B0 H0 : ℕ, b ≤ 2 ^ B0 ∧ C ≤ 2 ^ B0 ∧
      H0 = horizonThreshold B0 K0 ∧
      ∀ H K u : ℕ, H0 ≤ H → u ≤ C * H → K ≤ K0 + Nat.log2 H / 4 →
        b ≤ 2 ^ sourceExponent B0 H ∧ u ≤ 2 ^ sourceExponent B0 H ∧
        (sourceExponent B0 H + 1) * 2 ^ (K + 1) < H + 1 := by
  let B0 := max b C
  have hb : b ≤ 2 ^ B0 := (le_max_left b C).trans (Nat.lt_two_pow_self (n := B0)).le
  have hC : C ≤ 2 ^ B0 := (le_max_right b C).trans (Nat.lt_two_pow_self (n := B0)).le
  refine ⟨B0, horizonThreshold B0 K0, hb, hC, rfl, ?_⟩
  intro H K u hH hu hK
  have hHpos : 0 < H := lt_of_lt_of_le (by unfold horizonThreshold; positivity) hH
  obtain ⟨hb', hu'⟩ := source_bounds hHpos hb hC hu
  exact ⟨hb', hu', sparse_budget_lt hH hK⟩

#print axioms sparse_budget_lt
#print axioms source_bounds
#print axioms exists_uniform_threshold

end CollatzConjecture.SparseEditThreshold


/-!
The exact shortcut slope of a positive affine word.  Each gap contributes
one odd shortcut input, followed by the prescribed number of even inputs.
The resulting slope is derived from the actual shortcut trajectory.
-/

namespace CollatzConjecture.ForwardWordSlope

open Function

private theorem shortcut_double (y : ℕ) : shortcutStep (2 * y) = y := by
  rw [shortcutStep, ite_eq_left (even_two_mul y)]
  omega

/-- A complete block of halvings contributes no ternary slope factor. -/
theorem shortcutSlope_halving (k y : ℕ) :
    shortcutSlope k (2 ^ k * y) = 1 := by
  induction k with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    rw [pow_succ,
      show 2 ^ k * 2 * y = 2 * (2 ^ k * y) by ring,
      shortcutSlope, ite_eq_left (even_two_mul _), shortcut_double, ih]

/-- Every positive affine gap contributes exactly one factor of three. -/
theorem shortcutSlope_affine_step {a x y : ℕ} (ha : 0 < a)
    (hstep : 2 ^ a * y = 3 * x + 1) : shortcutSlope a x = 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hpair : 2 * (2 ^ k * y) = 3 * x + 1 := by
    rw [← hstep, pow_succ]
    ring
  have hx : ¬Even x := by rw [Nat.even_iff]; omega
  have hfirst : shortcutStep x = 2 ^ k * y := by
    rw [shortcutStep, ite_eq_right hx]
    omega
  rw [shortcutSlope, ite_eq_right hx, hfirst, shortcutSlope_halving]

/-- The actual shortcut slope of a positive affine word is determined by
its number of gaps; no assumed odd-input count is needed. -/
theorem shortcutSlope_affineWord {w : List ℕ} {b z : ℕ}
    (hw : AffineWord w b z) (hpos : ∀ a ∈ w, 0 < a) :
    shortcutSlope w.sum b = 3 ^ w.length := by
  induction hw with
  | nil => simp [shortcutSlope]
  | @cons a w b y z hstep htail ih =>
    have ha : 0 < a := hpos a (by simp)
    have hpos' : ∀ c ∈ w, 0 < c := fun c hc =>
      hpos c (List.mem_cons_of_mem a hc)
    rw [List.sum_cons, shortcutSlope_add,
      shortcutSlope_affine_step ha hstep,
      InitialSiblingMerger.shortcut_of_affine_step ha hstep,
      ih hpos', List.length_cons, pow_succ]
    exact Nat.mul_comm _ _

/-- Canonical first-hit words inherit the exact trajectory slope. -/
theorem shortcutSlope_firstHitWord {w : List ℕ} {b z : ℕ}
    (hw : FirstHitOddWords.FirstHitWord z b w) :
    shortcutSlope w.sum b = 3 ^ w.length :=
  shortcutSlope_affineWord hw.2.2.2.1 hw.2.2.1

end CollatzConjecture.ForwardWordSlope


/-!
An actual common unbounded target turns a near-critical word-cost bound into
a linear source-height bound.  The published uniform correction estimate is
used through its public common-hit comparison theorem.
-/

namespace CollatzConjecture.NearCostSource

/-- The excess shortcut clock after accounting for the change in odd depth. -/
noncomputable def delta (w v : List ℕ) : ℝ :=
  ((v.sum : ℝ) - w.sum) - ((v.length : ℝ) - w.length) * Real.logb 2 3

/-- The published uniform bound on accumulated shortcut correction. -/
noncomputable def correctionBound : ℝ := 300 * (99 / 50 : ℝ) ^ 10

/-- The normalized parity drift is the actual positive word's length and sum. -/
theorem drift_eq_word {b z : ℕ} {w : List ℕ}
    (hw : FirstHitOddWords.FirstHitWord z b w) :
    shortcutParityDrift w.sum b =
      (w.length : ℝ) * Real.log 3 - (w.sum : ℝ) * Real.log 2 := by
  rw [shortcutParityDrift, ForwardWordSlope.shortcutSlope_firstHitWord hw,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

/-- The word excess is exactly the difference in actual normalized drifts. -/
theorem drift_sub_eq_delta {b u z : ℕ} {w v : List ℕ}
    (hw : FirstHitOddWords.FirstHitWord z b w)
    (hv : FirstHitOddWords.FirstHitWord z u v) :
    shortcutParityDrift w.sum b - shortcutParityDrift v.sum u =
      delta w v * Real.log 2 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [drift_eq_word hw, drift_eq_word hv, delta, Real.logb]
  field_simp [hlog]
  ring

/-- A logarithmic near-cost bound gives a linear bound in the target-height
parameter, uniformly in the words, gap sizes, and endpoint. -/
theorem near_cost_source_bound {H b u z : ℕ} {w v : List ℕ} {c : ℝ}
    (hH : 1 ≤ H)
    (hw : FirstHitOddWords.FirstHitWord z b w)
    (hv : FirstHitOddWords.FirstHitWord z u v)
    (hz : HasUnboundedOrbit z)
    (hDelta : delta w v ≤ Real.logb 2 (H : ℝ) + c) :
    (u : ℝ) ≤ (b : ℝ) * Real.exp correctionBound * (2 : ℝ) ^ c * (H : ℝ) := by
  have hb : 0 < b := hw.1.pos
  have hu : 0 < u := hv.1.pos
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hHR : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcomp := abs_shortcut_common_hit_clock_sub_log_ratio_le hb hu hz hw.hit hv.hit
  rw [drift_sub_eq_delta hw hv] at hcomp
  have hclock : Real.log ((u : ℝ) / b) ≤ delta w v * Real.log 2 + correctionBound := by
    have hh := (abs_le.mp hcomp).1
    dsimp [correctionBound]
    linarith only [hh]
  have hmul := mul_le_mul_of_nonneg_right hDelta hlog2.le
  have hlogH : Real.logb 2 (H : ℝ) * Real.log 2 = Real.log (H : ℝ) := by
    rw [Real.logb, div_mul_cancel₀ _ hlog2.ne']
  rw [add_mul, hlogH] at hmul
  have hlog : Real.log ((u : ℝ) / b) ≤
      Real.log (H : ℝ) + c * Real.log 2 + correctionBound := by
    linarith only [hclock, hmul]
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos huR hbR)] at hexp
  have heq : Real.exp (Real.log (H : ℝ) + c * Real.log 2 + correctionBound) =
      Real.exp correctionBound * (2 : ℝ) ^ c * (H : ℝ) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hHR,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm c (Real.log 2)]
    ring
  rw [heq] at hexp
  have hh := (div_le_iff₀ hbR).mp hexp
  nlinarith only [hh]

/-- For each fixed old source and additive near-cost allowance, a single
positive natural constant bounds every alternative source by `C * H`. -/
theorem exists_source_constant (b : ℕ) (hb : 0 < b) (c : ℝ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (H u z : ℕ) (w v : List ℕ),
        1 ≤ H →
        FirstHitOddWords.FirstHitWord z b w →
        FirstHitOddWords.FirstHitWord z u v →
        HasUnboundedOrbit z →
        delta w v ≤ Real.logb 2 (H : ℝ) + c → u ≤ C * H := by
  let A : ℝ := (b : ℝ) * Real.exp correctionBound * (2 : ℝ) ^ c
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨⌈A⌉₊, Nat.ceil_pos.mpr hA, ?_⟩
  intro H u z w v hH hw hv hz hDelta
  have hsource := near_cost_source_bound hH hw hv hz hDelta
  change (u : ℝ) ≤ A * (H : ℝ) at hsource
  have hceil : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
  have hh := hsource.trans (mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg H))
  exact_mod_cast hh

end CollatzConjecture.NearCostSource


namespace CollatzConjecture.SparseForwardSplice

open FirstHitOddWords ForwardWordScripts

/-- All actual full-word forward splice scripts in the stated sparse-edit
class. Neither depths nor the gap alphabet have a bound. -/
def sourceGrammar (b C K0 H z : ℕ) : Prop :=
  2 ^ H ≤ z ∧ ∃ (u a : ℕ) (p q : List ℕ),
    3 ≤ a ∧ u ≤ C * H ∧
    FirstHitWord z b (p ++ [1]) ∧ FirstHitWord z u (q ++ [a]) ∧
    ∃ script : EditScript (p ++ [1]) (q ++ [a]),
      script.cost ≤ K0 + Nat.log2 H / 4

def sourceThreshold (b C K0 : ℕ) : ℕ :=
  SparseEditThreshold.horizonThreshold (max b C) K0

/-- The entire grammar is empty above the explicit threshold. All source,
word, matching, first-contact and phase-height facts are actual certificates. -/
theorem no_sourceGrammar {b C K0 H z : ℕ}
    (hH : sourceThreshold b C K0 ≤ H) : ¬sourceGrammar b C K0 H z := by
  rintro ⟨hz,u,a,p,q,ha,hu,hw,hv,script,hK⟩
  let B0 := max b C
  have hb0 : b ≤ 2 ^ B0 :=
    (le_max_left b C).trans (Nat.lt_two_pow_self (n:=B0)).le
  have hC0 : C ≤ 2 ^ B0 :=
    (le_max_right b C).trans (Nat.lt_two_pow_self (n:=B0)).le
  have hHpos : 0 < H := lt_of_lt_of_le
    (by unfold sourceThreshold SparseEditThreshold.horizonThreshold; positivity) hH
  obtain ⟨hb,hu'⟩ := SparseEditThreshold.source_bounds hHpos hb0 hC0 hu
  have hbudget := ForwardEditBudget.height_edit_budget hw hv rfl rfl ha hb hu'
    script le_rfl hz
  exact SparseEditThreshold.no_sparse_budget hH hK hbudget

/-- No favorable sublist is selected: the complete candidate family in any
finite high-record sample has zero members above the uniform threshold. -/
noncomputable def sourceCoverage (b C K0 H : ℕ) (S : Finset ℕ) : Finset ℕ := by
  classical
  exact S.filter (sourceGrammar b C K0 H)

theorem source_coverage_zero {b C K0 H : ℕ}
    (hH : sourceThreshold b C K0 ≤ H) (S : Finset ℕ) :
    (sourceCoverage b C K0 H S).card = 0 := by
  classical
  unfold sourceCoverage
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact no_sourceGrammar hH (Finset.mem_filter.mp hz).2

#print axioms no_sourceGrammar
#print axioms source_coverage_zero

end CollatzConjecture.SparseForwardSplice


namespace CollatzConjecture.SparseForwardSplice

open FirstHitOddWords ForwardWordScripts

/-- The actual near-cost target in an exponential height window, restricted
only by the explicit full-word edit grammar. No source bound is assumed here. -/
def nearCostGrammar (b : ℕ) (c : ℝ) (K0 H z : ℕ) : Prop :=
  Real.exp (H : ℝ) ≤ (z : ℝ) ∧ ∃ (u a : ℕ) (p q : List ℕ),
    3 ≤ a ∧ FirstHitWord z b (p ++ [1]) ∧ FirstHitWord z u (q ++ [a]) ∧
    NearCostSource.delta (p ++ [1]) (q ++ [a]) ≤ Real.logb 2 H + c ∧
    ∃ script : EditScript (p ++ [1]) (q ++ [a]),
      script.cost ≤ K0 + Nat.log2 H / 4

theorem dyadic_height_of_exp_height {H z : ℕ}
    (hz : Real.exp (H : ℝ) ≤ (z : ℝ)) : 2 ^ H ≤ z := by
  have hzpos : (0 : ℝ) < z := (Real.exp_pos _).trans_le hz
  have hlogz := Real.log_le_log (Real.exp_pos (H : ℝ)) hz
  rw [Real.log_exp] at hlogz
  have hlog2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hpow : (2 : ℝ) ^ H ≤ (z : ℝ) := by
    apply (Real.log_le_log_iff (by positivity) hzpos).mp
    rw [Real.log_pow]
    have := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg H)
    nlinarith
  exact_mod_cast hpow

/-- Every near-cost certificate on an escaping ray belongs to the already
settled linear-source grammar, with one constant independent of H and z. -/
theorem exists_near_cost_threshold (b : ℕ) (hb : 0 < b) (c : ℝ) (K0 : ℕ) :
    ∃ H0 : ℕ, 0 < H0 ∧ ∀ H : ℕ, H0 ≤ H → ∀ z : ℕ,
      HasUnboundedOrbit z → ¬nearCostGrammar b c K0 H z := by
  obtain ⟨C,_hC,hsource⟩ := NearCostSource.exists_source_constant b hb c
  refine ⟨sourceThreshold b C K0,?_,?_⟩
  · unfold sourceThreshold SparseEditThreshold.horizonThreshold
    positivity
  · intro H hH z hz
    rintro ⟨hheight,u,a,p,q,ha,hw,hv,hdelta,script,hK⟩
    have hHone : 1 ≤ H := by
      have hp : 0 < sourceThreshold b C K0 := by
        unfold sourceThreshold SparseEditThreshold.horizonThreshold
        positivity
      omega
    have hu := hsource H u z (p ++ [1]) (q ++ [a]) hHone hw hv hz hdelta
    apply no_sourceGrammar hH
    exact ⟨dyadic_height_of_exp_height hheight,u,a,p,q,ha,hu,hw,hv,script,hK⟩

noncomputable def nearCoverage (b : ℕ) (c : ℝ) (K0 H : ℕ) (S : Finset ℕ) : Finset ℕ := by
  classical
  exact S.filter (nearCostGrammar b c K0 H)

/-- The entire late-record candidate sample has zero coverage by this
grammar, rather than a selected sublist or a finite collection of failed searches. -/
theorem exists_uniform_zero_near_coverage (b : ℕ) (hb : 0 < b) (c : ℝ) (K0 : ℕ) :
    ∃ H0 : ℕ, 0 < H0 ∧ ∀ H : ℕ, H0 ≤ H → ∀ S : Finset ℕ,
      (∀ z ∈ S, HasUnboundedOrbit z) → (nearCoverage b c K0 H S).card = 0 := by
  obtain ⟨H0,hH0,hno⟩ := exists_near_cost_threshold b hb c K0
  refine ⟨H0,hH0,?_⟩
  intro H hH S hescape
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hzS,hzNear⟩ := Finset.mem_filter.mp hz
  exact hno H hH z (hescape z hzS) hzNear

#print axioms dyadic_height_of_exp_height
#print axioms exists_near_cost_threshold
#print axioms exists_uniform_zero_near_coverage

end CollatzConjecture.SparseForwardSplice


namespace CollatzConjecture.ForwardEditExamples

open Function FirstHitOddWords

/-- The old depth-one path `3 -> 5`. -/
theorem three_to_five : FirstHitWord 5 3 [1] := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro a ha
    simp at ha
    omega
  · exact .cons (by decide) (.nil _)
  · intro j hj
    norm_num only [List.sum_cons, List.sum_nil] at hj
    interval_cases j
    decide

/-- The side depth-two path `17 -> 13 -> 5`, whose final gap is three. -/
theorem seventeen_to_five : FirstHitWord 5 17 [2, 3] := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro a ha
    simp at ha
    omega
  · exact .cons (y := 13) (by decide) (.cons (by decide) (.nil _))
  · intro j hj
    norm_num only [List.sum_cons, List.sum_nil] at hj
    interval_cases j <;> decide

/-- The old two-gap path `7 -> 11 -> 17`. -/
theorem seven_to_seventeen : FirstHitWord 17 7 [1, 1] := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro a ha
    simp at ha
    omega
  · exact .cons (y := 11) (by decide) (.cons (by decide) (.nil _))
  · intro j hj
    norm_num only [List.sum_cons, List.sum_nil] at hj
    interval_cases j <;> decide

/-- The side path `483 -> 725 -> 17` shares its first gap with the old path. -/
theorem four_eighty_three_to_seventeen : FirstHitWord 17 483 [1, 7] := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro a ha
    simp at ha
    omega
  · exact .cons (y := 725) (by decide) (.cons (by decide) (.nil _))
  · intro j hj
    norm_num only [List.sum_cons, List.sum_nil] at hj
    interval_cases j <;> decide

theorem seventeen_visits_twenty : shortcutStep^[3] 17 = 20 := by decide
theorem four_eighty_three_visits_sixty_eight : shortcutStep^[6] 483 = 68 := by decide

private theorem shortcut_double (y : ℕ) : shortcutStep (2 * y) = y := by
  rw [shortcutStep, ite_eq_left (even_two_mul y)]
  omega

private theorem shortcut_halving_prefix (r b y : ℕ) :
    shortcutStep^[r] (2 ^ (r + b) * y) = 2 ^ b * y := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iterate_succ_apply, show r + 1 + b = (r + b) + 1 by omega, pow_succ,
      show 2 ^ (r + b) * 2 * y = 2 * (2 ^ (r + b) * y) by ring, shortcut_double, ih]

private theorem shortcut_affine_prefix {a x y j : ℕ}
    (hx : Odd x) (ha : 0 < a) (hs : 2 ^ a * y = 3 * x + 1)
    (hj : 0 < j) (hja : j ≤ a) : shortcutStep^[j] x = 2 ^ (a - j) * y := by
  have hp : (2 : ℕ) ^ a = 2 * 2 ^ (a - 1) := by
    calc
      _ = 2 ^ ((a - 1) + 1) := congrArg (fun t : ℕ => 2 ^ t) (by omega)
      _ = _ := by rw [pow_succ]; ring
  have hpair : 3 * x + 1 = 2 * (2 ^ (a - 1) * y) := by rw [← hs, hp]; ring
  have hfirst : shortcutStep x = 2 ^ (a - 1) * y := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hx), hpair]
    omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [iterate_succ_apply, hfirst,
    show a - 1 = r + (a - (r + 1)) by omega, shortcut_halving_prefix]

/-- The ledger's odd-node first-hit certificate also excludes shortcut hits
inside each even halving run. -/
theorem canonical_of_oddNode_firstHit {w : List ℕ} {x z : ℕ}
    (h : TernaryReset.FirstHitOddWord w x z) : FirstHitWord z x w := by
  induction h with
  | nil x hx hodd =>
    have ho := Nat.not_even_iff_odd.mp hodd
    exact ⟨ho, ho, by simp, .nil _, by simp⟩
  | @cons a w x y z ha hs hne ht ih =>
    have hpos : ∀ b ∈ a :: w, 0 < b := by simpa using And.intro ha ih.2.2.1
    have hword : AffineWord (a :: w) x z := .cons hs ht.toAffineWord
    have hodd : Odd x := positive_affineWord_source_odd hword hpos ih.2.1
    refine ⟨hodd, ih.2.1, hpos, hword, ?_⟩
    intro j hj hhit
    by_cases hja : j < a
    · by_cases hjzero : j = 0
      · subst j
        exact hne (by simpa using hhit)
      · have hp := shortcut_affine_prefix hodd ha hs (by omega : 0 < j) hja.le
        rw [hhit] at hp
        have hp2 : (2 : ℕ) ^ (a - j) = 2 * 2 ^ (a - j - 1) := by
          calc
            _ = 2 ^ ((a - j - 1) + 1) := congrArg (fun t : ℕ => 2 ^ t) (by omega)
            _ = _ := by rw [pow_succ]; ring
        have hpair : z = 2 * (2 ^ (a - j - 1) * y) := by rw [hp, hp2]; ring
        have ho := Nat.odd_iff.mp ih.2.1
        omega
    · have haj : a ≤ j := by omega
      have hnext := InitialSiblingMerger.shortcut_of_affine_step ha hs
      apply ih.2.2.2.2 (j - a) (by simp only [List.sum_cons] at hj; omega)
      rw [← hnext, ← iterate_add_apply, Nat.sub_add_cancel haj]
      exact hhit

private theorem twos_numerator (r : ℕ) :
    wordNumerator (List.replicate r 2) + 3 ^ r = 4 ^ r := by
  induction r with
  | zero => simp [wordNumerator]
  | succ r ih =>
    simp only [List.replicate_succ, wordNumerator, List.length_replicate]
    norm_num only [pow_succ, Nat.reducePow]
    nlinarith

/-- An unbounded-depth actual family. The anchor varies with `r`; this is a
feasibility family for the word grammar, not fixed-anchor window coverage. -/
theorem parametric_unequal_depth (r : ℕ) (hr : Odd r) :
    let z := (3 ^ (r + 1) + 1) / 2
    FirstHitWord z (3 ^ r) [1] ∧
      FirstHitWord z (4 ^ (r + 1) + 1) (List.replicate r 2 ++ [3]) := by
  dsimp only
  let z := (3 ^ (r + 1) + 1) / 2
  have hm : (3 : ℕ) ^ (r + 1) % 4 = 1 := by
    obtain ⟨k, hk⟩ := hr
    rw [show r + 1 = 2 * (k + 1) by omega, pow_mul]
    simp [Nat.pow_mod]
  have hzpair : 2 * z = 3 ^ (r + 1) + 1 := by dsimp [z]; omega
  have hzodd : Odd z := by rw [Nat.odd_iff]; dsimp [z]; omega
  have hzlarge : 1 < z := by
    have hrpos := hr.pos
    have hp : 9 ≤ (3 : ℕ) ^ (r + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show 2 ≤ r + 1 by omega)
    omega
  have hold : FirstHitWord z (3 ^ r) [1] := by
    have hbodd : Odd ((3 : ℕ) ^ r) := (by decide : Odd (3 : ℕ)).pow
    have hs : 2 ^ 1 * z = 3 * 3 ^ r + 1 := by simpa [pow_succ, Nat.mul_comm] using hzpair
    refine ⟨hbodd, hzodd, by simp, .cons hs (.nil _), ?_⟩
    intro j hj hhit
    have hj0 : j = 0 := by simp only [List.sum_cons, List.sum_nil] at hj; omega
    subst j
    have heq : 3 ^ r = z := by simpa using hhit
    have hp : 0 < (3 : ℕ) ^ r := by positivity
    rw [pow_succ] at hzpair
    omega
  have hN : wordNumerator (List.replicate r 2 ++ [3]) + 3 ^ (r + 1) = 4 ^ (r + 1) := by
    rw [wordNumerator_append]
    simp only [List.length_singleton, wordNumerator, List.length_nil, pow_zero, mul_zero, add_zero]
    have hsum : (List.replicate r (2 : ℕ)).sum = 2 * r := by simp; omega
    rw [hsum, pow_mul]
    norm_num only [Nat.reducePow, pow_one, pow_succ]
    nlinarith [twos_numerator r]
  have hword : AffineWord (List.replicate r 2 ++ [3]) (4 ^ (r + 1) + 1) z := by
    apply affineWord_of_formula
    have hsum : (List.replicate r 2 ++ [3]).sum = 2 * r + 3 := by simp; omega
    have hlen : (List.replicate r 2 ++ [3]).length = r + 1 := by simp
    rw [hsum, hlen]
    have hp : (2 : ℕ) ^ (2 * r + 3) = 2 * 4 ^ (r + 1) := by
      rw [show 2 * r + 3 = 2 * (r + 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
      ring
    rw [hp]
    have hh := congrArg (fun t : ℕ => 4 ^ (r + 1) * t) hzpair
    nlinarith
  have hletters : ∀ a ∈ List.replicate r 2 ++ [3], 2 ≤ a := by
    intro a ha
    simp at ha
    omega
  have hside := TernaryReset.firstHitOddWord_of_decreasing hword hletters hzlarge
    (Nat.not_even_iff_odd.mpr hzodd)
  exact ⟨hold, canonical_of_oddNode_firstHit hside⟩

#print axioms three_to_five
#print axioms seventeen_to_five
#print axioms seven_to_seventeen
#print axioms four_eighty_three_to_seventeen
#print axioms parametric_unequal_depth

end CollatzConjecture.ForwardEditExamples


namespace CollatzConjecture.ForwardEditExamples

open ForwardWordScripts SparseForwardSplice

def unequalScript : EditScript [1] [2,3] :=
  .insert 2 (.substitute 1 3 .done)

def sharedRunScript : EditScript [1,1] [1,7] :=
  .keep 1 (.substitute 1 7 .done)

theorem unequalScript_cost : unequalScript.cost = 2 := rfl
theorem sharedRunScript_cost : sharedRunScript.cost = 1 := rfl

/-- The precise source-bounded grammar has actual members below the eventual
threshold; its asymptotic exclusion does not arise from an empty definition. -/
theorem unequal_grammar_member : sourceGrammar 3 9 2 2 5 := by
  refine ⟨by decide,17,3,[],[2],by decide,by decide,?_,?_,unequalScript,by decide⟩
  · exact three_to_five
  · exact seventeen_to_five

theorem shared_run_grammar_member : sourceGrammar 7 121 1 4 17 := by
  refine ⟨by decide,483,7,[1],[1],by decide,by decide,?_,?_,sharedRunScript,by decide⟩
  · exact seven_to_seventeen
  · exact four_eighty_three_to_seventeen

#print axioms unequal_grammar_member
#print axioms shared_run_grammar_member

end CollatzConjecture.ForwardEditExamples
