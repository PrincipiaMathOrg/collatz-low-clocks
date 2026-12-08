import Collatz.Ledger.ShortcutMatching
import Collatz.Ledger.OddMergerObstruction

/-! # Signed clock and odd counts on an unbounded shortcut component -/

namespace CollatzConjecture

open Function

/-- Odd counts add across two consecutive shortcut segments. -/
theorem shortcutOddCount_add (i j n : ℕ) :
    shortcutOddCount (i + j) n = shortcutOddCount i n + shortcutOddCount j (shortcutStep^[i] n) := by
  induction i generalizing n with
  | zero => simp [shortcutOddCount]
  | succ i ih =>
    rw [Nat.succ_add, shortcutOddCount, shortcutOddCount, iterate_succ_apply, ih]
    ac_rfl

/-- Two distinct times on an unbounded shortcut orbit cannot have the same state. -/
theorem injective_shortcutIterates_of_hasUnboundedOrbit {a : ℕ} (ha : HasUnboundedOrbit a) :
    Injective (fun i : ℕ => shortcutStep^[i] a) := by
  intro i j h
  by_contra hne
  apply (hasUnboundedOrbit_iff_not_hasBoundedOrbit a).1 ha
  apply (hasBoundedOrbit_iff_shortcutBound a).2
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact orbit_bounded_of_repeat hij h
  · exact orbit_bounded_of_repeat hji h.symm

private theorem shortcutIterates_append (i j n : ℕ) :
    shortcutStep^[i + j] n = shortcutStep^[j] (shortcutStep^[i] n) := by
  rw [Nat.add_comm, iterate_add_apply]

/-- On an unbounded component, the differences of clock and odd-input count
between a start and an anchor are independent of their common-state witness. -/
theorem shortcutWitnessLags_eq {a n i j i' j' : ℕ} (ha : HasUnboundedOrbit a)
    (h : shortcutStep^[i] n = shortcutStep^[j] a)
    (h' : shortcutStep^[i'] n = shortcutStep^[j'] a) :
    (i : ℤ) - j = (i' : ℤ) - j' ∧
      (shortcutOddCount i n : ℤ) - shortcutOddCount j a =
        (shortcutOddCount i' n : ℤ) - shortcutOddCount j' a := by
  have ht : j + i' = j' + i := by
    apply injective_shortcutIterates_of_hasUnboundedOrbit ha
    calc
      shortcutStep^[j + i'] a = shortcutStep^[i + i'] n := by
        rw [shortcutIterates_append, ← h, ← shortcutIterates_append]
      _ = shortcutStep^[i' + i] n := by rw [Nat.add_comm]
      _ = shortcutStep^[j' + i] a := by
        rw [shortcutIterates_append, h', ← shortcutIterates_append]
  have hac := congrArg (fun k => shortcutOddCount k a) ht
  rw [shortcutOddCount_add, shortcutOddCount_add, ← h, ← h'] at hac
  have hnc := congrArg (fun k => shortcutOddCount k n) (Nat.add_comm i i')
  rw [shortcutOddCount_add, shortcutOddCount_add] at hnc
  constructor <;> omega

/-- The signed time minus twice the signed odd-input count relative to an anchor. -/
noncomputable def signedShortcutClock {a n : ℕ} (h : sameShortcutTail a n) : ℤ :=
  let j := h.choose
  let i := h.choose_spec.choose
  (i : ℤ) - j - 2 * ((shortcutOddCount i n : ℤ) - shortcutOddCount j a)

/-- Any common state can be used in computing the signed clock. -/
theorem signedShortcutClock_eq_of_witness {a n i j : ℕ} (ha : HasUnboundedOrbit a)
    (h : sameShortcutTail a n) (he : shortcutStep^[i] n = shortcutStep^[j] a) :
    signedShortcutClock h = (i : ℤ) - j -
      2 * ((shortcutOddCount i n : ℤ) - shortcutOddCount j a) := by
  obtain ⟨ht, hc⟩ := shortcutWitnessLags_eq ha h.choose_spec.choose_spec.symm he
  dsimp only [signedShortcutClock]
  rw [ht, hc]

/-- A merger edge measures the signed-clock difference using just its two paths. -/
theorem signedShortcutClock_sub_eq_of_merge {a x y p q : ℕ} (ha : HasUnboundedOrbit a)
    (hx : sameShortcutTail a x) (hy : sameShortcutTail a y)
    (he : shortcutStep^[p] x = shortcutStep^[q] y) :
    signedShortcutClock hx - signedShortcutClock hy = (p : ℤ) - q -
      2 * ((shortcutOddCount p x : ℤ) - shortcutOddCount q y) := by
  have hbase : ∃ j i, shortcutStep^[j] a = shortcutStep^[i] x := hx
  obtain ⟨j, i, hj⟩ := hbase
  have hxt : shortcutStep^[p + i] x = shortcutStep^[j + p] a := by
    rw [Nat.add_comm p i, shortcutIterates_append, ← hj, ← shortcutIterates_append]
  have hyt : shortcutStep^[q + i] y = shortcutStep^[j + p] a := by
    rw [shortcutIterates_append, ← he, ← shortcutIterates_append, hxt]
  rw [signedShortcutClock_eq_of_witness ha hx hxt, signedShortcutClock_eq_of_witness ha hy hyt,
    shortcutOddCount_add p i x, shortcutOddCount_add q i y, he]
  omega

/-- On an unbounded component one even step decreases the signed clock by one,
and one odd step increases it by one. -/
theorem signedShortcutClock_step {a n : ℕ} (ha : HasUnboundedOrbit a)
    (hn : sameShortcutTail a n) (hs : sameShortcutTail a (shortcutStep n)) :
    signedShortcutClock hs - signedShortcutClock hn = if Even n then -1 else 1 := by
  have he := signedShortcutClock_sub_eq_of_merge ha hn hs (p := 1) (q := 0) (by simp)
  simp [shortcutOddCount] at he
  split_ifs at he ⊢ <;> omega

/-- For paths to a common state, bounded log corrections constrain the ratio of
the odd-input and time lags in terms of the ratio of the initial heights. -/
theorem abs_shortcutMergerLagError_le {x y p q : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : shortcutStep^[p] x = shortcutStep^[q] y) {D C : ℝ}
    (hD : |Real.log (x : ℝ) - Real.log (y : ℝ)| ≤ D)
    (hp : (∑ i ∈ Finset.range p, shortcutLogCorrection (shortcutStep^[i] x)) ∈ Set.Icc 0 C)
    (hq : (∑ i ∈ Finset.range q, shortcutLogCorrection (shortcutStep^[i] y)) ∈ Set.Icc 0 C) :
    |((shortcutOddCount p x : ℝ) - shortcutOddCount q y) * Real.log 3 -
        ((p : ℝ) - q) * Real.log 2| ≤ D + C := by
  have hm := congrArg (fun n : ℕ => Real.log (n : ℝ)) he
  simp only [log_shortcutIterate_eq_parityDrift_add_correction hx p,
    log_shortcutIterate_eq_parityDrift_add_correction hy q, shortcutParityDrift,
    shortcutSlope_eq_three_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hm
  have hD' := abs_le.mp hD
  apply abs_le.mpr
  constructor <;> linarith only [hm, hD'.1, hD'.2, hp.1, hp.2, hq.1, hq.2]

end CollatzConjecture
