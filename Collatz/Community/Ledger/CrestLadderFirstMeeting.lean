import Collatz.Community.Ledger.CrestLadderShare
import Collatz.Community.Ledger.OriginalMeetingClockShares

/-! # First meeting clocks on the crest ladder

`CrestLadderFamily.fam_meet_clock` certifies that a parent `B` on row `(t, B0, o)` with ladder
height `j` meets `9 B - 1` at clock `t + j + 2`.  This file shows that this is the first meeting,
in the exact sense `OriginalMeetingClockShares.Optimal` of @matthewhart (meeting at clock `J` and
no meeting `T^i B = T^k (9 B - 1)` at any pair of clocks with `max i k < J`), as soon as
`B > 2 * 3 ^ (t + j + 1)`, and that these parents have a positive share of the sparse set at
every exact clock `J ≥ 15`.

* `crest_apart`: one step before the crest merge the arms differ: with `a + 1 = 2 ^ j q`,
  `q` odd, the arms at clock `j + 1` are `(Y - 1) / 2` and `(3 Y - 1) / 2` with `Y = 3 ^ j q`.
* `row_apart`: on every row of `table`, `T^(t+j+1) B ≠ T^(t+j+1) (9 B - 1)`.
* `row_optimal`, `fam_first`: with `2 * 3 ^ (t + j + 1) < B`, `Optimal (t + j + 2) B`.
  The size condition feeds `OriginalMeetingClockDichotomy.no_early`, which turns the single
  simultaneous apartness at clock `t + j + 1` into the exclusion of every pair of clocks
  `i, k ≤ t + j + 1`, including unequal ones.
* `first_clock_share j : 2 ^ (2 j + 60) ≤ X →
    #sites X ≤ 18822 * 24 * 2 ^ (j + 46) * #funded (Optimal (j + 15)) X`;
* `exact_clock_share_crest : 15 ≤ J → 2 ^ (2 J + 30) ≤ X →
    #sites X ≤ 18822 * 24 * 2 ^ (J + 31) * #funded (Optimal J) X`;
* `late_share J`: the same with `2 ^ (J + 46)` for the parents whose first meeting clock is at
  least `J` (`FirstFrom J`).

Proof of the share.  As in `CrestLadderShare.height_share` (ray 4 on the cheapest row
`(13, 30970, true)`, clock `j + 15`), with two changes: the window lower end gives the source
cofactor `s ≥ 2 ^ (m + 12)` (`win_lower`), and the threshold `2 ^ (2 j + 60) ≤ X` makes
`m ≥ j + 19`, so every counted parent exceeds `2 ^ (2 j + 57) > 2 * 3 ^ (j + 14)` and is
`Optimal (j + 15)` (`parent_optimal`).

Relation to earlier work.  `OriginalMeetingClockShares.exact_clock_share` already gives a
positive share of `S` with `Optimal J` for every `J ≥ 39` (row 6138 transplant).  New here:
the crest ladder family itself has exact first-meeting clocks, and the shares start at clock
`15`, with constant `18822 * 24 * 2 ^ (J + 31)` and an explicit cutoff.  The size condition is
not removed: for parents with `B ≤ 2 * 3 ^ (t + j + 1)` (possible when `j` is large compared
to `log q`) unequal clocks are not ruled out here.

Connection to Collatz: `SparseMeetLocalization` reduces the step on `S` (the remaining content
of noDivergentOrbit and noNontrivialCycle along the one-family route) to the meeting of every
sparse parent `B` with `9 B - 1`.  The barrier of @kelvinleung says that bounded-clock stages
never change strength, so a covering family needs unbounded first meeting clocks.  This file
shows that the crest family supplies a positive share of `S` at every exact first meeting
clock `J ≥ 15`, hence unbounded first meeting clocks with positive share. -/

namespace CollatzConjecture.CrestLadderFirstMeeting

open Finset Function FullHorizonOccupancy FullHorizonShare
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds
open CollatzConjecture.AdjacentMergeRow18717 (step_even odd_run)
open CollatzConjecture.OriginalMeetingClockShares (Optimal)
open CollatzConjecture.OriginalSourceShareTransfer (sites funded)
open CollatzConjecture.CrestLadderShare

/-! ### Apart one clock before the merge -/

/-- **Crest pair apart.**  With `a + 1 = 2 ^ j q` and `q` odd, `T^(j+1) a ≠ T^(j+1) (3 a + 2)`. -/
theorem crest_apart {a j q : ℕ} (ha : a + 1 = 2 ^ j * q) (hq : q % 2 = 1) :
    shortcutStep^[j + 1] a ≠ shortcutStep^[j + 1] (3 * a + 2) := by
  have hq1 : 0 < q := by omega
  have hY : (3 ^ j * q) % 2 = 1 :=
    Nat.odd_iff.mp (Nat.odd_mul.mpr ⟨Odd.pow (by decide), Nat.odd_iff.mpr hq⟩)
  have e2 : 3 * a + 2 = 2 ^ j * (3 * q) - 1 := by
    rw [show 2 ^ j * (3 * q) = 3 * (2 ^ j * q) by ring]; omega
  have e1 : a = 2 ^ j * q - 1 := by omega
  rw [e2, e1, show j + 1 = 1 + j by omega, iterate_add_apply shortcutStep 1 j,
    iterate_add_apply shortcutStep 1 j, odd_run j q hq1, odd_run j (3 * q) (by omega),
    show 3 ^ j * (3 * q) = 3 * (3 ^ j * q) by ring]
  obtain ⟨y, hy⟩ : ∃ y, 3 ^ j * q = 2 * y + 1 := ⟨3 ^ j * q / 2, by omega⟩
  rw [hy, show 2 * y + 1 - 1 = 2 * y by omega, show 3 * (2 * y + 1) - 1 = 2 * (3 * y + 1) by omega]
  change shortcutStep (2 * y) ≠ shortcutStep (2 * (3 * y + 1))
  rw [step_even, step_even]
  omega

/-- On a row, the arms differ at clock `t + j + 1`. -/
theorem row_apart {t B0 : ℕ} {o : Bool} (h : CrestLadderFamily.rowOK t B0 o = true)
    (hB0 : 0 < B0) {m j q : ℕ} (ha : CrestLadderFamily.arm t B0 o m + 1 = 2 ^ j * q)
    (hq : q % 2 = 1) :
    shortcutStep^[t + j + 1] (B0 + 9 * 2 ^ t * m) ≠
      shortcutStep^[t + j + 1] (9 * (B0 + 9 * 2 ^ t * m) - 1) := by
  have e1 : B0 + 9 * 2 ^ t * m = B0 + 2 ^ t * (9 * m) := by ring
  have e0 : 9 * (B0 + 9 * 2 ^ t * m) = 9 * B0 + 2 ^ t * (81 * m) := by ring
  have e2 : 9 * (B0 + 9 * 2 ^ t * m) - 1 = (9 * B0 - 1) + 2 ^ t * (81 * m) := by
    rw [e0]; exact Nat.sub_add_comm (by omega)
  have M := crest_apart ha hq
  rw [show t + j + 1 = (j + 1) + t by omega, iterate_add_apply shortcutStep (j + 1) t,
    iterate_add_apply shortcutStep (j + 1) t, e2, e1,
    CrestLadderFamily.terras, CrestLadderFamily.terras]
  cases o with
  | true =>
    simp only [CrestLadderFamily.rowOK, CrestLadderFamily.arm, Bool.and_eq_true,
      beq_iff_eq] at h M
    obtain ⟨hx, hc⟩ := h
    have : shortcutStep^[t] B0 + 3 ^ (CrestLadderFamily.oc t B0) * (9 * m) =
        3 * (shortcutStep^[t] (9 * B0 - 1) +
          3 ^ (CrestLadderFamily.oc t (9 * B0 - 1)) * (81 * m)) + 2 := by
      rw [hx, hc, pow_add]; ring
    rw [this]
    exact fun e => M e.symm
  | false =>
    simp only [CrestLadderFamily.rowOK, CrestLadderFamily.arm, Bool.and_eq_true,
      beq_iff_eq] at h M
    obtain ⟨hy, hc⟩ := h
    have : shortcutStep^[t] (9 * B0 - 1) + 3 ^ (CrestLadderFamily.oc t (9 * B0 - 1)) * (81 * m) =
        3 * (shortcutStep^[t] B0 + 3 ^ (CrestLadderFamily.oc t B0) * (9 * m)) + 2 := by
      rw [hy, ← hc, pow_add]; ring
    rw [this]
    exact M

/-- **First meeting on a row.**  A parent of height `j` on row `(t, B0, o)` with
`2 * 3 ^ (t + j + 1) < B` has first meeting clock exactly `t + j + 2`. -/
theorem row_optimal {t B0 : ℕ} {o : Bool} (hr : (t, B0, o) ∈ CrestLadderFamily.table)
    {m j q : ℕ} (ha : CrestLadderFamily.arm t B0 o m + 1 = 2 ^ j * q)
    (hq : q % 4 = 3 ^ (j + 1) % 4) (big : 2 * 3 ^ (t + j + 1) < B0 + 9 * 2 ^ t * m) :
    Optimal (t + j + 2) (B0 + 9 * 2 ^ t * m) := by
  obtain ⟨h1, h2, _⟩ := CrestLadderFamily.table_ok _ hr
  have hq2 : q % 2 = 1 := by
    have : 3 ^ (j + 1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    omega
  refine ⟨CrestLadderFamily.fam_meet_clock hr ha hq, ?_⟩
  intro i k short
  have li := le_max_left i k
  have lk := le_max_right i k
  exact OriginalMeetingClockDichotomy.no_early big (row_apart h1 h2 ha hq2) (by omega) (by omega)

/-- Every member of the crest family has a certified meeting clock `c`, which is its first
meeting clock in the sense of `Optimal` as soon as `2 * 3 ^ (c - 1) < B`. -/
theorem fam_first {B : ℕ} (h : CrestLadderFamily.InFam B) :
    ∃ c, shortcutStep^[c] B = shortcutStep^[c] (9 * B - 1) ∧ (2 * 3 ^ (c - 1) < B → Optimal c B) := by
  obtain ⟨⟨t, B0, o⟩, hr, m, j, q, rfl, ha, hq⟩ := h
  refine ⟨t + j + 2, CrestLadderFamily.fam_meet_clock hr ha hq, fun big => ?_⟩
  rw [show t + j + 2 - 1 = t + j + 1 by omega] at big
  exact row_optimal hr ha hq big

/-! ### The cheapest row -/

/-- A parent of the ray-4 class of height `j`, if larger than `2 * 3 ^ (j + 14)`, has first
meeting clock exactly `j + 15`. -/
theorem parent_optimal {j t m0 q : ℕ} (h512 : 512 * m0 = 243 * t + 167)
    (hq : 2757 + 6561 * m0 = 2 ^ j * q) (hq4 : q % 4 = 3 ^ (j + 1) % 4) (s : ℕ)
    (big : 2 * 3 ^ (j + 14) < 55018 + 34992 * (t + 2048 * (2 ^ j * s))) :
    Optimal (j + 15) (55018 + 34992 * (t + 2048 * (2 ^ j * s))) := by
  have eB : 55018 + 34992 * (t + 2048 * (2 ^ j * s)) =
      30970 + 9 * 2 ^ 13 * (m0 + 972 * (2 ^ j * s)) := by
    rw [show (9 : ℕ) * 2 ^ 13 = 73728 by norm_num]
    generalize 2 ^ j * s = A
    omega
  have ha : CrestLadderFamily.arm 13 30970 true (m0 + 972 * (2 ^ j * s)) + 1 =
      2 ^ j * (q + 6377292 * s) := by
    rw [arm_row, show 2 ^ j * (q + 6377292 * s) = 2 ^ j * q + 6377292 * (2 ^ j * s) by ring, ← hq]
    generalize 2 ^ j * s = A
    omega
  have hq' : (q + 6377292 * s) % 4 = 3 ^ (j + 1) % 4 := by
    generalize 3 ^ (j + 1) % 4 = c at hq4 ⊢
    omega
  rw [eB] at big ⊢
  have h := row_optimal row_mem ha hq' (by rw [show 13 + j + 1 = j + 14 by omega]; exact big)
  rwa [show 13 + j + 2 = j + 15 by omega] at h

/-- The window lower end bounds the source cofactor from below. -/
theorem win_lower {j m t n : ℕ} (mem : n ∈ ladderWin (21735 + 13824 * t) j m) :
    ∃ s, n = 21735 + 13824 * (t + 2048 * (2 ^ j * s)) ∧ 4096 * 2 ^ m ≤ s ∧
      s < 8192 * 2 ^ m ∧ Live n := by
  classical
  obtain ⟨s, hn, hs, live⟩ := ladderWin_shape mem
  refine ⟨s, hn, ?_, hs, live⟩
  unfold ladderWin at mem
  obtain ⟨hI, -, -⟩ := Finset.mem_filter.mp mem
  have lo := (Finset.mem_Ico.mp hI).1
  have e1 : 2 ^ (j + 20) * (27 * 2 ^ (m + 11 + 1)) = 2 ^ (j + 20) * 27 * (4096 * 2 ^ m) := by
    rw [show m + 11 + 1 = m + 12 by omega, pow_add 2 m 12]; ring
  have e2 : 13824 * (t + 2048 * (2 ^ j * s)) = 13824 * t + 2 ^ (j + 20) * 27 * s := by
    rw [pow_add]; ring
  rw [e1, hn, e2] at lo
  have hpos : 0 < 2 ^ (j + 20) * 27 := by positivity
  have key : 2 ^ (j + 20) * 27 * (4096 * 2 ^ m) ≤ 2 ^ (j + 20) * 27 * s := by omega
  exact Nat.le_of_mul_le_mul_left key hpos

theorem mem_funded {F : ℕ → Prop} {X c : ℕ} :
    c ∈ funded F X ↔ c ∈ Finset.Icc 1 X ∧ (S c ∧ F c) := by
  classical
  unfold funded
  exact Finset.mem_filter

theorem funded_mono {F G : ℕ → Prop} (h : ∀ c, F c → G c) (X : ℕ) :
    (funded F X).card ≤ (funded G X).card := by
  apply Finset.card_le_card
  intro c hc
  obtain ⟨a, b, f⟩ := mem_funded.mp hc
  exact mem_funded.mpr ⟨a, b, h c f⟩

theorem sites_card (X : ℕ) : (sites X).card = (SymmetricShare.sparseUpTo X).card := by
  classical
  congr 1
  ext c
  unfold sites
  rw [Finset.mem_filter, Finset.mem_filter]
  exact Iff.rfl

theorem count_window_opt {j m X t m0 q : ℕ} (ht : t < 2 ^ (j + 11))
    (h512 : 512 * m0 = 243 * t + 167) (hq : 2757 + 6561 * m0 = 2 ^ j * q)
    (hq4 : q % 4 = 3 ^ (j + 1) % 4) (bound : 2 ^ (j + m + 41) ≤ X) (hm : j + 19 ≤ m) :
    tot dyadicBarrier m ≤ 4 * (funded (Optimal (j + 15)) X).card := by
  classical
  apply (ladderWin_lower (m := m) ht (source_eq h512 hq)).trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun n => 55018 + 34992 * ((n - 21735) / 13824))
  · intro n mem
    obtain ⟨s, hn, hs0, hs, live⟩ := win_lower mem
    have hf : 55018 + 34992 * ((n - 21735) / 13824) =
        55018 + 34992 * (t + 2048 * (2 ^ j * s)) := by
      rw [hn]
      generalize 2 ^ j * s = A
      omega
    change 55018 + 34992 * ((n - 21735) / 13824) ∈ funded (Optimal (j + 15)) X
    rw [hf, mem_funded]
    rw [hn] at live
    have hP : 0 < 2 ^ j := by positivity
    have hQ : 0 < 2 ^ m := by positivity
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, parent_sparse live,
      parent_optimal h512 hq hq4 s ?_⟩
    · have e1 : 2 ^ (j + 11) = 2048 * 2 ^ j := by rw [pow_add]; ring
      have eX : 2 ^ (j + m + 41) = 2199023255552 * (2 ^ j * 2 ^ m) := by
        rw [pow_add, pow_add]; ring
      have hA : 2 ^ j * s < 8192 * (2 ^ j * 2 ^ m) := by
        have := Nat.mul_lt_mul_of_pos_left hs hP
        rw [show 2 ^ j * (8192 * 2 ^ m) = 8192 * (2 ^ j * 2 ^ m) by ring] at this
        exact this
      have hPQ : 2 ^ j ≤ 2 ^ j * 2 ^ m := Nat.le_mul_of_pos_right _ hQ
      rw [e1] at ht
      rw [eX] at bound
      generalize 2 ^ j * s = A at hA ⊢
      generalize 2 ^ j * 2 ^ m = B at hA hPQ bound
      generalize 2 ^ j = P at hP ht hPQ
      omega
    · have h3 : 3 ^ (j + 14) ≤ 4 ^ (j + 14) := Nat.pow_le_pow_left (by norm_num) _
      have h4 : (4 : ℕ) ^ (j + 14) = 512 * (2 ^ j * 2 ^ (j + 19)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add,
          show 2 * (j + 14) = 9 + (j + (j + 19)) by omega, pow_add]
        norm_num
      have hmm : 2 ^ (j + 19) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      have hjm : 2 ^ j * 2 ^ (j + 19) ≤ 2 ^ j * 2 ^ m := Nat.mul_le_mul_left _ hmm
      have hjs : 2 ^ j * (4096 * 2 ^ m) ≤ 2 ^ j * s := Nat.mul_le_mul_left _ hs0
      have e6 : 2 ^ j * (4096 * 2 ^ m) = 4096 * (2 ^ j * 2 ^ m) := by ring
      rw [e6] at hjs
      omega
  · intro a ha b hb eq
    obtain ⟨sa, ea, -, -, -⟩ := win_lower ha
    obtain ⟨sb, eb, -, -, -⟩ := win_lower hb
    change 55018 + 34992 * ((a - 21735) / 13824) = 55018 + 34992 * ((b - 21735) / 13824) at eq
    generalize 2 ^ j * sa = A at ea
    generalize 2 ^ j * sb = B at eb
    omega

/-! ### Shares at exact first meeting clocks -/

/-- **Exact first meeting clock `j + 15`.**  For `X ≥ 2 ^ (2 j + 60)`, at least one sparse parent
up to `X` in `18822 * 24 * 2 ^ (j + 46)` is a crest parent of height `j` on the cheapest row whose
first meeting clock is exactly `j + 15` (`Optimal (j + 15)`). -/
theorem first_clock_share (j X : ℕ) (large : 2 ^ (2 * j + 60) ≤ X) :
    (sites X).card ≤ 18822 * 24 * 2 ^ (j + 46) * (funded (Optimal (j + 15)) X).card := by
  classical
  obtain ⟨t, m0, q, ht, h512, hq, hq4⟩ := class_exists j
  have nx : X ≠ 0 := by
    have : 0 < 2 ^ (2 * j + 60) := by positivity
    omega
  have lx : 2 * j + 60 ≤ X.log2 := (Nat.le_log2 nx).mpr large
  let m := X.log2 - (j + 41)
  have em : j + m + 41 = X.log2 := by dsimp only [m]; omega
  have hm : j + 19 ≤ m := by dsimp only [m]; omega
  have bound : 2 ^ (j + m + 41) ≤ X := em ▸ Nat.log2_self_le nx
  have w := count_window_opt ht h512 hq hq4 bound hm
  have big : 51208120046 ≤ X :=
    (by decide +kernel : 51208120046 ≤ 2 ^ 60).trans
      ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans large)
  have allS := SymmetricShare.sparse_le_tot X big
  have growth := tot_add_le dyadicBarrier m (j + 46)
  rw [show m + (j + 46) = X.log2 + 5 by omega] at growth
  rw [sites_card]
  calc
    _ ≤ 18822 * (6 * (2 ^ (j + 46) * (4 * (funded (Optimal (j + 15)) X).card))) :=
      allS.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (growth.trans (Nat.mul_le_mul_left _ w))))
    _ = _ := by ring

/-- **Every exact clock from 15.**  For `J ≥ 15` and `X ≥ 2 ^ (2 J + 30)`, at least one sparse
parent up to `X` in `18822 * 24 * 2 ^ (J + 31)` has first meeting clock exactly `J`. -/
theorem exact_clock_share_crest {J : ℕ} (hJ : 15 ≤ J) (X : ℕ) (large : 2 ^ (2 * J + 30) ≤ X) :
    (sites X).card ≤ 18822 * 24 * 2 ^ (J + 31) * (funded (Optimal J) X).card := by
  obtain ⟨j, rfl⟩ : ∃ j, J = j + 15 := ⟨J - 15, by omega⟩
  have h := first_clock_share j X (by rw [show 2 * j + 60 = 2 * (j + 15) + 30 by omega]; exact large)
  rwa [show j + 46 = j + 15 + 31 by omega] at h

/-- First meeting clock at least `J`: the arms meet at some clock `c ≥ J` and at no pair of clocks
with maximum below `c`. -/
def FirstFrom (J B : ℕ) : Prop := ∃ c, J ≤ c ∧ Optimal c B

/-- In particular no pair of clocks with maximum below `J` meets. -/
theorem FirstFrom.no_meet {J B : ℕ} (h : FirstFrom J B) {i k : ℕ} (short : max i k < J) :
    shortcutStep^[i] B ≠ shortcutStep^[k] (9 * B - 1) := by
  obtain ⟨c, hc, -, early⟩ := h
  exact early i k (short.trans_le hc)

/-- **Unbounded first meeting clocks.**  For every `J` and `X ≥ 2 ^ (2 J + 60)`, at least one
sparse parent up to `X` in `18822 * 24 * 2 ^ (J + 46)` has first meeting clock at least `J`. -/
theorem late_share (J X : ℕ) (large : 2 ^ (2 * J + 60) ≤ X) :
    (sites X).card ≤ 18822 * 24 * 2 ^ (J + 46) * (funded (FirstFrom J) X).card :=
  (first_clock_share J X large).trans (Nat.mul_le_mul_left _
    (funded_mono (fun _ h => ⟨J + 15, by omega, h⟩) X))

#print axioms row_optimal
#print axioms fam_first
#print axioms first_clock_share
#print axioms exact_clock_share_crest
#print axioms late_share

end CollatzConjecture.CrestLadderFirstMeeting
