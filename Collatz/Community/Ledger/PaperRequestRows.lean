import Mathlib
import Collatz.Community.Ledger.PaperRequestRowsLength

/- Paper-request row list assembly, segment/chunk-symbolic form (lean-d,
lean-5833f2eb395c; source note n-fb9077fb63).  Segments seg0-seg4a
(filter = []), Chunk-symbolic Bool-all segments seg4b_all-seg7a_all
(filter/prefix/Bool-all drop decides OOM/timeout at drop>=11522),
and seg7b (final 450 rows filter = rows30) assemble symbolically
by membership splitting to: a paperRequests ray with sup
parent/source > 196609/4 is one of the explicit rows30, and
conversely; rows6/rows3 by explicit finite checks over rows30.
Consumer: B17 i=16 least-missing (lean-0677eb5a0790).  NOT claimed:
filter_above4 list equality, ray exclusion/intersection,
MarkedRows i=16, S cover, or Collatz. -/

namespace CollatzConjecture.PaperRequestRows

open TriplingMersenneSupport (paperRequests)

theorem rows30_length : rows30.length = 30 := rfl
theorem rows6_length : rows6.length = 6 := rfl
theorem rows3_length : rows3.length = 3 := rfl
theorem rows30_nodup : rows30.Nodup := by decide
theorem rows6_nodup : rows6.Nodup := by decide
theorem rows3_nodup : rows3.Nodup := by decide


private theorem drop_eq_nil_of_length_le {β : Type*} :
    ∀ (n : ℕ) (l : List β), l.length ≤ n → l.drop n = [] := by
  intro n
  induction n with
  | zero => intro l h; simp at h; simp [h]
  | succ n ih =>
      intro l h
      cases l with
      | nil => rfl
      | cons a l => exact ih l (by simpa using h)

private theorem mem_take_or_drop {r : Ray} {l : List Ray}
    (hr : r ∈ l) (n : ℕ) : r ∈ l.take n ∨ r ∈ l.drop n := by
  rw [← List.take_append_drop n l] at hr
  exact List.mem_append.mp hr

private theorem not_above4_of_filter_nil {l : List Ray}
    (h : l.filter (fun r => decide (above4 r)) = [])
    {r : Ray} (hr : r ∈ l) : ¬ above4 r := by
  intro habove
  have hmem : r ∈ l.filter (fun r => decide (above4 r)) :=
    List.mem_filter.mpr ⟨hr, by simp [habove]⟩
  rw [h] at hmem
  exact List.not_mem_nil hmem

private theorem not_above4_of_all {l : List Ray}
    (h : l.all (fun r => !decide (above4 r)) = true)
    {r : Ray} (hr : r ∈ l) : ¬ above4 r := by
  have hall := List.all_eq_true.mp h r hr
  cases hd : decide (above4 r) with
  | true => simp [hd] at hall
  | false => exact of_decide_eq_false hd

theorem mem_rows30_of_above4 {r : Ray}
    (hr : r ∈ TriplingMersenneSupport.paperRequests)
    (h : above4 r) : r ∈ rows30 := by
  -- Split membership at segment boundaries; every piece before
  -- seg7b has no above4 ray.
  rcases mem_take_or_drop hr 2562 with hmem | hmem
  · exact absurd h (not_above4_of_filter_nil seg0 hmem)
  rcases mem_take_or_drop hmem 2560 with hmem | hmem
  · exact absurd h (not_above4_of_filter_nil seg1 hmem)
  rw [List.drop_drop] at hmem
  rcases mem_take_or_drop hmem 2560 with hmem | hmem
  · exact absurd h (not_above4_of_filter_nil seg2 hmem)
  rw [List.drop_drop] at hmem
  rcases mem_take_or_drop hmem 2560 with hmem | hmem
  · exact absurd h (not_above4_of_filter_nil seg3 hmem)
  rw [List.drop_drop] at hmem
  rcases mem_take_or_drop hmem 1280 with hmem | hmem
  · exact absurd h (not_above4_of_filter_nil seg4a hmem)
  rw [List.drop_drop] at hmem
  rcases mem_take_or_drop hmem 1280 with hmem | hmem
  · exact absurd h (not_above4_of_all seg4b_all hmem)
  rw [List.drop_drop] at hmem
  rcases mem_take_or_drop hmem 1280 with hmem | hmem
  · exact absurd h (not_above4_of_all seg5a_all hmem)
  rw [List.drop_drop] at hmem
  rcases mem_take_or_drop hmem 1280 with hmem | hmem
  · exact absurd h (not_above4_of_all seg5b_all hmem)
  rw [List.drop_drop] at hmem
  rcases mem_take_or_drop hmem 1280 with hmem | hmem
  · exact absurd h (not_above4_of_all seg6a_all hmem)
  rw [List.drop_drop] at hmem
  rcases mem_take_or_drop hmem 1280 with hmem | hmem
  · exact absurd h (not_above4_of_all seg6b_all hmem)
  rw [List.drop_drop] at hmem
  rcases mem_take_or_drop hmem 450 with hmem | hmem
  · exact absurd h (not_above4_of_all seg7a_all hmem)
  rw [List.drop_drop] at hmem
  -- hmem : r ∈ paperRequests.drop 18372; seg7b is about take 450.
  rcases mem_take_or_drop hmem 450 with hmem | hmem
  · have hfil : r ∈ ((paperRequests.drop 18372).take 450).filter
        (fun r => decide (above4 r)) :=
      List.mem_filter.mpr ⟨hmem, by simp [h]⟩
    rw [seg7b] at hfil
    exact hfil
  · -- Beyond row 18822: paperRequests has length 18822, so the
    -- drop is empty.  Length by decide (spine only).
    have hlen := paperRequests_length
    have : paperRequests.drop 18822 = [] :=
      drop_eq_nil_of_length_le _ _ (by rw [hlen])
    rw [List.drop_drop] at hmem
    rw [show (2562 + 2560 + 2560 + 2560 + 1280 + 1280 + 1280 + 1280
        + 1280 + 1280 + 450 + 450 : ℕ) = 18822 from rfl] at hmem
    rw [this] at hmem
    exact absurd hmem List.not_mem_nil

private theorem mem_of_mem_drop_take {l : List Ray} {r : Ray} {n m : ℕ}
    (h : r ∈ (l.drop n).take m) : r ∈ l :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem above4_and_mem_of_mem_rows30 {r : Ray} (h : r ∈ rows30) :
    above4 r ∧ r ∈ TriplingMersenneSupport.paperRequests := by
  have hfil : r ∈ ((paperRequests.drop 18372).take 450).filter
      (fun r => decide (above4 r)) := by
    rw [seg7b]; exact h
  have hmem := List.mem_filter.mp hfil
  exact ⟨of_decide_eq_true hmem.2,
    mem_of_mem_drop_take hmem.1⟩

theorem above4_of_above2 {r : Ray} (h : above2 r) : above4 r := by
  unfold above2 above4 at *
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem above4_of_above87 {r : Ray} (h : above87 r) : above4 r := by
  unfold above87 above4 at *
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Explicit finite check over the 30 rays. -/
theorem rows30_above2 : ∀ r ∈ rows30, above2 r → r ∈ rows6 := by decide

/-- Explicit finite check over the 30 rays. -/
theorem rows30_above87 : ∀ r ∈ rows30, above87 r → r ∈ rows3 := by decide

theorem rows6_above2 : ∀ r ∈ rows6, above2 r ∧ r ∈ rows30 := by decide

theorem rows3_above87 : ∀ r ∈ rows3, above87 r ∧ r ∈ rows30 := by decide

theorem mem_rows6_of_above2 {r : Ray}
    (hr : r ∈ TriplingMersenneSupport.paperRequests)
    (h : above2 r) : r ∈ rows6 :=
  rows30_above2 r (mem_rows30_of_above4 hr (above4_of_above2 h)) h

theorem mem_rows3_of_above87 {r : Ray}
    (hr : r ∈ TriplingMersenneSupport.paperRequests)
    (h : above87 r) : r ∈ rows3 :=
  rows30_above87 r (mem_rows30_of_above4 hr (above4_of_above87 h)) h

theorem above2_and_mem_of_mem_rows6 {r : Ray} (h : r ∈ rows6) :
    above2 r ∧ r ∈ TriplingMersenneSupport.paperRequests :=
  ⟨(rows6_above2 r h).1,
   (above4_and_mem_of_mem_rows30 (rows6_above2 r h).2).2⟩

theorem above87_and_mem_of_mem_rows3 {r : Ray} (h : r ∈ rows3) :
    above87 r ∧ r ∈ TriplingMersenneSupport.paperRequests :=
  ⟨(rows3_above87 r h).1,
   (above4_and_mem_of_mem_rows30 (rows3_above87 r h).2).2⟩


end CollatzConjecture.PaperRequestRows
