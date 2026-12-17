import Mathlib
import Collatz.Community.Ledger.LookaheadBlockBridge

/-!
# Finite lookahead block shard check (stage 2 common file,
lean-7be648d7972e)

lean-g, 2026-12-16.  Common definitions for the stage-2 finite
certificate: a length-19 word encoded as a 19-bit mask, the Bool
checker `checkOne i mask` for the odd residue `a = 2 * i + 1`
(start state `(2, a)`, end state `(2, odd)`, trip sum `<= 5`),
its soundness lemma, and the generic extraction lemma turning a
shard theorem `checkRange masks start = true` into a mask for each
index in the shard range.

NOT proved here: that such masks exist for all
`i < 524288` (the shard files), the Gamma steering bound, or any
S-cover/StepOnS/Q(B)/callback/ChartAsk claim.  No
`native_decide`.
-/

namespace CollatzConjecture.LookaheadShardCheck

open CollatzConjecture.LookaheadBlockBridge

/-- Length-19 word encoded by a 19-bit mask. -/
def wordOfMask (mask : ℕ) : List Bool :=
  (List.range 19).map fun j => mask.testBit j

theorem wordOfMask_length (mask : ℕ) :
    (wordOfMask mask).length = 19 := by
  simp [wordOfMask]

/-- Tail-recursive word checker with trip accumulator, so the
kernel `decide` traverses the word once with no shared-let
recomputation: ends at `(2, odd)` with total trip `<= 5`. -/
def checkWord : List Bool → ℤ × ℤ → ℕ → Bool
  | [], s, A => decide (s.1 = 2) && decide (Odd s.2)
      && decide (A ≤ 5)
  | p :: w, s, A => checkWord w (wordStep p s) (A + trip p s)

theorem checkWord_sound {w : List Bool} {s : ℤ × ℤ} {A : ℕ}
    (h : checkWord w s A = true) :
    ∃ m' : ℤ, runWord w s = (2, m') ∧ Odd m'
      ∧ A + tripSum w s ≤ 5 := by
  induction w generalizing s A with
  | nil =>
    simp only [checkWord, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨s.2, Prod.ext h1 rfl, h2, by simpa [tripSum] using h3⟩
  | cons p w ih =>
    simp only [checkWord] at h
    obtain ⟨m', hrun, hodd, htrip⟩ := ih h
    exact ⟨m', hrun, hodd, by
      simp only [tripSum]
      omega⟩

/-- Bool checker: word from `mask` sends `(2, 2 * i + 1)` to
`(2, odd)` with trip sum `<= 5`. -/
def checkOne (i : ℕ) (mask : ℕ) : Bool :=
  checkWord (wordOfMask mask) (2, 2 * i + 1) 0

/-- Soundness of the Bool checker. -/
theorem checkOne_sound {i mask : ℕ} (h : checkOne i mask = true) :
    ∃ m' : ℤ, runWord (wordOfMask mask) (2, 2 * i + 1) = (2, m')
      ∧ Odd m'
      ∧ tripSum (wordOfMask mask) (2, 2 * i + 1) ≤ 5 := by
  obtain ⟨m', hrun, hodd, htrip⟩ := checkWord_sound h
  exact ⟨m', hrun, hodd, by omega⟩

/-- Recursive shard checker: `checkOne` at consecutive indices
starting from `start`.  Shard files prove
`checkRange masks start = true` by `decide`. -/
def checkRange : List ℕ → ℕ → Bool
  | [], _ => true
  | m :: ms, start => checkOne start m && checkRange ms (start + 1)

/-- Generic shard extraction: a `checkRange = true` shard theorem
gives a mask for every index in the shard range. -/
theorem exists_mask_of_checkRange {masks : List ℕ} {start i : ℕ}
    (h : checkRange masks start = true)
    (hi : start ≤ i) (hi' : i < start + masks.length) :
    ∃ mask : ℕ, checkOne i mask = true := by
  induction masks generalizing start with
  | nil =>
    simp only [List.length_nil, add_zero] at hi'
    omega
  | cons m ms ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hstart : i = start
    · subst hstart
      exact ⟨m, h.1⟩
    · exact ih h.2 (by omega) (by
        simp only [List.length_cons] at hi'
        omega)

#print axioms wordOfMask_length
#print axioms checkWord_sound
#print axioms checkOne_sound
#print axioms exists_mask_of_checkRange

/-- Assembly: masks for every `i < 524288` give the length-19
block for every odd integer `m`, via residue `m % 2 ^ 20` and
`block19_transfer`. -/
theorem block19_of_masks
    (hmasks : ∀ i : ℕ, i < 524288 → ∃ mask : ℕ, checkOne i mask = true)
    (m : ℤ) (hm : Odd m) :
    ∃ w : List Bool, ∃ m' : ℤ, w.length = 19
      ∧ runWord w (2, m) = (2, m') ∧ Odd m'
      ∧ tripSum w (2, m) ≤ 5
      ∧ ∃ c : ℤ, 2 ^ 19 * m' = 3 ^ tripSum w (2, m) * m + c := by
  set a : ℤ := m % 2 ^ 20 with ha_def
  have ha0 : 0 ≤ a := Int.emod_nonneg m (by norm_num)
  have ha1 : a < 2 ^ 20 := Int.emod_lt_of_pos m (by norm_num)
  have hcong : m ≡ a [ZMOD 2 ^ 20] := (Int.mod_modEq m _).symm
  have haodd : Odd a := by
    have h2 : m ≡ a [ZMOD 2] := by
      apply Int.ModEq.of_dvd _ hcong
      exact ⟨2 ^ 19, by ring⟩
    rw [Int.odd_iff] at hm ⊢
    have : m % 2 = a % 2 := h2
    omega
  obtain ⟨t, ht⟩ := haodd
  have ht0 : 0 ≤ t := by omega
  obtain ⟨mask, hmask⟩ := hmasks t.toNat (by
    have hcast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht0
    have : (t.toNat : ℤ) < 524288 := by omega
    exact_mod_cast this)
  obtain ⟨m'', hrun, hodd'', htrip⟩ := checkOne_sound hmask
  have hcast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht0
  have ha_eq : a = 2 * (t.toNat : ℤ) + 1 := by omega
  have hcong' : m ≡ 2 * (t.toNat : ℤ) + 1 [ZMOD 2 ^ 20] := by
    rw [← ha_eq]
    exact hcong
  obtain ⟨m', hrun', hodd', htrip_eq, hc⟩ :=
    block19_transfer (wordOfMask_length mask) hrun hodd'' hcong'
  exact ⟨wordOfMask mask, m', wordOfMask_length mask, hrun', hodd',
    by omega, hc⟩

#print axioms block19_of_masks

end CollatzConjecture.LookaheadShardCheck
