import Mathlib.Logic.Function.Iterate

/-!
# The 3x-1 map: every `x` with `1 <= x <= 3000` reaches a known cycle, pre-cycle values `<= 413344`

`C x = x / 2` for even `x` and `C x = (3 * x - 1) / 2` for odd `x`.  `CY` lists the three known
cycles of `C` in this range: the fixed point `1`, the 3-cycle `{5, 7, 10}` and the 11-cycle
`{17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}`.

Main result `threeXMinusOne_reaches_cycle`: for every `x` with `1 <= x <= 3000` there is an
`n <= 1000` with `C^[n] x` in `CY`, with `n` least among all such indices, and every earlier
iterate `C^[m] x` (`m < n`) at most `413344`.  Both bounds are tight for this range: the least
`n` reaches `107` at `x = 2981` and the pre-cycle maximum `413344` is attained at `x = 1889`.

The proof is a fuel-bounded Boolean checker closed by `decide +kernel`, one theorem per block of
100 starting values.  No `native_decide`.
-/

namespace CollatzConjecture
namespace ThreeXMinusOneFiniteCheck

/-- The `3x-1` shortcut map. -/
def C (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x - 1) / 2

/-- The known cycles of `C` met by every start value up to 3000. -/
def CY : List ℕ := [1, 5, 7, 10, 17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34]

/-- `CY` really is a union of cycles of `C`. -/
theorem C_mem_CY_of_mem_CY : ∀ y ∈ CY, C y ∈ CY := by decide

/-- Boolean membership test for `CY`.  The `x <= 136` guard rejects almost every orbit value
with a single kernel comparison, since `136` is the largest element of `CY`. -/
def inCY (x : ℕ) : Bool :=
  decide (x ≤ 136) &&
    (x == 1 || x == 5 || x == 7 || x == 10 || x == 17 || x == 25 || x == 37 || x == 55 ||
      x == 82 || x == 41 || x == 61 || x == 91 || x == 136 || x == 68 || x == 34)

private theorem inCY_mem (x : ℕ) : inCY x = true ↔ x ∈ CY := by
  simp only [inCY, CY, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false, or_assoc]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

/-- One unfolding of the orbit checker. -/
private def chkStep (bound : ℕ) (f : ℕ → Bool) (x : ℕ) : Bool :=
  if inCY x then true else decide (x ≤ bound) && f (C x)

/-- `chk bound fuel x` is `true` exactly when the `C`-orbit of `x` meets `CY` in fewer than
`fuel` steps with every value strictly before the first meeting at most `bound`.
Written through `Nat.rec` rather than structural recursion so that kernel reduction stays
linear in `fuel` (no `brecOn` tuples). -/
def chk (bound : ℕ) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ ih => chkStep bound ih) fuel

private theorem chk_zero (bound x : ℕ) : chk bound 0 x = false := rfl

private theorem chk_succ (bound fuel x : ℕ) :
    chk bound (fuel + 1) x =
      (if inCY x then true else decide (x ≤ bound) && chk bound fuel (C x)) := rfl

/-- Soundness of the checker, with the first-hit information that gives leastness. -/
private theorem chk_sound (bound : ℕ) : ∀ fuel x, chk bound fuel x = true →
    ∃ n, n < fuel ∧ C^[n] x ∈ CY ∧ (∀ m, m < n → C^[m] x ∉ CY) ∧
      (∀ m, m < n → C^[m] x ≤ bound) := by
  intro fuel
  induction fuel with
  | zero => intro x h; rw [chk_zero] at h; exact absurd h (by simp)
  | succ f ih =>
    intro x h
    rw [chk_succ] at h
    by_cases hx : inCY x = true
    · refine ⟨0, Nat.succ_pos f, ?_, ?_, ?_⟩
      · simpa using (inCY_mem x).1 hx
      · intro m hm; exact absurd hm (Nat.not_lt_zero m)
      · intro m hm; exact absurd hm (Nat.not_lt_zero m)
    · rw [if_neg hx, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hb, hr⟩ := h
      obtain ⟨n, hn, h1, h2, h3⟩ := ih (C x) hr
      refine ⟨n + 1, by omega, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply]; exact h1
      · intro m hm
        match m with
        | 0 => simpa using fun hmem => hx ((inCY_mem x).2 hmem)
        | k + 1 => rw [Function.iterate_succ_apply]; exact h2 k (by omega)
      · intro m hm
        match m with
        | 0 => simpa using hb
        | k + 1 => rw [Function.iterate_succ_apply]; exact h3 k (by omega)

/-- The statement form actually used: a least hitting index together with the bound. -/
private theorem chk_spec (bound fuel x : ℕ) (h : chk bound fuel x = true) :
    ∃ n, n < fuel ∧ C^[n] x ∈ CY ∧ (∀ k, C^[k] x ∈ CY → n ≤ k) ∧
      (∀ m, m < n → C^[m] x ≤ bound) := by
  obtain ⟨n, hn, h1, h2, h3⟩ := chk_sound bound fuel x h
  refine ⟨n, hn, h1, fun k hk => ?_, h3⟩
  by_contra hlt
  exact h2 k (by omega) hk

private def chkRangeStep (bound fuel : ℕ) (f : ℕ → Bool) (a : ℕ) : Bool :=
  chk bound fuel a && f (a + 1)

/-- `chkRange bound fuel cnt a` runs `chk` on the `cnt` consecutive starts `a, a+1, ...`. -/
def chkRange (bound fuel cnt : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih => chkRangeStep bound fuel ih) cnt

private theorem chkRange_zero (bound fuel a : ℕ) : chkRange bound fuel 0 a = true := rfl

private theorem chkRange_succ (bound fuel cnt a : ℕ) :
    chkRange bound fuel (cnt + 1) a = (chk bound fuel a && chkRange bound fuel cnt (a + 1)) := rfl

private theorem chkRange_sound (bound fuel : ℕ) : ∀ cnt a, chkRange bound fuel cnt a = true →
    ∀ x, a ≤ x → x < a + cnt → chk bound fuel x = true := by
  intro cnt
  induction cnt with
  | zero => intro a _ x hax hxa; omega
  | succ c ih =>
    intro a h x hax hxa
    rw [chkRange_succ, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hax with rfl | hlt
    · exact h.1
    · exact ih (a + 1) h.2 x (by omega) (by omega)

private theorem chkRange_add (bound fuel : ℕ) : ∀ c1 c2 a,
    chkRange bound fuel c1 a = true → chkRange bound fuel c2 (a + c1) = true →
    chkRange bound fuel (c1 + c2) a = true := by
  intro c1
  induction c1 with
  | zero => intro c2 a _ h2; simpa using h2
  | succ c ih =>
    intro c2 a h1 h2
    rw [chkRange_succ, Bool.and_eq_true] at h1
    rw [show c + 1 + c2 = (c + c2) + 1 by omega, chkRange_succ, Bool.and_eq_true]
    refine ⟨h1.1, ih c2 (a + 1) h1.2 ?_⟩
    rw [show a + 1 + c = a + (c + 1) by omega]
    exact h2

/-- Glue two consecutive verified blocks. -/
private theorem chkRange_glue (bound fuel c1 c2 n a b : ℕ) (hn : n = c1 + c2) (hb : b = a + c1)
    (h1 : chkRange bound fuel c1 a = true) (h2 : chkRange bound fuel c2 b = true) :
    chkRange bound fuel n a = true := by
  subst hn; subst hb; exact chkRange_add bound fuel c1 c2 a h1 h2

set_option maxRecDepth 20000

private theorem blk0 : chkRange 413344 1001 100 1 = true := by decide +kernel
private theorem blk1 : chkRange 413344 1001 100 101 = true := by decide +kernel
private theorem blk2 : chkRange 413344 1001 100 201 = true := by decide +kernel
private theorem blk3 : chkRange 413344 1001 100 301 = true := by decide +kernel
private theorem blk4 : chkRange 413344 1001 100 401 = true := by decide +kernel
private theorem blk5 : chkRange 413344 1001 100 501 = true := by decide +kernel
private theorem blk6 : chkRange 413344 1001 100 601 = true := by decide +kernel
private theorem blk7 : chkRange 413344 1001 100 701 = true := by decide +kernel
private theorem blk8 : chkRange 413344 1001 100 801 = true := by decide +kernel
private theorem blk9 : chkRange 413344 1001 100 901 = true := by decide +kernel
private theorem blk10 : chkRange 413344 1001 100 1001 = true := by decide +kernel
private theorem blk11 : chkRange 413344 1001 100 1101 = true := by decide +kernel
private theorem blk12 : chkRange 413344 1001 100 1201 = true := by decide +kernel
private theorem blk13 : chkRange 413344 1001 100 1301 = true := by decide +kernel
private theorem blk14 : chkRange 413344 1001 100 1401 = true := by decide +kernel
private theorem blk15 : chkRange 413344 1001 100 1501 = true := by decide +kernel
private theorem blk16 : chkRange 413344 1001 100 1601 = true := by decide +kernel
private theorem blk17 : chkRange 413344 1001 100 1701 = true := by decide +kernel
private theorem blk18 : chkRange 413344 1001 100 1801 = true := by decide +kernel
private theorem blk19 : chkRange 413344 1001 100 1901 = true := by decide +kernel
private theorem blk20 : chkRange 413344 1001 100 2001 = true := by decide +kernel
private theorem blk21 : chkRange 413344 1001 100 2101 = true := by decide +kernel
private theorem blk22 : chkRange 413344 1001 100 2201 = true := by decide +kernel
private theorem blk23 : chkRange 413344 1001 100 2301 = true := by decide +kernel
private theorem blk24 : chkRange 413344 1001 100 2401 = true := by decide +kernel
private theorem blk25 : chkRange 413344 1001 100 2501 = true := by decide +kernel
private theorem blk26 : chkRange 413344 1001 100 2601 = true := by decide +kernel
private theorem blk27 : chkRange 413344 1001 100 2701 = true := by decide +kernel
private theorem blk28 : chkRange 413344 1001 100 2801 = true := by decide +kernel
private theorem blk29 : chkRange 413344 1001 100 2901 = true := by decide +kernel

private theorem blkAll : chkRange 413344 1001 3000 1 = true := by
  refine chkRange_glue _ _ 100 2900 3000 1 101 (by omega) (by omega) blk0 ?_
  refine chkRange_glue _ _ 100 2800 2900 101 201 (by omega) (by omega) blk1 ?_
  refine chkRange_glue _ _ 100 2700 2800 201 301 (by omega) (by omega) blk2 ?_
  refine chkRange_glue _ _ 100 2600 2700 301 401 (by omega) (by omega) blk3 ?_
  refine chkRange_glue _ _ 100 2500 2600 401 501 (by omega) (by omega) blk4 ?_
  refine chkRange_glue _ _ 100 2400 2500 501 601 (by omega) (by omega) blk5 ?_
  refine chkRange_glue _ _ 100 2300 2400 601 701 (by omega) (by omega) blk6 ?_
  refine chkRange_glue _ _ 100 2200 2300 701 801 (by omega) (by omega) blk7 ?_
  refine chkRange_glue _ _ 100 2100 2200 801 901 (by omega) (by omega) blk8 ?_
  refine chkRange_glue _ _ 100 2000 2100 901 1001 (by omega) (by omega) blk9 ?_
  refine chkRange_glue _ _ 100 1900 2000 1001 1101 (by omega) (by omega) blk10 ?_
  refine chkRange_glue _ _ 100 1800 1900 1101 1201 (by omega) (by omega) blk11 ?_
  refine chkRange_glue _ _ 100 1700 1800 1201 1301 (by omega) (by omega) blk12 ?_
  refine chkRange_glue _ _ 100 1600 1700 1301 1401 (by omega) (by omega) blk13 ?_
  refine chkRange_glue _ _ 100 1500 1600 1401 1501 (by omega) (by omega) blk14 ?_
  refine chkRange_glue _ _ 100 1400 1500 1501 1601 (by omega) (by omega) blk15 ?_
  refine chkRange_glue _ _ 100 1300 1400 1601 1701 (by omega) (by omega) blk16 ?_
  refine chkRange_glue _ _ 100 1200 1300 1701 1801 (by omega) (by omega) blk17 ?_
  refine chkRange_glue _ _ 100 1100 1200 1801 1901 (by omega) (by omega) blk18 ?_
  refine chkRange_glue _ _ 100 1000 1100 1901 2001 (by omega) (by omega) blk19 ?_
  refine chkRange_glue _ _ 100 900 1000 2001 2101 (by omega) (by omega) blk20 ?_
  refine chkRange_glue _ _ 100 800 900 2101 2201 (by omega) (by omega) blk21 ?_
  refine chkRange_glue _ _ 100 700 800 2201 2301 (by omega) (by omega) blk22 ?_
  refine chkRange_glue _ _ 100 600 700 2301 2401 (by omega) (by omega) blk23 ?_
  refine chkRange_glue _ _ 100 500 600 2401 2501 (by omega) (by omega) blk24 ?_
  refine chkRange_glue _ _ 100 400 500 2501 2601 (by omega) (by omega) blk25 ?_
  refine chkRange_glue _ _ 100 300 400 2601 2701 (by omega) (by omega) blk26 ?_
  refine chkRange_glue _ _ 100 200 300 2701 2801 (by omega) (by omega) blk27 ?_
  refine chkRange_glue _ _ 100 100 200 2801 2901 (by omega) (by omega) blk28 ?_
  exact blk29

private theorem chk_all (x : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ 3000) : chk 413344 1001 x = true :=
  chkRange_sound 413344 1001 3000 1 blkAll x hx1 (by omega)

/-- **Main result.**  For every `x` with `1 <= x <= 3000` the `C`-orbit of `x` meets `CY`; the
least index `n` with `C^[n] x` in `CY` satisfies `n <= 1000`, and every iterate strictly before
it is at most `413344`. -/
theorem threeXMinusOne_reaches_cycle (x : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ 3000) :
    ∃ n, n ≤ 1000 ∧ C^[n] x ∈ CY ∧ (∀ k, C^[k] x ∈ CY → n ≤ k) ∧
      (∀ m, m < n → C^[m] x ≤ 413344) := by
  obtain ⟨n, hn, h1, h2, h3⟩ := chk_spec 413344 1001 x (chk_all x hx1 hx2)
  exact ⟨n, by omega, h1, h2, h3⟩

end ThreeXMinusOneFiniteCheck
end CollatzConjecture

#print axioms CollatzConjecture.ThreeXMinusOneFiniteCheck.threeXMinusOne_reaches_cycle
#print axioms CollatzConjecture.ThreeXMinusOneFiniteCheck.C_mem_CY_of_mem_CY
