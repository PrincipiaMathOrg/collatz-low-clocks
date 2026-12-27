import Mathlib

/-!
# The oriented symbolic pair: soundness and the signed gap rule

Two arms `A, B : ℤ` with `B = 3^d A + c` (`d : ℕ`) take one shortcut step
`Tz z = z/2` (`z` even), `(3z+1)/2` (`z` odd). The oriented pair recursion of n-4b55bd8061
(with the swap at `d = 0`) is `stepP`. It is **sound** (`stepP_sound`): the new state
describes the new arms exactly, with the roles of `A` and `B` exchanged precisely when the
flag flips.

`vB` records whether the `V`-arm is `B`. The **signed gap** `gap = d` (`vB`), `-d` (otherwise)
is the tripling exponent of `V` minus that of the donor. At an agreement step (`c` even) it does
not move (`gap_even`). At a disagreement step (`c` odd) it moves by `+1` if `V` is odd and by `-1`
if `V` is even (`gap_odd`), in both orientations. Hence, under any law on the parity bits of `V`,
the drift of the gap is set by `V`'s bits alone, whatever the donor (n-86461938a3). At `d = 0`
with `c ≠ 0` even, the state stays at `d = 0` with `c ≠ 0` (`zero_stay`): the arms cannot merge
on an agreement step.
-/

namespace CollatzConjecture.SignedGapPair

/-- The shortcut map on `ℤ`. -/
def Tz (z : ℤ) : ℤ := if z % 2 = 0 then z / 2 else (3 * z + 1) / 2

/-- A state: `B = 3^d A + c`; `vB` says whether the `V`-arm is `B`. -/
structure St where
  d : ℕ
  c : ℤ
  vB : Bool

/-- One step, given the parities `pA`, `pB` of the arms. -/
def stepP (s : St) (pA pB : ℤ) : St :=
  if s.c % 2 = 0 then
    if pA = 1 then ⟨s.d, (3 * s.c + 1 - 3 ^ s.d) / 2, s.vB⟩ else ⟨s.d, s.c / 2, s.vB⟩
  else if pB = 1 then ⟨s.d + 1, (3 * s.c + 1) / 2, s.vB⟩
  else if 1 ≤ s.d then ⟨s.d - 1, (s.c - 3 ^ (s.d - 1)) / 2, s.vB⟩
  else ⟨1, (1 - 3 * s.c) / 2, !s.vB⟩

/-- One step driven by the `V` parity bit `b`. -/
def step (s : St) (b : ℤ) : St :=
  stepP s (if s.vB then (b - s.c) % 2 else b % 2) (if s.vB then b % 2 else (b + s.c) % 2)

/-- The signed gap: tripling exponent of `V` minus that of the donor. -/
def gap (s : St) : ℤ := if s.vB then (s.d : ℤ) else -(s.d : ℤ)

theorem pow_three_odd (d : ℕ) : (3 : ℤ) ^ d % 2 = 1 :=
  Int.odd_iff.mp (Odd.pow (by decide))

/-- **Soundness** of the recursion. -/
theorem stepP_sound {A B : ℤ} {s : St} (h : B = 3 ^ s.d * A + s.c) :
    ((stepP s (A % 2) (B % 2)).vB = s.vB →
      Tz B = 3 ^ (stepP s (A % 2) (B % 2)).d * Tz A + (stepP s (A % 2) (B % 2)).c) ∧
    ((stepP s (A % 2) (B % 2)).vB ≠ s.vB →
      Tz A = 3 ^ (stepP s (A % 2) (B % 2)).d * Tz B + (stepP s (A % 2) (B % 2)).c) := by
  obtain ⟨d, c, vB⟩ := s
  simp only at h ⊢
  set P : ℤ := 3 ^ d with hPdef
  have hP := pow_three_odd d
  rw [← hPdef] at hP
  obtain ⟨k, hk⟩ : ∃ k, P = 2 * k + 1 := ⟨P / 2, by omega⟩
  have hPA : P * A = 2 * (k * A) + A := by rw [hk]; ring
  have hBp : B % 2 = (A + c) % 2 := by rw [h, hPA]; omega
  unfold stepP Tz
  simp only
  by_cases hc : c % 2 = 0
  · rw [if_pos hc]
    by_cases hA : A % 2 = 1
    · have hB : B % 2 = 1 := by omega
      rw [if_pos hA, if_neg (show ¬ B % 2 = 0 by omega), if_neg (show ¬ A % 2 = 0 by omega)]
      simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
      intro _
      have e1 : 2 * ((3 * A + 1) / 2) = 3 * A + 1 := by omega
      have e2 : 2 * ((3 * B + 1) / 2) = 3 * B + 1 := by omega
      have e3 : 2 * ((3 * c + 1 - P) / 2) = 3 * c + 1 - P := by omega
      have : 2 * ((3 * B + 1) / 2) = 2 * (P * ((3 * A + 1) / 2) + (3 * c + 1 - P) / 2) := by
        rw [mul_add, e2, show 2 * (P * ((3 * A + 1) / 2)) = P * (2 * ((3 * A + 1) / 2)) by ring,
          e1, e3, h]; ring
      linarith
    · have hA0 : A % 2 = 0 := by omega
      have hB : B % 2 = 0 := by omega
      rw [if_neg hA, if_pos hA0, if_pos hB]
      simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
      intro _
      have e1 : 2 * (A / 2) = A := by omega
      have e2 : 2 * (B / 2) = B := by omega
      have e3 : 2 * (c / 2) = c := by omega
      have : 2 * (B / 2) = 2 * (P * (A / 2) + c / 2) := by
        rw [mul_add, e2, show 2 * (P * (A / 2)) = P * (2 * (A / 2)) by ring, e1, e3, h]
      linarith
  · have hc1 : c % 2 = 1 := by omega
    rw [if_neg hc]
    by_cases hB : B % 2 = 1
    · have hA0 : A % 2 = 0 := by omega
      rw [if_pos hB, if_pos hA0, if_neg (show ¬ B % 2 = 0 by omega)]
      simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
      intro _
      have e1 : 2 * (A / 2) = A := by omega
      have e2 : 2 * ((3 * B + 1) / 2) = 3 * B + 1 := by omega
      have e3 : 2 * ((3 * c + 1) / 2) = 3 * c + 1 := by omega
      have : 2 * ((3 * B + 1) / 2) = 2 * (3 ^ (d + 1) * (A / 2) + (3 * c + 1) / 2) := by
        rw [mul_add, e2, show 2 * (3 ^ (d + 1) * (A / 2)) = 3 ^ (d + 1) * (2 * (A / 2)) by ring,
          e1, e3, h, pow_succ, ← hPdef]; ring
      linarith
    · have hB0 : B % 2 = 0 := by omega
      have hA1 : A % 2 = 1 := by omega
      rw [if_neg hB, if_neg (show ¬ A % 2 = 0 by omega), if_pos hB0]
      by_cases hd : 1 ≤ d
      · rw [if_pos hd]
        simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
        intro _
        set Q : ℤ := 3 ^ (d - 1) with hQ
        have hPQ : P = 3 * Q := by
          rw [hPdef, hQ, ← pow_succ', Nat.sub_add_cancel hd]
        have hQo : Q % 2 = 1 := by rw [hQ]; exact pow_three_odd _
        have e1 : 2 * ((3 * A + 1) / 2) = 3 * A + 1 := by omega
        have e2 : 2 * (B / 2) = B := by omega
        have e3 : 2 * ((c - Q) / 2) = c - Q := by omega
        have : 2 * (B / 2) = 2 * (Q * ((3 * A + 1) / 2) + (c - Q) / 2) := by
          rw [mul_add, e2, show 2 * (Q * ((3 * A + 1) / 2)) = Q * (2 * ((3 * A + 1) / 2)) by ring,
            e1, e3, h, hPQ]; ring
        linarith
      · rw [if_neg hd]
        have hd0 : d = 0 := by omega
        have hP1 : P = 1 := by rw [hPdef, hd0, pow_zero]
        simp only [Bool.not_eq_self, IsEmpty.forall_iff, ne_eq, not_false_eq_true,
          forall_const, true_and]
        have e1 : 2 * ((3 * A + 1) / 2) = 3 * A + 1 := by omega
        have e2 : 2 * (B / 2) = B := by omega
        have e3 : 2 * ((1 - 3 * c) / 2) = 1 - 3 * c := by omega
        have : 2 * ((3 * A + 1) / 2) = 2 * (3 ^ 1 * (B / 2) + (1 - 3 * c) / 2) := by
          rw [mul_add, e1, show 2 * (3 ^ 1 * (B / 2)) = 3 * (2 * (B / 2)) by ring, e2, e3, h, hP1]
          ring
        linarith

/-- `step` feeds `stepP` the true parities of the arms when `b` is the parity of `V`. -/
theorem step_eq {A B : ℤ} {s : St} (h : B = 3 ^ s.d * A + s.c) {b : ℤ}
    (hb : b = (if s.vB then B else A) % 2) : step s b = stepP s (A % 2) (B % 2) := by
  have hP := pow_three_odd s.d
  obtain ⟨k, hk⟩ : ∃ k, (3 : ℤ) ^ s.d = 2 * k + 1 := ⟨3 ^ s.d / 2, by omega⟩
  have hPA : (3 : ℤ) ^ s.d * A = 2 * (k * A) + A := by rw [hk]; ring
  have hBp : B % 2 = (A + s.c) % 2 := by rw [h, hPA]; omega
  unfold step
  cases hv : s.vB <;> simp only [hv, if_true, if_false, Bool.false_eq_true] at hb ⊢
  · congr 1 <;> omega
  · congr 1 <;> omega

/-- **Agreement steps keep the gap.** -/
theorem gap_even (s : St) (pA pB : ℤ) (hc : s.c % 2 = 0) : gap (stepP s pA pB) = gap s := by
  unfold stepP gap
  rw [if_pos hc]
  split_ifs <;> simp_all

/-- **Disagreement steps move the gap by the parity of `V`.** -/
theorem gap_odd (s : St) {b : ℤ} (hb : b = 0 ∨ b = 1) (hc : s.c % 2 = 1) :
    gap (step s b) = gap s + (if b = 1 then 1 else -1) := by
  obtain ⟨d, c, vB⟩ := s
  simp only at hc
  unfold step stepP gap
  simp only
  rw [if_neg (show ¬ c % 2 = 0 by omega)]
  rcases hb with rfl | rfl <;> cases vB
  · -- `V = A` even, so `B` odd
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [if_pos (show (0 + c) % 2 = 1 by omega)]
    norm_num; ring
  · -- `V = B` even
    simp only [↓reduceIte]
    rw [if_neg (show ¬ (0 : ℤ) % 2 = 1 by norm_num)]
    by_cases hd : 1 ≤ d
    · rw [if_pos hd]; simp only [↓reduceIte]; rw [Nat.cast_sub hd]; push_cast; ring
    · rw [if_neg hd]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have : d = 0 := by omega
      subst this; norm_num
  · -- `V = A` odd, so `B` even
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [if_neg (show ¬ (1 + c) % 2 = 1 by omega)]
    by_cases hd : 1 ≤ d
    · rw [if_pos hd]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [Nat.cast_sub hd]; push_cast; ring
    · rw [if_neg hd]; simp only [Bool.not_false, ↓reduceIte]
      have : d = 0 := by omega
      subst this; norm_num
  · -- `V = B` odd
    simp only [↓reduceIte]
    rw [if_pos (show (1 : ℤ) % 2 = 1 by norm_num)]
    simp only [↓reduceIte]; push_cast; ring

/-- **No merge on an agreement step at gap zero.** -/
theorem zero_stay (s : St) (pA pB : ℤ) (hd : s.d = 0) (hc0 : s.c ≠ 0) (hc : s.c % 2 = 0) :
    (stepP s pA pB).d = 0 ∧ (stepP s pA pB).c ≠ 0 := by
  unfold stepP
  rw [if_pos hc]
  split_ifs
  · refine ⟨hd, ?_⟩
    simp only [hd, pow_zero]
    omega
  · exact ⟨hd, by simp only; omega⟩

end CollatzConjecture.SignedGapPair
