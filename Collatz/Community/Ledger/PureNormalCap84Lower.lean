import Collatz.Community.Ledger.PureNormalClockRigidity
import Collatz.Community.Ledger.PureParityLargeGapExclusion
import Collatz.Community.Ledger.PureCrossedOddPump

namespace CollatzConjecture.PureNormalCap84Lower
open Function PureParitySuffixBounds PureParityWordOrbit

private theorem notThree (w : ℕ) (row : w%9=1) : ¬3∣w := by
  intro div
  have small := Nat.mod_mod_of_dvd w (by decide : 3∣9)
  rw [row, Nat.mod_eq_zero_of_dvd div] at small
  exact (by decide : ¬ (1 : ℕ)%3=0) small

private theorem gradeLt (t s w : ℕ) (hw : 0<w)
    (smaller : 2^(812+66*s)*w < 2^(812+66*t)) : s<t := by
  by_contra! order
  have big : (2:ℕ)^(812+66*t) ≤ 2^(812+66*s) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have multi : (2:ℕ)^(812+66*s) ≤ 2^(812+66*s)*w := by
    calc
      _ = (2:ℕ)^(812+66*s)*1 := by rw [Nat.mul_one]
      _ ≤ _ := Nat.mul_le_mul_left _ (show 1≤w from hw)
  omega

private theorem multipleSix (m : ℕ) (h : (2:ℕ)^m%9=1) : m%6=0 := by
  have phase : Nat.ModEq 9 ((2:ℕ)^6) 1 := by decide
  have same : Nat.ModEq 9 ((2:ℕ)^m) (2^(m%6)) := by
    calc
      _ = 2^(m%6)*((2:ℕ)^6)^(m/6) := by
        conv_lhs => rw [← Nat.mod_add_div m 6, pow_add, pow_mul]
      _ ≡ 2^(m%6)*1^(m/6) [MOD 9] := (Nat.ModEq.refl _).mul (phase.pow _)
      _ = _ := by simp
  change (2:ℕ)^m%9=2^(m%6)%9 at same
  rw [h] at same
  have bound := Nat.mod_lt m (by decide : 0<6)
  interval_cases hrem : m%6 <;> norm_num [hrem] at same <;> norm_num [hrem]

private theorem odd_le (r x : ℕ) : oddCount (orbitWord r x) ≤ r := by
  simpa only [wordLength] using oddCount_le (orbitWord r x)

/-- At the original post-exit clock cap 84 a smaller normal donor's upper
exit cannot meet the pure parent's lower exit, for natural grades. -/
theorem crossed (t s w r q : ℕ)
    (row : w%9=1) (smaller : 2^(812+66*s)*w < 2^(812+66*t))
    (hr : r≤84) (hq : q≤84) :
    shortcutStep^[r] (3^(808+66*t)-1) ≠ shortcutStep^[q] (w*3^(517+42*s)-17) := by
  intro hit
  have hw : 0<w := by omega
  have grade := gradeLt t s w hw smaller
  obtain ⟨lead,_,_⟩ := PureNormalClockRigidity.contact 84 r q (808+66*t) (517+42*s)
    1 17 w hr hq (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) hw (notThree w row) hit
  have odd := odd_le q (w*3^(517+42*s)-17)
  omega

/-- A smaller normal donor meeting the pure lower exit by original cap 84
must use the immediately preceding grade and one of the two small gaps.
The surviving gaps still have to pass their effective paired tests. -/
theorem direct (t s w r q : ℕ)
    (row : w%9=1) (smaller : 2^(812+66*s)*w < 2^(812+66*t))
    (hr : r≤84) (hq : q≤84)
    (hit : shortcutStep^[r] (3^(808+66*t)-1) =
      shortcutStep^[q] (w*3^(808+66*s)-1)) :
    s+1=t ∧ ((w=2^54 ∧ q=r+54) ∨ (w=2^60 ∧ q=r+60)) := by
  have hw : 0<w := by omega
  have earlier := gradeLt t s w hw smaller
  obtain ⟨lead,order,cofactor⟩ := PureNormalClockRigidity.contact 84 r q (808+66*t) (808+66*s)
    1 1 w hr hq (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) hw (notThree w row) hit
  have odd := odd_le q (w*3^(808+66*s)-1)
  have adjacent : s+1=t := by omega
  let m := q-r
  have dyadic : w=2^m := cofactor
  have phase : (2:ℕ)^m%9=1 := by rw [←dyadic]; exact row
  have divisible := multipleSix m phase
  have mSmall : m<66 := by
    by_contra! bad
    have wide : (2:ℕ)^(812+66*t) ≤ 2^(812+66*s+m) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [dyadic,← pow_add] at smaller
    omega
  let gap := 66-m
  have gapMod : gap%6=0 := by unfold gap; omega
  have endClock : q=r+m := by unfold m; omega
  have meet := hit
  rw [dyadic,endClock,iterate_add_apply,
    PureCrossedOddPump.oddRun m (3^(808+66*s)) (by positivity),← pow_add] at meet
  have effective : m+(808+66*s)=808+66*t-gap := by unfold gap; omega
  rw [effective] at meet
  have smallGap : gap<18 := by
    by_contra! big
    exact PureParityLargeGapExclusion.lower t gap r big
      (by unfold gap; omega) gapMod (by unfold gap; omega) meet
  have options : m=54 ∨ m=60 := by unfold gap at smallGap; omega
  refine ⟨adjacent,?_⟩
  rcases options with opt | opt
  · left
    exact ⟨dyadic.trans (congrArg (2^·) opt), by omega⟩
  · right
    exact ⟨dyadic.trans (congrArg (2^·) opt), by omega⟩

#print axioms crossed
#print axioms direct
end CollatzConjecture.PureNormalCap84Lower
