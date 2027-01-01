import Collatz.Community.Ledger.ThreeLow224RankWindow

/-! Exact height-two price of 163/226 mod 288 donors (n-5d63175417), on the landed catalogue
definitions. Unlike `HeightTwoDonor163226Price.price_of_branches`, no branch fact is assumed:
the donor is non-Bottom, has tier 0 and is not Free, so its rank is `weight 5 * (152 c)`.
Its `ThreeExtendedSkipRank.W` is the non-Bottom branch, and `ThreeLow224RankWindow.W 1` is the
scaled branch. -/

namespace CollatzConjecture.HeightTwoDonor163226Exact
open TriplingNineStackedThree

variable {c : ℕ}

theorem not_bottom (hc : c % 288 = 163 ∨ c % 288 = 226) : ¬ Bottom c := by
  unfold Bottom; omega

theorem mod_nine (hc : c % 288 = 163 ∨ c % 288 = 226) : c % 9 = 1 := by omega

theorem tier_zero (hc : c % 288 = 163 ∨ c % 288 = 226) : tier c = 0 := by
  delta tier; split_ifs <;> omega

theorem not_free (hc : c % 288 = 163 ∨ c % 288 = 226) : ¬ Free c := by
  rintro ⟨h9, -⟩
  have divs : TriplingClockTwoNine.marks.all (fun m => decide (m.1 ∣ 576)) = true := by decide
  have fin : ∀ i ∈ [163, 451, 226, 514], ¬ Free9 i := by decide +kernel
  have hmem : c % 576 ∈ [163, 451, 226, 514] := by simp only [List.mem_cons]; omega
  refine fin _ hmem fun m hm => ?_
  rw [Nat.mod_mod_of_dvd c (of_decide_eq_true (List.all_eq_true.mp divs m hm))]
  exact h9 m hm

theorem rank_eq (hc : c % 288 = 163 ∨ c % 288 = 226) : rank c = weight 5 * (152 * c) := by
  delta rank; exact ite_eq_right (not_free hc)

theorem extended_eq (hc : c % 288 = 163 ∨ c % 288 = 226) :
    ThreeExtendedSkipRank.W c = 2097152 * rank c := by
  delta ThreeExtendedSkipRank.W; exact ite_eq_left (Or.inl (not_bottom hc))

/-- The exact height-two price: `W c = 736797427125616178341347328000 * c`. -/
theorem price (hc : c % 288 = 163 ∨ c % 288 = 226) :
    ThreeLow224RankWindow.W 1 c = 736797427125616178341347328000 * c := by
  delta ThreeLow224RankWindow.W
  rw [ite_eq_right (fun h => by omega), ite_eq_right (by rintro (h | h) <;> omega),
    extended_eq hc, rank_eq hc, show weight 5 = 2311397311328637532 by decide]
  ring

/-- The rate is above `10^22` times the caller rate `16384000`, and a discount above `152`
would need a rate below `107789.47`. -/
theorem no_discount : 10 ^ 22 * 16384000 < 736797427125616178341347328000 ∧
    152 * 107790 < 736797427125616178341347328000 := by norm_num

end CollatzConjecture.HeightTwoDonor163226Exact
