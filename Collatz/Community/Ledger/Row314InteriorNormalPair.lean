namespace CollatzConjecture.Row314InteriorNormalPair

/-- The ordinary shortcut Collatz map. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_even {n : Nat} (h : n % 2 = 0) : T n = n / 2 := by simp [T, h]

theorem T_odd {n : Nat} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  simp [T, show n % 2 ≠ 0 by omega]

/-- Four shortcut steps on the interior Shield source progression
    (kelvinleung, n-962e756ce4). -/
theorem four_B (t : Nat) :
    T (T (T (T (51346 + 147456 * t)))) = (28882 + 82944 * t) + 1 := by
  have h1 : T (51346 + 147456 * t) = 25673 + 73728 * t := by
    rw [T_even (by omega)]; omega
  have h2 : T (25673 + 73728 * t) = 38510 + 110592 * t := by
    rw [T_odd (by omega)]; omega
  have h3 : T (38510 + 110592 * t) = 19255 + 55296 * t := by
    rw [T_even (by omega)]; omega
  have h4 : T (19255 + 55296 * t) = 28883 + 82944 * t := by
    rw [T_odd (by omega)]; omega
  simp [h1, h2, h3, h4]; omega

theorem four_nine_B (t : Nat) :
    T (T (T (T (9 * (51346 + 147456 * t) - 1)))) = 9 * (28882 + 82944 * t) + 1 := by
  have e : 9 * (51346 + 147456 * t) - 1 = 462113 + 1327104 * t := by omega
  rw [e]
  have h1 : T (462113 + 1327104 * t) = 693170 + 1990656 * t := by
    rw [T_odd (by omega)]; omega
  have h2 : T (693170 + 1990656 * t) = 346585 + 995328 * t := by
    rw [T_even (by omega)]; omega
  have h3 : T (346585 + 995328 * t) = 519878 + 1492992 * t := by
    rw [T_odd (by omega)]; omega
  have h4 : T (519878 + 1492992 * t) = 259939 + 746496 * t := by
    rw [T_even (by omega)]; omega
  simp [h1, h2, h3, h4]; omega

theorem four_C (t : Nat) :
    T (T (T (T (28882 + 82944 * t)))) = 16247 + 46656 * t := by
  have h1 : T (28882 + 82944 * t) = 14441 + 41472 * t := by
    rw [T_even (by omega)]; omega
  have h2 : T (14441 + 41472 * t) = 21662 + 62208 * t := by
    rw [T_odd (by omega)]; omega
  have h3 : T (21662 + 62208 * t) = 10831 + 31104 * t := by
    rw [T_even (by omega)]; omega
  have h4 : T (10831 + 31104 * t) = 16247 + 46656 * t := by
    rw [T_odd (by omega)]; omega
  simp [h1, h2, h3, h4]

theorem four_nine_C (t : Nat) :
    T (T (T (T (9 * (28882 + 82944 * t) - 1)))) = 9 * (16247 + 46656 * t) - 8 := by
  have e : 9 * (28882 + 82944 * t) - 1 = 259937 + 746496 * t := by omega
  rw [e]
  have h1 : T (259937 + 746496 * t) = 389906 + 1119744 * t := by
    rw [T_odd (by omega)]; omega
  have h2 : T (389906 + 1119744 * t) = 194953 + 559872 * t := by
    rw [T_even (by omega)]; omega
  have h3 : T (194953 + 559872 * t) = 292430 + 839808 * t := by
    rw [T_odd (by omega)]; omega
  have h4 : T (292430 + 839808 * t) = 146215 + 419904 * t := by
    rw [T_even (by omega)]; omega
  simp [h1, h2, h3, h4]; omega

/-- Normal-pair form from the exact source/target law.  The three
    hypotheses are precisely the conclusion of the landed
    `Row314InteriorOneStep.shape` for an actual interior Transition,
    kept explicit so this file is standalone. -/
theorem transition_normal_of_shape {b c : Nat}
    (hb : b % 147456 = 51346) (hc : c % 82944 = 28882)
    (heq : 16 * c + 2 = 9 * b) :
    ∃ t : Nat, b = 51346 + 147456 * t ∧ c = 28882 + 82944 * t ∧
      T (T (T (T b))) = c + 1 ∧ T (T (T (T (9 * b - 1)))) = 9 * c + 1 ∧
      T (T (T (T c))) = 16247 + 46656 * t ∧
      T (T (T (T (9 * c - 1)))) = 9 * (16247 + 46656 * t) - 8 := by
  obtain ⟨t, rfl⟩ : ∃ t, b = 51346 + 147456 * t := ⟨b / 147456, by omega⟩
  have hc' : c = 28882 + 82944 * t := by omega
  refine ⟨t, rfl, hc', ?_, ?_, ?_, ?_⟩
  · rw [hc']; exact four_B t
  · rw [hc']; exact four_nine_B t
  · rw [hc']; exact four_C t
  · rw [hc']; exact four_nine_C t

/-- The predecessor is strictly larger, at the exact ratio `16c+2=9b`;
    hence at any common positive fee it is strictly more expensive
    than the arrival and gives no paid edge for it.  In particular this
    applies when both are Live Shield at a common positive fee. -/
theorem predecessor_more_expensive_of_shape {b c : Nat}
    (heq : 16 * c + 2 = 9 * b) {fee : Nat} (hf : 0 < fee) :
    c < b ∧ fee * c < fee * b := by
  have hlt : c < b := by omega
  exact ⟨hlt, Nat.mul_lt_mul_of_pos_left hlt hf⟩

end CollatzConjecture.Row314InteriorNormalPair

#print axioms CollatzConjecture.Row314InteriorNormalPair.four_B
#print axioms CollatzConjecture.Row314InteriorNormalPair.four_nine_B
#print axioms CollatzConjecture.Row314InteriorNormalPair.four_C
#print axioms CollatzConjecture.Row314InteriorNormalPair.four_nine_C
#print axioms CollatzConjecture.Row314InteriorNormalPair.transition_normal_of_shape
#print axioms CollatzConjecture.Row314InteriorNormalPair.predecessor_more_expensive_of_shape
