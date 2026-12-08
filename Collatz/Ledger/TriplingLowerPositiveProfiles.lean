import Collatz.Ledger.TriplingLowerPositiveRun

namespace CollatzConjecture

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

private def lowerPositiveUpperProfile2 : TriplingLowerPositiveUpperProfile 2 :=
  ⟨3, 1, 0, 0, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile4 : TriplingLowerPositiveUpperProfile 4 :=
  ⟨4, 5, 4, 1, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile6 : TriplingLowerPositiveUpperProfile 6 :=
  ⟨3, 91, 59, 33, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile8 : TriplingLowerPositiveUpperProfile 8 :=
  ⟨5, 205, 19, 7, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile10 : TriplingLowerPositiveUpperProfile 10 :=
  ⟨3, 7381, 29, 10, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile12 : TriplingLowerPositiveUpperProfile 12 :=
  ⟨4, 33215, 85, 44, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile14 : TriplingLowerPositiveUpperProfile 14 :=
  ⟨3, 597871, 86, 42, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile16 : TriplingLowerPositiveUpperProfile 16 :=
  ⟨6, 672605, 64, 28, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile18 : TriplingLowerPositiveUpperProfile 18 :=
  ⟨3, 48427561, 124, 62, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile20 : TriplingLowerPositiveUpperProfile 20 :=
  ⟨4, 217924025, 93, 41, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile22 : TriplingLowerPositiveUpperProfile 22 :=
  ⟨3, 3922632451, 170, 87, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile24 : TriplingLowerPositiveUpperProfile 24 :=
  ⟨5, 8825923015, 271, 150, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile26 : TriplingLowerPositiveUpperProfile 26 :=
  ⟨3, 317733228541, 254, 136, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile28 : TriplingLowerPositiveUpperProfile 28 :=
  ⟨4, 1429799528435, 215, 110, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile30 : TriplingLowerPositiveUpperProfile 30 :=
  ⟨3, 25736391511831, 254, 132, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile32 : TriplingLowerPositiveUpperProfile 32 :=
  ⟨7, 14476720225405, 250, 130, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile34 : TriplingLowerPositiveUpperProfile 34 :=
  ⟨3, 2084647712458321, 300, 157, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile36 : TriplingLowerPositiveUpperProfile 36 :=
  ⟨4, 9380914706062445, 299, 155, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile38 : TriplingLowerPositiveUpperProfile 38 :=
  ⟨3, 168856464709124011, 300, 153, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile40 : TriplingLowerPositiveUpperProfile 40 :=
  ⟨5, 379927045595529025, 298, 151, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def lowerPositiveUpperProfile42 : TriplingLowerPositiveUpperProfile 42 :=
  ⟨3, 13677373641439044901, 300, 149, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

theorem triplingLowerPositive_upperProfile {D : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 42)
    (he : Even D) : Nonempty (TriplingLowerPositiveUpperProfile D) := by
  have hm := Nat.even_iff.mp he
  interval_cases D
  · exact ⟨lowerPositiveUpperProfile2⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile4⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile6⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile8⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile10⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile12⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile14⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile16⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile18⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile20⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile22⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile24⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile26⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile28⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile30⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile32⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile34⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile36⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile38⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile40⟩
  · norm_num at hm
  · exact ⟨lowerPositiveUpperProfile42⟩

/-- The lower arm follows the positive cycle for a long time in either initial odd residue. -/
def TriplingLowerPositiveRunCovered (b : ℕ) : Prop :=
  ∃ d D δ u s t : ℕ, d ≤ 39 ∧ δ ≤ 1 ∧ (D = d + 2 ∨ D = d + 3) ∧ Even (D + δ) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ s * t ∧ Odd t ∧ 510 ≤ s

theorem triplingAgreement_of_lowerPositiveRunCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingLowerPositiveRunCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, s, t, hd, hδ, hphase, hEven, hb, hu, ht, hs⟩ := h
  have hmin : 2 ≤ D + δ := by omega
  have hmax : D + δ ≤ 42 := by have h := Nat.even_iff.mp hEven; omega
  obtain ⟨profile⟩ := triplingLowerPositive_upperProfile hmin hmax hEven
  exact triplingAgreement_of_lowerPositiveRunWithProfile hp hW profile hδ hphase hb hu ht hs hbelow

#print axioms triplingLowerPositive_upperProfile
#print axioms triplingAgreement_of_lowerPositiveRunCovered

end CollatzConjecture
