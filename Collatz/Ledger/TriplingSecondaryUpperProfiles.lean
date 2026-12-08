import Collatz.Ledger.TriplingSecondaryUpperRun

namespace CollatzConjecture

/-- The initial upper halving order in a resonant lower residue. -/
def triplingSecondaryUpperFirstDepth : ℕ → ℕ
  | 2 => 3
  | 3 => 4
  | 4 => 4
  | 5 => 3
  | 6 => 3
  | 7 => 5
  | 8 => 5
  | 9 => 3
  | 10 => 3
  | 11 => 4
  | 12 => 4
  | 13 => 3
  | 14 => 3
  | 15 => 6
  | 16 => 6
  | 17 => 3
  | 18 => 3
  | 19 => 4
  | 20 => 4
  | 21 => 3
  | 22 => 3
  | 23 => 5
  | 24 => 5
  | 25 => 3
  | 26 => 3
  | 27 => 4
  | 28 => 4
  | 29 => 3
  | 30 => 3
  | 31 => 7
  | 32 => 7
  | 33 => 3
  | 34 => 3
  | 35 => 4
  | 36 => 4
  | 37 => 3
  | 38 => 3
  | 39 => 5
  | 40 => 5
  | 41 => 3
  | 42 => 3
  | _ => 0

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def secondaryLowerProfile2 : TriplingSecondaryLowerProfile 2
    (triplingSecondaryUpperFirstDepth 2) :=
  ⟨5, 0, 1, 1, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile3 : TriplingSecondaryLowerProfile 3
    (triplingSecondaryUpperFirstDepth 3) :=
  ⟨8, 0, 3, 1, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile4 : TriplingSecondaryLowerProfile 4
    (triplingSecondaryUpperFirstDepth 4) :=
  ⟨10, 0, 257, 61, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile5 : TriplingSecondaryLowerProfile 5
    (triplingSecondaryUpperFirstDepth 5) :=
  ⟨11, 0, 1267, 451, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile6 : TriplingSecondaryLowerProfile 6
    (triplingSecondaryUpperFirstDepth 6) :=
  ⟨17, 2, 91217, 1522, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile7 : TriplingSecondaryLowerProfile 7
    (triplingSecondaryUpperFirstDepth 7) :=
  ⟨19, 0, 54019, 676, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile8 : TriplingSecondaryLowerProfile 8
    (triplingSecondaryUpperFirstDepth 8) :=
  ⟨19, 0, 192769, 7237, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile9 : TriplingSecondaryLowerProfile 9
    (triplingSecondaryUpperFirstDepth 9) :=
  ⟨23, 0, 8285187, 58321, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile10 : TriplingSecondaryLowerProfile 10
    (triplingSecondaryUpperFirstDepth 10) :=
  ⟨25, 0, 11150337, 58867, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile11 : TriplingSecondaryLowerProfile 11
    (triplingSecondaryUpperFirstDepth 11) :=
  ⟨24, 0, 2952739, 93532, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile12 : TriplingSecondaryLowerProfile 12
    (triplingSecondaryUpperFirstDepth 12) :=
  ⟨31, 5, 1991880545, 1478801, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile13 : TriplingSecondaryLowerProfile 13
    (triplingSecondaryUpperFirstDepth 13) :=
  ⟨31, 2, 1301579283, 2898934, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile14 : TriplingSecondaryLowerProfile 14
    (triplingSecondaryUpperFirstDepth 14) :=
  ⟨39, 6, 339736276145, 8867290, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile15 : TriplingSecondaryLowerProfile 15
    (triplingSecondaryUpperFirstDepth 15) :=
  ⟨34, 0, 1478031875, 3703429, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile16 : TriplingSecondaryLowerProfile 16
    (triplingSecondaryUpperFirstDepth 16) :=
  ⟨34, 0, 6219300353, 46750150, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile17 : TriplingSecondaryLowerProfile 17
    (triplingSecondaryUpperFirstDepth 17) :=
  ⟨47, 2, 114402514766627, 314925886, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile18 : TriplingSecondaryLowerProfile 18
    (triplingSecondaryUpperFirstDepth 18) :=
  ⟨47, 2, 131959163825761, 1089766864, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile19 : TriplingSecondaryLowerProfile 19
    (triplingSecondaryUpperFirstDepth 19) :=
  ⟨43, 2, 2361024166211, 935913503, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile20 : TriplingSecondaryLowerProfile 20
    (triplingSecondaryUpperFirstDepth 20) :=
  ⟨54, 6, 17502080091241921, 10162867189, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile21 : TriplingSecondaryLowerProfile 21
    (triplingSecondaryUpperFirstDepth 21) :=
  ⟨59, 0, 274307464680540979, 14932601857, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile22 : TriplingSecondaryLowerProfile 22
    (triplingSecondaryUpperFirstDepth 22) :=
  ⟨53, 2, 4366228764350737, 45635790187, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile23 : TriplingSecondaryLowerProfile 23
    (triplingSecondaryUpperFirstDepth 23) :=
  ⟨64, 4, 5851711772136717635, 89592842879, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile24 : TriplingSecondaryLowerProfile 24
    (triplingSecondaryUpperFirstDepth 24) :=
  ⟨64, 4, 8099485281948756417, 372022379360, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile25 : TriplingSecondaryLowerProfile 25
    (triplingSecondaryUpperFirstDepth 25) :=
  ⟨58, 1, 266708090122311235, 2352063614780, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile26 : TriplingSecondaryLowerProfile 26
    (triplingSecondaryUpperFirstDepth 26) :=
  ⟨58, 1, 281056280808578241, 7435795271438, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile27 : TriplingSecondaryLowerProfile 27
    (triplingSecondaryUpperFirstDepth 27) :=
  ⟨65, 5, 6354066084450390115, 3940008341804, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile28 : TriplingSecondaryLowerProfile 28
    (triplingSecondaryUpperFirstDepth 28) :=
  ⟨65, 5, 14415851410623164449, 26816800796765, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile29 : TriplingSecondaryLowerProfile 29
    (triplingSecondaryUpperFirstDepth 29) :=
  ⟨58, 2, 170537478632750163, 121819757546243, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile30 : TriplingSecondaryLowerProfile 30
    (triplingSecondaryUpperFirstDepth 30) :=
  ⟨80, 5, 194905760655255967885681, 99582704898812, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile31 : TriplingSecondaryLowerProfile 31
    (triplingSecondaryUpperFirstDepth 31) :=
  ⟨77, 2, 12313579307627499439107, 150992298676096, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile32 : TriplingSecondaryLowerProfile 32
    (triplingSecondaryUpperFirstDepth 32) :=
  ⟨67, 0, 120029715954569997313, 4521478547323183, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile33 : TriplingSecondaryLowerProfile 33
    (triplingSecondaryUpperFirstDepth 33) :=
  ⟨77, 6, 147140701738924894031203, 16238496546289171, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile34 : TriplingSecondaryLowerProfile 34
    (triplingSecondaryUpperFirstDepth 34) :=
  ⟨77, 6, 99418809730251180289825, 32915678245955740, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile35 : TriplingSecondaryLowerProfile 35
    (triplingSecondaryUpperFirstDepth 35) :=
  ⟨80, 0, 1093601151445075335172995, 135776458177434883, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile36 : TriplingSecondaryLowerProfile 36
    (triplingSecondaryUpperFirstDepth 36) :=
  ⟨64, 0, 7607507783995573889, 185698804373602045, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile37 : TriplingSecondaryLowerProfile 37
    (triplingSecondaryUpperFirstDepth 37) :=
  ⟨79, 0, 294719875452790400588147, 658639005848485126, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile38 : TriplingSecondaryLowerProfile 38
    (triplingSecondaryUpperFirstDepth 38) :=
  ⟨79, 0, 501215231689139858431441, 3360342441194469304, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile39 : TriplingSecondaryLowerProfile 39
    (triplingSecondaryUpperFirstDepth 39) :=
  ⟨84, 6, 7094240267313124878145411, 4458989462834525015, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile40 : TriplingSecondaryLowerProfile 40
    (triplingSecondaryUpperFirstDepth 40) :=
  ⟨84, 6, 15259955498327086156247681, 28774320380948382617, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile41 : TriplingSecondaryLowerProfile 41
    (triplingSecondaryUpperFirstDepth 41) :=
  ⟨83, 0, 1988664862767882353537155, 22499074744179023800, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def secondaryLowerProfile42 : TriplingSecondaryLowerProfile 42
    (triplingSecondaryUpperFirstDepth 42) :=
  ⟨83, 0, 3886690473228305250395521, 131918063875691383009, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

theorem triplingSecondaryLower_profile {D : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 42) :
    Nonempty (TriplingSecondaryLowerProfile D (triplingSecondaryUpperFirstDepth D)) := by
  interval_cases D
  · exact ⟨secondaryLowerProfile2⟩
  · exact ⟨secondaryLowerProfile3⟩
  · exact ⟨secondaryLowerProfile4⟩
  · exact ⟨secondaryLowerProfile5⟩
  · exact ⟨secondaryLowerProfile6⟩
  · exact ⟨secondaryLowerProfile7⟩
  · exact ⟨secondaryLowerProfile8⟩
  · exact ⟨secondaryLowerProfile9⟩
  · exact ⟨secondaryLowerProfile10⟩
  · exact ⟨secondaryLowerProfile11⟩
  · exact ⟨secondaryLowerProfile12⟩
  · exact ⟨secondaryLowerProfile13⟩
  · exact ⟨secondaryLowerProfile14⟩
  · exact ⟨secondaryLowerProfile15⟩
  · exact ⟨secondaryLowerProfile16⟩
  · exact ⟨secondaryLowerProfile17⟩
  · exact ⟨secondaryLowerProfile18⟩
  · exact ⟨secondaryLowerProfile19⟩
  · exact ⟨secondaryLowerProfile20⟩
  · exact ⟨secondaryLowerProfile21⟩
  · exact ⟨secondaryLowerProfile22⟩
  · exact ⟨secondaryLowerProfile23⟩
  · exact ⟨secondaryLowerProfile24⟩
  · exact ⟨secondaryLowerProfile25⟩
  · exact ⟨secondaryLowerProfile26⟩
  · exact ⟨secondaryLowerProfile27⟩
  · exact ⟨secondaryLowerProfile28⟩
  · exact ⟨secondaryLowerProfile29⟩
  · exact ⟨secondaryLowerProfile30⟩
  · exact ⟨secondaryLowerProfile31⟩
  · exact ⟨secondaryLowerProfile32⟩
  · exact ⟨secondaryLowerProfile33⟩
  · exact ⟨secondaryLowerProfile34⟩
  · exact ⟨secondaryLowerProfile35⟩
  · exact ⟨secondaryLowerProfile36⟩
  · exact ⟨secondaryLowerProfile37⟩
  · exact ⟨secondaryLowerProfile38⟩
  · exact ⟨secondaryLowerProfile39⟩
  · exact ⟨secondaryLowerProfile40⟩
  · exact ⟨secondaryLowerProfile41⟩
  · exact ⟨secondaryLowerProfile42⟩

/-- An actual secondary upper halving run after a short resonant initial run. -/
def TriplingSecondaryUpperReturnCovered (b : ℕ) : Prop :=
  ∃ d D u v H X : ℕ, d ≤ 39 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    Odd v ∧ Odd X ∧ 3 ^ D * u = 1 + 2 ^ (triplingSecondaryUpperFirstDepth D) * v ∧
    3 * v + 1 = 2 ^ (H + 1) * X ∧ 720 ≤ triplingSecondaryUpperFirstDepth D + H + 1

theorem triplingAgreement_of_secondaryUpperReturnCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb9 : b % 9 = 1) (h : TriplingSecondaryUpperReturnCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, u, v, H, X, hd, hphase, hb, hv, hx, hu, hstep, hG⟩ := h
  obtain ⟨profile⟩ := triplingSecondaryLower_profile (show 2 ≤ D by omega) (show D ≤ 42 by omega)
  exact triplingAgreement_of_secondaryUpperReturnWithProfile hp hW profile hd hphase hb hb9
    hv hx hu hstep hG hbelow

#print axioms triplingSecondaryLower_profile
#print axioms triplingAgreement_of_secondaryUpperReturnCovered

end CollatzConjecture
