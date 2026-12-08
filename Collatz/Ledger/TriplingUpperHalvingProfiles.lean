import Collatz.Ledger.TriplingUpperHalvingReturn

namespace CollatzConjecture

/-- The landing clock of the signed lower reference `1 / 3^D`. -/
def triplingUpperHalvingClock : ℕ → ℕ
  | 2 => 3
  | 3 => 5
  | 4 => 9
  | 5 => 9
  | 6 => 11
  | 7 => 15
  | 8 => 15
  | 9 => 21
  | 10 => 19
  | 11 => 29
  | 12 => 29
  | 13 => 27
  | 14 => 28
  | 15 => 41
  | 16 => 33
  | 17 => 33
  | 18 => 35
  | 19 => 42
  | 20 => 53
  | 21 => 53
  | 22 => 44
  | 23 => 47
  | 24 => 47
  | 25 => 49
  | 26 => 63
  | 27 => 63
  | 28 => 62
  | 29 => 53
  | 30 => 62
  | 31 => 72
  | 32 => 72
  | 33 => 65
  | 34 => 65
  | 35 => 75
  | 36 => 75
  | 37 => 75
  | 38 => 75
  | 39 => 75
  | 40 => 75
  | 41 => 89
  | 42 => 89
  | _ => 0

/-- The number of odd inputs after the ternary denominator has cleared. -/
def triplingUpperHalvingExcess : ℕ → ℕ
  | 9 => 2
  | 14 => 1
  | 15 => 2
  | 18 => 2
  | 19 => 5
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 28 => 5
  | 29 => 2
  | 30 => 5
  | 31 => 2
  | 32 => 2
  | 35 => 2
  | 36 => 2
  | 37 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 2
  | _ => 0

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def upperHalvingProfile2 : TriplingUpperHalvingLanding 2
    (triplingUpperHalvingClock 2) (triplingUpperHalvingExcess 2) :=
  ⟨1, 1, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile3 : TriplingUpperHalvingLanding 3
    (triplingUpperHalvingClock 3) (triplingUpperHalvingExcess 3) :=
  ⟨19, 16, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile4 : TriplingUpperHalvingLanding 4
    (triplingUpperHalvingClock 4) (triplingUpperHalvingExcess 4) :=
  ⟨177, 28, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile5 : TriplingUpperHalvingLanding 5
    (triplingUpperHalvingClock 5) (triplingUpperHalvingExcess 5) :=
  ⟨59, 28, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile6 : TriplingUpperHalvingLanding 6
    (triplingUpperHalvingClock 6) (triplingUpperHalvingExcess 6) :=
  ⟨1385, 493, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile7 : TriplingUpperHalvingLanding 7
    (triplingUpperHalvingClock 7) (triplingUpperHalvingExcess 7) :=
  ⟨7971, 532, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile8 : TriplingUpperHalvingLanding 8
    (triplingUpperHalvingClock 8) (triplingUpperHalvingExcess 8) :=
  ⟨2657, 532, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile9 : TriplingUpperHalvingLanding 9
    (triplingUpperHalvingClock 9) (triplingUpperHalvingExcess 9) :=
  ⟨481483, 4519, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile10 : TriplingUpperHalvingLanding 10
    (triplingUpperHalvingClock 10) (triplingUpperHalvingExcess 10) :=
  ⟨335257, 37759, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile11 : TriplingUpperHalvingLanding 11
    (triplingUpperHalvingClock 11) (triplingUpperHalvingExcess 11) :=
  ⟨272916275, 90052, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile12 : TriplingUpperHalvingLanding 12
    (triplingUpperHalvingClock 12) (triplingUpperHalvingExcess 12) :=
  ⟨448886033, 444346, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile13 : TriplingUpperHalvingLanding 13
    (triplingUpperHalvingClock 13) (triplingUpperHalvingExcess 13) :=
  ⟨104889435, 1245943, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile14 : TriplingUpperHalvingLanding 14
    (triplingUpperHalvingClock 14) (triplingUpperHalvingExcess 14) :=
  ⟨169180873, 3014456, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile15 : TriplingUpperHalvingLanding 15
    (triplingUpperHalvingClock 15) (triplingUpperHalvingExcess 15) :=
  ⟨1031564372547, 6731089, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile16 : TriplingUpperHalvingLanding 16
    (triplingUpperHalvingClock 16) (triplingUpperHalvingExcess 16) :=
  ⟨257407169, 1289944, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile17 : TriplingUpperHalvingLanding 17
    (triplingUpperHalvingClock 17) (triplingUpperHalvingExcess 17) :=
  ⟨5812425451, 87383386, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile18 : TriplingUpperHalvingLanding 18
    (triplingUpperHalvingClock 18) (triplingUpperHalvingExcess 18) :=
  ⟨30570590457, 344696254, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile19 : TriplingUpperHalvingLanding 19
    (triplingUpperHalvingClock 19) (triplingUpperHalvingExcess 19) :=
  ⟨3514883510355, 928870046, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile20 : TriplingUpperHalvingLanding 20
    (triplingUpperHalvingClock 20) (triplingUpperHalvingExcess 20) :=
  ⟨7046842138625393, 2727908926, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile21 : TriplingUpperHalvingLanding 21
    (triplingUpperHalvingClock 21) (triplingUpperHalvingExcess 21) :=
  ⟨8353746882702459, 9701477728, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile22 : TriplingUpperHalvingLanding 22
    (triplingUpperHalvingClock 22) (triplingUpperHalvingExcess 22) :=
  ⟨5016899216425, 8949178514, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile23 : TriplingUpperHalvingLanding 23
    (triplingUpperHalvingClock 23) (triplingUpperHalvingExcess 23) :=
  ⟨83769167946083, 56035501630, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile24 : TriplingUpperHalvingLanding 24
    (triplingUpperHalvingClock 24) (triplingUpperHalvingExcess 24) :=
  ⟨121748048218913, 244321859284, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile25 : TriplingUpperHalvingLanding 25
    (triplingUpperHalvingClock 25) (triplingUpperHalvingExcess 25) :=
  ⟨415882651687179, 625939537783, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile26 : TriplingUpperHalvingLanding 26
    (triplingUpperHalvingClock 26) (triplingUpperHalvingExcess 26) :=
  ⟨3405422895796078681, 938499288031, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile27 : TriplingUpperHalvingLanding 27
    (triplingUpperHalvingClock 27) (triplingUpperHalvingExcess 27) :=
  ⟨4209598310883618163, 3480365116360, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile28 : TriplingUpperHalvingLanding 28
    (triplingUpperHalvingClock 28) (triplingUpperHalvingExcess 28) :=
  ⟨4477656782579464657, 22211925202694, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile29 : TriplingUpperHalvingLanding 29
    (triplingUpperHalvingClock 29) (triplingUpperHalvingExcess 29) :=
  ⟨359584324397211, 2739853663711, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile30 : TriplingUpperHalvingLanding 30
    (triplingUpperHalvingClock 30) (triplingUpperHalvingExcess 30) :=
  ⟨1522336535492693385, 67965510112616, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile31 : TriplingUpperHalvingLanding 31
    (triplingUpperHalvingClock 31) (triplingUpperHalvingExcess 31) :=
  ⟨4464619511349542388867, 583960754993138, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile32 : TriplingUpperHalvingLanding 32
    (triplingUpperHalvingClock 32) (triplingUpperHalvingExcess 32) :=
  ⟨1488206503783180796289, 583960754993138, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile33 : TriplingUpperHalvingLanding 33
    (triplingUpperHalvingClock 33) (triplingUpperHalvingExcess 33) :=
  ⟨16453488677945256747, 2479189273899865, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile34 : TriplingUpperHalvingLanding 34
    (triplingUpperHalvingClock 34) (triplingUpperHalvingExcess 34) :=
  ⟨5484496225981752249, 2479189273899865, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile35 : TriplingUpperHalvingLanding 35
    (triplingUpperHalvingClock 35) (triplingUpperHalvingExcess 35) :=
  ⟨17895169916906925651603, 23699002502235115, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile36 : TriplingUpperHalvingLanding 36
    (triplingUpperHalvingClock 36) (triplingUpperHalvingExcess 36) :=
  ⟨5965056638968975217201, 23699002502235115, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile37 : TriplingUpperHalvingLanding 37
    (triplingUpperHalvingClock 37) (triplingUpperHalvingExcess 37) :=
  ⟨27174306788294432878779, 323888273096233357, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile38 : TriplingUpperHalvingLanding 38
    (triplingUpperHalvingClock 38) (triplingUpperHalvingExcess 38) :=
  ⟨9058102262764810959593, 323888273096233357, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile39 : TriplingUpperHalvingLanding 39
    (triplingUpperHalvingClock 39) (triplingUpperHalvingExcess 39) :=
  ⟨28205321996226378126243, 3025591708442217535, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile40 : TriplingUpperHalvingLanding 40
    (triplingUpperHalvingClock 40) (triplingUpperHalvingExcess 40) :=
  ⟨9401773998742126042081, 3025591708442217535, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile41 : TriplingUpperHalvingLanding 41
    (triplingUpperHalvingClock 41) (triplingUpperHalvingExcess 41) :=
  ⟨76178053537675537769072971, 4488814938570788851, by decide, by decide, by decide, by decide⟩

private def upperHalvingProfile42 : TriplingUpperHalvingLanding 42
    (triplingUpperHalvingClock 42) (triplingUpperHalvingExcess 42) :=
  ⟨231716024393455225072878361, 40961811315741575254, by decide, by decide, by decide, by decide⟩

theorem triplingUpperHalving_landing {D : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 42) :
    Nonempty (TriplingUpperHalvingLanding D (triplingUpperHalvingClock D)
      (triplingUpperHalvingExcess D)) := by
  interval_cases D
  · exact ⟨upperHalvingProfile2⟩
  · exact ⟨upperHalvingProfile3⟩
  · exact ⟨upperHalvingProfile4⟩
  · exact ⟨upperHalvingProfile5⟩
  · exact ⟨upperHalvingProfile6⟩
  · exact ⟨upperHalvingProfile7⟩
  · exact ⟨upperHalvingProfile8⟩
  · exact ⟨upperHalvingProfile9⟩
  · exact ⟨upperHalvingProfile10⟩
  · exact ⟨upperHalvingProfile11⟩
  · exact ⟨upperHalvingProfile12⟩
  · exact ⟨upperHalvingProfile13⟩
  · exact ⟨upperHalvingProfile14⟩
  · exact ⟨upperHalvingProfile15⟩
  · exact ⟨upperHalvingProfile16⟩
  · exact ⟨upperHalvingProfile17⟩
  · exact ⟨upperHalvingProfile18⟩
  · exact ⟨upperHalvingProfile19⟩
  · exact ⟨upperHalvingProfile20⟩
  · exact ⟨upperHalvingProfile21⟩
  · exact ⟨upperHalvingProfile22⟩
  · exact ⟨upperHalvingProfile23⟩
  · exact ⟨upperHalvingProfile24⟩
  · exact ⟨upperHalvingProfile25⟩
  · exact ⟨upperHalvingProfile26⟩
  · exact ⟨upperHalvingProfile27⟩
  · exact ⟨upperHalvingProfile28⟩
  · exact ⟨upperHalvingProfile29⟩
  · exact ⟨upperHalvingProfile30⟩
  · exact ⟨upperHalvingProfile31⟩
  · exact ⟨upperHalvingProfile32⟩
  · exact ⟨upperHalvingProfile33⟩
  · exact ⟨upperHalvingProfile34⟩
  · exact ⟨upperHalvingProfile35⟩
  · exact ⟨upperHalvingProfile36⟩
  · exact ⟨upperHalvingProfile37⟩
  · exact ⟨upperHalvingProfile38⟩
  · exact ⟨upperHalvingProfile39⟩
  · exact ⟨upperHalvingProfile40⟩
  · exact ⟨upperHalvingProfile41⟩
  · exact ⟨upperHalvingProfile42⟩

theorem triplingUpperHalving_excess_le {D : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 42) :
    triplingUpperHalvingExcess D ≤ 5 := by
  interval_cases D <;> decide

/-- The actual upper halving run is long enough in either phase of a shallow binary start. -/
def TriplingUpperHalvingReturnCovered (b : ℕ) : Prop :=
  ∃ h D u v g : ℕ, h ≤ 39 ∧ (D = h + 2 ∨ D = h + 3) ∧
    b = 2 ^ h * u ∧ Odd v ∧ 3 ^ D * u = 1 + 2 ^ g * v ∧
    triplingUpperHalvingClock D + max (2 * 3 ^ (D + 1) + 6) 696 ≤ g

theorem triplingAgreement_of_upperHalvingReturnCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb9 : b % 9 = 1) (h : TriplingUpperHalvingReturnCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨h, D, u, v, g, hh, hphase, hb, hv, hu, hg⟩ := h
  have hlo : 2 ≤ D := by omega
  have hhi : D ≤ 42 := by omega
  obtain ⟨profile⟩ := triplingUpperHalving_landing hlo hhi
  exact triplingAgreement_of_upperHalvingReturn hp hW profile hhi
    (triplingUpperHalving_excess_le hlo hhi) hphase hb hb9 hv hu
    ((Nat.add_le_add_left (le_max_left _ _) _).trans hg)
    ((Nat.add_le_add_left (le_max_right _ _) _).trans hg) hbelow

#print axioms triplingUpperHalving_landing
#print axioms triplingAgreement_of_upperHalvingReturnCovered

end CollatzConjecture
