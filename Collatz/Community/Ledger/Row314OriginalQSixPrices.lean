import Collatz.Community.Ledger.Axis36ReturnPrice
import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay

namespace CollatzConjecture.Row314OriginalQSixPrices

open Axis36OddGate (Agree)
open Axis36ShortReturn (Unmarked cheaper)
open Row314CrossedFloorBatchCriterion (weight)
open Row314RepriceLower (DirectImages)
open Row314CommonRank (Below)
open Row314VolunteerAffineByteReplay (replay replay_sound)
set_option autoImplicit false
namespace ray2

def b (t : ℕ) := 408026744146 + 695784701952*t
def c (t : ℕ) := 326789974162 + 557256278016*t

theorem register (t : ℕ) : DirectImages (c t) := by
  rw [show c t = 386091154+254803968*(1281+2187*t) by unfold c; omega]
  exact .ray3 _

theorem lower_words :
    replay 25 408026744146 695784701952 = some (174484783570,297538935552) ∧
    replay 12 326789974162 557256278016 = some (174484783570,297538935552) := by decide +kernel

theorem lower (t : ℕ) : ShortcutMeets (b t) (c t) := by
  rw [show b t = 408026744146+695784701952*t by unfold b; omega,
      show c t = 326789974162+557256278016*t by unfold c; omega]
  exact ⟨25, 12, (replay_sound _ _ _ _ _ lower_words.1 t).trans
    (replay_sound _ _ _ _ _ lower_words.2 t).symm⟩

theorem upper_words :
    replay 25 3672240697313 6262062317568 = some (174484783568,297538935552) ∧
    replay 12 2941109767457 5015306502144 = some (174484783568,297538935552) := by decide +kernel

theorem upper (t : ℕ) : ShortcutMeets (9*b t-1) (9*c t-1) := by
  rw [show 9*b t-1 = 3672240697313+6262062317568*t by unfold b; omega,
      show 9*c t-1 = 2941109767457+5015306502144*t by unfold c; omega]
  exact ⟨25, 12, (replay_sound _ _ _ _ _ upper_words.1 t).trans
    (replay_sound _ _ _ _ _ upper_words.2 t).symm⟩

theorem price (t : ℕ) (nm : Unmarked (b t)) : weight (c t) < weight (b t) :=
  cheaper (by unfold c; omega) (by unfold b; omega)
    (Row314CarrySixShield.direct (register t)) nm (by unfold b c; omega)

theorem original (t : ℕ) (nm : Unmarked (b t)) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below weight P (b t)) :
    Agree P (b t) := by
  have donor : Agree P (c t) := below (c t) (by unfold c; omega) (by unfold c; omega) (price t nm)
  exact ((lower t).label inv).trans (donor.trans ((upper t).label inv).symm)

#print axioms original
end ray2

namespace ray30

def b (t : ℕ) := 213405118629202 + 356241767399424*t
def c (t : ℕ) := 170916868081810 + 285315214344192*t

theorem register (t : ℕ) : DirectImages (c t) := by
  rw [show c t = 5086988434+4831838208*(35372+59049*t) by unfold c; omega]
  exact .ray4 _

theorem lower_words :
    replay 25 213405118629202 356241767399424 = some (91258591429426,152339935002624) ∧
    replay 12 170916868081810 285315214344192 = some (91258591429426,152339935002624) := by decide +kernel

theorem lower (t : ℕ) : ShortcutMeets (b t) (c t) := by
  rw [show b t = 213405118629202+356241767399424*t by unfold b; omega,
      show c t = 170916868081810+285315214344192*t by unfold c; omega]
  exact ⟨25, 12, (replay_sound _ _ _ _ _ lower_words.1 t).trans
    (replay_sound _ _ _ _ _ lower_words.2 t).symm⟩

theorem upper_words :
    replay 25 1920646067662817 3206175906594816 = some (91258591429424,152339935002624) ∧
    replay 12 1538251812736289 2567836929097728 = some (91258591429424,152339935002624) := by decide +kernel

theorem upper (t : ℕ) : ShortcutMeets (9*b t-1) (9*c t-1) := by
  rw [show 9*b t-1 = 1920646067662817+3206175906594816*t by unfold b; omega,
      show 9*c t-1 = 1538251812736289+2567836929097728*t by unfold c; omega]
  exact ⟨25, 12, (replay_sound _ _ _ _ _ upper_words.1 t).trans
    (replay_sound _ _ _ _ _ upper_words.2 t).symm⟩

theorem price (t : ℕ) (nm : Unmarked (b t)) : weight (c t) < weight (b t) :=
  cheaper (by unfold c; omega) (by unfold b; omega)
    (Row314CarrySixShield.direct (register t)) nm (by unfold b c; omega)

theorem original (t : ℕ) (nm : Unmarked (b t)) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below weight P (b t)) :
    Agree P (b t) := by
  have donor : Agree P (c t) := below (c t) (by unfold c; omega) (by unfold c; omega) (price t nm)
  exact ((lower t).label inv).trans (donor.trans ((upper t).label inv).symm)

#print axioms original
end ray30

namespace ray113

def b (t : ℕ) := 2182084446258514 + 5699868278390784*t
def c (t : ℕ) := 1747638678210706 + 4565043429507072*t

theorem register (t : ℕ) : DirectImages (c t) := by
  rw [show c t = 136744552594+77309411328*(22604+59049*t) by unfold c; omega]
  exact .ray9 _

theorem lower_words :
    replay 25 2182084446258514 5699868278390784 = some (933126413390338,2437438960041984) ∧
    replay 12 1747638678210706 4565043429507072 = some (933126413390338,2437438960041984) := by decide +kernel

theorem lower (t : ℕ) : ShortcutMeets (b t) (c t) := by
  rw [show b t = 2182084446258514+5699868278390784*t by unfold b; omega,
      show c t = 1747638678210706+4565043429507072*t by unfold c; omega]
  exact ⟨25, 12, (replay_sound _ _ _ _ _ lower_words.1 t).trans
    (replay_sound _ _ _ _ _ lower_words.2 t).symm⟩

theorem upper_words :
    replay 25 19638760016326625 51298814505517056 = some (933126413390336,2437438960041984) ∧
    replay 12 15728748103896353 41085390865563648 = some (933126413390336,2437438960041984) := by decide +kernel

theorem upper (t : ℕ) : ShortcutMeets (9*b t-1) (9*c t-1) := by
  rw [show 9*b t-1 = 19638760016326625+51298814505517056*t by unfold b; omega,
      show 9*c t-1 = 15728748103896353+41085390865563648*t by unfold c; omega]
  exact ⟨25, 12, (replay_sound _ _ _ _ _ upper_words.1 t).trans
    (replay_sound _ _ _ _ _ upper_words.2 t).symm⟩

theorem price (t : ℕ) (nm : Unmarked (b t)) : weight (c t) < weight (b t) :=
  cheaper (by unfold c; omega) (by unfold b; omega)
    (Row314CarrySixShield.direct (register t)) nm (by unfold b c; omega)

theorem original (t : ℕ) (nm : Unmarked (b t)) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below weight P (b t)) :
    Agree P (b t) := by
  have donor : Agree P (c t) := below (c t) (by unfold c; omega) (by unfold c; omega) (price t nm)
  exact ((lower t).label inv).trans (donor.trans ((upper t).label inv).symm)

#print axioms original
end ray113

namespace ray146

def b (t : ℕ) := 4974268455191890 + 5699868278390784*t
def c (t : ℕ) := 3983908121888914 + 4565043429507072*t

theorem register (t : ℕ) : DirectImages (c t) := by
  rw [show c t = 154156157074+77309411328*(51530+59049*t) by unfold c; omega]
  exact .ray10 _

theorem lower_words :
    replay 25 4974268455191890 5699868278390784 = some (2127150161760514,2437438960041984) ∧
    replay 12 3983908121888914 4565043429507072 = some (2127150161760514,2437438960041984) := by decide +kernel

theorem lower (t : ℕ) : ShortcutMeets (b t) (c t) := by
  rw [show b t = 4974268455191890+5699868278390784*t by unfold b; omega,
      show c t = 3983908121888914+4565043429507072*t by unfold c; omega]
  exact ⟨25, 12, (replay_sound _ _ _ _ _ lower_words.1 t).trans
    (replay_sound _ _ _ _ _ lower_words.2 t).symm⟩

theorem upper_words :
    replay 25 44768416096727009 51298814505517056 = some (2127150161760512,2437438960041984) ∧
    replay 12 35855173097000225 41085390865563648 = some (2127150161760512,2437438960041984) := by decide +kernel

theorem upper (t : ℕ) : ShortcutMeets (9*b t-1) (9*c t-1) := by
  rw [show 9*b t-1 = 44768416096727009+51298814505517056*t by unfold b; omega,
      show 9*c t-1 = 35855173097000225+41085390865563648*t by unfold c; omega]
  exact ⟨25, 12, (replay_sound _ _ _ _ _ upper_words.1 t).trans
    (replay_sound _ _ _ _ _ upper_words.2 t).symm⟩

theorem price (t : ℕ) (nm : Unmarked (b t)) : weight (c t) < weight (b t) :=
  cheaper (by unfold c; omega) (by unfold b; omega)
    (Row314CarrySixShield.direct (register t)) nm (by unfold b c; omega)

theorem original (t : ℕ) (nm : Unmarked (b t)) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below weight P (b t)) :
    Agree P (b t) := by
  have donor : Agree P (c t) := below (c t) (by unfold c; omega) (by unfold c; omega) (price t nm)
  exact ((lower t).label inv).trans (donor.trans ((upper t).label inv).symm)

#print axioms original
end ray146

namespace ray300

def b (t : ℕ) := 21994282043442514 + 22799473113563136*t
def c (t : ℕ) := 17615293516482706 + 18260173718028288*t

theorem register (t : ℕ) : DirectImages (c t) := by
  rw [show c t = 498764220562+309237645312*(56962+59049*t) by unfold c; omega]
  exact .ray16 _

theorem lower_words :
    replay 25 21994282043442514 22799473113563136 = some (9405431377086838,9749755840167936) ∧
    replay 12 17615293516482706 18260173718028288 = some (9405431377086838,9749755840167936) := by decide +kernel

theorem lower (t : ℕ) : ShortcutMeets (b t) (c t) := by
  rw [show b t = 21994282043442514+22799473113563136*t by unfold b; omega,
      show c t = 17615293516482706+18260173718028288*t by unfold c; omega]
  exact ⟨25, 12, (replay_sound _ _ _ _ _ lower_words.1 t).trans
    (replay_sound _ _ _ _ _ lower_words.2 t).symm⟩

theorem upper_words :
    replay 25 197948538390982625 205195258022068224 = some (9405431377086836,9749755840167936) ∧
    replay 12 158537641648344353 164341563462254592 = some (9405431377086836,9749755840167936) := by decide +kernel

theorem upper (t : ℕ) : ShortcutMeets (9*b t-1) (9*c t-1) := by
  rw [show 9*b t-1 = 197948538390982625+205195258022068224*t by unfold b; omega,
      show 9*c t-1 = 158537641648344353+164341563462254592*t by unfold c; omega]
  exact ⟨25, 12, (replay_sound _ _ _ _ _ upper_words.1 t).trans
    (replay_sound _ _ _ _ _ upper_words.2 t).symm⟩

theorem price (t : ℕ) (nm : Unmarked (b t)) : weight (c t) < weight (b t) :=
  cheaper (by unfold c; omega) (by unfold b; omega)
    (Row314CarrySixShield.direct (register t)) nm (by unfold b c; omega)

theorem original (t : ℕ) (nm : Unmarked (b t)) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below weight P (b t)) :
    Agree P (b t) := by
  have donor : Agree P (c t) := below (c t) (by unfold c; omega) (by unfold c; omega) (price t nm)
  exact ((lower t).label inv).trans (donor.trans ((upper t).label inv).symm)

#print axioms original
end ray300

namespace ray313

def b (t : ℕ) := 19714891359847762 + 22799473113563136*t
def c (t : ℕ) := 15789721949702290 + 18260173718028288*t

theorem register (t : ℕ) : DirectImages (c t) := by
  rw [show c t = 357017716882+309237645312*(51059+59049*t) by unfold c; omega]
  exact .ray15 _

theorem lower_words :
    replay 25 19714891359847762 22799473113563136 = some (8430693824218486,9749755840167936) ∧
    replay 12 15789721949702290 18260173718028288 = some (8430693824218486,9749755840167936) := by decide +kernel

theorem lower (t : ℕ) : ShortcutMeets (b t) (c t) := by
  rw [show b t = 19714891359847762+22799473113563136*t by unfold b; omega,
      show c t = 15789721949702290+18260173718028288*t by unfold c; omega]
  exact ⟨25, 12, (replay_sound _ _ _ _ _ lower_words.1 t).trans
    (replay_sound _ _ _ _ _ lower_words.2 t).symm⟩

theorem upper_words :
    replay 25 177434022238629857 205195258022068224 = some (8430693824218484,9749755840167936) ∧
    replay 12 142107497547320609 164341563462254592 = some (8430693824218484,9749755840167936) := by decide +kernel

theorem upper (t : ℕ) : ShortcutMeets (9*b t-1) (9*c t-1) := by
  rw [show 9*b t-1 = 177434022238629857+205195258022068224*t by unfold b; omega,
      show 9*c t-1 = 142107497547320609+164341563462254592*t by unfold c; omega]
  exact ⟨25, 12, (replay_sound _ _ _ _ _ upper_words.1 t).trans
    (replay_sound _ _ _ _ _ upper_words.2 t).symm⟩

theorem price (t : ℕ) (nm : Unmarked (b t)) : weight (c t) < weight (b t) :=
  cheaper (by unfold c; omega) (by unfold b; omega)
    (Row314CarrySixShield.direct (register t)) nm (by unfold b c; omega)

theorem original (t : ℕ) (nm : Unmarked (b t)) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below weight P (b t)) :
    Agree P (b t) := by
  have donor : Agree P (c t) := below (c t) (by unfold c; omega) (by unfold c; omega) (price t nm)
  exact ((lower t).label inv).trans (donor.trans ((upper t).label inv).symm)

#print axioms original
end ray313

end CollatzConjecture.Row314OriginalQSixPrices
