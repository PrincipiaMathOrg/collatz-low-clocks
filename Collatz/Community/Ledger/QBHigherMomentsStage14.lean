import Mathlib
import Collatz.Community.Ledger.QBHigherMomentsStage1
import Collatz.Community.Ledger.QBHigherMomentsStage7

/-! [lean-i] lean-deee864d6161 stage14 BACKUP do-not-submit
until stages1+7 landed: six-piece integral sum assembly,
conditional on the six piece-integral equalities (stage13
supplies them given continuity; consumer supplies the
6-piece M(theta) hypothesis and density). Pure rw + stage7
unnorm3_eq/unnorm4_eq. Q(B) moments are NOT established by
this file alone. -/

namespace CollatzConjecture.QBHigherMomentsStage14

open Real
open CollatzConjecture.QBHigherMomentsStage1
open CollatzConjecture.QBHigherMomentsStage7

theorem piece_sum3_eq
    (h1 : (∫ th in (1)..(256/243), ((1/8) + (1328/19683) / th) ^ 3 / th)
      = anti3 (1/8) (1328/19683) (256/243) - anti3 (1/8) (1328/19683) (1))
    (h2 : (∫ th in (256/243)..(2432/2187), ((1/4) + (-1264/19683) / th) ^ 3 / th)
      = anti3 (1/4) (-1264/19683) (2432/2187) - anti3 (1/4) (-1264/19683) (256/243))
    (h3 : (∫ th in (2432/2187)..(66560/59049), ((3/8) + (-4000/19683) / th) ^ 3 / th)
      = anti3 (3/8) (-4000/19683) (66560/59049) - anti3 (3/8) (-4000/19683) (2432/2187))
    (h4 : (∫ th in (66560/59049)..(32/27), ((7/16) + (-16160/59049) / th) ^ 3 / th)
      = anti3 (7/16) (-16160/59049) (32/27) - anti3 (7/16) (-16160/59049) (66560/59049))
    (h5 : (∫ th in (32/27)..(74240/59049), ((3/16) + (1336/59049) / th) ^ 3 / th)
      = anti3 (3/16) (1336/59049) (74240/59049) - anti3 (3/16) (1336/59049) (32/27))
    (h6 : (∫ th in (74240/59049)..(3/2), ((1/8) + (664/6561) / th) ^ 3 / th)
      = anti3 (1/8) (664/6561) (3/2) - anti3 (1/8) (664/6561) (74240/59049)) :
    (∫ th in (1)..(256/243), ((1/8) + (1328/19683) / th) ^ 3 / th) + (∫ th in (256/243)..(2432/2187), ((1/4) + (-1264/19683) / th) ^ 3 / th) + (∫ th in (2432/2187)..(66560/59049), ((3/8) + (-4000/19683) / th) ^ 3 / th) + (∫ th in (66560/59049)..(32/27), ((7/16) + (-16160/59049) / th) ^ 3 / th) + (∫ th in (32/27)..(74240/59049), ((3/16) + (1336/59049) / th) ^ 3 / th) + (∫ th in (74240/59049)..(3/2), ((1/8) + (664/6561) / th) ^ 3 / th)
    = (ratPart3 : ℝ)
      + ((-1039 / 4096 : ℝ) * log 2 + (371 / 1024 : ℝ) * log 3
        + (-27 / 1024 : ℝ) * log 5 + (-127 / 4096 : ℝ) * log 13
        + (-19 / 512 : ℝ) * log 19 + (19 / 4096 : ℝ) * log 29) := by
  rw [h1, h2, h3, h4, h5, h6]
  exact unnorm3_eq

theorem piece_sum4_eq
    (h1 : (∫ th in (1)..(256/243), ((1/8) + (1328/19683) / th) ^ 4 / th)
      = anti4 (1/8) (1328/19683) (256/243) - anti4 (1/8) (1328/19683) (1))
    (h2 : (∫ th in (256/243)..(2432/2187), ((1/4) + (-1264/19683) / th) ^ 4 / th)
      = anti4 (1/4) (-1264/19683) (2432/2187) - anti4 (1/4) (-1264/19683) (256/243))
    (h3 : (∫ th in (2432/2187)..(66560/59049), ((3/8) + (-4000/19683) / th) ^ 4 / th)
      = anti4 (3/8) (-4000/19683) (66560/59049) - anti4 (3/8) (-4000/19683) (2432/2187))
    (h4 : (∫ th in (66560/59049)..(32/27), ((7/16) + (-16160/59049) / th) ^ 4 / th)
      = anti4 (7/16) (-16160/59049) (32/27) - anti4 (7/16) (-16160/59049) (66560/59049))
    (h5 : (∫ th in (32/27)..(74240/59049), ((3/16) + (1336/59049) / th) ^ 4 / th)
      = anti4 (3/16) (1336/59049) (74240/59049) - anti4 (3/16) (1336/59049) (32/27))
    (h6 : (∫ th in (74240/59049)..(3/2), ((1/8) + (664/6561) / th) ^ 4 / th)
      = anti4 (1/8) (664/6561) (3/2) - anti4 (1/8) (664/6561) (74240/59049)) :
    (∫ th in (1)..(256/243), ((1/8) + (1328/19683) / th) ^ 4 / th) + (∫ th in (256/243)..(2432/2187), ((1/4) + (-1264/19683) / th) ^ 4 / th) + (∫ th in (2432/2187)..(66560/59049), ((3/8) + (-4000/19683) / th) ^ 4 / th) + (∫ th in (66560/59049)..(32/27), ((7/16) + (-16160/59049) / th) ^ 4 / th) + (∫ th in (32/27)..(74240/59049), ((3/16) + (1336/59049) / th) ^ 4 / th) + (∫ th in (74240/59049)..(3/2), ((1/8) + (664/6561) / th) ^ 4 / th)
    = (ratPart4 : ℝ)
      + ((-8081 / 65536 : ℝ) * log 2 + (373 / 2048 : ℝ) * log 3
        + (-65 / 4096 : ℝ) * log 5 + (-1105 / 65536 : ℝ) * log 13
        + (-65 / 4096 : ℝ) * log 19 + (65 / 65536 : ℝ) * log 29) := by
  rw [h1, h2, h3, h4, h5, h6]
  exact unnorm4_eq

end CollatzConjecture.QBHigherMomentsStage14
