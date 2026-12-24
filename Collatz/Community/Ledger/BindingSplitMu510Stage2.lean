import Mathlib

/- [lean-b] lean-6d7a8fbd20b9 stage2 corrected distance-to-multiples abstract finite algebra, binding dictionary cs as stage1. Abstract only: coverage/Gamma/persistence NOT established. -/

namespace BindingSplitMu510Stage2

def cs : List ℚ :=
  [(-473/25 : ℚ),
    (152/25 : ℚ),
    (-2441/100 : ℚ),
    (59/100 : ℚ),
    (2559/100 : ℚ),
    (-49/10 : ℚ),
    (201/10 : ℚ),
    (-1039/100 : ℚ),
    (1461/100 : ℚ),
    (-397/25 : ℚ),
    (228/25 : ℚ),
    (-2137/100 : ℚ),
    (363/100 : ℚ),
    (-93/50 : ℚ),
    (1157/50 : ℚ),
    (-147/20 : ℚ),
    (353/20 : ℚ),
    (-321/25 : ℚ),
    (304/25 : ℚ),
    (-1833/100 : ℚ),
    (667/100 : ℚ),
    (-1191/50 : ℚ),
    (59/50 : ℚ),
    (1309/50 : ℚ),
    (-431/100 : ℚ),
    (2069/100 : ℚ),
    (-49/5 : ℚ),
    (76/5 : ℚ),
    (-1529/100 : ℚ),
    (971/100 : ℚ),
    (-1039/50 : ℚ),
    (211/50 : ℚ),
    (-127/100 : ℚ),
    (2373/100 : ℚ),
    (-169/25 : ℚ),
    (456/25 : ℚ),
    (-49/4 : ℚ),
    (51/4 : ℚ)]

def distM (m c : ℚ) : ℚ :=
  min (c - m * ⌊c / m⌋) (m * (⌊c / m⌋ + 1) - c)

def listMax (l : List ℚ) : ℚ := l.foldr max 0

/-- Corrected m=5 triple (47/20, 229/200, 17); goal's
    (559/50, 11999/3800, 12) is FALSE (max > 5/2 impossible).
    m=10 and m=25 triples as stated. (max, mean, within 1). -/
theorem dist_triples :
    listMax (cs.map (distM 5)) = 47 / 20 ∧
    (cs.map (distM 5)).sum / 38 = 229 / 200 ∧
    (cs.filter (fun c => distM 5 c <= 1)).length = 17 ∧
    listMax (cs.map (distM 10)) = 49 / 10 ∧
    (cs.map (distM 10)).sum / 38 = 517 / 200 ∧
    (cs.filter (fun c => distM 10 c <= 1)).length = 8 ∧
    listMax (cs.map (distM 25)) = 49 / 4 ∧
    (cs.map (distM 25)).sum / 38 = 22627 / 3800 ∧
    (cs.filter (fun c => distM 25 c <= 1)).length = 3 := by
  norm_num [cs, distM, listMax, List.map_cons, List.sum_cons,
    List.filter_cons, List.foldr]

end BindingSplitMu510Stage2
