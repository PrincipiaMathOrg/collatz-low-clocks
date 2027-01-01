import Mathlib

/- [lean-b] lean-6d7a8fbd20b9 stage3 kurtosis/skewness typing abstract finite algebra, binding dictionary cs as stage1. Abstract only: coverage/Gamma/persistence NOT established. -/

namespace BindingSplitMu510Stage3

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

def mean : ℚ := cs.sum / 38
def rawM2 : ℚ := (cs.map (fun c => c ^ 2)).sum / 38
def rawM4 : ℚ := (cs.map (fun c => c ^ 4)).sum / 38
def cenM2 : ℚ := (cs.map (fun c => (c - mean) ^ 2)).sum / 38
def cenM3 : ℚ := (cs.map (fun c => (c - mean) ^ 3)).sum / 38
def cenM4 : ℚ := (cs.map (fun c => (c - mean) ^ 4)).sum / 38

theorem mean_eq : mean = 4071 / 3800 := by
  norm_num [mean, cs, List.sum_cons]

/-- Raw kurtosis > 9/5; central kurtosis in (179/100,181/100)
    and < 9/5; central skewness^2 exact and < 1/25000. -/
theorem kurtosis_typing :
    rawM4 / rawM2 ^ 2 = 567152071029602 / 313971288985225 ∧
    9 / 5 < rawM4 / rawM2 ^ 2 ∧
    cenM4 / cenM2 ^ 2 = 20159448926280342929 / 11223046786960028881 ∧
    179 / 100 < cenM4 / cenM2 ^ 2 ∧ cenM4 / cenM2 ^ 2 < 181 / 100 ∧
    cenM4 / cenM2 ^ 2 < 9 / 5 ∧
    cenM3 ^ 2 / cenM2 ^ 3
      = 26798354510874671003904 / 767308625264108852496876521 ∧
    cenM3 ^ 2 / cenM2 ^ 3 < 1 / 25000 := by
  norm_num [mean, rawM2, rawM4, cenM2, cenM3, cenM4, cs,
    List.sum_cons, List.map_cons]

end BindingSplitMu510Stage3
