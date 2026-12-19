import Mathlib.Tactic

namespace SupportedReps217

def rep (r : ℕ) : ℕ := 3262650918149458 + 4874877920083968 * (217 + 256 * r)

theorem rep_formula (r : ℕ) :
    rep r = 3262650918149458 + 4874877920083968 * (217 + 256 * r) := rfl

theorem classes : ([0,1,2,3,6,10,11,12,14] : List ℕ).length = 9 := by norm_num

theorem rep_mod (r : ℕ) : rep r % 2 = 0 := by
  unfold rep; omega

end SupportedReps217
