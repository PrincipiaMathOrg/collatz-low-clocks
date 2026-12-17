import Collatz.Community.Ledger.TwinAutomatonThreeState

/-! # 78 Kernel-Certified Deep (`D = 14`, `u mod 16384`) Odd-`u` `E3` Strict-Descent Families

Reuses the data-driven `ForwardTwinEntry` kernel verifier from `TwinAutomatonThreeState` to certify
**78 brand-new distinct-`u0` odd-`u` strict-descent families mod 16384**, completely disjoint from
all 8 `D = 12` families in `ForwardOddTwinDescent` and all 27 `D = 13` families in
`TwinAutomatonThreeState` (bringing the total certified odd-`u` `E3` families to **113**):

- **6 exact 100%-coverage fixed-clock families** (`kind = 0`, discharging EVERY `s : ℕ`):
  - `u = 1833 + 16384*s → v = 145 + 1296*s` (12.64× descent)
  - `u = 10957 + 16384*s → v = 4109 + 6144*s` (2.67× descent)
  - `u = 11841 + 16384*s → v = 8881 + 12288*s` (1.33× descent)
  - `u = 12937 + 16384*s → v = 1617 + 2048*s` (8.00× descent)
  - `u = 14669 + 16384*s → v = 12377 + 13824*s` (1.19× descent)
  - `u = 15235 + 16384*s → v = 5713 + 6144*s` (2.67× descent)
- **72 odd-slope variable-clock `TwinPlus2` / `TwinMinus1` families** (`kinds 1..4`), each yielding
  a full 2-adic residue class mod `2^(a + 4)` for EVERY `a : ℕ`.
-/

namespace CollatzConjecture.ForwardOddTwinDeepD14

open Function
open ForwardOddTwinDescent (OddTwinDescends E3)
open TwinAutomatonThreeState (ForwardTwinEntry entry_infinite_descends)
open private iterate_value from Collatz.Ledger.TriplingLowerPositiveAffine

set_option maxRecDepth 80000
set_option maxHeartbeats 16000000

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left, right, head, rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

private theorem value_lo (a b s : ℕ) (ha : 1 ≤ a) :
    (⟨4 * a - 1, 4 * b⟩ : TriplingLowerAffineForm).value s = 4 * (a + b * s) - 1 := by
  dsimp [TriplingLowerAffineForm.value]
  rw [show 4 * b * s = 4 * (b * s) by ring]; omega

private theorem value_up (a b s : ℕ) (ha : 1 ≤ a) :
    (⟨64 * a - 1, 64 * b⟩ : TriplingLowerAffineForm).value s = 64 * (a + b * s) - 1 := by
  dsimp [TriplingLowerAffineForm.value]
  rw [show 64 * b * s = 64 * (b * s) by ring]; omega

/-- Direct 100%-coverage theorem for any exact fixed-clock (`kind = 0`) `ForwardTwinEntry`. -/
theorem entry_exact_descends {e : ForwardTwinEntry} (ok : e.valid = true) (hk0 : e.kind = 0) (s : ℕ) :
    OddTwinDescends (e.u0 + e.us * s) ∧ ¬ E3 (e.u0 + e.us * s) := by
  unfold ForwardTwinEntry.valid at ok
  simp only [Bool.and_eq_true, hk0] at ok
  obtain ⟨h1, h2⟩ := ok
  obtain ⟨hv0, hvu, hvs, hmatch⟩ := of_decide_eq_true h1
  have hoth := of_decide_eq_true h2
  have hu0 : 1 ≤ e.u0 := by omega
  have hlt : e.v0 + e.vs * s < e.u0 + e.us * s := by nlinarith
  have hm := joinEq hmatch s
  have ho := joinEq hoth s
  have hdesc : OddTwinDescends (e.u0 + e.us * s) := by
    cases hdir : e.dirUp
    · simp only [hdir, Bool.false_eq_true, ↓reduceIte, ForwardTwinEntry.loU, ForwardTwinEntry.loV,
          ForwardTwinEntry.upU, ForwardTwinEntry.upV,
          value_lo e.u0 e.us s hu0, value_lo e.v0 e.vs s hv0,
          value_up e.u0 e.us s hu0, value_up e.v0 e.vs s hv0] at hm ho
      exact ⟨e.v0 + e.vs * s, by omega, hlt, ⟨e.m1, e.m2, hm⟩, ⟨e.o1, e.o2, ho⟩⟩
    · simp only [hdir, ↓reduceIte, ForwardTwinEntry.loU, ForwardTwinEntry.loV,
          ForwardTwinEntry.upU, ForwardTwinEntry.upV,
          value_lo e.u0 e.us s hu0, value_lo e.v0 e.vs s hv0,
          value_up e.u0 e.us s hu0, value_up e.v0 e.vs s hv0] at hm ho
      exact ⟨e.v0 + e.vs * s, by omega, hlt, ⟨e.o1, e.o2, ho⟩, ⟨e.m1, e.m2, hm⟩⟩
  exact ⟨hdesc, fun hE3 => hE3.2 hdesc⟩

def forwardD14Families : List ForwardTwinEntry := [
  ⟨125, 16384, 89, 11664, 11, 1, 16, 6, 50, 6561, true, 1⟩,
  ⟨365, 16384, 137, 6144, 4, 1, 20, 17, 439, 19683, false, 3⟩,
  ⟨797, 16384, 299, 6144, 4, 1, 20, 17, 2873, 59049, false, 2⟩,
  ⟨989, 16384, 371, 6144, 4, 1, 20, 17, 3565, 59049, false, 2⟩,
  ⟨1249, 16384, 937, 12288, 6, 4, 20, 18, 1501, 19683, false, 3⟩,
  ⟨1635, 16384, 582, 5832, 12, 1, 16, 5, 655, 6561, true, 4⟩,
  ⟨1681, 16384, 1261, 12288, 6, 4, 20, 18, 6059, 59049, false, 2⟩,
  ⟨1827, 16384, 514, 4608, 6, 1, 20, 15, 6587, 59049, false, 4⟩,
  ⟨1833, 16384, 145, 1296, 16, 6, 12, 2, 20879, 186624, false, 0⟩,
  ⟨1873, 16384, 1405, 12288, 6, 4, 20, 18, 6751, 59049, false, 2⟩,
  ⟨2051, 16384, 577, 4608, 6, 1, 20, 15, 2464, 19683, false, 2⟩,
  ⟨2057, 16384, 217, 1728, 16, 8, 20, 12, 7415, 59049, false, 2⟩,
  ⟨2137, 16384, 601, 4608, 13, 8, 20, 15, 7702, 59049, false, 4⟩,
  ⟨2185, 16384, 205, 1536, 6, 1, 20, 15, 875, 6561, false, 2⟩,
  ⟨3107, 16384, 553, 2916, 20, 8, 16, 4, 1244, 6561, true, 1⟩,
  ⟨3901, 16384, 1463, 6144, 4, 1, 20, 17, 14060, 59049, false, 2⟩,
  ⟨4155, 16384, 493, 1944, 16, 5, 20, 9, 134774, 531441, false, 1⟩,
  ⟨4701, 16384, 1763, 6144, 4, 1, 20, 17, 5648, 19683, false, 3⟩,
  ⟨4785, 16384, 3589, 12288, 6, 4, 20, 18, 17246, 59049, false, 2⟩,
  ⟨4813, 16384, 1805, 6144, 4, 1, 20, 17, 17347, 59049, false, 2⟩,
  ⟨4905, 16384, 582, 1944, 12, 1, 16, 5, 655, 2187, true, 4⟩,
  ⟨5481, 16384, 514, 1536, 6, 1, 20, 15, 6587, 19683, false, 4⟩,
  ⟨5585, 16384, 4189, 12288, 6, 4, 20, 18, 6710, 19683, false, 3⟩,
  ⟨5697, 16384, 4273, 12288, 6, 4, 20, 18, 20533, 59049, false, 2⟩,
  ⟨5787, 16384, 4883, 13824, 6, 1, 20, 15, 20857, 59049, false, 2⟩,
  ⟨5961, 16384, 3353, 9216, 12, 8, 20, 16, 21484, 59049, false, 4⟩,
  ⟨6147, 16384, 1945, 5184, 16, 8, 20, 12, 66464, 177147, false, 2⟩,
  ⟨6153, 16384, 577, 1536, 6, 1, 20, 15, 2464, 6561, false, 2⟩,
  ⟨7189, 16384, 853, 1944, 16, 5, 20, 9, 77729, 177147, false, 2⟩,
  ⟨7373, 16384, 2765, 6144, 4, 1, 20, 17, 8858, 19683, false, 3⟩,
  ⟨7433, 16384, 49, 108, 16, 4, 16, 4, 37, 81, true, 4⟩,
  ⟨7517, 16384, 2819, 6144, 4, 1, 20, 17, 9031, 19683, false, 3⟩,
  ⟨7939, 16384, 157, 324, 16, 4, 16, 4, 118, 243, true, 4⟩,
  ⟨7961, 16384, 1493, 3072, 8, 4, 20, 16, 3188, 6561, false, 2⟩,
  ⟨7993, 16384, 281, 576, 16, 8, 20, 12, 28808, 59049, false, 1⟩,
  ⟨8029, 16384, 1429, 2916, 13, 1, 16, 4, 1072, 2187, true, 4⟩,
  ⟨8115, 16384, 4565, 9216, 8, 4, 20, 16, 9749, 19683, false, 2⟩,
  ⟨8257, 16384, 6193, 12288, 6, 4, 20, 18, 9920, 19683, false, 3⟩,
  ⟨8259, 16384, 2323, 4608, 6, 1, 20, 15, 9922, 19683, false, 2⟩,
  ⟨8317, 16384, 5921, 11664, 11, 1, 16, 6, 3331, 6561, true, 4⟩,
  ⟨8393, 16384, 787, 1536, 6, 1, 20, 15, 3361, 6561, false, 2⟩,
  ⟨8401, 16384, 6301, 12288, 6, 4, 20, 18, 10093, 19683, false, 3⟩,
  ⟨8557, 16384, 3209, 6144, 4, 1, 20, 17, 10280, 19683, false, 2⟩,
  ⟨8881, 16384, 1405, 2592, 16, 7, 20, 11, 32008, 59049, false, 4⟩,
  ⟨9091, 16384, 3409, 6144, 9, 6, 20, 17, 32764, 59049, false, 1⟩,
  ⟨9119, 16384, 541, 972, 15, 3, 16, 4, 406, 729, true, 4⟩,
  ⟨9123, 16384, 2566, 4608, 6, 1, 20, 15, 10960, 19683, false, 2⟩,
  ⟨9149, 16384, 4885, 8748, 20, 8, 16, 4, 3664, 6561, true, 4⟩,
  ⟨9181, 16384, 2905, 5184, 16, 8, 20, 12, 99269, 177147, false, 2⟩,
  ⟨9255, 16384, 8785, 15552, 14, 6, 20, 12, 100067, 177147, false, 4⟩,
  ⟨9321, 16384, 553, 972, 20, 8, 16, 4, 1244, 2187, true, 1⟩,
  ⟨9441, 16384, 7081, 12288, 6, 4, 20, 18, 11342, 19683, false, 2⟩,
  ⟨9987, 16384, 2809, 4608, 6, 1, 20, 15, 11998, 19683, false, 2⟩,
  ⟨10889, 16384, 1361, 2048, 9, 6, 20, 17, 13081, 19683, false, 1⟩,
  ⟨10957, 16384, 4109, 6144, 4, 1, 20, 17, 39491, 59049, false, 0⟩,
  ⟨10973, 16384, 217, 324, 15, 3, 16, 4, 163, 243, true, 4⟩,
  ⟨10985, 16384, 1030, 1536, 6, 1, 20, 15, 4399, 6561, false, 2⟩,
  ⟨11381, 16384, 3601, 5184, 14, 6, 20, 12, 41018, 59049, false, 4⟩,
  ⟨11635, 16384, 9817, 13824, 13, 8, 20, 15, 125800, 177147, false, 4⟩,
  ⟨11651, 16384, 3277, 4608, 6, 1, 20, 15, 13997, 19683, false, 2⟩,
  ⟨11841, 16384, 8881, 12288, 6, 4, 20, 18, 42677, 59049, false, 0⟩,
  ⟨12465, 16384, 493, 648, 16, 5, 20, 9, 134774, 177147, false, 1⟩,
  ⟨12485, 16384, 11851, 15552, 16, 8, 16, 8, 5000, 6561, true, 4⟩,
  ⟨12937, 16384, 1617, 2048, 9, 6, 20, 17, 15542, 19683, false, 0⟩,
  ⟨13319, 16384, 4741, 5832, 16, 5, 20, 9, 432023, 531441, false, 2⟩,
  ⟨13385, 16384, 9529, 11664, 18, 8, 16, 6, 1787, 2187, true, 4⟩,
  ⟨13577, 16384, 1273, 1536, 6, 1, 20, 15, 5437, 6561, false, 2⟩,
  ⟨13587, 16384, 1433, 1728, 16, 8, 20, 12, 146906, 177147, false, 1⟩,
  ⟨13599, 16384, 7261, 8748, 13, 1, 16, 4, 5446, 6561, true, 4⟩,
  ⟨13725, 16384, 5147, 6144, 4, 1, 20, 17, 16489, 19683, false, 3⟩,
  ⟨13883, 16384, 6589, 7776, 16, 7, 20, 11, 150106, 177147, false, 4⟩,
  ⟨13983, 16384, 13273, 15552, 16, 8, 20, 12, 453563, 531441, false, 2⟩,
  ⟨14153, 16384, 7961, 9216, 12, 8, 20, 16, 51008, 59049, false, 1⟩,
  ⟨14609, 16384, 10957, 12288, 6, 4, 20, 18, 17551, 19683, false, 3⟩,
  ⟨14669, 16384, 12377, 13824, 13, 8, 20, 15, 475814, 531441, false, 0⟩,
  ⟨15235, 16384, 5713, 6144, 9, 6, 20, 17, 54908, 59049, false, 0⟩,
  ⟨15453, 16384, 5795, 6144, 4, 1, 20, 17, 18565, 19683, false, 3⟩,
  ⟨16337, 16384, 12253, 12288, 6, 4, 20, 18, 19627, 19683, false, 3⟩
]

private theorem checked_forwardD14 :
    forwardD14Families.all ForwardTwinEntry.valid = true := by decide +kernel

/-- Every one of the 78 `D = 14` (`u mod 16384`) families yields an infinite family of
2-adic residue classes `s mod 2^(a + 4)` on which `OddTwinDescends` holds (hence `∉ E3`). -/
theorem forwardD14_infinite_descends {e : ForwardTwinEntry} (mem : e ∈ forwardD14Families) (a : ℕ) :
    ∃ r < 2 ^ (a + 4), ∀ s, s % 2 ^ (a + 4) = r → OddTwinDescends (e.u0 + e.us * s) :=
  entry_infinite_descends (List.all_eq_true.mp checked_forwardD14 e mem) a

/-- Every `kind = 0` exact fixed-clock family in `forwardD14Families` (6 classes mod 16384)
discharges 100% of `s : ℕ` directly from `E3`. -/
theorem forwardD14_exact_descends {e : ForwardTwinEntry} (mem : e ∈ forwardD14Families)
    (hk0 : e.kind = 0) (s : ℕ) :
    OddTwinDescends (e.u0 + e.us * s) ∧ ¬ E3 (e.u0 + e.us * s) :=
  entry_exact_descends (List.all_eq_true.mp checked_forwardD14 e mem) hk0 s

#print axioms entry_exact_descends
#print axioms forwardD14_infinite_descends
#print axioms forwardD14_exact_descends

end CollatzConjecture.ForwardOddTwinDeepD14
