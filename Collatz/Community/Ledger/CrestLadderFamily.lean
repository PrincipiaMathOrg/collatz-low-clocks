import Collatz.Community.Ledger.CrestMeet
import Collatz.Community.Ledger.OriginalWalletGraph

/-! # Crest-ladder meeting families of the arms `B`, `9B-1` 

For a row `(t, B0, o)` of `table` and every `m`, put `B = B0 + 9*2^t*m` (so `B = 10+144k` with
`k` in one residue class mod `2^(t-4)`). By the shift lemma `terras`, both arms are affine in `m`
at clock `t`, and `rowOK` (checked by `decide`) says they stand in the crest relation `(a, 3a+2)`
(`o = false`: `9B-1` arm is `3a+2`; `o = true`: `B` arm is `3a+2`) for every `m`.
If `a+1 = 2^j q` with `q ≡ 3^(j+1) (mod 4)`, `crest_merge'` joins them:
`T^(t+j+2) B = T^(t+j+2) (9B-1)`; clock `t+j+2`, `j = v2(a+1)` unbounded on each row.
The 742 rows are all pair-chain words reaching a crest state with at most 17 fixed bits after the
four forced steps; row `(13, 30970, true)` is the single cheapest one (`a = 2756 + 6561 m`).

Measured (not proved here): the family has density about 0.0094 among parents `B = 10+144k`, and its share of the
sparse set `S` is about 1.1e-3 to 2e-3 for sampled `k` of 30 to 120 bits.

Connection to Collatz: `SparseMeetLocalization` shows that the step on `S` (equivalently the remaining content of
noDivergentOrbit and noNontrivialCycle along the one-family route) holds exactly when every sparse parent `B` meets
`9B-1`. This file proves that meeting, with an input-dependent clock and no rank or `Below` hypothesis, for every `B`
in an explicit union of 742 residue-class rows. -/

namespace CollatzConjecture.CrestLadderFamily
open Function
open CollatzConjecture.AdjacentMergeRow18717 (step_even step_odd)

/-- Number of odd steps among the first `n` iterates. -/
def oc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x % 2 + oc n (shortcutStep x)

theorem step_shift (n x M : ℕ) :
    shortcutStep (x + 2^(n+1)*M) = shortcutStep x + 3^(x%2) * (2^n*M) := by
  obtain ⟨r, hr | hr⟩ := Nat.even_or_odd' x
  · subst hr
    rw [show 2*r + 2^(n+1)*M = 2*(r + 2^n*M) by ring, step_even, step_even,
      show 2*r % 2 = 0 by omega]
    ring
  · subst hr
    rw [show 2*r+1 + 2^(n+1)*M = 2*(r + 2^n*M)+1 by ring, step_odd, step_odd,
      show (2*r+1) % 2 = 1 by omega]
    ring

/-- Shift lemma: `T^n (x + 2^n M) = T^n x + 3^(oc n x) M`. -/
theorem terras : ∀ n x M : ℕ,
    shortcutStep^[n] (x + 2^n*M) = shortcutStep^[n] x + 3^(oc n x) * M
  | 0, x, M => by simp [oc]
  | n+1, x, M => by
    rw [iterate_succ_apply, iterate_succ_apply, step_shift,
      show 3^(x%2) * (2^n*M) = 2^n*(3^(x%2)*M) by ring, terras n]
    simp only [oc, pow_add]
    ring

def rowOK : ℕ → ℕ → Bool → Bool
  | t, B0, true =>
    shortcutStep^[t] B0 == 3 * shortcutStep^[t] (9*B0-1) + 2 && oc t B0 == oc t (9*B0-1) + 3
  | t, B0, false =>
    shortcutStep^[t] (9*B0-1) == 3 * shortcutStep^[t] B0 + 2 && oc t (9*B0-1) + 1 == oc t B0

/-- The small crest arm `a` at clock `t`. -/
def arm : ℕ → ℕ → Bool → ℕ → ℕ
  | t, B0, true, m => shortcutStep^[t] (9*B0-1) + 3^(oc t (9*B0-1)) * (81*m)
  | t, B0, false, m => shortcutStep^[t] B0 + 3^(oc t B0) * (9*m)

theorem row_meet {t B0 : ℕ} {o : Bool} (h : rowOK t B0 o = true) (hB0 : 0 < B0)
    {m j q : ℕ} (ha : arm t B0 o m + 1 = 2^j*q) (hq : q % 4 = 3^(j+1) % 4) :
    shortcutStep^[t+j+2] (B0 + 9*2^t*m) = shortcutStep^[t+j+2] (9*(B0 + 9*2^t*m) - 1) := by
  have e1 : B0 + 9*2^t*m = B0 + 2^t*(9*m) := by ring
  have e0 : 9*(B0 + 9*2^t*m) = 9*B0 + 2^t*(81*m) := by ring
  have e2 : 9*(B0 + 9*2^t*m) - 1 = (9*B0-1) + 2^t*(81*m) := by
    rw [e0]; exact Nat.sub_add_comm (by omega)
  have M := CrestMeet.crest_merge' ha hq
  rw [show t+j+2 = (j+2)+t by omega, iterate_add_apply shortcutStep (j+2) t,
    iterate_add_apply shortcutStep (j+2) t, e2, e1,
    terras, terras]
  cases o with
  | true =>
    simp only [rowOK, arm, Bool.and_eq_true, beq_iff_eq] at h M
    obtain ⟨hx, hc⟩ := h
    have : shortcutStep^[t] B0 + 3^(oc t B0) * (9*m) =
        3*(shortcutStep^[t] (9*B0-1) + 3^(oc t (9*B0-1)) * (81*m)) + 2 := by
      rw [hx, hc, pow_add]; ring
    rw [this]; exact M.symm
  | false =>
    simp only [rowOK, arm, Bool.and_eq_true, beq_iff_eq] at h M
    obtain ⟨hy, hc⟩ := h
    have : shortcutStep^[t] (9*B0-1) + 3^(oc t (9*B0-1)) * (81*m) =
        3*(shortcutStep^[t] B0 + 3^(oc t B0) * (9*m)) + 2 := by
      rw [hy, ← hc, pow_add]; ring
    rw [this]; exact M

/-- Mirror rows (`o = true`), by clock `t`: residues `r` of `k` mod `2^(t-4)`, `B0 = 10+144r`. -/
def mirrorRows : List (ℕ × List ℕ) := [
  (13, [215]),
  (15, [1076, 1495]),
  (16, [343, 824, 860, 1047, 2431, 2599, 2608, 2740, 3959]),
  (17, [263, 407, 568, 756, 1328, 1655, 1959, 2175, 2519, 2664, 3332, 3351, 4392, 4903, 5547, 6383, 6743, 6964, 7195, 7252, 7536]),
  (18, [312, 688, 1204, 1815, 1832, 1857, 2294, 2391, 2908, 2928, 3583, 3668, 3792, 4656, 5153, 5207, 5750, 6007, 6772, 6916, 8071, 8503, 8743, 9131, 10467, 11559, 11639, 12123, 13104, 13183, 13375, 13556, 13876, 14164, 14388, 15160, 15319, 15383, 15680, 16223]),
  (19, [63, 100, 240, 304, 552, 692, 919, 1367, 1451, 1511, 1584, 1831, 2612, 3099, 3700, 4276, 4852, 5404, 5432, 5579, 5751, 5852, 6443, 6512, 6615, 6655, 6760, 7172, 7575, 8488, 8999, 9343, 10479, 10484, 10663, 11060, 11348, 11575, 11863, 11942, 12636, 12715, 13008, 13055, 13151, 14359, 15448, 15620, 16023, 16980, 17014, 17159, 17319, 17791, 17983, 19031, 19184, 19568, 19748, 20110, 20701, 20934, 21808, 23815, 24052, 24103, 24855, 24951, 25384, 25409, 25543, 25671, 25767, 26288, 26308, 26884, 28016, 28081, 29055, 29240, 29495, 31324, 31393, 31607, 32023, 32208, 32263, 32568, 32604]),
  (20, [368, 551, 1284, 1908, 2228, 2804, 3703, 3806, 3991, 4475, 5399, 6055, 6571, 6598, 6864, 6968, 7127, 7335, 8167, 8431, 8607, 9300, 9456, 9623, 9815, 10007, 10024, 10583, 11007, 11391, 11775, 11996, 12143, 12551, 12628, 13582, 13680, 13831, 13966, 14104, 14199, 14296, 14512, 15108, 15659, 16695, 17027, 18108, 18984, 19883, 20507, 21176, 21468, 21852, 21947, 22341, 22440, 22768, 22807, 23575, 23796, 24575, 24695, 24888, 25180, 25227, 26079, 26151, 26463, 26928, 26936, 27484, 27504, 28212, 28468, 29079, 29095, 29232, 29423, 29652, 30292, 30359, 30824, 30847, 31350, 32127, 32144, 32552, 32647, 32923, 33384, 33435, 33707, 33819, 34000, 34287, 34846, 35112, 35167, 35591, 35896, 36183, 37375, 37623, 37759, 37788, 37951, 38132, 38263, 38748, 39556, 40007, 40240, 40496, 40799, 41092, 41648, 41780, 42164, 42295, 42304, 42752, 42817, 43551, 43576, 44520, 44628, 44998, 45355, 45416, 45464, 45527, 46113, 46168, 46503, 47222, 47325, 47836, 47911, 47956, 48412, 49175, 49780, 50120, 50180, 51073, 51427, 51548, 51815, 52119, 52135, 52327, 52519, 52599, 52801, 52912, 52999, 53508, 54064, 54811, 54840, 55348, 55927, 56222, 57404, 57822, 57943, 58228, 58327, 58484, 58631, 58832, 58984, 59099, 59227, 59638, 59984, 60655, 61136, 61268, 62551, 62576, 62772, 62964, 63094, 63551, 64116, 65319, 65345]),
  (21, [212, 519, 596, 630, 775, 1007, 1263, 2559, 2647, 3160, 3364, 3726, 4408, 4574, 4647, 4696, 4869, 5424, 5503, 5684, 6059, 6463, 6696, 6736, 6900, 7079, 7463, 7668, 7719, 7799, 8184, 8476, 8567, 9000, 9223, 10382, 11112, 11697, 11880, 11887, 11911, 12527, 12856, 12931, 13255, 13256, 13383, 14596, 14940, 15639, 16447, 16792, 17047, 17303, 18245, 18465, 18536, 18550, 19415, 20444, 20660, 21596, 21620, 21963, 22236, 22367, 22640, 23092, 23144, 23408, 23431, 23518, 23779, 23944, 24219, 24603, 25462, 25751, 26168, 26196, 26416, 26487, 26800, 27041, 27297, 27480, 27732, 28247, 28543, 28671, 29104, 29439, 30503, 31591, 31622, 31871, 31915, 32255, 32336, 33195, 33268, 33488, 33703, 34076, 34167, 34356, 34588, 34612, 36400, 37552, 38383, 38740, 38772, 39751, 39772, 41239, 41259, 41300, 42230, 42279, 42964, 43268, 43752, 43934, 44400, 44870, 45015, 45672, 45686, 45876, 47350, 47452, 47564, 47600, 47856, 48240, 48582, 48624, 48752, 48865, 48988, 49392, 49844, 49924, 49975, 50420, 50715, 50806, 50916, 50935, 52059, 52087, 52251, 52743, 53057, 53127, 53335, 53552, 54231, 55608, 55767, 55807, 55828, 56663, 57432, 58151, 58239, 58495, 58868, 59304, 59559, 59636, 59815, 60023, 60152, 60299, 60736, 60968, 61142, 61239, 61323, 61867, 62160, 63839, 63848, 64751, 65000, 65190, 65392, 65998, 66327, 67608, 68160, 68263, 68523, 68655, 69271, 69375, 69607, 69622, 69655, 70414, 70524, 71231, 71233, 71272, 71414, 71710, 73015, 73181, 73436, 73588, 73949, 73969, 74940, 75111, 75448, 75780, 75828, 76254, 76404, 76548, 76824, 78788, 78932, 79111, 79536, 79681, 80215, 80440, 80759, 80822, 80929, 81720, 82224, 82495, 83031, 83287, 83387, 83751, 83809, 84102, 84608, 84791, 84820, 85236, 85456, 85620, 85800, 85816, 86135, 86243, 86336, 86466, 86759, 86772, 87352, 87527, 87671, 87943, 88880, 89691, 90369, 90408, 90845, 90863, 91357, 92187, 92231, 92399, 92528, 93055, 93207, 93592, 94271, 94308, 95147, 95257, 95639, 96023, 96279, 96654, 96743, 97540, 98100, 98246, 98484, 98550, 100044, 100120, 100188, 100447, 100550, 100551, 100935, 101380, 101471, 101892, 102235, 102352, 102621, 102711, 102854, 102864, 103067, 103451, 104075, 105735, 105761, 105792, 105967, 106047, 106071, 106126, 106351, 106785, 107056, 107263, 107329, 107392, 107520, 107553, 108208, 108228, 108308, 108839, 109277, 110136, 110652, 110975, 111075, 111220, 111783, 111824, 112099, 112167, 112424, 112867, 112895, 112936, 114055, 114128, 115240, 115504, 116139, 116199, 116272, 116279, 117340, 117560, 117847, 118532, 118623, 118916, 119039, 119063, 119636, 120784, 121131, 121200, 121959, 122263, 122452, 122576, 123022, 123240, 123534, 123967, 124212, 125382, 125748, 126263, 126791, 127324, 127607, 127839, 127856, 128180, 128768, 129564, 129839, 130104, 130260, 130423, 130625, 130627, 130839, 130900, 130907])]

/-- Crest rows (`o = false`). -/
def crestRows : List (ℕ × List ℕ) := [
  (21, [100020, 120500])]

/-- Rows `(t, B0, o)`: every crest entry with at most 17 fixed bits after the forced `EOEE`. -/
def table : List (ℕ × ℕ × Bool) :=
  mirrorRows.flatMap (fun p => p.2.map (fun r => (p.1, 10+144*r, true))) ++
    crestRows.flatMap (fun p => p.2.map (fun r => (p.1, 10+144*r, false)))

set_option maxRecDepth 100000 in
theorem table_ok : ∀ r ∈ table, rowOK r.1 r.2.1 r.2.2 = true ∧ 0 < r.2.1 ∧ r.2.1 % 144 = 10 := by
  decide +kernel

/-- The family: `B` lies on a row and the crest arm passes the ladder test at some height `j`. -/
def InFam (B : ℕ) : Prop :=
  ∃ r ∈ table, ∃ m j q, B = r.2.1 + 9*2^r.1*m ∧ arm r.1 r.2.1 r.2.2 m + 1 = 2^j*q ∧
    q % 4 = 3^(j+1) % 4

/-- **Variable-clock meeting.** On row `(t, B0, o)` with ladder height `j`, both arms agree at
clock `t+j+2`. -/
theorem fam_meet_clock {t B0 : ℕ} {o : Bool} (hr : (t, B0, o) ∈ table) {m j q : ℕ}
    (ha : arm t B0 o m + 1 = 2^j*q) (hq : q % 4 = 3^(j+1) % 4) :
    shortcutStep^[t+j+2] (B0 + 9*2^t*m) = shortcutStep^[t+j+2] (9*(B0 + 9*2^t*m) - 1) := by
  obtain ⟨h1, h2, _⟩ := table_ok _ hr
  exact row_meet h1 h2 ha hq

theorem fam_meet {B : ℕ} (h : InFam B) : OriginalWalletGraph.Meet B (9*B-1) := by
  obtain ⟨⟨t, B0, o⟩, hr, m, j, q, rfl, ha, hq⟩ := h
  exact ⟨t+j+2, t+j+2, fam_meet_clock hr ha hq⟩

/-- The cheapest row, explicitly: `B = 30970 + 73728 m`, `a = 2756 + 6561 m`. -/
theorem cheapest_meet {m j q : ℕ} (ha : 2757 + 6561*m = 2^j*q) (hq : q % 4 = 3^(j+1) % 4) :
    shortcutStep^[15+j] (30970 + 73728*m) = shortcutStep^[15+j] (9*(30970 + 73728*m) - 1) := by
  have hx : arm 13 30970 true m = 2756 + 6561*m := by
    have e1 : shortcutStep^[13] (9*30970-1) = 2756 := by decide +kernel
    have e2 : oc 13 (9*30970-1) = 4 := by decide +kernel
    rw [arm, e1, e2]; ring
  have h := row_meet (t := 13) (B0 := 30970) (o := true) (by decide +kernel) (by norm_num)
    (m := m) (j := j) (q := q) (by rw [hx, ← ha]; ring) hq
  rw [show 13+j+2 = 15+j by omega, show 9*2^13*m = 73728*m by ring] at h
  exact h


end CollatzConjecture.CrestLadderFamily
