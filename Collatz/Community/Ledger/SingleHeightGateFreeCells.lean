import Collatz.Community.Ledger.CollatzSingleHeightReduction
import Collatz.Community.Ledger.Row314GateFreeCells

/-! # Gate-free cells of the single remaining height `244 + 576 t`

`CollatzSingleHeightReduction.open_steps_iff_single_height` reduces the open steps to
`SingleHeight L ReachesOne`: the agreement `Q P (244 + 576 t)` for every `t`, given agreement
below at `weight L`. For `B = 244 + 576 r`, if after `d + 6` shortcut steps the orbits of `B`
and `9B - 1` meet and their odd counts differ by two, then `Row314GateFreeCells.meet_cell`
gives `Q P` on the whole cell `t ≡ r (mod 2^d)`, with no helper, no price and no rank.

* `ok d r`: the decidable test of the cell `t ≡ r (mod 2^d)` at depth `d + 6`.
* `cellsAt d`: the 340 minimal gate-free cells with `10 ≤ d ≤ 17` from findings n-7f1773c53d
  (exact scan; total share of `t` exactly `129/16384`), each checked by kernel evaluation.
  First cell: `t ≡ 164 (mod 1024)`, `B = 94708`, `T^16(B) = T^16(9B-1) = 3161`.
* `q_of_gateFree`: `gateFree t = true → Q P (244 + 576 t)` for every shortcut-invariant `P`.
* `singleHeight_iff_off`, `open_steps_iff_single_height_off`: `SingleHeight` is equivalent to the
  same clause restricted to `t` outside every listed cell.
-/

namespace CollatzConjecture.SingleHeightGateFreeCells

open ThreeGradeLadder (oddc)
open ThreeLowPairRank (Q)
open CollatzSingleHeightReduction (SingleHeight)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 100000

/-- The cell `t ≡ r (mod 2^d)` of `244 + 576 t` meets gate-free at depth `d + 6`. -/
def ok (d r : ℕ) : Bool :=
  (shortcutStep^[d+6] (244+576*r) == shortcutStep^[d+6] (9*(244+576*r)-1)) &&
    (oddc (d+6) (244+576*r) == oddc (d+6) (9*(244+576*r)-1) + 2)

theorem cell {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {d r : ℕ}
    (h : ok d r = true) (k : ℕ) : Q P (244 + 576*(r + 2^d*k)) := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
  have e : 244 + 576*(r + 2^d*k) = (244+576*r) + 2^(d+6)*(9*k) := by ring
  show P _ ↔ P _
  rw [e]
  exact Row314GateFreeCells.meet_cell hp (by omega) h.1 h.2 k

/-- First cell: `t ≡ 164 (mod 1024)`, met after 16 steps at `3161`. -/
theorem first_cell : shortcutStep^[16] 94708 = 3161 ∧ shortcutStep^[16] 852371 = 3161 ∧
    oddc 16 94708 = 7 ∧ oddc 16 852371 = 5 := by decide +kernel

def c10_0 : List ℕ := [164]

def c11_0 : List ℕ := [932]

def c12_0 : List ℕ := [1444, 3364]

def c13_0 : List ℕ := [2116, 2808, 3572, 3812, 4388, 4516, 6988]

def c14_0 : List ℕ := [1220, 1764, 2340, 3142, 4468, 4900, 5620, 6092, 6564, 6832, 7940, 8260, 8824, 8952, 11108, 12812, 13132, 14606, 16060]

def c15_0 : List ℕ := [372, 524, 844, 1510, 1524, 2468, 2736, 3108, 3140, 3772, 5860, 6436, 6644, 7676, 10232, 10328, 12036, 12356, 12761, 12920, 13048, 15430, 16398, 17188, 17612, 18380, 18702, 19944, 22601, 22628, 23396, 24396, 25258, 25844, 29124, 29412, 29892, 30008, 32468]

def c16_0 : List ℕ := [28, 92, 676, 3060, 3844, 4164, 4324, 4836, 5432, 6862, 8206, 8564, 9428, 9702, 9716, 10216, 10510, 10820, 10928, 11332, 11752, 13156, 13991, 14409, 15548, 15868, 16116, 16345, 17066, 17652, 18168, 18388, 18424, 19652, 19772, 20056, 20750, 20780, 20953, 22814, 23812, 25100, 25420, 25956, 26552, 27684, 28036, 28604, 29016, 30820, 31220, 31588, 32076, 32452, 32588, 34065, 36868, 37316, 37496, 37624]

def c16_1 : List ℕ := [37958, 38084, 39716, 39736, 40660, 40908, 43428, 45068, 49292, 51288, 52105, 53708, 55668, 56390, 57464, 58032, 58124, 58148, 58572, 59150, 59340, 61116, 61688, 63204, 63780]

def c17_0 : List ℕ := [324, 1784, 2004, 2040, 3532, 3916, 4172, 4366, 4556, 5492, 5878, 6516, 7428, 7856, 8644, 8880, 10556, 11964, 12632, 14052, 15692, 16204, 16872, 18820, 19064, 20228, 20388, 20932, 21580, 21700, 22772, 23246, 24788, 25812, 26600, 28136, 28684, 29900, 30793, 31604, 32500, 32612, 33254, 33450, 33968, 34036, 35416, 36036, 36313, 36440, 40006, 40076, 40492, 40712, 41316, 41484, 41700, 41764, 41956, 42104]

def c17_1 : List ℕ := [42188, 42340, 42684, 42956, 45304, 46756, 47382, 48756, 49244, 49828, 50948, 51120, 52212, 52732, 53262, 53318, 53476, 53988, 54204, 54342, 55096, 56100, 56120, 57292, 59364, 60996, 62316, 62468, 62572, 62809, 62908, 65020, 65497, 65724, 67684, 68489, 68924, 69932, 70105, 71172, 72204, 72740, 73988, 76276, 77188, 77524, 77690, 77756, 79118, 79430, 79972, 80164, 80347, 80740, 81464, 82216, 82252, 83217, 83724, 86020]

def c17_2 : List ℕ := [86084, 86320, 86760, 87988, 88152, 89812, 90126, 90585, 91854, 92428, 92430, 92580, 94713, 95076, 95096, 95244, 96582, 98340, 98444, 98726, 100440, 104644, 104734, 105230, 106616, 107276, 107340, 107448, 107832, 108016, 108302, 108472, 109604, 109774, 113140, 113348, 113732, 113988, 114372, 114558, 114716, 118008, 118406, 118662, 119416, 119544, 120036, 120120, 120824, 121948, 122344, 123252, 123720, 124390, 124404, 124708, 125001, 125508, 125607, 125616]

def c17_3 : List ℕ := [125900, 126020, 127658, 128244, 128679, 130236]

/-- Minimal gate-free cells `t ≡ r (mod 2^d)` of `244 + 576 t`, `10 ≤ d ≤ 17`. -/
def cellsAt : ℕ → List ℕ
  | 10 => c10_0
  | 11 => c11_0
  | 12 => c12_0
  | 13 => c13_0
  | 14 => c14_0
  | 15 => c15_0
  | 16 => c16_0 ++ c16_1
  | 17 => c17_0 ++ c17_1 ++ c17_2 ++ c17_3
  | _ => []

private theorem c10_0_ok : c10_0.all (ok 10) = true := by decide +kernel
private theorem c11_0_ok : c11_0.all (ok 11) = true := by decide +kernel
private theorem c12_0_ok : c12_0.all (ok 12) = true := by decide +kernel
private theorem c13_0_ok : c13_0.all (ok 13) = true := by decide +kernel
private theorem c14_0_ok : c14_0.all (ok 14) = true := by decide +kernel
private theorem c15_0_ok : c15_0.all (ok 15) = true := by decide +kernel
private theorem c16_0_ok : c16_0.all (ok 16) = true := by decide +kernel
private theorem c16_1_ok : c16_1.all (ok 16) = true := by decide +kernel
private theorem c17_0_ok : c17_0.all (ok 17) = true := by decide +kernel
private theorem c17_1_ok : c17_1.all (ok 17) = true := by decide +kernel
private theorem c17_2_ok : c17_2.all (ok 17) = true := by decide +kernel
private theorem c17_3_ok : c17_3.all (ok 17) = true := by decide +kernel

theorem cellsAt_ok (d r : ℕ) (hr : r ∈ cellsAt d) : ok d r = true := by
  have key : ∀ (L : List ℕ) d, L.all (ok d) = true → r ∈ L → ok d r = true := by
    intro L d hL hm
    exact List.all_eq_true.mp hL r hm
  unfold cellsAt at hr
  split at hr
  · exact key (c10_0) 10 (by simp only [List.all_append, c10_0_ok, Bool.and_self, Bool.and_true]) hr
  · exact key (c11_0) 11 (by simp only [List.all_append, c11_0_ok, Bool.and_self, Bool.and_true]) hr
  · exact key (c12_0) 12 (by simp only [List.all_append, c12_0_ok, Bool.and_self, Bool.and_true]) hr
  · exact key (c13_0) 13 (by simp only [List.all_append, c13_0_ok, Bool.and_self, Bool.and_true]) hr
  · exact key (c14_0) 14 (by simp only [List.all_append, c14_0_ok, Bool.and_self, Bool.and_true]) hr
  · exact key (c15_0) 15 (by simp only [List.all_append, c15_0_ok, Bool.and_self, Bool.and_true]) hr
  · exact key (c16_0 ++ c16_1) 16 (by simp only [List.all_append, c16_0_ok, c16_1_ok, Bool.and_self, Bool.and_true]) hr
  · exact key (c17_0 ++ c17_1 ++ c17_2 ++ c17_3) 17 (by simp only [List.all_append, c17_0_ok, c17_1_ok, c17_2_ok, c17_3_ok, Bool.and_self, Bool.and_true]) hr
  · simp at hr

/-- `t` lies in one of the listed gate-free cells. -/
def gateFree (t : ℕ) : Bool := (List.range 18).any fun d => (cellsAt d).contains (t % 2^d)

/-- Every gate-free cell satisfies the agreement, at every rank. -/
theorem q_of_gateFree {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {t : ℕ}
    (g : gateFree t = true) : Q P (244 + 576*t) := by
  rw [gateFree, List.any_eq_true] at g
  obtain ⟨d, -, hd⟩ := g
  have mem : t % 2^d ∈ cellsAt d := by simpa using hd
  have e : t = t % 2^d + 2^d*(t / 2^d) := (Nat.mod_add_div t (2^d)).symm
  rw [e]
  exact cell hp (cellsAt_ok d _ mem) _

/-- `SingleHeight` with every gate-free cell removed. -/
def SingleHeightOff (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ t, gateFree t = false →
    TriplingAgreementBelowWith (CollatzSingleHeightReduction.weight L) P (244+576*t) →
      Q P (244+576*t)

theorem singleHeight_iff_off {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    SingleHeight L P ↔ SingleHeightOff L P := by
  constructor
  · intro all t _ below
    exact all t below
  · intro off t below
    cases g : gateFree t
    · exact off t g below
    · exact q_of_gateFree hp g

theorem open_steps_iff_single_height_off {L : ℕ} (big : 2^31 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ SingleHeightOff L ReachesOne :=
  (CollatzSingleHeightReduction.open_steps_iff_single_height big).trans
    (singleHeight_iff_off invariant L)

#print axioms cellsAt_ok
#print axioms q_of_gateFree
#print axioms singleHeight_iff_off
#print axioms open_steps_iff_single_height_off

end CollatzConjecture.SingleHeightGateFreeCells
