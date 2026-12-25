set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1417.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1417, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1417 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1417.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1417

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 1417: u = 0 + 1417*2 = 2834, B = 1632466, arrivals 135/143. -/
theorem cell0_arrivals :
    iter 135 1632466 = 1 ∧ iter 143 14692193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1632466 ↔ P 14692193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 142, value 2. -/
theorem cell0_meet : iter 142 1632466 = iter 142 14692193 := by
  decide +kernel
/-- Cell 1 at j = 1417: u = 1 + 1417*4 = 5669, B = 3265426, arrivals 82/136. -/
theorem cell1_arrivals :
    iter 82 3265426 = 1 ∧ iter 136 29388833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3265426 ↔ P 29388833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 3265426 = iter 135 29388833 := by
  decide +kernel
/-- Cell 2 at j = 1417: u = 7 + 1417*8 = 11343, B = 6533650, arrivals 64/72. -/
theorem cell2_arrivals :
    iter 64 6533650 = 1 ∧ iter 72 58802849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6533650 ↔ P 58802849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 71, value 2. -/
theorem cell2_meet : iter 71 6533650 = iter 71 58802849 := by
  decide +kernel
/-- Cell 3 at j = 1417: u = 11 + 1417*16 = 22683, B = 13065490, arrivals 222/119. -/
theorem cell3_arrivals :
    iter 222 13065490 = 1 ∧ iter 119 117589409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13065490 ↔ P 117589409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13065490 ≠ iter k 117589409 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1417: u = 19 + 1417*32 = 45363, B = 26129170, arrivals 147/177. -/
theorem cell4_arrivals :
    iter 147 26129170 = 1 ∧ iter 177 235162529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26129170 ↔ P 235162529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 26129170 = iter 176 235162529 := by
  decide +kernel
/-- Cell 5 at j = 1417: u = 3 + 1417*64 = 90691, B = 52238098, arrivals 121/83. -/
theorem cell5_arrivals :
    iter 121 52238098 = 1 ∧ iter 83 470142881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52238098 ↔ P 470142881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 120, value 2. -/
theorem cell5_meet : iter 120 52238098 = iter 120 470142881 := by
  decide +kernel
/-- Cell 6 at j = 1417: u = 99 + 1417*128 = 181475, B = 104529682, arrivals 225/87. -/
theorem cell6_arrivals :
    iter 225 104529682 = 1 ∧ iter 87 940767137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104529682 ↔ P 940767137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 224, value 2. -/
theorem cell6_meet : iter 224 104529682 = iter 224 940767137 := by
  decide +kernel
/-- Cell 7 at j = 1417: u = 35 + 1417*256 = 362787, B = 208965394, arrivals 150/150. -/
theorem cell7_arrivals :
    iter 150 208965394 = 1 ∧ iter 150 1880688545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208965394 ↔ P 1880688545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 31380203. -/
theorem cell7_meet : iter 17 208965394 = iter 17 1880688545 := by
  decide +kernel
/-- Cell 8 at j = 1417: u = 419 + 1417*512 = 725923, B = 418131730, arrivals 89/89. -/
theorem cell8_arrivals :
    iter 89 418131730 = 1 ∧ iter 89 3763185569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418131730 ↔ P 3763185569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 23546468. -/
theorem cell8_meet : iter 20 418131730 = iter 20 3763185569 := by
  decide +kernel
/-- Cell 9 at j = 1417: u = 675 + 1417*1024 = 1451683, B = 836169490, arrivals 125/125. -/
theorem cell9_arrivals :
    iter 125 836169490 = 1 ∧ iter 125 7525525409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 836169490 ↔ P 7525525409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 23543822. -/
theorem cell9_meet : iter 21 836169490 = iter 21 7525525409 := by
  decide +kernel
/-- Cell 10 at j = 1417: u = 163 + 1417*2048 = 2902179, B = 1671655186, arrivals 164/153. -/
theorem cell10_arrivals :
    iter 164 1671655186 = 1 ∧ iter 153 15044896673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1671655186 ↔ P 15044896673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1671655186 ≠ iter k 15044896673 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1417: u = 1187 + 1417*4096 = 5805219, B = 3343806226, arrivals 92/154. -/
theorem cell11_arrivals :
    iter 92 3343806226 = 1 ∧ iter 154 30094256033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3343806226 ↔ P 30094256033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 153, value 2. -/
theorem cell11_meet : iter 153 3343806226 = iter 153 30094256033 := by
  decide +kernel
/-- Cell 12 at j = 1417: u = 7331 + 1417*8192 = 11615395, B = 6690467602, arrivals 128/185. -/
theorem cell12_arrivals :
    iter 128 6690467602 = 1 ∧ iter 185 60214208417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6690467602 ↔ P 60214208417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6690467602 ≠ iter k 60214208417 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1417: u = 3235 + 1417*16384 = 23219363, B = 13374353170, arrivals 148/205. -/
theorem cell13_arrivals :
    iter 148 13374353170 = 1 ∧ iter 205 120369178529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13374353170 ↔ P 120369178529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13374353170 ≠ iter k 120369178529 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1417: u = 11427 + 1417*32768 = 46443683, B = 26751561490, arrivals 298/244. -/
theorem cell14_arrivals :
    iter 298 26751561490 = 1 ∧ iter 244 240764053409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26751561490 ↔ P 240764053409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 297, value 2. -/
theorem cell14_meet : iter 297 26751561490 = iter 297 240764053409 := by
  decide +kernel
/-- Cell 16 at j = 1417: u = 27811 + 1417*131072 = 185756835, B = 106995937042, arrivals 132/170. -/
theorem cell16_arrivals :
    iter 132 106995937042 = 1 ∧ iter 170 962963433377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106995937042 ↔ P 962963433377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 169, value 2. -/
theorem cell16_meet : iter 169 106995937042 = iter 169 962963433377 := by
  decide +kernel
/-- Cell 17 at j = 1417: u = 224419 + 1417*262144 = 371682467, B = 214089101074, arrivals 133/255. -/
theorem cell17_arrivals :
    iter 133 214089101074 = 1 ∧ iter 255 1926801909665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214089101074 ↔ P 1926801909665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 254, value 2. -/
theorem cell17_meet : iter 254 214089101074 = iter 254 1926801909665 := by
  decide +kernel
/-- Cell 18 at j = 1417: u = 93347 + 1417*524288 = 743009443, B = 427973439250, arrivals 161/134. -/
theorem cell18_arrivals :
    iter 161 427973439250 = 1 ∧ iter 134 3851760953249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427973439250 ↔ P 3851760953249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 427973439250 ≠ iter k 3851760953249 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1417: u = 409824419 + 1417*452984832 = 642289331363, B = 369958654865170, arrivals 196/196. -/
theorem cell28_arrivals :
    iter 196 369958654865170 = 1 ∧ iter 196 3329627893786529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369958654865170 ↔ P 3329627893786529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 173809970849. -/
theorem cell28_meet : iter 38 369958654865170 = iter 38 3329627893786529 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1417: [3, 10, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13065490 ≠ iter k 117589409 ∧
    iter k 1671655186 ≠ iter k 15044896673 ∧
    iter k 6690467602 ≠ iter k 60214208417 ∧
    iter k 13374353170 ≠ iter k 120369178529 ∧
    iter k 427973439250 ≠ iter k 3851760953249 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1417
