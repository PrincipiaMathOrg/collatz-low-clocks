set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3319.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3319, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3319 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3319.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3319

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










/-- Cell 0 at j = 3319: u = 0 + 3319*2 = 6638, B = 3823570, arrivals 95/114. -/
theorem cell0_arrivals :
    iter 95 3823570 = 1 ∧ iter 114 34412129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3823570 ↔ P 34412129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3823570 ≠ iter k 34412129 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3319: u = 1 + 3319*4 = 13277, B = 7647634, arrivals 115/134. -/
theorem cell1_arrivals :
    iter 115 7647634 = 1 ∧ iter 134 68828705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7647634 ↔ P 68828705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7647634 ≠ iter k 68828705 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3319: u = 7 + 3319*8 = 26559, B = 15298066, arrivals 162/162. -/
theorem cell2_arrivals :
    iter 162 15298066 = 1 ∧ iter 162 137682593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15298066 ↔ P 137682593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 50, value 11513. -/
theorem cell2_meet : iter 50 15298066 = iter 50 137682593 := by
  decide +kernel
/-- Cell 3 at j = 3319: u = 11 + 3319*16 = 53115, B = 30594322, arrivals 98/144. -/
theorem cell3_arrivals :
    iter 98 30594322 = 1 ∧ iter 144 275348897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30594322 ↔ P 275348897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 30594322 = iter 143 275348897 := by
  decide +kernel
/-- Cell 4 at j = 3319: u = 19 + 3319*32 = 106227, B = 61186834, arrivals 110/145. -/
theorem cell4_arrivals :
    iter 110 61186834 = 1 ∧ iter 145 550681505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61186834 ↔ P 550681505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61186834 ≠ iter k 550681505 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3319: u = 3 + 3319*64 = 212419, B = 122353426, arrivals 127/127. -/
theorem cell5_arrivals :
    iter 127 122353426 = 1 ∧ iter 127 1101180833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122353426 ↔ P 1101180833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 776018. -/
theorem cell5_meet : iter 39 122353426 = iter 39 1101180833 := by
  decide +kernel
/-- Cell 6 at j = 3319: u = 99 + 3319*128 = 424931, B = 244760338, arrivals 204/101. -/
theorem cell6_arrivals :
    iter 204 244760338 = 1 ∧ iter 101 2202843041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244760338 ↔ P 2202843041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 244760338 ≠ iter k 2202843041 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3319: u = 35 + 3319*256 = 849699, B = 489426706, arrivals 148/94. -/
theorem cell7_arrivals :
    iter 148 489426706 = 1 ∧ iter 94 4404840353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489426706 ↔ P 4404840353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 147, value 2. -/
theorem cell7_meet : iter 147 489426706 = iter 147 4404840353 := by
  decide +kernel
/-- Cell 8 at j = 3319: u = 419 + 3319*512 = 1699747, B = 979054354, arrivals 130/168. -/
theorem cell8_arrivals :
    iter 130 979054354 = 1 ∧ iter 168 8811489185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 979054354 ↔ P 8811489185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 167, value 2. -/
theorem cell8_meet : iter 167 979054354 = iter 167 8811489185 := by
  decide +kernel
/-- Cell 9 at j = 3319: u = 675 + 3319*1024 = 3399331, B = 1958014738, arrivals 234/234. -/
theorem cell9_arrivals :
    iter 234 1958014738 = 1 ∧ iter 234 17622132641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1958014738 ↔ P 17622132641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 31011383. -/
theorem cell9_meet : iter 25 1958014738 = iter 25 17622132641 := by
  decide +kernel
/-- Cell 10 at j = 3319: u = 163 + 3319*2048 = 6797475, B = 3915345682, arrivals 105/105. -/
theorem cell10_arrivals :
    iter 105 3915345682 = 1 ∧ iter 105 35238111137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3915345682 ↔ P 35238111137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 78, value 5834. -/
theorem cell10_meet : iter 78 3915345682 = iter 78 35238111137 := by
  decide +kernel
/-- Cell 11 at j = 3319: u = 1187 + 3319*4096 = 13595811, B = 7831187218, arrivals 209/179. -/
theorem cell11_arrivals :
    iter 209 7831187218 = 1 ∧ iter 179 70480684961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7831187218 ↔ P 70480684961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 208, value 2. -/
theorem cell11_meet : iter 208 7831187218 = iter 208 70480684961 := by
  decide +kernel
/-- Cell 12 at j = 3319: u = 7331 + 3319*8192 = 27196579, B = 15665229586, arrivals 172/153. -/
theorem cell12_arrivals :
    iter 172 15665229586 = 1 ∧ iter 153 140987066273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15665229586 ↔ P 140987066273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15665229586 ≠ iter k 140987066273 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3319: u = 3235 + 3319*16384 = 54381731, B = 31323877138, arrivals 97/135. -/
theorem cell13_arrivals :
    iter 97 31323877138 = 1 ∧ iter 135 281914894241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31323877138 ↔ P 281914894241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 134, value 2. -/
theorem cell13_meet : iter 134 31323877138 = iter 134 281914894241 := by
  decide +kernel
/-- Cell 14 at j = 3319: u = 11427 + 3319*32768 = 108768419, B = 62650609426, arrivals 136/212. -/
theorem cell14_arrivals :
    iter 136 62650609426 = 1 ∧ iter 212 563855484833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62650609426 ↔ P 563855484833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 62650609426 = iter 211 563855484833 := by
  decide +kernel
/-- Cell 16 at j = 3319: u = 27811 + 3319*131072 = 435055779, B = 250592128786, arrivals 122/195. -/
theorem cell16_arrivals :
    iter 122 250592128786 = 1 ∧ iter 195 2255329159073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250592128786 ↔ P 2255329159073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 250592128786 ≠ iter k 2255329159073 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3319: u = 224419 + 3319*262144 = 870280355, B = 501281484562, arrivals 139/177. -/
theorem cell17_arrivals :
    iter 139 501281484562 = 1 ∧ iter 177 4511533361057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501281484562 ↔ P 4511533361057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 176, value 2. -/
theorem cell17_meet : iter 176 501281484562 = iter 176 4511533361057 := by
  decide +kernel
/-- Cell 18 at j = 3319: u = 93347 + 3319*524288 = 1740205219, B = 1002358206226, arrivals 243/140. -/
theorem cell18_arrivals :
    iter 243 1002358206226 = 1 ∧ iter 140 9021223856033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1002358206226 ↔ P 9021223856033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1002358206226 ≠ iter k 9021223856033 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3319: u = 409824419 + 3319*452984832 = 1503866481827, B = 866227093532434, arrivals 183/183. -/
theorem cell28_arrivals :
    iter 183 866227093532434 = 1 ∧ iter 183 7796043841791905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 866227093532434 ↔ P 7796043841791905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 125, value 95924. -/
theorem cell28_meet : iter 125 866227093532434 = iter 125 7796043841791905 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3319: [0, 1, 4, 6, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3823570 ≠ iter k 34412129 ∧
    iter k 7647634 ≠ iter k 68828705 ∧
    iter k 61186834 ≠ iter k 550681505 ∧
    iter k 244760338 ≠ iter k 2202843041 ∧
    iter k 15665229586 ≠ iter k 140987066273 ∧
    iter k 250592128786 ≠ iter k 2255329159073 ∧
    iter k 1002358206226 ≠ iter k 9021223856033 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3319
