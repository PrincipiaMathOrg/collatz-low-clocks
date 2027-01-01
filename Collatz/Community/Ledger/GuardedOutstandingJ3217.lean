set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3217.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3217, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3217 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3217.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3217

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










/-- Cell 0 at j = 3217: u = 0 + 3217*2 = 6434, B = 3706066, arrivals 79/141. -/
theorem cell0_arrivals :
    iter 79 3706066 = 1 ∧ iter 141 33354593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3706066 ↔ P 33354593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 3706066 = iter 140 33354593 := by
  decide +kernel
/-- Cell 1 at j = 3217: u = 1 + 3217*4 = 12869, B = 7412626, arrivals 134/153. -/
theorem cell1_arrivals :
    iter 134 7412626 = 1 ∧ iter 153 66713633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7412626 ↔ P 66713633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7412626 ≠ iter k 66713633 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3217: u = 7 + 3217*8 = 25743, B = 14828050, arrivals 108/81. -/
theorem cell2_arrivals :
    iter 108 14828050 = 1 ∧ iter 81 133452449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14828050 ↔ P 133452449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14828050 ≠ iter k 133452449 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3217: u = 11 + 3217*16 = 51483, B = 29654290, arrivals 144/98. -/
theorem cell3_arrivals :
    iter 144 29654290 = 1 ∧ iter 98 266888609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29654290 ↔ P 266888609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 29654290 = iter 143 266888609 := by
  decide +kernel
/-- Cell 4 at j = 3217: u = 19 + 3217*32 = 102963, B = 59306770, arrivals 80/221. -/
theorem cell4_arrivals :
    iter 80 59306770 = 1 ∧ iter 221 533760929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59306770 ↔ P 533760929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59306770 ≠ iter k 533760929 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3217: u = 3 + 3217*64 = 205891, B = 118593298, arrivals 100/84. -/
theorem cell5_arrivals :
    iter 100 118593298 = 1 ∧ iter 84 1067339681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118593298 ↔ P 1067339681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 99, value 2. -/
theorem cell5_meet : iter 99 118593298 = iter 99 1067339681 := by
  decide +kernel
/-- Cell 6 at j = 3217: u = 99 + 3217*128 = 411875, B = 237240082, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 237240082 = 1 ∧ iter 115 2135160737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237240082 ↔ P 2135160737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 20039735. -/
theorem cell6_meet : iter 21 237240082 = iter 21 2135160737 := by
  decide +kernel
/-- Cell 7 at j = 3217: u = 35 + 3217*256 = 823587, B = 474386194, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 474386194 = 1 ∧ iter 140 4269475745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474386194 ↔ P 4269475745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 71238278. -/
theorem cell7_meet : iter 17 474386194 = iter 17 4269475745 := by
  decide +kernel
/-- Cell 8 at j = 3217: u = 419 + 3217*512 = 1647523, B = 948973330, arrivals 133/87. -/
theorem cell8_arrivals :
    iter 133 948973330 = 1 ∧ iter 87 8540759969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 948973330 ↔ P 8540759969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 132, value 2. -/
theorem cell8_meet : iter 132 948973330 = iter 132 8540759969 := by
  decide +kernel
/-- Cell 9 at j = 3217: u = 675 + 3217*1024 = 3294883, B = 1897852690, arrivals 118/104. -/
theorem cell9_arrivals :
    iter 118 1897852690 = 1 ∧ iter 104 17080674209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1897852690 ↔ P 17080674209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 117, value 2. -/
theorem cell9_meet : iter 117 1897852690 = iter 117 17080674209 := by
  decide +kernel
/-- Cell 10 at j = 3217: u = 163 + 3217*2048 = 6588579, B = 3795021586, arrivals 89/189. -/
theorem cell10_arrivals :
    iter 89 3795021586 = 1 ∧ iter 189 34155194273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3795021586 ↔ P 34155194273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 3795021586 = iter 188 34155194273 := by
  decide +kernel
/-- Cell 11 at j = 3217: u = 1187 + 3217*4096 = 13178019, B = 7590539026, arrivals 152/163. -/
theorem cell11_arrivals :
    iter 152 7590539026 = 1 ∧ iter 163 68314851233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7590539026 ↔ P 68314851233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7590539026 ≠ iter k 68314851233 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3217: u = 7331 + 3217*8192 = 26360995, B = 15183933202, arrivals 145/137. -/
theorem cell12_arrivals :
    iter 145 15183933202 = 1 ∧ iter 137 136655398817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15183933202 ↔ P 136655398817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 144, value 2. -/
theorem cell12_meet : iter 144 15183933202 = iter 144 136655398817 := by
  decide +kernel
/-- Cell 13 at j = 3217: u = 3235 + 3217*16384 = 52710563, B = 30361284370, arrivals 122/154. -/
theorem cell13_arrivals :
    iter 122 30361284370 = 1 ∧ iter 154 273251559329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30361284370 ↔ P 273251559329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 30361284370 = iter 153 273251559329 := by
  decide +kernel
/-- Cell 14 at j = 3217: u = 11427 + 3217*32768 = 105426083, B = 60725423890, arrivals 147/147. -/
theorem cell14_arrivals :
    iter 147 60725423890 = 1 ∧ iter 147 546528815009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60725423890 ↔ P 546528815009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 47, value 13540304. -/
theorem cell14_meet : iter 47 60725423890 = iter 47 546528815009 := by
  decide +kernel
/-- Cell 16 at j = 3217: u = 27811 + 3217*131072 = 421686435, B = 242891386642, arrivals 420/157. -/
theorem cell16_arrivals :
    iter 420 242891386642 = 1 ∧ iter 157 2186022479777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242891386642 ↔ P 2186022479777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 242891386642 ≠ iter k 2186022479777 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3217: u = 224419 + 3217*262144 = 843541667, B = 485880000274, arrivals 96/96. -/
theorem cell17_arrivals :
    iter 96 485880000274 = 1 ∧ iter 96 4372920002465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485880000274 ↔ P 4372920002465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 58, value 476102. -/
theorem cell17_meet : iter 58 485880000274 = iter 58 4372920002465 := by
  decide +kernel
/-- Cell 18 at j = 3217: u = 93347 + 3217*524288 = 1686727843, B = 971555237650, arrivals 227/159. -/
theorem cell18_arrivals :
    iter 227 971555237650 = 1 ∧ iter 159 8743997138849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 971555237650 ↔ P 8743997138849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 971555237650 = iter 226 8743997138849 := by
  decide +kernel
/-- Cell 28 at j = 3217: u = 409824419 + 3217*452984832 = 1457662028963, B = 839613328682770, arrivals 232/232. -/
theorem cell28_arrivals :
    iter 232 839613328682770 = 1 ∧ iter 232 7556519958144929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 839613328682770 ↔ P 7556519958144929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 89, value 148423412. -/
theorem cell28_meet : iter 89 839613328682770 = iter 89 7556519958144929 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3217: [1, 2, 4, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7412626 ≠ iter k 66713633 ∧
    iter k 14828050 ≠ iter k 133452449 ∧
    iter k 59306770 ≠ iter k 533760929 ∧
    iter k 7590539026 ≠ iter k 68314851233 ∧
    iter k 242891386642 ≠ iter k 2186022479777 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3217
