set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3875.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3875, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3875 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3875.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3875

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










/-- Cell 0 at j = 3875: u = 0 + 3875*2 = 7750, B = 4464082, arrivals 130/130. -/
theorem cell0_arrivals :
    iter 130 4464082 = 1 ∧ iter 130 40176737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4464082 ↔ P 40176737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 416. -/
theorem cell0_meet : iter 118 4464082 = iter 118 40176737 := by
  decide +kernel
/-- Cell 1 at j = 3875: u = 1 + 3875*4 = 15501, B = 8928658, arrivals 82/82. -/
theorem cell1_arrivals :
    iter 82 8928658 = 1 ∧ iter 82 80357921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8928658 ↔ P 80357921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 27, value 35354. -/
theorem cell1_meet : iter 27 8928658 = iter 27 80357921 := by
  decide +kernel
/-- Cell 2 at j = 3875: u = 7 + 3875*8 = 31007, B = 17860114, arrivals 113/113. -/
theorem cell2_arrivals :
    iter 113 17860114 = 1 ∧ iter 113 160741025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17860114 ↔ P 160741025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 57, value 25517. -/
theorem cell2_meet : iter 57 17860114 = iter 57 160741025 := by
  decide +kernel
/-- Cell 3 at j = 3875: u = 11 + 3875*16 = 62011, B = 35718418, arrivals 206/206. -/
theorem cell3_arrivals :
    iter 206 35718418 = 1 ∧ iter 206 321465761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35718418 ↔ P 321465761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 65, value 145316. -/
theorem cell3_meet : iter 65 35718418 = iter 65 321465761 := by
  decide +kernel
/-- Cell 4 at j = 3875: u = 19 + 3875*32 = 124019, B = 71435026, arrivals 207/188. -/
theorem cell4_arrivals :
    iter 207 71435026 = 1 ∧ iter 188 642915233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71435026 ↔ P 642915233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71435026 ≠ iter k 642915233 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3875: u = 3 + 3875*64 = 248003, B = 142849810, arrivals 208/197. -/
theorem cell5_arrivals :
    iter 208 142849810 = 1 ∧ iter 197 1285648289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142849810 ↔ P 1285648289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 142849810 ≠ iter k 1285648289 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3875: u = 99 + 3875*128 = 496099, B = 285753106, arrivals 117/133. -/
theorem cell6_arrivals :
    iter 117 285753106 = 1 ∧ iter 133 2571777953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285753106 ↔ P 2571777953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 132, value 2. -/
theorem cell6_meet : iter 132 285753106 = iter 132 2571777953 := by
  decide +kernel
/-- Cell 7 at j = 3875: u = 35 + 3875*256 = 992035, B = 571412242, arrivals 172/88. -/
theorem cell7_arrivals :
    iter 172 571412242 = 1 ∧ iter 88 5142710177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571412242 ↔ P 5142710177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 171, value 2. -/
theorem cell7_meet : iter 171 571412242 = iter 171 5142710177 := by
  decide +kernel
/-- Cell 8 at j = 3875: u = 419 + 3875*512 = 1984419, B = 1143025426, arrivals 119/200. -/
theorem cell8_arrivals :
    iter 119 1143025426 = 1 ∧ iter 200 10287228833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1143025426 ↔ P 10287228833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1143025426 ≠ iter k 10287228833 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3875: u = 675 + 3875*1024 = 3968675, B = 2285956882, arrivals 74/174. -/
theorem cell9_arrivals :
    iter 74 2285956882 = 1 ∧ iter 174 20573611937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2285956882 ↔ P 20573611937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 173, value 2. -/
theorem cell9_meet : iter 173 2285956882 = iter 173 20573611937 := by
  decide +kernel
/-- Cell 10 at j = 3875: u = 163 + 3875*2048 = 7936163, B = 4571229970, arrivals 194/140. -/
theorem cell10_arrivals :
    iter 194 4571229970 = 1 ∧ iter 140 41141069729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4571229970 ↔ P 41141069729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 4571229970 = iter 193 41141069729 := by
  decide +kernel
/-- Cell 11 at j = 3875: u = 1187 + 3875*4096 = 15873187, B = 9142955794, arrivals 176/195. -/
theorem cell11_arrivals :
    iter 176 9142955794 = 1 ∧ iter 195 82286602145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9142955794 ↔ P 82286602145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9142955794 ≠ iter k 82286602145 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3875: u = 7331 + 3875*8192 = 31751331, B = 18288766738, arrivals 139/120. -/
theorem cell12_arrivals :
    iter 139 18288766738 = 1 ∧ iter 120 164598900641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18288766738 ↔ P 164598900641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18288766738 ≠ iter k 164598900641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3875: u = 3235 + 3875*16384 = 63491235, B = 36570951442, arrivals 143/197. -/
theorem cell13_arrivals :
    iter 143 36570951442 = 1 ∧ iter 197 329138562977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36570951442 ↔ P 329138562977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 196, value 2. -/
theorem cell13_meet : iter 196 36570951442 = iter 196 329138562977 := by
  decide +kernel
/-- Cell 14 at j = 3875: u = 11427 + 3875*32768 = 126987427, B = 73144758034, arrivals 206/109. -/
theorem cell14_arrivals :
    iter 206 73144758034 = 1 ∧ iter 109 658302822305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73144758034 ↔ P 658302822305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 73144758034 ≠ iter k 658302822305 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3875: u = 27811 + 3875*131072 = 507931811, B = 292568723218, arrivals 200/200. -/
theorem cell16_arrivals :
    iter 200 292568723218 = 1 ∧ iter 200 2633118508961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292568723218 ↔ P 2633118508961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 868829051. -/
theorem cell16_meet : iter 29 292568723218 = iter 29 2633118508961 := by
  decide +kernel
/-- Cell 17 at j = 3875: u = 224419 + 3875*262144 = 1016032419, B = 585234673426, arrivals 220/220. -/
theorem cell17_arrivals :
    iter 220 585234673426 = 1 ∧ iter 220 5267112060833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585234673426 ↔ P 5267112060833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 134, value 2492. -/
theorem cell17_meet : iter 134 585234673426 = iter 134 5267112060833 := by
  decide +kernel
/-- Cell 18 at j = 3875: u = 93347 + 3875*524288 = 2031709347, B = 1170264583954, arrivals 137/183. -/
theorem cell18_arrivals :
    iter 137 1170264583954 = 1 ∧ iter 183 10532381255585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1170264583954 ↔ P 10532381255585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1170264583954 = iter 182 10532381255585 := by
  decide +kernel
/-- Cell 28 at j = 3875: u = 409824419 + 3875*452984832 = 1755726048419, B = 1011298203889426, arrivals 188/356. -/
theorem cell28_arrivals :
    iter 188 1011298203889426 = 1 ∧ iter 356 9101683835004833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1011298203889426 ↔ P 9101683835004833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 355, value 2. -/
theorem cell28_meet : iter 355 1011298203889426 = iter 355 9101683835004833 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3875: [4, 5, 8, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 71435026 ≠ iter k 642915233 ∧
    iter k 142849810 ≠ iter k 1285648289 ∧
    iter k 1143025426 ≠ iter k 10287228833 ∧
    iter k 9142955794 ≠ iter k 82286602145 ∧
    iter k 18288766738 ≠ iter k 164598900641 ∧
    iter k 73144758034 ≠ iter k 658302822305 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3875
