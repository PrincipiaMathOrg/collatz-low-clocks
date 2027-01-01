set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3244.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3244, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3244 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3244.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3244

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










/-- Cell 0 at j = 3244: u = 0 + 3244*2 = 6488, B = 3737170, arrivals 160/106. -/
theorem cell0_arrivals :
    iter 160 3737170 = 1 ∧ iter 106 33634529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3737170 ↔ P 33634529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3737170 = iter 159 33634529 := by
  decide +kernel
/-- Cell 1 at j = 3244: u = 1 + 3244*4 = 12977, B = 7474834, arrivals 161/123. -/
theorem cell1_arrivals :
    iter 161 7474834 = 1 ∧ iter 123 67273505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7474834 ↔ P 67273505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 160, value 2. -/
theorem cell1_meet : iter 160 7474834 = iter 160 67273505 := by
  decide +kernel
/-- Cell 2 at j = 3244: u = 7 + 3244*8 = 25959, B = 14952466, arrivals 78/108. -/
theorem cell2_arrivals :
    iter 78 14952466 = 1 ∧ iter 108 134572193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14952466 ↔ P 134572193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 107, value 2. -/
theorem cell2_meet : iter 107 14952466 = iter 107 134572193 := by
  decide +kernel
/-- Cell 3 at j = 3244: u = 11 + 3244*16 = 51915, B = 29903122, arrivals 98/125. -/
theorem cell3_arrivals :
    iter 98 29903122 = 1 ∧ iter 125 269128097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29903122 ↔ P 269128097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29903122 ≠ iter k 269128097 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3244: u = 19 + 3244*32 = 103827, B = 59804434, arrivals 72/72. -/
theorem cell4_arrivals :
    iter 72 59804434 = 1 ∧ iter 72 538239905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59804434 ↔ P 538239905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 2841581. -/
theorem cell4_meet : iter 25 59804434 = iter 25 538239905 := by
  decide +kernel
/-- Cell 5 at j = 3244: u = 3 + 3244*64 = 207619, B = 119588626, arrivals 95/81. -/
theorem cell5_arrivals :
    iter 95 119588626 = 1 ∧ iter 81 1076297633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119588626 ↔ P 1076297633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 94, value 2. -/
theorem cell5_meet : iter 94 119588626 = iter 94 1076297633 := by
  decide +kernel
/-- Cell 6 at j = 3244: u = 99 + 3244*128 = 415331, B = 239230738, arrivals 96/96. -/
theorem cell6_arrivals :
    iter 96 239230738 = 1 ∧ iter 96 2153076641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239230738 ↔ P 2153076641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 52, value 15005. -/
theorem cell6_meet : iter 52 239230738 = iter 52 2153076641 := by
  decide +kernel
/-- Cell 7 at j = 3244: u = 35 + 3244*256 = 830499, B = 478367506, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 478367506 = 1 ∧ iter 129 4305307553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478367506 ↔ P 4305307553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 47890766. -/
theorem cell7_meet : iter 16 478367506 = iter 16 4305307553 := by
  decide +kernel
/-- Cell 8 at j = 3244: u = 419 + 3244*512 = 1661347, B = 956935954, arrivals 103/130. -/
theorem cell8_arrivals :
    iter 103 956935954 = 1 ∧ iter 130 8612423585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 956935954 ↔ P 8612423585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 956935954 ≠ iter k 8612423585 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3244: u = 675 + 3244*1024 = 3322531, B = 1913777938, arrivals 142/272. -/
theorem cell9_arrivals :
    iter 142 1913777938 = 1 ∧ iter 272 17224001441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1913777938 ↔ P 17224001441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 271, value 2. -/
theorem cell9_meet : iter 271 1913777938 = iter 271 17224001441 := by
  decide +kernel
/-- Cell 10 at j = 3244: u = 163 + 3244*2048 = 6643875, B = 3826872082, arrivals 132/132. -/
theorem cell10_arrivals :
    iter 132 3826872082 = 1 ∧ iter 132 34441848737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3826872082 ↔ P 34441848737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 109, value 344. -/
theorem cell10_meet : iter 109 3826872082 = iter 109 34441848737 := by
  decide +kernel
/-- Cell 11 at j = 3244: u = 1187 + 3244*4096 = 13288611, B = 7654240018, arrivals 163/133. -/
theorem cell11_arrivals :
    iter 163 7654240018 = 1 ∧ iter 133 68888160161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7654240018 ↔ P 68888160161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 162, value 2. -/
theorem cell11_meet : iter 162 7654240018 = iter 162 68888160161 := by
  decide +kernel
/-- Cell 12 at j = 3244: u = 7331 + 3244*8192 = 26582179, B = 15311335186, arrivals 186/134. -/
theorem cell12_arrivals :
    iter 186 15311335186 = 1 ∧ iter 134 137802016673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15311335186 ↔ P 137802016673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 15311335186 = iter 185 137802016673 := by
  decide +kernel
/-- Cell 13 at j = 3244: u = 3235 + 3244*16384 = 53152931, B = 30616088338, arrivals 119/271. -/
theorem cell13_arrivals :
    iter 119 30616088338 = 1 ∧ iter 271 275544795041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30616088338 ↔ P 275544795041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 270, value 2. -/
theorem cell13_meet : iter 270 30616088338 = iter 270 275544795041 := by
  decide +kernel
/-- Cell 14 at j = 3244: u = 11427 + 3244*32768 = 106310819, B = 61235031826, arrivals 223/204. -/
theorem cell14_arrivals :
    iter 223 61235031826 = 1 ∧ iter 204 551115286433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61235031826 ↔ P 551115286433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61235031826 ≠ iter k 551115286433 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3244: u = 27811 + 3244*131072 = 425225379, B = 244929818386, arrivals 106/122. -/
theorem cell16_arrivals :
    iter 106 244929818386 = 1 ∧ iter 122 2204368365473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244929818386 ↔ P 2204368365473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 121, value 2. -/
theorem cell16_meet : iter 121 244929818386 = iter 121 2204368365473 := by
  decide +kernel
/-- Cell 17 at j = 3244: u = 224419 + 3244*262144 = 850619555, B = 489956863762, arrivals 107/150. -/
theorem cell17_arrivals :
    iter 107 489956863762 = 1 ∧ iter 150 4409611773857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489956863762 ↔ P 4409611773857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 489956863762 ≠ iter k 4409611773857 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3244: u = 93347 + 3244*524288 = 1700883619, B = 979708964626, arrivals 140/227. -/
theorem cell18_arrivals :
    iter 140 979708964626 = 1 ∧ iter 227 8817380681633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 979708964626 ↔ P 8817380681633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 979708964626 ≠ iter k 8817380681633 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3244: u = 409824419 + 3244*452984832 = 1469892619427, B = 846658148790034, arrivals 213/281. -/
theorem cell28_arrivals :
    iter 213 846658148790034 = 1 ∧ iter 281 7619923339110305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 846658148790034 ↔ P 7619923339110305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 280, value 2. -/
theorem cell28_meet : iter 280 846658148790034 = iter 280 7619923339110305 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3244: [3, 8, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 29903122 ≠ iter k 269128097 ∧
    iter k 956935954 ≠ iter k 8612423585 ∧
    iter k 61235031826 ≠ iter k 551115286433 ∧
    iter k 489956863762 ≠ iter k 4409611773857 ∧
    iter k 979708964626 ≠ iter k 8817380681633 :=
  ⟨cell3_never_meet k, cell8_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3244
