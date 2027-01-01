set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3550.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3550, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3550 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3550.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3550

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










/-- Cell 0 at j = 3550: u = 0 + 3550*2 = 7100, B = 4089682, arrivals 73/65. -/
theorem cell0_arrivals :
    iter 73 4089682 = 1 ∧ iter 65 36807137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4089682 ↔ P 36807137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 72, value 2. -/
theorem cell0_meet : iter 72 4089682 = iter 72 36807137 := by
  decide +kernel
/-- Cell 1 at j = 3550: u = 1 + 3550*4 = 14201, B = 8179858, arrivals 104/104. -/
theorem cell1_arrivals :
    iter 104 8179858 = 1 ∧ iter 104 73618721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8179858 ↔ P 73618721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 77, value 5924. -/
theorem cell1_meet : iter 77 8179858 = iter 77 73618721 := by
  decide +kernel
/-- Cell 2 at j = 3550: u = 7 + 3550*8 = 28407, B = 16362514, arrivals 75/189. -/
theorem cell2_arrivals :
    iter 75 16362514 = 1 ∧ iter 189 147262625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16362514 ↔ P 147262625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 188, value 2. -/
theorem cell2_meet : iter 188 16362514 = iter 188 147262625 := by
  decide +kernel
/-- Cell 3 at j = 3550: u = 11 + 3550*16 = 56811, B = 32723218, arrivals 79/79. -/
theorem cell3_arrivals :
    iter 79 32723218 = 1 ∧ iter 79 294508961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32723218 ↔ P 294508961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 36, value 1660358. -/
theorem cell3_meet : iter 36 32723218 = iter 36 294508961 := by
  decide +kernel
/-- Cell 4 at j = 3550: u = 19 + 3550*32 = 113619, B = 65444626, arrivals 80/134. -/
theorem cell4_arrivals :
    iter 80 65444626 = 1 ∧ iter 134 589001633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65444626 ↔ P 589001633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 65444626 = iter 133 589001633 := by
  decide +kernel
/-- Cell 5 at j = 3550: u = 3 + 3550*64 = 227203, B = 130869010, arrivals 211/211. -/
theorem cell5_arrivals :
    iter 211 130869010 = 1 ∧ iter 211 1177821089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130869010 ↔ P 1177821089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 5527271. -/
theorem cell5_meet : iter 22 130869010 = iter 22 1177821089 := by
  decide +kernel
/-- Cell 6 at j = 3550: u = 99 + 3550*128 = 454499, B = 261791506, arrivals 147/239. -/
theorem cell6_arrivals :
    iter 147 261791506 = 1 ∧ iter 239 2356123553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261791506 ↔ P 2356123553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 238, value 2. -/
theorem cell6_meet : iter 238 261791506 = iter 238 2356123553 := by
  decide +kernel
/-- Cell 7 at j = 3550: u = 35 + 3550*256 = 908835, B = 523489042, arrivals 232/118. -/
theorem cell7_arrivals :
    iter 232 523489042 = 1 ∧ iter 118 4711401377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523489042 ↔ P 4711401377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 231, value 2. -/
theorem cell7_meet : iter 231 523489042 = iter 231 4711401377 := by
  decide +kernel
/-- Cell 8 at j = 3550: u = 419 + 3550*512 = 1818019, B = 1047179026, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 1047179026 = 1 ∧ iter 149 9424611233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1047179026 ↔ P 9424611233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 117940664. -/
theorem cell8_meet : iter 19 1047179026 = iter 19 9424611233 := by
  decide +kernel
/-- Cell 9 at j = 3550: u = 675 + 3550*1024 = 3635875, B = 2094264082, arrivals 131/223. -/
theorem cell9_arrivals :
    iter 131 2094264082 = 1 ∧ iter 223 18848376737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2094264082 ↔ P 18848376737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 222, value 2. -/
theorem cell9_meet : iter 222 2094264082 = iter 222 18848376737 := by
  decide +kernel
/-- Cell 10 at j = 3550: u = 163 + 3550*2048 = 7270563, B = 4187844370, arrivals 121/262. -/
theorem cell10_arrivals :
    iter 121 4187844370 = 1 ∧ iter 262 37690599329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4187844370 ↔ P 37690599329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4187844370 ≠ iter k 37690599329 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3550: u = 1187 + 3550*4096 = 14541987, B = 8376184594, arrivals 136/114. -/
theorem cell11_arrivals :
    iter 136 8376184594 = 1 ∧ iter 114 75385661345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8376184594 ↔ P 75385661345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 135, value 2. -/
theorem cell11_meet : iter 135 8376184594 = iter 135 75385661345 := by
  decide +kernel
/-- Cell 12 at j = 3550: u = 7331 + 3550*8192 = 29088931, B = 16755224338, arrivals 264/134. -/
theorem cell12_arrivals :
    iter 264 16755224338 = 1 ∧ iter 134 150797019041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16755224338 ↔ P 150797019041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 263, value 2. -/
theorem cell12_meet : iter 263 16755224338 = iter 263 150797019041 := by
  decide +kernel
/-- Cell 13 at j = 3550: u = 3235 + 3550*16384 = 58166435, B = 33503866642, arrivals 162/227. -/
theorem cell13_arrivals :
    iter 162 33503866642 = 1 ∧ iter 227 301534799777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33503866642 ↔ P 301534799777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33503866642 ≠ iter k 301534799777 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3550: u = 11427 + 3550*32768 = 116337827, B = 67010588434, arrivals 155/155. -/
theorem cell14_arrivals :
    iter 155 67010588434 = 1 ∧ iter 155 603095295905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67010588434 ↔ P 603095295905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 94446569. -/
theorem cell14_meet : iter 38 67010588434 = iter 38 603095295905 := by
  decide +kernel
/-- Cell 16 at j = 3550: u = 27811 + 3550*131072 = 465333411, B = 268032044818, arrivals 211/211. -/
theorem cell16_arrivals :
    iter 211 268032044818 = 1 ∧ iter 211 2412288403361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268032044818 ↔ P 2412288403361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 45, value 717176045. -/
theorem cell16_meet : iter 45 268032044818 = iter 45 2412288403361 := by
  decide +kernel
/-- Cell 17 at j = 3550: u = 224419 + 3550*262144 = 930835619, B = 536161316626, arrivals 139/120. -/
theorem cell17_arrivals :
    iter 139 536161316626 = 1 ∧ iter 120 4825451849633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536161316626 ↔ P 4825451849633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 536161316626 ≠ iter k 4825451849633 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3550: u = 93347 + 3550*524288 = 1861315747, B = 1072117870354, arrivals 148/167. -/
theorem cell18_arrivals :
    iter 148 1072117870354 = 1 ∧ iter 167 9649060833185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1072117870354 ↔ P 9649060833185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1072117870354 ≠ iter k 9649060833185 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3550: u = 409824419 + 3550*452984832 = 1608505978019, B = 926499443339026, arrivals 256/340. -/
theorem cell28_arrivals :
    iter 256 926499443339026 = 1 ∧ iter 340 8338494990051233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 926499443339026 ↔ P 8338494990051233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 339, value 2. -/
theorem cell28_meet : iter 339 926499443339026 = iter 339 8338494990051233 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3550: [10, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4187844370 ≠ iter k 37690599329 ∧
    iter k 33503866642 ≠ iter k 301534799777 ∧
    iter k 536161316626 ≠ iter k 4825451849633 ∧
    iter k 1072117870354 ≠ iter k 9649060833185 :=
  ⟨cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3550
