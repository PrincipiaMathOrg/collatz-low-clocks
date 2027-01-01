set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 157.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 157, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 157 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 157.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ157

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










/-- Cell 0 at j = 157: u = 0 + 157*2 = 314, B = 180946, arrivals 70/146. -/
theorem cell0_arrivals :
    iter 70 180946 = 1 ∧ iter 146 1628513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180946 ↔ P 1628513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 180946 = iter 145 1628513 := by
  decide +kernel
/-- Cell 1 at j = 157: u = 1 + 157*4 = 629, B = 362386, arrivals 79/136. -/
theorem cell1_arrivals :
    iter 79 362386 = 1 ∧ iter 136 3261473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362386 ↔ P 3261473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 362386 ≠ iter k 3261473 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 157: u = 7 + 157*8 = 1263, B = 727570, arrivals 137/129. -/
theorem cell2_arrivals :
    iter 137 727570 = 1 ∧ iter 129 6548129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 727570 ↔ P 6548129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 136, value 2. -/
theorem cell2_meet : iter 136 727570 = iter 136 6548129 := by
  decide +kernel
/-- Cell 3 at j = 157: u = 11 + 157*16 = 2523, B = 1453330, arrivals 65/73. -/
theorem cell3_arrivals :
    iter 65 1453330 = 1 ∧ iter 73 13079969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1453330 ↔ P 13079969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 72, value 2. -/
theorem cell3_meet : iter 72 1453330 = iter 72 13079969 := by
  decide +kernel
/-- Cell 4 at j = 157: u = 19 + 157*32 = 5043, B = 2904850, arrivals 120/139. -/
theorem cell4_arrivals :
    iter 120 2904850 = 1 ∧ iter 139 26143649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2904850 ↔ P 26143649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2904850 ≠ iter k 26143649 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 157: u = 3 + 157*64 = 10051, B = 5789458, arrivals 121/121. -/
theorem cell5_arrivals :
    iter 121 5789458 = 1 ∧ iter 121 52105121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5789458 ↔ P 52105121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 46, value 627383. -/
theorem cell5_meet : iter 46 5789458 = iter 46 52105121 := by
  decide +kernel
/-- Cell 6 at j = 157: u = 99 + 157*128 = 20195, B = 11632402, arrivals 103/103. -/
theorem cell6_arrivals :
    iter 103 11632402 = 1 ∧ iter 103 104691617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11632402 ↔ P 104691617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 41, value 55334. -/
theorem cell6_meet : iter 41 11632402 = iter 41 104691617 := by
  decide +kernel
/-- Cell 7 at j = 157: u = 35 + 157*256 = 40227, B = 23170834, arrivals 123/69. -/
theorem cell7_arrivals :
    iter 123 23170834 = 1 ∧ iter 69 208537505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23170834 ↔ P 208537505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 122, value 2. -/
theorem cell7_meet : iter 122 23170834 = iter 122 208537505 := by
  decide +kernel
/-- Cell 8 at j = 157: u = 419 + 157*512 = 80803, B = 46542610, arrivals 124/105. -/
theorem cell8_arrivals :
    iter 124 46542610 = 1 ∧ iter 105 418883489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46542610 ↔ P 418883489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 46542610 ≠ iter k 418883489 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 157: u = 675 + 157*1024 = 161443, B = 92991250, arrivals 55/55. -/
theorem cell9_arrivals :
    iter 55 92991250 = 1 ∧ iter 55 836921249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92991250 ↔ P 836921249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 552305. -/
theorem cell9_meet : iter 28 92991250 = iter 28 836921249 := by
  decide +kernel
/-- Cell 10 at j = 157: u = 163 + 157*2048 = 321699, B = 185298706, arrivals 80/126. -/
theorem cell10_arrivals :
    iter 80 185298706 = 1 ∧ iter 126 1667688353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185298706 ↔ P 1667688353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 125, value 2. -/
theorem cell10_meet : iter 125 185298706 = iter 125 1667688353 := by
  decide +kernel
/-- Cell 11 at j = 157: u = 1187 + 157*4096 = 644259, B = 371093266, arrivals 173/138. -/
theorem cell11_arrivals :
    iter 173 371093266 = 1 ∧ iter 138 3339839393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371093266 ↔ P 3339839393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 371093266 ≠ iter k 3339839393 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 157: u = 7331 + 157*8192 = 1293475, B = 745041682, arrivals 147/204. -/
theorem cell12_arrivals :
    iter 147 745041682 = 1 ∧ iter 204 6705375137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 745041682 ↔ P 6705375137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 745041682 ≠ iter k 6705375137 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 157: u = 3235 + 157*16384 = 2575523, B = 1483501330, arrivals 156/129. -/
theorem cell13_arrivals :
    iter 156 1483501330 = 1 ∧ iter 129 13351511969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1483501330 ↔ P 13351511969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1483501330 ≠ iter k 13351511969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 157: u = 11427 + 157*32768 = 5156003, B = 2969857810, arrivals 111/168. -/
theorem cell14_arrivals :
    iter 111 2969857810 = 1 ∧ iter 168 26728720289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2969857810 ↔ P 26728720289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2969857810 ≠ iter k 26728720289 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 157: u = 27811 + 157*131072 = 20606115, B = 11869122322, arrivals 94/94. -/
theorem cell16_arrivals :
    iter 94 11869122322 = 1 ∧ iter 94 106822100897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11869122322 ↔ P 106822100897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 63, value 1091. -/
theorem cell16_meet : iter 63 11869122322 = iter 63 106822100897 := by
  decide +kernel
/-- Cell 17 at j = 157: u = 224419 + 157*262144 = 41381027, B = 23835471634, arrivals 152/236. -/
theorem cell17_arrivals :
    iter 152 23835471634 = 1 ∧ iter 236 214519244705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23835471634 ↔ P 214519244705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 235, value 2. -/
theorem cell17_meet : iter 235 23835471634 = iter 235 214519244705 := by
  decide +kernel
/-- Cell 18 at j = 157: u = 93347 + 157*524288 = 82406563, B = 47466180370, arrivals 134/134. -/
theorem cell18_arrivals :
    iter 134 47466180370 = 1 ∧ iter 134 427195623329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47466180370 ↔ P 427195623329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 90, value 4196. -/
theorem cell18_meet : iter 90 47466180370 = iter 90 427195623329 := by
  decide +kernel
/-- Cell 28 at j = 157: u = 409824419 + 157*452984832 = 71528443043, B = 41200383192850, arrivals 280/215. -/
theorem cell28_arrivals :
    iter 280 41200383192850 = 1 ∧ iter 215 370803448735649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41200383192850 ↔ P 370803448735649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 41200383192850 ≠ iter k 370803448735649 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 157: [1, 4, 8, 11, 12, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 362386 ≠ iter k 3261473 ∧
    iter k 2904850 ≠ iter k 26143649 ∧
    iter k 46542610 ≠ iter k 418883489 ∧
    iter k 371093266 ≠ iter k 3339839393 ∧
    iter k 745041682 ≠ iter k 6705375137 ∧
    iter k 1483501330 ≠ iter k 13351511969 ∧
    iter k 2969857810 ≠ iter k 26728720289 ∧
    iter k 41200383192850 ≠ iter k 370803448735649 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ157
