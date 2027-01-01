set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2052.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2052, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2052 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2052.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2052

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










/-- Cell 0 at j = 2052: u = 0 + 2052*2 = 4104, B = 2363986, arrivals 61/83. -/
theorem cell0_arrivals :
    iter 61 2363986 = 1 ∧ iter 83 21275873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2363986 ↔ P 21275873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 82, value 2. -/
theorem cell0_meet : iter 82 2363986 = iter 82 21275873 := by
  decide +kernel
/-- Cell 1 at j = 2052: u = 1 + 2052*4 = 8209, B = 4728466, arrivals 62/146. -/
theorem cell1_arrivals :
    iter 62 4728466 = 1 ∧ iter 146 42556193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4728466 ↔ P 42556193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 145, value 2. -/
theorem cell1_meet : iter 145 4728466 = iter 145 42556193 := by
  decide +kernel
/-- Cell 2 at j = 2052: u = 7 + 2052*8 = 16423, B = 9459730, arrivals 63/85. -/
theorem cell2_arrivals :
    iter 63 9459730 = 1 ∧ iter 85 85137569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9459730 ↔ P 85137569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 84, value 2. -/
theorem cell2_meet : iter 84 9459730 = iter 84 85137569 := by
  decide +kernel
/-- Cell 3 at j = 2052: u = 11 + 2052*16 = 32843, B = 18917650, arrivals 259/186. -/
theorem cell3_arrivals :
    iter 259 18917650 = 1 ∧ iter 186 170258849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18917650 ↔ P 170258849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18917650 ≠ iter k 170258849 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2052: u = 19 + 2052*32 = 65683, B = 37833490, arrivals 65/65. -/
theorem cell4_arrivals :
    iter 65 37833490 = 1 ∧ iter 65 340501409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37833490 ↔ P 340501409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 1065269. -/
theorem cell4_meet : iter 21 37833490 = iter 21 340501409 := by
  decide +kernel
/-- Cell 5 at j = 2052: u = 3 + 2052*64 = 131331, B = 75646738, arrivals 196/196. -/
theorem cell5_arrivals :
    iter 196 75646738 = 1 ∧ iter 196 680820641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75646738 ↔ P 680820641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 58293722. -/
theorem cell5_meet : iter 40 75646738 = iter 40 680820641 := by
  decide +kernel
/-- Cell 6 at j = 2052: u = 99 + 2052*128 = 262755, B = 151346962, arrivals 75/89. -/
theorem cell6_arrivals :
    iter 75 151346962 = 1 ∧ iter 89 1362122657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151346962 ↔ P 1362122657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 88, value 2. -/
theorem cell6_meet : iter 88 151346962 = iter 88 1362122657 := by
  decide +kernel
/-- Cell 7 at j = 2052: u = 35 + 2052*256 = 525347, B = 302599954, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 302599954 = 1 ∧ iter 125 2723399585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302599954 ↔ P 2723399585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 30294164. -/
theorem cell7_meet : iter 16 302599954 = iter 16 2723399585 := by
  decide +kernel
/-- Cell 8 at j = 2052: u = 419 + 2052*512 = 1051043, B = 605400850, arrivals 218/218. -/
theorem cell8_arrivals :
    iter 218 605400850 = 1 ∧ iter 218 5448607649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605400850 ↔ P 5448607649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 40, value 1919855. -/
theorem cell8_meet : iter 40 605400850 = iter 40 5448607649 := by
  decide +kernel
/-- Cell 9 at j = 2052: u = 675 + 2052*1024 = 2101923, B = 1210707730, arrivals 92/176. -/
theorem cell9_arrivals :
    iter 92 1210707730 = 1 ∧ iter 176 10896369569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1210707730 ↔ P 10896369569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 175, value 2. -/
theorem cell9_meet : iter 175 1210707730 = iter 175 10896369569 := by
  decide +kernel
/-- Cell 10 at j = 2052: u = 163 + 2052*2048 = 4202659, B = 2420731666, arrivals 93/201. -/
theorem cell10_arrivals :
    iter 93 2420731666 = 1 ∧ iter 201 21786584993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2420731666 ↔ P 21786584993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 200, value 2. -/
theorem cell10_meet : iter 200 2420731666 = iter 200 21786584993 := by
  decide +kernel
/-- Cell 11 at j = 2052: u = 1187 + 2052*4096 = 8406179, B = 4841959186, arrivals 129/118. -/
theorem cell11_arrivals :
    iter 129 4841959186 = 1 ∧ iter 118 43577632673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4841959186 ↔ P 43577632673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4841959186 ≠ iter k 43577632673 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2052: u = 7331 + 2052*8192 = 16817315, B = 9686773522, arrivals 127/95. -/
theorem cell12_arrivals :
    iter 127 9686773522 = 1 ∧ iter 95 87180961697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9686773522 ↔ P 87180961697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 126, value 2. -/
theorem cell12_meet : iter 126 9686773522 = iter 126 87180961697 := by
  decide +kernel
/-- Cell 13 at j = 2052: u = 3235 + 2052*16384 = 33623203, B = 19366965010, arrivals 158/196. -/
theorem cell13_arrivals :
    iter 158 19366965010 = 1 ∧ iter 196 174302685089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19366965010 ↔ P 174302685089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 195, value 2. -/
theorem cell13_meet : iter 195 19366965010 = iter 195 174302685089 := by
  decide +kernel
/-- Cell 14 at j = 2052: u = 11427 + 2052*32768 = 67251363, B = 38736785170, arrivals 102/181. -/
theorem cell14_arrivals :
    iter 102 38736785170 = 1 ∧ iter 181 348631066529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38736785170 ↔ P 348631066529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38736785170 ≠ iter k 348631066529 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2052: u = 27811 + 2052*131072 = 268987555, B = 154936831762, arrivals 207/115. -/
theorem cell16_arrivals :
    iter 207 154936831762 = 1 ∧ iter 115 1394431485857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154936831762 ↔ P 1394431485857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 206, value 2. -/
theorem cell16_meet : iter 206 154936831762 = iter 206 1394431485857 := by
  decide +kernel
/-- Cell 17 at j = 2052: u = 224419 + 2052*262144 = 538143907, B = 309970890514, arrivals 227/227. -/
theorem cell17_arrivals :
    iter 227 309970890514 = 1 ∧ iter 227 2789738014625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309970890514 ↔ P 2789738014625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 56, value 10934372. -/
theorem cell17_meet : iter 56 309970890514 = iter 56 2789738014625 := by
  decide +kernel
/-- Cell 18 at j = 2052: u = 93347 + 2052*524288 = 1075932323, B = 619737018130, arrivals 201/201. -/
theorem cell18_arrivals :
    iter 201 619737018130 = 1 ∧ iter 201 5577633163169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619737018130 ↔ P 5577633163169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 71, value 13131722. -/
theorem cell18_meet : iter 71 619737018130 = iter 71 5577633163169 := by
  decide +kernel
/-- Cell 28 at j = 2052: u = 409824419 + 2052*452984832 = 929934699683, B = 535642387017490, arrivals 225/260. -/
theorem cell28_arrivals :
    iter 225 535642387017490 = 1 ∧ iter 260 4820781483157409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535642387017490 ↔ P 4820781483157409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 535642387017490 ≠ iter k 4820781483157409 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 2052: [3, 11, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18917650 ≠ iter k 170258849 ∧
    iter k 4841959186 ≠ iter k 43577632673 ∧
    iter k 38736785170 ≠ iter k 348631066529 ∧
    iter k 535642387017490 ≠ iter k 4820781483157409 :=
  ⟨cell3_never_meet k, cell11_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2052
