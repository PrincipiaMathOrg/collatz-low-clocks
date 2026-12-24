set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2076.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2076, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2076 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2076.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2076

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










/-- Cell 0 at j = 2076: u = 0 + 2076*2 = 4152, B = 2391634, arrivals 126/218. -/
theorem cell0_arrivals :
    iter 126 2391634 = 1 ∧ iter 218 21524705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2391634 ↔ P 21524705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 217, value 2. -/
theorem cell0_meet : iter 217 2391634 = iter 217 21524705 := by
  decide +kernel
/-- Cell 1 at j = 2076: u = 1 + 2076*4 = 8305, B = 4783762, arrivals 51/89. -/
theorem cell1_arrivals :
    iter 51 4783762 = 1 ∧ iter 89 43053857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4783762 ↔ P 43053857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 88, value 2. -/
theorem cell1_meet : iter 88 4783762 = iter 88 43053857 := by
  decide +kernel
/-- Cell 2 at j = 2076: u = 7 + 2076*8 = 16615, B = 9570322, arrivals 90/101. -/
theorem cell2_arrivals :
    iter 90 9570322 = 1 ∧ iter 101 86132897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9570322 ↔ P 86132897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9570322 ≠ iter k 86132897 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2076: u = 11 + 2076*16 = 33227, B = 19138834, arrivals 221/91. -/
theorem cell3_arrivals :
    iter 221 19138834 = 1 ∧ iter 91 172249505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19138834 ↔ P 172249505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 220, value 2. -/
theorem cell3_meet : iter 220 19138834 = iter 220 172249505 := by
  decide +kernel
/-- Cell 4 at j = 2076: u = 19 + 2076*32 = 66451, B = 38275858, arrivals 130/130. -/
theorem cell4_arrivals :
    iter 130 38275858 = 1 ∧ iter 130 344482721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38275858 ↔ P 344482721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 124, value 20. -/
theorem cell4_meet : iter 124 38275858 = iter 124 344482721 := by
  decide +kernel
/-- Cell 5 at j = 2076: u = 3 + 2076*64 = 132867, B = 76531474, arrivals 131/104. -/
theorem cell5_arrivals :
    iter 131 76531474 = 1 ∧ iter 104 688783265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76531474 ↔ P 688783265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 76531474 ≠ iter k 688783265 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2076: u = 99 + 2076*128 = 265827, B = 153116434, arrivals 140/154. -/
theorem cell6_arrivals :
    iter 140 153116434 = 1 ∧ iter 154 1378047905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153116434 ↔ P 1378047905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 153, value 2. -/
theorem cell6_meet : iter 153 153116434 = iter 153 1378047905 := by
  decide +kernel
/-- Cell 7 at j = 2076: u = 35 + 2076*256 = 531491, B = 306138898, arrivals 103/103. -/
theorem cell7_arrivals :
    iter 103 306138898 = 1 ∧ iter 103 2755250081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306138898 ↔ P 2755250081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 30648458. -/
theorem cell7_meet : iter 16 306138898 = iter 16 2755250081 := by
  decide +kernel
/-- Cell 8 at j = 2076: u = 419 + 2076*512 = 1063331, B = 612478738, arrivals 161/96. -/
theorem cell8_arrivals :
    iter 161 612478738 = 1 ∧ iter 96 5512308641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612478738 ↔ P 5512308641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 612478738 ≠ iter k 5512308641 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2076: u = 675 + 2076*1024 = 2126499, B = 1224863506, arrivals 157/143. -/
theorem cell9_arrivals :
    iter 157 1224863506 = 1 ∧ iter 143 11023771553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1224863506 ↔ P 11023771553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 156, value 2. -/
theorem cell9_meet : iter 156 1224863506 = iter 156 11023771553 := by
  decide +kernel
/-- Cell 10 at j = 2076: u = 163 + 2076*2048 = 4251811, B = 2449043218, arrivals 174/174. -/
theorem cell10_arrivals :
    iter 174 2449043218 = 1 ∧ iter 174 22041388961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2449043218 ↔ P 22041388961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 115, value 7499. -/
theorem cell10_meet : iter 115 2449043218 = iter 115 22041388961 := by
  decide +kernel
/-- Cell 11 at j = 2076: u = 1187 + 2076*4096 = 8504483, B = 4898582290, arrivals 99/191. -/
theorem cell11_arrivals :
    iter 99 4898582290 = 1 ∧ iter 191 44087240609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4898582290 ↔ P 44087240609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 190, value 2. -/
theorem cell11_meet : iter 190 4898582290 = iter 190 44087240609 := by
  decide +kernel
/-- Cell 12 at j = 2076: u = 7331 + 2076*8192 = 17013923, B = 9800019730, arrivals 100/184. -/
theorem cell12_arrivals :
    iter 100 9800019730 = 1 ∧ iter 184 88200177569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9800019730 ↔ P 88200177569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 183, value 2. -/
theorem cell12_meet : iter 183 9800019730 = iter 183 88200177569 := by
  decide +kernel
/-- Cell 13 at j = 2076: u = 3235 + 2076*16384 = 34016419, B = 19593457426, arrivals 161/161. -/
theorem cell13_arrivals :
    iter 161 19593457426 = 1 ∧ iter 161 176341116833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19593457426 ↔ P 176341116833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 80, value 591131. -/
theorem cell13_meet : iter 80 19593457426 = iter 80 176341116833 := by
  decide +kernel
/-- Cell 14 at j = 2076: u = 11427 + 2076*32768 = 68037795, B = 39189770002, arrivals 110/110. -/
theorem cell14_arrivals :
    iter 110 39189770002 = 1 ∧ iter 110 352707930017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39189770002 ↔ P 352707930017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 196391612. -/
theorem cell14_meet : iter 33 39189770002 = iter 33 352707930017 := by
  decide +kernel
/-- Cell 16 at j = 2076: u = 27811 + 2076*131072 = 272133283, B = 156748771090, arrivals 161/161. -/
theorem cell16_arrivals :
    iter 161 156748771090 = 1 ∧ iter 161 1410738939809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156748771090 ↔ P 1410738939809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 261838262. -/
theorem cell16_meet : iter 33 156748771090 = iter 33 1410738939809 := by
  decide +kernel
/-- Cell 17 at j = 2076: u = 224419 + 2076*262144 = 544435363, B = 313594769170, arrivals 143/197. -/
theorem cell17_arrivals :
    iter 143 313594769170 = 1 ∧ iter 197 2822352922529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313594769170 ↔ P 2822352922529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 2. -/
theorem cell17_meet : iter 196 313594769170 = iter 196 2822352922529 := by
  decide +kernel
/-- Cell 18 at j = 2076: u = 93347 + 2076*524288 = 1088515235, B = 626984775442, arrivals 144/182. -/
theorem cell18_arrivals :
    iter 144 626984775442 = 1 ∧ iter 182 5642862978977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626984775442 ↔ P 5642862978977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 181, value 2. -/
theorem cell18_meet : iter 181 626984775442 = iter 181 5642862978977 := by
  decide +kernel
/-- Cell 28 at j = 2076: u = 409824419 + 2076*452984832 = 940806335651, B = 541904449335058, arrivals 214/176. -/
theorem cell28_arrivals :
    iter 214 541904449335058 = 1 ∧ iter 176 4877140044015521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541904449335058 ↔ P 4877140044015521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 213, value 2. -/
theorem cell28_meet : iter 213 541904449335058 = iter 213 4877140044015521 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2076: [2, 5, 8]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9570322 ≠ iter k 86132897 ∧
    iter k 76531474 ≠ iter k 688783265 ∧
    iter k 612478738 ≠ iter k 5512308641 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell8_never_meet k⟩

end GuardedOutstandingJ2076
