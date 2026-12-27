set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1176.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1176, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1176 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1176.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1176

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










/-- Cell 0 at j = 1176: u = 0 + 1176*2 = 2352, B = 1354834, arrivals 60/157. -/
theorem cell0_arrivals :
    iter 60 1354834 = 1 ∧ iter 157 12193505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1354834 ↔ P 12193505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1354834 ≠ iter k 12193505 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1176: u = 1 + 1176*4 = 4705, B = 2710162, arrivals 61/61. -/
theorem cell1_arrivals :
    iter 61 2710162 = 1 ∧ iter 61 24391457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2710162 ↔ P 24391457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 54, value 128. -/
theorem cell1_meet : iter 54 2710162 = iter 54 24391457 := by
  decide +kernel
/-- Cell 2 at j = 1176: u = 7 + 1176*8 = 9415, B = 5423122, arrivals 78/170. -/
theorem cell2_arrivals :
    iter 78 5423122 = 1 ∧ iter 170 48808097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5423122 ↔ P 48808097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 5423122 = iter 169 48808097 := by
  decide +kernel
/-- Cell 3 at j = 1176: u = 11 + 1176*16 = 18827, B = 10844434, arrivals 228/117. -/
theorem cell3_arrivals :
    iter 228 10844434 = 1 ∧ iter 117 97599905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10844434 ↔ P 97599905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10844434 ≠ iter k 97599905 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1176: u = 19 + 1176*32 = 37651, B = 21687058, arrivals 96/96. -/
theorem cell4_arrivals :
    iter 96 21687058 = 1 ∧ iter 96 195183521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21687058 ↔ P 195183521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 20, value 1221275. -/
theorem cell4_meet : iter 20 21687058 = iter 20 195183521 := by
  decide +kernel
/-- Cell 5 at j = 1176: u = 3 + 1176*64 = 75267, B = 43353874, arrivals 127/181. -/
theorem cell5_arrivals :
    iter 127 43353874 = 1 ∧ iter 181 390184865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43353874 ↔ P 390184865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 180, value 2. -/
theorem cell5_meet : iter 180 43353874 = iter 180 390184865 := by
  decide +kernel
/-- Cell 6 at j = 1176: u = 99 + 1176*128 = 150627, B = 86761234, arrivals 98/136. -/
theorem cell6_arrivals :
    iter 98 86761234 = 1 ∧ iter 136 780851105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86761234 ↔ P 780851105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 86761234 = iter 135 780851105 := by
  decide +kernel
/-- Cell 7 at j = 1176: u = 35 + 1176*256 = 301091, B = 173428498, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 173428498 = 1 ∧ iter 99 1560856481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173428498 ↔ P 1560856481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 17362433. -/
theorem cell7_meet : iter 16 173428498 = iter 16 1560856481 := by
  decide +kernel
/-- Cell 8 at j = 1176: u = 419 + 1176*512 = 602531, B = 347057938, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 347057938 = 1 ∧ iter 92 3123521441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347057938 ↔ P 3123521441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 26058737. -/
theorem cell8_meet : iter 18 347057938 = iter 18 3123521441 := by
  decide +kernel
/-- Cell 9 at j = 1176: u = 675 + 1176*1024 = 1204899, B = 694021906, arrivals 101/185. -/
theorem cell9_arrivals :
    iter 101 694021906 = 1 ∧ iter 185 6246197153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 694021906 ↔ P 6246197153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 184, value 2. -/
theorem cell9_meet : iter 184 694021906 = iter 184 6246197153 := by
  decide +kernel
/-- Cell 10 at j = 1176: u = 163 + 1176*2048 = 2408611, B = 1387360018, arrivals 70/170. -/
theorem cell10_arrivals :
    iter 70 1387360018 = 1 ∧ iter 170 12486240161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1387360018 ↔ P 12486240161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 169, value 2. -/
theorem cell10_meet : iter 169 1387360018 = iter 169 12486240161 := by
  decide +kernel
/-- Cell 11 at j = 1176: u = 1187 + 1176*4096 = 4818083, B = 2775215890, arrivals 103/198. -/
theorem cell11_arrivals :
    iter 103 2775215890 = 1 ∧ iter 198 24976943009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2775215890 ↔ P 24976943009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2775215890 ≠ iter k 24976943009 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1176: u = 7331 + 1176*8192 = 9641123, B = 5553286930, arrivals 142/180. -/
theorem cell12_arrivals :
    iter 142 5553286930 = 1 ∧ iter 180 49979582369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5553286930 ↔ P 49979582369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 5553286930 = iter 179 49979582369 := by
  decide +kernel
/-- Cell 13 at j = 1176: u = 3235 + 1176*16384 = 19270819, B = 11099991826, arrivals 181/181. -/
theorem cell13_arrivals :
    iter 181 11099991826 = 1 ∧ iter 181 99899926433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11099991826 ↔ P 99899926433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 112, value 125. -/
theorem cell13_meet : iter 112 11099991826 = iter 112 99899926433 := by
  decide +kernel
/-- Cell 14 at j = 1176: u = 11427 + 1176*32768 = 38546595, B = 22202838802, arrivals 190/190. -/
theorem cell14_arrivals :
    iter 190 22202838802 = 1 ∧ iter 190 199825549217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22202838802 ↔ P 199825549217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 34, value 55632521. -/
theorem cell14_meet : iter 34 22202838802 = iter 34 199825549217 := by
  decide +kernel
/-- Cell 16 at j = 1176: u = 27811 + 1176*131072 = 154168483, B = 88801046290, arrivals 192/176. -/
theorem cell16_arrivals :
    iter 192 88801046290 = 1 ∧ iter 176 799209416609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88801046290 ↔ P 799209416609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 88801046290 = iter 191 799209416609 := by
  decide +kernel
/-- Cell 17 at j = 1176: u = 224419 + 1176*262144 = 308505763, B = 177699319570, arrivals 177/231. -/
theorem cell17_arrivals :
    iter 177 177699319570 = 1 ∧ iter 231 1599293876129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177699319570 ↔ P 1599293876129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 230, value 2. -/
theorem cell17_meet : iter 230 177699319570 = iter 230 1599293876129 := by
  decide +kernel
/-- Cell 18 at j = 1176: u = 93347 + 1176*524288 = 616656035, B = 355193876242, arrivals 194/140. -/
theorem cell18_arrivals :
    iter 194 355193876242 = 1 ∧ iter 140 3196744886177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355193876242 ↔ P 3196744886177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 193, value 2. -/
theorem cell18_meet : iter 193 355193876242 = iter 193 3196744886177 := by
  decide +kernel
/-- Cell 28 at j = 1176: u = 409824419 + 1176*452984832 = 533119986851, B = 307077112426258, arrivals 256/256. -/
theorem cell28_arrivals :
    iter 256 307077112426258 = 1 ∧ iter 256 2763694011836321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307077112426258 ↔ P 2763694011836321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 146, value 2873. -/
theorem cell28_meet : iter 146 307077112426258 = iter 146 2763694011836321 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1176: [0, 3, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1354834 ≠ iter k 12193505 ∧
    iter k 10844434 ≠ iter k 97599905 ∧
    iter k 2775215890 ≠ iter k 24976943009 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ1176
