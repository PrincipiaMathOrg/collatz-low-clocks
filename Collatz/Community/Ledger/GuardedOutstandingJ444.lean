set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 444.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 444, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 444 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 444.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ444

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










/-- Cell 0 at j = 444: u = 0 + 444*2 = 888, B = 511570, arrivals 73/73. -/
theorem cell0_arrivals :
    iter 73 511570 = 1 ∧ iter 73 4604129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511570 ↔ P 4604129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 41, value 7301. -/
theorem cell0_meet : iter 41 511570 = iter 41 4604129 := by
  decide +kernel
/-- Cell 1 at j = 444: u = 1 + 444*4 = 1777, B = 1023634, arrivals 63/74. -/
theorem cell1_arrivals :
    iter 63 1023634 = 1 ∧ iter 74 9212705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1023634 ↔ P 9212705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1023634 ≠ iter k 9212705 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 444: u = 7 + 444*8 = 3559, B = 2050066, arrivals 129/213. -/
theorem cell2_arrivals :
    iter 129 2050066 = 1 ∧ iter 213 18450593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2050066 ↔ P 18450593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 212, value 2. -/
theorem cell2_meet : iter 212 2050066 = iter 212 18450593 := by
  decide +kernel
/-- Cell 3 at j = 444: u = 11 + 444*16 = 7115, B = 4098322, arrivals 141/111. -/
theorem cell3_arrivals :
    iter 141 4098322 = 1 ∧ iter 111 36884897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4098322 ↔ P 36884897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 4098322 = iter 140 36884897 := by
  decide +kernel
/-- Cell 4 at j = 444: u = 19 + 444*32 = 14227, B = 8194834, arrivals 126/66. -/
theorem cell4_arrivals :
    iter 126 8194834 = 1 ∧ iter 66 73753505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8194834 ↔ P 73753505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 8194834 = iter 125 73753505 := by
  decide +kernel
/-- Cell 5 at j = 444: u = 3 + 444*64 = 28419, B = 16369426, arrivals 127/113. -/
theorem cell5_arrivals :
    iter 127 16369426 = 1 ∧ iter 113 147324833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16369426 ↔ P 147324833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 126, value 2. -/
theorem cell5_meet : iter 126 16369426 = iter 126 147324833 := by
  decide +kernel
/-- Cell 6 at j = 444: u = 99 + 444*128 = 56931, B = 32792338, arrivals 133/79. -/
theorem cell6_arrivals :
    iter 133 32792338 = 1 ∧ iter 79 295131041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32792338 ↔ P 295131041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 132, value 2. -/
theorem cell6_meet : iter 132 32792338 = iter 132 295131041 := by
  decide +kernel
/-- Cell 7 at j = 444: u = 35 + 444*256 = 113699, B = 65490706, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 65490706 = 1 ∧ iter 153 589416353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65490706 ↔ P 589416353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 6556466. -/
theorem cell7_meet : iter 16 65490706 = iter 16 589416353 := by
  decide +kernel
/-- Cell 8 at j = 444: u = 419 + 444*512 = 227747, B = 131182354, arrivals 162/146. -/
theorem cell8_arrivals :
    iter 162 131182354 = 1 ∧ iter 146 1180641185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131182354 ↔ P 1180641185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 161, value 2. -/
theorem cell8_meet : iter 161 131182354 = iter 161 1180641185 := by
  decide +kernel
/-- Cell 9 at j = 444: u = 675 + 444*1024 = 455331, B = 262270738, arrivals 174/147. -/
theorem cell9_arrivals :
    iter 174 262270738 = 1 ∧ iter 147 2360436641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262270738 ↔ P 2360436641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 262270738 ≠ iter k 2360436641 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 444: u = 163 + 444*2048 = 909475, B = 523857682, arrivals 83/164. -/
theorem cell10_arrivals :
    iter 83 523857682 = 1 ∧ iter 164 4714719137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523857682 ↔ P 4714719137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 523857682 ≠ iter k 4714719137 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 444: u = 1187 + 444*4096 = 1819811, B = 1048211218, arrivals 138/119. -/
theorem cell11_arrivals :
    iter 138 1048211218 = 1 ∧ iter 119 9433900961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1048211218 ↔ P 9433900961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1048211218 ≠ iter k 9433900961 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 444: u = 7331 + 444*8192 = 3644579, B = 2099277586, arrivals 131/185. -/
theorem cell12_arrivals :
    iter 131 2099277586 = 1 ∧ iter 185 18893498273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2099277586 ↔ P 18893498273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 184, value 2. -/
theorem cell12_meet : iter 184 2099277586 = iter 184 18893498273 := by
  decide +kernel
/-- Cell 13 at j = 444: u = 3235 + 444*16384 = 7277731, B = 4191973138, arrivals 121/121. -/
theorem cell13_arrivals :
    iter 121 4191973138 = 1 ∧ iter 121 37727758241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4191973138 ↔ P 37727758241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 58, value 2994446. -/
theorem cell13_meet : iter 58 4191973138 = iter 58 37727758241 := by
  decide +kernel
/-- Cell 14 at j = 444: u = 11427 + 444*32768 = 14560419, B = 8386801426, arrivals 198/141. -/
theorem cell14_arrivals :
    iter 198 8386801426 = 1 ∧ iter 141 75481212833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8386801426 ↔ P 75481212833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8386801426 ≠ iter k 75481212833 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 444: u = 27811 + 444*131072 = 58223779, B = 33536896786, arrivals 86/86. -/
theorem cell16_arrivals :
    iter 86 33536896786 = 1 ∧ iter 86 301832071073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33536896786 ↔ P 301832071073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 74694836. -/
theorem cell16_meet : iter 31 33536896786 = iter 31 301832071073 := by
  decide +kernel
/-- Cell 17 at j = 444: u = 224419 + 444*262144 = 116616355, B = 67171020562, arrivals 136/155. -/
theorem cell17_arrivals :
    iter 136 67171020562 = 1 ∧ iter 155 604539185057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67171020562 ↔ P 604539185057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 67171020562 ≠ iter k 604539185057 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 444: u = 93347 + 444*524288 = 232877219, B = 134137278226, arrivals 156/164. -/
theorem cell18_arrivals :
    iter 156 134137278226 = 1 ∧ iter 164 1207235504033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134137278226 ↔ P 1207235504033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 2. -/
theorem cell18_meet : iter 163 134137278226 = iter 163 1207235504033 := by
  decide +kernel
/-- Cell 28 at j = 444: u = 409824419 + 444*452984832 = 201535089827, B = 116084211740434, arrivals 215/215. -/
theorem cell28_arrivals :
    iter 215 116084211740434 = 1 ∧ iter 215 1044757905663905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116084211740434 ↔ P 1044757905663905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 7773960440. -/
theorem cell28_meet : iter 63 116084211740434 = iter 63 1044757905663905 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 444: [1, 9, 10, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1023634 ≠ iter k 9212705 ∧
    iter k 262270738 ≠ iter k 2360436641 ∧
    iter k 523857682 ≠ iter k 4714719137 ∧
    iter k 1048211218 ≠ iter k 9433900961 ∧
    iter k 8386801426 ≠ iter k 75481212833 ∧
    iter k 67171020562 ≠ iter k 604539185057 :=
  ⟨cell1_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ444
