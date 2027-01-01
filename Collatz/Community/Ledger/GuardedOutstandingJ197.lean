set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 197.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 197, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 197 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 197.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ197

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










/-- Cell 0 at j = 197: u = 0 + 197*2 = 394, B = 227026, arrivals 102/148. -/
theorem cell0_arrivals :
    iter 102 227026 = 1 ∧ iter 148 2043233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227026 ↔ P 2043233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 147, value 2. -/
theorem cell0_meet : iter 147 227026 = iter 147 2043233 := by
  decide +kernel
/-- Cell 1 at j = 197: u = 1 + 197*4 = 789, B = 454546, arrivals 122/141. -/
theorem cell1_arrivals :
    iter 122 454546 = 1 ∧ iter 141 4090913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454546 ↔ P 4090913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 454546 ≠ iter k 4090913 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 197: u = 7 + 197*8 = 1583, B = 911890, arrivals 142/115. -/
theorem cell2_arrivals :
    iter 142 911890 = 1 ∧ iter 115 8207009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 911890 ↔ P 8207009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 911890 ≠ iter k 8207009 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 197: u = 11 + 197*16 = 3163, B = 1821970, arrivals 159/59. -/
theorem cell3_arrivals :
    iter 159 1821970 = 1 ∧ iter 59 16397729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1821970 ↔ P 16397729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 158, value 2. -/
theorem cell3_meet : iter 158 1821970 = iter 158 16397729 := by
  decide +kernel
/-- Cell 4 at j = 197: u = 19 + 197*32 = 6323, B = 3642130, arrivals 128/128. -/
theorem cell4_arrivals :
    iter 128 3642130 = 1 ∧ iter 128 32779169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3642130 ↔ P 32779169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 46, value 131564. -/
theorem cell4_meet : iter 46 3642130 = iter 46 32779169 := by
  decide +kernel
/-- Cell 5 at j = 197: u = 3 + 197*64 = 12611, B = 7264018, arrivals 218/115. -/
theorem cell5_arrivals :
    iter 218 7264018 = 1 ∧ iter 115 65376161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7264018 ↔ P 65376161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 7264018 ≠ iter k 65376161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 197: u = 99 + 197*128 = 25315, B = 14581522, arrivals 78/154. -/
theorem cell6_arrivals :
    iter 78 14581522 = 1 ∧ iter 154 131233697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14581522 ↔ P 131233697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 153, value 2. -/
theorem cell6_meet : iter 153 14581522 = iter 153 131233697 := by
  decide +kernel
/-- Cell 7 at j = 197: u = 35 + 197*256 = 50467, B = 29069074, arrivals 136/136. -/
theorem cell7_arrivals :
    iter 136 29069074 = 1 ∧ iter 136 261621665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29069074 ↔ P 261621665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 28, value 517952. -/
theorem cell7_meet : iter 28 29069074 = iter 28 261621665 := by
  decide +kernel
/-- Cell 8 at j = 197: u = 419 + 197*512 = 101283, B = 58339090, arrivals 80/137. -/
theorem cell8_arrivals :
    iter 80 58339090 = 1 ∧ iter 137 525051809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58339090 ↔ P 525051809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 58339090 ≠ iter k 525051809 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 197: u = 675 + 197*1024 = 202403, B = 116584210, arrivals 111/130. -/
theorem cell9_arrivals :
    iter 111 116584210 = 1 ∧ iter 130 1049257889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116584210 ↔ P 1049257889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 116584210 ≠ iter k 1049257889 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 197: u = 163 + 197*2048 = 403619, B = 232484626, arrivals 166/150. -/
theorem cell10_arrivals :
    iter 166 232484626 = 1 ∧ iter 150 2092361633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232484626 ↔ P 2092361633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 165, value 2. -/
theorem cell10_meet : iter 165 232484626 = iter 165 2092361633 := by
  decide +kernel
/-- Cell 11 at j = 197: u = 1187 + 197*4096 = 808099, B = 465465106, arrivals 113/86. -/
theorem cell11_arrivals :
    iter 113 465465106 = 1 ∧ iter 86 4189185953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465465106 ↔ P 4189185953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 465465106 ≠ iter k 4189185953 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 197: u = 7331 + 197*8192 = 1621155, B = 933785362, arrivals 290/290. -/
theorem cell12_arrivals :
    iter 290 933785362 = 1 ∧ iter 290 8404068257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 933785362 ↔ P 8404068257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 86, value 106967. -/
theorem cell12_meet : iter 86 933785362 = iter 86 8404068257 := by
  decide +kernel
/-- Cell 13 at j = 197: u = 3235 + 197*16384 = 3230883, B = 1860988690, arrivals 77/77. -/
theorem cell13_arrivals :
    iter 77 1860988690 = 1 ∧ iter 77 16748898209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1860988690 ↔ P 16748898209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 1554329. -/
theorem cell13_meet : iter 34 1860988690 = iter 34 16748898209 := by
  decide +kernel
/-- Cell 14 at j = 197: u = 11427 + 197*32768 = 6466723, B = 3724832530, arrivals 138/89. -/
theorem cell14_arrivals :
    iter 138 3724832530 = 1 ∧ iter 89 33523492769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3724832530 ↔ P 33523492769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 3724832530 ≠ iter k 33523492769 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 197: u = 27811 + 197*131072 = 25848995, B = 14889021202, arrivals 126/332. -/
theorem cell16_arrivals :
    iter 126 14889021202 = 1 ∧ iter 332 134001190817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14889021202 ↔ P 134001190817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 331, value 2. -/
theorem cell16_meet : iter 331 14889021202 = iter 331 134001190817 := by
  decide +kernel
/-- Cell 17 at j = 197: u = 224419 + 197*262144 = 51866787, B = 29875269394, arrivals 81/157. -/
theorem cell17_arrivals :
    iter 81 29875269394 = 1 ∧ iter 157 268877424545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29875269394 ↔ P 268877424545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 156, value 2. -/
theorem cell17_meet : iter 156 29875269394 = iter 156 268877424545 := by
  decide +kernel
/-- Cell 18 at j = 197: u = 93347 + 197*524288 = 103378083, B = 59545775890, arrivals 212/142. -/
theorem cell18_arrivals :
    iter 212 59545775890 = 1 ∧ iter 142 535911983009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59545775890 ↔ P 535911983009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 211, value 2. -/
theorem cell18_meet : iter 211 59545775890 = iter 211 535911983009 := by
  decide +kernel
/-- Cell 28 at j = 197: u = 409824419 + 197*452984832 = 89647836323, B = 51637153722130, arrivals 263/171. -/
theorem cell28_arrivals :
    iter 263 51637153722130 = 1 ∧ iter 171 464734383499169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51637153722130 ↔ P 464734383499169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 262, value 2. -/
theorem cell28_meet : iter 262 51637153722130 = iter 262 464734383499169 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 197: [1, 2, 5, 8, 9, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 454546 ≠ iter k 4090913 ∧
    iter k 911890 ≠ iter k 8207009 ∧
    iter k 7264018 ≠ iter k 65376161 ∧
    iter k 58339090 ≠ iter k 525051809 ∧
    iter k 116584210 ≠ iter k 1049257889 ∧
    iter k 465465106 ≠ iter k 4189185953 ∧
    iter k 3724832530 ≠ iter k 33523492769 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ197
