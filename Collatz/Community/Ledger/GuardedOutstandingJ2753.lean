set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2753.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2753, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2753 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2753.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2753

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










/-- Cell 0 at j = 2753: u = 0 + 2753*2 = 5506, B = 3171538, arrivals 117/117. -/
theorem cell0_arrivals :
    iter 117 3171538 = 1 ∧ iter 117 28543841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3171538 ↔ P 28543841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 93, value 692. -/
theorem cell0_meet : iter 93 3171538 = iter 93 28543841 := by
  decide +kernel
/-- Cell 1 at j = 2753: u = 1 + 2753*4 = 11013, B = 6343570, arrivals 110/72. -/
theorem cell1_arrivals :
    iter 110 6343570 = 1 ∧ iter 72 57092129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6343570 ↔ P 57092129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 6343570 = iter 109 57092129 := by
  decide +kernel
/-- Cell 2 at j = 2753: u = 7 + 2753*8 = 22031, B = 12689938, arrivals 138/92. -/
theorem cell2_arrivals :
    iter 138 12689938 = 1 ∧ iter 92 114209441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12689938 ↔ P 114209441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 12689938 = iter 137 114209441 := by
  decide +kernel
/-- Cell 3 at j = 2753: u = 11 + 2753*16 = 44059, B = 25378066, arrivals 104/74. -/
theorem cell3_arrivals :
    iter 104 25378066 = 1 ∧ iter 74 228402593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25378066 ↔ P 228402593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 103, value 2. -/
theorem cell3_meet : iter 103 25378066 = iter 103 228402593 := by
  decide +kernel
/-- Cell 4 at j = 2753: u = 19 + 2753*32 = 88115, B = 50754322, arrivals 102/178. -/
theorem cell4_arrivals :
    iter 102 50754322 = 1 ∧ iter 178 456788897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50754322 ↔ P 456788897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 177, value 2. -/
theorem cell4_meet : iter 177 50754322 = iter 177 456788897 := by
  decide +kernel
/-- Cell 5 at j = 2753: u = 3 + 2753*64 = 176195, B = 101488402, arrivals 122/122. -/
theorem cell5_arrivals :
    iter 122 101488402 = 1 ∧ iter 122 913395617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101488402 ↔ P 913395617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 16274837. -/
theorem cell5_meet : iter 28 101488402 = iter 28 913395617 := by
  decide +kernel
/-- Cell 6 at j = 2753: u = 99 + 2753*128 = 352483, B = 203030290, arrivals 96/91. -/
theorem cell6_arrivals :
    iter 96 203030290 = 1 ∧ iter 91 1827272609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203030290 ↔ P 1827272609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 203030290 ≠ iter k 1827272609 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2753: u = 35 + 2753*256 = 704803, B = 405966610, arrivals 62/62. -/
theorem cell7_arrivals :
    iter 62 405966610 = 1 ∧ iter 62 3653699489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405966610 ↔ P 3653699489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 60963752. -/
theorem cell7_meet : iter 17 405966610 = iter 17 3653699489 := by
  decide +kernel
/-- Cell 8 at j = 2753: u = 419 + 2753*512 = 1409955, B = 812134162, arrivals 174/144. -/
theorem cell8_arrivals :
    iter 174 812134162 = 1 ∧ iter 144 7309207457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 812134162 ↔ P 7309207457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 173, value 2. -/
theorem cell8_meet : iter 173 812134162 = iter 173 7309207457 := by
  decide +kernel
/-- Cell 9 at j = 2753: u = 675 + 2753*1024 = 2819747, B = 1624174354, arrivals 126/126. -/
theorem cell9_arrivals :
    iter 126 1624174354 = 1 ∧ iter 126 14617569185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1624174354 ↔ P 14617569185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 95, value 9812. -/
theorem cell9_meet : iter 95 1624174354 = iter 95 14617569185 := by
  decide +kernel
/-- Cell 10 at j = 2753: u = 163 + 2753*2048 = 5638307, B = 3247664914, arrivals 127/127. -/
theorem cell10_arrivals :
    iter 127 3247664914 = 1 ∧ iter 127 29228984225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3247664914 ↔ P 29228984225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 103, value 692. -/
theorem cell10_meet : iter 103 3247664914 = iter 103 29228984225 := by
  decide +kernel
/-- Cell 11 at j = 2753: u = 1187 + 2753*4096 = 11277475, B = 6495825682, arrivals 288/158. -/
theorem cell11_arrivals :
    iter 288 6495825682 = 1 ∧ iter 158 58462431137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6495825682 ↔ P 58462431137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 287, value 2. -/
theorem cell11_meet : iter 287 6495825682 = iter 287 58462431137 := by
  decide +kernel
/-- Cell 12 at j = 2753: u = 7331 + 2753*8192 = 22559907, B = 12994506514, arrivals 148/216. -/
theorem cell12_arrivals :
    iter 148 12994506514 = 1 ∧ iter 216 116950558625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12994506514 ↔ P 116950558625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 215, value 2. -/
theorem cell12_meet : iter 215 12994506514 = iter 215 116950558625 := by
  decide +kernel
/-- Cell 13 at j = 2753: u = 3235 + 2753*16384 = 45108387, B = 25982430994, arrivals 271/182. -/
theorem cell13_arrivals :
    iter 271 25982430994 = 1 ∧ iter 182 233841878945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25982430994 ↔ P 233841878945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25982430994 ≠ iter k 233841878945 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2753: u = 11427 + 2753*32768 = 90221731, B = 51967717138, arrivals 180/180. -/
theorem cell14_arrivals :
    iter 180 51967717138 = 1 ∧ iter 180 467709454241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51967717138 ↔ P 467709454241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 87, value 2976473. -/
theorem cell14_meet : iter 87 51967717138 = iter 87 467709454241 := by
  decide +kernel
/-- Cell 16 at j = 2753: u = 27811 + 2753*131072 = 360869027, B = 207860559634, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 207860559634 = 1 ∧ iter 163 1870745036705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207860559634 ↔ P 1870745036705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 95, value 5168. -/
theorem cell16_meet : iter 95 207860559634 = iter 95 1870745036705 := by
  decide +kernel
/-- Cell 17 at j = 2753: u = 224419 + 2753*262144 = 721906851, B = 415818346258, arrivals 183/191. -/
theorem cell17_arrivals :
    iter 183 415818346258 = 1 ∧ iter 191 3742365116321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415818346258 ↔ P 3742365116321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 415818346258 = iter 190 3742365116321 := by
  decide +kernel
/-- Cell 18 at j = 2753: u = 93347 + 2753*524288 = 1443458211, B = 831431929618, arrivals 165/187. -/
theorem cell18_arrivals :
    iter 165 831431929618 = 1 ∧ iter 187 7482887366561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 831431929618 ↔ P 7482887366561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 186, value 2. -/
theorem cell18_meet : iter 186 831431929618 = iter 186 7482887366561 := by
  decide +kernel
/-- Cell 28 at j = 2753: u = 409824419 + 2753*452984832 = 1247477066915, B = 718546790543122, arrivals 205/140. -/
theorem cell28_arrivals :
    iter 205 718546790543122 = 1 ∧ iter 140 6466921114888097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 718546790543122 ↔ P 6466921114888097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 718546790543122 ≠ iter k 6466921114888097 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 2753: [6, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 203030290 ≠ iter k 1827272609 ∧
    iter k 25982430994 ≠ iter k 233841878945 ∧
    iter k 718546790543122 ≠ iter k 6466921114888097 :=
  ⟨cell6_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2753
