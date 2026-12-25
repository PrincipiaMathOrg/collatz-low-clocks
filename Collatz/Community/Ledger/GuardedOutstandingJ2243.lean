set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2243.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2243, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2243 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2243.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2243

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










/-- Cell 0 at j = 2243: u = 0 + 2243*2 = 4486, B = 2584018, arrivals 115/69. -/
theorem cell0_arrivals :
    iter 115 2584018 = 1 ∧ iter 69 23256161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2584018 ↔ P 23256161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 114, value 2. -/
theorem cell0_meet : iter 114 2584018 = iter 114 23256161 := by
  decide +kernel
/-- Cell 1 at j = 2243: u = 1 + 2243*4 = 8973, B = 5168530, arrivals 143/116. -/
theorem cell1_arrivals :
    iter 143 5168530 = 1 ∧ iter 116 46516769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5168530 ↔ P 46516769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5168530 ≠ iter k 46516769 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2243: u = 7 + 2243*8 = 17951, B = 10339858, arrivals 106/106. -/
theorem cell2_arrivals :
    iter 106 10339858 = 1 ∧ iter 106 93058721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10339858 ↔ P 93058721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 79, value 209. -/
theorem cell2_meet : iter 79 10339858 = iter 79 93058721 := by
  decide +kernel
/-- Cell 3 at j = 2243: u = 11 + 2243*16 = 35899, B = 20677906, arrivals 183/156. -/
theorem cell3_arrivals :
    iter 183 20677906 = 1 ∧ iter 156 186101153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20677906 ↔ P 186101153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20677906 ≠ iter k 186101153 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2243: u = 19 + 2243*32 = 71795, B = 41354002, arrivals 108/184. -/
theorem cell4_arrivals :
    iter 108 41354002 = 1 ∧ iter 184 372186017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41354002 ↔ P 372186017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 183, value 2. -/
theorem cell4_meet : iter 183 41354002 = iter 183 372186017 := by
  decide +kernel
/-- Cell 5 at j = 2243: u = 3 + 2243*64 = 143555, B = 82687762, arrivals 128/185. -/
theorem cell5_arrivals :
    iter 128 82687762 = 1 ∧ iter 185 744189857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82687762 ↔ P 744189857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 82687762 ≠ iter k 744189857 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2243: u = 99 + 2243*128 = 287203, B = 165429010, arrivals 186/83. -/
theorem cell6_arrivals :
    iter 186 165429010 = 1 ∧ iter 83 1488861089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165429010 ↔ P 1488861089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 165429010 ≠ iter k 1488861089 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2243: u = 35 + 2243*256 = 574243, B = 330764050, arrivals 187/195. -/
theorem cell7_arrivals :
    iter 187 330764050 = 1 ∧ iter 195 2976876449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330764050 ↔ P 2976876449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 194, value 2. -/
theorem cell7_meet : iter 194 330764050 = iter 194 2976876449 := by
  decide +kernel
/-- Cell 8 at j = 2243: u = 419 + 2243*512 = 1148835, B = 661729042, arrivals 131/188. -/
theorem cell8_arrivals :
    iter 131 661729042 = 1 ∧ iter 188 5955561377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 661729042 ↔ P 5955561377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 661729042 ≠ iter k 5955561377 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2243: u = 675 + 2243*1024 = 2297507, B = 1323364114, arrivals 151/151. -/
theorem cell9_arrivals :
    iter 151 1323364114 = 1 ∧ iter 151 11910277025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1323364114 ↔ P 11910277025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 145, value 20. -/
theorem cell9_meet : iter 145 1323364114 = iter 145 11910277025 := by
  decide +kernel
/-- Cell 10 at j = 2243: u = 163 + 2243*2048 = 4593827, B = 2646044434, arrivals 190/133. -/
theorem cell10_arrivals :
    iter 190 2646044434 = 1 ∧ iter 133 23814399905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2646044434 ↔ P 23814399905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2646044434 ≠ iter k 23814399905 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2243: u = 1187 + 2243*4096 = 9188515, B = 5292584722, arrivals 199/199. -/
theorem cell11_arrivals :
    iter 199 5292584722 = 1 ∧ iter 199 47633262497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5292584722 ↔ P 47633262497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 50351726. -/
theorem cell11_meet : iter 40 5292584722 = iter 40 47633262497 := by
  decide +kernel
/-- Cell 12 at j = 2243: u = 7331 + 2243*8192 = 18381987, B = 10588024594, arrivals 135/276. -/
theorem cell12_arrivals :
    iter 135 10588024594 = 1 ∧ iter 276 95292221345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10588024594 ↔ P 95292221345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10588024594 ≠ iter k 95292221345 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2243: u = 3235 + 2243*16384 = 36752547, B = 21169467154, arrivals 215/215. -/
theorem cell13_arrivals :
    iter 215 21169467154 = 1 ∧ iter 215 190525204385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21169467154 ↔ P 190525204385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 18731. -/
theorem cell13_meet : iter 158 21169467154 = iter 158 190525204385 := by
  decide +kernel
/-- Cell 14 at j = 2243: u = 11427 + 2243*32768 = 73510051, B = 42341789458, arrivals 118/137. -/
theorem cell14_arrivals :
    iter 118 42341789458 = 1 ∧ iter 137 381076105121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42341789458 ↔ P 381076105121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42341789458 ≠ iter k 381076105121 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2243: u = 27811 + 2243*131072 = 294022307, B = 169356848914, arrivals 166/242. -/
theorem cell16_arrivals :
    iter 166 169356848914 = 1 ∧ iter 242 1524211640225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169356848914 ↔ P 1524211640225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 241, value 2. -/
theorem cell16_meet : iter 241 169356848914 = iter 241 1524211640225 := by
  decide +kernel
/-- Cell 17 at j = 2243: u = 224419 + 2243*262144 = 588213411, B = 338810924818, arrivals 121/178. -/
theorem cell17_arrivals :
    iter 121 338810924818 = 1 ∧ iter 178 3049298323361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338810924818 ↔ P 3049298323361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 338810924818 ≠ iter k 3049298323361 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2243: u = 93347 + 2243*524288 = 1176071331, B = 677417086738, arrivals 95/282. -/
theorem cell18_arrivals :
    iter 95 677417086738 = 1 ∧ iter 282 6096753780641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 677417086738 ↔ P 6096753780641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 677417086738 ≠ iter k 6096753780641 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2243: u = 409824419 + 2243*452984832 = 1016454802595, B = 585477966294802, arrivals 173/295. -/
theorem cell28_arrivals :
    iter 173 585477966294802 = 1 ∧ iter 295 5269301696653217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585477966294802 ↔ P 5269301696653217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 294, value 2. -/
theorem cell28_meet : iter 294 585477966294802 = iter 294 5269301696653217 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2243: [1, 3, 5, 6, 8, 10, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5168530 ≠ iter k 46516769 ∧
    iter k 20677906 ≠ iter k 186101153 ∧
    iter k 82687762 ≠ iter k 744189857 ∧
    iter k 165429010 ≠ iter k 1488861089 ∧
    iter k 661729042 ≠ iter k 5955561377 ∧
    iter k 2646044434 ≠ iter k 23814399905 ∧
    iter k 10588024594 ≠ iter k 95292221345 ∧
    iter k 42341789458 ≠ iter k 381076105121 ∧
    iter k 338810924818 ≠ iter k 3049298323361 ∧
    iter k 677417086738 ≠ iter k 6096753780641 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2243
