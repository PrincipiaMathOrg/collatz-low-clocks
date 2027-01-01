set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4124.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4124, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4124 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4124.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4124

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










/-- Cell 0 at j = 4124: u = 0 + 4124*2 = 8248, B = 4750930, arrivals 84/84. -/
theorem cell0_arrivals :
    iter 84 4750930 = 1 ∧ iter 84 42758369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4750930 ↔ P 42758369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 62, value 1910. -/
theorem cell0_meet : iter 62 4750930 = iter 62 42758369 := by
  decide +kernel
/-- Cell 1 at j = 4124: u = 1 + 4124*4 = 16497, B = 9502354, arrivals 101/101. -/
theorem cell1_arrivals :
    iter 101 9502354 = 1 ∧ iter 101 85521185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9502354 ↔ P 85521185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 72, value 911. -/
theorem cell1_meet : iter 72 9502354 = iter 72 85521185 := by
  decide +kernel
/-- Cell 2 at j = 4124: u = 7 + 4124*8 = 32999, B = 19007506, arrivals 102/156. -/
theorem cell2_arrivals :
    iter 102 19007506 = 1 ∧ iter 156 171067553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19007506 ↔ P 171067553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 155, value 2. -/
theorem cell2_meet : iter 155 19007506 = iter 155 171067553 := by
  decide +kernel
/-- Cell 3 at j = 4124: u = 11 + 4124*16 = 65995, B = 38013202, arrivals 73/119. -/
theorem cell3_arrivals :
    iter 73 38013202 = 1 ∧ iter 119 342118817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38013202 ↔ P 342118817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 118, value 2. -/
theorem cell3_meet : iter 118 38013202 = iter 118 342118817 := by
  decide +kernel
/-- Cell 4 at j = 4124: u = 19 + 4124*32 = 131987, B = 76024594, arrivals 74/120. -/
theorem cell4_arrivals :
    iter 74 76024594 = 1 ∧ iter 120 684221345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76024594 ↔ P 684221345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 119, value 2. -/
theorem cell4_meet : iter 119 76024594 = iter 119 684221345 := by
  decide +kernel
/-- Cell 5 at j = 4124: u = 3 + 4124*64 = 263939, B = 152028946, arrivals 178/89. -/
theorem cell5_arrivals :
    iter 178 152028946 = 1 ∧ iter 89 1368260513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152028946 ↔ P 1368260513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 152028946 ≠ iter k 1368260513 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4124: u = 99 + 4124*128 = 527971, B = 304111378, arrivals 160/179. -/
theorem cell6_arrivals :
    iter 160 304111378 = 1 ∧ iter 179 2737002401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304111378 ↔ P 2737002401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 304111378 ≠ iter k 2737002401 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4124: u = 35 + 4124*256 = 1055779, B = 608128786, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 608128786 = 1 ∧ iter 91 5473159073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608128786 ↔ P 5473159073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 60881546. -/
theorem cell7_meet : iter 16 608128786 = iter 16 5473159073 := by
  decide +kernel
/-- Cell 8 at j = 4124: u = 419 + 4124*512 = 2111907, B = 1216458514, arrivals 97/108. -/
theorem cell8_arrivals :
    iter 97 1216458514 = 1 ∧ iter 108 10948126625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1216458514 ↔ P 10948126625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1216458514 ≠ iter k 10948126625 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4124: u = 675 + 4124*1024 = 4223651, B = 2432823058, arrivals 220/163. -/
theorem cell9_arrivals :
    iter 220 2432823058 = 1 ∧ iter 163 21895407521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2432823058 ↔ P 21895407521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2432823058 ≠ iter k 21895407521 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4124: u = 163 + 4124*2048 = 8446115, B = 4864962322, arrivals 99/183. -/
theorem cell10_arrivals :
    iter 99 4864962322 = 1 ∧ iter 183 43784660897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4864962322 ↔ P 43784660897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 4864962322 = iter 182 43784660897 := by
  decide +kernel
/-- Cell 11 at j = 4124: u = 1187 + 4124*4096 = 16893091, B = 9730420498, arrivals 127/111. -/
theorem cell11_arrivals :
    iter 127 9730420498 = 1 ∧ iter 111 87573784481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9730420498 ↔ P 87573784481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 126, value 2. -/
theorem cell11_meet : iter 126 9730420498 = iter 126 87573784481 := by
  decide +kernel
/-- Cell 12 at j = 4124: u = 7331 + 4124*8192 = 33791139, B = 19463696146, arrivals 96/269. -/
theorem cell12_arrivals :
    iter 96 19463696146 = 1 ∧ iter 269 175173265313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19463696146 ↔ P 175173265313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19463696146 ≠ iter k 175173265313 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4124: u = 3235 + 4124*16384 = 67570851, B = 38920810258, arrivals 197/205. -/
theorem cell13_arrivals :
    iter 197 38920810258 = 1 ∧ iter 205 350287292321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38920810258 ↔ P 350287292321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 38920810258 = iter 204 350287292321 := by
  decide +kernel
/-- Cell 14 at j = 4124: u = 11427 + 4124*32768 = 135146659, B = 77844475666, arrivals 214/187. -/
theorem cell14_arrivals :
    iter 214 77844475666 = 1 ∧ iter 187 700600280993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77844475666 ↔ P 700600280993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77844475666 ≠ iter k 700600280993 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4124: u = 27811 + 4124*131072 = 540568739, B = 311367593746, arrivals 132/132. -/
theorem cell16_arrivals :
    iter 132 311367593746 = 1 ∧ iter 132 2802308343713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311367593746 ↔ P 2802308343713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 520118588. -/
theorem cell16_meet : iter 33 311367593746 = iter 33 2802308343713 := by
  decide +kernel
/-- Cell 17 at j = 4124: u = 224419 + 4124*262144 = 1081306275, B = 622832414482, arrivals 190/274. -/
theorem cell17_arrivals :
    iter 190 622832414482 = 1 ∧ iter 274 5605491730337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622832414482 ↔ P 5605491730337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 273, value 2. -/
theorem cell17_meet : iter 273 622832414482 = iter 273 5605491730337 := by
  decide +kernel
/-- Cell 18 at j = 4124: u = 93347 + 4124*524288 = 2162257059, B = 1245460066066, arrivals 275/275. -/
theorem cell18_arrivals :
    iter 275 1245460066066 = 1 ∧ iter 275 11209140594593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1245460066066 ↔ P 11209140594593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 62, value 55604216. -/
theorem cell18_meet : iter 62 1245460066066 = iter 62 11209140594593 := by
  decide +kernel
/-- Cell 28 at j = 4124: u = 409824419 + 4124*452984832 = 1868519271587, B = 1076267100434194, arrivals 280/280. -/
theorem cell28_arrivals :
    iter 280 1076267100434194 = 1 ∧ iter 280 9686403903907745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1076267100434194 ↔ P 9686403903907745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 203, value 389. -/
theorem cell28_meet : iter 203 1076267100434194 = iter 203 9686403903907745 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4124: [5, 6, 8, 9, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 152028946 ≠ iter k 1368260513 ∧
    iter k 304111378 ≠ iter k 2737002401 ∧
    iter k 1216458514 ≠ iter k 10948126625 ∧
    iter k 2432823058 ≠ iter k 21895407521 ∧
    iter k 19463696146 ≠ iter k 175173265313 ∧
    iter k 77844475666 ≠ iter k 700600280993 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ4124
