set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2907.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2907, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2907 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2907.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2907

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










/-- Cell 0 at j = 2907: u = 0 + 2907*2 = 5814, B = 3348946, arrivals 106/106. -/
theorem cell0_arrivals :
    iter 106 3348946 = 1 ∧ iter 106 30140513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3348946 ↔ P 30140513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 64, value 1010. -/
theorem cell0_meet : iter 64 3348946 = iter 64 30140513 := by
  decide +kernel
/-- Cell 1 at j = 2907: u = 1 + 2907*4 = 11629, B = 6698386, arrivals 107/107. -/
theorem cell1_arrivals :
    iter 107 6698386 = 1 ∧ iter 107 60285473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6698386 ↔ P 60285473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 179030. -/
theorem cell1_meet : iter 29 6698386 = iter 29 60285473 := by
  decide +kernel
/-- Cell 2 at j = 2907: u = 7 + 2907*8 = 23263, B = 13399570, arrivals 138/184. -/
theorem cell2_arrivals :
    iter 138 13399570 = 1 ∧ iter 184 120596129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13399570 ↔ P 120596129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 183, value 2. -/
theorem cell2_meet : iter 183 13399570 = iter 183 120596129 := by
  decide +kernel
/-- Cell 3 at j = 2907: u = 11 + 2907*16 = 46523, B = 26797330, arrivals 109/166. -/
theorem cell3_arrivals :
    iter 109 26797330 = 1 ∧ iter 166 241175969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26797330 ↔ P 241175969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26797330 ≠ iter k 241175969 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2907: u = 19 + 2907*32 = 93043, B = 53592850, arrivals 186/129. -/
theorem cell4_arrivals :
    iter 186 53592850 = 1 ∧ iter 129 482335649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53592850 ↔ P 482335649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53592850 ≠ iter k 482335649 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2907: u = 3 + 2907*64 = 186051, B = 107165458, arrivals 114/168. -/
theorem cell5_arrivals :
    iter 114 107165458 = 1 ∧ iter 168 964489121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107165458 ↔ P 964489121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 107165458 = iter 167 964489121 := by
  decide +kernel
/-- Cell 6 at j = 2907: u = 99 + 2907*128 = 372195, B = 214384402, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 214384402 = 1 ∧ iter 131 1929459617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214384402 ↔ P 1929459617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 87021875. -/
theorem cell6_meet : iter 33 214384402 = iter 33 1929459617 := by
  decide +kernel
/-- Cell 7 at j = 2907: u = 35 + 2907*256 = 744227, B = 428674834, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 428674834 = 1 ∧ iter 135 3858073505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428674834 ↔ P 3858073505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 104, value 11063. -/
theorem cell7_meet : iter 104 428674834 = iter 104 3858073505 := by
  decide +kernel
/-- Cell 8 at j = 2907: u = 419 + 2907*512 = 1488803, B = 857550610, arrivals 125/133. -/
theorem cell8_arrivals :
    iter 125 857550610 = 1 ∧ iter 133 7717955489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 857550610 ↔ P 7717955489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 132, value 2. -/
theorem cell8_meet : iter 132 857550610 = iter 132 7717955489 := by
  decide +kernel
/-- Cell 9 at j = 2907: u = 675 + 2907*1024 = 2977443, B = 1715007250, arrivals 172/88. -/
theorem cell9_arrivals :
    iter 172 1715007250 = 1 ∧ iter 88 15435065249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1715007250 ↔ P 15435065249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 171, value 2. -/
theorem cell9_meet : iter 171 1715007250 = iter 171 15435065249 := by
  decide +kernel
/-- Cell 10 at j = 2907: u = 163 + 2907*2048 = 5953699, B = 3429330706, arrivals 249/119. -/
theorem cell10_arrivals :
    iter 249 3429330706 = 1 ∧ iter 119 30863976353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3429330706 ↔ P 30863976353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 248, value 2. -/
theorem cell10_meet : iter 248 3429330706 = iter 248 30863976353 := by
  decide +kernel
/-- Cell 11 at j = 2907: u = 1187 + 2907*4096 = 11908259, B = 6859157266, arrivals 174/139. -/
theorem cell11_arrivals :
    iter 174 6859157266 = 1 ∧ iter 139 61732415393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6859157266 ↔ P 61732415393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6859157266 ≠ iter k 61732415393 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2907: u = 7331 + 2907*8192 = 23821475, B = 13721169682, arrivals 213/213. -/
theorem cell12_arrivals :
    iter 213 13721169682 = 1 ∧ iter 213 123490527137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13721169682 ↔ P 123490527137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 93, value 36839. -/
theorem cell12_meet : iter 93 13721169682 = iter 93 123490527137 := by
  decide +kernel
/-- Cell 13 at j = 2907: u = 3235 + 2907*16384 = 47631523, B = 27435757330, arrivals 141/317. -/
theorem cell13_arrivals :
    iter 141 27435757330 = 1 ∧ iter 317 246921815969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27435757330 ↔ P 246921815969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 316, value 2. -/
theorem cell13_meet : iter 316 27435757330 = iter 316 246921815969 := by
  decide +kernel
/-- Cell 14 at j = 2907: u = 11427 + 2907*32768 = 95268003, B = 54874369810, arrivals 280/196. -/
theorem cell14_arrivals :
    iter 280 54874369810 = 1 ∧ iter 196 493869328289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54874369810 ↔ P 493869328289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 279, value 2. -/
theorem cell14_meet : iter 279 54874369810 = iter 279 493869328289 := by
  decide +kernel
/-- Cell 16 at j = 2907: u = 27811 + 2907*131072 = 381054115, B = 219487170322, arrivals 144/144. -/
theorem cell16_arrivals :
    iter 144 219487170322 = 1 ∧ iter 144 1975384532897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219487170322 ↔ P 1975384532897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 434534555. -/
theorem cell16_meet : iter 28 219487170322 = iter 28 1975384532897 := by
  decide +kernel
/-- Cell 17 at j = 2907: u = 224419 + 2907*262144 = 762277027, B = 439071567634, arrivals 180/180. -/
theorem cell17_arrivals :
    iter 180 439071567634 = 1 ∧ iter 180 3951644108705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439071567634 ↔ P 3951644108705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 162, value 101. -/
theorem cell17_meet : iter 162 439071567634 = iter 162 3951644108705 := by
  decide +kernel
/-- Cell 18 at j = 2907: u = 93347 + 2907*524288 = 1524198563, B = 877938372370, arrivals 219/330. -/
theorem cell18_arrivals :
    iter 219 877938372370 = 1 ∧ iter 330 7901445351329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 877938372370 ↔ P 7901445351329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 877938372370 ≠ iter k 7901445351329 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2907: u = 409824419 + 2907*452984832 = 1317236731043, B = 758728357080850, arrivals 373/373. -/
theorem cell28_arrivals :
    iter 373 758728357080850 = 1 ∧ iter 373 6828555213727649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 758728357080850 ↔ P 6828555213727649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 265, value 19487. -/
theorem cell28_meet : iter 265 758728357080850 = iter 265 6828555213727649 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2907: [3, 4, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 26797330 ≠ iter k 241175969 ∧
    iter k 53592850 ≠ iter k 482335649 ∧
    iter k 6859157266 ≠ iter k 61732415393 ∧
    iter k 877938372370 ≠ iter k 7901445351329 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2907
