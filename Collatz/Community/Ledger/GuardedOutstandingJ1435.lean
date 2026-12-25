set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1435.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1435, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1435 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1435.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1435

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










/-- Cell 0 at j = 1435: u = 0 + 1435*2 = 2870, B = 1653202, arrivals 97/154. -/
theorem cell0_arrivals :
    iter 97 1653202 = 1 ∧ iter 154 14878817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1653202 ↔ P 14878817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1653202 ≠ iter k 14878817 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1435: u = 1 + 1435*4 = 5741, B = 3306898, arrivals 90/136. -/
theorem cell1_arrivals :
    iter 90 3306898 = 1 ∧ iter 136 29762081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3306898 ↔ P 29762081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 3306898 = iter 135 29762081 := by
  decide +kernel
/-- Cell 2 at j = 1435: u = 7 + 1435*8 = 11487, B = 6616594, arrivals 99/99. -/
theorem cell2_arrivals :
    iter 99 6616594 = 1 ∧ iter 99 59549345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6616594 ↔ P 59549345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 41, value 31475. -/
theorem cell2_meet : iter 41 6616594 = iter 41 59549345 := by
  decide +kernel
/-- Cell 3 at j = 1435: u = 11 + 1435*16 = 22971, B = 13231378, arrivals 130/157. -/
theorem cell3_arrivals :
    iter 130 13231378 = 1 ∧ iter 157 119082401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13231378 ↔ P 119082401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13231378 ≠ iter k 119082401 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1435: u = 19 + 1435*32 = 45939, B = 26460946, arrivals 101/101. -/
theorem cell4_arrivals :
    iter 101 26460946 = 1 ∧ iter 101 238148513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26460946 ↔ P 238148513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 47, value 53102. -/
theorem cell4_meet : iter 47 26460946 = iter 47 238148513 := by
  decide +kernel
/-- Cell 5 at j = 1435: u = 3 + 1435*64 = 91843, B = 52901650, arrivals 178/178. -/
theorem cell5_arrivals :
    iter 178 52901650 = 1 ∧ iter 178 476114849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52901650 ↔ P 476114849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 115, value 1460. -/
theorem cell5_meet : iter 115 52901650 = iter 115 476114849 := by
  decide +kernel
/-- Cell 6 at j = 1435: u = 99 + 1435*128 = 183779, B = 105856786, arrivals 130/130. -/
theorem cell6_arrivals :
    iter 130 105856786 = 1 ∧ iter 130 952711073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105856786 ↔ P 952711073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 39, value 489442322. -/
theorem cell6_meet : iter 39 105856786 = iter 39 952711073 := by
  decide +kernel
/-- Cell 7 at j = 1435: u = 35 + 1435*256 = 367395, B = 211619602, arrivals 207/207. -/
theorem cell7_arrivals :
    iter 207 211619602 = 1 ∧ iter 207 1904576417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211619602 ↔ P 1904576417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 542970317. -/
theorem cell7_meet : iter 24 211619602 = iter 24 1904576417 := by
  decide +kernel
/-- Cell 8 at j = 1435: u = 419 + 1435*512 = 735139, B = 423440146, arrivals 116/105. -/
theorem cell8_arrivals :
    iter 116 423440146 = 1 ∧ iter 105 3810961313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423440146 ↔ P 3810961313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 423440146 ≠ iter k 3810961313 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1435: u = 675 + 1435*1024 = 1470115, B = 846786322, arrivals 87/171. -/
theorem cell9_arrivals :
    iter 87 846786322 = 1 ∧ iter 171 7621076897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 846786322 ↔ P 7621076897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 170, value 2. -/
theorem cell9_meet : iter 170 846786322 = iter 170 7621076897 := by
  decide +kernel
/-- Cell 10 at j = 1435: u = 163 + 1435*2048 = 2939043, B = 1692888850, arrivals 107/210. -/
theorem cell10_arrivals :
    iter 107 1692888850 = 1 ∧ iter 210 15235999649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1692888850 ↔ P 15235999649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1692888850 ≠ iter k 15235999649 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1435: u = 1187 + 1435*4096 = 5878947, B = 3386273554, arrivals 268/211. -/
theorem cell11_arrivals :
    iter 268 3386273554 = 1 ∧ iter 211 30476461985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3386273554 ↔ P 30476461985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3386273554 ≠ iter k 30476461985 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1435: u = 7331 + 1435*8192 = 11762851, B = 6775402258, arrivals 166/109. -/
theorem cell12_arrivals :
    iter 166 6775402258 = 1 ∧ iter 109 60978620321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6775402258 ↔ P 60978620321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6775402258 ≠ iter k 60978620321 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1435: u = 3235 + 1435*16384 = 23514275, B = 13544222482, arrivals 167/167. -/
theorem cell13_arrivals :
    iter 167 13544222482 = 1 ∧ iter 167 121898002337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13544222482 ↔ P 121898002337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 58, value 3225008. -/
theorem cell13_meet : iter 58 13544222482 = iter 58 121898002337 := by
  decide +kernel
/-- Cell 14 at j = 1435: u = 11427 + 1435*32768 = 47033507, B = 27091300114, arrivals 122/274. -/
theorem cell14_arrivals :
    iter 122 27091300114 = 1 ∧ iter 274 243821701025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27091300114 ↔ P 243821701025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 273, value 2. -/
theorem cell14_meet : iter 273 27091300114 = iter 273 243821701025 := by
  decide +kernel
/-- Cell 16 at j = 1435: u = 27811 + 1435*131072 = 188116131, B = 108354891538, arrivals 113/113. -/
theorem cell16_arrivals :
    iter 113 108354891538 = 1 ∧ iter 113 975194023841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108354891538 ↔ P 975194023841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 214517981. -/
theorem cell16_meet : iter 28 108354891538 = iter 28 975194023841 := by
  decide +kernel
/-- Cell 17 at j = 1435: u = 224419 + 1435*262144 = 376401059, B = 216807010066, arrivals 190/163. -/
theorem cell17_arrivals :
    iter 190 216807010066 = 1 ∧ iter 163 1951263090593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216807010066 ↔ P 1951263090593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 216807010066 ≠ iter k 1951263090593 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1435: u = 93347 + 1435*524288 = 752446627, B = 433409257234, arrivals 115/191. -/
theorem cell18_arrivals :
    iter 115 433409257234 = 1 ∧ iter 191 3900683315105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433409257234 ↔ P 3900683315105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 433409257234 = iter 190 3900683315105 := by
  decide +kernel
/-- Cell 28 at j = 1435: u = 409824419 + 1435*452984832 = 650443058339, B = 374655201603346, arrivals 231/307. -/
theorem cell28_arrivals :
    iter 231 374655201603346 = 1 ∧ iter 307 3371896814430113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374655201603346 ↔ P 3371896814430113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 306, value 2. -/
theorem cell28_meet : iter 306 374655201603346 = iter 306 3371896814430113 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1435: [0, 3, 8, 10, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1653202 ≠ iter k 14878817 ∧
    iter k 13231378 ≠ iter k 119082401 ∧
    iter k 423440146 ≠ iter k 3810961313 ∧
    iter k 1692888850 ≠ iter k 15235999649 ∧
    iter k 3386273554 ≠ iter k 30476461985 ∧
    iter k 6775402258 ≠ iter k 60978620321 ∧
    iter k 216807010066 ≠ iter k 1951263090593 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1435
