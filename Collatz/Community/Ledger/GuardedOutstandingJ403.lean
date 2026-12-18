set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 403.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 403, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 403 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 403.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ403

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










/-- Cell 0 at j = 403: u = 0 + 403*2 = 806, B = 464338, arrivals 92/149. -/
theorem cell0_arrivals :
    iter 92 464338 = 1 ∧ iter 149 4179041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464338 ↔ P 4179041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 464338 ≠ iter k 4179041 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 403: u = 1 + 403*4 = 1613, B = 929170, arrivals 93/104. -/
theorem cell1_arrivals :
    iter 93 929170 = 1 ∧ iter 104 8362529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 929170 ↔ P 8362529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 929170 ≠ iter k 8362529 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 403: u = 7 + 403*8 = 3231, B = 1861138, arrivals 94/159. -/
theorem cell2_arrivals :
    iter 94 1861138 = 1 ∧ iter 159 16750241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1861138 ↔ P 16750241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1861138 ≠ iter k 16750241 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 403: u = 11 + 403*16 = 6459, B = 3720466, arrivals 98/98. -/
theorem cell3_arrivals :
    iter 98 3720466 = 1 ∧ iter 98 33484193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3720466 ↔ P 33484193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 73, value 4790. -/
theorem cell3_meet : iter 73 3720466 = iter 73 33484193 := by
  decide +kernel
/-- Cell 4 at j = 403: u = 19 + 403*32 = 12915, B = 7439122, arrivals 123/153. -/
theorem cell4_arrivals :
    iter 123 7439122 = 1 ∧ iter 153 66952097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7439122 ↔ P 66952097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 7439122 = iter 152 66952097 := by
  decide +kernel
/-- Cell 5 at j = 403: u = 3 + 403*64 = 25795, B = 14858002, arrivals 97/97. -/
theorem cell5_arrivals :
    iter 97 14858002 = 1 ∧ iter 97 133722017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14858002 ↔ P 133722017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 62, value 1991. -/
theorem cell5_meet : iter 62 14858002 = iter 62 133722017 := by
  decide +kernel
/-- Cell 6 at j = 403: u = 99 + 403*128 = 51683, B = 29769490, arrivals 125/136. -/
theorem cell6_arrivals :
    iter 125 29769490 = 1 ∧ iter 136 267925409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29769490 ↔ P 267925409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 29769490 ≠ iter k 267925409 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 403: u = 35 + 403*256 = 103203, B = 59445010, arrivals 183/183. -/
theorem cell7_arrivals :
    iter 183 59445010 = 1 ∧ iter 183 535005089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59445010 ↔ P 535005089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 20085347. -/
theorem cell7_meet : iter 19 59445010 = iter 19 535005089 := by
  decide +kernel
/-- Cell 8 at j = 403: u = 419 + 403*512 = 206755, B = 119090962, arrivals 100/157. -/
theorem cell8_arrivals :
    iter 100 119090962 = 1 ∧ iter 157 1071818657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119090962 ↔ P 1071818657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 119090962 ≠ iter k 1071818657 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 403: u = 675 + 403*1024 = 413347, B = 238087954, arrivals 82/177. -/
theorem cell9_arrivals :
    iter 82 238087954 = 1 ∧ iter 177 2142791585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238087954 ↔ P 2142791585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 238087954 ≠ iter k 2142791585 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 403: u = 163 + 403*2048 = 825507, B = 475492114, arrivals 205/205. -/
theorem cell10_arrivals :
    iter 205 475492114 = 1 ∧ iter 205 4279429025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475492114 ↔ P 4279429025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 82, value 96833. -/
theorem cell10_meet : iter 82 475492114 = iter 82 4279429025 := by
  decide +kernel
/-- Cell 11 at j = 403: u = 1187 + 403*4096 = 1651875, B = 951480082, arrivals 160/130. -/
theorem cell11_arrivals :
    iter 160 951480082 = 1 ∧ iter 130 8563320737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 951480082 ↔ P 8563320737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 951480082 = iter 159 8563320737 := by
  decide +kernel
/-- Cell 12 at j = 403: u = 7331 + 403*8192 = 3308707, B = 1905815314, arrivals 85/207. -/
theorem cell12_arrivals :
    iter 85 1905815314 = 1 ∧ iter 207 17152337825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1905815314 ↔ P 17152337825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 206, value 2. -/
theorem cell12_meet : iter 206 1905815314 = iter 206 17152337825 := by
  decide +kernel
/-- Cell 13 at j = 403: u = 3235 + 403*16384 = 6605987, B = 3805048594, arrivals 227/154. -/
theorem cell13_arrivals :
    iter 227 3805048594 = 1 ∧ iter 154 34245437345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3805048594 ↔ P 34245437345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3805048594 ≠ iter k 34245437345 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 403: u = 11427 + 403*32768 = 13216931, B = 7612952338, arrivals 133/136. -/
theorem cell14_arrivals :
    iter 133 7612952338 = 1 ∧ iter 136 68516571041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7612952338 ↔ P 68516571041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 7612952338 ≠ iter k 68516571041 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 403: u = 27811 + 403*131072 = 52849827, B = 30441500434, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 30441500434 = 1 ∧ iter 138 273973503905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30441500434 ↔ P 273973503905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 72, value 107507. -/
theorem cell16_meet : iter 72 30441500434 = iter 72 273973503905 := by
  decide +kernel
/-- Cell 17 at j = 403: u = 224419 + 403*262144 = 105868451, B = 60980227858, arrivals 109/158. -/
theorem cell17_arrivals :
    iter 109 60980227858 = 1 ∧ iter 158 548822050721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60980227858 ↔ P 548822050721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 60980227858 ≠ iter k 548822050721 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 403: u = 93347 + 403*524288 = 211381411, B = 121755692818, arrivals 124/221. -/
theorem cell18_arrivals :
    iter 124 121755692818 = 1 ∧ iter 221 1095801235361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121755692818 ↔ P 1095801235361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 121755692818 ≠ iter k 1095801235361 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 403: u = 409824419 + 403*452984832 = 182962711715, B = 105386521947922, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 105386521947922 = 1 ∧ iter 191 948478697531297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105386521947922 ↔ P 948478697531297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 82, value 88319045. -/
theorem cell28_meet : iter 82 105386521947922 = iter 82 948478697531297 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 403: [0, 1, 2, 6, 8, 9, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 464338 ≠ iter k 4179041 ∧
    iter k 929170 ≠ iter k 8362529 ∧
    iter k 1861138 ≠ iter k 16750241 ∧
    iter k 29769490 ≠ iter k 267925409 ∧
    iter k 119090962 ≠ iter k 1071818657 ∧
    iter k 238087954 ≠ iter k 2142791585 ∧
    iter k 3805048594 ≠ iter k 34245437345 ∧
    iter k 7612952338 ≠ iter k 68516571041 ∧
    iter k 60980227858 ≠ iter k 548822050721 ∧
    iter k 121755692818 ≠ iter k 1095801235361 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ403
