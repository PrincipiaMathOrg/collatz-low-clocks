set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3629.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3629, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3629 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3629.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3629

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










/-- Cell 0 at j = 3629: u = 0 + 3629*2 = 7258, B = 4180690, arrivals 119/119. -/
theorem cell0_arrivals :
    iter 119 4180690 = 1 ∧ iter 119 37626209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4180690 ↔ P 37626209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 53, value 10619. -/
theorem cell0_meet : iter 53 4180690 = iter 53 37626209 := by
  decide +kernel
/-- Cell 1 at j = 3629: u = 1 + 3629*4 = 14517, B = 8361874, arrivals 177/196. -/
theorem cell1_arrivals :
    iter 177 8361874 = 1 ∧ iter 196 75256865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8361874 ↔ P 75256865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8361874 ≠ iter k 75256865 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3629: u = 7 + 3629*8 = 29039, B = 16726546, arrivals 105/94. -/
theorem cell2_arrivals :
    iter 105 16726546 = 1 ∧ iter 94 150538913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16726546 ↔ P 150538913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16726546 ≠ iter k 150538913 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3629: u = 11 + 3629*16 = 58075, B = 33451282, arrivals 95/95. -/
theorem cell3_arrivals :
    iter 95 33451282 = 1 ∧ iter 95 301061537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33451282 ↔ P 301061537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 80, value 38. -/
theorem cell3_meet : iter 80 33451282 = iter 80 301061537 := by
  decide +kernel
/-- Cell 4 at j = 3629: u = 19 + 3629*32 = 116147, B = 66900754, arrivals 153/180. -/
theorem cell4_arrivals :
    iter 153 66900754 = 1 ∧ iter 180 602106785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66900754 ↔ P 602106785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 66900754 ≠ iter k 602106785 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3629: u = 3 + 3629*64 = 232259, B = 133781266, arrivals 124/154. -/
theorem cell5_arrivals :
    iter 124 133781266 = 1 ∧ iter 154 1204031393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133781266 ↔ P 1204031393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 133781266 = iter 153 1204031393 := by
  decide +kernel
/-- Cell 6 at j = 3629: u = 99 + 3629*128 = 464611, B = 267616018, arrivals 98/98. -/
theorem cell6_arrivals :
    iter 98 267616018 = 1 ∧ iter 98 2408544161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267616018 ↔ P 2408544161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 27157349. -/
theorem cell6_meet : iter 35 267616018 = iter 35 2408544161 := by
  decide +kernel
/-- Cell 7 at j = 3629: u = 35 + 3629*256 = 929059, B = 535138066, arrivals 148/126. -/
theorem cell7_arrivals :
    iter 148 535138066 = 1 ∧ iter 126 4816242593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535138066 ↔ P 4816242593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 147, value 2. -/
theorem cell7_meet : iter 147 535138066 = iter 147 4816242593 := by
  decide +kernel
/-- Cell 8 at j = 3629: u = 419 + 3629*512 = 1858467, B = 1070477074, arrivals 100/146. -/
theorem cell8_arrivals :
    iter 100 1070477074 = 1 ∧ iter 146 9634293665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1070477074 ↔ P 9634293665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 145, value 2. -/
theorem cell8_meet : iter 145 1070477074 = iter 145 9634293665 := by
  decide +kernel
/-- Cell 9 at j = 3629: u = 675 + 3629*1024 = 3716771, B = 2140860178, arrivals 101/101. -/
theorem cell9_arrivals :
    iter 101 2140860178 = 1 ∧ iter 101 19267741601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2140860178 ↔ P 19267741601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 5364245. -/
theorem cell9_meet : iter 34 2140860178 = iter 34 19267741601 := by
  decide +kernel
/-- Cell 10 at j = 3629: u = 163 + 3629*2048 = 7432355, B = 4281036562, arrivals 132/213. -/
theorem cell10_arrivals :
    iter 132 4281036562 = 1 ∧ iter 213 38529329057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4281036562 ↔ P 38529329057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4281036562 ≠ iter k 38529329057 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3629: u = 1187 + 3629*4096 = 14865571, B = 8562568978, arrivals 206/225. -/
theorem cell11_arrivals :
    iter 206 8562568978 = 1 ∧ iter 225 77063120801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8562568978 ↔ P 77063120801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8562568978 ≠ iter k 77063120801 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3629: u = 7331 + 3629*8192 = 29736099, B = 17127993106, arrivals 104/188. -/
theorem cell12_arrivals :
    iter 104 17127993106 = 1 ∧ iter 188 154151937953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17127993106 ↔ P 154151937953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 17127993106 = iter 187 154151937953 := by
  decide +kernel
/-- Cell 13 at j = 3629: u = 3235 + 3629*16384 = 59460771, B = 34249404178, arrivals 189/292. -/
theorem cell13_arrivals :
    iter 189 34249404178 = 1 ∧ iter 292 308244637601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34249404178 ↔ P 308244637601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34249404178 ≠ iter k 308244637601 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3629: u = 11427 + 3629*32768 = 118926499, B = 68501663506, arrivals 155/331. -/
theorem cell14_arrivals :
    iter 155 68501663506 = 1 ∧ iter 331 616514971553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68501663506 ↔ P 616514971553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 330, value 2. -/
theorem cell14_meet : iter 330 68501663506 = iter 330 616514971553 := by
  decide +kernel
/-- Cell 16 at j = 3629: u = 27811 + 3629*131072 = 475688099, B = 273996345106, arrivals 122/211. -/
theorem cell16_arrivals :
    iter 122 273996345106 = 1 ∧ iter 211 2465967105953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273996345106 ↔ P 2465967105953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 273996345106 ≠ iter k 2465967105953 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3629: u = 224419 + 3629*262144 = 951544995, B = 548089917202, arrivals 307/109. -/
theorem cell17_arrivals :
    iter 307 548089917202 = 1 ∧ iter 109 4932809254817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548089917202 ↔ P 4932809254817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 306, value 2. -/
theorem cell17_meet : iter 306 548089917202 = iter 306 4932809254817 := by
  decide +kernel
/-- Cell 18 at j = 3629: u = 93347 + 3629*524288 = 1902734499, B = 1095975071506, arrivals 124/140. -/
theorem cell18_arrivals :
    iter 124 1095975071506 = 1 ∧ iter 140 9863775643553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1095975071506 ↔ P 9863775643553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 139, value 2. -/
theorem cell18_meet : iter 139 1095975071506 = iter 139 9863775643553 := by
  decide +kernel
/-- Cell 28 at j = 3629: u = 409824419 + 3629*452984832 = 1644291779747, B = 947112065134354, arrivals 199/302. -/
theorem cell28_arrivals :
    iter 199 947112065134354 = 1 ∧ iter 302 8524008586209185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 947112065134354 ↔ P 8524008586209185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 947112065134354 ≠ iter k 8524008586209185 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3629: [1, 2, 4, 10, 11, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8361874 ≠ iter k 75256865 ∧
    iter k 16726546 ≠ iter k 150538913 ∧
    iter k 66900754 ≠ iter k 602106785 ∧
    iter k 4281036562 ≠ iter k 38529329057 ∧
    iter k 8562568978 ≠ iter k 77063120801 ∧
    iter k 34249404178 ≠ iter k 308244637601 ∧
    iter k 273996345106 ≠ iter k 2465967105953 ∧
    iter k 947112065134354 ≠ iter k 8524008586209185 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3629
