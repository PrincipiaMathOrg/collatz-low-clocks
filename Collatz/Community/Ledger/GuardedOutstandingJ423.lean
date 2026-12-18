set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 423.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 423, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 423 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 423.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ423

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










/-- Cell 0 at j = 423: u = 0 + 423*2 = 846, B = 487378, arrivals 62/100. -/
theorem cell0_arrivals :
    iter 62 487378 = 1 ∧ iter 100 4386401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487378 ↔ P 4386401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 99, value 2. -/
theorem cell0_meet : iter 99 487378 = iter 99 4386401 := by
  decide +kernel
/-- Cell 1 at j = 423: u = 1 + 423*4 = 1693, B = 975250, arrivals 120/101. -/
theorem cell1_arrivals :
    iter 120 975250 = 1 ∧ iter 101 8777249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 975250 ↔ P 8777249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 975250 ≠ iter k 8777249 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 423: u = 7 + 423*8 = 3391, B = 1953298, arrivals 67/67. -/
theorem cell2_arrivals :
    iter 67 1953298 = 1 ∧ iter 67 17579681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1953298 ↔ P 17579681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 45, value 15680. -/
theorem cell2_meet : iter 45 1953298 = iter 45 17579681 := by
  decide +kernel
/-- Cell 3 at j = 423: u = 11 + 423*16 = 6779, B = 3904786, arrivals 160/84. -/
theorem cell3_arrivals :
    iter 160 3904786 = 1 ∧ iter 84 35143073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3904786 ↔ P 35143073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 3904786 = iter 159 35143073 := by
  decide +kernel
/-- Cell 4 at j = 423: u = 19 + 423*32 = 13555, B = 7807762, arrivals 150/88. -/
theorem cell4_arrivals :
    iter 150 7807762 = 1 ∧ iter 88 70269857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7807762 ↔ P 70269857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 7807762 = iter 149 70269857 := by
  decide +kernel
/-- Cell 5 at j = 423: u = 3 + 423*64 = 27075, B = 15595282, arrivals 143/108. -/
theorem cell5_arrivals :
    iter 143 15595282 = 1 ∧ iter 108 140357537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15595282 ↔ P 140357537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 15595282 ≠ iter k 140357537 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 423: u = 99 + 423*128 = 54243, B = 31244050, arrivals 136/106. -/
theorem cell6_arrivals :
    iter 136 31244050 = 1 ∧ iter 106 281196449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31244050 ↔ P 281196449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 31244050 = iter 135 281196449 := by
  decide +kernel
/-- Cell 7 at j = 423: u = 35 + 423*256 = 108323, B = 62394130, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 62394130 = 1 ∧ iter 145 561547169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62394130 ↔ P 561547169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 59, value 2477. -/
theorem cell7_meet : iter 59 62394130 = iter 59 561547169 := by
  decide +kernel
/-- Cell 8 at j = 423: u = 419 + 423*512 = 216995, B = 124989202, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 124989202 = 1 ∧ iter 92 1124902817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124989202 ↔ P 1124902817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 60, value 22322. -/
theorem cell8_meet : iter 60 124989202 = iter 60 1124902817 := by
  decide +kernel
/-- Cell 9 at j = 423: u = 675 + 423*1024 = 433827, B = 249884434, arrivals 128/166. -/
theorem cell9_arrivals :
    iter 128 249884434 = 1 ∧ iter 166 2248959905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249884434 ↔ P 2248959905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 165, value 2. -/
theorem cell9_meet : iter 165 249884434 = iter 165 2248959905 := by
  decide +kernel
/-- Cell 10 at j = 423: u = 163 + 423*2048 = 866467, B = 499085074, arrivals 91/72. -/
theorem cell10_arrivals :
    iter 91 499085074 = 1 ∧ iter 72 4491765665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499085074 ↔ P 4491765665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 499085074 ≠ iter k 4491765665 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 423: u = 1187 + 423*4096 = 1733795, B = 998666002, arrivals 111/111. -/
theorem cell11_arrivals :
    iter 111 998666002 = 1 ∧ iter 111 8987994017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 998666002 ↔ P 8987994017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 52, value 187886. -/
theorem cell11_meet : iter 52 998666002 = iter 52 8987994017 := by
  decide +kernel
/-- Cell 12 at j = 423: u = 7331 + 423*8192 = 3472547, B = 2000187154, arrivals 158/150. -/
theorem cell12_arrivals :
    iter 158 2000187154 = 1 ∧ iter 150 18001684385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2000187154 ↔ P 18001684385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 2000187154 = iter 157 18001684385 := by
  decide +kernel
/-- Cell 13 at j = 423: u = 3235 + 423*16384 = 6933667, B = 3993792274, arrivals 94/143. -/
theorem cell13_arrivals :
    iter 94 3993792274 = 1 ∧ iter 143 35944130465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3993792274 ↔ P 35944130465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3993792274 ≠ iter k 35944130465 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 423: u = 11427 + 423*32768 = 13872291, B = 7990439698, arrivals 114/217. -/
theorem cell14_arrivals :
    iter 114 7990439698 = 1 ∧ iter 217 71913957281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7990439698 ↔ P 71913957281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 7990439698 ≠ iter k 71913957281 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 423: u = 27811 + 423*131072 = 55471267, B = 31951449874, arrivals 97/97. -/
theorem cell16_arrivals :
    iter 97 31951449874 = 1 ∧ iter 97 287563048865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31951449874 ↔ P 287563048865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 47442440. -/
theorem cell16_meet : iter 30 31951449874 = iter 30 287563048865 := by
  decide +kernel
/-- Cell 17 at j = 423: u = 224419 + 423*262144 = 111111331, B = 64000126738, arrivals 98/155. -/
theorem cell17_arrivals :
    iter 98 64000126738 = 1 ∧ iter 155 576001140641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64000126738 ↔ P 576001140641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 64000126738 ≠ iter k 576001140641 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 423: u = 93347 + 423*524288 = 221867171, B = 127795490578, arrivals 137/221. -/
theorem cell18_arrivals :
    iter 137 127795490578 = 1 ∧ iter 221 1150159415201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127795490578 ↔ P 1150159415201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 127795490578 = iter 220 1150159415201 := by
  decide +kernel
/-- Cell 28 at j = 423: u = 409824419 + 423*452984832 = 192022408355, B = 110604907212562, arrivals 207/207. -/
theorem cell28_arrivals :
    iter 207 110604907212562 = 1 ∧ iter 207 995444164913057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110604907212562 ↔ P 995444164913057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 7407020819. -/
theorem cell28_meet : iter 63 110604907212562 = iter 63 995444164913057 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 423: [1, 5, 10, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 975250 ≠ iter k 8777249 ∧
    iter k 15595282 ≠ iter k 140357537 ∧
    iter k 499085074 ≠ iter k 4491765665 ∧
    iter k 3993792274 ≠ iter k 35944130465 ∧
    iter k 7990439698 ≠ iter k 71913957281 ∧
    iter k 64000126738 ≠ iter k 576001140641 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ423
