set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3578.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3578, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3578 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3578.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3578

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










/-- Cell 0 at j = 3578: u = 0 + 3578*2 = 7156, B = 4121938, arrivals 73/130. -/
theorem cell0_arrivals :
    iter 73 4121938 = 1 ∧ iter 130 37097441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4121938 ↔ P 37097441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4121938 ≠ iter k 37097441 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3578: u = 1 + 3578*4 = 14313, B = 8244370, arrivals 150/142. -/
theorem cell1_arrivals :
    iter 150 8244370 = 1 ∧ iter 142 74199329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8244370 ↔ P 74199329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 8244370 = iter 149 74199329 := by
  decide +kernel
/-- Cell 2 at j = 3578: u = 7 + 3578*8 = 28631, B = 16491538, arrivals 67/170. -/
theorem cell2_arrivals :
    iter 67 16491538 = 1 ∧ iter 170 148423841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16491538 ↔ P 148423841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16491538 ≠ iter k 148423841 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3578: u = 11 + 3578*16 = 57259, B = 32981266, arrivals 144/114. -/
theorem cell3_arrivals :
    iter 144 32981266 = 1 ∧ iter 114 296831393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32981266 ↔ P 296831393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 32981266 = iter 143 296831393 := by
  decide +kernel
/-- Cell 4 at j = 3578: u = 19 + 3578*32 = 114515, B = 65960722, arrivals 115/115. -/
theorem cell4_arrivals :
    iter 115 65960722 = 1 ∧ iter 115 593646497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65960722 ↔ P 593646497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 51, value 74459. -/
theorem cell4_meet : iter 51 65960722 = iter 51 593646497 := by
  decide +kernel
/-- Cell 5 at j = 3578: u = 3 + 3578*64 = 228995, B = 131901202, arrivals 127/146. -/
theorem cell5_arrivals :
    iter 127 131901202 = 1 ∧ iter 146 1187110817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131901202 ↔ P 1187110817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 131901202 ≠ iter k 1187110817 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3578: u = 99 + 3578*128 = 458083, B = 263855890, arrivals 220/155. -/
theorem cell6_arrivals :
    iter 220 263855890 = 1 ∧ iter 155 2374703009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263855890 ↔ P 2374703009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 263855890 ≠ iter k 2374703009 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3578: u = 35 + 3578*256 = 916003, B = 527617810, arrivals 213/164. -/
theorem cell7_arrivals :
    iter 213 527617810 = 1 ∧ iter 164 4748560289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527617810 ↔ P 4748560289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 527617810 ≠ iter k 4748560289 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3578: u = 419 + 3578*512 = 1832355, B = 1055436562, arrivals 176/176. -/
theorem cell8_arrivals :
    iter 176 1055436562 = 1 ∧ iter 176 9498929057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1055436562 ↔ P 9498929057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 401188565. -/
theorem cell8_meet : iter 22 1055436562 = iter 22 9498929057 := by
  decide +kernel
/-- Cell 9 at j = 3578: u = 675 + 3578*1024 = 3664547, B = 2110779154, arrivals 120/150. -/
theorem cell9_arrivals :
    iter 120 2110779154 = 1 ∧ iter 150 18997012385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2110779154 ↔ P 18997012385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 149, value 2. -/
theorem cell9_meet : iter 149 2110779154 = iter 149 18997012385 := by
  decide +kernel
/-- Cell 10 at j = 3578: u = 163 + 3578*2048 = 7327907, B = 4220874514, arrivals 262/151. -/
theorem cell10_arrivals :
    iter 262 4220874514 = 1 ∧ iter 151 37987870625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4220874514 ↔ P 37987870625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4220874514 ≠ iter k 37987870625 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3578: u = 1187 + 3578*4096 = 14656675, B = 8442244882, arrivals 133/133. -/
theorem cell11_arrivals :
    iter 133 8442244882 = 1 ∧ iter 133 75980203937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8442244882 ↔ P 75980203937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 2823626. -/
theorem cell11_meet : iter 48 8442244882 = iter 48 75980203937 := by
  decide +kernel
/-- Cell 12 at j = 3578: u = 7331 + 3578*8192 = 29318307, B = 16887344914, arrivals 123/226. -/
theorem cell12_arrivals :
    iter 123 16887344914 = 1 ∧ iter 226 151986104225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16887344914 ↔ P 151986104225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16887344914 ≠ iter k 151986104225 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3578: u = 3235 + 3578*16384 = 58625187, B = 33768107794, arrivals 151/135. -/
theorem cell13_arrivals :
    iter 151 33768107794 = 1 ∧ iter 135 303912970145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33768107794 ↔ P 303912970145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 150, value 2. -/
theorem cell13_meet : iter 150 33768107794 = iter 150 303912970145 := by
  decide +kernel
/-- Cell 14 at j = 3578: u = 11427 + 3578*32768 = 117255331, B = 67539070738, arrivals 228/228. -/
theorem cell14_arrivals :
    iter 228 67539070738 = 1 ∧ iter 228 607851636641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67539070738 ↔ P 607851636641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 66, value 565373. -/
theorem cell14_meet : iter 66 67539070738 = iter 66 607851636641 := by
  decide +kernel
/-- Cell 16 at j = 3578: u = 27811 + 3578*131072 = 469003427, B = 270145974034, arrivals 157/154. -/
theorem cell16_arrivals :
    iter 157 270145974034 = 1 ∧ iter 154 2431313766305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270145974034 ↔ P 2431313766305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 270145974034 ≠ iter k 2431313766305 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3578: u = 224419 + 3578*262144 = 938175651, B = 540389175058, arrivals 269/250. -/
theorem cell17_arrivals :
    iter 269 540389175058 = 1 ∧ iter 250 4863502575521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540389175058 ↔ P 4863502575521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 540389175058 ≠ iter k 4863502575521 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3578: u = 93347 + 3578*524288 = 1875995811, B = 1080573587218, arrivals 178/159. -/
theorem cell18_arrivals :
    iter 178 1080573587218 = 1 ∧ iter 159 9725162284961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1080573587218 ↔ P 9725162284961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1080573587218 ≠ iter k 9725162284961 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3578: u = 409824419 + 3578*452984832 = 1621189553315, B = 933805182709522, arrivals 237/275. -/
theorem cell28_arrivals :
    iter 237 933805182709522 = 1 ∧ iter 275 8404246644385697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 933805182709522 ↔ P 8404246644385697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 274, value 2. -/
theorem cell28_meet : iter 274 933805182709522 = iter 274 8404246644385697 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3578: [0, 2, 5, 6, 7, 10, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4121938 ≠ iter k 37097441 ∧
    iter k 16491538 ≠ iter k 148423841 ∧
    iter k 131901202 ≠ iter k 1187110817 ∧
    iter k 263855890 ≠ iter k 2374703009 ∧
    iter k 527617810 ≠ iter k 4748560289 ∧
    iter k 4220874514 ≠ iter k 37987870625 ∧
    iter k 16887344914 ≠ iter k 151986104225 ∧
    iter k 270145974034 ≠ iter k 2431313766305 ∧
    iter k 540389175058 ≠ iter k 4863502575521 ∧
    iter k 1080573587218 ≠ iter k 9725162284961 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3578
