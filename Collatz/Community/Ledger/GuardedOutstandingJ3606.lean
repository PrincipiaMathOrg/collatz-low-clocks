set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3606.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3606, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3606 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3606.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3606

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










/-- Cell 0 at j = 3606: u = 0 + 3606*2 = 7212, B = 4154194, arrivals 92/138. -/
theorem cell0_arrivals :
    iter 92 4154194 = 1 ∧ iter 138 37387745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4154194 ↔ P 37387745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 4154194 = iter 137 37387745 := by
  decide +kernel
/-- Cell 1 at j = 3606: u = 1 + 3606*4 = 14425, B = 8308882, arrivals 169/169. -/
theorem cell1_arrivals :
    iter 169 8308882 = 1 ∧ iter 169 74779937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8308882 ↔ P 74779937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 16, value 831827. -/
theorem cell1_meet : iter 16 8308882 = iter 16 74779937 := by
  decide +kernel
/-- Cell 2 at j = 3606: u = 7 + 3606*8 = 28855, B = 16620562, arrivals 59/132. -/
theorem cell2_arrivals :
    iter 59 16620562 = 1 ∧ iter 132 149585057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16620562 ↔ P 149585057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16620562 ≠ iter k 149585057 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3606: u = 11 + 3606*16 = 57707, B = 33239314, arrivals 133/141. -/
theorem cell3_arrivals :
    iter 133 33239314 = 1 ∧ iter 141 299153825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33239314 ↔ P 299153825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 33239314 = iter 140 299153825 := by
  decide +kernel
/-- Cell 4 at j = 3606: u = 19 + 3606*32 = 115411, B = 66476818, arrivals 134/96. -/
theorem cell4_arrivals :
    iter 134 66476818 = 1 ∧ iter 96 598291361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66476818 ↔ P 598291361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 66476818 = iter 133 598291361 := by
  decide +kernel
/-- Cell 5 at j = 3606: u = 3 + 3606*64 = 230787, B = 132933394, arrivals 127/154. -/
theorem cell5_arrivals :
    iter 127 132933394 = 1 ∧ iter 154 1196400545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132933394 ↔ P 1196400545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 132933394 ≠ iter k 1196400545 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3606: u = 99 + 3606*128 = 461667, B = 265920274, arrivals 136/174. -/
theorem cell6_arrivals :
    iter 136 265920274 = 1 ∧ iter 174 2393282465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265920274 ↔ P 2393282465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 265920274 = iter 173 2393282465 := by
  decide +kernel
/-- Cell 7 at j = 3606: u = 35 + 3606*256 = 923171, B = 531746578, arrivals 175/156. -/
theorem cell7_arrivals :
    iter 175 531746578 = 1 ∧ iter 156 4785719201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531746578 ↔ P 4785719201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 531746578 ≠ iter k 4785719201 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3606: u = 419 + 3606*512 = 1846691, B = 1063694098, arrivals 203/203. -/
theorem cell8_arrivals :
    iter 203 1063694098 = 1 ∧ iter 203 9573246881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1063694098 ↔ P 9573246881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 58, value 6838445. -/
theorem cell8_meet : iter 58 1063694098 = iter 58 9573246881 := by
  decide +kernel
/-- Cell 9 at j = 3606: u = 675 + 3606*1024 = 3693219, B = 2127294226, arrivals 204/204. -/
theorem cell9_arrivals :
    iter 204 2127294226 = 1 ∧ iter 204 19145648033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2127294226 ↔ P 19145648033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 53968808. -/
theorem cell9_meet : iter 37 2127294226 = iter 37 19145648033 := by
  decide +kernel
/-- Cell 10 at j = 3606: u = 163 + 3606*2048 = 7385251, B = 4253904658, arrivals 159/132. -/
theorem cell10_arrivals :
    iter 159 4253904658 = 1 ∧ iter 132 38285141921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4253904658 ↔ P 38285141921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4253904658 ≠ iter k 38285141921 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3606: u = 1187 + 3606*4096 = 14771363, B = 8508305170, arrivals 160/133. -/
theorem cell11_arrivals :
    iter 160 8508305170 = 1 ∧ iter 133 76574746529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8508305170 ↔ P 76574746529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8508305170 ≠ iter k 76574746529 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3606: u = 7331 + 3606*8192 = 29547683, B = 17019465490, arrivals 134/226. -/
theorem cell12_arrivals :
    iter 134 17019465490 = 1 ∧ iter 226 153175189409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17019465490 ↔ P 153175189409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 225, value 2. -/
theorem cell12_meet : iter 225 17019465490 = iter 225 153175189409 := by
  decide +kernel
/-- Cell 13 at j = 3606: u = 3235 + 3606*16384 = 59083939, B = 34032348946, arrivals 119/119. -/
theorem cell13_arrivals :
    iter 119 34032348946 = 1 ∧ iter 119 306291140513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34032348946 ↔ P 306291140513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 91, value 1505. -/
theorem cell13_meet : iter 91 34032348946 = iter 91 306291140513 := by
  decide +kernel
/-- Cell 14 at j = 3606: u = 11427 + 3606*32768 = 118172835, B = 68067553042, arrivals 120/190. -/
theorem cell14_arrivals :
    iter 120 68067553042 = 1 ∧ iter 190 612607977377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68067553042 ↔ P 612607977377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 68067553042 = iter 189 612607977377 := by
  decide +kernel
/-- Cell 16 at j = 3606: u = 27811 + 3606*131072 = 472673443, B = 272259903250, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 272259903250 = 1 ∧ iter 184 2450339129249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272259903250 ↔ P 2450339129249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 143898977. -/
theorem cell16_meet : iter 41 272259903250 = iter 41 2450339129249 := by
  decide +kernel
/-- Cell 17 at j = 3606: u = 224419 + 3606*262144 = 945515683, B = 544617033490, arrivals 212/193. -/
theorem cell17_arrivals :
    iter 212 544617033490 = 1 ∧ iter 193 4901553301409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544617033490 ↔ P 4901553301409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 544617033490 ≠ iter k 4901553301409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3606: u = 93347 + 3606*524288 = 1890675875, B = 1089029304082, arrivals 186/240. -/
theorem cell18_arrivals :
    iter 186 1089029304082 = 1 ∧ iter 240 9801263736737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1089029304082 ↔ P 9801263736737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 239, value 2. -/
theorem cell18_meet : iter 239 1089029304082 = iter 239 9801263736737 := by
  decide +kernel
/-- Cell 28 at j = 3606: u = 409824419 + 3606*452984832 = 1633873128611, B = 941110922080018, arrivals 237/199. -/
theorem cell28_arrivals :
    iter 237 941110922080018 = 1 ∧ iter 199 8469998298720161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 941110922080018 ↔ P 8469998298720161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 236, value 2. -/
theorem cell28_meet : iter 236 941110922080018 = iter 236 8469998298720161 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3606: [2, 5, 7, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16620562 ≠ iter k 149585057 ∧
    iter k 132933394 ≠ iter k 1196400545 ∧
    iter k 531746578 ≠ iter k 4785719201 ∧
    iter k 4253904658 ≠ iter k 38285141921 ∧
    iter k 8508305170 ≠ iter k 76574746529 ∧
    iter k 544617033490 ≠ iter k 4901553301409 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3606
