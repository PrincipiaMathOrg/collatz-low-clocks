set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1774.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1774, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1774 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1774.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1774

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










/-- Cell 0 at j = 1774: u = 0 + 1774*2 = 3548, B = 2043730, arrivals 102/186. -/
theorem cell0_arrivals :
    iter 102 2043730 = 1 ∧ iter 186 18393569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2043730 ↔ P 18393569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 185, value 2. -/
theorem cell0_meet : iter 185 2043730 = iter 185 18393569 := by
  decide +kernel
/-- Cell 1 at j = 1774: u = 1 + 1774*4 = 7097, B = 4087954, arrivals 84/130. -/
theorem cell1_arrivals :
    iter 84 4087954 = 1 ∧ iter 130 36791585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4087954 ↔ P 36791585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 129, value 2. -/
theorem cell1_meet : iter 129 4087954 = iter 129 36791585 := by
  decide +kernel
/-- Cell 2 at j = 1774: u = 7 + 1774*8 = 14199, B = 8178706, arrivals 112/253. -/
theorem cell2_arrivals :
    iter 112 8178706 = 1 ∧ iter 253 73608353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8178706 ↔ P 73608353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8178706 ≠ iter k 73608353 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1774: u = 11 + 1774*16 = 28395, B = 16355602, arrivals 94/105. -/
theorem cell3_arrivals :
    iter 94 16355602 = 1 ∧ iter 105 147200417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16355602 ↔ P 147200417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16355602 ≠ iter k 147200417 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1774: u = 19 + 1774*32 = 56787, B = 32709394, arrivals 106/198. -/
theorem cell4_arrivals :
    iter 106 32709394 = 1 ∧ iter 198 294384545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32709394 ↔ P 294384545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 197, value 2. -/
theorem cell4_meet : iter 197 32709394 = iter 197 294384545 := by
  decide +kernel
/-- Cell 5 at j = 1774: u = 3 + 1774*64 = 113539, B = 65398546, arrivals 80/191. -/
theorem cell5_arrivals :
    iter 80 65398546 = 1 ∧ iter 191 588586913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65398546 ↔ P 588586913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 65398546 ≠ iter k 588586913 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1774: u = 99 + 1774*128 = 227171, B = 130850578, arrivals 108/135. -/
theorem cell6_arrivals :
    iter 108 130850578 = 1 ∧ iter 135 1177655201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130850578 ↔ P 1177655201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 130850578 ≠ iter k 1177655201 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1774: u = 35 + 1774*256 = 454179, B = 261607186, arrivals 155/155. -/
theorem cell7_arrivals :
    iter 155 261607186 = 1 ∧ iter 155 2354464673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261607186 ↔ P 2354464673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 30, value 3495980. -/
theorem cell7_meet : iter 30 261607186 = iter 30 2354464673 := by
  decide +kernel
/-- Cell 8 at j = 1774: u = 419 + 1774*512 = 908707, B = 523415314, arrivals 118/118. -/
theorem cell8_arrivals :
    iter 118 523415314 = 1 ∧ iter 118 4710737825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523415314 ↔ P 4710737825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 58950713. -/
theorem cell8_meet : iter 19 523415314 = iter 19 4710737825 := by
  decide +kernel
/-- Cell 9 at j = 1774: u = 675 + 1774*1024 = 1817251, B = 1046736658, arrivals 119/217. -/
theorem cell9_arrivals :
    iter 119 1046736658 = 1 ∧ iter 217 9420629921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1046736658 ↔ P 9420629921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 216, value 2. -/
theorem cell9_meet : iter 216 1046736658 = iter 216 9420629921 := by
  decide +kernel
/-- Cell 10 at j = 1774: u = 163 + 1774*2048 = 3633315, B = 2092789522, arrivals 112/242. -/
theorem cell10_arrivals :
    iter 112 2092789522 = 1 ∧ iter 242 18835105697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2092789522 ↔ P 18835105697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 241, value 2. -/
theorem cell10_meet : iter 241 2092789522 = iter 241 18835105697 := by
  decide +kernel
/-- Cell 11 at j = 1774: u = 1187 + 1774*4096 = 7267491, B = 4186074898, arrivals 135/159. -/
theorem cell11_arrivals :
    iter 135 4186074898 = 1 ∧ iter 159 37674674081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4186074898 ↔ P 37674674081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 158, value 2. -/
theorem cell11_meet : iter 158 4186074898 = iter 158 37674674081 := by
  decide +kernel
/-- Cell 12 at j = 1774: u = 7331 + 1774*8192 = 14539939, B = 8375004946, arrivals 114/114. -/
theorem cell12_arrivals :
    iter 114 8375004946 = 1 ∧ iter 114 75375044513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8375004946 ↔ P 75375044513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 108, value 20. -/
theorem cell12_meet : iter 108 8375004946 = iter 108 75375044513 := by
  decide +kernel
/-- Cell 13 at j = 1774: u = 3235 + 1774*16384 = 29068451, B = 16743427858, arrivals 245/245. -/
theorem cell13_arrivals :
    iter 245 16743427858 = 1 ∧ iter 245 150690850721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16743427858 ↔ P 150690850721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 57, value 71761835. -/
theorem cell13_meet : iter 57 16743427858 = iter 57 150690850721 := by
  decide +kernel
/-- Cell 14 at j = 1774: u = 11427 + 1774*32768 = 58141859, B = 33489710866, arrivals 124/200. -/
theorem cell14_arrivals :
    iter 124 33489710866 = 1 ∧ iter 200 301407397793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33489710866 ↔ P 301407397793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 199, value 2. -/
theorem cell14_meet : iter 199 33489710866 = iter 199 301407397793 := by
  decide +kernel
/-- Cell 16 at j = 1774: u = 27811 + 1774*131072 = 232549539, B = 133948534546, arrivals 140/140. -/
theorem cell16_arrivals :
    iter 140 133948534546 = 1 ∧ iter 140 1205536810913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133948534546 ↔ P 1205536810913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 65, value 249176. -/
theorem cell16_meet : iter 65 133948534546 = iter 65 1205536810913 := by
  decide +kernel
/-- Cell 17 at j = 1774: u = 224419 + 1774*262144 = 465267875, B = 267994296082, arrivals 108/268. -/
theorem cell17_arrivals :
    iter 108 267994296082 = 1 ∧ iter 268 2411948664737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267994296082 ↔ P 2411948664737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 267, value 2. -/
theorem cell17_meet : iter 267 267994296082 = iter 267 2411948664737 := by
  decide +kernel
/-- Cell 18 at j = 1774: u = 93347 + 1774*524288 = 930180259, B = 535783829266, arrivals 250/177. -/
theorem cell18_arrivals :
    iter 250 535783829266 = 1 ∧ iter 177 4822054463393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535783829266 ↔ P 4822054463393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 535783829266 ≠ iter k 4822054463393 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1774: u = 409824419 + 1774*452984832 = 804004916387, B = 463106831838994, arrivals 231/231. -/
theorem cell28_arrivals :
    iter 231 463106831838994 = 1 ∧ iter 231 4167961486550945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463106831838994 ↔ P 4167961486550945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 107, value 6146894. -/
theorem cell28_meet : iter 107 463106831838994 = iter 107 4167961486550945 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1774: [2, 3, 5, 6, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8178706 ≠ iter k 73608353 ∧
    iter k 16355602 ≠ iter k 147200417 ∧
    iter k 65398546 ≠ iter k 588586913 ∧
    iter k 130850578 ≠ iter k 1177655201 ∧
    iter k 535783829266 ≠ iter k 4822054463393 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1774
