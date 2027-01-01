set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3191.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3191, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3191 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3191.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3191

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










/-- Cell 0 at j = 3191: u = 0 + 3191*2 = 6382, B = 3676114, arrivals 217/114. -/
theorem cell0_arrivals :
    iter 217 3676114 = 1 ∧ iter 114 33085025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3676114 ↔ P 33085025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3676114 ≠ iter k 33085025 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3191: u = 1 + 3191*4 = 12765, B = 7352722, arrivals 115/134. -/
theorem cell1_arrivals :
    iter 115 7352722 = 1 ∧ iter 134 66174497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7352722 ↔ P 66174497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7352722 ≠ iter k 66174497 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3191: u = 7 + 3191*8 = 25535, B = 14708242, arrivals 154/143. -/
theorem cell2_arrivals :
    iter 154 14708242 = 1 ∧ iter 143 132374177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14708242 ↔ P 132374177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14708242 ≠ iter k 132374177 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3191: u = 11 + 3191*16 = 51067, B = 29414674, arrivals 63/117. -/
theorem cell3_arrivals :
    iter 63 29414674 = 1 ∧ iter 117 264732065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29414674 ↔ P 264732065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 29414674 = iter 116 264732065 := by
  decide +kernel
/-- Cell 4 at j = 3191: u = 19 + 3191*32 = 102131, B = 58827538, arrivals 137/145. -/
theorem cell4_arrivals :
    iter 137 58827538 = 1 ∧ iter 145 529447841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58827538 ↔ P 529447841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 58827538 = iter 144 529447841 := by
  decide +kernel
/-- Cell 5 at j = 3191: u = 3 + 3191*64 = 204227, B = 117634834, arrivals 84/203. -/
theorem cell5_arrivals :
    iter 84 117634834 = 1 ∧ iter 203 1058713505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117634834 ↔ P 1058713505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 117634834 ≠ iter k 1058713505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3191: u = 99 + 3191*128 = 408547, B = 235323154, arrivals 120/147. -/
theorem cell6_arrivals :
    iter 120 235323154 = 1 ∧ iter 147 2117908385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235323154 ↔ P 2117908385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 235323154 ≠ iter k 2117908385 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3191: u = 35 + 3191*256 = 816931, B = 470552338, arrivals 121/140. -/
theorem cell7_arrivals :
    iter 121 470552338 = 1 ∧ iter 140 4234971041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470552338 ↔ P 4234971041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 470552338 ≠ iter k 4234971041 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3191: u = 419 + 3191*512 = 1634211, B = 941305618, arrivals 187/187. -/
theorem cell8_arrivals :
    iter 187 941305618 = 1 ∧ iter 187 8471750561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 941305618 ↔ P 8471750561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 19878086. -/
theorem cell8_meet : iter 23 941305618 = iter 23 8471750561 := by
  decide +kernel
/-- Cell 9 at j = 3191: u = 675 + 3191*1024 = 3268259, B = 1882517266, arrivals 88/88. -/
theorem cell9_arrivals :
    iter 88 1882517266 = 1 ∧ iter 88 16942655393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1882517266 ↔ P 16942655393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 67085192. -/
theorem cell9_meet : iter 27 1882517266 = iter 27 16942655393 := by
  decide +kernel
/-- Cell 10 at j = 3191: u = 163 + 3191*2048 = 6535331, B = 3764350738, arrivals 124/151. -/
theorem cell10_arrivals :
    iter 124 3764350738 = 1 ∧ iter 151 33879156641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3764350738 ↔ P 33879156641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3764350738 ≠ iter k 33879156641 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3191: u = 1187 + 3191*4096 = 13071523, B = 7529197330, arrivals 125/144. -/
theorem cell11_arrivals :
    iter 125 7529197330 = 1 ∧ iter 144 67762775969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7529197330 ↔ P 67762775969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7529197330 ≠ iter k 67762775969 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3191: u = 7331 + 3191*8192 = 26148003, B = 15061249810, arrivals 191/191. -/
theorem cell12_arrivals :
    iter 191 15061249810 = 1 ∧ iter 191 135551248289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15061249810 ↔ P 135551248289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 72, value 1436111. -/
theorem cell12_meet : iter 72 15061249810 = iter 72 135551248289 := by
  decide +kernel
/-- Cell 13 at j = 3191: u = 3235 + 3191*16384 = 52284579, B = 30115917586, arrivals 127/146. -/
theorem cell13_arrivals :
    iter 127 30115917586 = 1 ∧ iter 146 271043258273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30115917586 ↔ P 271043258273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30115917586 ≠ iter k 271043258273 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3191: u = 11427 + 3191*32768 = 104574115, B = 60234690322, arrivals 212/231. -/
theorem cell14_arrivals :
    iter 212 60234690322 = 1 ∧ iter 231 542112212897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60234690322 ↔ P 542112212897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60234690322 ≠ iter k 542112212897 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3191: u = 27811 + 3191*131072 = 418278563, B = 240928452370, arrivals 233/157. -/
theorem cell16_arrivals :
    iter 233 240928452370 = 1 ∧ iter 157 2168356071329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240928452370 ↔ P 2168356071329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 232, value 2. -/
theorem cell16_meet : iter 232 240928452370 = iter 232 2168356071329 := by
  decide +kernel
/-- Cell 17 at j = 3191: u = 224419 + 3191*262144 = 836725923, B = 481954131730, arrivals 158/196. -/
theorem cell17_arrivals :
    iter 158 481954131730 = 1 ∧ iter 196 4337587185569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481954131730 ↔ P 4337587185569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 195, value 2. -/
theorem cell17_meet : iter 195 481954131730 = iter 195 4337587185569 := by
  decide +kernel
/-- Cell 18 at j = 3191: u = 93347 + 3191*524288 = 1673096355, B = 963703500562, arrivals 151/189. -/
theorem cell18_arrivals :
    iter 151 963703500562 = 1 ∧ iter 189 8673331505057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 963703500562 ↔ P 8673331505057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 963703500562 = iter 188 8673331505057 := by
  decide +kernel
/-- Cell 28 at j = 3191: u = 409824419 + 3191*452984832 = 1445884423331, B = 832829427838738, arrivals 300/300. -/
theorem cell28_arrivals :
    iter 300 832829427838738 = 1 ∧ iter 300 7495464850548641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 832829427838738 ↔ P 7495464850548641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 67, value 94117203281. -/
theorem cell28_meet : iter 67 832829427838738 = iter 67 7495464850548641 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3191: [0, 1, 2, 5, 6, 7, 10, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3676114 ≠ iter k 33085025 ∧
    iter k 7352722 ≠ iter k 66174497 ∧
    iter k 14708242 ≠ iter k 132374177 ∧
    iter k 117634834 ≠ iter k 1058713505 ∧
    iter k 235323154 ≠ iter k 2117908385 ∧
    iter k 470552338 ≠ iter k 4234971041 ∧
    iter k 3764350738 ≠ iter k 33879156641 ∧
    iter k 7529197330 ≠ iter k 67762775969 ∧
    iter k 30115917586 ≠ iter k 271043258273 ∧
    iter k 60234690322 ≠ iter k 542112212897 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3191
