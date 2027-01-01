set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2043.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2043, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2043 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2043.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2043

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










/-- Cell 0 at j = 2043: u = 0 + 2043*2 = 4086, B = 2353618, arrivals 88/134. -/
theorem cell0_arrivals :
    iter 88 2353618 = 1 ∧ iter 134 21182561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2353618 ↔ P 21182561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 133, value 2. -/
theorem cell0_meet : iter 133 2353618 = iter 133 21182561 := by
  decide +kernel
/-- Cell 1 at j = 2043: u = 1 + 2043*4 = 8173, B = 4707730, arrivals 89/70. -/
theorem cell1_arrivals :
    iter 89 4707730 = 1 ∧ iter 70 42369569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4707730 ↔ P 42369569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4707730 ≠ iter k 42369569 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2043: u = 7 + 2043*8 = 16351, B = 9418258, arrivals 155/90. -/
theorem cell2_arrivals :
    iter 155 9418258 = 1 ∧ iter 90 84764321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9418258 ↔ P 84764321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9418258 ≠ iter k 84764321 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2043: u = 11 + 2043*16 = 32699, B = 18834706, arrivals 102/94. -/
theorem cell3_arrivals :
    iter 102 18834706 = 1 ∧ iter 94 169512353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18834706 ↔ P 169512353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 101, value 2. -/
theorem cell3_meet : iter 101 18834706 = iter 101 169512353 := by
  decide +kernel
/-- Cell 4 at j = 2043: u = 19 + 2043*32 = 65395, B = 37667602, arrivals 103/95. -/
theorem cell4_arrivals :
    iter 103 37667602 = 1 ∧ iter 95 339008417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37667602 ↔ P 339008417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 102, value 2. -/
theorem cell4_meet : iter 102 37667602 = iter 102 339008417 := by
  decide +kernel
/-- Cell 5 at j = 2043: u = 3 + 2043*64 = 130755, B = 75314962, arrivals 104/196. -/
theorem cell5_arrivals :
    iter 104 75314962 = 1 ∧ iter 196 677834657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75314962 ↔ P 677834657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 195, value 2. -/
theorem cell5_meet : iter 195 75314962 = iter 195 677834657 := by
  decide +kernel
/-- Cell 6 at j = 2043: u = 99 + 2043*128 = 261603, B = 150683410, arrivals 159/97. -/
theorem cell6_arrivals :
    iter 159 150683410 = 1 ∧ iter 97 1356150689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150683410 ↔ P 1356150689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 158, value 2. -/
theorem cell6_meet : iter 158 150683410 = iter 158 1356150689 := by
  decide +kernel
/-- Cell 7 at j = 2043: u = 35 + 2043*256 = 523043, B = 301272850, arrivals 171/171. -/
theorem cell7_arrivals :
    iter 171 301272850 = 1 ∧ iter 171 2711455649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301272850 ↔ P 2711455649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 229037402. -/
theorem cell7_meet : iter 21 301272850 = iter 21 2711455649 := by
  decide +kernel
/-- Cell 8 at j = 2043: u = 419 + 2043*512 = 1046435, B = 602746642, arrivals 153/172. -/
theorem cell8_arrivals :
    iter 153 602746642 = 1 ∧ iter 172 5424719777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602746642 ↔ P 5424719777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 602746642 ≠ iter k 5424719777 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2043: u = 675 + 2043*1024 = 2092707, B = 1205399314, arrivals 116/100. -/
theorem cell9_arrivals :
    iter 116 1205399314 = 1 ∧ iter 100 10848593825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1205399314 ↔ P 10848593825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 115, value 2. -/
theorem cell9_meet : iter 115 1205399314 = iter 115 10848593825 := by
  decide +kernel
/-- Cell 10 at j = 2043: u = 163 + 2043*2048 = 4184227, B = 2410114834, arrivals 174/109. -/
theorem cell10_arrivals :
    iter 174 2410114834 = 1 ∧ iter 109 21691033505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2410114834 ↔ P 21691033505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2410114834 ≠ iter k 21691033505 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2043: u = 1187 + 2043*4096 = 8369315, B = 4820725522, arrivals 248/175. -/
theorem cell11_arrivals :
    iter 248 4820725522 = 1 ∧ iter 175 43386529697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4820725522 ↔ P 43386529697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4820725522 ≠ iter k 43386529697 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2043: u = 7331 + 2043*8192 = 16743587, B = 9644306194, arrivals 100/165. -/
theorem cell12_arrivals :
    iter 100 9644306194 = 1 ∧ iter 165 86798755745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9644306194 ↔ P 86798755745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9644306194 ≠ iter k 86798755745 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2043: u = 3235 + 2043*16384 = 33475747, B = 19282030354, arrivals 204/242. -/
theorem cell13_arrivals :
    iter 204 19282030354 = 1 ∧ iter 242 173538273185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19282030354 ↔ P 173538273185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 241, value 2. -/
theorem cell13_meet : iter 241 19282030354 = iter 241 173538273185 := by
  decide +kernel
/-- Cell 14 at j = 2043: u = 11427 + 2043*32768 = 66956451, B = 38566915858, arrivals 159/224. -/
theorem cell14_arrivals :
    iter 159 38566915858 = 1 ∧ iter 224 347102242721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38566915858 ↔ P 347102242721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38566915858 ≠ iter k 347102242721 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2043: u = 27811 + 2043*131072 = 267807907, B = 154257354514, arrivals 104/104. -/
theorem cell16_arrivals :
    iter 104 154257354514 = 1 ∧ iter 104 1388316190625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154257354514 ↔ P 1388316190625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 305394392. -/
theorem cell16_meet : iter 28 154257354514 = iter 28 1388316190625 := by
  decide +kernel
/-- Cell 17 at j = 2043: u = 224419 + 2043*262144 = 535784611, B = 308611936018, arrivals 170/170. -/
theorem cell17_arrivals :
    iter 170 308611936018 = 1 ∧ iter 170 2777507424161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308611936018 ↔ P 2777507424161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 55, value 195955787. -/
theorem cell17_meet : iter 55 308611936018 = iter 55 2777507424161 := by
  decide +kernel
/-- Cell 18 at j = 2043: u = 93347 + 2043*524288 = 1071213731, B = 617019109138, arrivals 209/136. -/
theorem cell18_arrivals :
    iter 209 617019109138 = 1 ∧ iter 136 5553171982241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617019109138 ↔ P 5553171982241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 617019109138 ≠ iter k 5553171982241 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2043: u = 409824419 + 2043*452984832 = 925857836195, B = 533294113648402, arrivals 222/260. -/
theorem cell28_arrivals :
    iter 222 533294113648402 = 1 ∧ iter 260 4799647022835617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533294113648402 ↔ P 4799647022835617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 259, value 2. -/
theorem cell28_meet : iter 259 533294113648402 = iter 259 4799647022835617 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2043: [1, 2, 8, 10, 11, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4707730 ≠ iter k 42369569 ∧
    iter k 9418258 ≠ iter k 84764321 ∧
    iter k 602746642 ≠ iter k 5424719777 ∧
    iter k 2410114834 ≠ iter k 21691033505 ∧
    iter k 4820725522 ≠ iter k 43386529697 ∧
    iter k 9644306194 ≠ iter k 86798755745 ∧
    iter k 38566915858 ≠ iter k 347102242721 ∧
    iter k 617019109138 ≠ iter k 5553171982241 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2043
