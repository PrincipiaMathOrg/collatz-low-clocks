set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 341.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 341, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 341 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 341.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ341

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










/-- Cell 0 at j = 341: u = 0 + 341*2 = 682, B = 392914, arrivals 98/87. -/
theorem cell0_arrivals :
    iter 98 392914 = 1 ∧ iter 87 3536225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392914 ↔ P 3536225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 392914 ≠ iter k 3536225 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 341: u = 1 + 341*4 = 1365, B = 786322, arrivals 88/115. -/
theorem cell1_arrivals :
    iter 88 786322 = 1 ∧ iter 115 7076897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 786322 ↔ P 7076897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 786322 ≠ iter k 7076897 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 341: u = 7 + 341*8 = 2735, B = 1575442, arrivals 62/168. -/
theorem cell2_arrivals :
    iter 62 1575442 = 1 ∧ iter 168 14178977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1575442 ↔ P 14178977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 167, value 2. -/
theorem cell2_meet : iter 167 1575442 = iter 167 14178977 := by
  decide +kernel
/-- Cell 3 at j = 341: u = 11 + 341*16 = 5467, B = 3149074, arrivals 174/101. -/
theorem cell3_arrivals :
    iter 174 3149074 = 1 ∧ iter 101 28341665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3149074 ↔ P 28341665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3149074 ≠ iter k 28341665 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 341: u = 19 + 341*32 = 10931, B = 6296338, arrivals 56/232. -/
theorem cell4_arrivals :
    iter 56 6296338 = 1 ∧ iter 232 56667041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6296338 ↔ P 56667041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 231, value 2. -/
theorem cell4_meet : iter 231 6296338 = iter 231 56667041 := by
  decide +kernel
/-- Cell 5 at j = 341: u = 3 + 341*64 = 21827, B = 12572434, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 12572434 = 1 ∧ iter 119 113151905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12572434 ↔ P 113151905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 448031. -/
theorem cell5_meet : iter 27 12572434 = iter 27 113151905 := by
  decide +kernel
/-- Cell 6 at j = 341: u = 99 + 341*128 = 43747, B = 25198354, arrivals 177/158. -/
theorem cell6_arrivals :
    iter 177 25198354 = 1 ∧ iter 158 226785185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25198354 ↔ P 226785185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 25198354 ≠ iter k 226785185 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 341: u = 35 + 341*256 = 87331, B = 50302738, arrivals 178/132. -/
theorem cell7_arrivals :
    iter 178 50302738 = 1 ∧ iter 132 452724641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50302738 ↔ P 452724641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 177, value 2. -/
theorem cell7_meet : iter 177 50302738 = iter 177 452724641 := by
  decide +kernel
/-- Cell 8 at j = 341: u = 419 + 341*512 = 175011, B = 100806418, arrivals 76/76. -/
theorem cell8_arrivals :
    iter 76 100806418 = 1 ∧ iter 76 907257761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100806418 ↔ P 907257761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 673562. -/
theorem cell8_meet : iter 31 100806418 = iter 31 907257761 := by
  decide +kernel
/-- Cell 9 at j = 341: u = 675 + 341*1024 = 349859, B = 201518866, arrivals 77/77. -/
theorem cell9_arrivals :
    iter 77 201518866 = 1 ∧ iter 77 1813669793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201518866 ↔ P 1813669793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 4255589. -/
theorem cell9_meet : iter 23 201518866 = iter 23 1813669793 := by
  decide +kernel
/-- Cell 10 at j = 341: u = 163 + 341*2048 = 698531, B = 402353938, arrivals 97/97. -/
theorem cell10_arrivals :
    iter 97 402353938 = 1 ∧ iter 97 3621185441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402353938 ↔ P 3621185441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 74, value 119. -/
theorem cell10_meet : iter 74 402353938 = iter 74 3621185441 := by
  decide +kernel
/-- Cell 11 at j = 341: u = 1187 + 341*4096 = 1397923, B = 805203730, arrivals 155/193. -/
theorem cell11_arrivals :
    iter 155 805203730 = 1 ∧ iter 193 7246833569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 805203730 ↔ P 7246833569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 192, value 2. -/
theorem cell11_meet : iter 192 805203730 = iter 192 7246833569 := by
  decide +kernel
/-- Cell 12 at j = 341: u = 7331 + 341*8192 = 2800803, B = 1613262610, arrivals 118/178. -/
theorem cell12_arrivals :
    iter 118 1613262610 = 1 ∧ iter 178 14519363489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1613262610 ↔ P 14519363489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 2. -/
theorem cell12_meet : iter 177 1613262610 = iter 177 14519363489 := by
  decide +kernel
/-- Cell 13 at j = 341: u = 3235 + 341*16384 = 5590179, B = 3219943186, arrivals 100/203. -/
theorem cell13_arrivals :
    iter 100 3219943186 = 1 ∧ iter 203 28979488673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3219943186 ↔ P 28979488673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3219943186 ≠ iter k 28979488673 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 341: u = 11427 + 341*32768 = 11185315, B = 6442741522, arrivals 158/242. -/
theorem cell14_arrivals :
    iter 158 6442741522 = 1 ∧ iter 242 57984673697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6442741522 ↔ P 57984673697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 241, value 2. -/
theorem cell14_meet : iter 241 6442741522 = iter 241 57984673697 := by
  decide +kernel
/-- Cell 16 at j = 341: u = 27811 + 341*131072 = 44723363, B = 25760657170, arrivals 187/187. -/
theorem cell16_arrivals :
    iter 187 25760657170 = 1 ∧ iter 187 231845914529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25760657170 ↔ P 231845914529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 64, value 95843. -/
theorem cell16_meet : iter 64 25760657170 = iter 64 231845914529 := by
  decide +kernel
/-- Cell 17 at j = 341: u = 224419 + 341*262144 = 89615523, B = 51618541330, arrivals 134/134. -/
theorem cell17_arrivals :
    iter 134 51618541330 = 1 ∧ iter 134 464566871969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51618541330 ↔ P 464566871969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 112, value 5204. -/
theorem cell17_meet : iter 112 51618541330 = iter 112 464566871969 := by
  decide +kernel
/-- Cell 18 at j = 341: u = 93347 + 341*524288 = 178875555, B = 103032319762, arrivals 162/319. -/
theorem cell18_arrivals :
    iter 162 103032319762 = 1 ∧ iter 319 927290877857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103032319762 ↔ P 927290877857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 103032319762 ≠ iter k 927290877857 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 341: u = 409824419 + 341*452984832 = 154877652131, B = 89209527627538, arrivals 194/205. -/
theorem cell28_arrivals :
    iter 194 89209527627538 = 1 ∧ iter 205 802885748647841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89209527627538 ↔ P 802885748647841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 89209527627538 ≠ iter k 802885748647841 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 341: [0, 1, 3, 6, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 392914 ≠ iter k 3536225 ∧
    iter k 786322 ≠ iter k 7076897 ∧
    iter k 3149074 ≠ iter k 28341665 ∧
    iter k 25198354 ≠ iter k 226785185 ∧
    iter k 3219943186 ≠ iter k 28979488673 ∧
    iter k 103032319762 ≠ iter k 927290877857 ∧
    iter k 89209527627538 ≠ iter k 802885748647841 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ341
