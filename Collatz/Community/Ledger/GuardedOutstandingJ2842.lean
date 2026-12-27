set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2842.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2842, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2842 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2842.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2842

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










/-- Cell 0 at j = 2842: u = 0 + 2842*2 = 5684, B = 3274066, arrivals 71/117. -/
theorem cell0_arrivals :
    iter 71 3274066 = 1 ∧ iter 117 29466593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3274066 ↔ P 29466593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 116, value 2. -/
theorem cell0_meet : iter 116 3274066 = iter 116 29466593 := by
  decide +kernel
/-- Cell 1 at j = 2842: u = 1 + 2842*4 = 11369, B = 6548626, arrivals 91/99. -/
theorem cell1_arrivals :
    iter 91 6548626 = 1 ∧ iter 99 58937633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6548626 ↔ P 58937633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 98, value 2. -/
theorem cell1_meet : iter 98 6548626 = iter 98 58937633 := by
  decide +kernel
/-- Cell 2 at j = 2842: u = 7 + 2842*8 = 22743, B = 13100050, arrivals 81/138. -/
theorem cell2_arrivals :
    iter 81 13100050 = 1 ∧ iter 138 117900449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13100050 ↔ P 117900449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13100050 ≠ iter k 117900449 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2842: u = 11 + 2842*16 = 45483, B = 26198290, arrivals 139/139. -/
theorem cell3_arrivals :
    iter 139 26198290 = 1 ∧ iter 139 235784609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26198290 ↔ P 235784609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 3734399. -/
theorem cell3_meet : iter 25 26198290 = iter 25 235784609 := by
  decide +kernel
/-- Cell 4 at j = 2842: u = 19 + 2842*32 = 90963, B = 52394770, arrivals 83/140. -/
theorem cell4_arrivals :
    iter 83 52394770 = 1 ∧ iter 140 471552929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52394770 ↔ P 471552929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 52394770 ≠ iter k 471552929 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2842: u = 3 + 2842*64 = 181891, B = 104769298, arrivals 179/201. -/
theorem cell5_arrivals :
    iter 179 104769298 = 1 ∧ iter 201 942923681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104769298 ↔ P 942923681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 200, value 2. -/
theorem cell5_meet : iter 200 104769298 = iter 200 942923681 := by
  decide +kernel
/-- Cell 6 at j = 2842: u = 99 + 2842*128 = 363875, B = 209592082, arrivals 96/96. -/
theorem cell6_arrivals :
    iter 96 209592082 = 1 ∧ iter 96 1886328737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209592082 ↔ P 1886328737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 14938004. -/
theorem cell6_meet : iter 26 209592082 = iter 26 1886328737 := by
  decide +kernel
/-- Cell 7 at j = 2842: u = 35 + 2842*256 = 727587, B = 419090194, arrivals 119/70. -/
theorem cell7_arrivals :
    iter 119 419090194 = 1 ∧ iter 70 3771811745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419090194 ↔ P 3771811745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 419090194 ≠ iter k 3771811745 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2842: u = 419 + 2842*512 = 1455523, B = 838381330, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 838381330 = 1 ∧ iter 125 7545431969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 838381330 ↔ P 7545431969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 1075552931. -/
theorem cell8_meet : iter 25 838381330 = iter 25 7545431969 := by
  decide +kernel
/-- Cell 9 at j = 2842: u = 675 + 2842*1024 = 2910883, B = 1676668690, arrivals 121/248. -/
theorem cell9_arrivals :
    iter 121 1676668690 = 1 ∧ iter 248 15090018209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1676668690 ↔ P 15090018209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1676668690 ≠ iter k 15090018209 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2842: u = 163 + 2842*2048 = 5820579, B = 3352653586, arrivals 138/154. -/
theorem cell10_arrivals :
    iter 138 3352653586 = 1 ∧ iter 154 30173882273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3352653586 ↔ P 30173882273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 2. -/
theorem cell10_meet : iter 153 3352653586 = iter 153 30173882273 := by
  decide +kernel
/-- Cell 11 at j = 2842: u = 1187 + 2842*4096 = 11642019, B = 6705803026, arrivals 123/123. -/
theorem cell11_arrivals :
    iter 123 6705803026 = 1 ∧ iter 123 60352227233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6705803026 ↔ P 60352227233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 67209554. -/
theorem cell11_meet : iter 32 6705803026 = iter 32 60352227233 := by
  decide +kernel
/-- Cell 12 at j = 2842: u = 7331 + 2842*8192 = 23288995, B = 13414461202, arrivals 91/208. -/
theorem cell12_arrivals :
    iter 91 13414461202 = 1 ∧ iter 208 120730150817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13414461202 ↔ P 120730150817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13414461202 ≠ iter k 120730150817 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2842: u = 3235 + 2842*16384 = 46566563, B = 26822340370, arrivals 141/187. -/
theorem cell13_arrivals :
    iter 141 26822340370 = 1 ∧ iter 187 241401063329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26822340370 ↔ P 241401063329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 186, value 2. -/
theorem cell13_meet : iter 186 26822340370 = iter 186 241401063329 := by
  decide +kernel
/-- Cell 14 at j = 2842: u = 11427 + 2842*32768 = 93138083, B = 53647535890, arrivals 112/150. -/
theorem cell14_arrivals :
    iter 112 53647535890 = 1 ∧ iter 150 482827823009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53647535890 ↔ P 482827823009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 149, value 2. -/
theorem cell14_meet : iter 149 53647535890 = iter 149 482827823009 := by
  decide +kernel
/-- Cell 16 at j = 2842: u = 27811 + 2842*131072 = 372534435, B = 214579834642, arrivals 152/255. -/
theorem cell16_arrivals :
    iter 152 214579834642 = 1 ∧ iter 255 1931218511777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214579834642 ↔ P 1931218511777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 214579834642 ≠ iter k 1931218511777 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2842: u = 224419 + 2842*262144 = 745237667, B = 429256896274, arrivals 153/237. -/
theorem cell17_arrivals :
    iter 153 429256896274 = 1 ∧ iter 237 3863312066465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429256896274 ↔ P 3863312066465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 236, value 2. -/
theorem cell17_meet : iter 236 429256896274 = iter 236 3863312066465 := by
  decide +kernel
/-- Cell 18 at j = 2842: u = 93347 + 2842*524288 = 1490119843, B = 858309029650, arrivals 192/192. -/
theorem cell18_arrivals :
    iter 192 858309029650 = 1 ∧ iter 192 7724781266849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 858309029650 ↔ P 7724781266849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 66, value 7184936. -/
theorem cell18_meet : iter 66 858309029650 = iter 66 7724781266849 := by
  decide +kernel
/-- Cell 28 at j = 2842: u = 409824419 + 2842*452984832 = 1287792716963, B = 741768604970770, arrivals 262/197. -/
theorem cell28_arrivals :
    iter 262 741768604970770 = 1 ∧ iter 197 6675917444736929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 741768604970770 ↔ P 6675917444736929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 741768604970770 ≠ iter k 6675917444736929 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2842: [2, 4, 7, 9, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13100050 ≠ iter k 117900449 ∧
    iter k 52394770 ≠ iter k 471552929 ∧
    iter k 419090194 ≠ iter k 3771811745 ∧
    iter k 1676668690 ≠ iter k 15090018209 ∧
    iter k 13414461202 ≠ iter k 120730150817 ∧
    iter k 214579834642 ≠ iter k 1931218511777 ∧
    iter k 741768604970770 ≠ iter k 6675917444736929 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2842
