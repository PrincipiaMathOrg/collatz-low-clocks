set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1715.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1715, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1715 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1715.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1715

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










/-- Cell 0 at j = 1715: u = 0 + 1715*2 = 3430, B = 1975762, arrivals 97/97. -/
theorem cell0_arrivals :
    iter 97 1975762 = 1 ∧ iter 97 17781857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1975762 ↔ P 17781857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 28, value 316838. -/
theorem cell0_meet : iter 28 1975762 = iter 28 17781857 := by
  decide +kernel
/-- Cell 1 at j = 1715: u = 1 + 1715*4 = 6861, B = 3952018, arrivals 122/84. -/
theorem cell1_arrivals :
    iter 122 3952018 = 1 ∧ iter 84 35568161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3952018 ↔ P 35568161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 121, value 2. -/
theorem cell1_meet : iter 121 3952018 = iter 121 35568161 := by
  decide +kernel
/-- Cell 2 at j = 1715: u = 7 + 1715*8 = 13727, B = 7906834, arrivals 99/99. -/
theorem cell2_arrivals :
    iter 99 7906834 = 1 ∧ iter 99 71161505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7906834 ↔ P 71161505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 49, value 35702. -/
theorem cell2_meet : iter 49 7906834 = iter 49 71161505 := by
  decide +kernel
/-- Cell 3 at j = 1715: u = 11 + 1715*16 = 27451, B = 15811858, arrivals 116/208. -/
theorem cell3_arrivals :
    iter 116 15811858 = 1 ∧ iter 208 142306721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15811858 ↔ P 142306721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 207, value 2. -/
theorem cell3_meet : iter 207 15811858 = iter 207 142306721 := by
  decide +kernel
/-- Cell 4 at j = 1715: u = 19 + 1715*32 = 54899, B = 31621906, arrivals 87/152. -/
theorem cell4_arrivals :
    iter 87 31621906 = 1 ∧ iter 152 284597153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31621906 ↔ P 284597153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 31621906 ≠ iter k 284597153 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1715: u = 3 + 1715*64 = 109763, B = 63223570, arrivals 126/172. -/
theorem cell5_arrivals :
    iter 126 63223570 = 1 ∧ iter 172 569012129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63223570 ↔ P 569012129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 171, value 2. -/
theorem cell5_meet : iter 171 63223570 = iter 171 569012129 := by
  decide +kernel
/-- Cell 6 at j = 1715: u = 99 + 1715*128 = 219619, B = 126500626, arrivals 146/119. -/
theorem cell6_arrivals :
    iter 146 126500626 = 1 ∧ iter 119 1138505633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126500626 ↔ P 1138505633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 126500626 ≠ iter k 1138505633 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1715: u = 35 + 1715*256 = 439075, B = 252907282, arrivals 155/155. -/
theorem cell7_arrivals :
    iter 155 252907282 = 1 ∧ iter 155 2276165537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252907282 ↔ P 2276165537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 85452590. -/
theorem cell7_meet : iter 19 252907282 = iter 19 2276165537 := by
  decide +kernel
/-- Cell 8 at j = 1715: u = 419 + 1715*512 = 878499, B = 506015506, arrivals 121/213. -/
theorem cell8_arrivals :
    iter 121 506015506 = 1 ∧ iter 213 4554139553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506015506 ↔ P 4554139553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 212, value 2. -/
theorem cell8_meet : iter 212 506015506 = iter 212 4554139553 := by
  decide +kernel
/-- Cell 9 at j = 1715: u = 675 + 1715*1024 = 1756835, B = 1011937042, arrivals 130/138. -/
theorem cell9_arrivals :
    iter 130 1011937042 = 1 ∧ iter 138 9107433377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1011937042 ↔ P 9107433377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 137, value 2. -/
theorem cell9_meet : iter 137 1011937042 = iter 137 9107433377 := by
  decide +kernel
/-- Cell 10 at j = 1715: u = 163 + 1715*2048 = 3512483, B = 2023190290, arrivals 139/177. -/
theorem cell10_arrivals :
    iter 139 2023190290 = 1 ∧ iter 177 18208712609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2023190290 ↔ P 18208712609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 176, value 2. -/
theorem cell10_meet : iter 176 2023190290 = iter 176 18208712609 := by
  decide +kernel
/-- Cell 11 at j = 1715: u = 1187 + 1715*4096 = 7025827, B = 4046876434, arrivals 124/162. -/
theorem cell11_arrivals :
    iter 124 4046876434 = 1 ∧ iter 162 36421887905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4046876434 ↔ P 36421887905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 161, value 2. -/
theorem cell11_meet : iter 161 4046876434 = iter 161 36421887905 := by
  decide +kernel
/-- Cell 12 at j = 1715: u = 7331 + 1715*8192 = 14056611, B = 8096608018, arrivals 133/301. -/
theorem cell12_arrivals :
    iter 133 8096608018 = 1 ∧ iter 301 72869472161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8096608018 ↔ P 72869472161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 300, value 2. -/
theorem cell12_meet : iter 300 8096608018 = iter 300 72869472161 := by
  decide +kernel
/-- Cell 13 at j = 1715: u = 3235 + 1715*16384 = 28101795, B = 16186634002, arrivals 161/99. -/
theorem cell13_arrivals :
    iter 161 16186634002 = 1 ∧ iter 99 145679706017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16186634002 ↔ P 145679706017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 160, value 2. -/
theorem cell13_meet : iter 160 16186634002 = iter 160 145679706017 := by
  decide +kernel
/-- Cell 14 at j = 1715: u = 11427 + 1715*32768 = 56208547, B = 32376123154, arrivals 127/246. -/
theorem cell14_arrivals :
    iter 127 32376123154 = 1 ∧ iter 246 291385108385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32376123154 ↔ P 291385108385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 32376123154 ≠ iter k 291385108385 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1715: u = 27811 + 1715*131072 = 224816291, B = 129494183698, arrivals 164/164. -/
theorem cell16_arrivals :
    iter 164 129494183698 = 1 ∧ iter 164 1165447653281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129494183698 ↔ P 1165447653281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 6570456041. -/
theorem cell16_meet : iter 36 129494183698 = iter 36 1165447653281 := by
  decide +kernel
/-- Cell 17 at j = 1715: u = 224419 + 1715*262144 = 449801379, B = 259085594386, arrivals 157/306. -/
theorem cell17_arrivals :
    iter 157 259085594386 = 1 ∧ iter 306 2331770349473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259085594386 ↔ P 2331770349473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 259085594386 ≠ iter k 2331770349473 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1715: u = 93347 + 1715*524288 = 899247267, B = 517966425874, arrivals 139/166. -/
theorem cell18_arrivals :
    iter 139 517966425874 = 1 ∧ iter 166 4661697832865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517966425874 ↔ P 4661697832865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 517966425874 ≠ iter k 4661697832865 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1715: u = 409824419 + 1715*452984832 = 777278811299, B = 447712595308306, arrivals 255/209. -/
theorem cell28_arrivals :
    iter 255 447712595308306 = 1 ∧ iter 209 4029413357774753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447712595308306 ↔ P 4029413357774753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 254, value 2. -/
theorem cell28_meet : iter 254 447712595308306 = iter 254 4029413357774753 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1715: [4, 6, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 31621906 ≠ iter k 284597153 ∧
    iter k 126500626 ≠ iter k 1138505633 ∧
    iter k 32376123154 ≠ iter k 291385108385 ∧
    iter k 259085594386 ≠ iter k 2331770349473 ∧
    iter k 517966425874 ≠ iter k 4661697832865 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1715
