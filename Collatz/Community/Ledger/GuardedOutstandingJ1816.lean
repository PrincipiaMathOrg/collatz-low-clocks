set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1816.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1816, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1816 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1816.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1816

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










/-- Cell 0 at j = 1816: u = 0 + 1816*2 = 3632, B = 2092114, arrivals 202/175. -/
theorem cell0_arrivals :
    iter 202 2092114 = 1 ∧ iter 175 18829025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2092114 ↔ P 18829025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2092114 ≠ iter k 18829025 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1816: u = 1 + 1816*4 = 7265, B = 4184722, arrivals 73/92. -/
theorem cell1_arrivals :
    iter 73 4184722 = 1 ∧ iter 92 37662497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4184722 ↔ P 37662497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4184722 ≠ iter k 37662497 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1816: u = 7 + 1816*8 = 14535, B = 8372242, arrivals 104/93. -/
theorem cell2_arrivals :
    iter 104 8372242 = 1 ∧ iter 93 75350177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8372242 ↔ P 75350177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8372242 ≠ iter k 75350177 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1816: u = 11 + 1816*16 = 29067, B = 16742674, arrivals 105/105. -/
theorem cell3_arrivals :
    iter 105 16742674 = 1 ∧ iter 105 150684065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16742674 ↔ P 150684065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 3020492. -/
theorem cell3_meet : iter 31 16742674 = iter 31 150684065 := by
  decide +kernel
/-- Cell 4 at j = 1816: u = 19 + 1816*32 = 58131, B = 33483538, arrivals 95/98. -/
theorem cell4_arrivals :
    iter 95 33483538 = 1 ∧ iter 98 301351841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33483538 ↔ P 301351841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 33483538 ≠ iter k 301351841 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1816: u = 3 + 1816*64 = 116227, B = 66946834, arrivals 96/145. -/
theorem cell5_arrivals :
    iter 96 66946834 = 1 ∧ iter 145 602521505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66946834 ↔ P 602521505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 66946834 ≠ iter k 602521505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1816: u = 99 + 1816*128 = 232547, B = 133947154, arrivals 219/154. -/
theorem cell6_arrivals :
    iter 219 133947154 = 1 ∧ iter 154 1205524385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133947154 ↔ P 1205524385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 133947154 ≠ iter k 1205524385 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1816: u = 35 + 1816*256 = 464931, B = 267800338, arrivals 155/155. -/
theorem cell7_arrivals :
    iter 155 267800338 = 1 ∧ iter 155 2410203041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267800338 ↔ P 2410203041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 26810273. -/
theorem cell7_meet : iter 16 267800338 = iter 16 2410203041 := by
  decide +kernel
/-- Cell 8 at j = 1816: u = 419 + 1816*512 = 930211, B = 535801618, arrivals 102/102. -/
theorem cell8_arrivals :
    iter 102 535801618 = 1 ∧ iter 102 4822214561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535801618 ↔ P 4822214561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 40230497. -/
theorem cell8_meet : iter 18 535801618 = iter 18 4822214561 := by
  decide +kernel
/-- Cell 9 at j = 1816: u = 675 + 1816*1024 = 1860259, B = 1071509266, arrivals 103/103. -/
theorem cell9_arrivals :
    iter 103 1071509266 = 1 ∧ iter 103 9643583393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1071509266 ↔ P 9643583393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 16970753. -/
theorem cell9_meet : iter 25 1071509266 = iter 25 9643583393 := by
  decide +kernel
/-- Cell 10 at j = 1816: u = 163 + 1816*2048 = 3719331, B = 2142334738, arrivals 101/185. -/
theorem cell10_arrivals :
    iter 101 2142334738 = 1 ∧ iter 185 19281012641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2142334738 ↔ P 19281012641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 184, value 2. -/
theorem cell10_meet : iter 184 2142334738 = iter 184 19281012641 := by
  decide +kernel
/-- Cell 11 at j = 1816: u = 1187 + 1816*4096 = 7439523, B = 4285165330, arrivals 178/205. -/
theorem cell11_arrivals :
    iter 178 4285165330 = 1 ∧ iter 205 38566487969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4285165330 ↔ P 38566487969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4285165330 ≠ iter k 38566487969 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1816: u = 7331 + 1816*8192 = 14884003, B = 8573185810, arrivals 160/133. -/
theorem cell12_arrivals :
    iter 160 8573185810 = 1 ∧ iter 133 77158672289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8573185810 ↔ P 77158672289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8573185810 ≠ iter k 77158672289 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1816: u = 3235 + 1816*16384 = 29756579, B = 17139789586, arrivals 161/245. -/
theorem cell13_arrivals :
    iter 161 17139789586 = 1 ∧ iter 245 154258106273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17139789586 ↔ P 154258106273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 244, value 2. -/
theorem cell13_meet : iter 244 17139789586 = iter 244 154258106273 := by
  decide +kernel
/-- Cell 14 at j = 1816: u = 11427 + 1816*32768 = 59518115, B = 34282434322, arrivals 135/135. -/
theorem cell14_arrivals :
    iter 135 34282434322 = 1 ∧ iter 135 308541908897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34282434322 ↔ P 308541908897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 45, value 3397403. -/
theorem cell14_meet : iter 45 34282434322 = iter 45 308541908897 := by
  decide +kernel
/-- Cell 16 at j = 1816: u = 27811 + 1816*131072 = 238054563, B = 137119428370, arrivals 210/218. -/
theorem cell16_arrivals :
    iter 210 137119428370 = 1 ∧ iter 218 1234074855329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137119428370 ↔ P 1234074855329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 217, value 2. -/
theorem cell16_meet : iter 217 137119428370 = iter 217 1234074855329 := by
  decide +kernel
/-- Cell 17 at j = 1816: u = 224419 + 1816*262144 = 476277923, B = 274336083730, arrivals 111/192. -/
theorem cell17_arrivals :
    iter 111 274336083730 = 1 ∧ iter 192 2469024753569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274336083730 ↔ P 2469024753569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 274336083730 ≠ iter k 2469024753569 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1816: u = 93347 + 1816*524288 = 952200355, B = 548467404562, arrivals 250/139. -/
theorem cell18_arrivals :
    iter 250 548467404562 = 1 ∧ iter 139 4936206641057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548467404562 ↔ P 4936206641057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 548467404562 ≠ iter k 4936206641057 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1816: u = 409824419 + 1816*452984832 = 823030279331, B = 474065440894738, arrivals 179/179. -/
theorem cell28_arrivals :
    iter 179 474065440894738 = 1 ∧ iter 179 4266588968052641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474065440894738 ↔ P 4266588968052641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 132, value 3692. -/
theorem cell28_meet : iter 132 474065440894738 = iter 132 4266588968052641 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1816: [0, 1, 2, 4, 5, 6, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2092114 ≠ iter k 18829025 ∧
    iter k 4184722 ≠ iter k 37662497 ∧
    iter k 8372242 ≠ iter k 75350177 ∧
    iter k 33483538 ≠ iter k 301351841 ∧
    iter k 66946834 ≠ iter k 602521505 ∧
    iter k 133947154 ≠ iter k 1205524385 ∧
    iter k 4285165330 ≠ iter k 38566487969 ∧
    iter k 8573185810 ≠ iter k 77158672289 ∧
    iter k 274336083730 ≠ iter k 2469024753569 ∧
    iter k 548467404562 ≠ iter k 4936206641057 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1816
