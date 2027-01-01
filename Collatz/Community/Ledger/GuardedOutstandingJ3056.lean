set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3056.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3056, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3056 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3056.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3056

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










/-- Cell 0 at j = 3056: u = 0 + 3056*2 = 6112, B = 3520594, arrivals 144/144. -/
theorem cell0_arrivals :
    iter 144 3520594 = 1 ∧ iter 144 31685345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3520594 ↔ P 31685345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 69, value 299. -/
theorem cell0_meet : iter 69 3520594 = iter 69 31685345 := by
  decide +kernel
/-- Cell 1 at j = 3056: u = 1 + 3056*4 = 12225, B = 7041682, arrivals 145/107. -/
theorem cell1_arrivals :
    iter 145 7041682 = 1 ∧ iter 107 63375137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7041682 ↔ P 63375137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 7041682 = iter 144 63375137 := by
  decide +kernel
/-- Cell 2 at j = 3056: u = 7 + 3056*8 = 24455, B = 14086162, arrivals 135/89. -/
theorem cell2_arrivals :
    iter 135 14086162 = 1 ∧ iter 89 126775457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14086162 ↔ P 126775457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 14086162 = iter 134 126775457 := by
  decide +kernel
/-- Cell 3 at j = 3056: u = 11 + 3056*16 = 48907, B = 28170514, arrivals 71/109. -/
theorem cell3_arrivals :
    iter 71 28170514 = 1 ∧ iter 109 253534625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28170514 ↔ P 253534625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 108, value 2. -/
theorem cell3_meet : iter 108 28170514 = iter 108 253534625 := by
  decide +kernel
/-- Cell 4 at j = 3056: u = 19 + 3056*32 = 97811, B = 56339218, arrivals 72/202. -/
theorem cell4_arrivals :
    iter 72 56339218 = 1 ∧ iter 202 507052961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56339218 ↔ P 507052961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 201, value 2. -/
theorem cell4_meet : iter 201 56339218 = iter 201 507052961 := by
  decide +kernel
/-- Cell 5 at j = 3056: u = 3 + 3056*64 = 195587, B = 112658194, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 112658194 = 1 ∧ iter 119 1013923745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112658194 ↔ P 1013923745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 9516269. -/
theorem cell5_meet : iter 21 112658194 = iter 21 1013923745 := by
  decide +kernel
/-- Cell 6 at j = 3056: u = 99 + 3056*128 = 391267, B = 225369874, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 225369874 = 1 ∧ iter 131 2028328865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225369874 ↔ P 2028328865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 52, value 381602. -/
theorem cell6_meet : iter 52 225369874 = iter 52 2028328865 := by
  decide +kernel
/-- Cell 7 at j = 3056: u = 35 + 3056*256 = 782371, B = 450645778, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 450645778 = 1 ∧ iter 94 4055812001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450645778 ↔ P 4055812001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 45115463. -/
theorem cell7_meet : iter 16 450645778 = iter 16 4055812001 := by
  decide +kernel
/-- Cell 8 at j = 3056: u = 419 + 3056*512 = 1565091, B = 901492498, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 901492498 = 1 ∧ iter 122 8113432481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 901492498 ↔ P 8113432481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 67688282. -/
theorem cell8_meet : iter 18 901492498 = iter 18 8113432481 := by
  decide +kernel
/-- Cell 9 at j = 3056: u = 675 + 3056*1024 = 3130019, B = 1802891026, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 1802891026 = 1 ∧ iter 142 16226019233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1802891026 ↔ P 16226019233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 21415880. -/
theorem cell9_meet : iter 27 1802891026 = iter 27 16226019233 := by
  decide +kernel
/-- Cell 10 at j = 3056: u = 163 + 3056*2048 = 6258851, B = 3605098258, arrivals 154/181. -/
theorem cell10_arrivals :
    iter 154 3605098258 = 1 ∧ iter 181 32445884321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3605098258 ↔ P 32445884321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3605098258 ≠ iter k 32445884321 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3056: u = 1187 + 3056*4096 = 12518563, B = 7210692370, arrivals 98/201. -/
theorem cell11_arrivals :
    iter 98 7210692370 = 1 ∧ iter 201 64896231329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7210692370 ↔ P 64896231329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7210692370 ≠ iter k 64896231329 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3056: u = 7331 + 3056*8192 = 25042083, B = 14424239890, arrivals 145/221. -/
theorem cell12_arrivals :
    iter 145 14424239890 = 1 ∧ iter 221 129818159009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14424239890 ↔ P 129818159009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 220, value 2. -/
theorem cell12_meet : iter 220 14424239890 = iter 220 129818159009 := by
  decide +kernel
/-- Cell 13 at j = 3056: u = 3235 + 3056*16384 = 50072739, B = 28841897746, arrivals 146/100. -/
theorem cell13_arrivals :
    iter 146 28841897746 = 1 ∧ iter 100 259577079713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28841897746 ↔ P 259577079713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 2. -/
theorem cell13_meet : iter 145 28841897746 = iter 145 259577079713 := by
  decide +kernel
/-- Cell 14 at j = 3056: u = 11427 + 3056*32768 = 100150435, B = 57686650642, arrivals 166/196. -/
theorem cell14_arrivals :
    iter 166 57686650642 = 1 ∧ iter 196 519179855777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57686650642 ↔ P 519179855777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 57686650642 = iter 195 519179855777 := by
  decide +kernel
/-- Cell 16 at j = 3056: u = 27811 + 3056*131072 = 400583843, B = 230736293650, arrivals 103/149. -/
theorem cell16_arrivals :
    iter 103 230736293650 = 1 ∧ iter 149 2076626642849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230736293650 ↔ P 2076626642849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 148, value 2. -/
theorem cell16_meet : iter 148 230736293650 = iter 148 2076626642849 := by
  decide +kernel
/-- Cell 17 at j = 3056: u = 224419 + 3056*262144 = 801336483, B = 461569814290, arrivals 123/169. -/
theorem cell17_arrivals :
    iter 123 461569814290 = 1 ∧ iter 169 4154128328609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461569814290 ↔ P 4154128328609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 168, value 2. -/
theorem cell17_meet : iter 168 461569814290 = iter 168 4154128328609 := by
  decide +kernel
/-- Cell 18 at j = 3056: u = 93347 + 3056*524288 = 1602317475, B = 922934865682, arrivals 219/200. -/
theorem cell18_arrivals :
    iter 219 922934865682 = 1 ∧ iter 200 8306413791137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 922934865682 ↔ P 8306413791137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 922934865682 ≠ iter k 8306413791137 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3056: u = 409824419 + 3056*452984832 = 1384731471011, B = 797605327302418, arrivals 278/278. -/
theorem cell28_arrivals :
    iter 278 797605327302418 = 1 ∧ iter 278 7178447945721761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 797605327302418 ↔ P 7178447945721761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 260, value 101. -/
theorem cell28_meet : iter 260 797605327302418 = iter 260 7178447945721761 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3056: [10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3605098258 ≠ iter k 32445884321 ∧
    iter k 7210692370 ≠ iter k 64896231329 ∧
    iter k 922934865682 ≠ iter k 8306413791137 :=
  ⟨cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3056
