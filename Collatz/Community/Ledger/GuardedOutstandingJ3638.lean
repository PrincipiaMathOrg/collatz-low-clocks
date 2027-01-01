set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3638.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3638, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3638 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3638.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3638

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










/-- Cell 0 at j = 3638: u = 0 + 3638*2 = 7276, B = 4191058, arrivals 92/111. -/
theorem cell0_arrivals :
    iter 92 4191058 = 1 ∧ iter 111 37719521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4191058 ↔ P 37719521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4191058 ≠ iter k 37719521 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3638: u = 1 + 3638*4 = 14553, B = 8382610, arrivals 55/158. -/
theorem cell1_arrivals :
    iter 55 8382610 = 1 ∧ iter 158 75443489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8382610 ↔ P 75443489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8382610 ≠ iter k 75443489 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3638: u = 7 + 3638*8 = 29111, B = 16768018, arrivals 151/121. -/
theorem cell2_arrivals :
    iter 151 16768018 = 1 ∧ iter 121 150912161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16768018 ↔ P 150912161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 16768018 = iter 150 150912161 := by
  decide +kernel
/-- Cell 3 at j = 3638: u = 11 + 3638*16 = 58219, B = 33534226, arrivals 122/198. -/
theorem cell3_arrivals :
    iter 122 33534226 = 1 ∧ iter 198 301808033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33534226 ↔ P 301808033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 197, value 2. -/
theorem cell3_meet : iter 197 33534226 = iter 197 301808033 := by
  decide +kernel
/-- Cell 4 at j = 3638: u = 19 + 3638*32 = 116435, B = 67066642, arrivals 191/180. -/
theorem cell4_arrivals :
    iter 191 67066642 = 1 ∧ iter 180 603599777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67066642 ↔ P 603599777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67066642 ≠ iter k 603599777 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3638: u = 3 + 3638*64 = 232835, B = 134113042, arrivals 62/200. -/
theorem cell5_arrivals :
    iter 62 134113042 = 1 ∧ iter 200 1207017377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134113042 ↔ P 1207017377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 199, value 2. -/
theorem cell5_meet : iter 199 134113042 = iter 199 1207017377 := by
  decide +kernel
/-- Cell 6 at j = 3638: u = 99 + 3638*128 = 465763, B = 268279570, arrivals 155/163. -/
theorem cell6_arrivals :
    iter 155 268279570 = 1 ∧ iter 163 2414516129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268279570 ↔ P 2414516129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 268279570 = iter 162 2414516129 := by
  decide +kernel
/-- Cell 7 at j = 3638: u = 35 + 3638*256 = 931363, B = 536465170, arrivals 202/202. -/
theorem cell7_arrivals :
    iter 202 536465170 = 1 ∧ iter 202 4828186529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536465170 ↔ P 4828186529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 84, value 81938. -/
theorem cell7_meet : iter 84 536465170 = iter 84 4828186529 := by
  decide +kernel
/-- Cell 8 at j = 3638: u = 419 + 3638*512 = 1863075, B = 1073131282, arrivals 203/184. -/
theorem cell8_arrivals :
    iter 203 1073131282 = 1 ∧ iter 184 9658181537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1073131282 ↔ P 9658181537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1073131282 ≠ iter k 9658181537 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3638: u = 675 + 3638*1024 = 3725987, B = 2146168594, arrivals 112/204. -/
theorem cell9_arrivals :
    iter 112 2146168594 = 1 ∧ iter 204 19315517345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2146168594 ↔ P 19315517345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 203, value 2. -/
theorem cell9_meet : iter 203 2146168594 = iter 203 19315517345 := by
  decide +kernel
/-- Cell 10 at j = 3638: u = 163 + 3638*2048 = 7450787, B = 4291653394, arrivals 102/102. -/
theorem cell10_arrivals :
    iter 102 4291653394 = 1 ∧ iter 102 38624880545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4291653394 ↔ P 38624880545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 87, value 38. -/
theorem cell10_meet : iter 87 4291653394 = iter 87 38624880545 := by
  decide +kernel
/-- Cell 11 at j = 3638: u = 1187 + 3638*4096 = 14902435, B = 8583802642, arrivals 103/103. -/
theorem cell11_arrivals :
    iter 103 8583802642 = 1 ∧ iter 103 77254223777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8583802642 ↔ P 77254223777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 80, value 119. -/
theorem cell11_meet : iter 80 8583802642 = iter 80 77254223777 := by
  decide +kernel
/-- Cell 12 at j = 3638: u = 7331 + 3638*8192 = 29809827, B = 17170460434, arrivals 188/131. -/
theorem cell12_arrivals :
    iter 188 17170460434 = 1 ∧ iter 131 154534143905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17170460434 ↔ P 154534143905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17170460434 ≠ iter k 154534143905 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3638: u = 3235 + 3638*16384 = 59608227, B = 34334338834, arrivals 105/170. -/
theorem cell13_arrivals :
    iter 105 34334338834 = 1 ∧ iter 170 309009049505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34334338834 ↔ P 309009049505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34334338834 ≠ iter k 309009049505 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3638: u = 11427 + 3638*32768 = 119221411, B = 68671532818, arrivals 209/185. -/
theorem cell14_arrivals :
    iter 209 68671532818 = 1 ∧ iter 185 618043795361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68671532818 ↔ P 618043795361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 68671532818 = iter 208 618043795361 := by
  decide +kernel
/-- Cell 16 at j = 3638: u = 27811 + 3638*131072 = 476867747, B = 274675822354, arrivals 173/173. -/
theorem cell16_arrivals :
    iter 173 274675822354 = 1 ∧ iter 173 2472082401185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274675822354 ↔ P 2472082401185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 72, value 2910080. -/
theorem cell16_meet : iter 72 274675822354 = iter 72 2472082401185 := by
  decide +kernel
/-- Cell 17 at j = 3638: u = 224419 + 3638*262144 = 953904291, B = 549448871698, arrivals 193/212. -/
theorem cell17_arrivals :
    iter 193 549448871698 = 1 ∧ iter 212 4945039845281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549448871698 ↔ P 4945039845281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 549448871698 ≠ iter k 4945039845281 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3638: u = 93347 + 3638*524288 = 1907453091, B = 1098692980498, arrivals 175/194. -/
theorem cell18_arrivals :
    iter 175 1098692980498 = 1 ∧ iter 194 9888236824481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1098692980498 ↔ P 9888236824481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1098692980498 ≠ iter k 9888236824481 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3638: u = 409824419 + 3638*452984832 = 1648368643235, B = 949460338503442, arrivals 264/264. -/
theorem cell28_arrivals :
    iter 264 949460338503442 = 1 ∧ iter 264 8545143046530977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 949460338503442 ↔ P 8545143046530977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 153, value 1874. -/
theorem cell28_meet : iter 153 949460338503442 = iter 153 8545143046530977 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3638: [0, 1, 4, 8, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4191058 ≠ iter k 37719521 ∧
    iter k 8382610 ≠ iter k 75443489 ∧
    iter k 67066642 ≠ iter k 603599777 ∧
    iter k 1073131282 ≠ iter k 9658181537 ∧
    iter k 17170460434 ≠ iter k 154534143905 ∧
    iter k 34334338834 ≠ iter k 309009049505 ∧
    iter k 549448871698 ≠ iter k 4945039845281 ∧
    iter k 1098692980498 ≠ iter k 9888236824481 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3638
