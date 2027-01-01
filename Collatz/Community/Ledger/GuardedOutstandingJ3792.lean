set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3792.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3792, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3792 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3792.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3792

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










/-- Cell 0 at j = 3792: u = 0 + 3792*2 = 7584, B = 4368466, arrivals 65/130. -/
theorem cell0_arrivals :
    iter 65 4368466 = 1 ∧ iter 130 39316193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4368466 ↔ P 39316193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4368466 ≠ iter k 39316193 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3792: u = 1 + 3792*4 = 15169, B = 8737426, arrivals 66/139. -/
theorem cell1_arrivals :
    iter 66 8737426 = 1 ∧ iter 139 78636833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8737426 ↔ P 78636833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8737426 ≠ iter k 78636833 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3792: u = 7 + 3792*8 = 30343, B = 17477650, arrivals 116/102. -/
theorem cell2_arrivals :
    iter 116 17477650 = 1 ∧ iter 102 157298849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17477650 ↔ P 157298849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 17477650 = iter 115 157298849 := by
  decide +kernel
/-- Cell 3 at j = 3792: u = 11 + 3792*16 = 60683, B = 34953490, arrivals 95/117. -/
theorem cell3_arrivals :
    iter 95 34953490 = 1 ∧ iter 117 314581409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34953490 ↔ P 314581409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 34953490 = iter 116 314581409 := by
  decide +kernel
/-- Cell 4 at j = 3792: u = 19 + 3792*32 = 121363, B = 69905170, arrivals 96/134. -/
theorem cell4_arrivals :
    iter 96 69905170 = 1 ∧ iter 134 629146529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69905170 ↔ P 629146529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 69905170 = iter 133 629146529 := by
  decide +kernel
/-- Cell 5 at j = 3792: u = 3 + 3792*64 = 242691, B = 139790098, arrivals 135/189. -/
theorem cell5_arrivals :
    iter 135 139790098 = 1 ∧ iter 189 1258110881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139790098 ↔ P 1258110881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 188, value 2. -/
theorem cell5_meet : iter 188 139790098 = iter 188 1258110881 := by
  decide +kernel
/-- Cell 6 at j = 3792: u = 99 + 3792*128 = 485475, B = 279633682, arrivals 120/201. -/
theorem cell6_arrivals :
    iter 120 279633682 = 1 ∧ iter 201 2516703137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279633682 ↔ P 2516703137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 279633682 ≠ iter k 2516703137 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3792: u = 35 + 3792*256 = 970787, B = 559173394, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 559173394 = 1 ∧ iter 137 5032560545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559173394 ↔ P 5032560545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 55980479. -/
theorem cell7_meet : iter 16 559173394 = iter 16 5032560545 := by
  decide +kernel
/-- Cell 8 at j = 3792: u = 419 + 3792*512 = 1941923, B = 1118547730, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 1118547730 = 1 ∧ iter 108 10066929569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1118547730 ↔ P 10066929569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 83985806. -/
theorem cell8_meet : iter 18 1118547730 = iter 18 10066929569 := by
  decide +kernel
/-- Cell 9 at j = 3792: u = 675 + 3792*1024 = 3883683, B = 2237001490, arrivals 101/231. -/
theorem cell9_arrivals :
    iter 101 2237001490 = 1 ∧ iter 231 20133013409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2237001490 ↔ P 20133013409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 230, value 2. -/
theorem cell9_meet : iter 230 2237001490 = iter 230 20133013409 := by
  decide +kernel
/-- Cell 10 at j = 3792: u = 163 + 3792*2048 = 7766179, B = 4473319186, arrivals 102/140. -/
theorem cell10_arrivals :
    iter 102 4473319186 = 1 ∧ iter 140 40259872673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4473319186 ↔ P 40259872673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 4473319186 = iter 139 40259872673 := by
  decide +kernel
/-- Cell 11 at j = 3792: u = 1187 + 3792*4096 = 15533219, B = 8947134226, arrivals 149/125. -/
theorem cell11_arrivals :
    iter 149 8947134226 = 1 ∧ iter 125 80524208033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8947134226 ↔ P 80524208033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 148, value 2. -/
theorem cell11_meet : iter 148 8947134226 = iter 148 80524208033 := by
  decide +kernel
/-- Cell 12 at j = 3792: u = 7331 + 3792*8192 = 31071395, B = 17897123602, arrivals 150/234. -/
theorem cell12_arrivals :
    iter 150 17897123602 = 1 ∧ iter 234 161074112417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17897123602 ↔ P 161074112417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 233, value 2. -/
theorem cell12_meet : iter 233 17897123602 = iter 233 161074112417 := by
  decide +kernel
/-- Cell 13 at j = 3792: u = 3235 + 3792*16384 = 62131363, B = 35787665170, arrivals 159/105. -/
theorem cell13_arrivals :
    iter 159 35787665170 = 1 ∧ iter 105 322088986529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35787665170 ↔ P 322088986529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 2. -/
theorem cell13_meet : iter 158 35787665170 = iter 158 322088986529 := by
  decide +kernel
/-- Cell 14 at j = 3792: u = 11427 + 3792*32768 = 124267683, B = 71578185490, arrivals 106/128. -/
theorem cell14_arrivals :
    iter 106 71578185490 = 1 ∧ iter 128 644203669409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71578185490 ↔ P 644203669409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 127, value 2. -/
theorem cell14_meet : iter 127 71578185490 = iter 127 644203669409 := by
  decide +kernel
/-- Cell 16 at j = 3792: u = 27811 + 3792*131072 = 497052835, B = 286302433042, arrivals 192/246. -/
theorem cell16_arrivals :
    iter 192 286302433042 = 1 ∧ iter 246 2576721897377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286302433042 ↔ P 2576721897377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 245, value 2. -/
theorem cell16_meet : iter 245 286302433042 = iter 245 2576721897377 := by
  decide +kernel
/-- Cell 17 at j = 3792: u = 224419 + 3792*262144 = 994274467, B = 572702093074, arrivals 212/109. -/
theorem cell17_arrivals :
    iter 212 572702093074 = 1 ∧ iter 109 5154318837665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572702093074 ↔ P 5154318837665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 572702093074 ≠ iter k 5154318837665 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3792: u = 93347 + 3792*524288 = 1988193443, B = 1145199423250, arrivals 259/202. -/
theorem cell18_arrivals :
    iter 259 1145199423250 = 1 ∧ iter 202 10306794809249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1145199423250 ↔ P 10306794809249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1145199423250 ≠ iter k 10306794809249 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3792: u = 409824419 + 3792*452984832 = 1718128307363, B = 989641905041170, arrivals 310/310. -/
theorem cell28_arrivals :
    iter 310 989641905041170 = 1 ∧ iter 310 8906777145370529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 989641905041170 ↔ P 8906777145370529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 84, value 5598235181. -/
theorem cell28_meet : iter 84 989641905041170 = iter 84 8906777145370529 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3792: [0, 1, 6, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4368466 ≠ iter k 39316193 ∧
    iter k 8737426 ≠ iter k 78636833 ∧
    iter k 279633682 ≠ iter k 2516703137 ∧
    iter k 572702093074 ≠ iter k 5154318837665 ∧
    iter k 1145199423250 ≠ iter k 10306794809249 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3792
