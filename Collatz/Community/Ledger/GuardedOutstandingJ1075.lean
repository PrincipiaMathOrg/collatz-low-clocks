set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1075.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1075, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1075 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1075.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1075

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










/-- Cell 0 at j = 1075: u = 0 + 1075*2 = 2150, B = 1238482, arrivals 95/95. -/
theorem cell0_arrivals :
    iter 95 1238482 = 1 ∧ iter 95 11146337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1238482 ↔ P 11146337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 80, value 38. -/
theorem cell0_meet : iter 80 1238482 = iter 80 11146337 := by
  decide +kernel
/-- Cell 1 at j = 1075: u = 1 + 1075*4 = 4301, B = 2477458, arrivals 134/123. -/
theorem cell1_arrivals :
    iter 134 2477458 = 1 ∧ iter 123 22297121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2477458 ↔ P 22297121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2477458 ≠ iter k 22297121 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1075: u = 7 + 1075*8 = 8607, B = 4957714, arrivals 97/97. -/
theorem cell2_arrivals :
    iter 97 4957714 = 1 ∧ iter 97 44619425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4957714 ↔ P 44619425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 82, value 38. -/
theorem cell2_meet : iter 82 4957714 = iter 82 44619425 := by
  decide +kernel
/-- Cell 3 at j = 1075: u = 11 + 1075*16 = 17211, B = 9913618, arrivals 125/125. -/
theorem cell3_arrivals :
    iter 125 9913618 = 1 ∧ iter 125 89222561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9913618 ↔ P 89222561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 41, value 141473. -/
theorem cell3_meet : iter 41 9913618 = iter 41 89222561 := by
  decide +kernel
/-- Cell 4 at j = 1075: u = 19 + 1075*32 = 34419, B = 19825426, arrivals 126/129. -/
theorem cell4_arrivals :
    iter 126 19825426 = 1 ∧ iter 129 178428833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19825426 ↔ P 178428833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 19825426 ≠ iter k 178428833 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1075: u = 3 + 1075*64 = 68803, B = 39630610, arrivals 222/157. -/
theorem cell5_arrivals :
    iter 222 39630610 = 1 ∧ iter 157 356675489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39630610 ↔ P 356675489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 39630610 ≠ iter k 356675489 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1075: u = 99 + 1075*128 = 137699, B = 79314706, arrivals 101/112. -/
theorem cell6_arrivals :
    iter 101 79314706 = 1 ∧ iter 112 713832353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79314706 ↔ P 713832353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 79314706 ≠ iter k 713832353 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1075: u = 35 + 1075*256 = 275235, B = 158535442, arrivals 224/224. -/
theorem cell7_arrivals :
    iter 224 158535442 = 1 ∧ iter 224 1426818977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158535442 ↔ P 1426818977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 53566130. -/
theorem cell7_meet : iter 19 158535442 = iter 19 1426818977 := by
  decide +kernel
/-- Cell 8 at j = 1075: u = 419 + 1075*512 = 550819, B = 317271826, arrivals 206/187. -/
theorem cell8_arrivals :
    iter 206 317271826 = 1 ∧ iter 187 2855446433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317271826 ↔ P 2855446433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 317271826 ≠ iter k 2855446433 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1075: u = 675 + 1075*1024 = 1101475, B = 634449682, arrivals 104/153. -/
theorem cell9_arrivals :
    iter 104 634449682 = 1 ∧ iter 153 5710047137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 634449682 ↔ P 5710047137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 634449682 ≠ iter k 5710047137 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1075: u = 163 + 1075*2048 = 2201763, B = 1268215570, arrivals 105/105. -/
theorem cell10_arrivals :
    iter 105 1268215570 = 1 ∧ iter 105 11413940129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1268215570 ↔ P 11413940129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 90, value 38. -/
theorem cell10_meet : iter 90 1268215570 = iter 90 11413940129 := by
  decide +kernel
/-- Cell 11 at j = 1075: u = 1187 + 1075*4096 = 4404387, B = 2536926994, arrivals 228/209. -/
theorem cell11_arrivals :
    iter 228 2536926994 = 1 ∧ iter 209 22832342945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2536926994 ↔ P 22832342945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2536926994 ≠ iter k 22832342945 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1075: u = 7331 + 1075*8192 = 8813731, B = 5076709138, arrivals 248/210. -/
theorem cell12_arrivals :
    iter 248 5076709138 = 1 ∧ iter 210 45690382241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5076709138 ↔ P 45690382241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 247, value 2. -/
theorem cell12_meet : iter 247 5076709138 = iter 247 45690382241 := by
  decide +kernel
/-- Cell 13 at j = 1075: u = 3235 + 1075*16384 = 17616035, B = 10146836242, arrivals 122/108. -/
theorem cell13_arrivals :
    iter 122 10146836242 = 1 ∧ iter 108 91321526177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10146836242 ↔ P 91321526177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 121, value 2. -/
theorem cell13_meet : iter 121 10146836242 = iter 121 91321526177 := by
  decide +kernel
/-- Cell 14 at j = 1075: u = 11427 + 1075*32768 = 35237027, B = 20296527634, arrivals 231/212. -/
theorem cell14_arrivals :
    iter 231 20296527634 = 1 ∧ iter 212 182668748705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20296527634 ↔ P 182668748705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 20296527634 ≠ iter k 182668748705 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1075: u = 27811 + 1075*131072 = 140930211, B = 81175801618, arrivals 149/195. -/
theorem cell16_arrivals :
    iter 149 81175801618 = 1 ∧ iter 195 730582214561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81175801618 ↔ P 730582214561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 194, value 2. -/
theorem cell16_meet : iter 194 81175801618 = iter 194 730582214561 := by
  decide +kernel
/-- Cell 17 at j = 1075: u = 224419 + 1075*262144 = 282029219, B = 162448830226, arrivals 215/215. -/
theorem cell17_arrivals :
    iter 215 162448830226 = 1 ∧ iter 215 1462039472033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162448830226 ↔ P 1462039472033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 87, value 1033814. -/
theorem cell17_meet : iter 87 162448830226 = iter 87 1462039472033 := by
  decide +kernel
/-- Cell 18 at j = 1075: u = 93347 + 1075*524288 = 563702947, B = 324692897554, arrivals 113/224. -/
theorem cell18_arrivals :
    iter 113 324692897554 = 1 ∧ iter 224 2922236077985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324692897554 ↔ P 2922236077985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 324692897554 ≠ iter k 2922236077985 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1075: u = 409824419 + 1075*452984832 = 487368518819, B = 280724266839826, arrivals 286/202. -/
theorem cell28_arrivals :
    iter 286 280724266839826 = 1 ∧ iter 202 2526518401558433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280724266839826 ↔ P 2526518401558433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 285, value 2. -/
theorem cell28_meet : iter 285 280724266839826 = iter 285 2526518401558433 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1075: [1, 4, 5, 6, 8, 9, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2477458 ≠ iter k 22297121 ∧
    iter k 19825426 ≠ iter k 178428833 ∧
    iter k 39630610 ≠ iter k 356675489 ∧
    iter k 79314706 ≠ iter k 713832353 ∧
    iter k 317271826 ≠ iter k 2855446433 ∧
    iter k 634449682 ≠ iter k 5710047137 ∧
    iter k 2536926994 ≠ iter k 22832342945 ∧
    iter k 20296527634 ≠ iter k 182668748705 ∧
    iter k 324692897554 ≠ iter k 2922236077985 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1075
