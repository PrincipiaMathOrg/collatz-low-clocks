set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1633.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1633, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1633 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1633.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1633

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










/-- Cell 0 at j = 1633: u = 0 + 1633*2 = 3266, B = 1881298, arrivals 178/178. -/
theorem cell0_arrivals :
    iter 178 1881298 = 1 ∧ iter 178 16931681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1881298 ↔ P 16931681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 101, value 389. -/
theorem cell0_meet : iter 101 1881298 = iter 101 16931681 := by
  decide +kernel
/-- Cell 1 at j = 1633: u = 1 + 1633*4 = 6533, B = 3763090, arrivals 106/152. -/
theorem cell1_arrivals :
    iter 106 3763090 = 1 ∧ iter 152 33867809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3763090 ↔ P 33867809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 151, value 2. -/
theorem cell1_meet : iter 151 3763090 = iter 151 33867809 := by
  decide +kernel
/-- Cell 2 at j = 1633: u = 7 + 1633*8 = 13071, B = 7528978, arrivals 77/107. -/
theorem cell2_arrivals :
    iter 77 7528978 = 1 ∧ iter 107 67760801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7528978 ↔ P 67760801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 106, value 2. -/
theorem cell2_meet : iter 106 7528978 = iter 106 67760801 := by
  decide +kernel
/-- Cell 3 at j = 1633: u = 11 + 1633*16 = 26139, B = 15056146, arrivals 105/124. -/
theorem cell3_arrivals :
    iter 105 15056146 = 1 ∧ iter 124 135505313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15056146 ↔ P 135505313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15056146 ≠ iter k 135505313 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1633: u = 19 + 1633*32 = 52275, B = 30110482, arrivals 63/63. -/
theorem cell4_arrivals :
    iter 63 30110482 = 1 ∧ iter 63 270994337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30110482 ↔ P 270994337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 35, value 339509. -/
theorem cell4_meet : iter 35 30110482 = iter 35 270994337 := by
  decide +kernel
/-- Cell 5 at j = 1633: u = 3 + 1633*64 = 104515, B = 60200722, arrivals 183/202. -/
theorem cell5_arrivals :
    iter 183 60200722 = 1 ∧ iter 202 541806497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60200722 ↔ P 541806497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 60200722 ≠ iter k 541806497 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1633: u = 99 + 1633*128 = 209123, B = 120454930, arrivals 119/111. -/
theorem cell6_arrivals :
    iter 119 120454930 = 1 ∧ iter 111 1084094369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120454930 ↔ P 1084094369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 118, value 2. -/
theorem cell6_meet : iter 118 120454930 = iter 118 1084094369 := by
  decide +kernel
/-- Cell 7 at j = 1633: u = 35 + 1633*256 = 418083, B = 240815890, arrivals 128/128. -/
theorem cell7_arrivals :
    iter 128 240815890 = 1 ∧ iter 128 2167343009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240815890 ↔ P 2167343009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 36163172. -/
theorem cell7_meet : iter 17 240815890 = iter 17 2167343009 := by
  decide +kernel
/-- Cell 8 at j = 1633: u = 419 + 1633*512 = 836515, B = 481832722, arrivals 113/186. -/
theorem cell8_arrivals :
    iter 113 481832722 = 1 ∧ iter 186 4336494497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481832722 ↔ P 4336494497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 481832722 ≠ iter k 4336494497 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1633: u = 675 + 1633*1024 = 1672867, B = 963571474, arrivals 187/187. -/
theorem cell9_arrivals :
    iter 187 963571474 = 1 ∧ iter 187 8672143265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 963571474 ↔ P 8672143265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 61044860. -/
theorem cell9_meet : iter 23 963571474 = iter 23 8672143265 := by
  decide +kernel
/-- Cell 10 at j = 1633: u = 163 + 1633*2048 = 3344547, B = 1926459154, arrivals 123/188. -/
theorem cell10_arrivals :
    iter 123 1926459154 = 1 ∧ iter 188 17338132385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1926459154 ↔ P 17338132385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1926459154 ≠ iter k 17338132385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1633: u = 1187 + 1633*4096 = 6689955, B = 3853414162, arrivals 116/132. -/
theorem cell11_arrivals :
    iter 116 3853414162 = 1 ∧ iter 132 34680727457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3853414162 ↔ P 34680727457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 131, value 2. -/
theorem cell11_meet : iter 131 3853414162 = iter 131 34680727457 := by
  decide +kernel
/-- Cell 12 at j = 1633: u = 7331 + 1633*8192 = 13384867, B = 7709683474, arrivals 117/228. -/
theorem cell12_arrivals :
    iter 117 7709683474 = 1 ∧ iter 228 69387151265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7709683474 ↔ P 69387151265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7709683474 ≠ iter k 69387151265 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1633: u = 3235 + 1633*16384 = 26758307, B = 15412784914, arrivals 134/210. -/
theorem cell13_arrivals :
    iter 134 15412784914 = 1 ∧ iter 210 138715064225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15412784914 ↔ P 138715064225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 209, value 2. -/
theorem cell13_meet : iter 209 15412784914 = iter 209 138715064225 := by
  decide +kernel
/-- Cell 14 at j = 1633: u = 11427 + 1633*32768 = 53521571, B = 30828424978, arrivals 192/176. -/
theorem cell14_arrivals :
    iter 192 30828424978 = 1 ∧ iter 176 277455824801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30828424978 ↔ P 277455824801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 191, value 2. -/
theorem cell14_meet : iter 191 30828424978 = iter 191 277455824801 := by
  decide +kernel
/-- Cell 16 at j = 1633: u = 27811 + 1633*131072 = 214068387, B = 123303390994, arrivals 137/137. -/
theorem cell16_arrivals :
    iter 137 123303390994 = 1 ∧ iter 137 1109730518945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123303390994 ↔ P 1109730518945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 43446800. -/
theorem cell16_meet : iter 40 123303390994 = iter 40 1109730518945 := by
  decide +kernel
/-- Cell 17 at j = 1633: u = 224419 + 1633*262144 = 428305571, B = 246704008978, arrivals 138/119. -/
theorem cell17_arrivals :
    iter 138 246704008978 = 1 ∧ iter 119 2220336080801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246704008978 ↔ P 2220336080801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 246704008978 ≠ iter k 2220336080801 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1633: u = 93347 + 1633*524288 = 856255651, B = 493203255058, arrivals 123/196. -/
theorem cell18_arrivals :
    iter 123 493203255058 = 1 ∧ iter 196 4438829295521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493203255058 ↔ P 4438829295521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 493203255058 ≠ iter k 4438829295521 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1633: u = 409824419 + 1633*452984832 = 740134055075, B = 426317215723282, arrivals 147/239. -/
theorem cell28_arrivals :
    iter 147 426317215723282 = 1 ∧ iter 239 3836854941509537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426317215723282 ↔ P 3836854941509537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 238, value 2. -/
theorem cell28_meet : iter 238 426317215723282 = iter 238 3836854941509537 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1633: [3, 5, 8, 10, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15056146 ≠ iter k 135505313 ∧
    iter k 60200722 ≠ iter k 541806497 ∧
    iter k 481832722 ≠ iter k 4336494497 ∧
    iter k 1926459154 ≠ iter k 17338132385 ∧
    iter k 7709683474 ≠ iter k 69387151265 ∧
    iter k 246704008978 ≠ iter k 2220336080801 ∧
    iter k 493203255058 ≠ iter k 4438829295521 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1633
