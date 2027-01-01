set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 121.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 121, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 121 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 121.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ121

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










/-- Cell 0 at j = 121: u = 0 + 121*2 = 242, B = 139474, arrivals 76/87. -/
theorem cell0_arrivals :
    iter 76 139474 = 1 ∧ iter 87 1255265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139474 ↔ P 1255265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 139474 ≠ iter k 1255265 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 121: u = 1 + 121*4 = 485, B = 279442, arrivals 88/77. -/
theorem cell1_arrivals :
    iter 88 279442 = 1 ∧ iter 77 2514977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279442 ↔ P 2514977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 279442 ≠ iter k 2514977 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 121: u = 7 + 121*8 = 975, B = 561682, arrivals 97/73. -/
theorem cell2_arrivals :
    iter 97 561682 = 1 ∧ iter 73 5055137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561682 ↔ P 5055137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 96, value 2. -/
theorem cell2_meet : iter 96 561682 = iter 96 5055137 := by
  decide +kernel
/-- Cell 3 at j = 121: u = 11 + 121*16 = 1947, B = 1121554, arrivals 74/74. -/
theorem cell3_arrivals :
    iter 74 1121554 = 1 ∧ iter 74 10093985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1121554 ↔ P 10093985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 96032. -/
theorem cell3_meet : iter 40 1121554 = iter 40 10093985 := by
  decide +kernel
/-- Cell 4 at j = 121: u = 19 + 121*32 = 3891, B = 2241298, arrivals 110/110. -/
theorem cell4_arrivals :
    iter 110 2241298 = 1 ∧ iter 110 20171681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2241298 ↔ P 20171681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 29, value 539129. -/
theorem cell4_meet : iter 29 2241298 = iter 29 20171681 := by
  decide +kernel
/-- Cell 5 at j = 121: u = 3 + 121*64 = 7747, B = 4462354, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 4462354 = 1 ∧ iter 111 40161185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4462354 ↔ P 40161185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 357797. -/
theorem cell5_meet : iter 29 4462354 = iter 29 40161185 := by
  decide +kernel
/-- Cell 6 at j = 121: u = 99 + 121*128 = 15587, B = 8978194, arrivals 77/77. -/
theorem cell6_arrivals :
    iter 77 8978194 = 1 ∧ iter 77 80803745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8978194 ↔ P 80803745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 1011188. -/
theorem cell6_meet : iter 19 8978194 = iter 19 80803745 := by
  decide +kernel
/-- Cell 7 at j = 121: u = 35 + 121*256 = 31011, B = 17862418, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 17862418 = 1 ∧ iter 110 160761761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17862418 ↔ P 160761761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 2682389. -/
theorem cell7_meet : iter 17 17862418 = iter 17 160761761 := by
  decide +kernel
/-- Cell 8 at j = 121: u = 419 + 121*512 = 62371, B = 35925778, arrivals 79/57. -/
theorem cell8_arrivals :
    iter 79 35925778 = 1 ∧ iter 57 323332001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35925778 ↔ P 323332001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 78, value 2. -/
theorem cell8_meet : iter 78 35925778 = iter 78 323332001 := by
  decide +kernel
/-- Cell 9 at j = 121: u = 675 + 121*1024 = 124579, B = 71757586, arrivals 188/188. -/
theorem cell9_arrivals :
    iter 188 71757586 = 1 ∧ iter 188 645818273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71757586 ↔ P 645818273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 80, value 19487. -/
theorem cell9_meet : iter 80 71757586 = iter 80 645818273 := by
  decide +kernel
/-- Cell 10 at j = 121: u = 163 + 121*2048 = 247971, B = 142831378, arrivals 170/143. -/
theorem cell10_arrivals :
    iter 170 142831378 = 1 ∧ iter 143 1285482401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142831378 ↔ P 1285482401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 142831378 ≠ iter k 1285482401 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 121: u = 1187 + 121*4096 = 496803, B = 286158610, arrivals 87/87. -/
theorem cell11_arrivals :
    iter 87 286158610 = 1 ∧ iter 87 2575427489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286158610 ↔ P 2575427489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 4532231. -/
theorem cell11_meet : iter 25 286158610 = iter 25 2575427489 := by
  decide +kernel
/-- Cell 12 at j = 121: u = 7331 + 121*8192 = 998563, B = 575172370, arrivals 83/153. -/
theorem cell12_arrivals :
    iter 83 575172370 = 1 ∧ iter 153 5176551329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575172370 ↔ P 5176551329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 575172370 = iter 152 5176551329 := by
  decide +kernel
/-- Cell 13 at j = 121: u = 3235 + 121*16384 = 1985699, B = 1143762706, arrivals 119/200. -/
theorem cell13_arrivals :
    iter 119 1143762706 = 1 ∧ iter 200 10293864353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1143762706 ↔ P 10293864353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1143762706 ≠ iter k 10293864353 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 121: u = 11427 + 121*32768 = 3976355, B = 2290380562, arrivals 155/155. -/
theorem cell14_arrivals :
    iter 155 2290380562 = 1 ∧ iter 155 20613425057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2290380562 ↔ P 20613425057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 51, value 861806. -/
theorem cell14_meet : iter 51 2290380562 = iter 51 20613425057 := by
  decide +kernel
/-- Cell 16 at j = 121: u = 27811 + 121*131072 = 15887523, B = 9151213330, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 9151213330 = 1 ∧ iter 149 82360919969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9151213330 ↔ P 82360919969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 6793994. -/
theorem cell16_meet : iter 31 9151213330 = iter 31 82360919969 := by
  decide +kernel
/-- Cell 17 at j = 121: u = 224419 + 121*262144 = 31943843, B = 18399653650, arrivals 120/120. -/
theorem cell17_arrivals :
    iter 120 18399653650 = 1 ∧ iter 120 165596882849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18399653650 ↔ P 165596882849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 97, value 344. -/
theorem cell17_meet : iter 97 18399653650 = iter 97 165596882849 := by
  decide +kernel
/-- Cell 18 at j = 121: u = 93347 + 121*524288 = 63532195, B = 36594544402, arrivals 94/281. -/
theorem cell18_arrivals :
    iter 94 36594544402 = 1 ∧ iter 281 329350899617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36594544402 ↔ P 329350899617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 36594544402 ≠ iter k 329350899617 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 121: u = 409824419 + 121*452984832 = 55220989091, B = 31807289716498, arrivals 175/210. -/
theorem cell28_arrivals :
    iter 175 31807289716498 = 1 ∧ iter 210 286265607448481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31807289716498 ↔ P 286265607448481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 31807289716498 ≠ iter k 286265607448481 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 121: [0, 1, 10, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 139474 ≠ iter k 1255265 ∧
    iter k 279442 ≠ iter k 2514977 ∧
    iter k 142831378 ≠ iter k 1285482401 ∧
    iter k 1143762706 ≠ iter k 10293864353 ∧
    iter k 36594544402 ≠ iter k 329350899617 ∧
    iter k 31807289716498 ≠ iter k 286265607448481 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell10_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ121
