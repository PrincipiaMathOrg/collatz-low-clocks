set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 647.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 647, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 647 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 647.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ647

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










/-- Cell 0 at j = 647: u = 0 + 647*2 = 1294, B = 745426, arrivals 156/107. -/
theorem cell0_arrivals :
    iter 156 745426 = 1 ∧ iter 107 6708833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 745426 ↔ P 6708833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 745426 ≠ iter k 6708833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 647: u = 1 + 647*4 = 2589, B = 1491346, arrivals 100/84. -/
theorem cell1_arrivals :
    iter 100 1491346 = 1 ∧ iter 84 13422113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1491346 ↔ P 13422113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 99, value 2. -/
theorem cell1_meet : iter 99 1491346 = iter 99 13422113 := by
  decide +kernel
/-- Cell 2 at j = 647: u = 7 + 647*8 = 5183, B = 2985490, arrivals 109/93. -/
theorem cell2_arrivals :
    iter 109 2985490 = 1 ∧ iter 93 26869409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2985490 ↔ P 26869409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 108, value 2. -/
theorem cell2_meet : iter 108 2985490 = iter 108 26869409 := by
  decide +kernel
/-- Cell 3 at j = 647: u = 11 + 647*16 = 10363, B = 5969170, arrivals 167/148. -/
theorem cell3_arrivals :
    iter 167 5969170 = 1 ∧ iter 148 53722529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5969170 ↔ P 53722529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5969170 ≠ iter k 53722529 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 647: u = 19 + 647*32 = 20723, B = 11936530, arrivals 141/187. -/
theorem cell4_arrivals :
    iter 141 11936530 = 1 ∧ iter 187 107428769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11936530 ↔ P 107428769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 186, value 2. -/
theorem cell4_meet : iter 186 11936530 = iter 186 107428769 := by
  decide +kernel
/-- Cell 5 at j = 647: u = 3 + 647*64 = 41411, B = 23852818, arrivals 272/142. -/
theorem cell5_arrivals :
    iter 272 23852818 = 1 ∧ iter 142 214675361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23852818 ↔ P 214675361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 271, value 2. -/
theorem cell5_meet : iter 271 23852818 = iter 271 214675361 := by
  decide +kernel
/-- Cell 6 at j = 647: u = 99 + 647*128 = 82915, B = 47759122, arrivals 113/113. -/
theorem cell6_arrivals :
    iter 113 47759122 = 1 ∧ iter 113 429832097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47759122 ↔ P 429832097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 2269253. -/
theorem cell6_meet : iter 25 47759122 = iter 25 429832097 := by
  decide +kernel
/-- Cell 7 at j = 647: u = 35 + 647*256 = 165667, B = 95424274, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 95424274 = 1 ∧ iter 98 858818465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95424274 ↔ P 858818465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 29, value 850133. -/
theorem cell7_meet : iter 29 95424274 = iter 29 858818465 := by
  decide +kernel
/-- Cell 8 at j = 647: u = 419 + 647*512 = 331683, B = 191049490, arrivals 153/145. -/
theorem cell8_arrivals :
    iter 153 191049490 = 1 ∧ iter 145 1719445409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191049490 ↔ P 1719445409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 152, value 2. -/
theorem cell8_meet : iter 152 191049490 = iter 152 1719445409 := by
  decide +kernel
/-- Cell 9 at j = 647: u = 675 + 647*1024 = 663203, B = 382005010, arrivals 116/173. -/
theorem cell9_arrivals :
    iter 116 382005010 = 1 ∧ iter 173 3438045089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382005010 ↔ P 3438045089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 382005010 ≠ iter k 3438045089 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 647: u = 163 + 647*2048 = 1325219, B = 763326226, arrivals 117/174. -/
theorem cell10_arrivals :
    iter 117 763326226 = 1 ∧ iter 174 6869936033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 763326226 ↔ P 6869936033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 763326226 ≠ iter k 6869936033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 647: u = 1187 + 647*4096 = 2651299, B = 1527148306, arrivals 118/194. -/
theorem cell11_arrivals :
    iter 118 1527148306 = 1 ∧ iter 194 13744334753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1527148306 ↔ P 13744334753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 193, value 2. -/
theorem cell11_meet : iter 193 1527148306 = iter 193 13744334753 := by
  decide +kernel
/-- Cell 12 at j = 647: u = 7331 + 647*8192 = 5307555, B = 3057151762, arrivals 195/171. -/
theorem cell12_arrivals :
    iter 195 3057151762 = 1 ∧ iter 171 27514365857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3057151762 ↔ P 27514365857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 194, value 2. -/
theorem cell12_meet : iter 194 3057151762 = iter 194 27514365857 := by
  decide +kernel
/-- Cell 13 at j = 647: u = 3235 + 647*16384 = 10603683, B = 6107721490, arrivals 158/123. -/
theorem cell13_arrivals :
    iter 158 6107721490 = 1 ∧ iter 123 54969493409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6107721490 ↔ P 54969493409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6107721490 ≠ iter k 54969493409 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 647: u = 11427 + 647*32768 = 21212323, B = 12218298130, arrivals 159/189. -/
theorem cell14_arrivals :
    iter 159 12218298130 = 1 ∧ iter 189 109964683169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12218298130 ↔ P 109964683169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 188, value 2. -/
theorem cell14_meet : iter 188 12218298130 = iter 188 109964683169 := by
  decide +kernel
/-- Cell 16 at j = 647: u = 27811 + 647*131072 = 84831395, B = 48862883602, arrivals 99/99. -/
theorem cell16_arrivals :
    iter 99 48862883602 = 1 ∧ iter 99 439765952417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48862883602 ↔ P 439765952417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 108829541. -/
theorem cell16_meet : iter 31 48862883602 = iter 31 439765952417 := by
  decide +kernel
/-- Cell 17 at j = 647: u = 224419 + 647*262144 = 169831587, B = 97822994194, arrivals 246/292. -/
theorem cell17_arrivals :
    iter 246 97822994194 = 1 ∧ iter 292 880406947745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97822994194 ↔ P 880406947745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 291, value 2. -/
theorem cell17_meet : iter 291 97822994194 = iter 291 880406947745 := by
  decide +kernel
/-- Cell 18 at j = 647: u = 93347 + 647*524288 = 339307683, B = 195441225490, arrivals 101/220. -/
theorem cell18_arrivals :
    iter 101 195441225490 = 1 ∧ iter 220 1758971029409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195441225490 ↔ P 1758971029409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 195441225490 ≠ iter k 1758971029409 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 647: u = 409824419 + 647*452984832 = 293491010723, B = 169050822176530, arrivals 290/198. -/
theorem cell28_arrivals :
    iter 290 169050822176530 = 1 ∧ iter 198 1521457399588769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169050822176530 ↔ P 1521457399588769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 289, value 2. -/
theorem cell28_meet : iter 289 169050822176530 = iter 289 1521457399588769 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 647: [0, 3, 9, 10, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 745426 ≠ iter k 6708833 ∧
    iter k 5969170 ≠ iter k 53722529 ∧
    iter k 382005010 ≠ iter k 3438045089 ∧
    iter k 763326226 ≠ iter k 6869936033 ∧
    iter k 6107721490 ≠ iter k 54969493409 ∧
    iter k 195441225490 ≠ iter k 1758971029409 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ647
