set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3231.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3231, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3231 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3231.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3231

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










/-- Cell 0 at j = 3231: u = 0 + 3231*2 = 6462, B = 3722194, arrivals 95/98. -/
theorem cell0_arrivals :
    iter 95 3722194 = 1 ∧ iter 98 33499745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3722194 ↔ P 33499745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3722194 ≠ iter k 33499745 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3231: u = 1 + 3231*4 = 12925, B = 7444882, arrivals 161/96. -/
theorem cell1_arrivals :
    iter 161 7444882 = 1 ∧ iter 96 67003937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7444882 ↔ P 67003937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7444882 ≠ iter k 67003937 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3231: u = 7 + 3231*8 = 25855, B = 14892562, arrivals 97/162. -/
theorem cell2_arrivals :
    iter 97 14892562 = 1 ∧ iter 162 134033057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14892562 ↔ P 134033057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14892562 ≠ iter k 134033057 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3231: u = 11 + 3231*16 = 51707, B = 29783314, arrivals 79/79. -/
theorem cell3_arrivals :
    iter 79 29783314 = 1 ∧ iter 79 268049825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29783314 ↔ P 268049825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 1791038. -/
theorem cell3_meet : iter 31 29783314 = iter 31 268049825 := by
  decide +kernel
/-- Cell 4 at j = 3231: u = 19 + 3231*32 = 103411, B = 59564818, arrivals 99/156. -/
theorem cell4_arrivals :
    iter 99 59564818 = 1 ∧ iter 156 536083361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59564818 ↔ P 536083361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59564818 ≠ iter k 536083361 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3231: u = 3 + 3231*64 = 206787, B = 119109394, arrivals 165/100. -/
theorem cell5_arrivals :
    iter 165 119109394 = 1 ∧ iter 100 1071984545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119109394 ↔ P 1071984545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 119109394 ≠ iter k 1071984545 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3231: u = 99 + 3231*128 = 413667, B = 238272274, arrivals 177/101. -/
theorem cell6_arrivals :
    iter 177 238272274 = 1 ∧ iter 101 2144450465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238272274 ↔ P 2144450465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 176, value 2. -/
theorem cell6_meet : iter 176 238272274 = iter 176 2144450465 := by
  decide +kernel
/-- Cell 7 at j = 3231: u = 35 + 3231*256 = 827171, B = 476450578, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 476450578 = 1 ∧ iter 102 4288055201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476450578 ↔ P 4288055201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 107322428. -/
theorem cell7_meet : iter 18 476450578 = iter 18 4288055201 := by
  decide +kernel
/-- Cell 8 at j = 3231: u = 419 + 3231*512 = 1654691, B = 953102098, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 953102098 = 1 ∧ iter 141 8577918881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 953102098 ↔ P 8577918881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 38210231. -/
theorem cell8_meet : iter 30 953102098 = iter 30 8577918881 := by
  decide +kernel
/-- Cell 9 at j = 3231: u = 675 + 3231*1024 = 3309219, B = 1906110226, arrivals 169/161. -/
theorem cell9_arrivals :
    iter 169 1906110226 = 1 ∧ iter 161 17154992033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1906110226 ↔ P 17154992033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 1906110226 = iter 168 17154992033 := by
  decide +kernel
/-- Cell 10 at j = 3231: u = 163 + 3231*2048 = 6617251, B = 3811536658, arrivals 116/105. -/
theorem cell10_arrivals :
    iter 116 3811536658 = 1 ∧ iter 105 34303829921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3811536658 ↔ P 34303829921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3811536658 ≠ iter k 34303829921 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3231: u = 1187 + 3231*4096 = 13235363, B = 7623569170, arrivals 163/109. -/
theorem cell11_arrivals :
    iter 163 7623569170 = 1 ∧ iter 109 68612122529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7623569170 ↔ P 68612122529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 162, value 2. -/
theorem cell11_meet : iter 162 7623569170 = iter 162 68612122529 := by
  decide +kernel
/-- Cell 12 at j = 3231: u = 7331 + 3231*8192 = 26475683, B = 15249993490, arrivals 107/172. -/
theorem cell12_arrivals :
    iter 107 15249993490 = 1 ∧ iter 172 137249941409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15249993490 ↔ P 137249941409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15249993490 ≠ iter k 137249941409 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3231: u = 3235 + 3231*16384 = 52939939, B = 30493404946, arrivals 173/146. -/
theorem cell13_arrivals :
    iter 173 30493404946 = 1 ∧ iter 146 274440644513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30493404946 ↔ P 274440644513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30493404946 ≠ iter k 274440644513 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3231: u = 11427 + 3231*32768 = 105884835, B = 60989665042, arrivals 174/258. -/
theorem cell14_arrivals :
    iter 174 60989665042 = 1 ∧ iter 258 548906985377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60989665042 ↔ P 548906985377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 257, value 2. -/
theorem cell14_meet : iter 257 60989665042 = iter 257 548906985377 := by
  decide +kernel
/-- Cell 16 at j = 3231: u = 27811 + 3231*131072 = 423521443, B = 243948351250, arrivals 279/279. -/
theorem cell16_arrivals :
    iter 279 243948351250 = 1 ∧ iter 279 2195535161249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243948351250 ↔ P 2195535161249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 52, value 1699832. -/
theorem cell16_meet : iter 52 243948351250 = iter 52 2195535161249 := by
  decide +kernel
/-- Cell 17 at j = 3231: u = 224419 + 3231*262144 = 847211683, B = 487993929490, arrivals 139/150. -/
theorem cell17_arrivals :
    iter 139 487993929490 = 1 ∧ iter 150 4391945365409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487993929490 ↔ P 4391945365409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 487993929490 ≠ iter k 4391945365409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3231: u = 93347 + 3231*524288 = 1694067875, B = 975783096082, arrivals 178/197. -/
theorem cell18_arrivals :
    iter 178 975783096082 = 1 ∧ iter 197 8782047864737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 975783096082 ↔ P 8782047864737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 975783096082 ≠ iter k 8782047864737 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3231: u = 409824419 + 3231*452984832 = 1464003816611, B = 843266198368018, arrivals 232/232. -/
theorem cell28_arrivals :
    iter 232 843266198368018 = 1 ∧ iter 232 7589395785312161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 843266198368018 ↔ P 7589395785312161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 67, value 10588516895. -/
theorem cell28_meet : iter 67 843266198368018 = iter 67 7589395785312161 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3231: [0, 1, 2, 4, 5, 10, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3722194 ≠ iter k 33499745 ∧
    iter k 7444882 ≠ iter k 67003937 ∧
    iter k 14892562 ≠ iter k 134033057 ∧
    iter k 59564818 ≠ iter k 536083361 ∧
    iter k 119109394 ≠ iter k 1071984545 ∧
    iter k 3811536658 ≠ iter k 34303829921 ∧
    iter k 15249993490 ≠ iter k 137249941409 ∧
    iter k 30493404946 ≠ iter k 274440644513 ∧
    iter k 487993929490 ≠ iter k 4391945365409 ∧
    iter k 975783096082 ≠ iter k 8782047864737 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3231
