set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4121.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4121, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4121 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4121.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4121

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










/-- Cell 0 at j = 4121: u = 0 + 4121*2 = 8242, B = 4747474, arrivals 84/200. -/
theorem cell0_arrivals :
    iter 84 4747474 = 1 ∧ iter 200 42727265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4747474 ↔ P 42727265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 199, value 2. -/
theorem cell0_meet : iter 199 4747474 = iter 199 42727265 := by
  decide +kernel
/-- Cell 1 at j = 4121: u = 1 + 4121*4 = 16485, B = 9495442, arrivals 101/220. -/
theorem cell1_arrivals :
    iter 101 9495442 = 1 ∧ iter 220 85458977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9495442 ↔ P 85458977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9495442 ≠ iter k 85458977 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4121: u = 7 + 4121*8 = 32975, B = 18993682, arrivals 175/102. -/
theorem cell2_arrivals :
    iter 175 18993682 = 1 ∧ iter 102 170943137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18993682 ↔ P 170943137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18993682 ≠ iter k 170943137 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4121: u = 11 + 4121*16 = 65947, B = 37985554, arrivals 214/141. -/
theorem cell3_arrivals :
    iter 214 37985554 = 1 ∧ iter 141 341869985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37985554 ↔ P 341869985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37985554 ≠ iter k 341869985 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4121: u = 19 + 4121*32 = 131891, B = 75969298, arrivals 177/177. -/
theorem cell4_arrivals :
    iter 177 75969298 = 1 ∧ iter 177 683723681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75969298 ↔ P 683723681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 61, value 183152. -/
theorem cell4_meet : iter 61 75969298 = iter 61 683723681 := by
  decide +kernel
/-- Cell 5 at j = 4121: u = 3 + 4121*64 = 263747, B = 151918354, arrivals 178/78. -/
theorem cell5_arrivals :
    iter 178 151918354 = 1 ∧ iter 78 1367265185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151918354 ↔ P 1367265185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 177, value 2. -/
theorem cell5_meet : iter 177 151918354 = iter 177 1367265185 := by
  decide +kernel
/-- Cell 6 at j = 4121: u = 99 + 4121*128 = 527587, B = 303890194, arrivals 90/90. -/
theorem cell6_arrivals :
    iter 90 303890194 = 1 ∧ iter 90 2735011745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303890194 ↔ P 2735011745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 4813067. -/
theorem cell6_meet : iter 25 303890194 = iter 25 2735011745 := by
  decide +kernel
/-- Cell 7 at j = 4121: u = 35 + 4121*256 = 1055011, B = 607686418, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 607686418 = 1 ∧ iter 115 5469177761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607686418 ↔ P 5469177761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 91255889. -/
theorem cell7_meet : iter 17 607686418 = iter 17 5469177761 := by
  decide +kernel
/-- Cell 8 at j = 4121: u = 419 + 4121*512 = 2110371, B = 1215573778, arrivals 181/124. -/
theorem cell8_arrivals :
    iter 181 1215573778 = 1 ∧ iter 124 10940164001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1215573778 ↔ P 10940164001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1215573778 ≠ iter k 10940164001 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4121: u = 675 + 4121*1024 = 4220579, B = 2431053586, arrivals 109/182. -/
theorem cell9_arrivals :
    iter 109 2431053586 = 1 ∧ iter 182 21879482273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2431053586 ↔ P 21879482273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2431053586 ≠ iter k 21879482273 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4121: u = 163 + 4121*2048 = 8439971, B = 4861423378, arrivals 145/145. -/
theorem cell10_arrivals :
    iter 145 4861423378 = 1 ∧ iter 145 43752810401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4861423378 ↔ P 43752810401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 94, value 6527. -/
theorem cell10_meet : iter 94 4861423378 = iter 94 43752810401 := by
  decide +kernel
/-- Cell 11 at j = 4121: u = 1187 + 4121*4096 = 16880803, B = 9723342610, arrivals 203/119. -/
theorem cell11_arrivals :
    iter 203 9723342610 = 1 ∧ iter 119 87510083489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9723342610 ↔ P 87510083489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 202, value 2. -/
theorem cell11_meet : iter 202 9723342610 = iter 202 87510083489 := by
  decide +kernel
/-- Cell 12 at j = 4121: u = 7331 + 4121*8192 = 33766563, B = 19449540370, arrivals 158/112. -/
theorem cell12_arrivals :
    iter 158 19449540370 = 1 ∧ iter 112 175045863329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19449540370 ↔ P 175045863329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 19449540370 = iter 157 175045863329 := by
  decide +kernel
/-- Cell 13 at j = 4121: u = 3235 + 4121*16384 = 67521699, B = 38892498706, arrivals 224/262. -/
theorem cell13_arrivals :
    iter 224 38892498706 = 1 ∧ iter 262 350032488353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38892498706 ↔ P 350032488353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 261, value 2. -/
theorem cell13_meet : iter 261 38892498706 = iter 261 350032488353 := by
  decide +kernel
/-- Cell 14 at j = 4121: u = 11427 + 4121*32768 = 135048355, B = 77787852562, arrivals 187/195. -/
theorem cell14_arrivals :
    iter 187 77787852562 = 1 ∧ iter 195 700090673057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77787852562 ↔ P 700090673057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 194, value 2. -/
theorem cell14_meet : iter 194 77787852562 = iter 194 700090673057 := by
  decide +kernel
/-- Cell 16 at j = 4121: u = 27811 + 4121*131072 = 540175523, B = 311141101330, arrivals 151/151. -/
theorem cell16_arrivals :
    iter 151 311141101330 = 1 ∧ iter 151 2800269911969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311141101330 ↔ P 2800269911969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 109632710. -/
theorem cell16_meet : iter 40 311141101330 = iter 40 2800269911969 := by
  decide +kernel
/-- Cell 17 at j = 4121: u = 224419 + 4121*262144 = 1080519843, B = 622379429650, arrivals 152/152. -/
theorem cell17_arrivals :
    iter 152 622379429650 = 1 ∧ iter 152 5601414866849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622379429650 ↔ P 5601414866849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 54, value 263456759. -/
theorem cell17_meet : iter 54 622379429650 = iter 54 5601414866849 := by
  decide +kernel
/-- Cell 18 at j = 4121: u = 93347 + 4121*524288 = 2160684195, B = 1244554096402, arrivals 134/275. -/
theorem cell18_arrivals :
    iter 134 1244554096402 = 1 ∧ iter 275 11200986867617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1244554096402 ↔ P 11200986867617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1244554096402 ≠ iter k 11200986867617 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4121: u = 409824419 + 4121*452984832 = 1867160317091, B = 1075484342644498, arrivals 161/161. -/
theorem cell28_arrivals :
    iter 161 1075484342644498 = 1 ∧ iter 161 9679359083800481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1075484342644498 ↔ P 9679359083800481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 224565516875. -/
theorem cell28_meet : iter 36 1075484342644498 = iter 36 9679359083800481 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4121: [1, 2, 3, 8, 9, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9495442 ≠ iter k 85458977 ∧
    iter k 18993682 ≠ iter k 170943137 ∧
    iter k 37985554 ≠ iter k 341869985 ∧
    iter k 1215573778 ≠ iter k 10940164001 ∧
    iter k 2431053586 ≠ iter k 21879482273 ∧
    iter k 1244554096402 ≠ iter k 11200986867617 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4121
