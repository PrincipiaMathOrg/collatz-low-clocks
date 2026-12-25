set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1410.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1410, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1410 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1410.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1410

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










/-- Cell 0 at j = 1410: u = 0 + 1410*2 = 2820, B = 1624402, arrivals 200/130. -/
theorem cell0_arrivals :
    iter 200 1624402 = 1 ∧ iter 130 14619617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1624402 ↔ P 14619617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 199, value 2. -/
theorem cell0_meet : iter 199 1624402 = iter 199 14619617 := by
  decide +kernel
/-- Cell 1 at j = 1410: u = 1 + 1410*4 = 5641, B = 3249298, arrivals 71/71. -/
theorem cell1_arrivals :
    iter 71 3249298 = 1 ∧ iter 71 29243681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3249298 ↔ P 29243681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 68618. -/
theorem cell1_meet : iter 23 3249298 = iter 23 29243681 := by
  decide +kernel
/-- Cell 2 at j = 1410: u = 7 + 1410*8 = 11287, B = 6501394, arrivals 137/118. -/
theorem cell2_arrivals :
    iter 137 6501394 = 1 ∧ iter 118 58512545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6501394 ↔ P 58512545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6501394 ≠ iter k 58512545 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1410: u = 11 + 1410*16 = 22571, B = 13000978, arrivals 65/157. -/
theorem cell3_arrivals :
    iter 65 13000978 = 1 ∧ iter 157 117008801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13000978 ↔ P 117008801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 156, value 2. -/
theorem cell3_meet : iter 156 13000978 = iter 156 117008801 := by
  decide +kernel
/-- Cell 4 at j = 1410: u = 19 + 1410*32 = 45139, B = 26000146, arrivals 139/177. -/
theorem cell4_arrivals :
    iter 139 26000146 = 1 ∧ iter 177 234001313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26000146 ↔ P 234001313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 26000146 = iter 176 234001313 := by
  decide +kernel
/-- Cell 5 at j = 1410: u = 3 + 1410*64 = 90243, B = 51980050, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 51980050 = 1 ∧ iter 105 467820449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51980050 ↔ P 467820449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 88, value 497. -/
theorem cell5_meet : iter 88 51980050 = iter 88 467820449 := by
  decide +kernel
/-- Cell 6 at j = 1410: u = 99 + 1410*128 = 180579, B = 104013586, arrivals 263/263. -/
theorem cell6_arrivals :
    iter 263 104013586 = 1 ∧ iter 263 936122273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104013586 ↔ P 936122273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 9382376. -/
theorem cell6_meet : iter 32 104013586 = iter 32 936122273 := by
  decide +kernel
/-- Cell 7 at j = 1410: u = 35 + 1410*256 = 360995, B = 207933202, arrivals 180/115. -/
theorem cell7_arrivals :
    iter 180 207933202 = 1 ∧ iter 115 1871398817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207933202 ↔ P 1871398817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 207933202 ≠ iter k 1871398817 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1410: u = 419 + 1410*512 = 722339, B = 416067346, arrivals 265/108. -/
theorem cell8_arrivals :
    iter 265 416067346 = 1 ∧ iter 108 3744606113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416067346 ↔ P 3744606113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 416067346 ≠ iter k 3744606113 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1410: u = 675 + 1410*1024 = 1444515, B = 832040722, arrivals 182/171. -/
theorem cell9_arrivals :
    iter 182 832040722 = 1 ∧ iter 171 7488366497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 832040722 ↔ P 7488366497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 832040722 ≠ iter k 7488366497 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1410: u = 163 + 1410*2048 = 2887843, B = 1663397650, arrivals 110/110. -/
theorem cell10_arrivals :
    iter 110 1663397650 = 1 ∧ iter 110 14970578849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1663397650 ↔ P 14970578849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 93, value 497. -/
theorem cell10_meet : iter 93 1663397650 = iter 93 14970578849 := by
  decide +kernel
/-- Cell 11 at j = 1410: u = 1187 + 1410*4096 = 5776547, B = 3327291154, arrivals 173/230. -/
theorem cell11_arrivals :
    iter 173 3327291154 = 1 ∧ iter 230 29945620385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3327291154 ↔ P 29945620385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3327291154 ≠ iter k 29945620385 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1410: u = 7331 + 1410*8192 = 11558051, B = 6657437458, arrivals 212/142. -/
theorem cell12_arrivals :
    iter 212 6657437458 = 1 ∧ iter 142 59916937121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6657437458 ↔ P 59916937121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 211, value 2. -/
theorem cell12_meet : iter 211 6657437458 = iter 211 59916937121 := by
  decide +kernel
/-- Cell 13 at j = 1410: u = 3235 + 1410*16384 = 23104675, B = 13308292882, arrivals 167/143. -/
theorem cell13_arrivals :
    iter 167 13308292882 = 1 ∧ iter 143 119774635937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13308292882 ↔ P 119774635937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 13308292882 = iter 166 119774635937 := by
  decide +kernel
/-- Cell 14 at j = 1410: u = 11427 + 1410*32768 = 46214307, B = 26619440914, arrivals 114/144. -/
theorem cell14_arrivals :
    iter 114 26619440914 = 1 ∧ iter 144 239574968225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26619440914 ↔ P 239574968225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 143, value 2. -/
theorem cell14_meet : iter 143 26619440914 = iter 143 239574968225 := by
  decide +kernel
/-- Cell 16 at j = 1410: u = 27811 + 1410*131072 = 184839331, B = 106467454738, arrivals 116/116. -/
theorem cell16_arrivals :
    iter 116 106467454738 = 1 ∧ iter 116 958207092641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106467454738 ↔ P 958207092641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 158085965. -/
theorem cell16_meet : iter 30 106467454738 = iter 30 958207092641 := by
  decide +kernel
/-- Cell 17 at j = 1410: u = 224419 + 1410*262144 = 369847459, B = 213032136466, arrivals 133/217. -/
theorem cell17_arrivals :
    iter 133 213032136466 = 1 ∧ iter 217 1917289228193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213032136466 ↔ P 1917289228193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 216, value 2. -/
theorem cell17_meet : iter 216 213032136466 = iter 216 1917289228193 := by
  decide +kernel
/-- Cell 18 at j = 1410: u = 93347 + 1410*524288 = 739339427, B = 425859510034, arrivals 180/118. -/
theorem cell18_arrivals :
    iter 180 425859510034 = 1 ∧ iter 118 3832735590305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425859510034 ↔ P 3832735590305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 179, value 2. -/
theorem cell18_meet : iter 179 425859510034 = iter 179 3832735590305 := by
  decide +kernel
/-- Cell 28 at j = 1410: u = 409824419 + 1410*452984832 = 639118437539, B = 368132220022546, arrivals 177/234. -/
theorem cell28_arrivals :
    iter 177 368132220022546 = 1 ∧ iter 234 3313189980202913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368132220022546 ↔ P 3313189980202913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 368132220022546 ≠ iter k 3313189980202913 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1410: [2, 7, 8, 9, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6501394 ≠ iter k 58512545 ∧
    iter k 207933202 ≠ iter k 1871398817 ∧
    iter k 416067346 ≠ iter k 3744606113 ∧
    iter k 832040722 ≠ iter k 7488366497 ∧
    iter k 3327291154 ≠ iter k 29945620385 ∧
    iter k 368132220022546 ≠ iter k 3313189980202913 :=
  ⟨cell2_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1410
