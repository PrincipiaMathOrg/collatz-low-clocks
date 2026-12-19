set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 8192.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 8192, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 8192 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 8192.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ8192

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










/-- Cell 0 at j = 8192: u = 0 + 8192*2 = 16384, B = 9437266, arrivals 185/109. -/
theorem cell0_arrivals :
    iter 185 9437266 = 1 ∧ iter 109 84935393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9437266 ↔ P 84935393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 184, value 2. -/
theorem cell0_meet : iter 184 9437266 = iter 184 84935393 := by
  decide +kernel
/-- Cell 1 at j = 8192: u = 1 + 8192*4 = 32769, B = 18875026, arrivals 91/232. -/
theorem cell1_arrivals :
    iter 91 18875026 = 1 ∧ iter 232 169875233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18875026 ↔ P 169875233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 18875026 ≠ iter k 169875233 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 8192: u = 7 + 8192*8 = 65543, B = 37752850, arrivals 92/157. -/
theorem cell2_arrivals :
    iter 92 37752850 = 1 ∧ iter 157 339775649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37752850 ↔ P 339775649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 37752850 ≠ iter k 339775649 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 8192: u = 11 + 8192*16 = 131083, B = 75503890, arrivals 74/150. -/
theorem cell3_arrivals :
    iter 74 75503890 = 1 ∧ iter 150 679535009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75503890 ↔ P 679535009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 75503890 = iter 149 679535009 := by
  decide +kernel
/-- Cell 4 at j = 8192: u = 19 + 8192*32 = 262163, B = 151005970, arrivals 113/189. -/
theorem cell4_arrivals :
    iter 113 151005970 = 1 ∧ iter 189 1359053729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151005970 ↔ P 1359053729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 188, value 2. -/
theorem cell4_meet : iter 188 151005970 = iter 188 1359053729 := by
  decide +kernel
/-- Cell 5 at j = 8192: u = 3 + 8192*64 = 524291, B = 301991698, arrivals 95/114. -/
theorem cell5_arrivals :
    iter 95 301991698 = 1 ∧ iter 114 2717925281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301991698 ↔ P 2717925281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 301991698 ≠ iter k 2717925281 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 8192: u = 99 + 8192*128 = 1048675, B = 604036882, arrivals 115/96. -/
theorem cell6_arrivals :
    iter 115 604036882 = 1 ∧ iter 96 5436331937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604036882 ↔ P 5436331937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 604036882 ≠ iter k 5436331937 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 8192: u = 35 + 8192*256 = 2097187, B = 1207979794, arrivals 192/192. -/
theorem cell7_arrivals :
    iter 192 1207979794 = 1 ∧ iter 192 10871818145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1207979794 ↔ P 10871818145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 120934379. -/
theorem cell7_meet : iter 16 1207979794 = iter 16 10871818145 := by
  decide +kernel
/-- Cell 8 at j = 8192: u = 419 + 8192*512 = 4194723, B = 2416160530, arrivals 136/136. -/
theorem cell8_arrivals :
    iter 136 2416160530 = 1 ∧ iter 136 21745444769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2416160530 ↔ P 21745444769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 181416656. -/
theorem cell8_meet : iter 18 2416160530 = iter 18 21745444769 := by
  decide +kernel
/-- Cell 9 at j = 8192: u = 675 + 8192*1024 = 8389283, B = 4832227090, arrivals 99/210. -/
theorem cell9_arrivals :
    iter 99 4832227090 = 1 ∧ iter 210 43490043809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4832227090 ↔ P 43490043809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 4832227090 ≠ iter k 43490043809 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 8192: u = 163 + 8192*2048 = 16777379, B = 9663770386, arrivals 119/203. -/
theorem cell10_arrivals :
    iter 119 9663770386 = 1 ∧ iter 203 86973933473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9663770386 ↔ P 86973933473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 202, value 2. -/
theorem cell10_meet : iter 202 9663770386 = iter 202 86973933473 := by
  decide +kernel
/-- Cell 11 at j = 8192: u = 1187 + 8192*4096 = 33555619, B = 19328036626, arrivals 131/131. -/
theorem cell11_arrivals :
    iter 131 19328036626 = 1 ∧ iter 131 173952329633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19328036626 ↔ P 173952329633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 63, value 3883097. -/
theorem cell11_meet : iter 63 19328036626 = iter 63 173952329633 := by
  decide +kernel
/-- Cell 12 at j = 8192: u = 7331 + 8192*8192 = 67116195, B = 38658928402, arrivals 159/129. -/
theorem cell12_arrivals :
    iter 159 38658928402 = 1 ∧ iter 129 347930355617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38658928402 ↔ P 347930355617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 2. -/
theorem cell12_meet : iter 158 38658928402 = iter 158 347930355617 := by
  decide +kernel
/-- Cell 13 at j = 8192: u = 3235 + 8192*16384 = 134220963, B = 77311274770, arrivals 198/133. -/
theorem cell13_arrivals :
    iter 198 77311274770 = 1 ∧ iter 133 695801472929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77311274770 ↔ P 695801472929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 77311274770 ≠ iter k 695801472929 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 8192: u = 11427 + 8192*32768 = 268446883, B = 154625404690, arrivals 131/310. -/
theorem cell14_arrivals :
    iter 131 154625404690 = 1 ∧ iter 310 1391628642209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154625404690 ↔ P 1391628642209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 154625404690 ≠ iter k 1391628642209 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 8192: u = 27811 + 8192*131072 = 1073769635, B = 618491309842, arrivals 163/171. -/
theorem cell16_arrivals :
    iter 163 618491309842 = 1 ∧ iter 171 5566421788577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618491309842 ↔ P 5566421788577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 170, value 2. -/
theorem cell16_meet : iter 170 618491309842 = iter 170 5566421788577 := by
  decide +kernel
/-- Cell 17 at j = 8192: u = 224419 + 8192*262144 = 2147708067, B = 1237079846674, arrivals 137/191. -/
theorem cell17_arrivals :
    iter 137 1237079846674 = 1 ∧ iter 191 11133718620065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1237079846674 ↔ P 11133718620065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 1237079846674 = iter 190 11133718620065 := by
  decide +kernel
/-- Cell 18 at j = 8192: u = 93347 + 8192*524288 = 4295060643, B = 2473954930450, arrivals 165/165. -/
theorem cell18_arrivals :
    iter 165 2473954930450 = 1 ∧ iter 165 22265594374049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2473954930450 ↔ P 22265594374049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 68, value 15532175. -/
theorem cell18_meet : iter 68 2473954930450 = iter 68 22265594374049 := by
  decide +kernel
/-- Cell 28 at j = 8192: u = 409824419 + 8192*452984832 = 3711261568163, B = 2137686663261970, arrivals 192/192. -/
theorem cell28_arrivals :
    iter 192 2137686663261970 = 1 ∧ iter 192 19239179969357729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2137686663261970 ↔ P 19239179969357729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 67, value 80525929034. -/
theorem cell28_meet : iter 67 2137686663261970 = iter 67 19239179969357729 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 8192: [1, 2, 5, 6, 9, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18875026 ≠ iter k 169875233 ∧
    iter k 37752850 ≠ iter k 339775649 ∧
    iter k 301991698 ≠ iter k 2717925281 ∧
    iter k 604036882 ≠ iter k 5436331937 ∧
    iter k 4832227090 ≠ iter k 43490043809 ∧
    iter k 77311274770 ≠ iter k 695801472929 ∧
    iter k 154625404690 ≠ iter k 1391628642209 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ8192
