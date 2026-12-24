set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2407.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2407, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2407 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2407.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2407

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










/-- Cell 0 at j = 2407: u = 0 + 2407*2 = 4814, B = 2772946, arrivals 93/93. -/
theorem cell0_arrivals :
    iter 93 2772946 = 1 ∧ iter 93 24956513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2772946 ↔ P 24956513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 39, value 1424567. -/
theorem cell0_meet : iter 39 2772946 = iter 39 24956513 := by
  decide +kernel
/-- Cell 1 at j = 2407: u = 1 + 2407*4 = 9629, B = 5546386, arrivals 59/124. -/
theorem cell1_arrivals :
    iter 59 5546386 = 1 ∧ iter 124 49917473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5546386 ↔ P 49917473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5546386 ≠ iter k 49917473 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2407: u = 7 + 2407*8 = 19263, B = 11095570, arrivals 125/163. -/
theorem cell2_arrivals :
    iter 125 11095570 = 1 ∧ iter 163 99860129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11095570 ↔ P 99860129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 11095570 = iter 162 99860129 := by
  decide +kernel
/-- Cell 3 at j = 2407: u = 11 + 2407*16 = 38523, B = 22189330, arrivals 134/126. -/
theorem cell3_arrivals :
    iter 134 22189330 = 1 ∧ iter 126 199703969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22189330 ↔ P 199703969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 133, value 2. -/
theorem cell3_meet : iter 133 22189330 = iter 133 199703969 := by
  decide +kernel
/-- Cell 4 at j = 2407: u = 19 + 2407*32 = 77043, B = 44376850, arrivals 127/165. -/
theorem cell4_arrivals :
    iter 127 44376850 = 1 ∧ iter 165 399391649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44376850 ↔ P 399391649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 164, value 2. -/
theorem cell4_meet : iter 164 44376850 = iter 164 399391649 := by
  decide +kernel
/-- Cell 5 at j = 2407: u = 3 + 2407*64 = 154051, B = 88733458, arrivals 98/98. -/
theorem cell5_arrivals :
    iter 98 88733458 = 1 ∧ iter 98 798601121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88733458 ↔ P 798601121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 42, value 633134. -/
theorem cell5_meet : iter 42 88733458 = iter 42 798601121 := by
  decide +kernel
/-- Cell 6 at j = 2407: u = 99 + 2407*128 = 308195, B = 177520402, arrivals 251/118. -/
theorem cell6_arrivals :
    iter 251 177520402 = 1 ∧ iter 118 1597683617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177520402 ↔ P 1597683617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 177520402 ≠ iter k 1597683617 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2407: u = 35 + 2407*256 = 616227, B = 354946834, arrivals 230/268. -/
theorem cell7_arrivals :
    iter 230 354946834 = 1 ∧ iter 268 3194521505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354946834 ↔ P 3194521505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 267, value 2. -/
theorem cell7_meet : iter 267 354946834 = iter 267 3194521505 := by
  decide +kernel
/-- Cell 8 at j = 2407: u = 419 + 2407*512 = 1232803, B = 710094610, arrivals 104/147. -/
theorem cell8_arrivals :
    iter 104 710094610 = 1 ∧ iter 147 6390851489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 710094610 ↔ P 6390851489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 710094610 ≠ iter k 6390851489 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2407: u = 675 + 2407*1024 = 2465443, B = 1420095250, arrivals 113/148. -/
theorem cell9_arrivals :
    iter 113 1420095250 = 1 ∧ iter 148 12780857249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1420095250 ↔ P 12780857249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1420095250 ≠ iter k 12780857249 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2407: u = 163 + 2407*2048 = 4929699, B = 2839506706, arrivals 133/133. -/
theorem cell10_arrivals :
    iter 133 2839506706 = 1 ∧ iter 133 25555560353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2839506706 ↔ P 25555560353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 61, value 28172. -/
theorem cell10_meet : iter 61 2839506706 = iter 61 25555560353 := by
  decide +kernel
/-- Cell 11 at j = 2407: u = 1187 + 2407*4096 = 9860259, B = 5679509266, arrivals 134/104. -/
theorem cell11_arrivals :
    iter 134 5679509266 = 1 ∧ iter 104 51115583393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5679509266 ↔ P 51115583393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 133, value 2. -/
theorem cell11_meet : iter 133 5679509266 = iter 133 51115583393 := by
  decide +kernel
/-- Cell 12 at j = 2407: u = 7331 + 2407*8192 = 19725475, B = 11361873682, arrivals 273/292. -/
theorem cell12_arrivals :
    iter 273 11361873682 = 1 ∧ iter 292 102256863137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11361873682 ↔ P 102256863137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11361873682 ≠ iter k 102256863137 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2407: u = 3235 + 2407*16384 = 39439523, B = 22717165330, arrivals 109/120. -/
theorem cell13_arrivals :
    iter 109 22717165330 = 1 ∧ iter 120 204454487969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22717165330 ↔ P 204454487969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22717165330 ≠ iter k 204454487969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2407: u = 11427 + 2407*32768 = 78884003, B = 45437185810, arrivals 210/107. -/
theorem cell14_arrivals :
    iter 210 45437185810 = 1 ∧ iter 107 408934672289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45437185810 ↔ P 408934672289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 45437185810 ≠ iter k 408934672289 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2407: u = 27811 + 2407*131072 = 315518115, B = 181738434322, arrivals 277/277. -/
theorem cell16_arrivals :
    iter 277 181738434322 = 1 ∧ iter 277 1635645908897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181738434322 ↔ P 1635645908897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 48027593. -/
theorem cell16_meet : iter 42 181738434322 = iter 42 1635645908897 := by
  decide +kernel
/-- Cell 17 at j = 2407: u = 224419 + 2407*262144 = 631205027, B = 363574095634, arrivals 83/240. -/
theorem cell17_arrivals :
    iter 83 363574095634 = 1 ∧ iter 240 3272166860705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363574095634 ↔ P 3272166860705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 363574095634 ≠ iter k 3272166860705 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2407: u = 93347 + 2407*524288 = 1262054563, B = 726943428370, arrivals 111/111. -/
theorem cell18_arrivals :
    iter 111 726943428370 = 1 ∧ iter 111 6542490855329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 726943428370 ↔ P 6542490855329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 62, value 3606086. -/
theorem cell18_meet : iter 62 726943428370 = iter 62 6542490855329 := by
  decide +kernel
/-- Cell 28 at j = 2407: u = 409824419 + 2407*452984832 = 1090744315043, B = 628268725464850, arrivals 146/146. -/
theorem cell28_arrivals :
    iter 146 628268725464850 = 1 ∧ iter 146 5654418529183649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628268725464850 ↔ P 5654418529183649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 79, value 156005876. -/
theorem cell28_meet : iter 79 628268725464850 = iter 79 5654418529183649 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2407: [1, 6, 8, 9, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5546386 ≠ iter k 49917473 ∧
    iter k 177520402 ≠ iter k 1597683617 ∧
    iter k 710094610 ≠ iter k 6390851489 ∧
    iter k 1420095250 ≠ iter k 12780857249 ∧
    iter k 11361873682 ≠ iter k 102256863137 ∧
    iter k 22717165330 ≠ iter k 204454487969 ∧
    iter k 45437185810 ≠ iter k 408934672289 ∧
    iter k 363574095634 ≠ iter k 3272166860705 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2407
