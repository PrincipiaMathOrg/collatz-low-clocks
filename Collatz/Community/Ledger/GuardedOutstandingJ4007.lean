set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4007.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4007, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4007 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4007.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4007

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










/-- Cell 0 at j = 4007: u = 0 + 4007*2 = 8014, B = 4616146, arrivals 138/108. -/
theorem cell0_arrivals :
    iter 138 4616146 = 1 ∧ iter 108 41545313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4616146 ↔ P 41545313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 4616146 = iter 137 41545313 := by
  decide +kernel
/-- Cell 1 at j = 4007: u = 1 + 4007*4 = 16029, B = 9232786, arrivals 139/139. -/
theorem cell1_arrivals :
    iter 139 9232786 = 1 ∧ iter 139 83095073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9232786 ↔ P 83095073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 82, value 1883. -/
theorem cell1_meet : iter 82 9232786 = iter 82 83095073 := by
  decide +kernel
/-- Cell 2 at j = 4007: u = 7 + 4007*8 = 32063, B = 18468370, arrivals 75/75. -/
theorem cell2_arrivals :
    iter 75 18468370 = 1 ∧ iter 75 166215329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18468370 ↔ P 166215329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 44, value 10982. -/
theorem cell2_meet : iter 44 18468370 = iter 44 166215329 := by
  decide +kernel
/-- Cell 3 at j = 4007: u = 11 + 4007*16 = 64123, B = 36934930, arrivals 73/214. -/
theorem cell3_arrivals :
    iter 73 36934930 = 1 ∧ iter 214 332414369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36934930 ↔ P 332414369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36934930 ≠ iter k 332414369 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4007: u = 19 + 4007*32 = 128243, B = 73868050, arrivals 158/142. -/
theorem cell4_arrivals :
    iter 158 73868050 = 1 ∧ iter 142 664812449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73868050 ↔ P 664812449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 73868050 = iter 157 664812449 := by
  decide +kernel
/-- Cell 5 at j = 4007: u = 3 + 4007*64 = 256451, B = 147715858, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 147715858 = 1 ∧ iter 143 1329442721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147715858 ↔ P 1329442721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 17765957. -/
theorem cell5_meet : iter 30 147715858 = iter 30 1329442721 := by
  decide +kernel
/-- Cell 6 at j = 4007: u = 99 + 4007*128 = 512995, B = 295485202, arrivals 160/144. -/
theorem cell6_arrivals :
    iter 160 295485202 = 1 ∧ iter 144 2659366817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295485202 ↔ P 2659366817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 295485202 = iter 159 2659366817 := by
  decide +kernel
/-- Cell 7 at j = 4007: u = 35 + 4007*256 = 1025827, B = 590876434, arrivals 115/77. -/
theorem cell7_arrivals :
    iter 115 590876434 = 1 ∧ iter 77 5317887905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590876434 ↔ P 5317887905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 114, value 2. -/
theorem cell7_meet : iter 114 590876434 = iter 114 5317887905 := by
  decide +kernel
/-- Cell 8 at j = 4007: u = 419 + 4007*512 = 2052003, B = 1181953810, arrivals 119/146. -/
theorem cell8_arrivals :
    iter 119 1181953810 = 1 ∧ iter 146 10637584289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1181953810 ↔ P 10637584289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1181953810 ≠ iter k 10637584289 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4007: u = 675 + 4007*1024 = 4103843, B = 2363813650, arrivals 82/247. -/
theorem cell9_arrivals :
    iter 82 2363813650 = 1 ∧ iter 247 21274322849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2363813650 ↔ P 21274322849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2363813650 ≠ iter k 21274322849 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4007: u = 163 + 4007*2048 = 8206499, B = 4726943506, arrivals 64/118. -/
theorem cell10_arrivals :
    iter 64 4726943506 = 1 ∧ iter 118 42542491553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4726943506 ↔ P 42542491553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 117, value 2. -/
theorem cell10_meet : iter 117 4726943506 = iter 117 42542491553 := by
  decide +kernel
/-- Cell 11 at j = 4007: u = 1187 + 4007*4096 = 16413859, B = 9454382866, arrivals 92/92. -/
theorem cell11_arrivals :
    iter 92 9454382866 = 1 ∧ iter 92 85089445793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9454382866 ↔ P 85089445793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 56152568. -/
theorem cell11_meet : iter 28 9454382866 = iter 28 85089445793 := by
  decide +kernel
/-- Cell 12 at j = 4007: u = 7331 + 4007*8192 = 32832675, B = 18911620882, arrivals 158/166. -/
theorem cell12_arrivals :
    iter 158 18911620882 = 1 ∧ iter 166 170204587937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18911620882 ↔ P 170204587937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 18911620882 = iter 165 170204587937 := by
  decide +kernel
/-- Cell 13 at j = 4007: u = 3235 + 4007*16384 = 65653923, B = 37816659730, arrivals 121/121. -/
theorem cell13_arrivals :
    iter 121 37816659730 = 1 ∧ iter 121 340349937569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37816659730 ↔ P 340349937569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 87, value 26741. -/
theorem cell13_meet : iter 87 37816659730 = iter 87 340349937569 := by
  decide +kernel
/-- Cell 14 at j = 4007: u = 11427 + 4007*32768 = 131312803, B = 75636174610, arrivals 252/220. -/
theorem cell14_arrivals :
    iter 252 75636174610 = 1 ∧ iter 220 680725571489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75636174610 ↔ P 680725571489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 251, value 2. -/
theorem cell14_meet : iter 251 75636174610 = iter 251 680725571489 := by
  decide +kernel
/-- Cell 16 at j = 4007: u = 27811 + 4007*131072 = 525233315, B = 302534389522, arrivals 254/254. -/
theorem cell16_arrivals :
    iter 254 302534389522 = 1 ∧ iter 254 2722809505697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302534389522 ↔ P 2722809505697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 449211836. -/
theorem cell16_meet : iter 30 302534389522 = iter 30 2722809505697 := by
  decide +kernel
/-- Cell 17 at j = 4007: u = 224419 + 4007*262144 = 1050635427, B = 605166006034, arrivals 163/174. -/
theorem cell17_arrivals :
    iter 163 605166006034 = 1 ∧ iter 174 5446494054305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605166006034 ↔ P 5446494054305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 605166006034 ≠ iter k 5446494054305 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4007: u = 93347 + 4007*524288 = 2100915363, B = 1210127249170, arrivals 126/140. -/
theorem cell18_arrivals :
    iter 126 1210127249170 = 1 ∧ iter 140 10891145242529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1210127249170 ↔ P 10891145242529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 139, value 2. -/
theorem cell18_meet : iter 139 1210127249170 = iter 139 10891145242529 := by
  decide +kernel
/-- Cell 28 at j = 4007: u = 409824419 + 4007*452984832 = 1815520046243, B = 1045739546636050, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 1045739546636050 = 1 ∧ iter 177 9411655919724449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1045739546636050 ↔ P 9411655919724449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 1024693301. -/
theorem cell28_meet : iter 58 1045739546636050 = iter 58 9411655919724449 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 4007: [3, 8, 9, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 36934930 ≠ iter k 332414369 ∧
    iter k 1181953810 ≠ iter k 10637584289 ∧
    iter k 2363813650 ≠ iter k 21274322849 ∧
    iter k 605166006034 ≠ iter k 5446494054305 :=
  ⟨cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4007
