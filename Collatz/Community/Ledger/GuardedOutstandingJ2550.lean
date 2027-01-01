set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2550.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2550, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2550 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2550.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2550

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










/-- Cell 0 at j = 2550: u = 0 + 2550*2 = 5100, B = 2937682, arrivals 101/101. -/
theorem cell0_arrivals :
    iter 101 2937682 = 1 ∧ iter 101 26439137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2937682 ↔ P 26439137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 52, value 14924. -/
theorem cell0_meet : iter 52 2937682 = iter 52 26439137 := by
  decide +kernel
/-- Cell 1 at j = 2550: u = 1 + 2550*4 = 10201, B = 5875858, arrivals 64/64. -/
theorem cell1_arrivals :
    iter 64 5875858 = 1 ∧ iter 64 52882721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5875858 ↔ P 52882721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 46532. -/
theorem cell1_meet : iter 26 5875858 = iter 26 52882721 := by
  decide +kernel
/-- Cell 2 at j = 2550: u = 7 + 2550*8 = 20407, B = 11754514, arrivals 84/103. -/
theorem cell2_arrivals :
    iter 84 11754514 = 1 ∧ iter 103 105790625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11754514 ↔ P 105790625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11754514 ≠ iter k 105790625 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2550: u = 11 + 2550*16 = 40811, B = 23507218, arrivals 104/153. -/
theorem cell3_arrivals :
    iter 104 23507218 = 1 ∧ iter 153 211564961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23507218 ↔ P 211564961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23507218 ≠ iter k 211564961 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2550: u = 19 + 2550*32 = 81619, B = 47012626, arrivals 124/105. -/
theorem cell4_arrivals :
    iter 124 47012626 = 1 ∧ iter 105 423113633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47012626 ↔ P 423113633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47012626 ≠ iter k 423113633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2550: u = 3 + 2550*64 = 163203, B = 94005010, arrivals 106/106. -/
theorem cell5_arrivals :
    iter 106 94005010 = 1 ∧ iter 106 846045089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94005010 ↔ P 846045089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 558326. -/
theorem cell5_meet : iter 28 94005010 = iter 28 846045089 := by
  decide +kernel
/-- Cell 6 at j = 2550: u = 99 + 2550*128 = 326499, B = 188063506, arrivals 137/137. -/
theorem cell6_arrivals :
    iter 137 188063506 = 1 ∧ iter 137 1692571553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188063506 ↔ P 1692571553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 46, value 61139225. -/
theorem cell6_meet : iter 46 188063506 = iter 46 1692571553 := by
  decide +kernel
/-- Cell 7 at j = 2550: u = 35 + 2550*256 = 652835, B = 376033042, arrivals 108/146. -/
theorem cell7_arrivals :
    iter 108 376033042 = 1 ∧ iter 146 3384297377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376033042 ↔ P 3384297377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 145, value 2. -/
theorem cell7_meet : iter 145 376033042 = iter 145 3384297377 := by
  decide +kernel
/-- Cell 8 at j = 2550: u = 419 + 2550*512 = 1306019, B = 752267026, arrivals 277/155. -/
theorem cell8_arrivals :
    iter 277 752267026 = 1 ∧ iter 155 6770403233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 752267026 ↔ P 6770403233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 276, value 2. -/
theorem cell8_meet : iter 276 752267026 = iter 276 6770403233 := by
  decide +kernel
/-- Cell 9 at j = 2550: u = 675 + 2550*1024 = 2611875, B = 1504440082, arrivals 167/186. -/
theorem cell9_arrivals :
    iter 167 1504440082 = 1 ∧ iter 186 13539960737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1504440082 ↔ P 13539960737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1504440082 ≠ iter k 13539960737 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2550: u = 163 + 2550*2048 = 5222563, B = 3008196370, arrivals 149/111. -/
theorem cell10_arrivals :
    iter 149 3008196370 = 1 ∧ iter 111 27073767329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3008196370 ↔ P 27073767329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 148, value 2. -/
theorem cell10_meet : iter 148 3008196370 = iter 148 27073767329 := by
  decide +kernel
/-- Cell 11 at j = 2550: u = 1187 + 2550*4096 = 10445987, B = 6016888594, arrivals 196/150. -/
theorem cell11_arrivals :
    iter 196 6016888594 = 1 ∧ iter 150 54151997345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6016888594 ↔ P 54151997345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 195, value 2. -/
theorem cell11_meet : iter 195 6016888594 = iter 195 54151997345 := by
  decide +kernel
/-- Cell 12 at j = 2550: u = 7331 + 2550*8192 = 20896931, B = 12036632338, arrivals 281/113. -/
theorem cell12_arrivals :
    iter 281 12036632338 = 1 ∧ iter 113 108329691041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12036632338 ↔ P 108329691041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 280, value 2. -/
theorem cell12_meet : iter 280 12036632338 = iter 280 108329691041 := by
  decide +kernel
/-- Cell 13 at j = 2550: u = 3235 + 2550*16384 = 41782435, B = 24066682642, arrivals 217/198. -/
theorem cell13_arrivals :
    iter 217 24066682642 = 1 ∧ iter 198 216600143777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24066682642 ↔ P 216600143777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24066682642 ≠ iter k 216600143777 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2550: u = 11427 + 2550*32768 = 83569827, B = 48136220434, arrivals 115/199. -/
theorem cell14_arrivals :
    iter 115 48136220434 = 1 ∧ iter 199 433225983905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48136220434 ↔ P 433225983905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 198, value 2. -/
theorem cell14_meet : iter 198 48136220434 = iter 198 433225983905 := by
  decide +kernel
/-- Cell 16 at j = 2550: u = 27811 + 2550*131072 = 334261411, B = 192534572818, arrivals 117/117. -/
theorem cell16_arrivals :
    iter 117 192534572818 = 1 ∧ iter 117 1732811155361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192534572818 ↔ P 1732811155361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 44, value 38160497. -/
theorem cell16_meet : iter 44 192534572818 = iter 44 1732811155361 := by
  decide +kernel
/-- Cell 17 at j = 2550: u = 224419 + 2550*262144 = 668691619, B = 385166372626, arrivals 164/286. -/
theorem cell17_arrivals :
    iter 164 385166372626 = 1 ∧ iter 286 3466497353633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385166372626 ↔ P 3466497353633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 285, value 2. -/
theorem cell17_meet : iter 285 385166372626 = iter 285 3466497353633 := by
  decide +kernel
/-- Cell 18 at j = 2550: u = 93347 + 2550*524288 = 1337027747, B = 770127982354, arrivals 203/119. -/
theorem cell18_arrivals :
    iter 203 770127982354 = 1 ∧ iter 119 6931151841185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 770127982354 ↔ P 6931151841185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 202, value 2. -/
theorem cell18_meet : iter 202 770127982354 = iter 202 6931151841185 := by
  decide +kernel
/-- Cell 28 at j = 2550: u = 409824419 + 2550*452984832 = 1155521146019, B = 665580180107026, arrivals 235/292. -/
theorem cell28_arrivals :
    iter 235 665580180107026 = 1 ∧ iter 292 5990221620963233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 665580180107026 ↔ P 5990221620963233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 665580180107026 ≠ iter k 5990221620963233 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2550: [2, 3, 4, 9, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11754514 ≠ iter k 105790625 ∧
    iter k 23507218 ≠ iter k 211564961 ∧
    iter k 47012626 ≠ iter k 423113633 ∧
    iter k 1504440082 ≠ iter k 13539960737 ∧
    iter k 24066682642 ≠ iter k 216600143777 ∧
    iter k 665580180107026 ≠ iter k 5990221620963233 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2550
