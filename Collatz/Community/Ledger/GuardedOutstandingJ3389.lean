set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3389.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3389, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3389 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3389.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3389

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










/-- Cell 0 at j = 3389: u = 0 + 3389*2 = 6778, B = 3904210, arrivals 122/149. -/
theorem cell0_arrivals :
    iter 122 3904210 = 1 ∧ iter 149 35137889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3904210 ↔ P 35137889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3904210 ≠ iter k 35137889 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3389: u = 1 + 3389*4 = 13557, B = 7808914, arrivals 88/161. -/
theorem cell1_arrivals :
    iter 88 7808914 = 1 ∧ iter 161 70280225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7808914 ↔ P 70280225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7808914 ≠ iter k 70280225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3389: u = 7 + 3389*8 = 27119, B = 15620626, arrivals 105/89. -/
theorem cell2_arrivals :
    iter 105 15620626 = 1 ∧ iter 89 140585633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15620626 ↔ P 140585633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 104, value 2. -/
theorem cell2_meet : iter 104 15620626 = iter 104 140585633 := by
  decide +kernel
/-- Cell 3 at j = 3389: u = 11 + 3389*16 = 54235, B = 31239442, arrivals 90/247. -/
theorem cell3_arrivals :
    iter 90 31239442 = 1 ∧ iter 247 281154977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31239442 ↔ P 281154977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31239442 ≠ iter k 281154977 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3389: u = 19 + 3389*32 = 108467, B = 62477074, arrivals 164/153. -/
theorem cell4_arrivals :
    iter 164 62477074 = 1 ∧ iter 153 562293665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62477074 ↔ P 562293665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62477074 ≠ iter k 562293665 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3389: u = 3 + 3389*64 = 216899, B = 124933906, arrivals 122/122. -/
theorem cell5_arrivals :
    iter 122 124933906 = 1 ∧ iter 122 1124405153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124933906 ↔ P 1124405153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 88, value 869411. -/
theorem cell5_meet : iter 88 124933906 = iter 88 1124405153 := by
  decide +kernel
/-- Cell 6 at j = 3389: u = 99 + 3389*128 = 433891, B = 249921298, arrivals 147/109. -/
theorem cell6_arrivals :
    iter 147 249921298 = 1 ∧ iter 109 2249291681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249921298 ↔ P 2249291681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 249921298 = iter 146 2249291681 := by
  decide +kernel
/-- Cell 7 at j = 3389: u = 35 + 3389*256 = 867619, B = 499748626, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 499748626 = 1 ∧ iter 94 4497737633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499748626 ↔ P 4497737633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 834797. -/
theorem cell7_meet : iter 33 499748626 = iter 33 4497737633 := by
  decide +kernel
/-- Cell 8 at j = 3389: u = 419 + 3389*512 = 1735587, B = 999698194, arrivals 252/252. -/
theorem cell8_arrivals :
    iter 252 999698194 = 1 ∧ iter 252 8997283745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 999698194 ↔ P 8997283745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 164, value 3359. -/
theorem cell8_meet : iter 164 999698194 = iter 164 8997283745 := by
  decide +kernel
/-- Cell 9 at j = 3389: u = 675 + 3389*1024 = 3471011, B = 1999302418, arrivals 158/169. -/
theorem cell9_arrivals :
    iter 158 1999302418 = 1 ∧ iter 169 17993721761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1999302418 ↔ P 17993721761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1999302418 ≠ iter k 17993721761 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3389: u = 163 + 3389*2048 = 6940835, B = 3997921042, arrivals 151/224. -/
theorem cell10_arrivals :
    iter 151 3997921042 = 1 ∧ iter 224 35981289377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3997921042 ↔ P 35981289377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3997921042 ≠ iter k 35981289377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3389: u = 1187 + 3389*4096 = 13882531, B = 7996337938, arrivals 160/160. -/
theorem cell11_arrivals :
    iter 160 7996337938 = 1 ∧ iter 160 71967041441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7996337938 ↔ P 71967041441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 94, value 869474. -/
theorem cell11_meet : iter 94 7996337938 = iter 94 71967041441 := by
  decide +kernel
/-- Cell 12 at j = 3389: u = 7331 + 3389*8192 = 27770019, B = 15995531026, arrivals 129/129. -/
theorem cell12_arrivals :
    iter 129 15995531026 = 1 ∧ iter 129 143959779233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15995531026 ↔ P 143959779233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 65, value 803396. -/
theorem cell12_meet : iter 65 15995531026 = iter 65 143959779233 := by
  decide +kernel
/-- Cell 13 at j = 3389: u = 3235 + 3389*16384 = 55528611, B = 31984480018, arrivals 257/257. -/
theorem cell13_arrivals :
    iter 257 31984480018 = 1 ∧ iter 257 287860320161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31984480018 ↔ P 287860320161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 48, value 288836543. -/
theorem cell13_meet : iter 48 31984480018 = iter 48 287860320161 := by
  decide +kernel
/-- Cell 14 at j = 3389: u = 11427 + 3389*32768 = 111062179, B = 63971815186, arrivals 147/247. -/
theorem cell14_arrivals :
    iter 147 63971815186 = 1 ∧ iter 247 575746336673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63971815186 ↔ P 575746336673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 246, value 2. -/
theorem cell14_meet : iter 246 63971815186 = iter 246 575746336673 := by
  decide +kernel
/-- Cell 16 at j = 3389: u = 27811 + 3389*131072 = 444230819, B = 255876951826, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 255876951826 = 1 ∧ iter 157 2302892566433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255876951826 ↔ P 2302892566433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 61, value 2538614. -/
theorem cell16_meet : iter 61 255876951826 = iter 61 2302892566433 := by
  decide +kernel
/-- Cell 17 at j = 3389: u = 224419 + 3389*262144 = 888630435, B = 511851130642, arrivals 150/120. -/
theorem cell17_arrivals :
    iter 150 511851130642 = 1 ∧ iter 120 4606660175777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511851130642 ↔ P 4606660175777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 149, value 2. -/
theorem cell17_meet : iter 149 511851130642 = iter 149 4606660175777 := by
  decide +kernel
/-- Cell 18 at j = 3389: u = 93347 + 3389*524288 = 1776905379, B = 1023497498386, arrivals 135/167. -/
theorem cell18_arrivals :
    iter 135 1023497498386 = 1 ∧ iter 167 9211477485473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1023497498386 ↔ P 9211477485473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 1023497498386 = iter 166 9211477485473 := by
  decide +kernel
/-- Cell 28 at j = 3389: u = 409824419 + 3389*452984832 = 1535575420067, B = 884491441958674, arrivals 156/210. -/
theorem cell28_arrivals :
    iter 156 884491441958674 = 1 ∧ iter 210 7960422977628065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 884491441958674 ↔ P 7960422977628065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 2. -/
theorem cell28_meet : iter 209 884491441958674 = iter 209 7960422977628065 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3389: [0, 1, 3, 4, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3904210 ≠ iter k 35137889 ∧
    iter k 7808914 ≠ iter k 70280225 ∧
    iter k 31239442 ≠ iter k 281154977 ∧
    iter k 62477074 ≠ iter k 562293665 ∧
    iter k 1999302418 ≠ iter k 17993721761 ∧
    iter k 3997921042 ≠ iter k 35981289377 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3389
