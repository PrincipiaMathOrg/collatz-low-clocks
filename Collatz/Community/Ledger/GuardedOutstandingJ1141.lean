set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1141.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1141, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1141 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1141.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1141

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










/-- Cell 0 at j = 1141: u = 0 + 1141*2 = 2282, B = 1314514, arrivals 84/98. -/
theorem cell0_arrivals :
    iter 84 1314514 = 1 ∧ iter 98 11830625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1314514 ↔ P 11830625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 97, value 2. -/
theorem cell0_meet : iter 97 1314514 = iter 97 11830625 := by
  decide +kernel
/-- Cell 1 at j = 1141: u = 1 + 1141*4 = 4565, B = 2629522, arrivals 169/115. -/
theorem cell1_arrivals :
    iter 169 2629522 = 1 ∧ iter 115 23665697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2629522 ↔ P 23665697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 168, value 2. -/
theorem cell1_meet : iter 168 2629522 = iter 168 23665697 := by
  decide +kernel
/-- Cell 2 at j = 1141: u = 7 + 1141*8 = 9135, B = 5261842, arrivals 124/59. -/
theorem cell2_arrivals :
    iter 124 5261842 = 1 ∧ iter 59 47356577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5261842 ↔ P 47356577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5261842 ≠ iter k 47356577 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1141: u = 11 + 1141*16 = 18267, B = 10521874, arrivals 101/101. -/
theorem cell3_arrivals :
    iter 101 10521874 = 1 ∧ iter 101 94696865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10521874 ↔ P 94696865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 3796436. -/
theorem cell3_meet : iter 30 10521874 = iter 30 94696865 := by
  decide +kernel
/-- Cell 4 at j = 1141: u = 19 + 1141*32 = 36531, B = 21041938, arrivals 102/118. -/
theorem cell4_arrivals :
    iter 102 21041938 = 1 ∧ iter 118 189377441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21041938 ↔ P 189377441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 21041938 = iter 117 189377441 := by
  decide +kernel
/-- Cell 5 at j = 1141: u = 3 + 1141*64 = 73027, B = 42063634, arrivals 119/103. -/
theorem cell5_arrivals :
    iter 119 42063634 = 1 ∧ iter 103 378572705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42063634 ↔ P 378572705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 118, value 2. -/
theorem cell5_meet : iter 118 42063634 = iter 118 378572705 := by
  decide +kernel
/-- Cell 6 at j = 1141: u = 99 + 1141*128 = 146147, B = 84180754, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 84180754 = 1 ∧ iter 120 757626785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84180754 ↔ P 757626785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 2847521. -/
theorem cell6_meet : iter 35 84180754 = iter 35 757626785 := by
  decide +kernel
/-- Cell 7 at j = 1141: u = 35 + 1141*256 = 292131, B = 168267538, arrivals 105/91. -/
theorem cell7_arrivals :
    iter 105 168267538 = 1 ∧ iter 91 1514407841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168267538 ↔ P 1514407841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 104, value 2. -/
theorem cell7_meet : iter 104 168267538 = iter 104 1514407841 := by
  decide +kernel
/-- Cell 8 at j = 1141: u = 419 + 1141*512 = 584611, B = 336736018, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 336736018 = 1 ∧ iter 138 3030624161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336736018 ↔ P 3030624161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 60, value 180407. -/
theorem cell8_meet : iter 60 336736018 = iter 60 3030624161 := by
  decide +kernel
/-- Cell 9 at j = 1141: u = 675 + 1141*1024 = 1169059, B = 673378066, arrivals 177/196. -/
theorem cell9_arrivals :
    iter 177 673378066 = 1 ∧ iter 196 6060402593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 673378066 ↔ P 6060402593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 673378066 ≠ iter k 6060402593 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1141: u = 163 + 1141*2048 = 2336931, B = 1346072338, arrivals 170/178. -/
theorem cell10_arrivals :
    iter 170 1346072338 = 1 ∧ iter 178 12114651041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1346072338 ↔ P 12114651041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 1346072338 = iter 177 12114651041 := by
  decide +kernel
/-- Cell 11 at j = 1141: u = 1187 + 1141*4096 = 4674723, B = 2692640530, arrivals 179/179. -/
theorem cell11_arrivals :
    iter 179 2692640530 = 1 ∧ iter 179 24233764769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2692640530 ↔ P 24233764769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 53974496. -/
theorem cell11_meet : iter 31 2692640530 = iter 31 24233764769 := by
  decide +kernel
/-- Cell 12 at j = 1141: u = 7331 + 1141*8192 = 9354403, B = 5388136210, arrivals 199/199. -/
theorem cell12_arrivals :
    iter 199 5388136210 = 1 ∧ iter 199 48493225889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5388136210 ↔ P 48493225889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 55, value 3421244. -/
theorem cell12_meet : iter 55 5388136210 = iter 55 48493225889 := by
  decide +kernel
/-- Cell 13 at j = 1141: u = 3235 + 1141*16384 = 18697379, B = 10769690386, arrivals 116/127. -/
theorem cell13_arrivals :
    iter 116 10769690386 = 1 ∧ iter 127 96927213473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10769690386 ↔ P 96927213473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10769690386 ≠ iter k 96927213473 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1141: u = 11427 + 1141*32768 = 37399715, B = 21542235922, arrivals 220/220. -/
theorem cell14_arrivals :
    iter 220 21542235922 = 1 ∧ iter 220 193880123297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21542235922 ↔ P 193880123297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 71969708. -/
theorem cell14_meet : iter 32 21542235922 = iter 32 193880123297 := by
  decide +kernel
/-- Cell 16 at j = 1141: u = 27811 + 1141*131072 = 149580963, B = 86158634770, arrivals 130/184. -/
theorem cell16_arrivals :
    iter 130 86158634770 = 1 ∧ iter 184 775427712929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86158634770 ↔ P 775427712929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 86158634770 = iter 183 775427712929 := by
  decide +kernel
/-- Cell 17 at j = 1141: u = 224419 + 1141*262144 = 299330723, B = 172414496530, arrivals 115/204. -/
theorem cell17_arrivals :
    iter 115 172414496530 = 1 ∧ iter 204 1551730468769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172414496530 ↔ P 1551730468769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 172414496530 ≠ iter k 1551730468769 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1141: u = 93347 + 1141*524288 = 598305955, B = 344624230162, arrivals 186/167. -/
theorem cell18_arrivals :
    iter 186 344624230162 = 1 ∧ iter 167 3101618071457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344624230162 ↔ P 3101618071457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 344624230162 ≠ iter k 3101618071457 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1141: u = 409824419 + 1141*452984832 = 517265517731, B = 297944938213138, arrivals 237/237. -/
theorem cell28_arrivals :
    iter 237 297944938213138 = 1 ∧ iter 237 2681504443918241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297944938213138 ↔ P 2681504443918241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 4152157670. -/
theorem cell28_meet : iter 51 297944938213138 = iter 51 2681504443918241 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1141: [2, 9, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5261842 ≠ iter k 47356577 ∧
    iter k 673378066 ≠ iter k 6060402593 ∧
    iter k 10769690386 ≠ iter k 96927213473 ∧
    iter k 172414496530 ≠ iter k 1551730468769 ∧
    iter k 344624230162 ≠ iter k 3101618071457 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1141
