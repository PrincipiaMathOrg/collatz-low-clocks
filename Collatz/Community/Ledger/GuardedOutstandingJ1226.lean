set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1226.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1226, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1226 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1226.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1226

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










/-- Cell 0 at j = 1226: u = 0 + 1226*2 = 2452, B = 1412434, arrivals 73/111. -/
theorem cell0_arrivals :
    iter 73 1412434 = 1 ∧ iter 111 12711905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1412434 ↔ P 12711905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 1412434 = iter 110 12711905 := by
  decide +kernel
/-- Cell 1 at j = 1226: u = 1 + 1226*4 = 4905, B = 2825362, arrivals 74/58. -/
theorem cell1_arrivals :
    iter 74 2825362 = 1 ∧ iter 58 25428257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2825362 ↔ P 25428257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 73, value 2. -/
theorem cell1_meet : iter 73 2825362 = iter 73 25428257 := by
  decide +kernel
/-- Cell 2 at j = 1226: u = 7 + 1226*8 = 9815, B = 5653522, arrivals 113/132. -/
theorem cell2_arrivals :
    iter 113 5653522 = 1 ∧ iter 132 50881697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5653522 ↔ P 50881697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5653522 ≠ iter k 50881697 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1226: u = 11 + 1226*16 = 19627, B = 11305234, arrivals 103/122. -/
theorem cell3_arrivals :
    iter 103 11305234 = 1 ∧ iter 122 101747105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11305234 ↔ P 101747105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11305234 ≠ iter k 101747105 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1226: u = 19 + 1226*32 = 39251, B = 22608658, arrivals 115/126. -/
theorem cell4_arrivals :
    iter 115 22608658 = 1 ∧ iter 126 203477921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22608658 ↔ P 203477921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22608658 ≠ iter k 203477921 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1226: u = 3 + 1226*64 = 78467, B = 45197074, arrivals 162/108. -/
theorem cell5_arrivals :
    iter 162 45197074 = 1 ∧ iter 108 406773665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45197074 ↔ P 406773665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 161, value 2. -/
theorem cell5_meet : iter 161 45197074 = iter 161 406773665 := by
  decide +kernel
/-- Cell 6 at j = 1226: u = 99 + 1226*128 = 157027, B = 90447634, arrivals 106/106. -/
theorem cell6_arrivals :
    iter 106 90447634 = 1 ∧ iter 106 814028705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90447634 ↔ P 814028705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 4834775. -/
theorem cell6_meet : iter 28 90447634 = iter 28 814028705 := by
  decide +kernel
/-- Cell 7 at j = 1226: u = 35 + 1226*256 = 313891, B = 180801298, arrivals 110/137. -/
theorem cell7_arrivals :
    iter 110 180801298 = 1 ∧ iter 137 1627211681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180801298 ↔ P 1627211681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 180801298 ≠ iter k 1627211681 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1226: u = 419 + 1226*512 = 628131, B = 361803538, arrivals 165/138. -/
theorem cell8_arrivals :
    iter 165 361803538 = 1 ∧ iter 138 3256231841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361803538 ↔ P 3256231841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 361803538 ≠ iter k 3256231841 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1226: u = 675 + 1226*1024 = 1256099, B = 723513106, arrivals 128/166. -/
theorem cell9_arrivals :
    iter 128 723513106 = 1 ∧ iter 166 6511617953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 723513106 ↔ P 6511617953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 165, value 2. -/
theorem cell9_meet : iter 165 723513106 = iter 165 6511617953 := by
  decide +kernel
/-- Cell 10 at j = 1226: u = 163 + 1226*2048 = 2511011, B = 1446342418, arrivals 132/121. -/
theorem cell10_arrivals :
    iter 132 1446342418 = 1 ∧ iter 121 13017081761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1446342418 ↔ P 13017081761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1446342418 ≠ iter k 13017081761 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1226: u = 1187 + 1226*4096 = 5022883, B = 2893180690, arrivals 68/130. -/
theorem cell11_arrivals :
    iter 68 2893180690 = 1 ∧ iter 130 26038626209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2893180690 ↔ P 26038626209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 129, value 2. -/
theorem cell11_meet : iter 129 2893180690 = iter 129 26038626209 := by
  decide +kernel
/-- Cell 12 at j = 1226: u = 7331 + 1226*8192 = 10050723, B = 5789216530, arrivals 188/226. -/
theorem cell12_arrivals :
    iter 188 5789216530 = 1 ∧ iter 226 52102948769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5789216530 ↔ P 52102948769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 225, value 2. -/
theorem cell12_meet : iter 225 5789216530 = iter 225 52102948769 := by
  decide +kernel
/-- Cell 13 at j = 1226: u = 3235 + 1226*16384 = 20090019, B = 11571851026, arrivals 116/197. -/
theorem cell13_arrivals :
    iter 116 11571851026 = 1 ∧ iter 197 104146659233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11571851026 ↔ P 104146659233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11571851026 ≠ iter k 104146659233 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1226: u = 11427 + 1226*32768 = 40184995, B = 23146557202, arrivals 190/209. -/
theorem cell14_arrivals :
    iter 190 23146557202 = 1 ∧ iter 209 208319014817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23146557202 ↔ P 208319014817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23146557202 ≠ iter k 208319014817 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1226: u = 27811 + 1226*131072 = 160722083, B = 92575919890, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 92575919890 = 1 ∧ iter 192 833183279009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92575919890 ↔ P 833183279009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 51, value 11611235. -/
theorem cell16_meet : iter 51 92575919890 = iter 51 833183279009 := by
  decide +kernel
/-- Cell 17 at j = 1226: u = 224419 + 1226*262144 = 321612963, B = 185249066770, arrivals 128/258. -/
theorem cell17_arrivals :
    iter 128 185249066770 = 1 ∧ iter 258 1667241600929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185249066770 ↔ P 1667241600929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 257, value 2. -/
theorem cell17_meet : iter 257 185249066770 = iter 257 1667241600929 := by
  decide +kernel
/-- Cell 18 at j = 1226: u = 93347 + 1226*524288 = 642870435, B = 370293370642, arrivals 202/194. -/
theorem cell18_arrivals :
    iter 202 370293370642 = 1 ∧ iter 194 3332640335777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370293370642 ↔ P 3332640335777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 370293370642 = iter 201 3332640335777 := by
  decide +kernel
/-- Cell 28 at j = 1226: u = 409824419 + 1226*452984832 = 555769228451, B = 320123075587858, arrivals 264/142. -/
theorem cell28_arrivals :
    iter 264 320123075587858 = 1 ∧ iter 142 2881107680290721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320123075587858 ↔ P 2881107680290721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 263, value 2. -/
theorem cell28_meet : iter 263 320123075587858 = iter 263 2881107680290721 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1226: [2, 3, 4, 7, 8, 10, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5653522 ≠ iter k 50881697 ∧
    iter k 11305234 ≠ iter k 101747105 ∧
    iter k 22608658 ≠ iter k 203477921 ∧
    iter k 180801298 ≠ iter k 1627211681 ∧
    iter k 361803538 ≠ iter k 3256231841 ∧
    iter k 1446342418 ≠ iter k 13017081761 ∧
    iter k 11571851026 ≠ iter k 104146659233 ∧
    iter k 23146557202 ≠ iter k 208319014817 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1226
