set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 574.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 574, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 574 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 574.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ574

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










/-- Cell 0 at j = 574: u = 0 + 574*2 = 1148, B = 661330, arrivals 102/121. -/
theorem cell0_arrivals :
    iter 102 661330 = 1 ∧ iter 121 5951969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 661330 ↔ P 5951969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 661330 ≠ iter k 5951969 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 574: u = 1 + 574*4 = 2297, B = 1323154, arrivals 122/95. -/
theorem cell1_arrivals :
    iter 122 1323154 = 1 ∧ iter 95 11908385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1323154 ↔ P 11908385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1323154 ≠ iter k 11908385 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 574: u = 7 + 574*8 = 4599, B = 2649106, arrivals 85/142. -/
theorem cell2_arrivals :
    iter 85 2649106 = 1 ∧ iter 142 23841953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2649106 ↔ P 23841953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2649106 ≠ iter k 23841953 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 574: u = 11 + 574*16 = 9195, B = 5296402, arrivals 86/162. -/
theorem cell3_arrivals :
    iter 86 5296402 = 1 ∧ iter 162 47667617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5296402 ↔ P 47667617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 161, value 2. -/
theorem cell3_meet : iter 161 5296402 = iter 161 47667617 := by
  decide +kernel
/-- Cell 4 at j = 574: u = 19 + 574*32 = 18387, B = 10590994, arrivals 87/133. -/
theorem cell4_arrivals :
    iter 87 10590994 = 1 ∧ iter 133 95318945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10590994 ↔ P 95318945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 132, value 2. -/
theorem cell4_meet : iter 132 10590994 = iter 132 95318945 := by
  decide +kernel
/-- Cell 5 at j = 574: u = 3 + 574*64 = 36739, B = 21161746, arrivals 88/88. -/
theorem cell5_arrivals :
    iter 88 21161746 = 1 ∧ iter 88 190455713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21161746 ↔ P 190455713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 1005491. -/
theorem cell5_meet : iter 25 21161746 = iter 25 190455713 := by
  decide +kernel
/-- Cell 6 at j = 574: u = 99 + 574*128 = 73571, B = 42376978, arrivals 70/165. -/
theorem cell6_arrivals :
    iter 70 42376978 = 1 ∧ iter 165 381392801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42376978 ↔ P 381392801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 42376978 ≠ iter k 381392801 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 574: u = 35 + 574*256 = 146979, B = 84659986, arrivals 104/117. -/
theorem cell7_arrivals :
    iter 104 84659986 = 1 ∧ iter 117 761939873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84659986 ↔ P 761939873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 84659986 ≠ iter k 761939873 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 574: u = 419 + 574*512 = 294307, B = 169520914, arrivals 94/94. -/
theorem cell8_arrivals :
    iter 94 169520914 = 1 ∧ iter 94 1525688225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169520914 ↔ P 1525688225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 19092638. -/
theorem cell8_meet : iter 19 169520914 = iter 19 1525688225 := by
  decide +kernel
/-- Cell 9 at j = 574: u = 675 + 574*1024 = 588451, B = 338947858, arrivals 214/168. -/
theorem cell9_arrivals :
    iter 214 338947858 = 1 ∧ iter 168 3050530721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338947858 ↔ P 3050530721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 213, value 2. -/
theorem cell9_meet : iter 213 338947858 = iter 213 3050530721 := by
  decide +kernel
/-- Cell 10 at j = 574: u = 163 + 574*2048 = 1175715, B = 677211922, arrivals 93/177. -/
theorem cell10_arrivals :
    iter 93 677211922 = 1 ∧ iter 177 6094907297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 677211922 ↔ P 6094907297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 176, value 2. -/
theorem cell10_meet : iter 176 677211922 = iter 176 6094907297 := by
  decide +kernel
/-- Cell 11 at j = 574: u = 1187 + 574*4096 = 2352291, B = 1354919698, arrivals 121/94. -/
theorem cell11_arrivals :
    iter 121 1354919698 = 1 ∧ iter 94 12194277281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1354919698 ↔ P 12194277281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1354919698 ≠ iter k 12194277281 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 574: u = 7331 + 574*8192 = 4709539, B = 2712694546, arrivals 95/152. -/
theorem cell12_arrivals :
    iter 95 2712694546 = 1 ∧ iter 152 24414250913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2712694546 ↔ P 24414250913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2712694546 ≠ iter k 24414250913 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 574: u = 3235 + 574*16384 = 9407651, B = 5418807058, arrivals 218/218. -/
theorem cell13_arrivals :
    iter 218 5418807058 = 1 ∧ iter 218 48769263521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5418807058 ↔ P 48769263521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 36700991. -/
theorem cell13_meet : iter 50 5418807058 = iter 50 48769263521 := by
  decide +kernel
/-- Cell 14 at j = 574: u = 11427 + 574*32768 = 18820259, B = 10840469266, arrivals 97/97. -/
theorem cell14_arrivals :
    iter 97 10840469266 = 1 ∧ iter 97 97564223393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10840469266 ↔ P 97564223393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 59, value 47801. -/
theorem cell14_meet : iter 59 10840469266 = iter 59 97564223393 := by
  decide +kernel
/-- Cell 16 at j = 574: u = 27811 + 574*131072 = 75263139, B = 43351568146, arrivals 129/145. -/
theorem cell16_arrivals :
    iter 129 43351568146 = 1 ∧ iter 145 390164113313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43351568146 ↔ P 390164113313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 144, value 2. -/
theorem cell16_meet : iter 144 43351568146 = iter 144 390164113313 := by
  decide +kernel
/-- Cell 17 at j = 574: u = 224419 + 574*262144 = 150695075, B = 86800363282, arrivals 176/165. -/
theorem cell17_arrivals :
    iter 176 86800363282 = 1 ∧ iter 165 781203269537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86800363282 ↔ P 781203269537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 86800363282 ≠ iter k 781203269537 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 574: u = 93347 + 574*524288 = 301034659, B = 173395963666, arrivals 147/223. -/
theorem cell18_arrivals :
    iter 147 173395963666 = 1 ∧ iter 223 1560563672993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173395963666 ↔ P 1560563672993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 222, value 2. -/
theorem cell18_meet : iter 222 173395963666 = iter 222 1560563672993 := by
  decide +kernel
/-- Cell 28 at j = 574: u = 409824419 + 574*452984832 = 260423117987, B = 150003715960594, arrivals 190/190. -/
theorem cell28_arrivals :
    iter 190 150003715960594 = 1 ∧ iter 190 1350033443645345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150003715960594 ↔ P 1350033443645345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 72, value 19620101. -/
theorem cell28_meet : iter 72 150003715960594 = iter 72 1350033443645345 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 574: [0, 1, 2, 6, 7, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 661330 ≠ iter k 5951969 ∧
    iter k 1323154 ≠ iter k 11908385 ∧
    iter k 2649106 ≠ iter k 23841953 ∧
    iter k 42376978 ≠ iter k 381392801 ∧
    iter k 84659986 ≠ iter k 761939873 ∧
    iter k 1354919698 ≠ iter k 12194277281 ∧
    iter k 2712694546 ≠ iter k 24414250913 ∧
    iter k 86800363282 ≠ iter k 781203269537 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ574
