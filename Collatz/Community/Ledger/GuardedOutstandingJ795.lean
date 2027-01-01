set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 795.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 795, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 795 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 795.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ795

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










/-- Cell 0 at j = 795: u = 0 + 795*2 = 1590, B = 915922, arrivals 74/112. -/
theorem cell0_arrivals :
    iter 74 915922 = 1 ∧ iter 112 8243297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 915922 ↔ P 8243297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 2. -/
theorem cell0_meet : iter 111 915922 = iter 111 8243297 := by
  decide +kernel
/-- Cell 1 at j = 795: u = 1 + 795*4 = 3181, B = 1832338, arrivals 67/67. -/
theorem cell1_arrivals :
    iter 67 1832338 = 1 ∧ iter 67 16491041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1832338 ↔ P 16491041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 45, value 1640. -/
theorem cell1_meet : iter 45 1832338 = iter 45 16491041 := by
  decide +kernel
/-- Cell 2 at j = 795: u = 7 + 795*8 = 6367, B = 3667474, arrivals 152/76. -/
theorem cell2_arrivals :
    iter 152 3667474 = 1 ∧ iter 76 33007265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3667474 ↔ P 33007265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 151, value 2. -/
theorem cell2_meet : iter 151 3667474 = iter 151 33007265 := by
  decide +kernel
/-- Cell 3 at j = 795: u = 11 + 795*16 = 12731, B = 7333138, arrivals 126/126. -/
theorem cell3_arrivals :
    iter 126 7333138 = 1 ∧ iter 126 65998241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7333138 ↔ P 65998241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 440984. -/
theorem cell3_meet : iter 31 7333138 = iter 31 65998241 := by
  decide +kernel
/-- Cell 4 at j = 795: u = 19 + 795*32 = 25459, B = 14664466, arrivals 154/143. -/
theorem cell4_arrivals :
    iter 154 14664466 = 1 ∧ iter 143 131980193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14664466 ↔ P 131980193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14664466 ≠ iter k 131980193 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 795: u = 3 + 795*64 = 50883, B = 29308690, arrivals 136/79. -/
theorem cell5_arrivals :
    iter 136 29308690 = 1 ∧ iter 79 263778209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29308690 ↔ P 263778209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 29308690 ≠ iter k 263778209 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 795: u = 99 + 795*128 = 101859, B = 58670866, arrivals 118/118. -/
theorem cell6_arrivals :
    iter 118 58670866 = 1 ∧ iter 118 528037793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58670866 ↔ P 528037793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 23815397. -/
theorem cell6_meet : iter 33 58670866 = iter 33 528037793 := by
  decide +kernel
/-- Cell 7 at j = 795: u = 35 + 795*256 = 203555, B = 117247762, arrivals 176/157. -/
theorem cell7_arrivals :
    iter 176 117247762 = 1 ∧ iter 157 1055229857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117247762 ↔ P 1055229857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 117247762 ≠ iter k 1055229857 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 795: u = 419 + 795*512 = 407459, B = 234696466, arrivals 147/147. -/
theorem cell8_arrivals :
    iter 147 234696466 = 1 ∧ iter 147 2112268193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234696466 ↔ P 2112268193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 90, value 45380. -/
theorem cell8_meet : iter 90 234696466 = iter 90 2112268193 := by
  decide +kernel
/-- Cell 9 at j = 795: u = 675 + 795*1024 = 814755, B = 469298962, arrivals 132/167. -/
theorem cell9_arrivals :
    iter 132 469298962 = 1 ∧ iter 167 4223690657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469298962 ↔ P 4223690657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 469298962 ≠ iter k 4223690657 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 795: u = 163 + 795*2048 = 1628323, B = 937914130, arrivals 106/84. -/
theorem cell10_arrivals :
    iter 106 937914130 = 1 ∧ iter 84 8441227169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 937914130 ↔ P 8441227169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 105, value 2. -/
theorem cell10_meet : iter 105 937914130 = iter 105 8441227169 := by
  decide +kernel
/-- Cell 11 at j = 795: u = 1187 + 795*4096 = 3257507, B = 1876324114, arrivals 180/180. -/
theorem cell11_arrivals :
    iter 180 1876324114 = 1 ∧ iter 180 16886917025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1876324114 ↔ P 16886917025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 92, value 3359. -/
theorem cell11_meet : iter 92 1876324114 = iter 92 16886917025 := by
  decide +kernel
/-- Cell 12 at j = 795: u = 7331 + 795*8192 = 6519971, B = 3755503378, arrivals 124/162. -/
theorem cell12_arrivals :
    iter 124 3755503378 = 1 ∧ iter 162 33799530401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3755503378 ↔ P 33799530401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 3755503378 = iter 161 33799530401 := by
  decide +kernel
/-- Cell 13 at j = 795: u = 3235 + 795*16384 = 13028515, B = 7504424722, arrivals 220/174. -/
theorem cell13_arrivals :
    iter 220 7504424722 = 1 ∧ iter 174 67539822497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7504424722 ↔ P 67539822497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 219, value 2. -/
theorem cell13_meet : iter 219 7504424722 = iter 219 67539822497 := by
  decide +kernel
/-- Cell 14 at j = 795: u = 11427 + 795*32768 = 26061987, B = 15011704594, arrivals 126/153. -/
theorem cell14_arrivals :
    iter 126 15011704594 = 1 ∧ iter 153 135105341345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15011704594 ↔ P 135105341345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15011704594 ≠ iter k 135105341345 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 795: u = 27811 + 795*131072 = 104230051, B = 60036509458, arrivals 128/128. -/
theorem cell16_arrivals :
    iter 128 60036509458 = 1 ∧ iter 128 540328585121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60036509458 ↔ P 540328585121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 118858601. -/
theorem cell16_meet : iter 28 60036509458 = iter 28 540328585121 := by
  decide +kernel
/-- Cell 17 at j = 795: u = 224419 + 795*262144 = 208628899, B = 120170245906, arrivals 156/159. -/
theorem cell17_arrivals :
    iter 156 120170245906 = 1 ∧ iter 159 1081532213153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120170245906 ↔ P 1081532213153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 120170245906 ≠ iter k 1081532213153 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 795: u = 93347 + 795*524288 = 416902307, B = 240135728914, arrivals 130/130. -/
theorem cell18_arrivals :
    iter 130 240135728914 = 1 ∧ iter 130 2161221560225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240135728914 ↔ P 2161221560225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 54, value 3764846. -/
theorem cell18_meet : iter 54 240135728914 = iter 54 2161221560225 := by
  decide +kernel
/-- Cell 28 at j = 795: u = 409824419 + 795*452984832 = 360532765859, B = 207666873134866, arrivals 165/165. -/
theorem cell28_arrivals :
    iter 165 207666873134866 = 1 ∧ iter 165 1869001858213793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207666873134866 ↔ P 1869001858213793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 77, value 5569118921. -/
theorem cell28_meet : iter 77 207666873134866 = iter 77 1869001858213793 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 795: [4, 5, 7, 9, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14664466 ≠ iter k 131980193 ∧
    iter k 29308690 ≠ iter k 263778209 ∧
    iter k 117247762 ≠ iter k 1055229857 ∧
    iter k 469298962 ≠ iter k 4223690657 ∧
    iter k 15011704594 ≠ iter k 135105341345 ∧
    iter k 120170245906 ≠ iter k 1081532213153 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ795
