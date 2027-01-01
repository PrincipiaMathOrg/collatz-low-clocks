set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4076.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4076, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4076 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4076.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4076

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










/-- Cell 0 at j = 4076: u = 0 + 4076*2 = 8152, B = 4695634, arrivals 127/135. -/
theorem cell0_arrivals :
    iter 127 4695634 = 1 ∧ iter 135 42260705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4695634 ↔ P 42260705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 4695634 = iter 134 42260705 := by
  decide +kernel
/-- Cell 1 at j = 4076: u = 1 + 4076*4 = 16305, B = 9391762, arrivals 136/71. -/
theorem cell1_arrivals :
    iter 136 9391762 = 1 ∧ iter 71 84525857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9391762 ↔ P 84525857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9391762 ≠ iter k 84525857 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4076: u = 7 + 4076*8 = 32615, B = 18786322, arrivals 72/175. -/
theorem cell2_arrivals :
    iter 72 18786322 = 1 ∧ iter 175 169076897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18786322 ↔ P 169076897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18786322 ≠ iter k 169076897 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4076: u = 11 + 4076*16 = 65227, B = 37570834, arrivals 130/195. -/
theorem cell3_arrivals :
    iter 130 37570834 = 1 ∧ iter 195 338137505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37570834 ↔ P 338137505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37570834 ≠ iter k 338137505 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4076: u = 19 + 4076*32 = 130451, B = 75139858, arrivals 177/150. -/
theorem cell4_arrivals :
    iter 177 75139858 = 1 ∧ iter 150 676258721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75139858 ↔ P 676258721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75139858 ≠ iter k 676258721 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4076: u = 3 + 4076*64 = 260867, B = 150259474, arrivals 216/140. -/
theorem cell5_arrivals :
    iter 216 150259474 = 1 ∧ iter 140 1352335265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150259474 ↔ P 1352335265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 215, value 2. -/
theorem cell5_meet : iter 215 150259474 = iter 215 1352335265 := by
  decide +kernel
/-- Cell 6 at j = 4076: u = 99 + 4076*128 = 521827, B = 300572434, arrivals 141/141. -/
theorem cell6_arrivals :
    iter 141 300572434 = 1 ∧ iter 141 2705151905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300572434 ↔ P 2705151905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 12050066. -/
theorem cell6_meet : iter 30 300572434 = iter 30 2705151905 := by
  decide +kernel
/-- Cell 7 at j = 4076: u = 35 + 4076*256 = 1043491, B = 601050898, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 601050898 = 1 ∧ iter 142 5409458081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601050898 ↔ P 5409458081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 60172958. -/
theorem cell7_meet : iter 16 601050898 = iter 16 5409458081 := by
  decide +kernel
/-- Cell 8 at j = 4076: u = 419 + 4076*512 = 2087331, B = 1202302738, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 1202302738 = 1 ∧ iter 143 10820724641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1202302738 ↔ P 10820724641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 39, value 7625522. -/
theorem cell8_meet : iter 39 1202302738 = iter 39 10820724641 := by
  decide +kernel
/-- Cell 9 at j = 4076: u = 675 + 4076*1024 = 4174499, B = 2404511506, arrivals 182/182. -/
theorem cell9_arrivals :
    iter 182 2404511506 = 1 ∧ iter 182 21640603553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2404511506 ↔ P 21640603553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 154, value 1262. -/
theorem cell9_meet : iter 154 2404511506 = iter 154 21640603553 := by
  decide +kernel
/-- Cell 10 at j = 4076: u = 163 + 4076*2048 = 8347811, B = 4808339218, arrivals 137/118. -/
theorem cell10_arrivals :
    iter 137 4808339218 = 1 ∧ iter 118 43275052961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4808339218 ↔ P 43275052961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4808339218 ≠ iter k 43275052961 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4076: u = 1187 + 4076*4096 = 16696483, B = 9617174290, arrivals 222/119. -/
theorem cell11_arrivals :
    iter 222 9617174290 = 1 ∧ iter 119 86554568609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9617174290 ↔ P 86554568609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9617174290 ≠ iter k 86554568609 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4076: u = 7331 + 4076*8192 = 33397923, B = 19237203730, arrivals 147/204. -/
theorem cell12_arrivals :
    iter 147 19237203730 = 1 ∧ iter 204 173134833569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19237203730 ↔ P 173134833569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19237203730 ≠ iter k 173134833569 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4076: u = 3235 + 4076*16384 = 66784419, B = 38467825426, arrivals 224/213. -/
theorem cell13_arrivals :
    iter 224 38467825426 = 1 ∧ iter 213 346210428833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38467825426 ↔ P 346210428833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38467825426 ≠ iter k 346210428833 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4076: u = 11427 + 4076*32768 = 133573795, B = 76938506002, arrivals 225/236. -/
theorem cell14_arrivals :
    iter 225 76938506002 = 1 ∧ iter 236 692446554017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76938506002 ↔ P 692446554017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76938506002 ≠ iter k 692446554017 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4076: u = 27811 + 4076*131072 = 534277283, B = 307743715090, arrivals 151/105. -/
theorem cell16_arrivals :
    iter 151 307743715090 = 1 ∧ iter 105 2769693435809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307743715090 ↔ P 2769693435809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 150, value 2. -/
theorem cell16_meet : iter 150 307743715090 = iter 150 2769693435809 := by
  decide +kernel
/-- Cell 17 at j = 4076: u = 224419 + 4076*262144 = 1068723363, B = 615584657170, arrivals 136/190. -/
theorem cell17_arrivals :
    iter 136 615584657170 = 1 ∧ iter 190 5540261914529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615584657170 ↔ P 5540261914529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 189, value 2. -/
theorem cell17_meet : iter 189 615584657170 = iter 189 5540261914529 := by
  decide +kernel
/-- Cell 18 at j = 4076: u = 93347 + 4076*524288 = 2137091235, B = 1230964551442, arrivals 229/153. -/
theorem cell18_arrivals :
    iter 229 1230964551442 = 1 ∧ iter 153 11078680962977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1230964551442 ↔ P 11078680962977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 228, value 2. -/
theorem cell18_meet : iter 228 1230964551442 = iter 228 11078680962977 := by
  decide +kernel
/-- Cell 28 at j = 4076: u = 409824419 + 4076*452984832 = 1846775999651, B = 1063742975799058, arrivals 196/196. -/
theorem cell28_arrivals :
    iter 196 1063742975799058 = 1 ∧ iter 196 9573686782191521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1063742975799058 ↔ P 9573686782191521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 168, value 1262. -/
theorem cell28_meet : iter 168 1063742975799058 = iter 168 9573686782191521 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 4076: [1, 2, 3, 4, 10, 11, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9391762 ≠ iter k 84525857 ∧
    iter k 18786322 ≠ iter k 169076897 ∧
    iter k 37570834 ≠ iter k 338137505 ∧
    iter k 75139858 ≠ iter k 676258721 ∧
    iter k 4808339218 ≠ iter k 43275052961 ∧
    iter k 9617174290 ≠ iter k 86554568609 ∧
    iter k 19237203730 ≠ iter k 173134833569 ∧
    iter k 38467825426 ≠ iter k 346210428833 ∧
    iter k 76938506002 ≠ iter k 692446554017 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ4076
