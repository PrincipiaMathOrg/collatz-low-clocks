set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1701.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1701, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1701 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1701.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1701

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










/-- Cell 0 at j = 1701: u = 0 + 1701*2 = 3402, B = 1959634, arrivals 83/121. -/
theorem cell0_arrivals :
    iter 83 1959634 = 1 ∧ iter 121 17636705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1959634 ↔ P 17636705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 120, value 2. -/
theorem cell0_meet : iter 120 1959634 = iter 120 17636705 := by
  decide +kernel
/-- Cell 1 at j = 1701: u = 1 + 1701*4 = 6805, B = 3919762, arrivals 65/103. -/
theorem cell1_arrivals :
    iter 65 3919762 = 1 ∧ iter 103 35277857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3919762 ↔ P 35277857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 102, value 2. -/
theorem cell1_meet : iter 102 3919762 = iter 102 35277857 := by
  decide +kernel
/-- Cell 2 at j = 1701: u = 7 + 1701*8 = 13615, B = 7842322, arrivals 115/115. -/
theorem cell2_arrivals :
    iter 115 7842322 = 1 ∧ iter 115 70580897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7842322 ↔ P 70580897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 43, value 83936. -/
theorem cell2_meet : iter 43 7842322 = iter 43 70580897 := by
  decide +kernel
/-- Cell 3 at j = 1701: u = 11 + 1701*16 = 27227, B = 15682834, arrivals 70/162. -/
theorem cell3_arrivals :
    iter 70 15682834 = 1 ∧ iter 162 141145505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15682834 ↔ P 141145505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 161, value 2. -/
theorem cell3_meet : iter 161 15682834 = iter 161 141145505 := by
  decide +kernel
/-- Cell 4 at j = 1701: u = 19 + 1701*32 = 54451, B = 31363858, arrivals 106/163. -/
theorem cell4_arrivals :
    iter 106 31363858 = 1 ∧ iter 163 282274721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31363858 ↔ P 282274721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 31363858 ≠ iter k 282274721 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1701: u = 3 + 1701*64 = 108867, B = 62707474, arrivals 110/107. -/
theorem cell5_arrivals :
    iter 110 62707474 = 1 ∧ iter 107 564367265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62707474 ↔ P 564367265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 62707474 ≠ iter k 564367265 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1701: u = 99 + 1701*128 = 217827, B = 125468434, arrivals 119/119. -/
theorem cell6_arrivals :
    iter 119 125468434 = 1 ∧ iter 119 1129215905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125468434 ↔ P 1129215905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 15897530. -/
theorem cell6_meet : iter 22 125468434 = iter 22 1129215905 := by
  decide +kernel
/-- Cell 7 at j = 1701: u = 35 + 1701*256 = 435491, B = 250842898, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 250842898 = 1 ∧ iter 109 2257586081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250842898 ↔ P 2257586081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 32, value 2514098. -/
theorem cell7_meet : iter 32 250842898 = iter 32 2257586081 := by
  decide +kernel
/-- Cell 8 at j = 1701: u = 419 + 1701*512 = 871331, B = 501886738, arrivals 110/110. -/
theorem cell8_arrivals :
    iter 110 501886738 = 1 ∧ iter 110 4516980641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501886738 ↔ P 4516980641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 53655554. -/
theorem cell8_meet : iter 27 501886738 = iter 27 4516980641 := by
  decide +kernel
/-- Cell 9 at j = 1701: u = 675 + 1701*1024 = 1742499, B = 1003679506, arrivals 168/168. -/
theorem cell9_arrivals :
    iter 168 1003679506 = 1 ∧ iter 168 9033115553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1003679506 ↔ P 9033115553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 54, value 424865. -/
theorem cell9_meet : iter 54 1003679506 = iter 54 9033115553 := by
  decide +kernel
/-- Cell 10 at j = 1701: u = 163 + 1701*2048 = 3483811, B = 2006675218, arrivals 131/150. -/
theorem cell10_arrivals :
    iter 131 2006675218 = 1 ∧ iter 150 18060076961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2006675218 ↔ P 18060076961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2006675218 ≠ iter k 18060076961 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1701: u = 1187 + 1701*4096 = 6968483, B = 4013846290, arrivals 113/113. -/
theorem cell11_arrivals :
    iter 113 4013846290 = 1 ∧ iter 113 36124616609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4013846290 ↔ P 36124616609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 101830061. -/
theorem cell11_meet : iter 37 4013846290 = iter 37 36124616609 := by
  decide +kernel
/-- Cell 12 at j = 1701: u = 7331 + 1701*8192 = 13941923, B = 8030547730, arrivals 125/114. -/
theorem cell12_arrivals :
    iter 125 8030547730 = 1 ∧ iter 114 72274929569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8030547730 ↔ P 72274929569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8030547730 ≠ iter k 72274929569 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1701: u = 3235 + 1701*16384 = 27872419, B = 16054513426, arrivals 180/153. -/
theorem cell13_arrivals :
    iter 180 16054513426 = 1 ∧ iter 153 144490620833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16054513426 ↔ P 144490620833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16054513426 ≠ iter k 144490620833 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1701: u = 11427 + 1701*32768 = 55749795, B = 32111882002, arrivals 181/257. -/
theorem cell14_arrivals :
    iter 181 32111882002 = 1 ∧ iter 257 289006938017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32111882002 ↔ P 289006938017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 256, value 2. -/
theorem cell14_meet : iter 256 32111882002 = iter 256 289006938017 := by
  decide +kernel
/-- Cell 16 at j = 1701: u = 27811 + 1701*131072 = 222981283, B = 128437219090, arrivals 129/121. -/
theorem cell16_arrivals :
    iter 129 128437219090 = 1 ∧ iter 121 1155934971809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128437219090 ↔ P 1155934971809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 128, value 2. -/
theorem cell16_meet : iter 128 128437219090 = iter 128 1155934971809 := by
  decide +kernel
/-- Cell 17 at j = 1701: u = 224419 + 1701*262144 = 446131363, B = 256971665170, arrivals 157/287. -/
theorem cell17_arrivals :
    iter 157 256971665170 = 1 ∧ iter 287 2312744986529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256971665170 ↔ P 2312744986529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 286, value 2. -/
theorem cell17_meet : iter 286 256971665170 = iter 286 2312744986529 := by
  decide +kernel
/-- Cell 18 at j = 1701: u = 93347 + 1701*524288 = 891907235, B = 513738567442, arrivals 158/231. -/
theorem cell18_arrivals :
    iter 158 513738567442 = 1 ∧ iter 231 4623647106977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513738567442 ↔ P 4623647106977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 513738567442 ≠ iter k 4623647106977 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1701: u = 409824419 + 1701*452984832 = 770937023651, B = 444059725623058, arrivals 293/293. -/
theorem cell28_arrivals :
    iter 293 444059725623058 = 1 ∧ iter 293 3996537530607521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444059725623058 ↔ P 3996537530607521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 108, value 6445173746. -/
theorem cell28_meet : iter 108 444059725623058 = iter 108 3996537530607521 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1701: [4, 5, 10, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 31363858 ≠ iter k 282274721 ∧
    iter k 62707474 ≠ iter k 564367265 ∧
    iter k 2006675218 ≠ iter k 18060076961 ∧
    iter k 8030547730 ≠ iter k 72274929569 ∧
    iter k 16054513426 ≠ iter k 144490620833 ∧
    iter k 513738567442 ≠ iter k 4623647106977 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1701
