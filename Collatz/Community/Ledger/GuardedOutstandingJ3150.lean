set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3150.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3150, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3150 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3150.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3150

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










/-- Cell 0 at j = 3150: u = 0 + 3150*2 = 6300, B = 3628882, arrivals 114/114. -/
theorem cell0_arrivals :
    iter 114 3628882 = 1 ∧ iter 114 32659937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3628882 ↔ P 32659937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 87, value 209. -/
theorem cell0_meet : iter 87 3628882 = iter 87 32659937 := by
  decide +kernel
/-- Cell 1 at j = 3150: u = 1 + 3150*4 = 12601, B = 7258258, arrivals 88/80. -/
theorem cell1_arrivals :
    iter 88 7258258 = 1 ∧ iter 80 65324321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7258258 ↔ P 65324321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 87, value 2. -/
theorem cell1_meet : iter 87 7258258 = iter 87 65324321 := by
  decide +kernel
/-- Cell 2 at j = 3150: u = 7 + 3150*8 = 25207, B = 14519314, arrivals 127/154. -/
theorem cell2_arrivals :
    iter 127 14519314 = 1 ∧ iter 154 130673825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14519314 ↔ P 130673825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14519314 ≠ iter k 130673825 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3150: u = 11 + 3150*16 = 50411, B = 29036818, arrivals 193/101. -/
theorem cell3_arrivals :
    iter 193 29036818 = 1 ∧ iter 101 261331361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29036818 ↔ P 261331361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 192, value 2. -/
theorem cell3_meet : iter 192 29036818 = iter 192 261331361 := by
  decide +kernel
/-- Cell 4 at j = 3150: u = 19 + 3150*32 = 100819, B = 58071826, arrivals 83/91. -/
theorem cell4_arrivals :
    iter 83 58071826 = 1 ∧ iter 91 522646433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58071826 ↔ P 522646433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 90, value 2. -/
theorem cell4_meet : iter 90 58071826 = iter 90 522646433 := by
  decide +kernel
/-- Cell 5 at j = 3150: u = 3 + 3150*64 = 201603, B = 116123410, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 116123410 = 1 ∧ iter 119 1045110689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116123410 ↔ P 1045110689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 72, value 3692. -/
theorem cell5_meet : iter 72 116123410 = iter 72 1045110689 := by
  decide +kernel
/-- Cell 6 at j = 3150: u = 99 + 3150*128 = 403299, B = 232300306, arrivals 131/93. -/
theorem cell6_arrivals :
    iter 131 232300306 = 1 ∧ iter 93 2090702753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232300306 ↔ P 2090702753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 130, value 2. -/
theorem cell6_meet : iter 130 232300306 = iter 130 2090702753 := by
  decide +kernel
/-- Cell 7 at j = 3150: u = 35 + 3150*256 = 806435, B = 464506642, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 464506642 = 1 ∧ iter 132 4180559777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464506642 ↔ P 4180559777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 6539501. -/
theorem cell7_meet : iter 22 464506642 = iter 22 4180559777 := by
  decide +kernel
/-- Cell 8 at j = 3150: u = 419 + 3150*512 = 1613219, B = 929214226, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 929214226 = 1 ∧ iter 141 8362928033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 929214226 ↔ P 8362928033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 104654639. -/
theorem cell8_meet : iter 19 929214226 = iter 19 8362928033 := by
  decide +kernel
/-- Cell 9 at j = 3150: u = 675 + 3150*1024 = 3226275, B = 1858334482, arrivals 96/107. -/
theorem cell9_arrivals :
    iter 96 1858334482 = 1 ∧ iter 107 16725010337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1858334482 ↔ P 16725010337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1858334482 ≠ iter k 16725010337 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3150: u = 163 + 3150*2048 = 6451363, B = 3715985170, arrivals 181/162. -/
theorem cell10_arrivals :
    iter 181 3715985170 = 1 ∧ iter 162 33443866529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3715985170 ↔ P 33443866529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3715985170 ≠ iter k 33443866529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3150: u = 1187 + 3150*4096 = 12903587, B = 7432466194, arrivals 144/144. -/
theorem cell11_arrivals :
    iter 144 7432466194 = 1 ∧ iter 144 66892195745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7432466194 ↔ P 66892195745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 33107825. -/
theorem cell11_meet : iter 30 7432466194 = iter 30 66892195745 := by
  decide +kernel
/-- Cell 12 at j = 3150: u = 7331 + 3150*8192 = 25812131, B = 14867787538, arrivals 137/126. -/
theorem cell12_arrivals :
    iter 137 14867787538 = 1 ∧ iter 126 133810087841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14867787538 ↔ P 133810087841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14867787538 ≠ iter k 133810087841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3150: u = 3235 + 3150*16384 = 51612835, B = 29728993042, arrivals 165/127. -/
theorem cell13_arrivals :
    iter 165 29728993042 = 1 ∧ iter 127 267560937377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29728993042 ↔ P 267560937377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 2. -/
theorem cell13_meet : iter 164 29728993042 = iter 164 267560937377 := by
  decide +kernel
/-- Cell 14 at j = 3150: u = 11427 + 3150*32768 = 103230627, B = 59460841234, arrivals 128/128. -/
theorem cell14_arrivals :
    iter 128 59460841234 = 1 ∧ iter 128 535147571105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59460841234 ↔ P 535147571105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 103, value 12629. -/
theorem cell14_meet : iter 103 59460841234 = iter 103 535147571105 := by
  decide +kernel
/-- Cell 16 at j = 3150: u = 27811 + 3150*131072 = 412904611, B = 237833056018, arrivals 130/103. -/
theorem cell16_arrivals :
    iter 130 237833056018 = 1 ∧ iter 103 2140497504161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237833056018 ↔ P 2140497504161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 237833056018 ≠ iter k 2140497504161 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3150: u = 224419 + 3150*262144 = 825978019, B = 475763339026, arrivals 142/188. -/
theorem cell17_arrivals :
    iter 142 475763339026 = 1 ∧ iter 188 4281870051233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475763339026 ↔ P 4281870051233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 475763339026 = iter 187 4281870051233 := by
  decide +kernel
/-- Cell 18 at j = 3150: u = 93347 + 3150*524288 = 1651600547, B = 951321915154, arrivals 143/132. -/
theorem cell18_arrivals :
    iter 143 951321915154 = 1 ∧ iter 132 8561897236385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 951321915154 ↔ P 8561897236385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 951321915154 ≠ iter k 8561897236385 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3150: u = 409824419 + 3150*452984832 = 1427312045219, B = 822131738046226, arrivals 259/259. -/
theorem cell28_arrivals :
    iter 259 822131738046226 = 1 ∧ iter 259 7399185642416033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 822131738046226 ↔ P 7399185642416033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 105, value 1616636. -/
theorem cell28_meet : iter 105 822131738046226 = iter 105 7399185642416033 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3150: [2, 9, 10, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14519314 ≠ iter k 130673825 ∧
    iter k 1858334482 ≠ iter k 16725010337 ∧
    iter k 3715985170 ≠ iter k 33443866529 ∧
    iter k 14867787538 ≠ iter k 133810087841 ∧
    iter k 237833056018 ≠ iter k 2140497504161 ∧
    iter k 951321915154 ≠ iter k 8561897236385 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3150
