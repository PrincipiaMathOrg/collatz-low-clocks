set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 392.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 392, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 392 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 392.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ392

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










/-- Cell 0 at j = 392: u = 0 + 392*2 = 784, B = 451666, arrivals 122/95. -/
theorem cell0_arrivals :
    iter 122 451666 = 1 ∧ iter 95 4064993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451666 ↔ P 4064993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 451666 ≠ iter k 4064993 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 392: u = 1 + 392*4 = 1569, B = 903826, arrivals 77/131. -/
theorem cell1_arrivals :
    iter 77 903826 = 1 ∧ iter 131 8134433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 903826 ↔ P 8134433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 903826 = iter 130 8134433 := by
  decide +kernel
/-- Cell 2 at j = 392: u = 7 + 392*8 = 3143, B = 1810450, arrivals 78/94. -/
theorem cell2_arrivals :
    iter 78 1810450 = 1 ∧ iter 94 16294049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1810450 ↔ P 16294049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 93, value 2. -/
theorem cell2_meet : iter 93 1810450 = iter 93 16294049 := by
  decide +kernel
/-- Cell 3 at j = 392: u = 11 + 392*16 = 6283, B = 3619090, arrivals 152/87. -/
theorem cell3_arrivals :
    iter 152 3619090 = 1 ∧ iter 87 32571809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3619090 ↔ P 32571809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3619090 ≠ iter k 32571809 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 392: u = 19 + 392*32 = 12563, B = 7236370, arrivals 88/96. -/
theorem cell4_arrivals :
    iter 88 7236370 = 1 ∧ iter 96 65127329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7236370 ↔ P 65127329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 95, value 2. -/
theorem cell4_meet : iter 95 7236370 = iter 95 65127329 := by
  decide +kernel
/-- Cell 5 at j = 392: u = 3 + 392*64 = 25091, B = 14452498, arrivals 135/127. -/
theorem cell5_arrivals :
    iter 135 14452498 = 1 ∧ iter 127 130072481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14452498 ↔ P 130072481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 134, value 2. -/
theorem cell5_meet : iter 134 14452498 = iter 134 130072481 := by
  decide +kernel
/-- Cell 6 at j = 392: u = 99 + 392*128 = 50275, B = 28958482, arrivals 98/98. -/
theorem cell6_arrivals :
    iter 98 28958482 = 1 ∧ iter 98 260626337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28958482 ↔ P 260626337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 1223066. -/
theorem cell6_meet : iter 22 28958482 = iter 22 260626337 := by
  decide +kernel
/-- Cell 7 at j = 392: u = 35 + 392*256 = 100387, B = 57822994, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 57822994 = 1 ∧ iter 137 520406945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57822994 ↔ P 520406945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 5788829. -/
theorem cell7_meet : iter 16 57822994 = iter 16 520406945 := by
  decide +kernel
/-- Cell 8 at j = 392: u = 419 + 392*512 = 201123, B = 115846930, arrivals 214/214. -/
theorem cell8_arrivals :
    iter 214 115846930 = 1 ∧ iter 214 1042622369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115846930 ↔ P 1042622369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 8698331. -/
theorem cell8_meet : iter 18 115846930 = iter 18 1042622369 := by
  decide +kernel
/-- Cell 9 at j = 392: u = 675 + 392*1024 = 402083, B = 231599890, arrivals 177/177. -/
theorem cell9_arrivals :
    iter 177 231599890 = 1 ∧ iter 177 2084399009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231599890 ↔ P 2084399009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 4890827. -/
theorem cell9_meet : iter 23 231599890 = iter 23 2084399009 := by
  decide +kernel
/-- Cell 10 at j = 392: u = 163 + 392*2048 = 802979, B = 462515986, arrivals 159/197. -/
theorem cell10_arrivals :
    iter 159 462515986 = 1 ∧ iter 197 4162643873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462515986 ↔ P 4162643873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 462515986 = iter 196 4162643873 := by
  decide +kernel
/-- Cell 11 at j = 392: u = 1187 + 392*4096 = 1606819, B = 925527826, arrivals 141/87. -/
theorem cell11_arrivals :
    iter 141 925527826 = 1 ∧ iter 87 8329750433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 925527826 ↔ P 8329750433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 925527826 = iter 140 8329750433 := by
  decide +kernel
/-- Cell 12 at j = 392: u = 7331 + 392*8192 = 3218595, B = 1853910802, arrivals 104/145. -/
theorem cell12_arrivals :
    iter 104 1853910802 = 1 ∧ iter 145 16685197217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1853910802 ↔ P 16685197217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1853910802 ≠ iter k 16685197217 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 392: u = 3235 + 392*16384 = 6425763, B = 3701239570, arrivals 127/127. -/
theorem cell13_arrivals :
    iter 127 3701239570 = 1 ∧ iter 127 33311156129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3701239570 ↔ P 33311156129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 66848249. -/
theorem cell13_meet : iter 47 3701239570 = iter 47 33311156129 := by
  decide +kernel
/-- Cell 14 at j = 392: u = 11427 + 392*32768 = 12856483, B = 7405334290, arrivals 182/182. -/
theorem cell14_arrivals :
    iter 182 7405334290 = 1 ∧ iter 182 66648008609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7405334290 ↔ P 66648008609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 42, value 5870972. -/
theorem cell14_meet : iter 42 7405334290 = iter 42 66648008609 := by
  decide +kernel
/-- Cell 16 at j = 392: u = 27811 + 392*131072 = 51408035, B = 29611028242, arrivals 165/203. -/
theorem cell16_arrivals :
    iter 165 29611028242 = 1 ∧ iter 203 266499254177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29611028242 ↔ P 266499254177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 202, value 2. -/
theorem cell16_meet : iter 202 29611028242 = iter 202 266499254177 := by
  decide +kernel
/-- Cell 17 at j = 392: u = 224419 + 392*262144 = 102984867, B = 59319283474, arrivals 128/185. -/
theorem cell17_arrivals :
    iter 128 59319283474 = 1 ∧ iter 185 533873551265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59319283474 ↔ P 533873551265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 59319283474 ≠ iter k 533873551265 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 392: u = 93347 + 392*524288 = 205614243, B = 118433804050, arrivals 148/148. -/
theorem cell18_arrivals :
    iter 148 118433804050 = 1 ∧ iter 148 1065904236449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118433804050 ↔ P 1065904236449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 133, value 38. -/
theorem cell18_meet : iter 133 118433804050 = iter 133 1065904236449 := by
  decide +kernel
/-- Cell 28 at j = 392: u = 409824419 + 392*452984832 = 177979878563, B = 102516410052370, arrivals 340/191. -/
theorem cell28_arrivals :
    iter 340 102516410052370 = 1 ∧ iter 191 922647690471329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102516410052370 ↔ P 922647690471329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 102516410052370 ≠ iter k 922647690471329 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 392: [0, 3, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 451666 ≠ iter k 4064993 ∧
    iter k 3619090 ≠ iter k 32571809 ∧
    iter k 1853910802 ≠ iter k 16685197217 ∧
    iter k 59319283474 ≠ iter k 533873551265 ∧
    iter k 102516410052370 ≠ iter k 922647690471329 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ392
