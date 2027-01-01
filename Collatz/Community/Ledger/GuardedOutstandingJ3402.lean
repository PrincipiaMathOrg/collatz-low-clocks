set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3402.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3402, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3402 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3402.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3402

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










/-- Cell 0 at j = 3402: u = 0 + 3402*2 = 6804, B = 3919186, arrivals 106/117. -/
theorem cell0_arrivals :
    iter 106 3919186 = 1 ∧ iter 117 35272673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3919186 ↔ P 35272673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3919186 ≠ iter k 35272673 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3402: u = 1 + 3402*4 = 13609, B = 7838866, arrivals 85/85. -/
theorem cell1_arrivals :
    iter 85 7838866 = 1 ∧ iter 85 70549793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7838866 ↔ P 70549793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 30, value 314264. -/
theorem cell1_meet : iter 30 7838866 = iter 30 70549793 := by
  decide +kernel
/-- Cell 2 at j = 3402: u = 7 + 3402*8 = 27223, B = 15680530, arrivals 124/86. -/
theorem cell2_arrivals :
    iter 124 15680530 = 1 ∧ iter 86 141124769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15680530 ↔ P 141124769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 15680530 = iter 123 141124769 := by
  decide +kernel
/-- Cell 3 at j = 3402: u = 11 + 3402*16 = 54443, B = 31359250, arrivals 182/247. -/
theorem cell3_arrivals :
    iter 182 31359250 = 1 ∧ iter 247 282233249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31359250 ↔ P 282233249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31359250 ≠ iter k 282233249 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3402: u = 19 + 3402*32 = 108883, B = 62716690, arrivals 69/248. -/
theorem cell4_arrivals :
    iter 69 62716690 = 1 ∧ iter 248 564450209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62716690 ↔ P 564450209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62716690 ≠ iter k 564450209 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3402: u = 3 + 3402*64 = 217731, B = 125413138, arrivals 89/89. -/
theorem cell5_arrivals :
    iter 89 125413138 = 1 ∧ iter 89 1128718241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125413138 ↔ P 1128718241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 5958947. -/
theorem cell5_meet : iter 25 125413138 = iter 25 1128718241 := by
  decide +kernel
/-- Cell 6 at j = 3402: u = 99 + 3402*128 = 435555, B = 250879762, arrivals 128/128. -/
theorem cell6_arrivals :
    iter 128 250879762 = 1 ∧ iter 128 2257917857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250879762 ↔ P 2257917857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 15893912. -/
theorem cell6_meet : iter 23 250879762 = iter 23 2257917857 := by
  decide +kernel
/-- Cell 7 at j = 3402: u = 35 + 3402*256 = 870947, B = 501665554, arrivals 148/213. -/
theorem cell7_arrivals :
    iter 148 501665554 = 1 ∧ iter 213 4514989985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501665554 ↔ P 4514989985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 501665554 ≠ iter k 4514989985 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3402: u = 419 + 3402*512 = 1742243, B = 1003532050, arrivals 111/92. -/
theorem cell8_arrivals :
    iter 111 1003532050 = 1 ∧ iter 92 9031788449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1003532050 ↔ P 9031788449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1003532050 ≠ iter k 9031788449 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3402: u = 675 + 3402*1024 = 3484323, B = 2006970130, arrivals 115/177. -/
theorem cell9_arrivals :
    iter 115 2006970130 = 1 ∧ iter 177 18062731169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2006970130 ↔ P 18062731169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 2006970130 = iter 176 18062731169 := by
  decide +kernel
/-- Cell 10 at j = 3402: u = 163 + 3402*2048 = 6967459, B = 4013256466, arrivals 116/113. -/
theorem cell10_arrivals :
    iter 116 4013256466 = 1 ∧ iter 113 36119308193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4013256466 ↔ P 36119308193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4013256466 ≠ iter k 36119308193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3402: u = 1187 + 3402*4096 = 13935779, B = 8027008786, arrivals 190/114. -/
theorem cell11_arrivals :
    iter 190 8027008786 = 1 ∧ iter 114 72243079073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8027008786 ↔ P 72243079073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 189, value 2. -/
theorem cell11_meet : iter 189 8027008786 = iter 189 72243079073 := by
  decide +kernel
/-- Cell 12 at j = 3402: u = 7331 + 3402*8192 = 27876515, B = 16056872722, arrivals 115/172. -/
theorem cell12_arrivals :
    iter 115 16056872722 = 1 ∧ iter 172 144511854497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16056872722 ↔ P 144511854497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16056872722 ≠ iter k 144511854497 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3402: u = 3235 + 3402*16384 = 55741603, B = 32107163410, arrivals 154/127. -/
theorem cell13_arrivals :
    iter 154 32107163410 = 1 ∧ iter 127 288964470689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32107163410 ↔ P 288964470689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32107163410 ≠ iter k 288964470689 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3402: u = 11427 + 3402*32768 = 111488163, B = 64217181970, arrivals 120/131. -/
theorem cell14_arrivals :
    iter 120 64217181970 = 1 ∧ iter 131 577954637729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64217181970 ↔ P 577954637729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 64217181970 ≠ iter k 577954637729 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3402: u = 27811 + 3402*131072 = 445934755, B = 256858418962, arrivals 203/157. -/
theorem cell16_arrivals :
    iter 203 256858418962 = 1 ∧ iter 157 2311725770657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256858418962 ↔ P 2311725770657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 202, value 2. -/
theorem cell16_meet : iter 202 256858418962 = iter 202 2311725770657 := by
  decide +kernel
/-- Cell 17 at j = 3402: u = 224419 + 3402*262144 = 892038307, B = 513814064914, arrivals 177/177. -/
theorem cell17_arrivals :
    iter 177 513814064914 = 1 ∧ iter 177 4624326584225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513814064914 ↔ P 4624326584225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 87, value 13457. -/
theorem cell17_meet : iter 87 513814064914 = iter 87 4624326584225 := by
  decide +kernel
/-- Cell 18 at j = 3402: u = 93347 + 3402*524288 = 1783721123, B = 1027423366930, arrivals 132/135. -/
theorem cell18_arrivals :
    iter 132 1027423366930 = 1 ∧ iter 135 9246810302369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1027423366930 ↔ P 9246810302369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1027423366930 ≠ iter k 9246810302369 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3402: u = 409824419 + 3402*452984832 = 1541464222883, B = 887883392380690, arrivals 229/156. -/
theorem cell28_arrivals :
    iter 229 887883392380690 = 1 ∧ iter 156 7990950531426209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 887883392380690 ↔ P 7990950531426209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 887883392380690 ≠ iter k 7990950531426209 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3402: [0, 3, 4, 7, 8, 10, 12, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3919186 ≠ iter k 35272673 ∧
    iter k 31359250 ≠ iter k 282233249 ∧
    iter k 62716690 ≠ iter k 564450209 ∧
    iter k 501665554 ≠ iter k 4514989985 ∧
    iter k 1003532050 ≠ iter k 9031788449 ∧
    iter k 4013256466 ≠ iter k 36119308193 ∧
    iter k 16056872722 ≠ iter k 144511854497 ∧
    iter k 32107163410 ≠ iter k 288964470689 ∧
    iter k 64217181970 ≠ iter k 577954637729 ∧
    iter k 1027423366930 ≠ iter k 9246810302369 ∧
    iter k 887883392380690 ≠ iter k 7990950531426209 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3402
