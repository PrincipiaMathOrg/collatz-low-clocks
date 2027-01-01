set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 21.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 21, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 21 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 21.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ21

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









/-- Cell 0 at j = 21: u = 0 + 21*2 = 42, B = 24274, arrivals 121/48. -/
theorem cell0_arrivals :
    iter 121 24274 = 1 ∧ iter 48 218465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24274 ↔ P 218465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 24274 ≠ iter k 218465 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 21: u = 1 + 21*4 = 85, B = 49042, arrivals 103/65. -/
theorem cell1_arrivals :
    iter 103 49042 = 1 ∧ iter 65 441377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49042 ↔ P 441377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 102, value 2. -/
theorem cell1_meet : iter 102 49042 = iter 102 441377 := by
  decide +kernel
/-- Cell 2 at j = 21: u = 7 + 21*8 = 175, B = 100882, arrivals 150/50. -/
theorem cell2_arrivals :
    iter 150 100882 = 1 ∧ iter 50 907937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100882 ↔ P 907937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 149, value 2. -/
theorem cell2_meet : iter 149 100882 = iter 149 907937 := by
  decide +kernel
/-- Cell 3 at j = 21: u = 11 + 21*16 = 347, B = 199954, arrivals 132/124. -/
theorem cell3_arrivals :
    iter 132 199954 = 1 ∧ iter 124 1799585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199954 ↔ P 1799585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 131, value 2. -/
theorem cell3_meet : iter 131 199954 = iter 131 1799585 := by
  decide +kernel
/-- Cell 4 at j = 21: u = 19 + 21*32 = 691, B = 398098, arrivals 68/171. -/
theorem cell4_arrivals :
    iter 68 398098 = 1 ∧ iter 171 3582881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398098 ↔ P 3582881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 398098 ≠ iter k 3582881 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 21: u = 3 + 21*64 = 1347, B = 775954, arrivals 61/88. -/
theorem cell5_arrivals :
    iter 61 775954 = 1 ∧ iter 88 6983585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 775954 ↔ P 6983585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 775954 ≠ iter k 6983585 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 21: u = 99 + 21*128 = 2787, B = 1605394, arrivals 135/97. -/
theorem cell6_arrivals :
    iter 135 1605394 = 1 ∧ iter 97 14448545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1605394 ↔ P 14448545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 134, value 2. -/
theorem cell6_meet : iter 134 1605394 = iter 134 14448545 := by
  decide +kernel
/-- Cell 7 at j = 21: u = 35 + 21*256 = 5411, B = 3116818, arrivals 120/101. -/
theorem cell7_arrivals :
    iter 120 3116818 = 1 ∧ iter 101 28051361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3116818 ↔ P 28051361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 3116818 ≠ iter k 28051361 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 21: u = 419 + 21*512 = 11171, B = 6434578, arrivals 156/156. -/
theorem cell8_arrivals :
    iter 156 6434578 = 1 ∧ iter 156 57911201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6434578 ↔ P 57911201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 271766. -/
theorem cell8_meet : iter 22 6434578 = iter 22 57911201 := by
  decide +kernel
/-- Cell 9 at j = 21: u = 675 + 21*1024 = 22179, B = 12775186, arrivals 92/68. -/
theorem cell9_arrivals :
    iter 92 12775186 = 1 ∧ iter 68 114976673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12775186 ↔ P 114976673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 91, value 2. -/
theorem cell9_meet : iter 91 12775186 = iter 91 114976673 := by
  decide +kernel
/-- Cell 10 at j = 21: u = 163 + 21*2048 = 43171, B = 24866578, arrivals 131/169. -/
theorem cell10_arrivals :
    iter 131 24866578 = 1 ∧ iter 169 223799201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24866578 ↔ P 223799201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 168, value 2. -/
theorem cell10_meet : iter 168 24866578 = iter 168 223799201 := by
  decide +kernel
/-- Cell 11 at j = 21: u = 1187 + 21*4096 = 87203, B = 50229010, arrivals 75/151. -/
theorem cell11_arrivals :
    iter 75 50229010 = 1 ∧ iter 151 452061089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50229010 ↔ P 452061089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 150, value 2. -/
theorem cell11_meet : iter 150 50229010 = iter 150 452061089 := by
  decide +kernel
/-- Cell 12 at j = 21: u = 7331 + 21*8192 = 179363, B = 103313170, arrivals 160/122. -/
theorem cell12_arrivals :
    iter 160 103313170 = 1 ∧ iter 122 929818529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103313170 ↔ P 929818529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 159, value 2. -/
theorem cell12_meet : iter 159 103313170 = iter 159 929818529 := by
  decide +kernel
/-- Cell 13 at j = 21: u = 3235 + 21*16384 = 347299, B = 200044306, arrivals 80/96. -/
theorem cell13_arrivals :
    iter 80 200044306 = 1 ∧ iter 96 1800398753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200044306 ↔ P 1800398753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 95, value 2. -/
theorem cell13_meet : iter 95 200044306 = iter 95 1800398753 := by
  decide +kernel
/-- Cell 14 at j = 21: u = 11427 + 21*32768 = 699555, B = 402943762, arrivals 181/116. -/
theorem cell14_arrivals :
    iter 181 402943762 = 1 ∧ iter 116 3626493857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402943762 ↔ P 3626493857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 402943762 ≠ iter k 3626493857 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 21: u = 27811 + 21*131072 = 2780323, B = 1601466130, arrivals 99/221. -/
theorem cell16_arrivals :
    iter 99 1601466130 = 1 ∧ iter 221 14413195169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1601466130 ↔ P 14413195169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 220, value 2. -/
theorem cell16_meet : iter 220 1601466130 = iter 220 14413195169 := by
  decide +kernel
/-- Cell 17 at j = 21: u = 224419 + 21*262144 = 5729443, B = 3300159250, arrivals 108/146. -/
theorem cell17_arrivals :
    iter 108 3300159250 = 1 ∧ iter 146 29701433249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3300159250 ↔ P 29701433249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 145, value 2. -/
theorem cell17_meet : iter 145 3300159250 = iter 145 29701433249 := by
  decide +kernel
/-- Cell 18 at j = 21: u = 93347 + 21*524288 = 11103395, B = 6395555602, arrivals 147/169. -/
theorem cell18_arrivals :
    iter 147 6395555602 = 1 ∧ iter 169 57560000417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6395555602 ↔ P 57560000417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 168, value 2. -/
theorem cell18_meet : iter 168 6395555602 = iter 168 57560000417 := by
  decide +kernel
/-- Cell 28 at j = 21: u = 409824419 + 21*452984832 = 9922505891, B = 5715363393298, arrivals 236/236. -/
theorem cell28_arrivals :
    iter 236 5715363393298 = 1 ∧ iter 236 51438270539681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5715363393298 ↔ P 51438270539681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 134, value 72992. -/
theorem cell28_meet : iter 134 5715363393298 = iter 134 51438270539681 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 21: [0, 4, 5, 7, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 24274 ≠ iter k 218465 ∧
    iter k 398098 ≠ iter k 3582881 ∧
    iter k 775954 ≠ iter k 6983585 ∧
    iter k 3116818 ≠ iter k 28051361 ∧
    iter k 402943762 ≠ iter k 3626493857 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ21
