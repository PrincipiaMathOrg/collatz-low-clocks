set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1637.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1637, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1637 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1637.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1637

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










/-- Cell 0 at j = 1637: u = 0 + 1637*2 = 3274, B = 1885906, arrivals 132/75. -/
theorem cell0_arrivals :
    iter 132 1885906 = 1 ∧ iter 75 16973153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1885906 ↔ P 16973153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1885906 ≠ iter k 16973153 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1637: u = 1 + 1637*4 = 6549, B = 3772306, arrivals 133/133. -/
theorem cell1_arrivals :
    iter 133 3772306 = 1 ∧ iter 133 33950753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3772306 ↔ P 33950753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 47, value 7571. -/
theorem cell1_meet : iter 47 3772306 = iter 47 33950753 := by
  decide +kernel
/-- Cell 2 at j = 1637: u = 7 + 1637*8 = 13103, B = 7547410, arrivals 58/80. -/
theorem cell2_arrivals :
    iter 58 7547410 = 1 ∧ iter 80 67926689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7547410 ↔ P 67926689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 79, value 2. -/
theorem cell2_meet : iter 79 7547410 = iter 79 67926689 := by
  decide +kernel
/-- Cell 3 at j = 1637: u = 11 + 1637*16 = 26203, B = 15093010, arrivals 246/135. -/
theorem cell3_arrivals :
    iter 246 15093010 = 1 ∧ iter 135 135837089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15093010 ↔ P 135837089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15093010 ≠ iter k 135837089 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1637: u = 19 + 1637*32 = 52403, B = 30184210, arrivals 182/182. -/
theorem cell4_arrivals :
    iter 182 30184210 = 1 ∧ iter 182 271657889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30184210 ↔ P 271657889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 20. -/
theorem cell4_meet : iter 176 30184210 = iter 176 271657889 := by
  decide +kernel
/-- Cell 5 at j = 1637: u = 3 + 1637*64 = 104771, B = 60348178, arrivals 118/110. -/
theorem cell5_arrivals :
    iter 118 60348178 = 1 ∧ iter 110 543133601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60348178 ↔ P 543133601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 117, value 2. -/
theorem cell5_meet : iter 117 60348178 = iter 117 543133601 := by
  decide +kernel
/-- Cell 6 at j = 1637: u = 99 + 1637*128 = 209635, B = 120749842, arrivals 81/184. -/
theorem cell6_arrivals :
    iter 81 120749842 = 1 ∧ iter 184 1086748577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120749842 ↔ P 1086748577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 120749842 ≠ iter k 1086748577 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1637: u = 35 + 1637*256 = 419107, B = 241405714, arrivals 193/112. -/
theorem cell7_arrivals :
    iter 193 241405714 = 1 ∧ iter 112 2172651425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241405714 ↔ P 2172651425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 241405714 ≠ iter k 2172651425 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1637: u = 419 + 1637*512 = 838563, B = 483012370, arrivals 148/159. -/
theorem cell8_arrivals :
    iter 148 483012370 = 1 ∧ iter 159 4347111329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483012370 ↔ P 4347111329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 483012370 ≠ iter k 4347111329 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1637: u = 675 + 1637*1024 = 1676963, B = 965930770, arrivals 160/84. -/
theorem cell9_arrivals :
    iter 160 965930770 = 1 ∧ iter 84 8693376929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 965930770 ↔ P 8693376929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 159, value 2. -/
theorem cell9_meet : iter 159 965930770 = iter 159 8693376929 := by
  decide +kernel
/-- Cell 10 at j = 1637: u = 163 + 1637*2048 = 3352739, B = 1931177746, arrivals 150/169. -/
theorem cell10_arrivals :
    iter 150 1931177746 = 1 ∧ iter 169 17380599713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1931177746 ↔ P 17380599713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1931177746 ≠ iter k 17380599713 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1637: u = 1187 + 1637*4096 = 6706339, B = 3862851346, arrivals 227/124. -/
theorem cell11_arrivals :
    iter 227 3862851346 = 1 ∧ iter 124 34765662113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3862851346 ↔ P 34765662113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3862851346 ≠ iter k 34765662113 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1637: u = 7331 + 1637*8192 = 13417635, B = 7728557842, arrivals 152/198. -/
theorem cell12_arrivals :
    iter 152 7728557842 = 1 ∧ iter 198 69557020577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7728557842 ↔ P 69557020577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 197, value 2. -/
theorem cell12_meet : iter 197 7728557842 = iter 197 69557020577 := by
  decide +kernel
/-- Cell 13 at j = 1637: u = 3235 + 1637*16384 = 26823843, B = 15450533650, arrivals 145/126. -/
theorem cell13_arrivals :
    iter 145 15450533650 = 1 ∧ iter 126 139054802849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15450533650 ↔ P 139054802849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15450533650 ≠ iter k 139054802849 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1637: u = 11427 + 1637*32768 = 53652643, B = 30903922450, arrivals 127/127. -/
theorem cell14_arrivals :
    iter 127 30903922450 = 1 ∧ iter 127 278135302049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30903922450 ↔ P 278135302049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 206491682. -/
theorem cell14_meet : iter 31 30903922450 = iter 31 278135302049 := by
  decide +kernel
/-- Cell 16 at j = 1637: u = 27811 + 1637*131072 = 214592675, B = 123605380882, arrivals 118/129. -/
theorem cell16_arrivals :
    iter 118 123605380882 = 1 ∧ iter 129 1112448427937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123605380882 ↔ P 1112448427937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 123605380882 ≠ iter k 1112448427937 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1637: u = 224419 + 1637*262144 = 429354147, B = 247307988754, arrivals 195/214. -/
theorem cell17_arrivals :
    iter 195 247307988754 = 1 ∧ iter 214 2225771898785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247307988754 ↔ P 2225771898785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 247307988754 ≠ iter k 2225771898785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1637: u = 93347 + 1637*524288 = 858352803, B = 494411214610, arrivals 93/242. -/
theorem cell18_arrivals :
    iter 93 494411214610 = 1 ∧ iter 242 4449700931489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494411214610 ↔ P 4449700931489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 494411214610 ≠ iter k 4449700931489 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1637: u = 409824419 + 1637*452984832 = 741945994403, B = 427360892776210, arrivals 182/182. -/
theorem cell28_arrivals :
    iter 182 427360892776210 = 1 ∧ iter 182 3846248034985889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427360892776210 ↔ P 3846248034985889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 82, value 29010090689. -/
theorem cell28_meet : iter 82 427360892776210 = iter 82 3846248034985889 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 1637: [0, 3, 6, 7, 8, 10, 11, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1885906 ≠ iter k 16973153 ∧
    iter k 15093010 ≠ iter k 135837089 ∧
    iter k 120749842 ≠ iter k 1086748577 ∧
    iter k 241405714 ≠ iter k 2172651425 ∧
    iter k 483012370 ≠ iter k 4347111329 ∧
    iter k 1931177746 ≠ iter k 17380599713 ∧
    iter k 3862851346 ≠ iter k 34765662113 ∧
    iter k 15450533650 ≠ iter k 139054802849 ∧
    iter k 123605380882 ≠ iter k 1112448427937 ∧
    iter k 247307988754 ≠ iter k 2225771898785 ∧
    iter k 494411214610 ≠ iter k 4449700931489 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1637
