set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3139.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3139, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3139 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3139.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3139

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










/-- Cell 0 at j = 3139: u = 0 + 3139*2 = 6278, B = 3616210, arrivals 152/171. -/
theorem cell0_arrivals :
    iter 152 3616210 = 1 ∧ iter 171 32545889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3616210 ↔ P 32545889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3616210 ≠ iter k 32545889 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3139: u = 1 + 3139*4 = 12557, B = 7232914, arrivals 96/153. -/
theorem cell1_arrivals :
    iter 96 7232914 = 1 ∧ iter 153 65096225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7232914 ↔ P 65096225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7232914 ≠ iter k 65096225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3139: u = 7 + 3139*8 = 25119, B = 14468626, arrivals 97/127. -/
theorem cell2_arrivals :
    iter 97 14468626 = 1 ∧ iter 127 130217633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14468626 ↔ P 130217633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 14468626 = iter 126 130217633 := by
  decide +kernel
/-- Cell 3 at j = 3139: u = 11 + 3139*16 = 50235, B = 28935442, arrivals 136/166. -/
theorem cell3_arrivals :
    iter 136 28935442 = 1 ∧ iter 166 260418977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28935442 ↔ P 260418977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 165, value 2. -/
theorem cell3_meet : iter 165 28935442 = iter 165 260418977 := by
  decide +kernel
/-- Cell 4 at j = 3139: u = 19 + 3139*32 = 100467, B = 57869074, arrivals 129/129. -/
theorem cell4_arrivals :
    iter 129 57869074 = 1 ∧ iter 129 520821665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57869074 ↔ P 520821665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 48, value 174197. -/
theorem cell4_meet : iter 48 57869074 = iter 48 520821665 := by
  decide +kernel
/-- Cell 5 at j = 3139: u = 3 + 3139*64 = 200899, B = 115717906, arrivals 100/176. -/
theorem cell5_arrivals :
    iter 100 115717906 = 1 ∧ iter 176 1041461153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115717906 ↔ P 1041461153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 175, value 2. -/
theorem cell5_meet : iter 175 115717906 = iter 175 1041461153 := by
  decide +kernel
/-- Cell 6 at j = 3139: u = 99 + 3139*128 = 401891, B = 231489298, arrivals 177/150. -/
theorem cell6_arrivals :
    iter 177 231489298 = 1 ∧ iter 150 2083403681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231489298 ↔ P 2083403681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 231489298 ≠ iter k 2083403681 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3139: u = 35 + 3139*256 = 803619, B = 462884626, arrivals 154/178. -/
theorem cell7_arrivals :
    iter 154 462884626 = 1 ∧ iter 178 4165961633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462884626 ↔ P 4165961633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 177, value 2. -/
theorem cell7_meet : iter 177 462884626 = iter 177 4165961633 := by
  decide +kernel
/-- Cell 8 at j = 3139: u = 419 + 3139*512 = 1607587, B = 925970194, arrivals 103/87. -/
theorem cell8_arrivals :
    iter 103 925970194 = 1 ∧ iter 87 8333731745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 925970194 ↔ P 8333731745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 102, value 2. -/
theorem cell8_meet : iter 102 925970194 = iter 102 8333731745 := by
  decide +kernel
/-- Cell 9 at j = 3139: u = 675 + 3139*1024 = 3215011, B = 1851846418, arrivals 88/142. -/
theorem cell9_arrivals :
    iter 88 1851846418 = 1 ∧ iter 142 16666617761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1851846418 ↔ P 16666617761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 141, value 2. -/
theorem cell9_meet : iter 141 1851846418 = iter 141 16666617761 := by
  decide +kernel
/-- Cell 10 at j = 3139: u = 163 + 3139*2048 = 6428835, B = 3703009042, arrivals 162/162. -/
theorem cell10_arrivals :
    iter 162 3703009042 = 1 ∧ iter 162 33327081377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3703009042 ↔ P 33327081377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 44, value 6605453. -/
theorem cell10_meet : iter 44 3703009042 = iter 44 33327081377 := by
  decide +kernel
/-- Cell 11 at j = 3139: u = 1187 + 3139*4096 = 12858531, B = 7406513938, arrivals 266/193. -/
theorem cell11_arrivals :
    iter 266 7406513938 = 1 ∧ iter 193 66658625441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7406513938 ↔ P 66658625441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7406513938 ≠ iter k 66658625441 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3139: u = 7331 + 3139*8192 = 25722019, B = 14815883026, arrivals 164/156. -/
theorem cell12_arrivals :
    iter 164 14815883026 = 1 ∧ iter 156 133342947233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14815883026 ↔ P 133342947233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 14815883026 = iter 163 133342947233 := by
  decide +kernel
/-- Cell 13 at j = 3139: u = 3235 + 3139*16384 = 51432611, B = 29625184018, arrivals 146/230. -/
theorem cell13_arrivals :
    iter 146 29625184018 = 1 ∧ iter 230 266626656161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29625184018 ↔ P 266626656161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 229, value 2. -/
theorem cell13_meet : iter 229 29625184018 = iter 229 266626656161 := by
  decide +kernel
/-- Cell 14 at j = 3139: u = 11427 + 3139*32768 = 102870179, B = 59253223186, arrivals 185/109. -/
theorem cell14_arrivals :
    iter 185 59253223186 = 1 ∧ iter 109 533279008673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59253223186 ↔ P 533279008673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 59253223186 = iter 184 533279008673 := by
  decide +kernel
/-- Cell 16 at j = 3139: u = 27811 + 3139*131072 = 411462819, B = 237002583826, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 237002583826 = 1 ∧ iter 149 2133023254433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237002583826 ↔ P 2133023254433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 75, value 941606. -/
theorem cell16_meet : iter 75 237002583826 = iter 75 2133023254433 := by
  decide +kernel
/-- Cell 17 at j = 3139: u = 224419 + 3139*262144 = 823094435, B = 474102394642, arrivals 161/234. -/
theorem cell17_arrivals :
    iter 161 474102394642 = 1 ∧ iter 234 4266921551777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474102394642 ↔ P 4266921551777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 474102394642 ≠ iter k 4266921551777 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3139: u = 93347 + 3139*524288 = 1645833379, B = 948000026386, arrivals 189/235. -/
theorem cell18_arrivals :
    iter 189 948000026386 = 1 ∧ iter 235 8532000237473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 948000026386 ↔ P 8532000237473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 234, value 2. -/
theorem cell18_meet : iter 234 948000026386 = iter 234 8532000237473 := by
  decide +kernel
/-- Cell 28 at j = 3139: u = 409824419 + 3139*452984832 = 1422329212067, B = 819261626150674, arrivals 278/381. -/
theorem cell28_arrivals :
    iter 278 819261626150674 = 1 ∧ iter 381 7373354635356065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 819261626150674 ↔ P 7373354635356065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 819261626150674 ≠ iter k 7373354635356065 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3139: [0, 1, 6, 11, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3616210 ≠ iter k 32545889 ∧
    iter k 7232914 ≠ iter k 65096225 ∧
    iter k 231489298 ≠ iter k 2083403681 ∧
    iter k 7406513938 ≠ iter k 66658625441 ∧
    iter k 474102394642 ≠ iter k 4266921551777 ∧
    iter k 819261626150674 ≠ iter k 7373354635356065 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell11_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3139
