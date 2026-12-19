set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 506.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 506, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 506 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 506.  For the 0 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ506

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










/-- Cell 0 at j = 506: u = 0 + 506*2 = 1012, B = 582994, arrivals 78/100. -/
theorem cell0_arrivals :
    iter 78 582994 = 1 ∧ iter 100 5246945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582994 ↔ P 5246945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 99, value 2. -/
theorem cell0_meet : iter 99 582994 = iter 99 5246945 := by
  decide +kernel
/-- Cell 1 at j = 506: u = 1 + 506*4 = 2025, B = 1166482, arrivals 125/125. -/
theorem cell1_arrivals :
    iter 125 1166482 = 1 ∧ iter 125 10498337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1166482 ↔ P 10498337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 49, value 587. -/
theorem cell1_meet : iter 49 1166482 = iter 49 10498337 := by
  decide +kernel
/-- Cell 2 at j = 506: u = 7 + 506*8 = 4055, B = 2335762, arrivals 126/172. -/
theorem cell2_arrivals :
    iter 126 2335762 = 1 ∧ iter 172 21021857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2335762 ↔ P 21021857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 171, value 2. -/
theorem cell2_meet : iter 171 2335762 = iter 171 21021857 := by
  decide +kernel
/-- Cell 3 at j = 506: u = 11 + 506*16 = 8107, B = 4669714, arrivals 89/127. -/
theorem cell3_arrivals :
    iter 89 4669714 = 1 ∧ iter 127 42027425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4669714 ↔ P 42027425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 126, value 2. -/
theorem cell3_meet : iter 126 4669714 = iter 126 42027425 := by
  decide +kernel
/-- Cell 4 at j = 506: u = 19 + 506*32 = 16211, B = 9337618, arrivals 174/174. -/
theorem cell4_arrivals :
    iter 174 9337618 = 1 ∧ iter 174 84038561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9337618 ↔ P 84038561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 53, value 23717. -/
theorem cell4_meet : iter 53 9337618 = iter 53 84038561 := by
  decide +kernel
/-- Cell 5 at j = 506: u = 3 + 506*64 = 32387, B = 18654994, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 18654994 = 1 ∧ iter 105 167894945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18654994 ↔ P 167894945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 64, value 16868. -/
theorem cell5_meet : iter 64 18654994 = iter 64 167894945 := by
  decide +kernel
/-- Cell 6 at j = 506: u = 99 + 506*128 = 64867, B = 37363474, arrivals 168/168. -/
theorem cell6_arrivals :
    iter 168 37363474 = 1 ∧ iter 168 336271265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37363474 ↔ P 336271265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 473951. -/
theorem cell6_meet : iter 38 37363474 = iter 38 336271265 := by
  decide +kernel
/-- Cell 7 at j = 506: u = 35 + 506*256 = 129571, B = 74632978, arrivals 85/107. -/
theorem cell7_arrivals :
    iter 85 74632978 = 1 ∧ iter 107 671696801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74632978 ↔ P 671696801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 106, value 2. -/
theorem cell7_meet : iter 106 74632978 = iter 106 671696801 := by
  decide +kernel
/-- Cell 8 at j = 506: u = 419 + 506*512 = 259491, B = 149466898, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 149466898 = 1 ∧ iter 108 1345202081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149466898 ↔ P 1345202081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 56814797. -/
theorem cell8_meet : iter 22 149466898 = iter 22 1345202081 := by
  decide +kernel
/-- Cell 9 at j = 506: u = 675 + 506*1024 = 518819, B = 298839826, arrivals 171/171. -/
theorem cell9_arrivals :
    iter 171 298839826 = 1 ∧ iter 171 2689558433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298839826 ↔ P 2689558433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 74, value 192341. -/
theorem cell9_meet : iter 74 298839826 = iter 74 2689558433 := by
  decide +kernel
/-- Cell 10 at j = 506: u = 163 + 506*2048 = 1036451, B = 596995858, arrivals 199/191. -/
theorem cell10_arrivals :
    iter 199 596995858 = 1 ∧ iter 191 5372962721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596995858 ↔ P 5372962721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 198, value 2. -/
theorem cell10_meet : iter 198 596995858 = iter 198 5372962721 := by
  decide +kernel
/-- Cell 11 at j = 506: u = 1187 + 506*4096 = 2073763, B = 1194487570, arrivals 111/111. -/
theorem cell11_arrivals :
    iter 111 1194487570 = 1 ∧ iter 111 10750388129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1194487570 ↔ P 10750388129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 17957801. -/
theorem cell11_meet : iter 33 1194487570 = iter 33 10750388129 := by
  decide +kernel
/-- Cell 12 at j = 506: u = 7331 + 506*8192 = 4152483, B = 2391830290, arrivals 155/155. -/
theorem cell12_arrivals :
    iter 155 2391830290 = 1 ∧ iter 155 21526472609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2391830290 ↔ P 21526472609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 57, value 126560. -/
theorem cell12_meet : iter 57 2391830290 = iter 57 21526472609 := by
  decide +kernel
/-- Cell 13 at j = 506: u = 3235 + 506*16384 = 8293539, B = 4777078546, arrivals 145/213. -/
theorem cell13_arrivals :
    iter 145 4777078546 = 1 ∧ iter 213 42993706913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4777078546 ↔ P 42993706913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 212, value 2. -/
theorem cell13_meet : iter 212 4777078546 = iter 212 42993706913 := by
  decide +kernel
/-- Cell 14 at j = 506: u = 11427 + 506*32768 = 16592035, B = 9557012242, arrivals 184/114. -/
theorem cell14_arrivals :
    iter 184 9557012242 = 1 ∧ iter 114 86013110177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9557012242 ↔ P 86013110177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 183, value 2. -/
theorem cell14_meet : iter 183 9557012242 = iter 183 86013110177 := by
  decide +kernel
/-- Cell 16 at j = 506: u = 27811 + 506*131072 = 66350243, B = 38217740050, arrivals 113/205. -/
theorem cell16_arrivals :
    iter 113 38217740050 = 1 ∧ iter 205 343959660449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38217740050 ↔ P 343959660449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 204, value 2. -/
theorem cell16_meet : iter 204 38217740050 = iter 204 343959660449 := by
  decide +kernel
/-- Cell 17 at j = 506: u = 224419 + 506*262144 = 132869283, B = 76532707090, arrivals 217/187. -/
theorem cell17_arrivals :
    iter 217 76532707090 = 1 ∧ iter 187 688794363809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76532707090 ↔ P 688794363809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 216, value 2. -/
theorem cell17_meet : iter 216 76532707090 = iter 216 688794363809 := by
  decide +kernel
/-- Cell 18 at j = 506: u = 93347 + 506*524288 = 265383075, B = 152860651282, arrivals 202/134. -/
theorem cell18_arrivals :
    iter 202 152860651282 = 1 ∧ iter 134 1375745861537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152860651282 ↔ P 1375745861537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 152860651282 = iter 201 1375745861537 := by
  decide +kernel
/-- Cell 28 at j = 506: u = 409824419 + 506*452984832 = 229620149411, B = 132261206060818, arrivals 323/223. -/
theorem cell28_arrivals :
    iter 323 132261206060818 = 1 ∧ iter 223 1190350854547361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132261206060818 ↔ P 1190350854547361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 322, value 2. -/
theorem cell28_meet : iter 322 132261206060818 = iter 322 1190350854547361 := by
  decide +kernel
/-- The 0 opposite-parity cells at j = 506: []. -/
theorem never_meet_cells (k : Nat) : True := trivial

end GuardedOutstandingJ506
