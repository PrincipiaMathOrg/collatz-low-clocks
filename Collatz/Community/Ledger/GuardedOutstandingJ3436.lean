set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3436.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3436, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3436 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3436.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3436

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










/-- Cell 0 at j = 3436: u = 0 + 3436*2 = 6872, B = 3958354, arrivals 84/198. -/
theorem cell0_arrivals :
    iter 84 3958354 = 1 ∧ iter 198 35625185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3958354 ↔ P 35625185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 197, value 2. -/
theorem cell0_meet : iter 197 3958354 = iter 197 35625185 := by
  decide +kernel
/-- Cell 1 at j = 3436: u = 1 + 3436*4 = 13745, B = 7917202, arrivals 85/115. -/
theorem cell1_arrivals :
    iter 85 7917202 = 1 ∧ iter 115 71254817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7917202 ↔ P 71254817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 114, value 2. -/
theorem cell1_meet : iter 114 7917202 = iter 114 71254817 := by
  decide +kernel
/-- Cell 2 at j = 3436: u = 7 + 3436*8 = 27495, B = 15837202, arrivals 132/208. -/
theorem cell2_arrivals :
    iter 132 15837202 = 1 ∧ iter 208 142534817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15837202 ↔ P 142534817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 207, value 2. -/
theorem cell2_meet : iter 207 15837202 = iter 207 142534817 := by
  decide +kernel
/-- Cell 3 at j = 3436: u = 11 + 3436*16 = 54987, B = 31672594, arrivals 114/312. -/
theorem cell3_arrivals :
    iter 114 31672594 = 1 ∧ iter 312 285053345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31672594 ↔ P 285053345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 311, value 2. -/
theorem cell3_meet : iter 311 31672594 = iter 311 285053345 := by
  decide +kernel
/-- Cell 4 at j = 3436: u = 19 + 3436*32 = 109971, B = 63343378, arrivals 118/134. -/
theorem cell4_arrivals :
    iter 118 63343378 = 1 ∧ iter 134 570090401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63343378 ↔ P 570090401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 63343378 = iter 133 570090401 := by
  decide +kernel
/-- Cell 5 at j = 3436: u = 3 + 3436*64 = 219907, B = 126666514, arrivals 135/89. -/
theorem cell5_arrivals :
    iter 135 126666514 = 1 ∧ iter 89 1139998625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126666514 ↔ P 1139998625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 134, value 2. -/
theorem cell5_meet : iter 134 126666514 = iter 134 1139998625 := by
  decide +kernel
/-- Cell 6 at j = 3436: u = 99 + 3436*128 = 439907, B = 253386514, arrivals 104/104. -/
theorem cell6_arrivals :
    iter 104 253386514 = 1 ∧ iter 104 2280478625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253386514 ↔ P 2280478625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 48158165. -/
theorem cell6_meet : iter 23 253386514 = iter 23 2280478625 := by
  decide +kernel
/-- Cell 7 at j = 3436: u = 35 + 3436*256 = 879651, B = 506679058, arrivals 232/232. -/
theorem cell7_arrivals :
    iter 232 506679058 = 1 ∧ iter 232 4560111521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506679058 ↔ P 4560111521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 50725118. -/
theorem cell7_meet : iter 16 506679058 = iter 16 4560111521 := by
  decide +kernel
/-- Cell 8 at j = 3436: u = 419 + 3436*512 = 1759651, B = 1013559058, arrivals 176/106. -/
theorem cell8_arrivals :
    iter 176 1013559058 = 1 ∧ iter 106 9122031521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1013559058 ↔ P 9122031521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 175, value 2. -/
theorem cell8_meet : iter 175 1013559058 = iter 175 9122031521 := by
  decide +kernel
/-- Cell 9 at j = 3436: u = 675 + 3436*1024 = 3519139, B = 2027024146, arrivals 131/123. -/
theorem cell9_arrivals :
    iter 131 2027024146 = 1 ∧ iter 123 18243217313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2027024146 ↔ P 18243217313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 130, value 2. -/
theorem cell9_meet : iter 130 2027024146 = iter 130 18243217313 := by
  decide +kernel
/-- Cell 10 at j = 3436: u = 163 + 3436*2048 = 7037091, B = 4053364498, arrivals 140/197. -/
theorem cell10_arrivals :
    iter 140 4053364498 = 1 ∧ iter 197 36480280481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4053364498 ↔ P 36480280481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4053364498 ≠ iter k 36480280481 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3436: u = 1187 + 3436*4096 = 14075043, B = 8107224850, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 8107224850 = 1 ∧ iter 125 72965023649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8107224850 ↔ P 72965023649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 6771287. -/
theorem cell11_meet : iter 34 8107224850 = iter 34 72965023649 := by
  decide +kernel
/-- Cell 12 at j = 3436: u = 7331 + 3436*8192 = 28155043, B = 16217304850, arrivals 142/180. -/
theorem cell12_arrivals :
    iter 142 16217304850 = 1 ∧ iter 180 145955743649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16217304850 ↔ P 145955743649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 16217304850 = iter 179 145955743649 := by
  decide +kernel
/-- Cell 13 at j = 3436: u = 3235 + 3436*16384 = 56298659, B = 32428027666, arrivals 111/181. -/
theorem cell13_arrivals :
    iter 111 32428027666 = 1 ∧ iter 181 291852248993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32428027666 ↔ P 291852248993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 32428027666 = iter 180 291852248993 := by
  decide +kernel
/-- Cell 14 at j = 3436: u = 11427 + 3436*32768 = 112602275, B = 64858910482, arrivals 136/182. -/
theorem cell14_arrivals :
    iter 136 64858910482 = 1 ∧ iter 182 583730194337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64858910482 ↔ P 583730194337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 64858910482 = iter 181 583730194337 := by
  decide +kernel
/-- Cell 16 at j = 3436: u = 27811 + 3436*131072 = 450391203, B = 259425333010, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 259425333010 = 1 ∧ iter 138 2334827997089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259425333010 ↔ P 2334827997089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 975043217. -/
theorem cell16_meet : iter 35 259425333010 = iter 35 2334827997089 := by
  decide +kernel
/-- Cell 17 at j = 3436: u = 224419 + 3436*262144 = 900951203, B = 518947893010, arrivals 115/147. -/
theorem cell17_arrivals :
    iter 115 518947893010 = 1 ∧ iter 147 4670531037089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518947893010 ↔ P 4670531037089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 146, value 2. -/
theorem cell17_meet : iter 146 518947893010 = iter 146 4670531037089 := by
  decide +kernel
/-- Cell 18 at j = 3436: u = 93347 + 3436*524288 = 1801546915, B = 1037691023122, arrivals 216/216. -/
theorem cell18_arrivals :
    iter 216 1037691023122 = 1 ∧ iter 216 9339219208097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1037691023122 ↔ P 9339219208097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 94, value 464330. -/
theorem cell18_meet : iter 94 1037691023122 = iter 94 9339219208097 := by
  decide +kernel
/-- Cell 28 at j = 3436: u = 409824419 + 3436*452984832 = 1556865707171, B = 896754647330578, arrivals 175/240. -/
theorem cell28_arrivals :
    iter 175 896754647330578 = 1 ∧ iter 240 8070791825975201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 896754647330578 ↔ P 8070791825975201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 896754647330578 ≠ iter k 8070791825975201 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 2 opposite-parity cells at j = 3436: [10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4053364498 ≠ iter k 36480280481 ∧
    iter k 896754647330578 ≠ iter k 8070791825975201 :=
  ⟨cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3436
