set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 624.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 624, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 624 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 624.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ624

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










/-- Cell 0 at j = 624: u = 0 + 624*2 = 1248, B = 718930, arrivals 156/156. -/
theorem cell0_arrivals :
    iter 156 718930 = 1 ∧ iter 156 6470369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 718930 ↔ P 6470369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 90, value 47. -/
theorem cell0_meet : iter 90 718930 = iter 90 6470369 := by
  decide +kernel
/-- Cell 1 at j = 624: u = 1 + 624*4 = 2497, B = 1438354, arrivals 84/81. -/
theorem cell1_arrivals :
    iter 84 1438354 = 1 ∧ iter 81 12945185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1438354 ↔ P 12945185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1438354 ≠ iter k 12945185 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 624: u = 7 + 624*8 = 4999, B = 2879506, arrivals 66/139. -/
theorem cell2_arrivals :
    iter 66 2879506 = 1 ∧ iter 139 25915553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2879506 ↔ P 25915553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2879506 ≠ iter k 25915553 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 624: u = 11 + 624*16 = 9995, B = 5757202, arrivals 75/140. -/
theorem cell3_arrivals :
    iter 75 5757202 = 1 ∧ iter 140 51814817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5757202 ↔ P 51814817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5757202 ≠ iter k 51814817 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 624: u = 19 + 624*32 = 19987, B = 11512594, arrivals 76/179. -/
theorem cell4_arrivals :
    iter 76 11512594 = 1 ∧ iter 179 103613345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11512594 ↔ P 103613345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11512594 ≠ iter k 103613345 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 624: u = 3 + 624*64 = 39939, B = 23004946, arrivals 123/199. -/
theorem cell5_arrivals :
    iter 123 23004946 = 1 ∧ iter 199 207044513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23004946 ↔ P 207044513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 198, value 2. -/
theorem cell5_meet : iter 198 23004946 = iter 198 207044513 := by
  decide +kernel
/-- Cell 6 at j = 624: u = 99 + 624*128 = 79971, B = 46063378, arrivals 181/135. -/
theorem cell6_arrivals :
    iter 181 46063378 = 1 ∧ iter 135 414570401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46063378 ↔ P 414570401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 180, value 2. -/
theorem cell6_meet : iter 180 46063378 = iter 180 414570401 := by
  decide +kernel
/-- Cell 7 at j = 624: u = 35 + 624*256 = 159779, B = 92032786, arrivals 90/90. -/
theorem cell7_arrivals :
    iter 90 92032786 = 1 ∧ iter 90 828295073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92032786 ↔ P 828295073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 9213671. -/
theorem cell7_meet : iter 16 92032786 = iter 16 828295073 := by
  decide +kernel
/-- Cell 8 at j = 624: u = 419 + 624*512 = 319907, B = 184266514, arrivals 156/156. -/
theorem cell8_arrivals :
    iter 156 184266514 = 1 ∧ iter 156 1658398625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184266514 ↔ P 1658398625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 13835594. -/
theorem cell8_meet : iter 18 184266514 = iter 18 1658398625 := by
  decide +kernel
/-- Cell 9 at j = 624: u = 675 + 624*1024 = 639651, B = 368439058, arrivals 146/146. -/
theorem cell9_arrivals :
    iter 146 368439058 = 1 ∧ iter 146 3315951521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368439058 ↔ P 3315951521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 47, value 82154. -/
theorem cell9_meet : iter 47 368439058 = iter 47 3315951521 := by
  decide +kernel
/-- Cell 10 at j = 624: u = 163 + 624*2048 = 1278115, B = 736194322, arrivals 166/142. -/
theorem cell10_arrivals :
    iter 166 736194322 = 1 ∧ iter 142 6625748897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 736194322 ↔ P 6625748897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 165, value 2. -/
theorem cell10_meet : iter 165 736194322 = iter 165 6625748897 := by
  decide +kernel
/-- Cell 11 at j = 624: u = 1187 + 624*4096 = 2557091, B = 1472884498, arrivals 91/91. -/
theorem cell11_arrivals :
    iter 91 1472884498 = 1 ∧ iter 91 13255960481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1472884498 ↔ P 13255960481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 54737. -/
theorem cell11_meet : iter 48 1472884498 = iter 48 13255960481 := by
  decide +kernel
/-- Cell 12 at j = 624: u = 7331 + 624*8192 = 5119139, B = 2948624146, arrivals 149/233. -/
theorem cell12_arrivals :
    iter 149 2948624146 = 1 ∧ iter 233 26537617313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2948624146 ↔ P 26537617313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 232, value 2. -/
theorem cell12_meet : iter 232 2948624146 = iter 232 26537617313 := by
  decide +kernel
/-- Cell 13 at j = 624: u = 3235 + 624*16384 = 10226851, B = 5890666258, arrivals 188/188. -/
theorem cell13_arrivals :
    iter 188 5890666258 = 1 ∧ iter 188 53015996321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5890666258 ↔ P 53015996321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 33, value 88559651. -/
theorem cell13_meet : iter 33 5890666258 = iter 33 53015996321 := by
  decide +kernel
/-- Cell 14 at j = 624: u = 11427 + 624*32768 = 20458659, B = 11784187666, arrivals 170/146. -/
theorem cell14_arrivals :
    iter 170 11784187666 = 1 ∧ iter 146 106057688993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11784187666 ↔ P 106057688993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 169, value 2. -/
theorem cell14_meet : iter 169 11784187666 = iter 169 106057688993 := by
  decide +kernel
/-- Cell 16 at j = 624: u = 27811 + 624*131072 = 81816739, B = 47126441746, arrivals 148/229. -/
theorem cell16_arrivals :
    iter 148 47126441746 = 1 ∧ iter 229 424137975713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47126441746 ↔ P 424137975713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 47126441746 ≠ iter k 424137975713 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 624: u = 224419 + 624*262144 = 163802275, B = 94350110482, arrivals 173/257. -/
theorem cell17_arrivals :
    iter 173 94350110482 = 1 ∧ iter 257 849150994337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94350110482 ↔ P 849150994337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 256, value 2. -/
theorem cell17_meet : iter 256 94350110482 = iter 256 849150994337 := by
  decide +kernel
/-- Cell 18 at j = 624: u = 93347 + 624*524288 = 327249059, B = 188495458066, arrivals 220/98. -/
theorem cell18_arrivals :
    iter 220 188495458066 = 1 ∧ iter 98 1696459122593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188495458066 ↔ P 1696459122593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 219, value 2. -/
theorem cell18_meet : iter 219 188495458066 = iter 219 1696459122593 := by
  decide +kernel
/-- Cell 28 at j = 624: u = 409824419 + 624*452984832 = 283072359587, B = 163049679122194, arrivals 263/198. -/
theorem cell28_arrivals :
    iter 263 163049679122194 = 1 ∧ iter 198 1467447112099745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163049679122194 ↔ P 1467447112099745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 163049679122194 ≠ iter k 1467447112099745 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 624: [1, 2, 3, 4, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1438354 ≠ iter k 12945185 ∧
    iter k 2879506 ≠ iter k 25915553 ∧
    iter k 5757202 ≠ iter k 51814817 ∧
    iter k 11512594 ≠ iter k 103613345 ∧
    iter k 47126441746 ≠ iter k 424137975713 ∧
    iter k 163049679122194 ≠ iter k 1467447112099745 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ624
