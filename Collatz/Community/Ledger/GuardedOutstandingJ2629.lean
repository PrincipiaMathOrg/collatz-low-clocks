set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2629.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2629, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2629 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2629.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2629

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










/-- Cell 0 at j = 2629: u = 0 + 2629*2 = 5258, B = 3028690, arrivals 82/120. -/
theorem cell0_arrivals :
    iter 82 3028690 = 1 ∧ iter 120 27258209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3028690 ↔ P 27258209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 119, value 2. -/
theorem cell0_meet : iter 119 3028690 = iter 119 27258209 := by
  decide +kernel
/-- Cell 1 at j = 2629: u = 1 + 2629*4 = 10517, B = 6057874, arrivals 148/167. -/
theorem cell1_arrivals :
    iter 148 6057874 = 1 ∧ iter 167 54520865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6057874 ↔ P 54520865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6057874 ≠ iter k 54520865 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2629: u = 7 + 2629*8 = 21039, B = 12118546, arrivals 168/214. -/
theorem cell2_arrivals :
    iter 168 12118546 = 1 ∧ iter 214 109066913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12118546 ↔ P 109066913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 213, value 2. -/
theorem cell2_meet : iter 213 12118546 = iter 213 109066913 := by
  decide +kernel
/-- Cell 3 at j = 2629: u = 11 + 2629*16 = 42075, B = 24235282, arrivals 150/150. -/
theorem cell3_arrivals :
    iter 150 24235282 = 1 ∧ iter 150 218117537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24235282 ↔ P 218117537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 75, value 290. -/
theorem cell3_meet : iter 75 24235282 = iter 75 218117537 := by
  decide +kernel
/-- Cell 4 at j = 2629: u = 19 + 2629*32 = 84147, B = 48468754, arrivals 94/178. -/
theorem cell4_arrivals :
    iter 94 48468754 = 1 ∧ iter 178 436218785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48468754 ↔ P 436218785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 177, value 2. -/
theorem cell4_meet : iter 177 48468754 = iter 177 436218785 := by
  decide +kernel
/-- Cell 5 at j = 2629: u = 3 + 2629*64 = 168259, B = 96917266, arrivals 133/133. -/
theorem cell5_arrivals :
    iter 133 96917266 = 1 ∧ iter 133 872255393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96917266 ↔ P 872255393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 50, value 5907692. -/
theorem cell5_meet : iter 50 96917266 = iter 50 872255393 := by
  decide +kernel
/-- Cell 6 at j = 2629: u = 99 + 2629*128 = 336611, B = 193888018, arrivals 134/180. -/
theorem cell6_arrivals :
    iter 134 193888018 = 1 ∧ iter 180 1744992161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193888018 ↔ P 1744992161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 193888018 = iter 179 1744992161 := by
  decide +kernel
/-- Cell 7 at j = 2629: u = 35 + 2629*256 = 673059, B = 387682066, arrivals 100/127. -/
theorem cell7_arrivals :
    iter 100 387682066 = 1 ∧ iter 127 3489138593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387682066 ↔ P 3489138593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 387682066 ≠ iter k 3489138593 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2629: u = 419 + 2629*512 = 1346467, B = 775565074, arrivals 212/212. -/
theorem cell8_arrivals :
    iter 212 775565074 = 1 ∧ iter 212 6980085665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 775565074 ↔ P 6980085665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 36, value 1457471. -/
theorem cell8_meet : iter 36 775565074 = iter 36 6980085665 := by
  decide +kernel
/-- Cell 9 at j = 2629: u = 675 + 2629*1024 = 2692771, B = 1551036178, arrivals 156/156. -/
theorem cell9_arrivals :
    iter 156 1551036178 = 1 ∧ iter 156 13959325601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1551036178 ↔ P 13959325601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 36, value 8744294. -/
theorem cell9_meet : iter 36 1551036178 = iter 36 13959325601 := by
  decide +kernel
/-- Cell 10 at j = 2629: u = 163 + 2629*2048 = 5384355, B = 3101388562, arrivals 222/214. -/
theorem cell10_arrivals :
    iter 222 3101388562 = 1 ∧ iter 214 27912497057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3101388562 ↔ P 27912497057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 221, value 2. -/
theorem cell10_meet : iter 221 3101388562 = iter 221 27912497057 := by
  decide +kernel
/-- Cell 11 at j = 2629: u = 1187 + 2629*4096 = 10769571, B = 6203272978, arrivals 177/177. -/
theorem cell11_arrivals :
    iter 177 6203272978 = 1 ∧ iter 177 55829456801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6203272978 ↔ P 55829456801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 66392642. -/
theorem cell11_meet : iter 43 6203272978 = iter 43 55829456801 := by
  decide +kernel
/-- Cell 12 at j = 2629: u = 7331 + 2629*8192 = 21544099, B = 12409401106, arrivals 178/186. -/
theorem cell12_arrivals :
    iter 178 12409401106 = 1 ∧ iter 186 111684609953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12409401106 ↔ P 111684609953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 12409401106 = iter 185 111684609953 := by
  decide +kernel
/-- Cell 13 at j = 2629: u = 3235 + 2629*16384 = 43076771, B = 24812220178, arrivals 106/171. -/
theorem cell13_arrivals :
    iter 106 24812220178 = 1 ∧ iter 171 223309981601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24812220178 ↔ P 223309981601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24812220178 ≠ iter k 223309981601 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2629: u = 11427 + 2629*32768 = 86158499, B = 49627295506, arrivals 218/107. -/
theorem cell14_arrivals :
    iter 218 49627295506 = 1 ∧ iter 107 446645659553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49627295506 ↔ P 446645659553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49627295506 ≠ iter k 446645659553 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2629: u = 27811 + 2629*131072 = 344616099, B = 198498873106, arrivals 106/144. -/
theorem cell16_arrivals :
    iter 106 198498873106 = 1 ∧ iter 144 1786489857953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198498873106 ↔ P 1786489857953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 143, value 2. -/
theorem cell16_meet : iter 143 198498873106 = iter 143 1786489857953 := by
  decide +kernel
/-- Cell 17 at j = 2629: u = 224419 + 2629*262144 = 689400995, B = 397094973202, arrivals 164/145. -/
theorem cell17_arrivals :
    iter 164 397094973202 = 1 ∧ iter 145 3573854758817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397094973202 ↔ P 3573854758817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 397094973202 ≠ iter k 3573854758817 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2629: u = 93347 + 2629*524288 = 1378446499, B = 793985183506, arrivals 111/241. -/
theorem cell18_arrivals :
    iter 111 793985183506 = 1 ∧ iter 241 7145866651553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 793985183506 ↔ P 7145866651553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 240, value 2. -/
theorem cell18_meet : iter 240 793985183506 = iter 240 7145866651553 := by
  decide +kernel
/-- Cell 28 at j = 2629: u = 409824419 + 2629*452984832 = 1191306947747, B = 686192801902354, arrivals 246/254. -/
theorem cell28_arrivals :
    iter 246 686192801902354 = 1 ∧ iter 254 6175735217121185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 686192801902354 ↔ P 6175735217121185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 253, value 2. -/
theorem cell28_meet : iter 253 686192801902354 = iter 253 6175735217121185 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2629: [1, 7, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6057874 ≠ iter k 54520865 ∧
    iter k 387682066 ≠ iter k 3489138593 ∧
    iter k 24812220178 ≠ iter k 223309981601 ∧
    iter k 49627295506 ≠ iter k 446645659553 ∧
    iter k 397094973202 ≠ iter k 3573854758817 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2629
