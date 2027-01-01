set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3876.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3876, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3876 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3876.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3876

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










/-- Cell 0 at j = 3876: u = 0 + 3876*2 = 7752, B = 4465234, arrivals 92/192. -/
theorem cell0_arrivals :
    iter 92 4465234 = 1 ∧ iter 192 40187105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4465234 ↔ P 40187105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 191, value 2. -/
theorem cell0_meet : iter 191 4465234 = iter 191 40187105 := by
  decide +kernel
/-- Cell 1 at j = 3876: u = 1 + 3876*4 = 15505, B = 8930962, arrivals 93/82. -/
theorem cell1_arrivals :
    iter 93 8930962 = 1 ∧ iter 82 80378657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8930962 ↔ P 80378657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8930962 ≠ iter k 80378657 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3876: u = 7 + 3876*8 = 31015, B = 17864722, arrivals 110/110. -/
theorem cell2_arrivals :
    iter 110 17864722 = 1 ∧ iter 110 160782497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17864722 ↔ P 160782497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 65, value 2693. -/
theorem cell2_meet : iter 65 17864722 = iter 65 160782497 := by
  decide +kernel
/-- Cell 3 at j = 3876: u = 11 + 3876*16 = 62027, B = 35727634, arrivals 133/168. -/
theorem cell3_arrivals :
    iter 133 35727634 = 1 ∧ iter 168 321548705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35727634 ↔ P 321548705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35727634 ≠ iter k 321548705 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3876: u = 19 + 3876*32 = 124051, B = 71453458, arrivals 112/112. -/
theorem cell4_arrivals :
    iter 112 71453458 = 1 ∧ iter 112 643081121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71453458 ↔ P 643081121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 49, value 35849. -/
theorem cell4_meet : iter 49 71453458 = iter 49 643081121 := by
  decide +kernel
/-- Cell 5 at j = 3876: u = 3 + 3876*64 = 248067, B = 142886674, arrivals 197/113. -/
theorem cell5_arrivals :
    iter 197 142886674 = 1 ∧ iter 113 1285980065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142886674 ↔ P 1285980065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 196, value 2. -/
theorem cell5_meet : iter 196 142886674 = iter 196 1285980065 := by
  decide +kernel
/-- Cell 6 at j = 3876: u = 99 + 3876*128 = 496227, B = 285826834, arrivals 98/117. -/
theorem cell6_arrivals :
    iter 98 285826834 = 1 ∧ iter 117 2572441505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285826834 ↔ P 2572441505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 285826834 ≠ iter k 2572441505 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3876: u = 35 + 3876*256 = 992291, B = 571559698, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 571559698 = 1 ∧ iter 172 5144037281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571559698 ↔ P 5144037281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 57220508. -/
theorem cell7_meet : iter 16 571559698 = iter 16 5144037281 := by
  decide +kernel
/-- Cell 8 at j = 3876: u = 419 + 3876*512 = 1984931, B = 1143320338, arrivals 127/119. -/
theorem cell8_arrivals :
    iter 127 1143320338 = 1 ∧ iter 119 10289883041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1143320338 ↔ P 10289883041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 2. -/
theorem cell8_meet : iter 126 1143320338 = iter 126 10289883041 := by
  decide +kernel
/-- Cell 9 at j = 3876: u = 675 + 3876*1024 = 3969699, B = 2286546706, arrivals 117/120. -/
theorem cell9_arrivals :
    iter 117 2286546706 = 1 ∧ iter 120 20578920353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2286546706 ↔ P 20578920353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2286546706 ≠ iter k 20578920353 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3876: u = 163 + 3876*2048 = 7938211, B = 4572409618, arrivals 91/202. -/
theorem cell10_arrivals :
    iter 91 4572409618 = 1 ∧ iter 202 41151686561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4572409618 ↔ P 41151686561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4572409618 ≠ iter k 41151686561 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3876: u = 1187 + 3876*4096 = 15877283, B = 9145315090, arrivals 203/203. -/
theorem cell11_arrivals :
    iter 203 9145315090 = 1 ∧ iter 203 82307835809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9145315090 ↔ P 82307835809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 144845111. -/
theorem cell11_meet : iter 25 9145315090 = iter 25 82307835809 := by
  decide +kernel
/-- Cell 12 at j = 3876: u = 7331 + 3876*8192 = 31759523, B = 18293485330, arrivals 93/139. -/
theorem cell12_arrivals :
    iter 93 18293485330 = 1 ∧ iter 139 164641367969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18293485330 ↔ P 164641367969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 138, value 2. -/
theorem cell12_meet : iter 138 18293485330 = iter 138 164641367969 := by
  decide +kernel
/-- Cell 13 at j = 3876: u = 3235 + 3876*16384 = 63507619, B = 36580388626, arrivals 178/178. -/
theorem cell13_arrivals :
    iter 178 36580388626 = 1 ∧ iter 178 329223497633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36580388626 ↔ P 329223497633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 104521637. -/
theorem cell13_meet : iter 56 36580388626 = iter 56 329223497633 := by
  decide +kernel
/-- Cell 14 at j = 3876: u = 11427 + 3876*32768 = 127020195, B = 73163632402, arrivals 144/144. -/
theorem cell14_arrivals :
    iter 144 73163632402 = 1 ∧ iter 144 658472691617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73163632402 ↔ P 658472691617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 67, value 24804443. -/
theorem cell14_meet : iter 67 73163632402 = iter 67 658472691617 := by
  decide +kernel
/-- Cell 16 at j = 3876: u = 27811 + 3876*131072 = 508062883, B = 292644220690, arrivals 200/181. -/
theorem cell16_arrivals :
    iter 200 292644220690 = 1 ∧ iter 181 2633797986209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292644220690 ↔ P 2633797986209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 292644220690 ≠ iter k 2633797986209 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3876: u = 224419 + 3876*262144 = 1016294563, B = 585385668370, arrivals 144/247. -/
theorem cell17_arrivals :
    iter 144 585385668370 = 1 ∧ iter 247 5268471015329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585385668370 ↔ P 5268471015329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 585385668370 ≠ iter k 5268471015329 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3876: u = 93347 + 3876*524288 = 2032233635, B = 1170566573842, arrivals 145/183. -/
theorem cell18_arrivals :
    iter 145 1170566573842 = 1 ∧ iter 183 10535099164577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1170566573842 ↔ P 10535099164577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1170566573842 = iter 182 10535099164577 := by
  decide +kernel
/-- Cell 28 at j = 3876: u = 409824419 + 3876*452984832 = 1756179033251, B = 1011559123152658, arrivals 253/253. -/
theorem cell28_arrivals :
    iter 253 1011559123152658 = 1 ∧ iter 253 9104032108373921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1011559123152658 ↔ P 9104032108373921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 222, value 371. -/
theorem cell28_meet : iter 222 1011559123152658 = iter 222 9104032108373921 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3876: [1, 3, 6, 9, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8930962 ≠ iter k 80378657 ∧
    iter k 35727634 ≠ iter k 321548705 ∧
    iter k 285826834 ≠ iter k 2572441505 ∧
    iter k 2286546706 ≠ iter k 20578920353 ∧
    iter k 4572409618 ≠ iter k 41151686561 ∧
    iter k 292644220690 ≠ iter k 2633797986209 ∧
    iter k 585385668370 ≠ iter k 5268471015329 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3876
