set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 757.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 757, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 757 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 757.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ757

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










/-- Cell 0 at j = 757: u = 0 + 757*2 = 1514, B = 872146, arrivals 66/58. -/
theorem cell0_arrivals :
    iter 66 872146 = 1 ∧ iter 58 7849313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 872146 ↔ P 7849313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 65, value 2. -/
theorem cell0_meet : iter 65 872146 = iter 65 7849313 := by
  decide +kernel
/-- Cell 1 at j = 757: u = 1 + 757*4 = 3029, B = 1744786, arrivals 70/132. -/
theorem cell1_arrivals :
    iter 70 1744786 = 1 ∧ iter 132 15703073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1744786 ↔ P 15703073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 1744786 = iter 131 15703073 := by
  decide +kernel
/-- Cell 2 at j = 757: u = 7 + 757*8 = 6063, B = 3492370, arrivals 106/163. -/
theorem cell2_arrivals :
    iter 106 3492370 = 1 ∧ iter 163 31431329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3492370 ↔ P 31431329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3492370 ≠ iter k 31431329 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 757: u = 11 + 757*16 = 12123, B = 6982930, arrivals 107/88. -/
theorem cell3_arrivals :
    iter 107 6982930 = 1 ∧ iter 88 62846369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6982930 ↔ P 62846369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6982930 ≠ iter k 62846369 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 757: u = 19 + 757*32 = 24243, B = 13964050, arrivals 127/108. -/
theorem cell4_arrivals :
    iter 127 13964050 = 1 ∧ iter 108 125676449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13964050 ↔ P 125676449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13964050 ≠ iter k 125676449 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 757: u = 3 + 757*64 = 48451, B = 27907858, arrivals 74/74. -/
theorem cell5_arrivals :
    iter 74 27907858 = 1 ∧ iter 74 251170721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27907858 ↔ P 251170721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 5304116. -/
theorem cell5_meet : iter 23 27907858 = iter 23 251170721 := by
  decide +kernel
/-- Cell 6 at j = 757: u = 99 + 757*128 = 96995, B = 55869202, arrivals 91/91. -/
theorem cell6_arrivals :
    iter 91 55869202 = 1 ∧ iter 91 502822817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55869202 ↔ P 502822817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 314975. -/
theorem cell6_meet : iter 36 55869202 = iter 36 502822817 := by
  decide +kernel
/-- Cell 7 at j = 757: u = 35 + 757*256 = 193827, B = 111644434, arrivals 168/76. -/
theorem cell7_arrivals :
    iter 168 111644434 = 1 ∧ iter 76 1004799905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111644434 ↔ P 1004799905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 167, value 2. -/
theorem cell7_meet : iter 167 111644434 = iter 167 1004799905 := by
  decide +kernel
/-- Cell 8 at j = 757: u = 419 + 757*512 = 388003, B = 223489810, arrivals 93/93. -/
theorem cell8_arrivals :
    iter 93 223489810 = 1 ∧ iter 93 2011408289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223489810 ↔ P 2011408289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 14158685. -/
theorem cell8_meet : iter 23 223489810 = iter 23 2011408289 := by
  decide +kernel
/-- Cell 9 at j = 757: u = 675 + 757*1024 = 775843, B = 446885650, arrivals 178/216. -/
theorem cell9_arrivals :
    iter 178 446885650 = 1 ∧ iter 216 4021970849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446885650 ↔ P 4021970849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 215, value 2. -/
theorem cell9_meet : iter 215 446885650 = iter 215 4021970849 := by
  decide +kernel
/-- Cell 10 at j = 757: u = 163 + 757*2048 = 1550499, B = 893087506, arrivals 114/114. -/
theorem cell10_arrivals :
    iter 114 893087506 = 1 ∧ iter 114 8037787553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 893087506 ↔ P 8037787553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 91, value 119. -/
theorem cell10_meet : iter 91 893087506 = iter 91 8037787553 := by
  decide +kernel
/-- Cell 11 at j = 757: u = 1187 + 757*4096 = 3101859, B = 1786670866, arrivals 142/115. -/
theorem cell11_arrivals :
    iter 142 1786670866 = 1 ∧ iter 115 16080037793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1786670866 ↔ P 16080037793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1786670866 ≠ iter k 16080037793 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 757: u = 7331 + 757*8192 = 6208675, B = 3576196882, arrivals 81/227. -/
theorem cell12_arrivals :
    iter 81 3576196882 = 1 ∧ iter 227 32185771937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3576196882 ↔ P 32185771937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 226, value 2. -/
theorem cell12_meet : iter 226 3576196882 = iter 226 32185771937 := by
  decide +kernel
/-- Cell 13 at j = 757: u = 3235 + 757*16384 = 12405923, B = 7145811730, arrivals 174/174. -/
theorem cell13_arrivals :
    iter 174 7145811730 = 1 ∧ iter 174 64312305569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7145811730 ↔ P 64312305569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 30, value 10610309. -/
theorem cell13_meet : iter 30 7145811730 = iter 30 64312305569 := by
  decide +kernel
/-- Cell 14 at j = 757: u = 11427 + 757*32768 = 24816803, B = 14294478610, arrivals 118/118. -/
theorem cell14_arrivals :
    iter 118 14294478610 = 1 ∧ iter 118 128650307489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14294478610 ↔ P 128650307489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 45, value 4249766. -/
theorem cell14_meet : iter 45 14294478610 = iter 45 128650307489 := by
  decide +kernel
/-- Cell 16 at j = 757: u = 27811 + 757*131072 = 99249315, B = 57167605522, arrivals 85/204. -/
theorem cell16_arrivals :
    iter 85 57167605522 = 1 ∧ iter 204 514508449697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57167605522 ↔ P 514508449697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 57167605522 ≠ iter k 514508449697 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 757: u = 224419 + 757*262144 = 198667427, B = 114432438034, arrivals 121/205. -/
theorem cell17_arrivals :
    iter 121 114432438034 = 1 ∧ iter 205 1029891942305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114432438034 ↔ P 1029891942305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 204, value 2. -/
theorem cell17_meet : iter 204 114432438034 = iter 204 1029891942305 := by
  decide +kernel
/-- Cell 18 at j = 757: u = 93347 + 757*524288 = 396979363, B = 228660113170, arrivals 206/152. -/
theorem cell18_arrivals :
    iter 206 228660113170 = 1 ∧ iter 152 2057941018529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228660113170 ↔ P 2057941018529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 205, value 2. -/
theorem cell18_meet : iter 205 228660113170 = iter 205 2057941018529 := by
  decide +kernel
/-- Cell 28 at j = 757: u = 409824419 + 757*452984832 = 343319342243, B = 197751941132050, arrivals 127/127. -/
theorem cell28_arrivals :
    iter 127 197751941132050 = 1 ∧ iter 127 1779767470188449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197751941132050 ↔ P 1779767470188449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 72, value 957980. -/
theorem cell28_meet : iter 72 197751941132050 = iter 72 1779767470188449 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 757: [2, 3, 4, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3492370 ≠ iter k 31431329 ∧
    iter k 6982930 ≠ iter k 62846369 ∧
    iter k 13964050 ≠ iter k 125676449 ∧
    iter k 1786670866 ≠ iter k 16080037793 ∧
    iter k 57167605522 ≠ iter k 514508449697 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ757
