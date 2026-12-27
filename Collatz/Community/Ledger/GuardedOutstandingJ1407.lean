set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1407.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1407, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1407 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1407.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1407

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










/-- Cell 0 at j = 1407: u = 0 + 1407*2 = 2814, B = 1620946, arrivals 62/62. -/
theorem cell0_arrivals :
    iter 62 1620946 = 1 ∧ iter 62 14588513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1620946 ↔ P 14588513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 28, value 28883. -/
theorem cell0_meet : iter 28 1620946 = iter 28 14588513 := by
  decide +kernel
/-- Cell 1 at j = 1407: u = 1 + 1407*4 = 5629, B = 3242386, arrivals 147/63. -/
theorem cell1_arrivals :
    iter 147 3242386 = 1 ∧ iter 63 29181473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3242386 ↔ P 29181473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 3242386 = iter 146 29181473 := by
  decide +kernel
/-- Cell 2 at j = 1407: u = 7 + 1407*8 = 11263, B = 6487570, arrivals 221/156. -/
theorem cell2_arrivals :
    iter 221 6487570 = 1 ∧ iter 156 58388129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6487570 ↔ P 58388129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6487570 ≠ iter k 58388129 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1407: u = 11 + 1407*16 = 22523, B = 12973330, arrivals 119/130. -/
theorem cell3_arrivals :
    iter 119 12973330 = 1 ∧ iter 130 116759969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12973330 ↔ P 116759969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12973330 ≠ iter k 116759969 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1407: u = 19 + 1407*32 = 45043, B = 25944850, arrivals 50/150. -/
theorem cell4_arrivals :
    iter 50 25944850 = 1 ∧ iter 150 233503649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25944850 ↔ P 233503649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 25944850 = iter 149 233503649 := by
  decide +kernel
/-- Cell 5 at j = 1407: u = 3 + 1407*64 = 90051, B = 51869458, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 51869458 = 1 ∧ iter 151 466825121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51869458 ↔ P 466825121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 44, value 832727. -/
theorem cell5_meet : iter 44 51869458 = iter 44 466825121 := by
  decide +kernel
/-- Cell 6 at j = 1407: u = 99 + 1407*128 = 180195, B = 103792402, arrivals 160/136. -/
theorem cell6_arrivals :
    iter 160 103792402 = 1 ∧ iter 136 934131617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103792402 ↔ P 934131617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 103792402 = iter 159 934131617 := by
  decide +kernel
/-- Cell 7 at j = 1407: u = 35 + 1407*256 = 360227, B = 207490834, arrivals 69/69. -/
theorem cell7_arrivals :
    iter 69 207490834 = 1 ∧ iter 69 1867417505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207490834 ↔ P 1867417505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 46738154. -/
theorem cell7_meet : iter 18 207490834 = iter 18 1867417505 := by
  decide +kernel
/-- Cell 8 at j = 1407: u = 419 + 1407*512 = 720803, B = 415182610, arrivals 127/138. -/
theorem cell8_arrivals :
    iter 127 415182610 = 1 ∧ iter 138 3736643489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415182610 ↔ P 3736643489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 415182610 ≠ iter k 3736643489 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1407: u = 675 + 1407*1024 = 1441443, B = 830271250, arrivals 128/98. -/
theorem cell9_arrivals :
    iter 128 830271250 = 1 ∧ iter 98 7472441249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 830271250 ↔ P 7472441249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 127, value 2. -/
theorem cell9_meet : iter 127 830271250 = iter 127 7472441249 := by
  decide +kernel
/-- Cell 10 at j = 1407: u = 163 + 1407*2048 = 2881699, B = 1659858706, arrivals 164/126. -/
theorem cell10_arrivals :
    iter 164 1659858706 = 1 ∧ iter 126 14938728353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1659858706 ↔ P 14938728353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 163, value 2. -/
theorem cell10_meet : iter 163 1659858706 = iter 163 14938728353 := by
  decide +kernel
/-- Cell 11 at j = 1407: u = 1187 + 1407*4096 = 5764259, B = 3320213266, arrivals 157/295. -/
theorem cell11_arrivals :
    iter 157 3320213266 = 1 ∧ iter 295 29881919393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3320213266 ↔ P 29881919393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 294, value 2. -/
theorem cell11_meet : iter 294 3320213266 = iter 294 29881919393 := by
  decide +kernel
/-- Cell 12 at j = 1407: u = 7331 + 1407*8192 = 11533475, B = 6643281682, arrivals 142/223. -/
theorem cell12_arrivals :
    iter 142 6643281682 = 1 ∧ iter 223 59789535137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6643281682 ↔ P 59789535137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6643281682 ≠ iter k 59789535137 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1407: u = 3235 + 1407*16384 = 23055523, B = 13279981330, arrivals 129/205. -/
theorem cell13_arrivals :
    iter 129 13279981330 = 1 ∧ iter 205 119519831969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13279981330 ↔ P 119519831969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 13279981330 = iter 204 119519831969 := by
  decide +kernel
/-- Cell 14 at j = 1407: u = 11427 + 1407*32768 = 46116003, B = 26562817810, arrivals 130/168. -/
theorem cell14_arrivals :
    iter 130 26562817810 = 1 ∧ iter 168 239065360289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26562817810 ↔ P 239065360289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 167, value 2. -/
theorem cell14_meet : iter 167 26562817810 = iter 167 239065360289 := by
  decide +kernel
/-- Cell 16 at j = 1407: u = 27811 + 1407*131072 = 184446115, B = 106240962322, arrivals 105/105. -/
theorem cell16_arrivals :
    iter 105 106240962322 = 1 ∧ iter 105 956168660897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106240962322 ↔ P 956168660897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 78, value 17588. -/
theorem cell16_meet : iter 78 106240962322 = iter 78 956168660897 := by
  decide +kernel
/-- Cell 17 at j = 1407: u = 224419 + 1407*262144 = 369061027, B = 212579151634, arrivals 98/236. -/
theorem cell17_arrivals :
    iter 98 212579151634 = 1 ∧ iter 236 1913212364705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212579151634 ↔ P 1913212364705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 235, value 2. -/
theorem cell17_meet : iter 235 212579151634 = iter 235 1913212364705 := by
  decide +kernel
/-- Cell 18 at j = 1407: u = 93347 + 1407*524288 = 737766563, B = 424953540370, arrivals 164/218. -/
theorem cell18_arrivals :
    iter 164 424953540370 = 1 ∧ iter 218 3824581863329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424953540370 ↔ P 3824581863329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 217, value 2. -/
theorem cell18_meet : iter 217 424953540370 = iter 217 3824581863329 := by
  decide +kernel
/-- Cell 28 at j = 1407: u = 409824419 + 1407*452984832 = 637759483043, B = 367349462232850, arrivals 223/364. -/
theorem cell28_arrivals :
    iter 223 367349462232850 = 1 ∧ iter 364 3306145160095649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367349462232850 ↔ P 3306145160095649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 367349462232850 ≠ iter k 3306145160095649 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1407: [2, 3, 8, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6487570 ≠ iter k 58388129 ∧
    iter k 12973330 ≠ iter k 116759969 ∧
    iter k 415182610 ≠ iter k 3736643489 ∧
    iter k 6643281682 ≠ iter k 59789535137 ∧
    iter k 367349462232850 ≠ iter k 3306145160095649 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1407
