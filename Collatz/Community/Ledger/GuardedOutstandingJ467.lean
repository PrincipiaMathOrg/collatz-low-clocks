set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 467.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 467, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 467 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 467.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ467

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










/-- Cell 0 at j = 467: u = 0 + 467*2 = 934, B = 538066, arrivals 116/81. -/
theorem cell0_arrivals :
    iter 116 538066 = 1 ∧ iter 81 4842593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538066 ↔ P 4842593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 538066 ≠ iter k 4842593 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 467: u = 1 + 467*4 = 1869, B = 1076626, arrivals 109/155. -/
theorem cell1_arrivals :
    iter 109 1076626 = 1 ∧ iter 155 9689633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1076626 ↔ P 9689633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 154, value 2. -/
theorem cell1_meet : iter 154 1076626 = iter 154 9689633 := by
  decide +kernel
/-- Cell 2 at j = 467: u = 7 + 467*8 = 3743, B = 2156050, arrivals 156/118. -/
theorem cell2_arrivals :
    iter 156 2156050 = 1 ∧ iter 118 19404449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2156050 ↔ P 19404449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 155, value 2. -/
theorem cell2_meet : iter 155 2156050 = iter 155 19404449 := by
  decide +kernel
/-- Cell 3 at j = 467: u = 11 + 467*16 = 7483, B = 4310290, arrivals 133/81. -/
theorem cell3_arrivals :
    iter 133 4310290 = 1 ∧ iter 81 38792609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4310290 ↔ P 38792609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 4310290 = iter 132 38792609 := by
  decide +kernel
/-- Cell 4 at j = 467: u = 19 + 467*32 = 14963, B = 8618770, arrivals 85/139. -/
theorem cell4_arrivals :
    iter 85 8618770 = 1 ∧ iter 139 77568929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8618770 ↔ P 77568929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 138, value 2. -/
theorem cell4_meet : iter 138 8618770 = iter 138 77568929 := by
  decide +kernel
/-- Cell 5 at j = 467: u = 3 + 467*64 = 29891, B = 17217298, arrivals 132/121. -/
theorem cell5_arrivals :
    iter 132 17217298 = 1 ∧ iter 121 154955681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17217298 ↔ P 154955681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 17217298 ≠ iter k 154955681 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 467: u = 99 + 467*128 = 59875, B = 34488082, arrivals 87/87. -/
theorem cell6_arrivals :
    iter 87 34488082 = 1 ∧ iter 87 310392737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34488082 ↔ P 310392737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 1036982. -/
theorem cell6_meet : iter 32 34488082 = iter 32 310392737 := by
  decide +kernel
/-- Cell 7 at j = 467: u = 35 + 467*256 = 119587, B = 68882194, arrivals 199/199. -/
theorem cell7_arrivals :
    iter 199 68882194 = 1 ∧ iter 199 619939745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68882194 ↔ P 619939745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 23273993. -/
theorem cell7_meet : iter 19 68882194 = iter 19 619939745 := by
  decide +kernel
/-- Cell 8 at j = 467: u = 419 + 467*512 = 239523, B = 137965330, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 137965330 = 1 ∧ iter 124 1241687969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137965330 ↔ P 1241687969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 84, value 2342. -/
theorem cell8_meet : iter 84 137965330 = iter 84 1241687969 := by
  decide +kernel
/-- Cell 9 at j = 467: u = 675 + 467*1024 = 478883, B = 275836690, arrivals 90/90. -/
theorem cell9_arrivals :
    iter 90 275836690 = 1 ∧ iter 90 2482530209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275836690 ↔ P 2482530209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 50, value 69194. -/
theorem cell9_meet : iter 50 275836690 = iter 50 2482530209 := by
  decide +kernel
/-- Cell 10 at j = 467: u = 163 + 467*2048 = 956579, B = 550989586, arrivals 126/126. -/
theorem cell10_arrivals :
    iter 126 550989586 = 1 ∧ iter 126 4958906273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550989586 ↔ P 4958906273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 62, value 73811. -/
theorem cell10_meet : iter 62 550989586 = iter 62 4958906273 := by
  decide +kernel
/-- Cell 11 at j = 467: u = 1187 + 467*4096 = 1914019, B = 1102475026, arrivals 81/157. -/
theorem cell11_arrivals :
    iter 81 1102475026 = 1 ∧ iter 157 9922275233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1102475026 ↔ P 9922275233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 1102475026 = iter 156 9922275233 := by
  decide +kernel
/-- Cell 12 at j = 467: u = 7331 + 467*8192 = 3832995, B = 2207805202, arrivals 128/158. -/
theorem cell12_arrivals :
    iter 128 2207805202 = 1 ∧ iter 158 19870246817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2207805202 ↔ P 19870246817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 2207805202 = iter 157 19870246817 := by
  decide +kernel
/-- Cell 13 at j = 467: u = 3235 + 467*16384 = 7654563, B = 4409028370, arrivals 213/159. -/
theorem cell13_arrivals :
    iter 213 4409028370 = 1 ∧ iter 159 39681255329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4409028370 ↔ P 39681255329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 212, value 2. -/
theorem cell13_meet : iter 212 4409028370 = iter 212 39681255329 := by
  decide +kernel
/-- Cell 14 at j = 467: u = 11427 + 467*32768 = 15314083, B = 8820911890, arrivals 168/168. -/
theorem cell14_arrivals :
    iter 168 8820911890 = 1 ∧ iter 168 79388207009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8820911890 ↔ P 79388207009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 77, value 974. -/
theorem cell14_meet : iter 77 8820911890 = iter 77 79388207009 := by
  decide +kernel
/-- Cell 16 at j = 467: u = 27811 + 467*131072 = 61238435, B = 35273338642, arrivals 208/208. -/
theorem cell16_arrivals :
    iter 208 35273338642 = 1 ∧ iter 208 317460047777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35273338642 ↔ P 317460047777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 157124630. -/
theorem cell16_meet : iter 30 35273338642 = iter 30 317460047777 := by
  decide +kernel
/-- Cell 17 at j = 467: u = 224419 + 467*262144 = 122645667, B = 70643904274, arrivals 147/231. -/
theorem cell17_arrivals :
    iter 147 70643904274 = 1 ∧ iter 231 635795138465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70643904274 ↔ P 635795138465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 230, value 2. -/
theorem cell17_meet : iter 230 70643904274 = iter 230 635795138465 := by
  decide +kernel
/-- Cell 18 at j = 467: u = 93347 + 467*524288 = 244935843, B = 141083045650, arrivals 180/237. -/
theorem cell18_arrivals :
    iter 180 141083045650 = 1 ∧ iter 237 1269747410849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141083045650 ↔ P 1269747410849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 141083045650 ≠ iter k 1269747410849 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 467: u = 409824419 + 467*452984832 = 211953740963, B = 122085354794770, arrivals 169/169. -/
theorem cell28_arrivals :
    iter 169 122085354794770 = 1 ∧ iter 169 1098768193152929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122085354794770 ↔ P 1098768193152929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 65, value 681320558. -/
theorem cell28_meet : iter 65 122085354794770 = iter 65 1098768193152929 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 467: [0, 5, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 538066 ≠ iter k 4842593 ∧
    iter k 17217298 ≠ iter k 154955681 ∧
    iter k 141083045650 ≠ iter k 1269747410849 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ467
