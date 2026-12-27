set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 642.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 642, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 642 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 642.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ642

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










/-- Cell 0 at j = 642: u = 0 + 642*2 = 1284, B = 739666, arrivals 183/137. -/
theorem cell0_arrivals :
    iter 183 739666 = 1 ∧ iter 137 6656993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 739666 ↔ P 6656993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 182, value 2. -/
theorem cell0_meet : iter 182 739666 = iter 182 6656993 := by
  decide +kernel
/-- Cell 1 at j = 642: u = 1 + 642*4 = 2569, B = 1479826, arrivals 92/92. -/
theorem cell1_arrivals :
    iter 92 1479826 = 1 ∧ iter 92 13318433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1479826 ↔ P 13318433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 125003. -/
theorem cell1_meet : iter 21 1479826 = iter 21 13318433 := by
  decide +kernel
/-- Cell 2 at j = 642: u = 7 + 642*8 = 5143, B = 2962450, arrivals 185/150. -/
theorem cell2_arrivals :
    iter 185 2962450 = 1 ∧ iter 150 26662049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2962450 ↔ P 26662049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2962450 ≠ iter k 26662049 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 642: u = 11 + 642*16 = 10283, B = 5923090, arrivals 86/151. -/
theorem cell3_arrivals :
    iter 86 5923090 = 1 ∧ iter 151 53307809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5923090 ↔ P 53307809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5923090 ≠ iter k 53307809 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 642: u = 19 + 642*32 = 20563, B = 11844370, arrivals 84/114. -/
theorem cell4_arrivals :
    iter 84 11844370 = 1 ∧ iter 114 106599329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11844370 ↔ P 106599329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 113, value 2. -/
theorem cell4_meet : iter 113 11844370 = iter 113 106599329 := by
  decide +kernel
/-- Cell 5 at j = 642: u = 3 + 642*64 = 41091, B = 23668498, arrivals 142/99. -/
theorem cell5_arrivals :
    iter 142 23668498 = 1 ∧ iter 99 213016481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23668498 ↔ P 213016481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 23668498 ≠ iter k 213016481 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 642: u = 99 + 642*128 = 82275, B = 47390482, arrivals 132/116. -/
theorem cell6_arrivals :
    iter 132 47390482 = 1 ∧ iter 116 426514337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47390482 ↔ P 426514337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 131, value 2. -/
theorem cell6_meet : iter 131 47390482 = iter 131 426514337 := by
  decide +kernel
/-- Cell 7 at j = 642: u = 35 + 642*256 = 164387, B = 94686994, arrivals 136/125. -/
theorem cell7_arrivals :
    iter 136 94686994 = 1 ∧ iter 125 852182945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94686994 ↔ P 852182945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 94686994 ≠ iter k 852182945 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 642: u = 419 + 642*512 = 329123, B = 189574930, arrivals 191/191. -/
theorem cell8_arrivals :
    iter 191 189574930 = 1 ∧ iter 191 1706174369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189574930 ↔ P 1706174369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 59, value 203129. -/
theorem cell8_meet : iter 59 189574930 = iter 59 1706174369 := by
  decide +kernel
/-- Cell 9 at j = 642: u = 675 + 642*1024 = 658083, B = 379055890, arrivals 219/89. -/
theorem cell9_arrivals :
    iter 219 379055890 = 1 ∧ iter 89 3411503009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379055890 ↔ P 3411503009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 218, value 2. -/
theorem cell9_meet : iter 218 379055890 = iter 218 3411503009 := by
  decide +kernel
/-- Cell 10 at j = 642: u = 163 + 642*2048 = 1314979, B = 757427986, arrivals 120/193. -/
theorem cell10_arrivals :
    iter 120 757427986 = 1 ∧ iter 193 6816851873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 757427986 ↔ P 6816851873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 757427986 ≠ iter k 6816851873 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 642: u = 1187 + 642*4096 = 2630819, B = 1515351826, arrivals 121/121. -/
theorem cell11_arrivals :
    iter 121 1515351826 = 1 ∧ iter 121 13638166433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1515351826 ↔ P 13638166433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 61, value 135308. -/
theorem cell11_meet : iter 61 1515351826 = iter 61 13638166433 := by
  decide +kernel
/-- Cell 12 at j = 642: u = 7331 + 642*8192 = 5266595, B = 3033558802, arrivals 92/138. -/
theorem cell12_arrivals :
    iter 92 3033558802 = 1 ∧ iter 138 27302029217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3033558802 ↔ P 27302029217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 137, value 2. -/
theorem cell12_meet : iter 137 3033558802 = iter 137 27302029217 := by
  decide +kernel
/-- Cell 13 at j = 642: u = 3235 + 642*16384 = 10521763, B = 6060535570, arrivals 123/196. -/
theorem cell13_arrivals :
    iter 123 6060535570 = 1 ∧ iter 196 54544820129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6060535570 ↔ P 54544820129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6060535570 ≠ iter k 54544820129 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 642: u = 11427 + 642*32768 = 21048483, B = 12123926290, arrivals 151/197. -/
theorem cell14_arrivals :
    iter 151 12123926290 = 1 ∧ iter 197 109115336609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12123926290 ↔ P 109115336609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 196, value 2. -/
theorem cell14_meet : iter 196 12123926290 = iter 196 109115336609 := by
  decide +kernel
/-- Cell 16 at j = 642: u = 27811 + 642*131072 = 84176035, B = 48485396242, arrivals 126/126. -/
theorem cell16_arrivals :
    iter 126 48485396242 = 1 ∧ iter 126 436368566177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48485396242 ↔ P 436368566177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 71992523. -/
theorem cell16_meet : iter 30 48485396242 = iter 30 436368566177 := by
  decide +kernel
/-- Cell 17 at j = 642: u = 224419 + 642*262144 = 168520867, B = 97068019474, arrivals 97/219. -/
theorem cell17_arrivals :
    iter 97 97068019474 = 1 ∧ iter 219 873612175265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97068019474 ↔ P 873612175265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 218, value 2. -/
theorem cell17_meet : iter 218 97068019474 = iter 218 873612175265 := by
  decide +kernel
/-- Cell 18 at j = 642: u = 93347 + 642*524288 = 336686243, B = 193931276050, arrivals 147/147. -/
theorem cell18_arrivals :
    iter 147 193931276050 = 1 ∧ iter 147 1745381484449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193931276050 ↔ P 1745381484449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 104, value 185348. -/
theorem cell18_meet : iter 104 193931276050 = iter 104 1745381484449 := by
  decide +kernel
/-- Cell 28 at j = 642: u = 409824419 + 642*452984832 = 291226086563, B = 167746225860370, arrivals 233/233. -/
theorem cell28_arrivals :
    iter 233 167746225860370 = 1 ∧ iter 233 1509716032743329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167746225860370 ↔ P 1509716032743329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 29553268565. -/
theorem cell28_meet : iter 41 167746225860370 = iter 41 1509716032743329 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 642: [2, 3, 5, 7, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2962450 ≠ iter k 26662049 ∧
    iter k 5923090 ≠ iter k 53307809 ∧
    iter k 23668498 ≠ iter k 213016481 ∧
    iter k 94686994 ≠ iter k 852182945 ∧
    iter k 757427986 ≠ iter k 6816851873 ∧
    iter k 6060535570 ≠ iter k 54544820129 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ642
